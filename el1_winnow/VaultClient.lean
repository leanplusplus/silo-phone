import WinnowHvc

/-! The vault's `bitcoin.*` calls, typed (SiloEl2/Btc/DESIGN.md, "Calls").

    The words and the keys stay in EL2. This app has the account's public key and chain code, which make every
    address, and it asks for the rest: a request answers with a ticket, the vault asks the person on a screen
    of its own, and `result` says what they decided. -/

namespace VaultClient
open WinnowHvc

/-- The account m/86'/1'/0', public: its compressed key (33 bytes) and chain code (32 bytes). -/
structure Account where
  key33 : ByteArray
  chain : ByteArray

structure Info where
  /-- `none`: the vault keeps no wallet. -/
  account : Option Account
  busy    : Bool

/-- A request the vault is holding: the JSON value it was named by, sent back as it came. -/
structure Ticket where
  json : String
  deriving Inhabited

/-- A coin to spend: `txid` in hex as explorers show it, and where its key is under the account. -/
structure Coin where
  txid   : String
  vout   : UInt32
  sats   : Nat
  change : Bool
  index  : UInt32

inductive Output where
  | pay (script : ByteArray) (sats : Nat)
  | change (index : UInt32) (sats : Nat)

inductive Result where
  | waiting
  /-- The transaction and its id in hex, for a payment. -/
  | approved (payment : Option (String × String))
  | declined
  | failed (why : String)

/-! ## Reading answers (pure) -/

private def textField (resp : ByteArray) (key : String) : Option String :=
  resultFieldPos resp key >>= parseJsonStringAt resp

private def boolField (resp : ByteArray) (key : String) : Option Bool :=
  resultFieldPos resp key >>= parseJsonBoolAt resp

/-- The bytes of a hex field that must be exactly `n` bytes long. -/
private def bytesField (resp : ByteArray) (key : String) (n : Nat) : Option ByteArray := do
  let hex ← textField resp key
  let bytes := decodeHex hex n
  if hex.utf8ByteSize == 2 * n && bytes.size == n then some bytes else none

/-- An answer with `ok: true`, or why not: the signer's `message`, else what the capability broker said. -/
def accepted (resp : ByteArray) : Except String ByteArray :=
  if boolField resp "ok" == some true then .ok resp
  else
    let why := textField resp "message" <|> textField resp "detail" <|> textField resp "error"
    .error (why.getD "The vault refused without saying why.")

def readInfo (resp : ByteArray) : Except String Info := do
  let resp ← accepted resp
  let busy := (boolField resp "busy").getD false
  match boolField resp "exists" with
  | none => throw "The vault did not say whether it has a wallet."
  | some false => return { account := none, busy }
  | some true =>
    if textField resp "network" != some "signet" then throw "The vault's wallet is not a Signet wallet."
    match bytesField resp "publicKey" 33, bytesField resp "chainCode" 32 with
    | some key33, some chain => return { account := some { key33, chain }, busy }
    | _, _ => throw "The vault gave no public key for its wallet."

def readTicket (resp : ByteArray) : Except String Ticket := do
  let resp ← accepted resp
  match resultFieldPos resp "ticket" >>= jsonValueAt resp with
  | some json => return { json }
  | none => throw "The vault gave no ticket for the request."

def readResult (resp : ByteArray) : Result :=
  match accepted resp with
  | .error why => .failed why
  | .ok resp =>
    match textField resp "state" with
    | some "waiting" => .waiting
    | some "declined" => .declined
    | some "approved" =>
      .approved (do
        let tx ← textField resp "tx"
        let txid ← textField resp "txid"
        if tx.isEmpty || txid.utf8ByteSize != 64 then none else some (tx, txid))
    | _ => .failed ((textField resp "message").getD "The vault could not finish the request.")

/-! ## Asking -/

private def coinJson (c : Coin) : String :=
  "{\"txid\":\"" ++ jsonEscape c.txid ++ "\",\"vout\":" ++ Nat.repr c.vout.toNat ++ ",\"sats\":" ++ Nat.repr c.sats ++
  ",\"change\":" ++ (if c.change then "true" else "false") ++ ",\"index\":" ++ Nat.repr c.index.toNat ++ "}"

private def outputJson : Output → String
  | .pay script sats => "{\"script\":\"" ++ encodeHex script ++ "\",\"sats\":" ++ Nat.repr sats ++ "}"
  | .change index sats => "{\"changeIndex\":" ++ Nat.repr index.toNat ++ ",\"sats\":" ++ Nat.repr sats ++ "}"

def signArgs (inputs : List Coin) (outputs : List Output) (lockTime : UInt32) : String :=
  "{\"inputs\":[" ++ ",".intercalate (inputs.map coinJson) ++ "],\"outputs\":[" ++
  ",".intercalate (outputs.map outputJson) ++ "],\"lockTime\":" ++ Nat.repr lockTime.toNat ++ "}"

private def noAnswer : String := "The vault did not answer."

private def ask (name args : String) (wipe : Bool := false) : BaseIO (Except String Ticket) := do
  match ← winnowCapCall name args wipe with
  | some resp => return readTicket resp
  | none => return .error noAnswer

def info : BaseIO (Except String Info) := do
  match ← winnowCapCall "bitcoin.info" "{}" with
  | some resp => return readInfo resp
  | none => return .error noAnswer

def create    : BaseIO (Except String Ticket) := ask "bitcoin.create" "{}"
def showWords : BaseIO (Except String Ticket) := ask "bitcoin.showWords" "{}"
def erase     : BaseIO (Except String Ticket) := ask "bitcoin.erase" "{}"

/-- The one call that carries the words: they are wiped from the shared ring once the vault has read them. -/
def importWords (words : String) : BaseIO (Except String Ticket) :=
  ask "bitcoin.import" ("{\"words\":\"" ++ jsonEscape words ++ "\"}") (wipe := true)

/-- The vault signs for at most 64 coins at once, and as many fit into one request. -/
def sign (inputs : List Coin) (outputs : List Output) (lockTime : UInt32) : BaseIO (Except String Ticket) := do
  if inputs.length > 64 then
    return .error "This amount takes more than 64 of your coins. Send less at once."
  ask "bitcoin.sign" (signArgs inputs outputs lockTime)

/-- What became of a request. No answer at all leaves it waiting: the next step asks again. -/
def result (t : Ticket) : BaseIO Result := do
  match ← winnowCapCall "bitcoin.result" ("{\"ticket\":" ++ t.json ++ "}") with
  | some resp => return readResult resp
  | none => return .waiting

end VaultClient
