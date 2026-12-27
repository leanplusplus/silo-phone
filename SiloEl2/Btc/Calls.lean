import SiloEl2.Btc.Signer
import SiloEl2.CapJson

/-! # SiloEl2.Btc.Calls — the app's `bitcoin.*` requests, read strictly, and the signer's answers

What is read here is what the person will be shown and what will be signed, so there is one way to say each thing.
Every field must be there, once, and no other; numbers are whole and fit where they go; hex has the exact length.
How long a list may be is looked at before anything in it is. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc
namespace Calls
open CapJson

abbrev Fields := List (String × JVal)

/-- `fields` are exactly those named in `names`, in any order, each of them once. -/
def exactly (names : List String) (fields : Fields) : Bool :=
  fields.length == names.length && names.all fun name => fields.any fun (n, _) => n == name

/-- An object with exactly these fields. -/
def object (what : String) (names : List String) : JVal → Except String Fields
  | .obj fields =>
    if exactly names fields then .ok fields
    else .error (what ++ " must have exactly these fields: " ++ ", ".intercalate names)
  | _ => .error (what ++ " is not an object")

def field (fields : Fields) (name : String) : JVal :=
  match fields.find? fun (n, _) => n == name with
  | some (_, v) => v
  | none => .null

/-- A whole number, not negative, below 2⁶⁴. `CapJson` reads no fractions and no exponents. -/
def number (fields : Fields) (name : String) : Except String UInt64 :=
  match field fields name with
  | .num false n => .ok n
  | _ => .error (name ++ " is not a whole number")

/-- The same below 2³². -/
def number32 (fields : Fields) (name : String) : Except String UInt32 := do
  let n ← number fields name
  if n >= 0x100000000 then throw (name ++ " is too large")
  return n.toUInt32

def flag (fields : Fields) (name : String) : Except String Bool :=
  match field fields name with
  | .bool b => .ok b
  | _ => .error (name ++ " is not true or false")

def text (fields : Fields) (name : String) : Except String String :=
  match field fields name with
  | .str s => .ok s
  | _ => .error (name ++ " is not text")

/-- Hex of `least` to `most` bytes. -/
def hex (fields : Fields) (name : String) (least most : Nat) : Except String ByteArray := do
  let s ← text fields name
  if s.utf8ByteSize < 2 * least || s.utf8ByteSize > 2 * most then throw (name ++ " has the wrong length")
  match hexToBytes? s with
  | some bytes => return bytes
  | none => throw (name ++ " is not hex")

/-- The entries of a list of at most `most`, each read by `read`. -/
def entries {α : Type} (fields : Fields) (name : String) (most : Nat) (read : JVal → Except String α) :
    Except String (List α) :=
  match field fields name with
  | .arr list =>
    if list.length > most then
      .error ("the payment has more than " ++ Nat.repr most ++ " " ++ name)
    else list.mapM read
  | _ => .error (name ++ " is not a list")

def readInput (v : JVal) : Except String Input := do
  let f ← object "an input" ["txid", "vout", "sats", "change", "index"] v
  return { txid := ← hex f "txid" 32 32, vout := ← number32 f "vout", sats := ← number f "sats",
           change := ← flag f "change", index := ← number32 f "index" }

/-- `{script, sats}` for a payment, `{changeIndex, sats}` for the change. The longest standard script has 34 bytes;
`Tx.check` says which scripts it knows. -/
def readOutput (v : JVal) : Except String Output := do
  if let .obj fields := v then
    if fields.any fun (n, _) => n == "changeIndex" then
      let f ← object "the change" ["changeIndex", "sats"] v
      return { dest := .change (← number32 f "changeIndex"), sats := ← number f "sats" }
  let f ← object "a payment" ["script", "sats"] v
  return { dest := .script (← hex f "script" 1 42), sats := ← number f "sats" }

/-- 64 coins, 4 payments and one change: the most `Tx.check` accepts. -/
def readRequest (args : JVal) : Except String Request := do
  let f ← object "a payment" ["inputs", "outputs", "lockTime"] args
  return { inputs := ← entries f "inputs" 64 readInput, outputs := ← entries f "outputs" 5 readOutput,
           lockTime := ← number32 f "lockTime" }

/-! ## Answers -/

def refused (code message : String) : JVal :=
  .obj [("ok", .bool false), ("code", .str code), ("message", .str message)]

def malformed (why : String) : JVal := refused "malformed" ("The vault could not read the request: " ++ why ++ ".")

def accepted (more : Fields) : JVal := .obj (("ok", .bool true) :: more)

def infoJson (i : Signer.Info) : JVal :=
  let wallet : Fields := match i.account with
    | none => []
    | some a => [("publicKey", .str (bytesToHex a.key33)), ("chainCode", .str (bytesToHex a.chain))]
  accepted ([("exists", .bool i.account.isSome), ("network", .str "signet"), ("busy", .bool i.busy)] ++ wallet)

def ticketJson (ticket : UInt64) : JVal := accepted [("ticket", .num false ticket)]

/-- What came of a request. `Answer` has no place for words or keys, so none can be in here. -/
def answerJson : Option Answer → JVal
  | none => accepted [("state", .str "waiting")]
  | some .approved => accepted [("state", .str "approved")]
  | some (.signed tx) =>
    accepted [("state", .str "approved"), ("tx", .str (bytesToHex tx.raw)), ("txid", .str (bytesToHex tx.txid))]
  | some .declined => accepted [("state", .str "declined")]
  | some (.failed why) => accepted [("state", .str "failed"), ("message", .str why.message)]

def answer {α : Type} (json : α → JVal) (call : Signer.Call α) : BaseIO JVal := do
  match ← call.run with
  | .ok a => return json a
  | .error why => return refused why.code why.message

/-- One call of the app. `CapBroker` has already seen to it that the app in front asked, and that it is Winnow. -/
def handle (name : String) (args : JVal) : BaseIO JVal := do
  match name with
  | "bitcoin.info" => plain (answer infoJson Signer.info)
  | "bitcoin.create" => plain (answer ticketJson Signer.create)
  | "bitcoin.showWords" => plain (answer ticketJson Signer.showWords)
  | "bitcoin.erase" => plain (answer ticketJson Signer.erase)
  | "bitcoin.import" =>
    match (do text (← object "the request" ["words"] args) "words") with
    | .ok words => answer ticketJson (Signer.importWords words)
    | .error why => return malformed why
  | "bitcoin.sign" =>
    match readRequest args with
    | .ok request => answer ticketJson (Signer.sign request)
    | .error why => return malformed why
  | "bitcoin.result" =>
    match (do number (← object "the request" ["ticket"] args) "ticket") with
    | .ok ticket => answer answerJson (Signer.result ticket)
    | .error why => return malformed why
  | _ => return refused "unknown" ("The vault has no call " ++ name ++ ".")
where
  /-- A call without arguments takes none. -/
  plain (call : BaseIO JVal) : BaseIO JVal :=
    match object "the request" [] args with
    | .ok _ => call
    | .error _ => return malformed "this call takes no arguments"

end Calls
end SiloEl2.Btc
