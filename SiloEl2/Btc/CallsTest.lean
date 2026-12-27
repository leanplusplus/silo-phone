import SiloEl2.Btc.Calls
import SiloEl2.Btc.SignerTest

/-! # SiloEl2.Btc.CallsTest — the app's requests, from their JSON text to the answer -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc
namespace CallsTest
open CapJson Signer SignerTest

def zeros (n : Nat) : String := "".pushn '0' n

def txid (_ : Unit) : String := zeros 62 ++ "01"

def coin (vout : Nat) : String :=
  "{\"txid\":\"" ++ txid () ++ "\",\"vout\":" ++ Nat.repr vout ++ ",\"sats\":2100000000000000,\"change\":false,\"index\":4294967295}"

/-- The longest script an address stands for: P2TR. -/
def script (_ : Unit) : String := "5120" ++ zeros 64

def payment (_ : Unit) : String := "{\"script\":\"" ++ script () ++ "\",\"sats\":1000}"

def request (inputs outputs : List String) (lockTime : String := "0") : String :=
  "{\"inputs\":[" ++ ",".intercalate inputs ++ "],\"outputs\":[" ++ ",".intercalate outputs ++ "],\"lockTime\":" ++
    lockTime ++ "}"

/-- `each` of n-1, …, 0. The image has no list functions of the library that write this. -/
def times (each : Nat → String) : Nat → List String
  | 0 => []
  | n + 1 => each n :: times each n

def coins (n : Nat) : List String := times coin n

def reads (json : String) : Option (Except String Request) := (parseBytes? json.toUTF8).map Calls.readRequest

def isRead (json : String) : Bool := match reads json with | some (.ok _) => true | _ => false

/-- Refused because of what it says, not because it is no JSON. -/
def isRefused (json : String) : Bool := match reads json with | some (.error _) => true | _ => false

/-- Also refused if the text is not even JSON for this parser: fractions, exponents, numbers beyond 64 bits. -/
def notRead (json : String) : Bool := !isRead json

/-- A coin with one field written differently. -/
def coinWith (fields : String) : String := request ["{" ++ fields ++ "}"] [payment ()]

def goodCoin (txid vout sats change index : String) : String :=
  coinWith ("\"txid\":" ++ txid ++ ",\"vout\":" ++ vout ++ ",\"sats\":" ++ sats ++ ",\"change\":" ++ change ++
    ",\"index\":" ++ index)

def readOk (_ : Unit) : BaseIO Bool := do
  let id := "\"" ++ txid () ++ "\""
  if !isRead (goodCoin id "0" "1" "true" "0") then return false
  match reads (request [coin 7] [payment (), "{\"sats\":5,\"changeIndex\":9}"] "840000") with
  | some (.ok r) =>
    match r.inputs, r.outputs with
    | [i], [a, b] =>
      if i.vout != 7 || i.sats != 2100000000000000 || i.change || i.index != 0xFFFFFFFF || i.txid.size != 32 ||
        i.txid.get! 31 != 1 || a.sats != 1000 || b.sats != 5 || r.lockTime != 840000 then return false
      match a.dest, b.dest with
      | .script s, .change 9 => if s.size != 34 then return false
      | _, _ => return false
    | _, _ => return false
  | _ => return false
  return true

def strictOk (_ : Unit) : BaseIO Bool := do
  let id := "\"" ++ txid () ++ "\""
  -- hex: too short, too long, odd, not hex, not text
  let badIds := ["\"" ++ zeros 62 ++ "\"", "\"" ++ zeros 66 ++ "\"", "\"" ++ zeros 63 ++ "\"", "\"" ++ zeros 63 ++ "g\"", "1", "null"]
  if !badIds.all (fun bad => isRefused (goodCoin bad "0" "1" "true" "0")) then return false
  -- numbers: negative, a fraction, an exponent, a zero in front, too large for 64 bits, text, a boolean
  let badForAll := ["-1", "1.0", "1e3", "01", "18446744073709551616", "\"1\"", "true", "null"]
  let badNumbers := "4294967296" :: badForAll -- too large for 32 bits, but not for an amount
  if !badNumbers.all (fun bad => notRead (goodCoin id bad "1" "true" "0")) then return false
  if !badNumbers.all (fun bad => notRead (goodCoin id "0" "1" "true" bad)) then return false
  if !badForAll.all (fun bad => notRead (goodCoin id "0" bad "true" "0")) then return false
  if !badNumbers.all (fun bad => notRead (request [coin 0] [payment ()] bad)) then return false
  if !["0", "1", "\"true\"", "null"].all (fun bad => isRefused (goodCoin id "0" "1" bad "0")) then return false
  -- a field missing, doubled (alike or not), or unknown
  let all := "\"txid\":" ++ id ++ ",\"vout\":0,\"sats\":1,\"change\":true"
  if !isRefused (coinWith all) || !isRefused (coinWith (all ++ ",\"index\":0,\"index\":0")) ||
    !isRefused (coinWith (all ++ ",\"index\":0,\"sats\":2")) || !isRefused (coinWith (all ++ ",\"sats\":2")) ||
    !isRefused (coinWith (all ++ ",\"index\":0,\"note\":\"hello\"")) then return false
  -- outputs: neither, both, a script too long, no script at all
  let bad := ["{\"sats\":1}", "{\"script\":\"" ++ script () ++ "\",\"changeIndex\":0,\"sats\":1}",
    "{\"changeIndex\":0,\"changeIndex\":1,\"sats\":1}", "{\"script\":\"" ++ zeros 86 ++ "\",\"sats\":1}",
    "{\"script\":\"\",\"sats\":1}", "{\"address\":\"tb1q\",\"sats\":1}", "[]", "7"]
  if !bad.all (fun o => isRefused (request [coin 0] [o])) then return false
  -- the request itself
  return isRefused "{\"inputs\":[],\"outputs\":[]}" && isRefused "[]" &&
    isRefused "{\"inputs\":[],\"outputs\":[],\"lockTime\":0,\"inputs\":[]}" &&
    isRefused "{\"inputs\":{},\"outputs\":[],\"lockTime\":0}"

/-- 64 coins and five outputs, every number as long as it can be, fit into one slot of the ring. One more is
refused with a sentence, before any entry is read. -/
def limitsOk (_ : Unit) : BaseIO Bool := do
  let most := request (coins 64) [payment (), payment (), payment (), payment (), "{\"changeIndex\":4294967295,\"sats\":2100000000000000}"] "4294967295"
  let envelope := "{\"id\":18446744073709551615,\"name\":\"bitcoin.sign\",\"args\":}"
  if !isRead most || most.utf8ByteSize + envelope.utf8ByteSize > 16320 then return false
  match reads (request (coins 65) [payment ()]) with
  | some (.error why) => if why != "the payment has more than 64 inputs" then return false
  | _ => return false
  match reads (request (times (fun _ => "7") 65) [payment ()]) with
  | some (.error why) => if why != "the payment has more than 64 inputs" then return false
  | _ => return false
  return isRefused (request [coin 0] (times (fun _ => payment ()) 6))

def ask (name args : String) : BaseIO JVal := do
  match parseBytes? args.toUTF8 with
  | some v => Calls.handle name v
  | none => return .null

def refusedWith (code name args : String) : BaseIO Bool := do
  let r ← ask name args
  return r.fieldBool? "ok" == some false && r.fieldStr? "code" == some code && ((r.fieldStr? "message").getD "").length > 10

/-- The answers as the app reads them, for a wallet's whole life. -/
def answersOk (_ : Unit) : BaseIO Bool := do
  let _ ← bench ()
  let i ← ask "bitcoin.info" "{}"
  if i.fieldBool? "ok" != some true || i.fieldBool? "exists" != some false || i.fieldStr? "network" != some "signet" ||
    i.fieldBool? "busy" != some false || (i.field? "publicKey").isSome then return false
  let malformed := [("bitcoin.info", "{\"x\":1}"), ("bitcoin.create", "[]"), ("bitcoin.import", "{}"),
    ("bitcoin.import", "{\"words\":7}"), ("bitcoin.import", "{\"words\":\"a\",\"words\":\"b\"}"),
    ("bitcoin.sign", "{}"), ("bitcoin.result", "{\"ticket\":\"1\"}"), ("bitcoin.result", "{\"ticket\":-1}")]
  for (name, args) in malformed do
    if !(← refusedWith "malformed" name args) then return false
  if !(← refusedWith "noWallet" "bitcoin.sign" (CallsTest.request [coin 0] [payment ()])) ||
    !(← refusedWith "badWords" "bitcoin.import" "{\"words\":\"one two\"}") ||
    !(← refusedWith "unknownTicket" "bitcoin.result" "{\"ticket\":5}") ||
    !(← refusedWith "unknown" "bitcoin.words" "{}") then return false
  let some t := (← ask "bitcoin.import" ("{\"words\":\"" ++ about () ++ "\"}")).fieldUInt64? "ticket" | return false
  let result := ask "bitcoin.result" ("{\"ticket\":" ++ Nat.repr t.toNat ++ "}")
  if (← result).fieldStr? "state" != some "waiting" then return false
  if (← ask "bitcoin.info" "{}").fieldBool? "busy" != some true then return false
  approve t
  let r ← result
  if r.fieldStr? "state" != some "approved" || (r.field? "tx").isSome then return false
  let i ← ask "bitcoin.info" "{}"
  if i.fieldStr? "publicKey" != some aboutAccount || (i.fieldStr? "chainCode").map String.length != some 64 then return false
  -- a payment that the signer's own checks refuse: the reason reaches the app
  let r ← ask "bitcoin.sign" (CallsTest.request [coin 0] [])
  return r.fieldStr? "code" == some "badPayment" && ((r.fieldStr? "message").getD "").length > 20

end CallsTest

def callsOk (scratchBase : UInt64) : BaseIO Bool := do
  let failed ← SignerTest.firstFailure [("read", CallsTest.readOk), ("strict", CallsTest.strictOk),
    ("limits", CallsTest.limitsOk), ("answers", CallsTest.answersOk)]
  Console.println scratchBase (match failed with
    | some name => "QEMU BtcCalls    : FAIL " ++ name
    | none => "QEMU BtcCalls    : PASS")
  return failed.isNone

end SiloEl2.Btc
