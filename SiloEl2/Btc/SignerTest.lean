import SiloEl2.Btc.KeysTest
import SiloEl2.Btc.Signer
import SiloEl2.Btc.TxTest

/-! # SiloEl2.Btc.SignerTest — the signer from the call of an app to the signed transaction

With the real storage (its RAM form), keys and transactions; only the screen and the clock's two minutes are
played. The words are `abandon … about`, whose signet keys `KeysTest` knows. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc
namespace SignerTest
open Signer

def about (_ : Unit) : String :=
  "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about"

/-- Another wallet: BIP 39's words for the entropy 7f7f…7f. -/
def legal (_ : Unit) : String := "legal winner thank year wave sausage worth useful legal winner thank yellow"

def aboutAccount : String := "02cfbd7100311e0e85844c3738728314394eb8302a6b5070d692e41b14ba818090"

/-! ## Playing the person -/

/-- A vault with nothing in it, whose `save` counts its calls and fails as often as told to. -/
structure Bench where
  host : Host
  blocks : IO.Ref (List (UInt64 × ByteArray))
  saves : IO.Ref Nat
  /-- So many of the next saves fail. -/
  broken : IO.Ref Nat
  hasPin : IO.Ref Bool

def bench (_ : Unit) : BaseIO Bench := do
  let (backend, blocks) ← VaultStore.mkRamBackend
  let store ← VaultStore.init backend
  let _ ← VaultStore.unlock store 1 2 3 4
  let saves ← IO.mkRef 0
  let broken ← IO.mkRef 0
  let hasPin ← IO.mkRef true
  let save := do
    saves.set ((← saves.get) + 1)
    let left ← broken.get
    broken.set (left - 1)
    return left == 0
  let host : Host := { store, isQemuVirt := true, canSave := hasPin.get, save }
  Signer.init host
  return { host, blocks, saves, broken, hasPin }

/-- The ticket, or 0 (which `ask` gives once in 2⁵³ times) if the call was refused. -/
def ticketOf (call : Call UInt64) : BaseIO UInt64 := do
  match ← call.run with
  | .ok ticket => return ticket
  | .error _ => return 0

def refusedAs {α : Type} (code : String) (call : Call α) : BaseIO Bool := do
  match ← call.run with
  | .ok _ => return false
  | .error why => return why.code == code

/-- Draws the pages up to `page`, one after the other. -/
def turnTo (ticket : UInt64) (pages : Nat) : (page : Nat) → BaseIO Unit
  | 0 => pageShown ticket 0 pages
  | page + 1 => do turnTo ticket pages page; pageShown ticket (page + 1) pages

/-- Reads all of three pages and approves. -/
def approve (ticket : UInt64) : BaseIO Unit := do
  turnTo ticket 3 2
  press ticket .approve

def isWaiting (ticket : UInt64) : BaseIO Bool := do
  match ← (result ticket).run with
  | .ok none => return true
  | _ => return false

def answers (ticket : UInt64) (good : Answer → Bool) : BaseIO Bool := do
  match ← (result ticket).run with
  | .ok (some answer) => return good answer
  | _ => return false

def isApproved : Answer → Bool | .approved => true | _ => false
def isDeclined : Answer → Bool | .declined => true | _ => false
def notSaved : Answer → Bool | .failed .notSaved => true | _ => false
def isUnsure : Answer → Bool | .failed .unsure => true | _ => false

/-- The public key `info` gives; "" for no wallet, and `none` if `info` is refused. -/
def keyOf : BaseIO (Option ByteArray) := do
  match ← info.run with
  | .ok i => return some (match i.account with | some a => a.key33 | none => ByteArray.empty)
  | .error _ => return none

def hasAbout (_ : Unit) : BaseIO Bool := return (← keyOf) == some (KeysTest.hex aboutAccount)
def hasNone (_ : Unit) : BaseIO Bool := return (← keyOf) == some ByteArray.empty

/-- A vault with the wallet `abandon … about`, imported and approved. -/
def withAbout (_ : Unit) : BaseIO Bench := do
  let b ← bench ()
  approve (← ticketOf (importWords (about ())))
  return b

/-- Goes through the steps up to the first that fails. -/
def all : List (BaseIO Bool) → BaseIO Bool
  | [] => return true
  | step :: rest => do if ← step then all rest else return false

/-! ## A payment -/

/-- Two coins of the wallet, one of them change, to a stranger and back to the wallet. -/
def request (_ : Unit) : Request :=
  { inputs := [TxTest.coin 1 60000, { TxTest.coin 2 50000 with change := true, index := 3 }],
    outputs := [TxTest.pay 70000, ⟨.change 4, 39000⟩], lockTime := 840000 }

/-- The signatures in a transaction with `n` inputs: 64 bytes each, before the lock time, with two bytes ahead. -/
def signaturesIn (raw : ByteArray) : Nat → List ByteArray
  | 0 => []
  | n + 1 =>
    let start := raw.size - 4 - 66 * (n + 1) + 2
    raw.extract start (start + 64) :: signaturesIn raw n

def eachSigned (account : Account) : List Coin → List ByteArray → List ByteArray → Bool
  | [], [], [] => true
  | c :: coins, digest :: digests, signature :: signatures =>
    (match outputKey account c.change c.index with
      | some key => SecpCt.verify signature digest key
      | none => false) && eachSigned account coins digests signatures
  | _, _, _ => false

/-- `tx` is `request` for the wallet's account and nothing else, with a valid signature on every input. -/
def isPayment (account : Account) (tx : SignedTx) : Bool :=
  match check (outputKey account) (request ()) with
  | .error _ => false
  | .ok (plan, _) =>
    let signatures := signaturesIn tx.raw plan.inputs.length
    eachSigned account plan.inputs (sighashes plan) signatures &&
      (match finish plan signatures with
        | some (raw, txid) => raw == tx.raw && txid == tx.txid
        | none => false)

def isPaymentAnswer : Answer → Bool
  | .signed tx => match publicAccountOf KeysTest.zero16 with | some a => isPayment a tx | none => false
  | _ => false

/-- The view is the review of `request`. -/
def showsPayment (_ : Unit) : BaseIO Bool := do
  match ← currentView with
  | some (.pay r) =>
    return r.feeSats == 1000 && r.changeSats == 39000 && r.totalIn == 110000 && r.lockTime == 840000 &&
      (match r.payments with | [p] => p.sats == 70000 | _ => false)
  | _ => return false

/-! ## The tests -/

/-- Words of a new wallet: shown, confirmed, kept, and the same when they are asked for again. -/
def createOk (_ : Unit) : BaseIO Bool := do
  let b ← bench ()
  if !(← hasNone ()) then return false
  let t ← ticketOf create
  let words ← match ← currentView with
    | some (.words words true) => pure words
    | _ => pure []
  if words.length != 12 || !(← isWaiting t) then return false
  -- nothing is kept before the words are confirmed
  if !(← hasNone ()) || (← b.saves.get) != 0 then return false
  approve t
  if !(← answers t isApproved) || (← hasNone ()) || (← b.saves.get) != 1 then return false
  if !(← refusedAs "walletExists" create) then return false
  let t ← ticketOf showWords
  match ← currentView with
  | some (.words again false) => if again != words then return false
  | _ => return false
  approve t
  if !(← answers t isApproved) then return false
  match ← savedWords.run with
  | .ok (some text) => return text == (" ".intercalate words).toUTF8
  | _ => return false

/-- Info, sign, result: the transaction is the one that was shown, and its answer is given once. -/
def signOk (_ : Unit) : BaseIO Bool := do
  let _ ← withAbout ()
  if !(← hasAbout ()) then return false
  let t ← ticketOf (sign (request ()))
  if !(← showsPayment ()) || !(← isWaiting t) then return false
  approve t
  if (← currentTicket).isSome then return false
  all [answers t isPaymentAnswer, refusedAs "unknownTicket" (result t), hasAbout ()]

/-- What `check` refuses never reaches the screen, and neither does a payment without a wallet. -/
def badPaymentOk (_ : Unit) : BaseIO Bool := do
  let _ ← bench ()
  if !(← refusedAs "noWallet" (sign (request ()))) then return false
  let _ ← withAbout ()
  if !(← refusedAs "badPayment" (sign { request () with lockTime := 500000000 })) then return false
  return (← currentTicket).isNone

/-- Each way to say no ends the request, and changes nothing. -/
def declineOk (_ : Unit) : BaseIO Bool := do
  let _ ← withAbout ()
  let t ← ticketOf (sign (request ()))
  press t .decline
  if !(← answers t isDeclined) then return false
  -- on the last page, everything read
  let t ← ticketOf erase
  turnTo t 3 2
  press t .decline
  if !(← answers t isDeclined) || !(← hasAbout ()) then return false
  let t ← ticketOf erase
  leave
  if !(← answers t isDeclined) then return false
  -- after it is over, Approve does nothing
  let t ← ticketOf erase
  leave
  approve t
  all [answers t isDeclined, hasAbout ()]

/-- Two minutes end it: by the clock alone, and against an Approve that comes too late. -/
def timeoutOk (_ : Unit) : BaseIO Bool := do
  let _ ← withAbout ()
  let t ← ticketOf erase
  let now ← Hal.timeMs
  happen (.time (now + patience - 10000))
  if !(← isWaiting t) then return false
  happen (.time (now + patience))
  if !(← answers t isDeclined) then return false
  let t ← ticketOf erase
  turnTo t 3 2
  happen (.press t .approve ((← Hal.timeMs) + patience))
  all [answers t isDeclined, hasAbout ()]

/-- Approve counts only on the last page, with all pages seen, for the request on the screen. -/
def wrongPageOk (_ : Unit) : BaseIO Bool := do
  let _ ← withAbout ()
  let t ← ticketOf erase
  -- before anything was drawn, and on the first and the second page
  press t .approve
  pageShown t 0 3; press t .approve
  pageShown t 1 3; press t .approve
  if !(← isWaiting t) then return false
  -- the last page, but of another layout; and for another request
  pageShown t 3 4; press t .approve
  turnTo (t + 1) 3 2; press t .approve; press (t + 1) .approve
  if !(← isWaiting t) then return false
  -- the last page without the second
  pageShown t 0 3; pageShown t 2 3; press t .approve
  if !(← isWaiting t) then return false
  -- back to the first page after the last
  turnTo t 3 2; pageShown t 0 3; press t .approve
  if !(← isWaiting t) || !(← hasAbout ()) then return false
  pageShown t 2 3; press t .approve
  all [answers t isApproved, hasNone ()]

/-- One request at a time; the one that is asked stays as it is. An answer that nobody read blocks nothing. -/
def busyOk (_ : Unit) : BaseIO Bool := do
  let _ ← withAbout ()
  let t ← ticketOf (sign (request ()))
  let busy ← match ← info.run with
    | .ok i => pure i.busy
    | .error _ => pure false
  if !busy || !(← refusedAs "busy" erase) || !(← refusedAs "busy" create) || !(← refusedAs "busy" showWords) ||
      !(← refusedAs "busy" (importWords (about ()))) || !(← refusedAs "busy" (sign (request ()))) then return false
  if !(← showsPayment ()) || (← currentTicket) != some t then return false
  approve t
  let new ← ticketOf erase
  if !(← refusedAs "unknownTicket" (result t)) || !(← isWaiting new) then return false
  press new .decline
  answers new isDeclined

/-- After erasing there is no wallet, a new one can be imported, and no sealed block of the old one is left. -/
def eraseOk (_ : Unit) : BaseIO Bool := do
  let b ← withAbout ()
  let before ← b.blocks.get
  let t ← ticketOf erase
  approve t
  if !(← answers t isApproved) || !(← hasNone ()) || (← b.saves.get) != 2 then return false
  if !noneLeft before (← b.blocks.get) then return false
  if !(← refusedAs "noWallet" erase) || !(← refusedAs "noWallet" showWords) then return false
  approve (← ticketOf (importWords (legal ())))
  return !(← hasNone ()) && !(← hasAbout ())
where
  isIn (block : ByteArray) : List (UInt64 × ByteArray) → Bool
    | [] => false
    | (_, x) :: t => x == block || isIn block t
  noneLeft (before after : List (UInt64 × ByteArray)) : Bool :=
    match before with
    | [] => true
    | (_, x) :: t => !isIn x after && noneLeft t after

/-- Good words are shown by number and address; bad ones are refused at once. -/
def importOk (_ : Unit) : BaseIO Bool := do
  let _ ← bench ()
  if !(← refusedAs "badWords" (importWords "")) then return false
  if !(← refusedAs "badWords" (importWords (about () ++ " about"))) then return false
  -- twelve words of the list, but the wrong last one
  if !(← refusedAs "badWords" (importWords (" ".intercalate
      ["legal", "winner", "thank", "year", "wave", "sausage", "worth", "useful", "legal", "winner", "thank", "year"])))
    then return false
  let t ← ticketOf (importWords (about ()))
  let key := KeysTest.hex "3b82b2b2a9185315da6f80da5f06d0440d8a5e1457fa93387c2d919c86ec8786"
  let good ← match ← currentView with
    | some (.restore 12 address) => pure (addressOf (KeysTest.hex "5120" ++ key) == some address)
    | _ => pure false
  if !good || !(← hasNone ()) then return false
  approve t
  all [answers t isApproved, hasAbout (), refusedAs "walletExists" (importWords (about ()))]

/-- A create and an erase of which so many saves fail: what was there is still there. -/
def failing (failures : Nat) (says : Answer → Bool) : BaseIO Bool := do
  let b ← bench ()
  b.broken.set failures
  let t ← ticketOf create
  approve t
  if !(← answers t says) || !(← hasNone ()) || (← b.saves.get) != 2 then return false
  let b ← withAbout ()
  b.broken.set failures
  let t ← ticketOf erase
  approve t
  return (← answers t says) && (← hasAbout ()) && (← b.saves.get) == 3

/-- Storage that fails. "Nothing was changed" is said only if the old state could be written again; otherwise the answer
is that nobody knows. -/
def brokenOk (_ : Unit) : BaseIO Bool := do
  if !(← failing 1 notSaved) || !(← failing 2 isUnsure) then return false
  -- a store that cannot be read is not a vault without a wallet
  let b ← withAbout ()
  let locked ← VaultStore.init (← VaultStore.mkRamBackend).1
  Signer.init { b.host with store := locked }
  if (← migrate (about ()).toUTF8) != .notStored then return false
  all [refusedAs "storage" info, refusedAs "storage" create, refusedAs "storage" savedWords]

def migrateOk (_ : Unit) : BaseIO Bool := do
  let b ← bench ()
  if (← migrate ByteArray.empty) != .nothing || (← migrate "not a wallet".toUTF8) != .notWords ||
    (← migrate (ByteArray.mk #[0xff, 0xfe])) != .notWords || !(← hasNone ()) then return false
  if (← migrate (about ()).toUTF8) != .moved || !(← hasAbout ()) then return false
  if (← migrate (about ()).toUTF8) != .same || (← migrate (legal ()).toUTF8) != .otherWallet then return false
  -- the text may go only if the vault has its words
  return (← hasAbout ()) && (← b.saves.get) == 0 && Migration.moved.mayRemove && Migration.same.mayRemove &&
    !Migration.otherWallet.mayRemove && !Migration.notWords.mayRemove && !Migration.notStored.mayRemove

/-- Text that the vault cannot take over goes back into every snapshot as it came, and no new wallet takes its place. -/
def oldTextOk (_ : Unit) : BaseIO Bool := do
  let _ ← bench ()
  let field (text : ByteArray) : BaseIO Bool := do
    match ← savedField.run with
    | .ok f => return f == text
    | .error _ => return false
  if !(← field ByteArray.empty) then return false
  let old := "fifteen words of another kind".toUTF8
  if (← adopt old) != .notWords || !(← field old) then return false
  if !(← refusedAs "oldText" create) || !(← refusedAs "oldText" (importWords (about ()))) then return false
  -- once the text is one the vault can read, it is the vault's
  if (← adopt (about ()).toUTF8) != .moved || !(← field (about ()).toUTF8) || !(← hasAbout ()) then return false
  -- two wallets and one field: no snapshot
  if (← adopt (legal ()).toUTF8) != .otherWallet || !(← refusedAs "storage" savedField) then return false
  -- a snapshot without a wallet leaves the vault's alone
  if (← adopt ByteArray.empty) != .nothing then return false
  all [hasAbout (), field (about ()).toUTF8]

/-- Without a storage PIN nothing outlives a restart, so no wallet is made. -/
def noPinOk (_ : Unit) : BaseIO Bool := do
  let b ← bench ()
  b.hasPin.set false
  if !(← refusedAs "noPin" create) || !(← refusedAs "noPin" (importWords (about ()))) then return false
  if (← currentTicket).isSome || !(← hasNone ()) then return false
  b.hasPin.set true
  approve (← ticketOf (importWords (about ())))
  hasAbout ()

/-- A request that cannot be drawn fails; it is neither declined nor done. -/
def cannotShowOk (_ : Unit) : BaseIO Bool := do
  let _ ← withAbout ()
  let t ← ticketOf erase
  cannotShow (t + 1)
  if !(← isWaiting t) then return false
  cannotShow t
  all [answers t (fun | .failed .notShown => true | _ => false), hasAbout ()]

/-! ## Randomness: the counting -/

/-- A source that gives the numbers of `script` one after the other, then nothing. -/
def played (script : IO.Ref (List UInt64)) : BaseIO (List UInt64) := do
  match ← script.get with
  | [] => return []
  | x :: t => script.set t; return [x]

def collects (script : List UInt64) : BaseIO Bool := do
  let source ← IO.mkRef script
  return (← Random.collect Random.goodChallenge (played source) 8 [] 12).isSome

def randomOk (_ : Unit) : BaseIO Bool := do
  -- eight good answers, also with four bad ones among them; but not seven, however often they are repeated
  if !(← collects [1, 2, 3, 4, 5, 6, 7, 8]) then return false
  if !(← collects [1, 0, 2, 3, 0xFFFFFFFFFFFF, 4, 5, 5, 6, 7, 0x9F7F01020304, 8]) then return false
  if ← collects [1, 2, 3, 4, 5, 6, 7, 7, 6, 5, 4, 3, 2, 1, 8] then return false
  if (← collects [1, 2, 3, 4, 5, 6, 7]) || (← collects []) then return false
  if Random.goodWord 0 || Random.goodWord 0xFFFFFFFFFFFFFFFF || !Random.goodWord 1 then return false
  -- the firmware's "not supported" in both widths, too old a version, no such function, and a good answer
  if Random.hasGenerator 0xFFFFFFFFFFFFFFFF 0 || Random.hasGenerator 0xFFFFFFFF 0 || Random.hasGenerator 0xFFFF 0 ||
    Random.hasGenerator 0x10000 0xFFFFFFFF || Random.hasGenerator 0 0 || !Random.hasGenerator 0x10000 0 then
    return false
  if (Random.wordsOf 0xFFFFFFFFFFFFFFFD 1 2 3).length != 0 || (Random.wordsOf 0 1 2 3).length != 3 then return false
  -- the hash depends on the answers and on `Drbg`
  let z := KeysTest.zero32
  if Random.mix [1] z == Random.mix [2] z || Random.mix [1] z == Random.mix [1] KeysTest.zero16 then return false
  match ← Random.hardwareBytes true, ← Random.hardwareBytes true with
  | some a, some b => return a.size == 32 && b.size == 32 && a != b
  | _, _ => return false

/-- The first test that fails, or none. -/
def firstFailure : List (String × (Unit → BaseIO Bool)) → BaseIO (Option String)
  | [] => return none
  | (name, test) :: rest => do if ← test () then firstFailure rest else return some name

end SignerTest

def signerOk (scratchBase : UInt64) : BaseIO Bool := do
  let start ← Hal.timeMs
  let failed ← SignerTest.firstFailure [("random", SignerTest.randomOk), ("create", SignerTest.createOk),
    ("sign", SignerTest.signOk), ("bad payment", SignerTest.badPaymentOk), ("decline", SignerTest.declineOk),
    ("timeout", SignerTest.timeoutOk), ("wrong page", SignerTest.wrongPageOk), ("busy", SignerTest.busyOk),
    ("erase", SignerTest.eraseOk), ("import", SignerTest.importOk), ("broken storage", SignerTest.brokenOk),
    ("migrate", SignerTest.migrateOk), ("old text", SignerTest.oldTextOk), ("no PIN", SignerTest.noPinOk),
    ("cannot show", SignerTest.cannotShowOk)]
  match failed with
  | some name =>
    Console.puts scratchBase "QEMU BtcSigner   : FAIL "
    Console.println scratchBase name
  | none =>
    Console.puts scratchBase "QEMU BtcSigner   : PASS (15 tests: create, sign, decline, erase, import, migrate...) ms="
    Console.putDec scratchBase ((← Hal.timeMs) - start)
    Console.println scratchBase ""
  return failed.isNone

end SiloEl2.Btc
