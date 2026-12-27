import SiloEl2.Btc.Keys
import SiloEl2.Btc.View
import SiloEl2.Btc.Random
import SiloEl2.Drbg
import SiloEl2.TwoSlots
import SiloEl2.VaultStore

/-! # SiloEl2.Btc.Signer — the one request the vault is asking the person about

An app asks, the person answers on EL2's own screen, and the app reads what came of it. The first half of this
file decides: `next` says what an event makes of the state, and `order` what has to be done because of it. Both
are plain functions, and `Btc/SignerProofs.lean` says what holds of them for every sequence of events. The second
half does what `order` says (storage, signing, randomness) and has one function for each call in `DESIGN.md`.

The words and the entropy are ordinary bytes here. They are in the state only while the person is asked. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc

/-! # Deciding -/

/-- A payment that `check` accepted for the wallet `account`, with the review it made of it. -/
structure Proposal where
  account : Account
  plan : Plan
  review : Review
  checked : ∃ request, check (outputKey account) request = .ok (plan, review)

/-- What the person is asked. -/
inductive Ask where
  /-- Keep a new wallet, once its words have been written down. -/
  | create (entropy : ByteArray)
  /-- Keep the wallet whose words were typed in the app; `address` is its first receiving address. -/
  | restore (entropy : ByteArray) (address : String)
  | showWords (entropy : ByteArray)
  | erase (address : String)
  | sign (payment : Proposal)

/-- A signed transaction and its id. It can only be made by `finish`. -/
structure SignedTx where
  raw : ByteArray
  txid : ByteArray
  made : ∃ plan signatures, finish plan signatures = some (raw, txid)

/-- Why nothing came of a request that nobody declined. -/
inductive Failure where
  | notSaved
  /-- The storage failed, and failed again when the change was to be taken back. -/
  | unsure
  | notSigned
  /-- Nobody was asked: the request could not be drawn in full. -/
  | notShown

def Failure.message : Failure → String
  | .notSaved => "The vault could not save the change. Nothing was changed."
  | .unsure => "The storage failed. After a restart the change may be there or not. Keep the recovery words on paper, and try again."
  | .notSigned => "The vault could not sign the payment. Nothing was signed."
  | .notShown => "The vault could not show this request on its screen, so it did nothing."

/-- All that an app is ever told of a request that is over. There is no place in it for words, entropy or a key. -/
inductive Answer where
  /-- Done: created, restored, shown or erased. -/
  | approved
  | signed (tx : SignedTx)
  | declined
  | failed (why : Failure)

/-- What has to be done after an approval. -/
inductive Order where
  | keep (entropy : ByteArray)
  | forget
  | sign (payment : Proposal)

/-- Showing the words needs nothing more: they have been shown. -/
def Ask.order : Ask → Option Order
  | .create entropy => some (.keep entropy)
  | .restore entropy _ => some (.keep entropy)
  | .showWords _ => none
  | .erase _ => some .forget
  | .sign payment => some (.sign payment)

/-- A request on the vault's screen. -/
structure Asked where
  ticket : UInt64
  what : Ask
  /-- When it was made, in milliseconds. -/
  since : UInt64
  /-- The page on the screen now, counted from 0, and how many there are; 0 of 0 before the first is drawn. -/
  page : Nat := 0
  pages : Nat := 0
  /-- This many pages have been on the screen, from the first on without a gap. -/
  seen : Nat := 0

/-- Two minutes. -/
def patience : UInt64 := 120000

def Asked.late (a : Asked) (now : UInt64) : Bool := now - a.since >= patience

/-- The last page is on the screen, and every page has been. -/
def Asked.ready (a : Asked) : Bool := a.page + 1 == a.pages && a.seen == a.pages

/-- Page `page` of `pages` is on the screen now. If the number of pages is another than before, it is another
layout, and what was seen of the old one does not count. -/
def Asked.see (a : Asked) (page pages : Nat) : Asked :=
  let seen := if pages == a.pages then a.seen else 0
  { a with page := page, pages := pages, seen := if page == seen then seen + 1 else seen }

inductive State where
  | idle
  /-- The person is being asked. -/
  | asked (a : Asked)
  /-- Approved, and being done. -/
  | working (ticket : UInt64)
  /-- Over; the app has not read the answer yet. -/
  | finished (ticket : UInt64) (answer : Answer)

instance : Inhabited State := ⟨.idle⟩

inductive Event where
  | ask (ticket : UInt64) (what : Ask) (now : UInt64)
  /-- A page of the request's view was drawn. -/
  | shown (ticket : UInt64) (page pages : Nat)
  /-- A touch on a button of the page that is on the screen. -/
  | press (ticket : UInt64) (button : Button) (now : UInt64)
  | time (now : UInt64)
  /-- The person left: the screen slept, a hardware button, a restart, another guest. -/
  | leave
  /-- The request does not fit on the screen, or there is no screen. -/
  | cannotShow (ticket : UInt64)
  /-- What was ordered has been done, or has failed. -/
  | done (answer : Answer)
  /-- The app has read the answer. -/
  | read (ticket : UInt64)

def Asked.next (a : Asked) : Event → State
  | .shown ticket page pages => .asked (if ticket == a.ticket then a.see page pages else a)
  | .press ticket button now =>
    if ticket != a.ticket then .asked a
    else if a.late now then .finished a.ticket .declined
    else match button with
      | .decline => .finished a.ticket .declined
      | .approve =>
        if !a.ready then .asked a
        else if a.what.order.isSome then .working a.ticket
        else .finished a.ticket .approved
      | .next => .asked a
      | .back => .asked a
  | .time now => if a.late now then .finished a.ticket .declined else .asked a
  | .leave => .finished a.ticket .declined
  | .cannotShow ticket => if ticket == a.ticket then .finished a.ticket (.failed .notShown) else .asked a
  -- Another request while the person is being asked: it is refused as `busy`, and changes nothing.
  | .ask .. => .asked a
  | .done _ => .asked a
  | .read _ => .asked a

def next : State → Event → State
  | .asked a, e => a.next e
  | .idle, .ask ticket what now => .asked { ticket, what, since := now }
  -- An answer that nobody read gives way.
  | .finished .., .ask ticket what now => .asked { ticket, what, since := now }
  | .working ticket, .done answer => .finished ticket answer
  | .finished ticket answer, .read t => if t == ticket then .idle else .finished ticket answer
  | s, _ => s

/-- What the event makes necessary: something only if it is Approve, in time, on the last page of a request whose
every page was seen. -/
def order : State → Event → Option Order
  | .asked a, .press ticket .approve now =>
    if ticket == a.ticket && !a.late now && a.ready then a.what.order else none
  | _, _ => none

def State.busy : State → Bool
  | .asked _ => true
  | .working _ => true
  | _ => false

/-! ## What is shown -/

/-- The words in `text` from byte `i` on, after `word`, which holds the letters since the last space. -/
def splitWords (text : @& ByteArray) (i : Nat) (word : ByteArray) : Nat → List String
  | 0 => [(String.fromUTF8? word).getD ""]
  | left + 1 =>
    let c := if h : i < text.size then text[i]'h else 0x20
    if c == 0x20 then (String.fromUTF8? word).getD "" :: splitWords text (i + 1) (ByteArray.emptyWithCapacity 8) left
    else splitWords text (i + 1) (word.push c) left

/-- The words of a wallet, made from the entropy that is kept, so that no others can be shown for it. -/
def wordList (entropy : ByteArray) : List String :=
  match wordsOfEntropy entropy with
  | none => []
  | some words =>
    let text := words.toUTF8
    splitWords text 0 (ByteArray.emptyWithCapacity 8) text.size

def Ask.view : Ask → View
  | .create entropy => .words (wordList entropy) true
  | .restore entropy address => .restore (entropy.size / 4 * 3) address
  | .showWords entropy => .words (wordList entropy) false
  | .erase address => .erase address
  | .sign payment => .pay payment.review

/-! # Doing

Everything below runs in EL2, on one core at a time. -/

namespace Signer

/-- What the signer is given at start-up. -/
structure Host where
  store : IO.Ref VaultStore.Store
  isQemuVirt : Bool
  /-- Whether `save` can work at all. On the phone: whether a storage PIN is set, for its key seals the snapshot. -/
  canSave : BaseIO Bool
  /-- Makes the store last over a restart, and says whether it does. On the phone this writes the NV snapshot, with
  `savedField` in it, to both of its slots: then one bad slot costs no wallet, and what was in the store before is on
  the flash no more. -/
  save : BaseIO Bool

initialize hostRef : IO.Ref (Option Host) ← IO.mkRef none
initialize stateRef : IO.Ref State ← IO.mkRef .idle

/-- What became of the words an older build kept in the app's keychain or in the NV snapshot. -/
inductive Migration where
  /-- There was no text. -/
  | nothing
  /-- The vault had no wallet, and has this one now. -/
  | moved
  /-- The vault already has this wallet. -/
  | same
  /-- The vault has another wallet. -/
  | otherWallet
  /-- Not 12 or 24 valid words. -/
  | notWords
  /-- The vault's storage failed. -/
  | notStored
  deriving DecidableEq

/-- Whether the old copy may be removed: only if the vault has these words. In every other case it has to stay where
it is, and be reported. -/
def Migration.mayRemove : Migration → Bool
  | .moved => true
  | .same => true
  | _ => false

def Migration.message : Migration → String
  | .nothing => "no old wallet"
  | .moved => "old wallet moved into the vault"
  | .same => "old wallet is already in the vault"
  | .otherWallet => "old wallet kept: the vault has another one"
  | .notWords => "old wallet text kept: it is not 12 or 24 valid words"
  | .notStored => "old wallet kept: the vault's storage failed"

/-- Old text that the vault could not take over. It goes back into every snapshot as it came. -/
initialize oldTextRef : IO.Ref (Option (ByteArray × Migration)) ← IO.mkRef none

/-- To be called once, before any guest runs. A request that was pending is forgotten. -/
def init (host : Host) : BaseIO Unit := do
  hostRef.set (some host)
  stateRef.set .idle
  oldTextRef.set none

/-- Why a call is refused at once, before the person is asked anything. -/
inductive Refusal where
  | busy
  | noWallet
  | walletExists
  | noPin
  | oldText (why : Migration)
  | noRandomness
  | badWords
  | badPayment (why : String)
  | unknownTicket
  | storage

def Refusal.code : Refusal → String
  | .busy => "busy"
  | .noWallet => "noWallet"
  | .walletExists => "walletExists"
  | .noPin => "noPin"
  | .oldText _ => "oldText"
  | .noRandomness => "noRandomness"
  | .badWords => "badWords"
  | .badPayment _ => "badPayment"
  | .unknownTicket => "unknownTicket"
  | .storage => "storage"

def Refusal.message : Refusal → String
  | .busy => "The vault is asking about another request."
  | .noWallet => "The vault has no wallet."
  | .walletExists => "The vault already has a wallet."
  | .noPin => "Set a storage PIN first. Without one the phone cannot keep a wallet over a restart."
  | .oldText why => "The phone still has recovery text of an older version, which stays: " ++ why.message ++ "."
  | .noRandomness => "The phone's hardware gave no random numbers, so the vault made no new wallet. Try again."
  | .badWords => "These are not 12 or 24 valid recovery words."
  | .badPayment why => "The vault refused the payment: " ++ why ++ "."
  | .unknownTicket => "The vault does not know this request."
  | .storage => "The vault could not read its storage."

/-- A call of the app's: its answer, or why it is refused. `call.run` is a `BaseIO (Except Refusal α)`. -/
abbrev Call := ExceptT Refusal BaseIO

/-! ## Storage

One entry under an app id of EL2's own. `CapBroker.decodeManifest` refuses every manifest whose id begins with
`__el2_`, and so does `ServiceHvcs` for the ids that guests name. The name space is neither of the keychain's
(`kc:`) nor of the wrapped keys' (`keys`), so no function that serves guests would find the entry either. -/

def appId : String := "__el2_btc__"
def space : String := "wallet"
def entry : String := "entropy"

/-- The entropy that is kept, or `none` for no wallet. Storage that cannot be read is an error, never "no wallet". -/
def load (store : IO.Ref VaultStore.Store) : BaseIO (Except Refusal (Option ByteArray)) := do
  match ← VaultStore.get store appId space entry with
  | .ok e =>
    if e.value.size == 16 || e.value.size == 32 then return .ok (some e.value)
    -- `write` leaves an empty entry if it is interrupted between its two steps.
    else if e.value.size == 0 then return .ok none
    else return .error .storage
  | .error .notFound => return .ok none
  | .error _ => return .error .storage

/-- Makes `load` answer `wallet`, and looks whether it does. To forget, the entry is first replaced by an empty one
and then deleted: the store keeps the last two versions of a block, and neither may hold the old entropy. -/
def write (store : IO.Ref VaultStore.Store) (wallet : Option ByteArray) : BaseIO Bool := do
  let put ← VaultStore.put store appId space entry .wrappedKey (wallet.getD ByteArray.empty)
  match put, wallet with
  | .error _, _ => return false
  | .ok _, none =>
    match ← VaultStore.delete store appId space entry with
    | .ok _ => return true
    | .error _ => return false
  | .ok _, some entropy =>
    match ← load store with
    | .ok (some e) => return e == entropy
    | _ => return false

/-- Puts `new` in the place of `old` for good, or `old` back. What `TwoSlots.change` says of it is what the app is
told: "nothing was changed" only if that is known. -/
def replace (host : Host) (old new : Option ByteArray) : BaseIO Answer := do
  match ← TwoSlots.change (write host.store) host.save old new with
  | .done => return .approved
  | .undone => return .failed .notSaved
  | .unsure => return .failed .unsure

/-! ## Carrying out an order -/

/-- One signature for each coin, over its digest and with its own randomness. -/
def signCoins (secret : @& AccountSecret) (a : @& Account) : List Coin → List ByteArray → List ByteArray →
    Option (List ByteArray)
  | [], _, _ => some []
  | c :: coins, digest :: digests, aux :: auxs =>
    match signInput secret a c.change c.index digest aux with
    | none => none
    | some signature =>
      match signCoins secret a coins digests auxs with
      | none => none
      | some rest => some (signature :: rest)
  | _, _, _ => none

def sameAccount (a b : @& Account) : Bool := a.key33 == b.key33 && a.chain == b.chain

/-- The signatures of a payment by the wallet with this entropy, if it is still the wallet the payment was checked
for. -/
def signaturesOf (entropy : ByteArray) (p : @& Proposal) (aux : List ByteArray) : Option (List ByteArray) :=
  match accountOf entropy with
  | none => none
  | some (secret, a) =>
    if sameAccount a p.account then signCoins secret a p.plan.inputs (sighashes p.plan) aux else none

/-- The whole transaction or nothing. -/
def signedTx (plan : Plan) (signatures : List ByteArray) : Option SignedTx :=
  match h : finish plan signatures with
  | none => none
  | some (raw, txid) => some { raw, txid, made := ⟨plan, signatures, h⟩ }

/-- 32 fresh bytes for each of `n` inputs. BIP 340 is safe without them; `Drbg` is good enough here. -/
def freshAux : Nat → BaseIO (List ByteArray)
  | 0 => return []
  | n + 1 => return (← Drbg.fillBytes 32) :: (← freshAux n)

def carryOut (host : Host) : Order → BaseIO Answer
  | .keep entropy => do
    match ← load host.store with
    | .ok none => replace host none (some entropy)
    | _ => return .failed .notSaved
  | .forget => do
    match ← load host.store with
    | .ok old => replace host old none
    | .error _ => return .failed .notSaved
  | .sign p => do
    match ← load host.store with
    | .ok (some entropy) =>
      match (signaturesOf entropy p (← freshAux p.plan.inputs.length)).bind (signedTx p.plan) with
      | some tx => return .signed tx
      | none => return .failed .notSigned
    | _ => return .failed .notSigned

/-- The one place where the state changes: `next`, then what `order` says, then its answer. -/
def happen (e : Event) : BaseIO Unit := do
  let s ← stateRef.get
  stateRef.set (next s e)
  match order s e, ← hostRef.get with
  | some o, some host => stateRef.set (next (← stateRef.get) (.done (← carryOut host o)))
  | _, _ => return ()

/-! ## For the screen

The screen draws `currentView`, reports each page that is on the panel, then the buttons that were touched, each
with the ticket of the view it drew. When `currentTicket` is `none` it is done: overwrite the screen, then let the
guest run. -/

/-- The request that is on the vault's screen, if there is one. -/
def currentTicket : BaseIO (Option UInt64) := do
  match ← stateRef.get with
  | .asked a => return some a.ticket
  | _ => return none

/-- What to show. The words are made anew each time, so ask once for each request. -/
def currentView : BaseIO (Option View) := do
  match ← stateRef.get with
  | .asked a => return some a.what.view
  | _ => return none

/-- Page `page` (from 0) of `pages` has been drawn and is on the panel. -/
def pageShown (ticket : UInt64) (page pages : Nat) : BaseIO Unit := happen (.shown ticket page pages)

/-- A touch on a button of the page last reported. Approve on the last page does the work before it returns: about
one key derivation, and a signature for each input. `next` and `back` change nothing here; the screen turns the page. -/
def press (ticket : UInt64) (button : Button) : BaseIO Unit := do happen (.press ticket button (← Hal.timeMs))

/-- The person left, or something else needs the screen: a request that is being asked is declined. -/
def leave : BaseIO Unit := happen .leave

/-- To be called now and then while the screen is up: after two minutes the request is declined. -/
def tick : BaseIO Unit := do happen (.time (← Hal.timeMs))

/-- The request cannot be drawn: it fails, and nobody was asked. -/
def cannotShow (ticket : UInt64) : BaseIO Unit := happen (.cannotShow ticket)

/-! ## For the app: the calls in `DESIGN.md` -/

structure Info where
  /-- `none`: there is no wallet. -/
  account : Option Account
  /-- The person is being asked. -/
  busy : Bool

def getHost : Call Host := do
  match ← hostRef.get with
  | some host => return host
  | none => throw .storage

def isBusy : BaseIO Bool := do
  tick
  return (← stateRef.get).busy

/-- The host, if the person is not being asked something already. -/
def free : Call Host := do
  if ← isBusy then throw .busy
  getHost

def stored (host : Host) : Call (Option ByteArray) := ExceptT.mk (load host.store)

/-- The entropy and the account of the wallet there is. -/
def wallet (host : Host) : Call (ByteArray × Account) := do
  match ← stored host with
  | none => throw .noWallet
  | some entropy =>
    match publicAccountOf entropy with
    | none => throw .storage
    | some account => return (entropy, account)

/-- The first receiving address, by which a person knows a wallet. -/
def firstAddress (a : Account) : String :=
  match outputKey a false 0 with
  | none => ""
  | some key => (addressOf (Tx.ofBytes (0x51 :: 0x20 :: Tx.bytes key))).getD ""

/-- Puts a question to the person. The ticket is a random number below 2⁵³, which any JSON reader keeps whole. -/
def ask (what : Ask) : Call UInt64 := do
  let ticket := (← Drbg.nextUInt64) >>> 11
  happen (.ask ticket what (← Hal.timeMs))
  return ticket

/-- `bitcoin.info` -/
def info : Call Info := do
  let host ← getHost
  let busy ← isBusy
  match ← stored host with
  | none => return { account := none, busy }
  | some entropy =>
    match publicAccountOf entropy with
    | none => throw .storage
    | some account => return { account := some account, busy }

/-- The host, if the vault can take in a wallet: it has none, nothing older is waiting, and it can keep one. -/
def freeForWallet : Call Host := do
  let host ← free
  if (← stored host).isSome then throw .walletExists
  if let some (_, why) ← oldTextRef.get then throw (.oldText why)
  if !(← host.canSave) then throw .noPin
  return host

/-- `bitcoin.create`: a new wallet of 12 words, kept only once the person has confirmed them. -/
def create : Call UInt64 := do
  let host ← freeForWallet
  match ← Random.hardwareBytes host.isQemuVirt with
  | none => throw .noRandomness
  | some bytes => ask (.create (bytes.extract 0 16))

/-- `bitcoin.import`: 12 or 24 words, as typed. -/
def importWords (words : String) : Call UInt64 := do
  let _ ← freeForWallet
  match entropyOfWords words with
  | none => throw .badWords
  | some entropy =>
    match publicAccountOf entropy with
    | none => throw .badWords
    | some account => ask (.restore entropy (firstAddress account))

/-- `bitcoin.showWords` -/
def showWords : Call UInt64 := do
  let (entropy, _) ← wallet (← free)
  ask (.showWords entropy)

/-- `bitcoin.erase` -/
def erase : Call UInt64 := do
  let (_, account) ← wallet (← free)
  ask (.erase (firstAddress account))

/-- The payment and its review, or why `check` refuses it. -/
def propose (account : Account) (request : Request) : Except Refusal Proposal :=
  match h : check (outputKey account) request with
  | .error why => .error (.badPayment why)
  | .ok (plan, review) => .ok { account, plan, review, checked := ⟨request, h⟩ }

/-- `bitcoin.sign` -/
def sign (request : Request) : Call UInt64 := do
  let (_, account) ← wallet (← free)
  match propose account request with
  | .error why => throw why
  | .ok payment => ask (.sign payment)

/-- `bitcoin.result`: `none` while the person is being asked, then the answer, once. -/
def result (ticket : UInt64) : Call (Option Answer) := do
  tick
  match ← stateRef.get with
  | .asked a => if a.ticket == ticket then return none else throw .unknownTicket
  | .working t => if t == ticket then return none else throw .unknownTicket
  | .finished t answer =>
    if t != ticket then throw .unknownTicket
    happen (.read ticket)
    return some answer
  | .idle => throw .unknownTicket

/-! ## For start-up and for the NV snapshot -/

/-- The words of the wallet; `none` if there is no wallet. Never for a guest. -/
def savedWords : Call (Option ByteArray) := do
  match ← stored (← getHost) with
  | none => return none
  | some entropy =>
    match wordsOfEntropy entropy with
    | none => throw .storage
    | some words => return some words.toUTF8

/-- Moves the old text `signet_mnemonic` into the vault. This does not call `save`: text that comes from the NV
snapshot is on the flash already, and `savedWords` puts it back there. -/
def migrate (old : ByteArray) : BaseIO Migration := do
  if old.size == 0 then return .nothing
  match (String.fromUTF8? old).bind entropyOfWords, ← hostRef.get with
  | none, _ => return .notWords
  | _, none => return .notStored
  | some entropy, some host =>
    match ← load host.store with
    | .error _ => return .notStored
    | .ok (some e) => return if e == entropy then .same else .otherWallet
    | .ok none => return if ← write host.store (some entropy) then .moved else .notStored

/-- `migrate`, and remembers text that the vault could not take over, so that no snapshot loses it. -/
def adopt (old : ByteArray) : BaseIO Migration := do
  let what ← migrate old
  oldTextRef.set (if what.mayRemove || what == .nothing then none else some (old, what))
  return what

/-- What belongs in the snapshot's `signetMnemonic` field: the words, or the old text, or nothing. If this is refused,
no snapshot may be written, for it would lose a wallet. Never for a guest. -/
def savedField : Call ByteArray := do
  match ← savedWords, ← oldTextRef.get with
  | none, none => return ByteArray.empty
  | some words, none => return words
  | none, some (old, _) => return old
  -- Two wallets and one field.
  | some _, some _ => throw .storage

end Signer
end SiloEl2.Btc
