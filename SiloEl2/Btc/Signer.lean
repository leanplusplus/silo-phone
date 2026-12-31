import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Drbg
import SiloEl2.VaultStore
import SiloEl2.Btc.Keys
import SiloEl2.Btc.Tx
import SiloEl2.Btc.Random
import SiloEl2.Btc.View

/-! # SiloEl2.Btc.Signer — EL2 Bitcoin wallet state machine, storage, cap & `PayIntent`

Holds recovery entropy strictly inside `VaultStore.__el2.btc` (never exposed to EL1), supports
independent `mainnet` (`m/86'/0'/0'`, `bc1p...`) and `signet` (`m/86'/1'/0'`, `tb1p...`) wallets,
enforces a hard **200,000 sat** per-transaction mainnet spend cap (`totalIn - changeSats <= 200_000`),
refuses real-silicon mainnet operations when Boot PIN is locked (`!NvConfig.isRootSecretSet`), and
refuses `lockTime >= 500_000_000`.

Every operation that creates, restores, reveals, erases, or signs queues a single `View` for
`SiloEl2.Btc.Screen` (EL2-owned OLED + physical touch). No answer to EL1 ever contains words,
private keys, or nonces. -/

set_option compiler.extract_closed false

namespace SiloEl2
namespace Btc
namespace Signer

/-- Default hard per-transaction EL2 spend cap on Bitcoin mainnet (payment outputs + fee). -/
def defaultMainnetMaxTxSats : UInt64 := 200_000

/-- Reserved `VaultStore.__el2.btc` namespace and per-network keys. -/
def btcVaultNs : String := "btc"

def btcVaultKey : Network → String
  | .mainnet => "entropy_mainnet"
  | .signet  => "entropy_signet"

/-- Maximum `lockTime` accepted (block heights `< 500_000_000`; timestamps refused). -/
def maxLockTimeBlock : UInt32 := 500_000_000

/-- Active hardware KEK slot (currently `none` while Trusty KeyMint storage proxy is offline;
    upgradable to `some hwKek32` once KeyMint/Titan M2 sealing is enabled). -/
initialize hwKekRef : IO.Ref (Option ByteArray) ← IO.mkRef none

/-- Dedicated VaultStore handle injected by `CapBroker` / `Core` / self-tests. -/
initialize storeRefOpt : IO.Ref (Option (IO.Ref VaultStore.Store)) ← IO.mkRef none

/-- Dirty flag set whenever wallet state changes in `VaultStore.__el2.btc` so `Core` persists
    to Boot-PIN-encrypted `SILO_NV2`. -/
initialize btcDirtyRef : IO.Ref Bool ← IO.mkRef false

/-- Injected by `NvConfig` (`setRootSecret`/`clearRootSecret`) to break import cycle:
    true when Boot PIN has unlocked `SILO_NV2` root key material on real silicon. -/
initialize pinUnlockedRef : IO.Ref Bool ← IO.mkRef false

def setPinUnlocked (unlocked : Bool) : BaseIO Unit :=
  pinUnlockedRef.set unlocked

def isPinUnlocked : BaseIO Bool :=
  pinUnlockedRef.get

def setStoreRef (sr : IO.Ref VaultStore.Store) : BaseIO Unit :=
  storeRefOpt.set (some sr)

def setHwKek (kek? : Option ByteArray) : BaseIO Unit :=
  hwKekRef.set kek?

def takeDirty : BaseIO Bool := do
  let d ← btcDirtyRef.get
  if d then btcDirtyRef.set false
  return d

def networkOfStr? (s : String) : Option Network :=
  if s == "mainnet" then some .mainnet
  else if s == "signet" then some .signet
  else none

private def wipeBytes (b : ByteArray) : ByteArray :=
  if b.size == 0 then b else wiped b.size b

private def hexDigit (n : UInt8) : Char :=
  let v := (n &&& 0x0F).toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

def bytesToHex (b : @& ByteArray) : String := Id.run do
  let mut out := ""
  for i in [:b.size] do
    let v := b.get! i
    out := out.push (hexDigit (v >>> 4))
    out := out.push (hexDigit (v &&& 0x0F))
  return out

private def copyBytes (b : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [:b.size] do
    out := out.push (b.get! i)
  return out

private def loadEntropy (sr : IO.Ref VaultStore.Store) (net : Network) :
    BaseIO (Option ByteArray) := do
  let kek ← hwKekRef.get
  match ← VaultStore.getEl2Btc sr btcVaultNs (btcVaultKey net) kek with
  | .ok ent =>
    if ent.size == 16 || ent.size == 32 then return some ent else return none
  | .error _ => return none

private def saveEntropy (sr : IO.Ref VaultStore.Store) (net : Network) (ent : @& ByteArray) :
    BaseIO (Except String Unit) := do
  if ent.size != 16 && ent.size != 32 then return .error "invalid entropy length"
  let kek ← hwKekRef.get
  match ← VaultStore.putEl2Btc sr btcVaultNs (btcVaultKey net) kek ent with
  | .ok () =>
    btcDirtyRef.set true
    return .ok ()
  | .error _ => return .error "vault write failed"

private def deleteEntropy (sr : IO.Ref VaultStore.Store) (net : Network) :
    BaseIO (Except String Unit) := do
  match ← VaultStore.deleteEl2Btc sr btcVaultNs (btcVaultKey net) with
  | .ok _ =>
    btcDirtyRef.set true
    return .ok ()
  | .error _ => return .error "vault delete failed"

/-- Exports sealed entropy for Boot-PIN-encrypted `SILO_NV2` persistence (`(mainnetEnt, signetEnt)`). -/
def exportPersistEntropies (sr : IO.Ref VaultStore.Store) : BaseIO (ByteArray × ByteArray) := do
  let empty := ByteArray.emptyWithCapacity 0
  let m := (← loadEntropy sr .mainnet).getD empty
  let s := (← loadEntropy sr .signet).getD empty
  return (m, s)

/-- Restores entropy from Boot-PIN-encrypted `SILO_NV2` into `VaultStore.__el2.btc`, migrating any
    legacy plaintext `signetMnemonic` into sealed signet entropy when no signet wallet exists yet. -/
def importPersistEntropies (sr : IO.Ref VaultStore.Store)
    (mainnetEnt signetEnt legacySignetMnemonic : @& ByteArray) : BaseIO Bool := do
  let mut migrated := false
  if mainnetEnt.size == 16 || mainnetEnt.size == 32 then
    let _ ← saveEntropy sr .mainnet mainnetEnt
  else
    let _ ← VaultStore.deleteEl2Btc sr btcVaultNs (btcVaultKey .mainnet)
  if signetEnt.size == 16 || signetEnt.size == 32 then
    let _ ← saveEntropy sr .signet signetEnt
  else if legacySignetMnemonic.size > 0 then
    match String.fromUTF8? legacySignetMnemonic with
    | some words =>
      match entropyOfWords words with
      | some ent =>
        if let .ok () := ← saveEntropy sr .signet ent then
          migrated := true
        let _ := wipeBytes ent
      | none => pure ()
    | none => pure ()
  else
    let _ ← VaultStore.deleteEl2Btc sr btcVaultNs (btcVaultKey .signet)
  -- Clear dirty flag for pure import unless a legacy migration occurred
  if !migrated then btcDirtyRef.set false
  return migrated

/-- Migrates a legacy `com.btcswift.app` `signet_mnemonic` keychain item (if present) into
    `VaultStore.__el2.btc` and deletes it from the app's keychain. -/
def migrateLegacyKeychainMnemonic (sr : IO.Ref VaultStore.Store) : BaseIO Bool := do
  match ← VaultStore.getKeychain sr "com.btcswift.app" "com.btcswift.app" "signet_mnemonic" with
  | .error _ => return false
  | .ok rawBytes =>
    let mut migrated := false
    if (← loadEntropy sr .signet).isNone then
      match String.fromUTF8? rawBytes with
      | some words =>
        match entropyOfWords words with
        | some ent =>
          if let .ok () := ← saveEntropy sr .signet ent then
            migrated := true
          let _ := wipeBytes ent
        | none => pure ()
      | none => pure ()
    let _ ← VaultStore.deleteKeychain sr "com.btcswift.app" "com.btcswift.app" "signet_mnemonic"
    return migrated

/-- Returns `(publicKey33, chainCode32, firstAddress)` for `net` if a wallet exists. -/
def getPublicInfo (sr : IO.Ref VaultStore.Store) (net : Network) :
    BaseIO (Option (ByteArray × ByteArray × String)) := do
  let some ent ← loadEntropy sr net | return none
  let out := match publicAccountOfNet net ent with
    | none => none
    | some acct =>
      match outputKey acct false 0 with
      | none => none
      | some xOnly =>
        let spk : ByteArray := Id.run do
          let mut b := ByteArray.emptyWithCapacity 34
          b := b.push 0x51 |>.push 0x20
          for i in [:xOnly.size] do b := b.push (xOnly.get! i)
          return b
        match addressOfNet net spk with
        | none => none
        | some addr => some (acct.key33, acct.chain, addr)
  let _ := wipeBytes ent
  return out

private def deriveFirstAddress (net : Network) (ent : @& ByteArray) : Option (Account × String) :=
  match publicAccountOfNet net ent with
  | none => none
  | some acct =>
    match outputKey acct false 0 with
    | none => none
    | some xOnly =>
      let spk : ByteArray := Id.run do
        let mut b := ByteArray.emptyWithCapacity 34
        b := b.push 0x51 |>.push 0x20
        for i in [:xOnly.size] do b := b.push (xOnly.get! i)
        return b
      match addressOfNet net spk with
      | none => none
      | some addr => some (acct, addr)

private def splitWordsAscii (s : String) : List String := Id.run do
  let bs := s.toUTF8
  let mut out : List String := []
  let mut cur := ByteArray.emptyWithCapacity 16
  for i in [:bs.size] do
    let b := bs.get! i
    if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then
      if cur.size > 0 then
        out := (String.fromUTF8? cur |>.getD "") :: out
        cur := ByteArray.emptyWithCapacity 16
    else
      cur := cur.push b
  if cur.size > 0 then
    out := (String.fromUTF8? cur |>.getD "") :: out
  return out.reverse

private def isMainnetAllowed (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then return true
  pinUnlockedRef.get

/-- Generates a random ticket strictly below `2^53` (safe JSON integer). -/
private def nextTicket : BaseIO UInt64 := do
  let t ← Hal.cntpct
  let rnd ← Drbg.fillBytes 8 0x4254435F5449434B t
  let mut v : UInt64 := 0
  for i in [:7] do
    v := v ||| ((rnd.get! i).toUInt64 <<< (i * 8).toUInt64)
  -- Clamp to [1, 2^53 - 1]
  let masked := v &&& 0x001FFFFFFFFFFFFF
  return if masked == 0 then 1 else masked

/-! ## Pending Request & Ticket State Machine -/

inductive PendingOp where
  | create (net : Network) (entropy : ByteArray) (acct : Account)
  | restore (net : Network) (entropy : ByteArray) (acct : Account)
  | showWords (net : Network)
  | erase (net : Network)
  | sign (net : Network) (plan : Plan) (review : Review) (lockTime : UInt32)

structure PendingPrompt where
  ticket : UInt64
  view   : View
  op     : PendingOp

inductive TicketOutcome where
  | approved (txHex : Option String := none) (txidHex : Option String := none)
      (pubKeyHex : Option String := none) (chainCodeHex : Option String := none)
  | declined (message : String := "declined by user")
  | failed (message : String)
  deriving Inhabited

structure CompletedTicket where
  ticket  : UInt64
  outcome : TicketOutcome
  deriving Inhabited

structure SignerState where
  pending   : Option PendingPrompt := none
  completed : Option CompletedTicket := none
  deriving Inhabited

initialize stateRef : IO.Ref SignerState ← IO.mkRef {}

/-- True when a user review prompt is currently queued for `SiloEl2.Btc.Screen`. -/
def hasPendingPrompt : BaseIO Bool := do
  return (← stateRef.get).pending.isSome

/-- True while EL2 is actively waiting for a human touch decision. -/
def isBusy : BaseIO Bool := hasPendingPrompt

/-- Returns the currently queued `View`, if any, without clearing the pending operation. -/
def peekPendingView : BaseIO (Option (UInt64 × View)) := do
  match (← stateRef.get).pending with
  | some p => return some (p.ticket, p.view)
  | none => return none

private def wipePendingOp : PendingOp → Unit
  | .create _ ent _ => let _ := wipeBytes ent; ()
  | .restore _ ent _ => let _ := wipeBytes ent; ()
  | _ => ()

/-- Declines any active pending prompt (timeout, sleep, guest switch, hardware button, call). -/
def declineActive (reason : String := "declined") : BaseIO Bool := do
  let st ← stateRef.get
  match st.pending with
  | none => return false
  | some p =>
    let _ := wipePendingOp p.op
    stateRef.set {
      pending := none
      completed := some { ticket := p.ticket, outcome := .declined reason }
    }
    return true

/-- Signs every input of `plan` in constant-time `@[secret]` cells using `ent`. -/
private def signLoopWithSecret (secret : @& AccountSecret) (acct : @& Account)
    (idx : Nat) (coins : List Coin) (digs : List ByteArray) (accRev : List ByteArray) :
    BaseIO (Except String (List ByteArray)) := do
  match coins, digs with
  | [], [] => return .ok accRev.reverse
  | c :: cs, sh :: ds =>
    let t ← Hal.cntpct
    let aux ← Drbg.fillBytes 32 0x4254435F4155585F (t ^^^ idx.toUInt64)
    if aux.size != 32 then
      return .error "CSPRNG aux entropy failed"
    match signInput secret acct c.change c.index sh aux with
    | some sig64 => signLoopWithSecret secret acct (idx + 1) cs ds (sig64 :: accRev)
    | none => return .error "BIP-340 signing failed verification"
  | _, _ => return .error "input/sighash mismatch"

set_option compiler.reuse false in
private def signPlanWithEntropy (net : Network) (ent : ByteArray) (plan : Plan) :
    BaseIO (Except String (String × String)) := do
  let shs := sighashes plan
  if shs.length != plan.inputs.length then
    return .error "sighash count mismatch"
  let entCopy := copyBytes ent
  match accountOfNet net entCopy with
  | none =>
    let _ := wipeBytes entCopy
    return .error "failed to derive BIP-86 account"
  | some (secret, acct) =>
    let sigRes ← signLoopWithSecret secret acct 0 plan.inputs shs []
    match sigRes with
    | .error e => return .error e
    | .ok sigs =>
      match finish plan sigs with
      | some (rawTx, txid) => return .ok (bytesToHex rawTx, bytesToHex txid)
      | none => return .error "failed to finalize signed transaction"

/-- Executes the queued operation after the user taps Approve (`approved = true`) or Decline. -/
def finishDecision (approved : Bool) (declineReason : String := "declined by user") :
    BaseIO (Option TicketOutcome) := do
  let st ← stateRef.get
  let some p := st.pending | return none
  if !approved then
    let _ := wipePendingOp p.op
    let out := TicketOutcome.declined declineReason
    stateRef.set { pending := none, completed := some { ticket := p.ticket, outcome := out } }
    return some out
  let some sr ← storeRefOpt.get | do
    let _ := wipePendingOp p.op
    let out := TicketOutcome.failed "vault unavailable"
    stateRef.set { pending := none, completed := some { ticket := p.ticket, outcome := out } }
    return some out
  let out ← match p.op with
    | .create net ent acct =>
      match ← saveEntropy sr net ent with
      | .ok () =>
        let _ := wipeBytes ent
        pure (TicketOutcome.approved
          (pubKeyHex := some (bytesToHex acct.key33))
          (chainCodeHex := some (bytesToHex acct.chain)))
      | .error e =>
        let _ := wipeBytes ent
        pure (TicketOutcome.failed e)
    | .restore net ent acct =>
      match ← saveEntropy sr net ent with
      | .ok () =>
        let _ := wipeBytes ent
        pure (TicketOutcome.approved
          (pubKeyHex := some (bytesToHex acct.key33))
          (chainCodeHex := some (bytesToHex acct.chain)))
      | .error e =>
        let _ := wipeBytes ent
        pure (TicketOutcome.failed e)
    | .showWords _ =>
      pure (TicketOutcome.approved)
    | .erase net =>
      match ← deleteEntropy sr net with
      | .ok () => pure (TicketOutcome.approved)
      | .error e => pure (TicketOutcome.failed e)
    | .sign net plan _ _ =>
      match ← loadEntropy sr net with
      | none => pure (TicketOutcome.failed "wallet not found")
      | some ent =>
        let res ← signPlanWithEntropy net ent plan
        let _ := wipeBytes ent
        match res with
        | .ok (txHex, txidHex) =>
          pure (TicketOutcome.approved (txHex := some txHex) (txidHex := some txidHex))
        | .error e =>
          pure (TicketOutcome.failed e)
  stateRef.set { pending := none, completed := some { ticket := p.ticket, outcome := out } }
  return some out

/-- Reads (and consumes if terminal) the state for `ticket`. -/
def pollResult (ticket : UInt64) : BaseIO (Option (String × TicketOutcome)) := do
  let st ← stateRef.get
  match st.pending with
  | some p =>
    if p.ticket == ticket then
      return some ("waiting", .declined "")
  | none => pure ()
  match st.completed with
  | some c =>
    if c.ticket == ticket then
      stateRef.set { st with completed := none }
      let tag := match c.outcome with
        | .approved .. => "approved"
        | .declined .. => "declined"
        | .failed ..   => "failed"
      return some (tag, c.outcome)
    else
      return none
  | none => return none

/-! ## Request Enqueue APIs (called from `CapBroker.handleBitcoinCap`) -/

def enqueueCreate (sr : IO.Ref VaultStore.Store) (isQemuVirt : Bool) (net : Network)
    (wordCount : Nat := 12) : BaseIO (Except (String × String) UInt64) := do
  if ← isBusy then return .error ("busy", "another bitcoin confirmation is active")
  if net == .mainnet && !(← isMainnetAllowed isQemuVirt) then
    return .error ("unlock_pin_required", "mainnet wallet requires Boot PIN")
  if (← loadEntropy sr net).isSome then
    return .error ("exists", "wallet already exists for " ++ net.name)
  let entBytes := if wordCount == 24 then 32 else if wordCount == 12 then 16 else 0
  if entBytes == 0 then
    return .error ("badArgs", "wordCount must be 12 or 24")
  let some ent ← Random.hwEntropyBytes isQemuVirt entBytes
    | return .error ("no_entropy", "hardware TRNG unavailable")
  let some words := wordsOfEntropy ent
    | do
      let _ := wipeBytes ent
      return .error ("entropy_error", "failed to encode BIP-39 words")
  let some acct := publicAccountOfNet net ent
    | do
      let _ := wipeBytes ent
      return .error ("key_error", "failed to derive BIP-86 account")
  let wordList := splitWordsAscii words
  let ticket ← nextTicket
  let st ← stateRef.get
  stateRef.set { st with
    pending := some {
      ticket := ticket
      view := .words net wordList true
      op := .create net ent acct
    }
    completed := none
  }
  return .ok ticket

def enqueueImport (sr : IO.Ref VaultStore.Store) (isQemuVirt : Bool) (net : Network)
    (words : String) : BaseIO (Except (String × String) UInt64) := do
  if ← isBusy then return .error ("busy", "another bitcoin confirmation is active")
  if net == .mainnet && !(← isMainnetAllowed isQemuVirt) then
    return .error ("unlock_pin_required", "mainnet wallet requires Boot PIN")
  if (← loadEntropy sr net).isSome then
    return .error ("exists", "wallet already exists for " ++ net.name)
  let some ent := entropyOfWords words
    | return .error ("invalid_words", "invalid BIP-39 recovery phrase")
  let some (acct, addr0) := deriveFirstAddress net ent
    | do
      let _ := wipeBytes ent
      return .error ("key_error", "failed to derive BIP-86 account")
  let count := (splitWordsAscii words).length
  let ticket ← nextTicket
  let st ← stateRef.get
  stateRef.set { st with
    pending := some {
      ticket := ticket
      view := .restore net count addr0
      op := .restore net ent acct
    }
    completed := none
  }
  return .ok ticket

def enqueueShowWords (sr : IO.Ref VaultStore.Store) (isQemuVirt : Bool) (net : Network) :
    BaseIO (Except (String × String) UInt64) := do
  if ← isBusy then return .error ("busy", "another bitcoin confirmation is active")
  if net == .mainnet && !(← isMainnetAllowed isQemuVirt) then
    return .error ("unlock_pin_required", "mainnet wallet requires Boot PIN")
  let some ent ← loadEntropy sr net
    | return .error ("not_found", "no wallet exists for " ++ net.name)
  let some words := wordsOfEntropy ent
    | do
      let _ := wipeBytes ent
      return .error ("corrupt", "stored entropy could not be encoded")
  let _ := wipeBytes ent
  let wordList := splitWordsAscii words
  let ticket ← nextTicket
  let st ← stateRef.get
  stateRef.set { st with
    pending := some {
      ticket := ticket
      view := .words net wordList false
      op := .showWords net
    }
    completed := none
  }
  return .ok ticket

def enqueueErase (sr : IO.Ref VaultStore.Store) (isQemuVirt : Bool) (net : Network) :
    BaseIO (Except (String × String) UInt64) := do
  if ← isBusy then return .error ("busy", "another bitcoin confirmation is active")
  if net == .mainnet && !(← isMainnetAllowed isQemuVirt) then
    return .error ("unlock_pin_required", "mainnet wallet requires Boot PIN")
  let some ent ← loadEntropy sr net
    | return .error ("not_found", "no wallet exists for " ++ net.name)
  let some (_, addr0) := deriveFirstAddress net ent
    | do
      let _ := wipeBytes ent
      return .error ("key_error", "failed to derive wallet address")
  let _ := wipeBytes ent
  let ticket ← nextTicket
  let st ← stateRef.get
  stateRef.set { st with
    pending := some {
      ticket := ticket
      view := .erase net addr0
      op := .erase net
    }
    completed := none
  }
  return .ok ticket

/-- Validates a signing request via `Btc.checkNet`, enforces `lockTime < 500_000_000` and the
    hard `200,000` sat mainnet spend cap, and queues `View.pay` for EL2 OLED approval. -/
def enqueueSign (sr : IO.Ref VaultStore.Store) (isQemuVirt : Bool) (net : Network)
    (req : Request) : BaseIO (Except (String × String) UInt64) := do
  if ← isBusy then return .error ("busy", "another bitcoin confirmation is active")
  if net == .mainnet && !(← isMainnetAllowed isQemuVirt) then
    return .error ("unlock_pin_required", "mainnet wallet requires Boot PIN")
  if req.lockTime >= maxLockTimeBlock then
    return .error ("bad_locktime", "lockTime must be a block height below 500,000,000")
  let some ent ← loadEntropy sr net
    | return .error ("not_found", "no wallet exists for " ++ net.name)
  let acct? := publicAccountOfNet net ent
  let _ := wipeBytes ent
  let some acct := acct?
    | return .error ("key_error", "failed to derive BIP-86 account")
  match checkNet net (outputKey acct) req with
  | .error msg => return .error ("invalid_tx", msg)
  | .ok (plan, review) =>
    let spendSats : UInt64 := review.totalIn - review.changeSats
    if net == .mainnet && spendSats > defaultMainnetMaxTxSats then
      return .error ("cap_exceeded",
        "mainnet spend " ++ Nat.repr spendSats.toNat ++
        " sats exceeds EL2 200,000 sat per-tx cap")
    let ticket ← nextTicket
    let st ← stateRef.get
    stateRef.set { st with
      pending := some {
        ticket := ticket
        view := .pay net review req.lockTime
        op := .sign net plan review req.lockTime
      }
      completed := none
    }
    return .ok ticket

/-! ## Generic OS `PayIntent` Handoff (e.g. Settings/eSIM -> Winnow -> `txid`) -/

inductive PayIntentStatus where
  | pending
  | opened
  | paid
  | declined
  | failed
  deriving BEq, DecidableEq, Inhabited

def PayIntentStatus.name : PayIntentStatus → String
  | .pending  => "pending"
  | .opened   => "opened"
  | .paid     => "paid"
  | .declined => "declined"
  | .failed   => "failed"

structure PayIntent where
  id         : UInt64 := 0
  network    : Network := .mainnet
  address    : String := ""
  amountSats : UInt64 := 0
  memo       : String := ""
  sourceApp  : String := ""
  status     : PayIntentStatus := .pending
  txid       : String := ""
  message    : String := ""
  deriving Inhabited

initialize payIntentNextIdRef : IO.Ref UInt64 ← IO.mkRef 1
initialize payIntentRef : IO.Ref (Option PayIntent) ← IO.mkRef none

/-- Submits a generic OS payment request (`Settings`/eSIM -> Winnow Send pre-filled). -/
def submitPayIntent (net : Network) (address : String) (amountSats : UInt64)
    (memo : String := "") (sourceApp : String := "dev.silo.settings") : BaseIO (Except String UInt64) := do
  if address.isEmpty || amountSats == 0 then
    return .error "invalid address or amount"
  if net == .mainnet && amountSats > defaultMainnetMaxTxSats then
    return .error "amount exceeds EL2 200,000 sat mainnet cap"
  let id ← payIntentNextIdRef.get
  payIntentNextIdRef.set (id + 1)
  payIntentRef.set (some {
    id := id
    network := net
    address := address
    amountSats := amountSats
    memo := memo
    sourceApp := sourceApp
    status := .pending
  })
  return .ok id

/-- Returns and marks `opened` the pending `PayIntent` for `com.btcswift.app`. -/
def takePendingPayIntent : BaseIO (Option PayIntent) := do
  match ← payIntentRef.get with
  | some pi =>
    if pi.status == .pending then
      let opened := { pi with status := .opened }
      payIntentRef.set (some opened)
      return some opened
    else
      return none
  | none => return none

/-- Records Winnow's completion (`paid`/`declined`/`failed` + broadcast `txid`). -/
def reportPayIntentResult (id : UInt64) (statusStr txid msg : String) : BaseIO Bool := do
  match ← payIntentRef.get with
  | some pi =>
    if pi.id != id then return false
    let st : PayIntentStatus :=
      if statusStr == "paid" then .paid
      else if statusStr == "declined" then .declined
      else .failed
    payIntentRef.set (some { pi with status := st, txid := txid, message := msg })
    return true
  | none => return false

def getPayIntentStatus : BaseIO (Option PayIntent) :=
  payIntentRef.get

def clearPayIntent : BaseIO Unit :=
  payIntentRef.set none

/-! ## Self-Test (`silo-sec-test.Image`) -/

private def mkTestSpkP2tr (seed : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 34
  b := b.push 0x51 |>.push 0x20
  for i in [:32] do b := b.push (seed + i.toUInt8)
  return b

private def mkTestTxid (seed : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for i in [:32] do b := b.push (seed + i.toUInt8)
  return b

def runSelfTest (scratchBase : UInt64 := 0) : BaseIO Bool := do
  let savedSr ← storeRefOpt.get
  let savedState ← stateRef.get
  let savedPi ← payIntentRef.get
  let (be, _) ← VaultStore.mkRamBackend
  let sr ← VaultStore.init be
  let unlocked ← VaultStore.unlock sr 0x42544331 0x5349474E 0x0102030405060708 0x1112131415161718
  setStoreRef sr
  stateRef.set {}
  payIntentRef.set none

  -- 1. Independent mainnet (bc1p...) and signet (tb1p...) wallets
  let crM ← enqueueCreate sr true .mainnet 12
  let tM := match crM with | .ok t => t | .error _ => 0
  let okApproveM ← match ← finishDecision true with
    | some (.approved _ _ (some pk) (some cc)) => pure (pk.length == 66 && cc.length == 64)
    | _ => pure false
  let polledM ← pollResult tM
  let infoM ← getPublicInfo sr .mainnet
  let okAddrM := match infoM with
    | some (_, _, addr) => addr.startsWith "bc1p"
    | none => false

  let crS ← enqueueCreate sr true .signet 12
  let tS := match crS with | .ok t => t | .error _ => 0
  let okApproveS ← match ← finishDecision true with
    | some (.approved _ _ (some pk) (some cc)) => pure (pk.length == 66 && cc.length == 64)
    | _ => pure false
  let _ ← pollResult tS
  let infoS ← getPublicInfo sr .signet
  let okAddrS := match infoS with
    | some (_, _, addr) => addr.startsWith "tb1p"
    | none => false
  let okIndep := match infoM, infoS with
    | some (pkM, _, _), some (pkS, _, _) => pkM != pkS
    | _, _ => false

  -- 2. Mainnet hard 200,000 sat per-tx cap enforcement + lockTime >= 500_000_000 refusal
  let destSpk := mkTestSpkP2tr 0x22
  let reqOverCap : Request := {
    inputs := [{ txid := mkTestTxid 0x10, vout := 0, sats := 300_000, change := false, index := 0 }]
    outputs := [{ dest := .script destSpk, sats := 200_001 }]
    lockTime := 0
  }
  let overCapRej := match ← enqueueSign sr true .mainnet reqOverCap with
    | .error ("cap_exceeded", _) => true
    | _ => false

  let reqBadLt : Request := {
    inputs := [{ txid := mkTestTxid 0x11, vout := 0, sats := 50_000, change := false, index := 0 }]
    outputs := [{ dest := .script destSpk, sats := 40_000 }]
    lockTime := 500_000_000
  }
  let badLtRej := match ← enqueueSign sr true .mainnet reqBadLt with
    | .error ("bad_locktime", _) => true
    | _ => false

  -- 3. Decline clears pending request; approve at exact cap (200,000 sats) signs valid tx
  let reqExactCap : Request := {
    inputs := [{ txid := mkTestTxid 0x12, vout := 0, sats := 250_000, change := false, index := 0 }]
    outputs := [{ dest := .script destSpk, sats := 199_500 }, { dest := .change 0, sats := 50_000 }]
    lockTime := 880_000
  }
  let tDec ← enqueueSign sr true .mainnet reqExactCap
  let okDecl ← match tDec with
    | .ok tk =>
      let _ ← declineActive "test_cancel"
      match ← pollResult tk with
      | some ("declined", _) => pure true
      | _ => pure false
    | .error _ => pure false

  let tOk ← enqueueSign sr true .mainnet reqExactCap
  let okSign ← match tOk with
    | .ok tk =>
      match ← finishDecision true with
      | some (.approved (some txHex) (some txidHex) _ _) =>
        let polled ← pollResult tk
        pure (txHex.length > 100 && txidHex.length == 64 && polled.isSome)
      | _ => pure false
    | .error _ => pure false

  -- 4. PayIntent round-trip + cap check
  let piRej := match ← submitPayIntent .mainnet "bc1pexample" 200_001 "too big" with
    | .error _ => true
    | .ok _ => false
  let piOk ← match ← submitPayIntent .mainnet "bc1pexample" 50_000 "esim" "dev.silo.settings" with
    | .error _ => pure false
    | .ok id =>
      let taken ← takePendingPayIntent
      let rep ← reportPayIntentResult id "paid" "deadbeef" ""
      let stFinal ← getPayIntentStatus
      pure (taken.isSome && rep && (stFinal.map (·.status) == some .paid) &&
        (stFinal.map (·.txid) == some "deadbeef"))

  -- Restore global state
  storeRefOpt.set savedSr
  stateRef.set savedState
  payIntentRef.set savedPi

  let allOk := unlocked && okApproveM && polledM.isSome && okAddrM &&
    okApproveS && okAddrS && okIndep && overCapRej && badLtRej &&
    okDecl && okSign && piRej && piOk
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU BtcSigner   : "
    Console.println scratchBase
      (if allOk then "PASS (mainnet+signet, 200k cap, lockTime, decline/sign, PayIntent)" else "FAIL")
  return allOk

end Signer
end Btc
end SiloEl2
