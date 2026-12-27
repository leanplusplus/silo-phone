import LeanNative.Erase
import WinnowApp.View
import WinnowApp.Update
import Winnow.Bytes
import Winnow.Keys.BIP32
import Winnow.Keys.BIP86
import Winnow.Crypto.Bech32
import Winnow.Tx.AddressDecoder
import Winnow.Tx.Transaction
import Winnow.Tx.TransactionBuilder
import WinnowHvc
import VaultClient

/-! Standalone EL1 Winnow Wallet guest application (`SILOEL1F`) on Silo EL2.
    Strictly defaults to Bitcoin Signet / Testnet (`coinType = 1`, `tb` Bech32m HRP,
    `forcedNetwork := some .signet`); NEVER defaults to mainnet.

    It holds no words and no private key. The vault (EL2) keeps them: this app has the account's public key, and
    asks the vault to make, import, show or erase a wallet and to sign a payment (VaultClient.lean). The person
    answers on the vault's own screen, and the next step here reads what they said (`pollVault`). -/

namespace WinnowEl1
open WinnowApp LeanNative Winnow Winnow.Keys WinnowHvc

structure SignetUtxo where
  txidHex   : String
  vout      : UInt32
  valueSats : Nat
  confirmed : Bool
  height    : Nat
  isChange  : Bool
  addrIdx   : Nat
  spk       : ByteArray
  deriving Inhabited

structure SignetFees where
  fastestSatVb : Nat := 2
  halfHrSatVb  : Nat := 1
  hourSatVb    : Nat := 1
  minSatVb     : Nat := 1
  deriving Inhabited

structure SignetReview where
  inputs     : SendInputs
  summary    : Preview
  destAddr   : String
  destSpk    : ByteArray
  amountSats : Nat
  feeSats    : Nat
  changeSats : Option Nat
  selected   : List SignetUtxo
  deriving Inhabited

/-- What the vault was asked, with the generation of the wallet's tasks that asked it. -/
inductive VaultJob where
  | create | importWords | showWords | erase
  | sign (rev : SignetReview)

/-- The request the vault is holding, until `pollVault` reads its end. -/
structure VaultWait where
  ticket : VaultClient.Ticket
  gen    : Nat
  job    : VaultJob

structure WinnowState where
  model         : Model
  /-- The account m/86'/1'/0', public; `none` without a wallet. -/
  account       : Option HDKey := none
  vaultWait     : Option VaultWait := none
  /-- The vault has shown the recovery words: say so until the next touch. -/
  wordsShown    : Bool := false
  recvIdx       : Nat := 0
  tipHeight     : Nat := 0
  balanceSats   : Nat := 0
  utxoCount     : Nat := 0
  utxos         : List SignetUtxo := []
  fees          : SignetFees := {}
  hasSynced     : Bool := false
  lastSyncError : Option String := none
  pendingReview : Option SignetReview := none
  lastRawTxHex  : Option (String × String) := none
  clipboard     : String := ""
  kbdPath       : Option (List Nat) := none
  kbdText       : String := ""
  kbdSecure     : Bool := false
  kbdLabel      : String := ""
  kbdUpper      : Bool := false
  kbdDigits     : Bool := false
  deriving Inhabited

private def kvKeyRecvIdx  : String := "signet_recv_idx"

private def signetSettings : Settings :=
  { network := .signet
    appearance := .dark
    signet := { explorer := .mempool }
    bluetoothIntroShown := true
    hardwareCardDismissed := true
    multipartyCardDismissed := true }

private def initialModel : Model :=
  { active := true
    stage := .onboarding
    forcedNetwork := some .signet
    settings := signetSettings
    cloud := { available := [], busy := false, issue := none } }

private def deriveSignetTaprootForAcct (acct : HDKey) (isChange : Bool) (idx : Nat) :
    Except String (String × ByteArray) := do
  let child ← match acct.derivedPath #[if isChange then 1 else 0, idx.toUInt32] with
    | .ok k => pure k
    | .error _ => throw "BIP86 derive path error"
  let internalKey := BIP86.xonlyPublicKey child
  let tweaked ← match BIP86.tweakedOutputKey internalKey with
    | .ok q => pure q
    | .error _ => throw "TapTweak key error"
  let spk := ByteArray.mk #[0x51, 0x20] ++ tweaked
  match SegwitAddress.encode "tb" 1 tweaked with
  | .ok addr => pure (addr, spk)
  | .error e => throw s!"Bech32m error: {e.name}"

/-- The account the vault gave, as the key addresses are derived from: it has no private half. -/
private def publicAccount (a : VaultClient.Account) : Except String HDKey :=
  match parsePublicKey a.key33 with
  | .ok _ => .ok { depth := 3, parentFingerprint := 0, childIndex := HDKey.hardenedOffset
                   chainCode := a.chain, privateKey := none, publicKey := a.key33 }
  | .error e => .error s!"The vault's public key is not a key ({e.name})."

/-- The vault's wallet, `none` when it keeps none. -/
private def readAccount : BaseIO (Except String (Option HDKey)) := do
  match ← VaultClient.info with
  | .error e => return .error e
  | .ok info =>
    match info.account with
    | none => return .ok none
    | some a => return (publicAccount a).map some

private def parseNatField? (json key : String) : Option Nat := Id.run do
  let needle := "\"" ++ key ++ "\":"
  let parts := json.splitOn needle
  match parts with
  | _ :: rest :: _ =>
    let trimmed := rest.trimAsciiStart.copy
    let digits := String.ofList (trimmed.toList.takeWhile Char.isDigit)
    if digits.isEmpty then none else digits.toNat?
  | _ => none

private def parseBoolField? (json key : String) : Option Bool := Id.run do
  let needle := "\"" ++ key ++ "\":"
  let parts := json.splitOn needle
  match parts with
  | _ :: rest :: _ =>
    let trimmed := rest.trimAsciiStart.copy
    if trimmed.startsWith "true" then some true
    else if trimmed.startsWith "false" then some false
    else none
  | _ => none

private def isHexChar (c : Char) : Bool :=
  ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def parseTxidAfterKey? (chunk : String) : Option String := Id.run do
  let trimmed := chunk.trimAsciiStart.copy
  if !trimmed.startsWith ":" then return none
  let afterColon := (trimmed.drop 1).trimAsciiStart.copy
  if !afterColon.startsWith "\"" then return none
  let hexStr := String.ofList ((afterColon.drop 1).copy.toList.takeWhile isHexChar)
  if hexStr.length == 64 then some (AddressDecoder.asciiLower hexStr) else none

private def parseUtxoList (json : String) (isChange : Bool) (addrIdx : Nat) (spk : ByteArray) : List SignetUtxo := Id.run do
  let parts := json.splitOn "\"txid\""
  let mut out : List SignetUtxo := []
  match parts with
  | [] => return []
  | _ :: chunks =>
    for chunk in chunks do
      match parseTxidAfterKey? chunk, parseNatField? chunk "vout", parseNatField? chunk "value" with
      | some txidHex, some vout, some valueSats =>
        let confirmed := (parseBoolField? chunk "confirmed").getD false
        let height := (parseNatField? chunk "block_height").getD 0
        out := out ++ [{
          txidHex := txidHex
          vout := vout.toUInt32
          valueSats := valueSats
          confirmed := confirmed
          height := height
          isChange := isChange
          addrIdx := addrIdx
          spk := spk
        }]
      | _, _, _ => pure ()
    return out

private def dedupUtxos (xs : List SignetUtxo) : List SignetUtxo := Id.run do
  let mut out : List SignetUtxo := []
  for u in xs do
    let dup := out.any fun e => e.txidHex == u.txidHex && e.vout == u.vout
    if !dup then out := out ++ [u]
  return out

private def parseFeesJson (json : String) (prev : SignetFees) : SignetFees :=
  let f := (parseNatField? json "fastestFee").getD prev.fastestSatVb
  let h := (parseNatField? json "halfHourFee").getD prev.halfHrSatVb
  let hr := (parseNatField? json "hourFee").getD prev.hourSatVb
  let mn := (parseNatField? json "minimumFee").getD prev.minSatVb
  { fastestSatVb := max 1 f
    halfHrSatVb := max 1 h
    hourSatVb := max 1 hr
    minSatVb := max 1 mn }

private def fetchRecommendedFees (prev : SignetFees) : BaseIO SignetFees := do
  let body ← hvcSignetGet "/signet/api/v1/fees/recommended"
  if body.isEmpty then return prev
  return parseFeesJson body prev

private def resolveRateMilliFor (fees : SignetFees) (inputs : SendInputs) : Except String Nat := do
  let floorMilli := fees.minSatVb * 1000
  let ov := inputs.override.trimAscii.copy
  if !ov.isEmpty then
    match WinnowApp.parseRateMilli ov (trimNewlines := true) with
    | some m =>
      if m == 0 || m > 10_000_000 then
        throw s!"Invalid fee rate override: {ov} sat/vB"
      pure (max m floorMilli)
    | none => throw s!"Invalid fee rate override: {ov} sat/vB"
  else
    let baseSat :=
      if inputs.priority == 0 then fees.hourSatVb
      else if inputs.priority == 2 then fees.fastestSatVb
      else fees.halfHrSatVb
    pure (max (baseSat * 1000) floorMilli)

private def outputDustThreshold (spk : ByteArray) : Nat :=
  let n := spk.size
  let compactLen := if n < 0xFD then 1 else if n <= 0xFFFF then 3 else 5
  let outSz := 8 + compactLen + n
  let ver : UInt8 := if 0 < n then spk.get! 0 else 0xFF
  let len1 : Nat := if 1 < n then (spk.get! 1).toNat else 0
  let isWit := n >= 4 && (ver == 0x00 || (ver >= 0x51 && ver <= 0x60)) &&
    n == 2 + len1 && n <= 42
  let spendSz := if isWit then 32 + 4 + 1 + 107 / 4 + 4 else 32 + 4 + 1 + 107 + 4
  (outSz + spendSz) * 3

private def feeForTxShape (inputCount : Nat) (outputs : Array Transaction.Output) (rateMilli : Nat) : Nat :=
  let vs := TransactionBuilder.signedVSize inputCount outputs 66
  ((vs.toNat * rateMilli) + 999) / 1000

private def sortUtxosDesc (xs : List SignetUtxo) : List SignetUtxo :=
  (xs.toArray.qsort (fun a b => a.valueSats > b.valueSats)).toList

private def selectSignetUtxos (utxos : List SignetUtxo) (destSpk changeSpk : ByteArray)
    (amountSats rateMilli : Nat) : Except String (List SignetUtxo × Nat × Option Nat) := do
  if utxos.isEmpty then
    throw "There are no spendable Signet coins."
  let destDust := outputDustThreshold destSpk
  if amountSats < destDust then
    throw s!"The {amountSats}-sat payment is below the {destDust}-sat relay minimum."
  let changeDust := outputDustThreshold changeSpk
  let payOut : Transaction.Output := { value := Int64.ofInt amountSats, scriptPubKey := destSpk }
  let chgOutDummy : Transaction.Output := { value := Int64.ofInt changeDust, scriptPubKey := changeSpk }
  let sorted := sortUtxosDesc utxos
  let rec go (rem : List SignetUtxo) (sel : List SignetUtxo) (sum : Nat) :
      Except String (List SignetUtxo × Nat × Option Nat) := do
    match rem with
    | [] =>
      let nIn := sel.length
      let fNoChg := feeForTxShape nIn #[payOut] rateMilli
      if nIn > 0 && sum >= amountSats + fNoChg then
        pure (sel, sum - amountSats, none)
      else
        let need := amountSats + feeForTxShape (max 1 nIn) #[payOut] rateMilli
        throw s!"Insufficient Signet funds: {sum} sats available, {need} sats required."
    | u :: rest =>
      let sel' := sel ++ [u]
      let sum' := sum + u.valueSats
      let nIn := sel'.length
      let fWithChg := feeForTxShape nIn #[payOut, chgOutDummy] rateMilli
      if sum' >= amountSats + fWithChg + changeDust then
        pure (sel', fWithChg, some (sum' - amountSats - fWithChg))
      else
        let fNoChg := feeForTxShape nIn #[payOut] rateMilli
        if sum' >= amountSats + fNoChg then
          if rest.isEmpty then
            pure (sel', sum' - amountSats, none)
          else
            go rest sel' sum'
        else
          go rest sel' sum'
  go sorted [] 0

/-- Change goes to the account's first change address. -/
private def changeIdx : Nat := 0

/-- What the vault is asked to sign: the review's coins and amounts as they were selected. The vault works out
the change address, the fee and what it shows by itself. -/
private def signRequest (rev : SignetReview) : List VaultClient.Coin × List VaultClient.Output :=
  (rev.selected.map fun u =>
     { txid := u.txidHex, vout := u.vout, sats := u.valueSats, change := u.isChange, index := u.addrIdx.toUInt32 },
   [.pay rev.destSpk rev.amountSats] ++
     (match rev.changeSats with | some c => [.change changeIdx.toUInt32 c] | none => []))

private def readStoredRecvIdx : BaseIO Nat := do
  let ba ← hvcKvGet kvKeyRecvIdx
  if ba.size == 0 then return 0
  match String.fromUTF8? ba with
  | some s => return s.trimAscii.copy.toNat?.getD 0
  | none => return 0

private def scanAddressesToCheck (recvIdx : Nat) : List (Bool × Nat) := Id.run do
  let mut xs : List (Bool × Nat) := [(false, 0)]
  let start := if recvIdx > 6 then recvIdx - 6 else 1
  if recvIdx >= 1 then
    for i in [start : recvIdx + 1] do
      if i > 0 then xs := xs ++ [(false, i)]
  xs := xs ++ [(true, changeIdx)]
  return xs

private def signetSummary (st : WinnowState) : BaseIO (Status × SyncPhase × List SignetUtxo × SignetFees) := do
  let netSt ← hvcNetStatus
  let dhcpUp := (netSt &&& 2) != 0
  let mut tip := st.tipHeight
  let mut bal := st.balanceSats
  let mut utxos := st.utxos
  let mut fees := st.fees
  let mut peers := 0
  let mut errMsg : Option String :=
    if dhcpUp then none else some "Signet offline — connect Wi-Fi in Silo Settings"
  let mut phase : SyncPhase := if dhcpUp then .synced else .peerDiscoveryFailed
  if dhcpUp then
    let tipBody ← hvcSignetGet "/signet/api/blocks/tip/height"
    match tipBody.trimAscii.copy.toNat? with
    | some h =>
      tip := h
      peers := 1
      fees ← fetchRecommendedFees st.fees
      if let some acct := st.account then
        let mut fetched : List SignetUtxo := []
        let mut anyOk := false
        for (isChg, addrIdx) in scanAddressesToCheck st.recvIdx do
          if let .ok (addr, spk) := deriveSignetTaprootForAcct acct isChg addrIdx then
            let utxoBody ← hvcSignetGet ("/signet/api/address/" ++ addr ++ "/utxo")
            if utxoBody.trimAsciiStart.copy.startsWith "[" then
              anyOk := true
              fetched := fetched ++ parseUtxoList utxoBody isChg addrIdx spk
        if anyOk then
          utxos := dedupUtxos fetched
          bal := utxos.foldl (fun acc u => acc + u.valueSats) 0
        else
          errMsg := some "Signet UTXO query failed (check Wi-Fi / Esplora)"
    | none =>
      let detail ← WinnowHvc.hvcLastSignetErr
      errMsg := some (if detail.isEmpty then "Signet Esplora unreachable" else s!"Signet Esplora unreachable ({detail})")
      phase := .peerDiscoveryFailed
  let history : List HistoryItem := utxos.map fun u =>
    { txid := u.txidHex
      height := u.height
      received := Int.ofNat u.valueSats
      spent := 0
      fee := none }
  let status : Status :=
    { balance := Int.ofNat bal
      utxoCount := utxos.length
      history := history
      payments := history.map fun h => { item := h, source := .wallet }
      peerCount := peers
      tipHeight := tip
      nextScanHeight := tip
      syncing := false
      feeFloorMilli := some (fees.minSatVb * 1000)
      lastSyncError := errMsg
      lastCheckedAgo := if peers > 0 then some "just now" else none }
  return (status, phase, utxos, fees)

private def cachedSignetSummary (st : WinnowState) : Status × SyncPhase :=
  let history : List HistoryItem := st.utxos.map fun u =>
    { txid := u.txidHex
      height := u.height
      received := Int.ofNat u.valueSats
      spent := 0
      fee := none }
  let okSynced := st.hasSynced && st.lastSyncError.isNone
  let status : Status :=
    { balance := Int.ofNat st.balanceSats
      utxoCount := st.utxos.length
      history := history
      payments := history.map fun h => { item := h, source := .wallet }
      peerCount := if okSynced then 1 else 0
      tipHeight := st.tipHeight
      nextScanHeight := st.tipHeight
      syncing := false
      feeFloorMilli := some (st.fees.minSatVb * 1000)
      lastSyncError := if st.hasSynced then st.lastSyncError else none
      lastCheckedAgo := if okSynced then some "just now" else none }
  let phase : SyncPhase :=
    if !st.hasSynced then .synced
    else if st.lastSyncError.isNone then .synced
    else .peerDiscoveryFailed
  (status, phase)

private def isSpaceSep (s : String) : List String :=
  (s.splitOn " ").filter (fun w => !w.isEmpty)

private def walletSummary : WalletSummary := { id := "signet-0", slot := "", active := true, name := "Signet Vault" }

/-- Where a request that came to nothing is reported: where the person asked for it. -/
private def VaultJob.failTarget : VaultJob → FailTarget
  | .create => .wallet .create
  | .importWords => .wallet .importWallet
  | .showWords => .settings .reveal
  | .erase => .wallet .delete
  | .sign _ => .payment .send

/-- Asks the vault. With a ticket the app waits for the person's answer; without one it says why. -/
private def request (st : WinnowState) (gen : Nat) (job : VaultJob)
    (call : BaseIO (Except String VaultClient.Ticket)) : BaseIO (WinnowState × List Cmd) := do
  let answer ← if st.vaultWait.isSome then pure (.error "The vault is waiting for another answer.") else call
  match answer with
  | .ok ticket => return ({ st with vaultWait := some { ticket, gen, job } }, [])
  | .error why =>
    let (m1, cs1) := WinnowApp.step (.host (.failed gen job.failTarget false why)) st.model
    return ({ st with model := m1 }, cs1)

partial def runCmds (st : WinnowState) : List Cmd → BaseIO WinnowState
  | [] => return st
  | c :: rest => do
    match c with
    | .openURL url =>
      if url == "silo://exit" then
        hvcRequestExitSilo
      runCmds st rest
    | .saveSettings s =>
      let s' := { s with network := .signet }
      runCmds { st with model := { st.model with settings := s' } } rest
    | .openWallet g _net _isBoot =>
      -- Instant launch: the vault says whether there is a wallet, and the cached Signet state is rendered without
      -- blocking on mempool.space HTTPS/TLS; live network sync runs on explicit Sync / `.syncNow`.
      match ← readAccount with
      | .ok (some acct) =>
        let (status, phase) := cachedSignetSummary st
        let (m1, cs1) := WinnowApp.step (.host (.walletPlace g "" [walletSummary])) st.model
        let (m2, cs2) := WinnowApp.step (.host (.booted g (.opened walletSummary.id))) m1
        let (m3, cs3) := WinnowApp.step (.host (.snapshot g status phase true)) m2
        runCmds { st with model := m3, account := some acct } (cs1 ++ cs2 ++ cs3 ++ rest)
      | .ok none =>
        let (m1, cs1) := WinnowApp.step (.host (.booted g .missing)) st.model
        runCmds { st with model := m1, account := none } (cs1 ++ rest)
      | .error why =>
        -- not "no wallet": there may be one, and Retry asks again
        let (m1, cs1) := WinnowApp.step (.host (.booted g (.damaged why))) st.model
        runCmds { st with model := m1, account := none } (cs1 ++ rest)
    | .createWallet g _net =>
      let (st1, cs1) ← request st g .create VaultClient.create
      runCmds st1 (cs1 ++ rest)
    | .importWallet g _net txt =>
      let words := isSpaceSep (" ".intercalate ((txt.split Char.isWhitespace).toList.map (·.copy)))
      let call : BaseIO (Except String VaultClient.Ticket) :=
        if words.length == 12 || words.length == 24 then VaultClient.importWords (" ".intercalate words)
        else pure (.error "Enter your 12 or 24 recovery words.")
      let (st1, cs1) ← request st g .importWords call
      -- the vault has the words now: nothing here keeps them, not even if it is declined
      let st2 := if st1.vaultWait.isNone then st1 else
        { st1 with kbdText := "", clipboard := ""
                   model := { st1.model with onboarding := { st1.model.onboarding with importText := "" } } }
      runCmds st2 (cs1 ++ rest)
    | .receiveAddress g fresh =>
      let newIdx := if fresh then st.recvIdx + 1 else st.recvIdx
      if fresh then
        let _ ← hvcKvPut kvKeyRecvIdx (toString newIdx).toUTF8
      let st1 := { st with recvIdx := newIdx }
      match st1.account with
      | some acct =>
        match deriveSignetTaprootForAcct acct false newIdx with
        | .ok (addr, _) =>
          let (m1, cs1) := WinnowApp.step (.host (.receiveAddress g addr)) st1.model
          runCmds { st1 with model := m1 } (cs1 ++ rest)
        | .error err =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .receive) false err)) st1.model
          runCmds { st1 with model := m1 } (cs1 ++ rest)
      | none =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .receive) false "No Signet wallet open")) st1.model
        runCmds { st1 with model := m1 } (cs1 ++ rest)
    | .revealPhrase g _epoch =>
      let (st1, cs1) ← request st g .showWords VaultClient.showWords
      runCmds st1 (cs1 ++ rest)
    | .deleteWallet g =>
      let (st1, cs1) ← request st g .erase VaultClient.erase
      runCmds st1 (cs1 ++ rest)
    | .startNetworking _ _ =>
      -- Deferred on bare-metal EL1: avoid synchronous mempool.space TLS stall on cold launch
      runCmds st rest
    | .refresh g =>
      -- Local cached snapshot only (matches upstream WinnowApp.Main.performSync)
      let (status, phase) := cachedSignetSummary st
      let (m1, cs1) := WinnowApp.step (.host (.snapshot g status phase true)) st.model
      runCmds { st with model := m1 } (cs1 ++ rest)
    | .syncNow g | .retryPeers g | .reconnect g _ =>
      let (status, phase, utxos, fees) ← signetSummary st
      let st1 := { st with tipHeight := status.tipHeight, balanceSats := status.balance.toNat,
                           utxoCount := status.utxoCount, utxos := utxos, fees := fees,
                           hasSynced := true, lastSyncError := status.lastSyncError }
      let (m1, cs1) := WinnowApp.step (.host (.snapshot g status phase true)) st1.model
      runCmds { st1 with model := m1 } (cs1 ++ rest)
    | .resolveRate g inputs _ =>
      let netSt ← hvcNetStatus
      let fees ← if (netSt &&& 2) != 0 then fetchRecommendedFees st.fees else pure st.fees
      let st1 := { st with fees := fees }
      match resolveRateMilliFor fees inputs with
      | .ok rateMilli =>
        let (m1, cs1) := WinnowApp.step (.host (.resolvedRate g inputs rateMilli)) st1.model
        runCmds { st1 with model := m1 } (cs1 ++ rest)
      | .error err =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .rate) false err)) st1.model
        runCmds { st1 with model := m1 } (cs1 ++ rest)
    | .previewSend g inputs =>
      let netSt ← hvcNetStatus
      let dhcpUp := (netSt &&& 2) != 0
      let mut stCur := st
      if dhcpUp then
        let fees' ← fetchRecommendedFees stCur.fees
        stCur := { stCur with fees := fees' }
        if stCur.utxos.isEmpty then
          let (status, _, utxos', fees'') ← signetSummary stCur
          stCur := { stCur with tipHeight := status.tipHeight, balanceSats := status.balance.toNat,
                                utxoCount := status.utxoCount, utxos := utxos', fees := fees'' }
      let failPreview := fun (msg : String) => do
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false msg)) stCur.model
        runCmds { stCur with model := m1, pendingReview := none } (cs1 ++ rest)
      let some acct := stCur.account | return ← failPreview "No Signet wallet open."
      let destAddr := inputs.destination.trimAscii.copy
      let destSpk ← match AddressDecoder.scriptPubKey destAddr .signet with
        | .ok spk => pure spk
        | .error e => return ← failPreview s!"Invalid Signet address ({e.name})."
      let some amt := inputs.amount.trimAscii.copy.toNat?
        | return ← failPreview "Enter an amount in sats."
      if amt == 0 then return ← failPreview "Enter an amount in sats."
      let rateMilli ← match resolveRateMilliFor stCur.fees inputs with
        | .ok r => pure r
        | .error e => return ← failPreview e
      let (_, changeSpk) ← match deriveSignetTaprootForAcct acct true changeIdx with
        | .ok r => pure r
        | .error e => return ← failPreview e
      match selectSignetUtxos stCur.utxos destSpk changeSpk amt rateMilli with
      | .error e => return ← failPreview e
      | .ok (selected, feeSats, changeSats) =>
        let summary : Preview :=
          { destination := destAddr
            amount := amt
            fee := feeSats
            feeRateMilli := rateMilli
            inputCount := selected.length
            change := changeSats
            locktimeLagsTip := stCur.tipHeight == 0 }
        let rev : SignetReview :=
          { inputs := inputs
            summary := summary
            destAddr := destAddr
            destSpk := destSpk
            amountSats := amt
            feeSats := feeSats
            changeSats := changeSats
            selected := selected }
        let (m1, cs1) := WinnowApp.step (.host (.previewed g inputs summary)) stCur.model
        runCmds { stCur with model := m1, pendingReview := some rev } (cs1 ++ rest)
    | .sendPayment g inputs p =>
      let failSend := fun (msg : String) => do
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false msg)) st.model
        runCmds { st with model := m1 } (cs1 ++ rest)
      if st.account.isNone then return ← failSend "No Signet wallet open."
      let some rev := st.pendingReview | return ← failSend "Review expired; review payment again."
      if rev.inputs != inputs || rev.summary.destination != p.destination || rev.summary.amount != p.amount || rev.summary.fee != p.fee then
        return ← failSend "Payment inputs changed; review again."
      let netSt ← hvcNetStatus
      if (netSt &&& 2) == 0 then
        return ← failSend "Signet offline — connect Wi-Fi before sending."
      let (coins, outputs) := signRequest rev
      let (st1, cs1) ← request st g (.sign rev) (VaultClient.sign coins outputs st.tipHeight.toUInt32)
      runCmds st1 (cs1 ++ rest)
    | .rawTransaction g txid =>
      let hexOpt := match st.lastRawTxHex with
        | some (t, h) => if t == txid then some h else none
        | none => none
      let (m1, cs1) := WinnowApp.step (.host (.rawTransaction g txid hexOpt)) st.model
      runCmds { st with model := m1 } (cs1 ++ rest)
    | .watchRelay g txid =>
      let (m1, cs1) := WinnowApp.step (.host (.relay g txid (.announced 1))) st.model
      runCmds { st with model := m1 } (cs1 ++ rest)
    | .copy text _ =>
      runCmds { st with clipboard := text } rest
    | .paste target =>
      let (m1, cs1) := WinnowApp.step (.host (.pasted target st.clipboard)) st.model
      runCmds { st with model := m1 } (cs1 ++ rest)
    | _ =>
      runCmds st rest

/-! ## The vault's answers -/

/-- The app's step for one host answer, and the commands it leads to. -/
private def hostSays (st : WinnowState) (h : Host) : BaseIO WinnowState := do
  let (m1, cs1) := WinnowApp.step (.host h) st.model
  runCmds { st with model := m1 } cs1

/-- What the app knew of the wallet before: its coins, its receive index, a payment under review. -/
private def forgetWallet (st : WinnowState) : WinnowState :=
  { st with account := none, recvIdx := 0, balanceSats := 0, utxoCount := 0, utxos := [], hasSynced := false,
            lastSyncError := none, pendingReview := none, lastRawTxHex := none }

/-- The vault made or imported a wallet: its public account is read, and the app opens on it. -/
private def walletMade (st0 : WinnowState) (gen : Nat) (job : VaultJob) : BaseIO WinnowState := do
  let _ ← hvcKvPut kvKeyRecvIdx "0".toUTF8
  let st := forgetWallet st0
  let opened : Except String (HDKey × String) :=
    match ← readAccount with
    | .error why => .error why
    | .ok none => .error "The vault says it keeps no wallet."
    | .ok (some acct) => (deriveSignetTaprootForAcct acct false 0).map fun (addr, _) => (acct, addr)
  match opened with
  | .error why =>
    -- the wallet is there but could not be read: opening it again reads it, or shows a screen with Retry
    runCmds (← hostSays st (.failed gen job.failTarget false why)) [.openWallet gen .signet false]
  | .ok (acct, addr) =>
    let st1 ← hostSays { st with account := some acct } (.walletPlace gen "" [walletSummary])
    match job with
    | .importWords => hostSays st1 (.imported gen walletSummary.id s!"Signet BIP86 (tb1p)\n{addr}")
    | _ => hostSays st1 (.created gen walletSummary.id)

/-- Sends out the transaction the vault signed. -/
private def broadcast (st : WinnowState) (gen : Nat) (rev : SignetReview) (rawHex localTxid : String) :
    BaseIO WinnowState := do
  let postRes ← hvcSignetPost "/signet/api/tx" rawHex
  if postRes.startsWith "OK:" then
    let respTxid := (postRes.drop 3).trimAscii.copy
    let finalTxid := if respTxid.length == 64 then respTxid else localTxid
    hvcLog s!"[WINNOW/SIGNET] broadcast txid={finalTxid} hex_len={rawHex.length}\n"
    let remUtxos := st.utxos.filter fun u =>
      !(rev.selected.any fun s => s.txidHex == u.txidHex && s.vout == u.vout)
    let remBal := remUtxos.foldl (fun acc u => acc + u.valueSats) 0
    hostSays { st with utxos := remUtxos, utxoCount := remUtxos.length, balanceSats := remBal,
                       pendingReview := none, lastRawTxHex := some (finalTxid, rawHex) }
      (.sent gen finalTxid [])
  else
    let errDetail := (postRes.drop 4).trimAscii.copy
    hvcLog s!"[WINNOW/SIGNET] broadcast ERR: {errDetail}\n"
    hostSays st (.failed gen (.payment .send) false s!"Signet broadcast failed ({errDetail})")

/-- The words were on the vault's screen. `cancelled` only ends the app's own wait for them. -/
private def wordsSeen (st : WinnowState) (w : VaultWait) : BaseIO WinnowState :=
  hostSays { st with wordsShown := true } (.failed w.gen w.job.failTarget true "")

/-- Asks after the request the vault is holding, if there is one, and acts on its end. The flag says that it
ended: the screen this step's touch was meant for is then gone. -/
def pollVault (st0 : WinnowState) : BaseIO (WinnowState × Bool) := do
  let some w := st0.vaultWait
    | do
      -- The vault gets a saved wallet back with the PIN, and that can come after the app has started.
      if st0.account.isNone then
        if let .ok (some _) ← readAccount then
          return (← runCmds st0 [.openWallet st0.model.generation .signet false], true)
      return (st0, false)
  let st := { st0 with vaultWait := none }
  let failed (why : String) := hostSays st (.failed w.gen w.job.failTarget false why)
  match ← VaultClient.result w.ticket with
  | .waiting => return (st0, false)
  | .declined =>
    match w.job with
    -- to look at the words and leave is no refusal of anything
    | .showWords => return (← wordsSeen st w, true)
    | _ => return (← failed "You declined", true)
  | .failed why => return (← failed why, true)
  | .approved payment =>
    match w.job with
    | .create | .importWords => return (← walletMade st w.gen w.job, true)
    | .showWords => return (← wordsSeen st w, true)
    | .erase =>
      let _ ← hvcKvDel kvKeyRecvIdx
      return (← hostSays (forgetWallet st) (.deleted w.gen), true)
    | .sign rev =>
      match payment with
      | some (rawHex, txid) => return (← broadcast st w.gen rev rawHex txid, true)
      | none => return (← failed "The vault approved but gave no transaction.", true)

@[export ln_uk_init_state]
def initState : BaseIO WinnowState := do
  let idx ← readStoredRecvIdx
  let st0 : WinnowState := { model := initialModel, recvIdx := idx }
  let (m1, cs1) := WinnowApp.step (.host (.settingsLoaded signetSettings)) st0.model
  runCmds { st0 with model := m1 } cs1

private def hasToolbar : List (Html Msg) → Bool
  | [] => false
  | .toolbar _ :: _ => true
  | _ :: xs => hasToolbar xs

private def kbdBtn (lbl cmd : String) (role : ButtonRole := .secondary) : Html Msg :=
  .button lbl role (some (.setExpanded ("__kbd:" ++ cmd) false))

private def repeatBulletStr (n : Nat) : String := Id.run do
  let mut out := ""
  for _ in [:n] do
    out := out.push '•'
  return out

private def kbdSection (st : WinnowState) : Html Msg :=
  let r0 := ["1","2","3","4","5","6","7","8","9","0"]
  let rowsList : List (List String) :=
    if st.kbdDigits then
      [ r0
      , ["!","@","#","$","%","^","&","*","(",")"]
      , ["-","_","=","+","[","]","{","}","\\","|","~"]
      , [";",":","'","\"",",",".","<",">","/","?","<="]
      , ["abc","`","SPC","CLR","OK"] ]
    else if st.kbdUpper then
      [ r0
      , ["Q","W","E","R","T","Y","U","I","O","P"]
      , ["A","S","D","F","G","H","J","K","L"]
      , ["aa","Z","X","C","V","B","N","M","<="]
      , ["SYM","SPC","CLR","OK"] ]
    else
      [ r0
      , ["q","w","e","r","t","y","u","i","o","p"]
      , ["a","s","d","f","g","h","j","k","l"]
      , ["Aa","z","x","c","v","b","n","m","<="]
      , ["SYM","SPC","CLR","OK"] ]
  let rows : List (Html Msg) := rowsList.map fun ks =>
    .row (ks.map fun k => kbdBtn k k (if k == "OK" then .primary else .secondary))
  let rawDisp :=
    if st.kbdSecure then repeatBulletStr st.kbdText.length
    else st.kbdText
  let disp :=
    if rawDisp.length > 26 then "..." ++ (rawDisp.drop (rawDisp.length - 23)).toString
    else rawDisp
  let hdr :=
    if st.kbdLabel.isEmpty then s!"Keyboard: {disp}_"
    else s!"{st.kbdLabel}: {disp}_"
  .section hdr "Aa/aa: case | SYM/abc: symbols | <=: del" rows

private def sanitizeSiloStr (s : String) : String :=
  if s == "iCloud backup" then "Device Backup"
  else if s == "Look for iCloud backups again" then "Check Saved Backups"
  else
    let s1 := "Device Backup".intercalate (s.splitOn "iCloud backup")
    let s2 := "Device Backups".intercalate (s1.splitOn "iCloud backups")
    "local device".intercalate (s2.splitOn "iCloud")

private partial def sanitizeSiloHtml (hasSynced : Bool) : Html Msg → Html Msg
  | .text s st =>
    let s' := if !hasSynced && s == "Up to date" then "Tap Sync to fetch Signet balance" else sanitizeSiloStr s
    .text s' st
  | .button l r c => .button (sanitizeSiloStr l) r c
  | .labeled l v =>
    let v' := if !hasSynced && l == "Status" && v == "Up to date" then "Tap Sync to fetch Signet balance" else sanitizeSiloStr v
    .labeled (sanitizeSiloStr l) v'
  | .col cs => .col (cs.map (sanitizeSiloHtml hasSynced))
  | .row cs => .row (cs.map (sanitizeSiloHtml hasSynced))
  | .list cs => .list (cs.map (sanitizeSiloHtml hasSynced))
  | .section h f cs => .section (sanitizeSiloStr h) (sanitizeSiloStr f) (cs.map (sanitizeSiloHtml hasSynced))
  | .screen t b cs r lt d => .screen (sanitizeSiloStr t) b (cs.map (sanitizeSiloHtml hasSynced)) r lt d
  | .toolbar cs p => .toolbar (cs.map (sanitizeSiloHtml hasSynced)) p
  | .tabs ls is sel f cs => .tabs ls is sel f (cs.map (sanitizeSiloHtml hasSynced))
  | .split sh cs => .split sh (cs.map (sanitizeSiloHtml hasSynced))
  | .sheet t d cs lt sz => .sheet (sanitizeSiloStr t) d (cs.map (sanitizeSiloHtml hasSynced)) lt sz
  | .alert t m cs st => .alert (sanitizeSiloStr t) (sanitizeSiloStr m) (cs.map (sanitizeSiloHtml hasSynced)) st
  | .empty t i m cs => .empty (sanitizeSiloStr t) i (sanitizeSiloStr m) (cs.map (sanitizeSiloHtml hasSynced))
  | .disclosure t e f cs => .disclosure (sanitizeSiloStr t) e f (cs.map (sanitizeSiloHtml hasSynced))
  | .identified i h => .identified i (sanitizeSiloHtml hasSynced h)
  | .decorated d h => .decorated d (sanitizeSiloHtml hasSynced h)
  | other => other

private partial def attachSheetAndKbd (st : WinnowState) : List (Html Msg) → List (Html Msg) × Bool
  | [] => ([], false)
  | c :: cs =>
    match c with
    | .sheet t d scs lt sz =>
      let (scs', ok) := attachSheetAndKbd st scs
      if ok then (.sheet t d scs' lt sz :: cs, true)
      else if st.kbdPath.isSome then (.sheet t d (scs ++ [kbdSection st]) lt sz :: cs, true)
      else (.sheet t d scs lt sz :: cs, true)
    | .list items =>
      let (cs', ok) := attachSheetAndKbd st cs
      if ok then (c :: cs', true)
      else if st.kbdPath.isSome then (.list (items ++ [kbdSection st]) :: cs, true)
      else (c :: cs, false)
    | other =>
      let (cs', ok) := attachSheetAndKbd st cs
      (other :: cs', ok)

private def addExitButton (stage : Stage) (cs : List (Html Msg)) : List (Html Msg) :=
  let exitBtn : Html Msg := .button "Silo" .plain (some (.openURL "silo://exit"))
  let extra : List (Html Msg) :=
    if stage == .ready then [.button "Sync" .plain (some .syncNow), exitBtn]
    else [exitBtn]
  if hasToolbar cs then
    cs.map fun
      | .toolbar bs p => .toolbar (bs ++ extra) p
      | other => other
  else
    [.toolbar extra] ++ cs

private def injectBackToSilo (st : WinnowState) (v : Html Msg) : Html Msg :=
  match sanitizeSiloHtml st.hasSynced v with
  | .screen title back cs onRefresh largeTitle depth =>
    let (cs1, _) := attachSheetAndKbd st cs
    match back with
    | none => .screen title none (addExitButton st.model.stage cs1) onRefresh largeTitle depth
    | some _ => .screen title back cs1 onRefresh largeTitle depth
  | other => other

/-- Shown while the vault holds a request: there is nothing to do here until the person has answered there. -/
private def waitView (job : VaultJob) : Html Msg :=
  let what := match job with
    | .create => "It shows your new recovery words. Write them down before you go on."
    | .importWords => "It asks you before it keeps these recovery words."
    | .showWords => "It shows your recovery words."
    | .erase => "It asks you before it erases this wallet."
    | .sign _ => "Check the address, the amount and the fee there, then approve or decline."
  .screen "Winnow" none (addExitButton .loading [.empty "Look at the vault's screen" "lock.shield" what []]) none false 0

private def sayDone : Html Msg → Html Msg
  | .screen title back cs onRefresh largeTitle depth =>
    .screen title back (.labeled "Recovery words" "Done" :: cs) onRefresh largeTitle depth
  | other => other

@[export ln_uk_view_wire]
def viewWire (st : WinnowState) : Html Msg × Wire :=
  let v := match st.vaultWait with
    | some w => waitView w.job
    | none =>
      let app := injectBackToSilo st (WinnowApp.view st.model)
      if st.wordsShown then sayDone app else app
  (v, v.toWire)

private partial def unwrapHtml : Html Msg → Html Msg
  | .identified _ h => unwrapHtml h
  | .decorated _ h => unwrapHtml h
  | h => h

private def isSecureInputKind : LeanNative.InputKind → Bool
  | .secure => true
  | _ => false

private def inputPropsAt (v : Html Msg) (path : List Nat) (fallback : String) :
    String × Bool × String :=
  match v.at? path with
  | some h =>
    match unwrapHtml h with
    | .input k lbl pl val _ _ => (val, isSecureInputKind k, if lbl.isEmpty then pl else lbl)
    | .field pl val _ _ => (val, false, pl)
    | _ => (fallback, false, "")
  | none => (fallback, false, "")

private partial def collectInputPathsAux (h : Html Msg) (revPath : List Nat) : List (List Nat) :=
  match unwrapHtml h with
  | .input .. | .field .. => [revPath.reverse]
  | node =>
    let cs := node.children
    let rec go (i : Nat) : List (Html Msg) → List (List Nat)
      | [] => []
      | c :: rest => collectInputPathsAux c (i :: revPath) ++ go (i + 1) rest
    go 0 cs

private def collectInputPaths (v : Html Msg) : List (List Nat) :=
  collectInputPathsAux v []

def openKbdWithSecure (st : WinnowState) (v : Html Msg) (path : List Nat) (fallbackVal : String) (wireIsSec : Bool) : WinnowState :=
  let (realVal, isSecTree, lbl) := inputPropsAt v path fallbackVal
  { st with kbdPath := some path, kbdText := realVal, kbdSecure := isSecTree || wireIsSec, kbdLabel := lbl }

@[export ln_uk_open_kbd]
def openKbd (st : WinnowState) (v : Html Msg) (path : List Nat) (fallbackVal : String) : WinnowState :=
  openKbdWithSecure st v path fallbackVal false

@[export ln_uk_kbd_active]
def kbdActive (st : WinnowState) : UInt8 :=
  if st.kbdPath.isSome then 1 else 0

@[export ln_uk_kbd_path]
def kbdPathList (st : WinnowState) : List Nat :=
  st.kbdPath.getD []

@[export ln_uk_dispatch]
def dispatch (v : Html Msg) (path : List Nat) (ev : LeanNative.Event) : Option Msg :=
  v.dispatch path ev

private def setKbdTextAndDispatch (st : WinnowState) (nextText : String) (v : Html Msg) : BaseIO WinnowState := do
  let st1 := { st with kbdText := nextText }
  match st.kbdPath with
  | none => return st1
  | some path =>
    match v.dispatch path (.input nextText) with
    | some appMsg =>
      let (m1, cs) := WinnowApp.step appMsg st1.model
      runCmds { st1 with model := m1 } cs
    | none => return st1

private def applyKbdCmd (st : WinnowState) (cmd : String) (v : Html Msg) : BaseIO WinnowState := do
  if cmd == "DONE" || cmd == "OK" then
    return { st with kbdPath := none, kbdSecure := false, kbdLabel := "" }
  if cmd == "Aa" then
    return { st with kbdUpper := true }
  if cmd == "aa" then
    return { st with kbdUpper := false }
  if cmd == "SYM" then
    return { st with kbdDigits := true }
  if cmd == "123" || cmd == "abc" then
    return { st with kbdDigits := if cmd == "abc" then false else !st.kbdDigits }
  let nextText :=
    if cmd == "BKSP" || cmd == "DEL" || cmd == "<=" then String.ofList st.kbdText.toList.dropLast
    else if cmd == "SPC" then st.kbdText ++ " "
    else if cmd == "CLR" then ""
    else st.kbdText ++ cmd
  setKbdTextAndDispatch st nextText v

private def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && natListEq xs ys
  | _, _ => false

@[export ln_uk_key_event]
def handleKeyEvent (st : WinnowState) (v : Html Msg) (raw : ByteArray) : BaseIO WinnowState := do
  if raw.size == 0 then return st
  let b0 := raw.get! 0
  if b0 == 0x1B then
    if st.kbdPath.isSome then
      return { st with kbdPath := none, kbdSecure := false, kbdLabel := "" }
    return st
  if b0 == 0x09 then
    let inputs := collectInputPaths v
    match inputs with
    | [] => return st
    | first :: _ =>
      let nextPath :=
        match st.kbdPath with
        | none => first
        | some cur =>
          let rec findNext : List (List Nat) → List Nat
            | [] => first
            | [p] => if natListEq p cur then first else first
            | p :: q :: rest => if natListEq p cur then q else findNext (q :: rest)
          findNext inputs
      return openKbd st v nextPath ""
  let mut curSt := st
  if curSt.kbdPath.isNone then
    match collectInputPaths v with
    | first :: _ => curSt := openKbd curSt v first ""
    | [] => return curSt
  if b0 == 0x08 || b0 == 0x7F then
    return (← applyKbdCmd curSt "<=" v)
  if b0 == 0x15 then
    return (← applyKbdCmd curSt "CLR" v)
  if b0 == 0x0D || b0 == 0x0A then
    let path := curSt.kbdPath.getD []
    let stClosed : WinnowState := { curSt with kbdPath := none, kbdSecure := false, kbdLabel := "" }
    match v.dispatch path .submit with
    | some appMsg =>
      let (m1, cs) := WinnowApp.step appMsg stClosed.model
      return (← runCmds { stClosed with model := m1 } cs)
    | none => return stClosed
  let filtered := ByteArray.mk (raw.data.filter fun b => b >= 0x20 && b != 0x7F)
  match String.fromUTF8? filtered with
  | some s =>
    if s.isEmpty then return curSt
    setKbdTextAndDispatch curSt (curSt.kbdText ++ s) v
  | none => return curSt

@[export ln_uk_step_state]
def stepState (st : WinnowState) (v : Html Msg) (msg : Msg) : BaseIO WinnowState := do
  match msg with
  | .setExpanded key false =>
    if key.startsWith "__kbd:" then
      let cmd := (key.drop 6).toString
      return (← applyKbdCmd st cmd v)
  | _ => pure ()
  let (m1, cs) := WinnowApp.step msg st.model
  -- Enforce Signet/Testnet invariant: never allow accidental mainnet default
  let m2 := if m1.forcedNetwork.isNone then { m1 with forcedNetwork := some .signet } else m1
  -- Auto-close inline keyboard whenever a non-keyboard UI action / modal dismiss / route change runs
  let stClosed : WinnowState := { st with
    model := m2, wordsShown := false, kbdPath := none, kbdText := "", kbdSecure := false, kbdLabel := "" }
  runCmds stClosed cs

@[export ln_uk_sync_state]
def syncState (st : WinnowState) : BaseIO WinnowState := do
  let (m1, cs) := WinnowApp.step .syncNow st.model
  runCmds { st with model := m1 } cs

def bootSelfTestWithState : BaseIO (UInt64 × WinnowState) := do
  -- 1. The vault's answers are read as DESIGN.md writes them
  let reply (fields : String) : ByteArray := ("{\"id\":1,\"result\":{" ++ fields ++ "}}").toUTF8
  let tVault :=
    (match VaultClient.readTicket (reply "\"ok\":true,\"ticket\":\"a1b2\"") with
     | .ok t => t.json == "\"a1b2\"" | .error _ => false) &&
    (match VaultClient.readTicket (reply "\"ok\":false,\"code\":\"busy\",\"message\":\"Busy\"") with
     | .error why => why == "Busy" | .ok _ => false) &&
    (match VaultClient.readResult (reply "\"ok\":true,\"state\":\"waiting\"") with
     | .waiting => true | _ => false) &&
    (match VaultClient.readResult (reply "\"ok\":true,\"state\":\"declined\"") with
     | .declined => true | _ => false)
  -- 2. BIP86 Signet addresses from a public account (the words "abandon … about"), then UTXO/fee parsing, coin
  --    selection and the request the vault would be asked to sign
  let sample : VaultClient.Account :=
    { key33 := decodeHex "02cfbd7100311e0e85844c3738728314394eb8302a6b5070d692e41b14ba818090" 33
      chain := decodeHex "01835c0b51218376c61455428a9f47bfcce1f6ce8397ead7b00387e9d9ea5683" 32 }
  let derived : Except String (String × ByteArray × ByteArray) := do
    let acct ← publicAccount sample
    let (addr, spk) ← deriveSignetTaprootForAcct acct false 0
    return (addr, spk, (← deriveSignetTaprootForAcct acct true changeIdx).2)
  let tDerive ← match derived with
    | .error err =>
      hvcLog s!"[WINNOW/ERR] derive: {err}\n"
      pure false
    | .ok (addr, spk, chgSpk) =>
      hvcLog s!"[WINNOW/TEST] signet_addr={addr}\n"
      let sampleUtxoJson := "[{\"txid\":\"23f82536f271efa6195fe6a1f72518ea8907da5f3923219716bece34e99a381e\",\"vout\":1,\"status\":{\"confirmed\":true,\"block_height\":45186},\"value\":10000}]"
      let fees := parseFeesJson "{\"fastestFee\":3,\"halfHourFee\":2,\"hourFee\":1,\"minimumFee\":1}" {}
      let askOk ← match selectSignetUtxos (parseUtxoList sampleUtxoJson false 0 spk) spk chgSpk 2000 (fees.halfHrSatVb * 1000) with
        | .ok (sel, feeSats, chgSats) =>
          let (coins, outputs) := signRequest
            { inputs := { destination := addr, amount := "2000", network := .signet }
              summary := { destination := addr, amount := 2000, fee := feeSats, feeRateMilli := 2000,
                           inputCount := sel.length, change := chgSats, locktimeLagsTip := false }
              destAddr := addr, destSpk := spk, amountSats := 2000, feeSats := feeSats,
              changeSats := chgSats, selected := sel }
          let args := VaultClient.signArgs coins outputs 335000
          let wanted := "{\"inputs\":[{\"txid\":\"23f82536f271efa6195fe6a1f72518ea8907da5f3923219716bece34e99a381e\",\"vout\":1,\"sats\":10000,\"change\":false,\"index\":0}],\"outputs\":[{\"script\":\"" ++
            encodeHex spk ++ "\",\"sats\":2000},{\"changeIndex\":0,\"sats\":" ++ Nat.repr (8000 - feeSats) ++ "}],\"lockTime\":335000}"
          pure (args == wanted)
        | .error e =>
          hvcLog s!"[WINNOW/ERR] select: {e}\n"
          pure false
      pure (addr == "tb1p8wpt9v4frpf3tkn0srd97pksgsxc5hs52lafxwru9kgeephvs7rqlqt9zj" && fees.fastestSatVb == 3 && askOk)
  -- 3. Exercise View -> Wire rendering with Back to Silo injection (reusing initialized state!)
  let st ← initState
  let (_, wire) := viewWire st
  let tWire := match wire with | .screen .. => true | _ => false
  let mut passed : UInt64 := 0
  if tVault then passed := passed ||| 1
  if tDerive then passed := passed ||| 2
  if tWire then passed := passed ||| 4
  return (passed, st)

@[export ln_uk_boot_self_test]
def bootSelfTest : BaseIO UInt64 := do
  let (mask, _) ← bootSelfTestWithState
  return mask

end WinnowEl1
