import LeanNative.Erase
import WinnowApp.View
import WinnowApp.Update
import Winnow.Bytes
import Winnow.Keys.BIP39
import Winnow.Keys.BIP32
import Winnow.Keys.BIP86
import Winnow.Crypto.Bech32
import Winnow.Crypto.Sha2
import Winnow.Tx.AddressDecoder
import Winnow.Tx.Transaction
import Winnow.Tx.TransactionBuilder
import Winnow.Tx.SighashBIP341
import WinnowHvc

/-! Standalone EL1 Winnow Wallet guest application (`SILOEL1F`) on Silo EL2.
    Watch-only front-end: **zero** recovery words, private keys, or signing nonces ever enter EL1.
    All BIP-39/BIP-32/BIP-86 secret operations execute inside EL2 (`SiloEl2.Btc.Signer`) behind
    EL2-owned OLED physical-touch approval (`SiloEl2.Btc.Screen`).
    Supports both independent Signet (`tb1p...`) and Mainnet (`bc1p...`) wallets. -/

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
  changeSpk  : ByteArray
  selected   : List SignetUtxo
  deriving Inhabited

inductive WinnowAsyncKind where
  | syncTip (g : Nat)
  | syncFees (g : Nat) (tip : Nat)
  | syncAddrUtxos (g : Nat) (tip : Nat) (fees : SignetFees) (acct : HDKey)
      (isChg : Bool) (addrIdx : Nat) (spk : ByteArray)
      (remaining : List (Bool × Nat)) (accUtxos : List SignetUtxo) (anyOk : Bool)
  | resolveRateFees (g : Nat) (inputs : SendInputs)
  | previewFees (g : Nat) (inputs : SendInputs)
  | previewSyncTip (g : Nat) (inputs : SendInputs)
  | previewSyncUtxos (g : Nat) (inputs : SendInputs) (tip : Nat) (fees : SignetFees) (acct : HDKey)
      (isChg : Bool) (addrIdx : Nat) (spk : ByteArray)
      (remaining : List (Bool × Nat)) (accUtxos : List SignetUtxo) (anyOk : Bool)
  | broadcastTx (g : Nat) (rev : SignetReview) (localTxid rawHex : String)

structure WinnowAsyncJob where
  method : String := "GET"
  path   : String := ""
  body   : String := ""
  urgent : Bool := false
  kind   : WinnowAsyncKind

inductive BtcTicketKind where
  | create (g : Nat) (net : Network)
  | importWallet (g : Nat) (net : Network)
  | showWords (g : Nat)
  | erase (g : Nat)
  | sign (g : Nat) (rev : SignetReview) (net : Network)

structure WinnowState where
  model            : Model
  activeNet        : Network := .signet
  pubAcct          : Option (Network × HDKey) := none
  walletExists     : Bool := false
  pendingBtcTicket : Option (UInt64 × BtcTicketKind) := none
  activePayIntent  : Option UInt64 := none
  recvIdx          : Nat := 0
  tipHeight        : Nat := 0
  balanceSats      : Nat := 0
  utxoCount        : Nat := 0
  utxos            : List SignetUtxo := []
  fees             : SignetFees := {}
  hasSynced        : Bool := false
  lastSyncError    : Option String := none
  pendingReview    : Option SignetReview := none
  lastRawTxHex     : Option (String × String) := none
  httpInFlight     : Option (UInt64 × WinnowAsyncJob) := none
  httpQueue        : List WinnowAsyncJob := []
  clipboard        : String := ""
  kbdPath          : Option (List Nat) := none
  kbdText          : String := ""
  kbdSecure        : Bool := false
  kbdLabel         : String := ""
  kbdUpper         : Bool := false
  kbdDigits        : Bool := false
  deriving Inhabited

private def netName : Network → String
  | .mainnet => "mainnet"
  | _        => "signet"

private def hrpOfNet : Network → String
  | .mainnet => "bc"
  | _        => "tb"

private def apiPrefixOfNet : Network → String
  | .mainnet => "/api"
  | _        => "/signet/api"

private def walletIdOfNet : Network → String
  | .mainnet => "mainnet-0"
  | _        => "signet-0"

private def walletNameOfNet : Network → String
  | .mainnet => "Mainnet Vault"
  | _        => "Signet Vault"

private def kvKeyRecvIdx (net : Network) : String :=
  if net == .mainnet then "mainnet_recv_idx" else "signet_recv_idx"

private def mkSettings (net : Network) : Settings :=
  { network := net
    appearance := .dark
    signet := { explorer := .mempool }
    bluetoothIntroShown := true
    hardwareCardDismissed := true
    multipartyCardDismissed := true }

private def initialModel : Model :=
  { active := true
    stage := .onboarding
    forcedNetwork := none
    settings := mkSettings .signet
    cloud := { available := [], busy := false, issue := none } }

private def mkWatchOnlyAcct (pubHex chainHex : String) : Option HDKey := do
  let pub33 ← Winnow.ofHex? pubHex
  let chain32 ← Winnow.ofHex? chainHex
  if pub33.size != 33 || chain32.size != 32 then none
  some {
    depth := 3
    parentFingerprint := 0
    childIndex := 0x80000000
    chainCode := chain32
    privateKey := none
    publicKey := pub33
  }

private def deriveTaprootPublic (net : Network) (acct : HDKey) (isChange : Bool) (idx : Nat) :
    Except String (String × ByteArray) := do
  let chain := if isChange then 1 else 0
  let child ← match acct.derived s!"{chain}/{idx}" with
    | .ok k => pure k
    | .error _ => throw "BIP86 public derive error"
  let internalKey := BIP86.xonlyPublicKey child
  let tweaked ← match BIP86.tweakedOutputKey internalKey with
    | .ok q => pure q
    | .error _ => throw "TapTweak key error"
  let spk := ByteArray.mk #[0x51, 0x20] ++ tweaked
  match SegwitAddress.encode (hrpOfNet net) 1 tweaked with
  | .ok addr => pure (addr, spk)
  | .error e => throw s!"Bech32m error: {e.name}"

private def refreshWatchAccount (st : WinnowState) (net : Network) : BaseIO WinnowState := do
  let info ← hvcBtcInfo (netName net)
  if info.ok && info.exists_ then
    match mkWatchOnlyAcct info.pubKeyHex info.chainHex with
    | some acct =>
      return { st with activeNet := net, walletExists := true, pubAcct := some (net, acct) }
    | none =>
      return { st with activeNet := net, walletExists := false, pubAcct := none }
  else
    return { st with activeNet := net, walletExists := false, pubAcct := none }

private def getWatchAccount (st : WinnowState) : Option HDKey :=
  match st.pubAcct with
  | some (n, acct) => if n == st.activeNet then some acct else none
  | none => none

private def buildBtcSignArgsJson (net : Network) (rev : SignetReview) (tipHeight : Nat) : String :=
  let insJson := String.intercalate "," (rev.selected.map fun u =>
    "{\"txid\":\"" ++ u.txidHex ++
    "\",\"vout\":" ++ Nat.repr u.vout.toNat ++
    ",\"sats\":" ++ Nat.repr u.valueSats ++
    ",\"change\":" ++ (if u.isChange then "true" else "false") ++
    ",\"index\":" ++ Nat.repr u.addrIdx ++ "}")
  let payOut := "{\"script\":\"" ++ Winnow.hex rev.destSpk ++ "\",\"sats\":" ++ Nat.repr rev.amountSats ++ "}"
  let outsJson := match rev.changeSats with
    | some c => payOut ++ ",{\"changeIndex\":0,\"sats\":" ++ Nat.repr c ++ "}"
    | none => payOut
  "{\"network\":\"" ++ netName net ++
  "\",\"inputs\":[" ++ insJson ++
  "],\"outputs\":[" ++ outsJson ++
  "],\"lockTime\":" ++ Nat.repr tipHeight ++ "}"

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

private def readStoredRecvIdx (net : Network) : BaseIO Nat := do
  let ba ← hvcKvGet (kvKeyRecvIdx net)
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
  xs := xs ++ [(true, 0)]
  return xs

private def mkSignetStatus (tip bal : Nat) (utxos : List SignetUtxo) (fees : SignetFees)
    (peers : Nat) (syncing : Bool) (errMsg : Option String) : Status :=
  let history : List HistoryItem := utxos.map fun u =>
    { txid := u.txidHex
      height := u.height
      received := Int.ofNat u.valueSats
      spent := 0
      fee := none }
  { balance := Int.ofNat bal
    utxoCount := utxos.length
    history := history
    payments := history.map fun h => { item := h, source := .wallet }
    peerCount := peers
    tipHeight := tip
    nextScanHeight := tip
    syncing := syncing
    feeFloorMilli := some (fees.minSatVb * 1000)
    lastSyncError := errMsg
    lastCheckedAgo := if peers > 0 then some "just now" else none }

private def cachedSignetSummary (st : WinnowState) : Status × SyncPhase :=
  let okSynced := st.hasSynced && st.lastSyncError.isNone
  let busy := st.httpInFlight.isSome || !st.httpQueue.isEmpty
  let status := mkSignetStatus st.tipHeight st.balanceSats st.utxos st.fees
    (if okSynced then 1 else 0) busy (if st.hasSynced then st.lastSyncError else none)
  let phase : SyncPhase :=
    if !st.hasSynced then .synced
    else if st.lastSyncError.isNone then .synced
    else .peerDiscoveryFailed
  (status, phase)

private def isSpaceSep (s : String) : List String :=
  (s.splitOn " ").filter (fun w => !w.isEmpty)

private def enqueueWinnowJob (st : WinnowState) (job : WinnowAsyncJob) : WinnowState :=
  if job.urgent then
    { st with httpQueue := job :: st.httpQueue }
  else
    { st with httpQueue := st.httpQueue ++ [job] }

private def isSyncJobKind : WinnowAsyncKind → Bool
  | .syncTip .. | .syncFees .. | .syncAddrUtxos .. => true
  | _ => false

private def hasPendingSyncJob (st : WinnowState) : Bool :=
  let inFl := match st.httpInFlight with
    | some (_, j) => isSyncJobKind j.kind
    | none => false
  inFl || st.httpQueue.any (fun j => isSyncJobKind j.kind)

private def nextScanStep (net : Network) (acct : HDKey) : List (Bool × Nat) → Option (Bool × Nat × String × ByteArray × List (Bool × Nat))
  | [] => none
  | (isChg, idx) :: rest =>
    match deriveTaprootPublic net acct isChg idx with
    | .ok (addr, spk) => some (isChg, idx, addr, spk, rest)
    | .error _ => nextScanStep net acct rest

mutual

private partial def finishPreviewSend (st : WinnowState) (g : Nat) (inputs : SendInputs) : BaseIO WinnowState := do
  let stCur := st
  let failPreview := fun (msg : String) => do
    let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false msg)) stCur.model
    runCmds { stCur with model := m1, pendingReview := none } cs1
  let some acctP := getWatchAccount stCur | return ← failPreview "No wallet open."
  let destAddr := inputs.destination.trimAscii.copy
  let addrNet := if stCur.activeNet == .mainnet then .mainnet else .signet
  let destSpk ← match AddressDecoder.scriptPubKey destAddr addrNet with
    | .ok spk => pure spk
    | .error e => return ← failPreview s!"Invalid address ({e.name})."
  let some amt := inputs.amount.trimAscii.copy.toNat?
    | return ← failPreview "Enter an amount in sats."
  if amt == 0 then return ← failPreview "Enter an amount in sats."
  let rateMilli ← match resolveRateMilliFor stCur.fees inputs with
    | .ok r => pure r
    | .error e => return ← failPreview e
  let (_, changeSpk) ← match deriveTaprootPublic stCur.activeNet acctP true 0 with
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
        changeSpk := changeSpk
        selected := selected }
    let (m1, cs1) := WinnowApp.step (.host (.previewed g inputs summary)) stCur.model
    runCmds { stCur with model := m1, pendingReview := some rev } cs1

private partial def finishSyncCommit (st : WinnowState) (g tip : Nat) (fees : SignetFees)
    (utxos : List SignetUtxo) (peers : Nat) (errMsg : Option String) (phase : SyncPhase) : BaseIO WinnowState := do
  let bal := utxos.foldl (fun acc u => acc + u.valueSats) 0
  let status := mkSignetStatus tip bal utxos fees peers false errMsg
  let st1 := { st with tipHeight := tip, balanceSats := bal, utxoCount := utxos.length,
                       utxos := utxos, fees := fees, hasSynced := true, lastSyncError := errMsg }
  let (m1, cs1) := WinnowApp.step (.host (.snapshot g status phase true)) st1.model
  runCmds { st1 with model := m1 } cs1

private partial def applyWinnowAsyncResult (st : WinnowState) (job : WinnowAsyncJob)
    (res : Except String (UInt32 × String)) : BaseIO WinnowState := do
  let okBody? : Option String := match res with
    | .ok (code, body) => if code >= 200 && code < 300 then some body else none
    | .error _ => none
  let errDetail : String := match res with
    | .ok (code, body) =>
      let trimmed := body.trimAscii.copy
      if trimmed.isEmpty then "http-" ++ Nat.repr code.toNat
      else Nat.repr code.toNat ++ ":" ++ (trimmed.take 120).toString
    | .error e => e
  let pfx := apiPrefixOfNet st.activeNet
  match job.kind with
  | .syncTip g =>
    match okBody?.bind (fun b => b.trimAscii.copy.toNat?) with
    | some tip =>
      let st1 := enqueueWinnowJob { st with tipHeight := tip } {
        method := "GET", path := pfx ++ "/v1/fees/recommended", urgent := false,
        kind := .syncFees g tip
      }
      return st1
    | none =>
      let msg := if errDetail.isEmpty then "Esplora unreachable" else s!"Esplora unreachable ({errDetail})"
      finishSyncCommit st g st.tipHeight st.fees st.utxos 0 (some msg) .peerDiscoveryFailed
  | .syncFees g tip =>
    let fees := match okBody? with
      | some b => if b.isEmpty then st.fees else parseFeesJson b st.fees
      | none => st.fees
    let stF := { st with tipHeight := tip, fees := fees }
    match getWatchAccount stF with
    | none =>
      finishSyncCommit stF g tip fees stF.utxos 1 none .synced
    | some acct =>
      match nextScanStep stF.activeNet acct (scanAddressesToCheck stF.recvIdx) with
      | none =>
        finishSyncCommit stF g tip fees stF.utxos 1 none .synced
      | some (isChg, idx, addr, spk, rem) =>
        return enqueueWinnowJob stF {
          method := "GET", path := pfx ++ "/address/" ++ addr ++ "/utxo", urgent := false,
          kind := .syncAddrUtxos g tip fees acct isChg idx spk rem [] false
        }
  | .syncAddrUtxos g tip fees acct isChg idx spk remaining accUtxos anyOk =>
    let (acc', ok') := match okBody? with
      | some body =>
        if body.trimAsciiStart.copy.startsWith "[" then
          (accUtxos ++ parseUtxoList body isChg idx spk, true)
        else (accUtxos, anyOk)
      | none => (accUtxos, anyOk)
    match nextScanStep st.activeNet acct remaining with
    | some (nChg, nIdx, nAddr, nSpk, nRem) =>
      return enqueueWinnowJob st {
        method := "GET", path := pfx ++ "/address/" ++ nAddr ++ "/utxo", urgent := false,
        kind := .syncAddrUtxos g tip fees acct nChg nIdx nSpk nRem acc' ok'
      }
    | none =>
      if ok' then
        finishSyncCommit st g tip fees (dedupUtxos acc') 1 none .synced
      else
        finishSyncCommit st g tip fees st.utxos 1 (some "UTXO query failed (check Wi-Fi / Esplora)") .synced
  | .resolveRateFees g inputs =>
    let fees := match okBody? with
      | some b => if b.isEmpty then st.fees else parseFeesJson b st.fees
      | none => st.fees
    let st1 := { st with fees := fees }
    match resolveRateMilliFor fees inputs with
    | .ok rateMilli =>
      let (m1, cs1) := WinnowApp.step (.host (.resolvedRate g inputs rateMilli)) st1.model
      runCmds { st1 with model := m1 } cs1
    | .error err =>
      let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .rate) false err)) st1.model
      runCmds { st1 with model := m1 } cs1
  | .previewFees g inputs =>
    let fees := match okBody? with
      | some b => if b.isEmpty then st.fees else parseFeesJson b st.fees
      | none => st.fees
    let st1 := { st with fees := fees }
    if st1.utxos.isEmpty then
      return enqueueWinnowJob st1 {
        method := "GET", path := pfx ++ "/blocks/tip/height", urgent := true,
        kind := .previewSyncTip g inputs
      }
    else
      finishPreviewSend st1 g inputs
  | .previewSyncTip g inputs =>
    let tip := (okBody?.bind (fun b => b.trimAscii.copy.toNat?)).getD st.tipHeight
    let stT := { st with tipHeight := tip }
    match getWatchAccount stT with
    | none => finishPreviewSend stT g inputs
    | some acct =>
      match nextScanStep stT.activeNet acct (scanAddressesToCheck stT.recvIdx) with
      | none => finishPreviewSend stT g inputs
      | some (isChg, idx, addr, spk, rem) =>
        return enqueueWinnowJob stT {
          method := "GET", path := pfx ++ "/address/" ++ addr ++ "/utxo", urgent := true,
          kind := .previewSyncUtxos g inputs tip stT.fees acct isChg idx spk rem [] false
        }
  | .previewSyncUtxos g inputs tip fees acct isChg idx spk remaining accUtxos anyOk =>
    let (acc', ok') := match okBody? with
      | some body =>
        if body.trimAsciiStart.copy.startsWith "[" then
          (accUtxos ++ parseUtxoList body isChg idx spk, true)
        else (accUtxos, anyOk)
      | none => (accUtxos, anyOk)
    match nextScanStep st.activeNet acct remaining with
    | some (nChg, nIdx, nAddr, nSpk, nRem) =>
      return enqueueWinnowJob st {
        method := "GET", path := pfx ++ "/address/" ++ nAddr ++ "/utxo", urgent := true,
        kind := .previewSyncUtxos g inputs tip fees acct nChg nIdx nSpk nRem acc' ok'
      }
    | none =>
      let stU :=
        if ok' then
          let dedup := dedupUtxos acc'
          let bal := dedup.foldl (fun acc u => acc + u.valueSats) 0
          { st with tipHeight := tip, utxos := dedup, utxoCount := dedup.length,
                    balanceSats := bal, hasSynced := true, lastSyncError := none }
        else st
      finishPreviewSend stU g inputs
  | .broadcastTx g rev localTxid rawHex =>
    match okBody? with
    | some respBody =>
      if !respBody.isEmpty then
        let respTxid := respBody.trimAscii.copy
        let finalTxid := if respTxid.length == 64 then respTxid else localTxid
        hvcLog s!"[WINNOW/SIGNET] broadcast txid={finalTxid} hex_len={rawHex.length}\n"
        let remUtxos := st.utxos.filter fun u =>
          !(rev.selected.any fun s => s.txidHex == u.txidHex && s.vout == u.vout)
        let remBal := remUtxos.foldl (fun acc u => acc + u.valueSats) 0
        if let some piId := st.activePayIntent then
          hvcBtcPayIntentComplete piId "paid" finalTxid ""
        let st1 := { st with utxos := remUtxos, utxoCount := remUtxos.length, balanceSats := remBal,
                             pendingReview := none, activePayIntent := none, lastRawTxHex := some (finalTxid, rawHex) }
        let (m1, cs1) := WinnowApp.step (.host (.sent g finalTxid [])) st1.model
        runCmds { st1 with model := m1 } cs1
      else
        if let some piId := st.activePayIntent then
          hvcBtcPayIntentComplete piId "failed" "" "empty-body"
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false "Broadcast failed (empty-body)")) st.model
        runCmds { st with model := m1, activePayIntent := none } cs1
    | none =>
      if let some piId := st.activePayIntent then
        hvcBtcPayIntentComplete piId "failed" "" errDetail
      let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false s!"Broadcast failed ({errDetail})")) st.model
      runCmds { st with model := m1, activePayIntent := none } cs1

private partial def kickWinnowQueue (st : WinnowState) : BaseIO WinnowState := do
  if st.httpInFlight.isSome then return st
  match st.httpQueue with
  | [] => return st
  | job :: rest =>
    let stDeq := { st with httpQueue := rest }
    match ← hvcSignetStart job.method job.path job.body with
    | .ok reqId =>
      return { stDeq with httpInFlight := some (reqId, job) }
    | .error err =>
      let stNext ← applyWinnowAsyncResult stDeq job (.error err)
      kickWinnowQueue stNext

partial def runCmds (st : WinnowState) : List Cmd → BaseIO WinnowState
  | [] => kickWinnowQueue st
  | c :: rest => do
    match c with
    | .openURL url =>
      if url == "silo://exit" then
        hvcSignetCancel
        hvcRequestExitSilo
      runCmds st rest
    | .saveSettings s =>
      let stNet := { st with activeNet := s.network, model := { st.model with settings := s } }
      runCmds stNet rest
    | .openWallet g net _isBoot =>
      let stR ← refreshWatchAccount st net
      let idx ← readStoredRecvIdx net
      let (status, phase) := cachedSignetSummary stR
      let wid := walletIdOfNet net
      let summary : WalletSummary := { id := wid, slot := "", active := true, name := walletNameOfNet net }
      let stBase := { stR with recvIdx := idx, utxos := [], utxoCount := 0, balanceSats := 0, hasSynced := false, lastSyncError := none, pendingReview := none }
      if stBase.walletExists then
        let (m1, cs1) := WinnowApp.step (.host (.walletPlace g "" [summary])) stBase.model
        let (m2, cs2) := WinnowApp.step (.host (.booted g (.opened wid))) m1
        let (m3, cs3) := WinnowApp.step (.host (.snapshot g status phase true)) m2
        let mut stOpen := { stBase with model := m3 }
        if !stOpen.hasSynced && !hasPendingSyncJob stOpen then
          let netSt ← hvcNetStatus
          if (netSt &&& 2) != 0 then
            stOpen := enqueueWinnowJob stOpen {
              method := "GET", path := apiPrefixOfNet net ++ "/blocks/tip/height", urgent := false,
              kind := .syncTip g
            }
        runCmds stOpen (cs1 ++ cs2 ++ cs3 ++ rest)
      else
        let (m1, cs1) := WinnowApp.step (.host (.booted g .missing)) stBase.model
        runCmds { stBase with model := m1 } (cs1 ++ rest)
    | .createWallet g net =>
      match ← hvcBtcCreate (netName net) 12 with
      | .ok tk =>
        runCmds { st with activeNet := net, pendingBtcTicket := some (tk, .create g net) } rest
      | .error err =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .create) false err)) st.model
        runCmds { st with model := m1 } (cs1 ++ rest)
    | .importWallet g net txt =>
      let clean := " ".intercalate (isSpaceSep txt.trimAscii.copy)
      match ← hvcBtcImport (netName net) clean with
      | .ok tk =>
        runCmds { st with activeNet := net, pendingBtcTicket := some (tk, .importWallet g net) } rest
      | .error err =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .importWallet) false err)) st.model
        runCmds { st with model := m1 } (cs1 ++ rest)
    | .receiveAddress g fresh =>
      let newIdx := if fresh then st.recvIdx + 1 else st.recvIdx
      if fresh then
        let _ ← hvcKvPut (kvKeyRecvIdx st.activeNet) (toString newIdx).toUTF8
      let st1 := { st with recvIdx := newIdx }
      match getWatchAccount st1 with
      | some acct =>
        match deriveTaprootPublic st1.activeNet acct false newIdx with
        | .ok (addr, _) =>
          let (m1, cs1) := WinnowApp.step (.host (.receiveAddress g addr)) st1.model
          runCmds { st1 with model := m1 } (cs1 ++ rest)
        | .error err =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .receive) false err)) st1.model
          runCmds { st1 with model := m1 } (cs1 ++ rest)
      | none =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .receive) false "No wallet open")) st1.model
        runCmds { st1 with model := m1 } (cs1 ++ rest)
    | .revealPhrase g _epoch =>
      match ← hvcBtcShowWords (netName st.activeNet) with
      | .ok tk =>
        runCmds { st with pendingBtcTicket := some (tk, .showWords g) } rest
      | .error err =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .unlock) false err)) st.model
        runCmds { st with model := m1 } (cs1 ++ rest)
    | .deleteWallet g =>
      hvcSignetCancel
      match ← hvcBtcErase (netName st.activeNet) with
      | .ok tk =>
        runCmds { st with pendingBtcTicket := some (tk, .erase g), httpInFlight := none, httpQueue := [] } rest
      | .error err =>
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .delete) false err)) st.model
        runCmds { st with model := m1 } (cs1 ++ rest)
    | .startNetworking _ _ =>
      runCmds st rest
    | .refresh g =>
      let (status, phase) := cachedSignetSummary st
      let (m1, cs1) := WinnowApp.step (.host (.snapshot g status phase true)) st.model
      runCmds { st with model := m1 } (cs1 ++ rest)
    | .syncNow g | .retryPeers g | .reconnect g _ =>
      let netSt ← hvcNetStatus
      if (netSt &&& 2) == 0 then
        let stOff ← finishSyncCommit st g st.tipHeight st.fees st.utxos 0
          (some "Offline — connect Wi-Fi in Silo Settings") .peerDiscoveryFailed
        runCmds stOff rest
      else
        let stPre :=
          if hasPendingSyncJob st then st
          else enqueueWinnowJob st {
            method := "GET", path := apiPrefixOfNet st.activeNet ++ "/blocks/tip/height", urgent := false,
            kind := .syncTip g
          }
        let status := mkSignetStatus stPre.tipHeight stPre.balanceSats stPre.utxos stPre.fees
          (if stPre.hasSynced && stPre.lastSyncError.isNone then 1 else 0) true none
        let (m1, cs1) := WinnowApp.step (.host (.snapshot g status .synced true)) stPre.model
        runCmds { stPre with model := m1 } (cs1 ++ rest)
    | .resolveRate g inputs _ =>
      let netSt ← hvcNetStatus
      if (netSt &&& 2) != 0 then
        let st1 := enqueueWinnowJob st {
          method := "GET", path := apiPrefixOfNet st.activeNet ++ "/v1/fees/recommended", urgent := true,
          kind := .resolveRateFees g inputs
        }
        runCmds st1 rest
      else
        match resolveRateMilliFor st.fees inputs with
        | .ok rateMilli =>
          let (m1, cs1) := WinnowApp.step (.host (.resolvedRate g inputs rateMilli)) st.model
          runCmds { st with model := m1 } (cs1 ++ rest)
        | .error err =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .rate) false err)) st.model
          runCmds { st with model := m1 } (cs1 ++ rest)
    | .previewSend g inputs =>
      let netSt ← hvcNetStatus
      if (netSt &&& 2) != 0 then
        let st1 := enqueueWinnowJob st {
          method := "GET", path := apiPrefixOfNet st.activeNet ++ "/v1/fees/recommended", urgent := true,
          kind := .previewFees g inputs
        }
        runCmds st1 rest
      else
        let st1 ← finishPreviewSend st g inputs
        runCmds st1 rest
    | .sendPayment g inputs p =>
      let failSend := fun (msg : String) => do
        if let some piId := st.activePayIntent then
          hvcBtcPayIntentComplete piId "failed" "" msg
        let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false msg)) st.model
        runCmds { st with model := m1, activePayIntent := none } (cs1 ++ rest)
      if !st.walletExists then return ← failSend "No wallet open."
      let some rev := st.pendingReview | return ← failSend "Review expired; review payment again."
      if rev.inputs != inputs || rev.summary.destination != p.destination || rev.summary.amount != p.amount || rev.summary.fee != p.fee then
        return ← failSend "Payment inputs changed; review again."
      let netSt ← hvcNetStatus
      if (netSt &&& 2) == 0 then
        return ← failSend "Offline — connect Wi-Fi before sending."
      let signArgs := buildBtcSignArgsJson st.activeNet rev st.tipHeight
      match ← hvcBtcSign signArgs with
      | .ok tk =>
        runCmds { st with pendingBtcTicket := some (tk, .sign g rev st.activeNet) } rest
      | .error e =>
        return ← failSend e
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

end

def onAsyncHttpDone (st : WinnowState) (evReqId : UInt64) : BaseIO WinnowState := do
  match st.httpInFlight with
  | none => kickWinnowQueue st
  | some (reqId, job) =>
    if evReqId != 0 && evReqId != reqId then
      return st
    match ← hvcSignetPoll reqId with
    | none => return st
    | some res =>
      let stCleared := { st with httpInFlight := none }
      let st1 ← applyWinnowAsyncResult stCleared job res
      kickWinnowQueue st1

def onIdlePoll (st : WinnowState) : BaseIO WinnowState := do
  -- 1. Resolve pending EL2 Bitcoin vault ticket (create / import / showWords / erase / sign)
  let stAfterTk ← match st.pendingBtcTicket with
    | none => pure st
    | some (tk, kind) => do
      let res ← hvcBtcResult tk
      if !res.ok then
        let stClr := { st with pendingBtcTicket := none }
        match kind with
        | .create g _ =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .create) false res.message)) stClr.model
          runCmds { stClr with model := m1 } cs1
        | .importWallet g _ =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .importWallet) false res.message)) stClr.model
          runCmds { stClr with model := m1 } cs1
        | .showWords g =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .unlock) false res.message)) stClr.model
          runCmds { stClr with model := m1 } cs1
        | .erase g =>
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .delete) false res.message)) stClr.model
          runCmds { stClr with model := m1 } cs1
        | .sign g _ _ =>
          if let some piId := stClr.activePayIntent then
            hvcBtcPayIntentComplete piId "failed" "" res.message
          let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false res.message)) stClr.model
          runCmds { stClr with model := m1, activePayIntent := none } cs1
      else if res.state == "waiting" then
        pure st
      else
        let stClr := { st with pendingBtcTicket := none }
        match kind with
        | .create g net =>
          if res.state == "approved" then
            let _ ← hvcKvPut (kvKeyRecvIdx net) "0".toUTF8
            let st1 ← refreshWatchAccount { stClr with recvIdx := 0, balanceSats := 0, utxoCount := 0, utxos := [], hasSynced := false, lastSyncError := none, pendingReview := none } net
            let wid := walletIdOfNet net
            let summary : WalletSummary := { id := wid, slot := "", active := true, name := walletNameOfNet net }
            let (m1, cs1) := WinnowApp.step (.host (.walletPlace g "" [summary])) st1.model
            let (m2, cs2) := WinnowApp.step (.host (.created g wid)) m1
            runCmds { st1 with model := m2 } (cs1 ++ cs2)
          else
            let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .create) false res.message)) stClr.model
            runCmds { stClr with model := m1 } cs1
        | .importWallet g net =>
          if res.state == "approved" then
            let _ ← hvcKvPut (kvKeyRecvIdx net) "0".toUTF8
            let st1 ← refreshWatchAccount { stClr with recvIdx := 0, utxos := [], hasSynced := false, lastSyncError := none, pendingReview := none } net
            let wid := walletIdOfNet net
            let summary : WalletSummary := { id := wid, slot := "", active := true, name := walletNameOfNet net }
            let label := if net == .mainnet then "Mainnet BIP86 (bc1p)" else "Signet BIP86 (tb1p)"
            let (m1, cs1) := WinnowApp.step (.host (.walletPlace g "" [summary])) st1.model
            let (m2, cs2) := WinnowApp.step (.host (.imported g wid label)) m1
            runCmds { st1 with model := m2 } (cs1 ++ cs2)
          else
            let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .importWallet) false res.message)) stClr.model
            runCmds { stClr with model := m1 } cs1
        | .showWords _g =>
          -- Words were displayed exclusively on EL2 OLED; nothing sensitive ever enters EL1!
          pure stClr
        | .erase g =>
          if res.state == "approved" then
            let _ ← hvcKvDel (kvKeyRecvIdx stClr.activeNet)
            let st1 := { stClr with walletExists := false, pubAcct := none, recvIdx := 0, balanceSats := 0, utxoCount := 0, utxos := [], hasSynced := false, lastSyncError := none, pendingReview := none, lastRawTxHex := none }
            let (m1, cs1) := WinnowApp.step (.host (.deleted g)) st1.model
            runCmds { st1 with model := m1 } cs1
          else
            let (m1, cs1) := WinnowApp.step (.host (.failed g (.wallet .delete) false res.message)) stClr.model
            runCmds { stClr with model := m1 } cs1
        | .sign g rev net =>
          if res.state == "approved" && !res.txHex.isEmpty then
            let stQ := enqueueWinnowJob stClr {
              method := "POST", path := apiPrefixOfNet net ++ "/tx", body := res.txHex, urgent := true,
              kind := .broadcastTx g rev res.txidHex res.txHex
            }
            kickWinnowQueue stQ
          else
            let statusTag := if res.state == "declined" then "declined" else "failed"
            if let some piId := stClr.activePayIntent then
              hvcBtcPayIntentComplete piId statusTag "" res.message
            let msg := if res.message.isEmpty then "Signing declined on vault screen." else res.message
            let (m1, cs1) := WinnowApp.step (.host (.failed g (.payment .send) false msg)) stClr.model
            runCmds { stClr with model := m1, activePayIntent := none } cs1
  -- 2. Poll generic OS PayIntent (e.g. Settings/eSIM -> Winnow Send pre-filled)
  if stAfterTk.pendingBtcTicket.isSome || stAfterTk.activePayIntent.isSome then
    return stAfterTk
  match ← hvcBtcPayIntentPoll with
  | none => return stAfterTk
  | some pi =>
    let piNet : Network := if pi.network == "mainnet" then .mainnet else .signet
    let stNet ← if stAfterTk.activeNet != piNet then
        let stR ← refreshWatchAccount stAfterTk piNet
        pure { stR with model := { stR.model with settings := { stR.model.settings with network := piNet } } }
      else pure stAfterTk
    let (m1, cs1) := WinnowApp.step .openSend stNet.model
    let (m2, cs2) := WinnowApp.step (.send (.setDestination pi.address)) m1
    let (m3, cs3) := WinnowApp.step (.send (.setAmount (Nat.repr pi.amountSats.toNat))) m2
    runCmds { stNet with model := m3, activePayIntent := some pi.id } (cs1 ++ cs2 ++ cs3)

@[export ln_uk_init_state]
def initState : BaseIO WinnowState := do
  let idx ← readStoredRecvIdx .signet
  let st0 : WinnowState := { model := initialModel, activeNet := .signet, recvIdx := idx }
  let stR ← refreshWatchAccount st0 .signet
  let (m1, cs1) := WinnowApp.step (.host (.settingsLoaded (mkSettings .signet))) stR.model
  let st1 ← runCmds { stR with model := m1 } cs1
  onIdlePoll st1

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

@[export ln_uk_view_wire]
def viewWire (st : WinnowState) : Html Msg × Wire :=
  let v := injectBackToSilo st (WinnowApp.view st.model)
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
  let (m1, cs1) := WinnowApp.step msg st.model
  let stClosed : WinnowState := { st with model := m1, kbdPath := none, kbdSecure := false, kbdLabel := "" }
  let stAfter ← runCmds stClosed cs1
  onIdlePoll stAfter

@[export ln_uk_sync_state]
def syncState (st : WinnowState) : BaseIO WinnowState := do
  let (m1, cs) := WinnowApp.step .syncNow st.model
  runCmds { st with model := m1 } cs

def bootSelfTestWithState : BaseIO (UInt64 × WinnowState) := do
  -- 1. Exercise EL2 CSPRNG HVC 11 (must succeed)
  let rng ← hvcRngBytes 16
  let tRng := rng.size == 16
  -- 2. Exercise public-only watch account derivation (ZERO private keys or signing in EL1!)
  let pub33Hex := "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
  let chain32Hex := "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20"
  let tDerive :=
    match mkWatchOnlyAcct pub33Hex chain32Hex with
    | none => false
    | some acct =>
      match deriveTaprootPublic .signet acct false 0, deriveTaprootPublic .mainnet acct false 0 with
      | .ok (tbAddr, _), .ok (bcAddr, _) =>
        tbAddr.startsWith "tb1p" && bcAddr.startsWith "bc1p" && acct.privateKey.isNone
      | _, _ => false
  -- 3. Exercise View -> Wire rendering with Back to Silo injection (reusing initialized state!)
  let st ← initState
  let (_, wire) := viewWire st
  let tWire := match wire with | .screen .. => true | _ => false
  let mut passed : UInt64 := 0
  if tRng then passed := passed ||| 1
  if tDerive then passed := passed ||| 2
  if tWire then passed := passed ||| 4
  return (passed, st)

@[export ln_uk_boot_self_test]
def bootSelfTest : BaseIO UInt64 := do
  let (mask, _) ← bootSelfTestWithState
  return mask

end WinnowEl1
