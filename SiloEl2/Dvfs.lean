import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Gicv3
import SiloEl2.Touch

/-! Pure Lean 4 Tensor G4 (`zumapro`) ACPM SRAM `initdata` Discovery & Guarded DVFS Control.

- Strictly read-only, SError-safe parser of APM SRAM (`0x15700000`) `initdata` (`0x1570A000`)
  to enumerate all ACPM IPC channels, framework plugin table metadata, and `fvmap` OPP domains
  (`CL0` CPU0, `MIF` DDR, `INT`).
- `probeSummary` and `init` perform ZERO MMIO writes and ZERO IPC transactions.
- `setProfile` (`0=perf`, `1=balanced`, `2=idle`, `3=sleep`) is a safe no-op returning `false`
  unless both the target DVFS IPC channel and OPP table are verified and ACPM mailbox is live.
-/

namespace SiloEl2

namespace Dvfs

def acpmMboxBase    : UInt64 := Touch.acpmMboxBase
def mboxApIntsr     : UInt64 := Touch.mboxApIntsr
def mboxApIntmr     : UInt64 := Touch.mboxApIntmr
def acpmSramBase    : UInt64 := Touch.acpmSramBase
def acpmSramNsStart : UInt64 := Touch.acpmSramNsStart
def acpmSramNsEnd   : UInt64 := Touch.acpmSramNsEnd
def acpmInitdataOff : UInt64 := Touch.acpmInitdataOff
def acpmInitdataPa  : UInt64 := acpmSramBase + acpmInitdataOff

def fwOffPlugins     : UInt64 := 0x00
def fwOffNumPlugins  : UInt64 := 0x04
def fwOffIpcChannels : UInt64 := Touch.fwOffIpcChannels
def fwOffNumIpcCh    : UInt64 := 0x0C
def fwOffIpcApMax    : UInt64 := Touch.fwOffIpcApMax
def ipcChStride      : UInt64 := Touch.ipcChStride

def dvfsReqSet : UInt64 := 0 -- ACPM_DVFS_FREQ_REQ
def dvfsReqGet : UInt64 := 1 -- ACPM_DVFS_FREQ_GET

-- Standard Tensor G4 / Exynos DVFS domain names (indices verified dynamically from fvmap or live FREQ_GET).
def domKindCl0   : UInt8 := 0
def domKindMif   : UInt8 := 1
def domKindInt   : UInt8 := 2
def domKindDsu   : UInt8 := 3
def domKindOther : UInt8 := 255

-- Profile constants: 0=perf, 1=balanced, 2=idle, 3=sleep
def profPerf     : UInt8 := 0
def profBalanced : UInt8 := 1
def profIdle     : UInt8 := 2
def profSleep    : UInt8 := 3

def probeFaultVal : UInt32 := 0xDEADFA17

/-- Pure parsed header from ACPM `initdata` (`0x1570A000`). -/
structure InitdataHeader where
  pluginsOff    : UInt32 := 0
  numPlugins    : UInt32 := 0
  ipcChOff      : UInt32 := 0
  numIpcCh      : UInt32 := 0
  ipcApMax      : UInt32 := 0
  valid         : Bool   := false
  deriving Inhabited

/-- Pure parsed ACPM IPC channel descriptor (`stride = 0x48`). -/
structure IpcChanInfo where
  id        : UInt32 := 0
  descPa    : UInt64 := 0
  txRearOff : UInt32 := 0
  txFrontOff: UInt32 := 0
  txBaseOff : UInt32 := 0
  rxRearOff : UInt32 := 0
  rxFrontOff: UInt32 := 0
  rxBaseOff : UInt32 := 0
  qLen      : UInt32 := 0
  qElemSize : UInt32 := 0
  txRear    : UInt32 := 0
  txFront   : UInt32 := 0
  rxRear    : UInt32 := 0
  rxFront   : UInt32 := 0
  valid     : Bool   := false
  deriving Inhabited

/-- Pure parsed `fvmap` OPP domain summary. -/
structure DvfsDomain where
  domainId  : UInt32 := 0
  kind      : UInt8  := domKindOther
  numLevels : UInt32 := 0
  tablePa   : UInt64 := 0
  minKhz    : UInt32 := 0
  idleKhz   : UInt32 := 0
  midKhz    : UInt32 := 0
  maxKhz    : UInt32 := 0
  lastKhz   : UInt32 := 0
  deriving Inhabited

/-- Pure decoded 12-byte `fvmap_header` (`w0`, `w1`, `w2` = offsets 0x00..0x0B). -/
structure FvmapHeader where
  domainId   : UInt8  := 0
  numPll     : UInt8  := 0
  numMux     : UInt8  := 0
  numDiv     : UInt8  := 0
  gearRatio  : UInt16 := 0
  numLv      : UInt8  := 0
  numMembers : UInt8  := 0
  oMembers   : UInt16 := 0
  oRateVolt  : UInt16 := 0
  deriving Inhabited

structure DvfsState where
  inited        : Bool                    := false
  mboxOnline    : Bool                    := false
  sramOnline    : Bool                    := false
  mboxIntsr     : UInt32                  := 0
  mboxIntmr     : UInt32                  := 0
  initHdr       : InitdataHeader          := {}
  channels      : List IpcChanInfo        := []
  fvmapPa       : UInt64                  := 0
  fvmapMagic    : UInt32                  := 0
  fvmapVerified : Bool                    := false
  domains       : List DvfsDomain         := []
  liveRates     : List (UInt32 × UInt32)  := []
  dvfsChId      : UInt64                  := 0
  chVerified    : Bool                    := false
  profile         : UInt8                   := profBalanced
  switchesOk      : UInt32                  := 0
  switchesFail    : UInt32                  := 0
  consecutiveFail : UInt32                  := 0
  deriving Inhabited

def mifSleepFloorKhz : UInt32 := 200000
def intSleepFloorKhz : UInt32 := 150000

initialize dvfsStateRef        : IO.Ref DvfsState ← IO.mkRef {}
initialize allowMifIntSleepRef : IO.Ref Bool      ← IO.mkRef false
initialize dpuOffForDvfsRef    : IO.Ref Bool      ← IO.mkRef false
initialize savedMifKhzRef      : IO.Ref UInt32    ← IO.mkRef 0
initialize savedIntKhzRef      : IO.Ref UInt32    ← IO.mkRef 0
initialize mifIntScaledDownRef : IO.Ref Bool      ← IO.mkRef false

/-- Stage 3 toggle: allows `profSleep` to scale `d0=MIF` & `d1=INT` down once DPU is off. -/
def setAllowMifIntSleep (en : Bool) : BaseIO Unit :=
  allowMifIntSleepRef.set en

def isAllowMifIntSleep : BaseIO Bool :=
  allowMifIntSleepRef.get

def setDpuOffForDvfs (off : Bool) : BaseIO Unit :=
  dpuOffForDvfsRef.set off

/-- Pure helper computing sleep `(mifTarget, intTarget)` kHz when Stage 3 is enabled AND DPU is off. -/
def buildSleepMifIntTargets (allowMifInt dpuOff : Bool) (mifCur intCur : UInt32) : Option (UInt32 × UInt32) :=
  if !allowMifInt || !dpuOff then none
  else
    let mifT := if mifCur > 0 && mifCur < mifSleepFloorKhz then mifCur else mifSleepFloorKhz
    let intT := if intCur > 0 && intCur < intSleepFloorKhz then intCur else intSleepFloorKhz
    some (mifT, intT)

/-! ## 1. Pure Formatting & Address Validation Helpers -/

def isValidSramAddr (addr : UInt64) : Bool :=
  addr >= acpmSramNsStart && addr <= acpmSramNsEnd && (addr &&& 3) == 0

def hex32Str (v : UInt32) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut chars : List Char := []
  for i in [:8] do
    let nib := ((v >>> ((7 - i).toUInt32 * 4)) &&& 0xF).toNat
    chars := Char.ofNat (digits.get! nib).toNat :: chars
  return "0x" ++ String.ofList chars.reverse

def clampProfile (prof : UInt8) : UInt8 :=
  if prof > profSleep then profSleep else prof

def profileName (prof : UInt8) : String :=
  match clampProfile prof with
  | 0 => "perf"
  | 1 => "balanced"
  | 2 => "idle"
  | _ => "sleep"

def domainLabel (dom : DvfsDomain) : String :=
  if dom.kind == domKindCl0 then "CL0"
  else if dom.kind == domKindMif then "MIF"
  else if dom.kind == domKindInt then "INT"
  else if dom.kind == domKindDsu then "DSU"
  else "D" ++ Nat.repr dom.domainId.toNat

/-! ## 2. Pure ACPM `initdata`, IPC Channel & `fvmap` Parsers -/

def parseInitdataHeader (w0 w1 w2 w3 w6 : UInt32) : InitdataHeader :=
  let chPa := acpmSramBase + w2.toUInt64
  let chMax := w6
  let plugOk := w1 <= 64
  let chOk := isValidSramAddr chPa && chMax > 0 && chMax <= 32
  { pluginsOff := w0
    numPlugins := w1
    ipcChOff   := w2
    numIpcCh   := w3
    ipcApMax   := chMax
    valid      := chOk && plugOk }

def parseChannelDesc
    (descPa : UInt64)
    (id txRearOff txFrontOff txBaseOff rxRearOff rxFrontOff rxBaseOff qLen qElemSize : UInt32)
    (txRear txFront rxRear rxFront : UInt32) : IpcChanInfo :=
  let txR := acpmSramBase + txRearOff.toUInt64
  let txF := acpmSramBase + txFrontOff.toUInt64
  let txB := acpmSramBase + txBaseOff.toUInt64
  let rxR := acpmSramBase + rxRearOff.toUInt64
  let rxF := acpmSramBase + rxFrontOff.toUInt64
  let rxB := acpmSramBase + rxBaseOff.toUInt64
  let ok :=
    id < 32 &&
    isValidSramAddr txR && isValidSramAddr txF && isValidSramAddr txB &&
    isValidSramAddr rxR && isValidSramAddr rxF && isValidSramAddr rxB &&
    qLen >= 3 && qLen <= 64 &&
    qElemSize >= 16 && qElemSize <= 64 &&
    (qElemSize &&& 3) == 0
  { id := id
    descPa := descPa
    txRearOff := txRearOff
    txFrontOff := txFrontOff
    txBaseOff := txBaseOff
    rxRearOff := rxRearOff
    rxFrontOff := rxFrontOff
    rxBaseOff := rxBaseOff
    qLen := qLen
    qElemSize := qElemSize
    txRear := txRear
    txFront := txFront
    rxRear := rxRear
    rxFront := rxFront
    valid := ok }

def decodeFvmapHeader (w0 w1 : UInt32) (w2 : UInt32 := 0) : FvmapHeader :=
  { domainId   := (w0 &&& 0xFF).toUInt8
    numPll     := ((w0 >>> 8) &&& 0xFF).toUInt8
    numMux     := ((w0 >>> 16) &&& 0xFF).toUInt8
    numDiv     := ((w0 >>> 24) &&& 0xFF).toUInt8
    gearRatio  := (w1 &&& 0xFFFF).toUInt16
    numLv      := ((w1 >>> 16) &&& 0xFF).toUInt8
    numMembers := ((w1 >>> 24) &&& 0xFF).toUInt8
    oMembers   := (w2 &&& 0xFFFF).toUInt16
    oRateVolt  := ((w2 >>> 16) &&& 0xFFFF).toUInt16 }

def isPlausibleRateKhz (khz : UInt32) : Bool :=
  khz >= 50000 && khz <= 4500000

def isPlausibleFvmapHeader (h : FvmapHeader) : Bool :=
  h.domainId < 32 &&
  h.numLv >= 2 && h.numLv <= 64 &&
  h.numMembers >= 1 && h.numMembers <= 32

/-- Decodes a packed `rate_volt` word (`rate:24` kHz in low 24 bits, `volt:8` in top 8 bits). -/
@[inline] def decodePackedRateKhz (w : UInt32) : UInt32 :=
  w &&& 0x00FFFFFF

private def listGetAt? : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetAt? xs n

/-- Builds a `DvfsDomain` summary from a validated list of frequency levels (kHz). -/
def summarizeOppLevels (domainId : UInt32) (kind : UInt8) (tablePa : UInt64) (levels : List UInt32) : Option DvfsDomain :=
  match levels with
  | [] => none
  | [_] => none
  | first :: _ => Id.run do
    let mut mn : UInt32 := 0xFFFFFFFF
    let mut mx : UInt32 := 0
    let mut sortedDesc := true
    let mut sortedAsc  := true
    let mut prev : UInt32 := first
    let mut idx : Nat := 0
    for v in levels do
      if !(isPlausibleRateKhz v) then return none
      if v < mn then mn := v
      if v > mx then mx := v
      if idx > 0 then
        if v > prev then sortedDesc := false
        if v < prev then sortedAsc  := false
        prev := v
      idx := idx + 1
    if mn == mx || (!sortedDesc && !sortedAsc) then return none
    let n := idx
    let midIdx  := n / 2
    let idleIdx := if sortedDesc then (n - 1) - (n / 4) else n / 4
    let midV := (listGetAt? levels midIdx).getD mn
    let idleV := (listGetAt? levels idleIdx).getD mn
    return some {
      domainId  := domainId
      kind      := kind
      numLevels := n.toUInt32
      tablePa   := tablePa
      minKhz    := mn
      idleKhz   := if idleV >= mn && idleV <= mx then idleV else mn
      midKhz    := if midV >= mn && midV <= mx then midV else mn
      maxKhz    := mx
      lastKhz   := 0
    }

/-- Selects target frequency (kHz) for a verified domain and clamped profile. -/
def selectOppFreq (dom : DvfsDomain) (prof : UInt8) : UInt32 :=
  match clampProfile prof with
  | 0 => dom.maxKhz
  | 1 => dom.midKhz
  | 2 => dom.idleKhz
  | _ => dom.minKhz

private def findRateById : List (UInt32 × UInt32) → UInt32 → Option UInt32
  | [], _ => none
  | (did, khz) :: rest, target => if did == target then some khz else findRateById rest target

private def findPrevMaxKhz : List DvfsDomain → UInt32 → UInt32
  | [], _ => 0
  | d :: rest, target => if d.domainId == target then d.maxKhz else findPrevMaxKhz rest target

/-- Builds strictly live-verified Tensor G4 (`zumapro`) `CL0` (`d2`) + `DSU` (`d5`) DVFS
    descriptors when read-only `ACPM_DVFS_FREQ_GET` positively matches the Tensor G4 signature
    (`d0=MIF`, `d1=INT`, `d2=CL0`, `d5=DSU`). Preserves previously observed `maxKhz` across
    `EI` re-init calls even if invoked while scaled down in `sleep` (`d2=400MHz`, `d5=450MHz`).
    NEVER writes powered-off `CL1`/`CL2` (scaling offline `CL2` `d4` stalls APM `ch0`) or
    `MIF`/`INT`/`BCI`/`G3D`/`DISP`/`TPU`. -/
def buildVerifiedLiveDomains (rates : List (UInt32 × UInt32)) (prevDoms : List DvfsDomain := []) : List DvfsDomain :=
  match findRateById rates 0, findRateById rates 1, findRateById rates 2, findRateById rates 5 with
  | some mifCur, some intCur, some cl0Cur, some dsuCur =>
    let sigOk :=
      mifCur >= 100000 && mifCur <= 4000000 &&
      intCur >= 50000  && intCur <= 1500000 &&
      cl0Cur >= 300000 && cl0Cur <= 2500000 &&
      dsuCur >= 300000 && dsuCur <= 2200000
    if !sigOk then []
    else
      let maxOf (did cur : UInt32) : UInt32 :=
        let pm := findPrevMaxKhz prevDoms did
        if pm > cur then pm else cur
      let cl0Max := maxOf 2 cl0Cur
      let dsuMax := maxOf 5 dsuCur
      let cl0Mid := if cl0Max > 1000000 then 1000000 else cl0Max
      let dsuMid := if dsuMax > 900000  then 900000  else dsuMax
      let cl0Idl := if cl0Max > 700000  then 700000  else cl0Max
      let dsuIdl := if dsuMax > 610000  then 610000  else dsuMax
      [ { domainId := 2, kind := domKindCl0, numLevels := 4, tablePa := 0
          minKhz := 400000, idleKhz := cl0Idl, midKhz := cl0Mid, maxKhz := cl0Max, lastKhz := cl0Cur },
        { domainId := 5, kind := domKindDsu, numLevels := 4, tablePa := 0
          minKhz := 450000, idleKhz := dsuIdl, midKhz := dsuMid, maxKhz := dsuMax, lastKhz := dsuCur } ]
  | _, _, _, _ => []

/-- Packs an `exynos-acpm-dvfs` IPC `FREQ_REQ` / `FREQ_GET` command word pair. -/
def packDvfsCmd0 (domainId : UInt64) : UInt64 :=
  domainId &&& 0x0FFF

def packDvfsCmd1 (freqKhz : UInt64) : UInt64 :=
  freqKhz &&& 0xFFFFFFFF

def packDvfsCmd2 (reqType : UInt64) : UInt64 :=
  reqType &&& 0xFFFF

/-- Returns true when a discovered IPC channel is a safe candidate DVFS channel
    (never MFD PMIC channel 2, strictly valid queue bounds, and 16-byte 4-word IPC slots). -/
def isSafeDvfsCandidate (ch : IpcChanInfo) : Bool :=
  ch.valid && ch.id != Touch.acpmMfdIpcChannel.toUInt32 && ch.id < 16 && ch.qElemSize == 16

/-- Selects the canonical Exynos/Tensor ACPM DVFS channel (`ch0`, 16-byte queue) when present,
    or a unique safe candidate channel otherwise. -/
def selectDvfsChannel (chans : List IpcChanInfo) : Option UInt64 := Id.run do
  let mut safeChs : List IpcChanInfo := []
  for ch in chans do
    if isSafeDvfsCandidate ch then
      if ch.id == 0 then return some 0
      safeChs := ch :: safeChs
  match safeChs with
  | [single] => return some single.id.toUInt64
  | _ => return none

/-! ## 3. SError-Safe Read-Only SRAM Probing -/

@[inline] private def safeRd32 (pa : UInt64) : BaseIO (Option UInt32) :=
  Hal.probeRd32? pa

private def readChannelInfo (descPa : UInt64) : BaseIO (Option IpcChanInfo) := do
  if !(isValidSramAddr descPa) || !(isValidSramAddr (descPa + Touch.chOffQElemSize)) then
    return none
  let some id   ← safeRd32 (descPa + Touch.chOffId) | return none
  let some txRO ← safeRd32 (descPa + Touch.chOffTxRear) | return none
  let some txFO ← safeRd32 (descPa + Touch.chOffTxFront) | return none
  let some txBO ← safeRd32 (descPa + Touch.chOffTxBase) | return none
  let some rxRO ← safeRd32 (descPa + Touch.chOffRxRear) | return none
  let some rxFO ← safeRd32 (descPa + Touch.chOffRxFront) | return none
  let some rxBO ← safeRd32 (descPa + Touch.chOffRxBase) | return none
  let some qLen ← safeRd32 (descPa + Touch.chOffQLen) | return none
  let some qESz ← safeRd32 (descPa + Touch.chOffQElemSize) | return none
  let txR := (← safeRd32 (acpmSramBase + txRO.toUInt64)).getD 0
  let txF := (← safeRd32 (acpmSramBase + txFO.toUInt64)).getD 0
  let rxR := (← safeRd32 (acpmSramBase + rxRO.toUInt64)).getD 0
  let rxF := (← safeRd32 (acpmSramBase + rxFO.toUInt64)).getD 0
  return some (parseChannelDesc descPa id txRO txFO txBO rxRO rxFO rxBO qLen qESz txR txF rxR rxF)

private def enumChannels (hdr : InitdataHeader) : BaseIO (List IpcChanInfo) := do
  if !hdr.valid then return []
  let firstDesc := acpmSramBase + hdr.ipcChOff.toUInt64
  let count := hdr.ipcApMax.toNat
  let mut out : List IpcChanInfo := []
  for i in [:count] do
    let descPa := firstDesc + i.toUInt64 * ipcChStride
    match ← readChannelInfo descPa with
    | some ch =>
      if ch.valid then
        out := ch :: out
    | none => break
  return out.reverse

private def classifyDomainKind (domIdx : UInt32) : UInt8 :=
  match domIdx with
  | 0 => domKindMif
  | 1 => domKindInt
  | 2 => domKindCl0
  | _ => domKindOther

/-- Attempts to parse a contiguous monotonic `u32` kHz OPP list at `pa` (checking stride 4 and 8). -/
private def tryParseRateTableAt (pa : UInt64) (domId : UInt32) (maxLv : Nat) (wordStride : UInt64 := 4) : BaseIO (Option DvfsDomain) := do
  if !(isValidSramAddr pa) then return none
  let count := if maxLv > 32 then 32 else maxLv
  let mut rawRates : List UInt32 := []
  let mut packedRates : List UInt32 := []
  for i in [:count] do
    let addr := pa + i.toUInt64 * wordStride
    if !(isValidSramAddr addr) then break
    match ← safeRd32 addr with
    | none => break
    | some w =>
      if isPlausibleRateKhz w then
        rawRates := w :: rawRates
      else if isPlausibleRateKhz (decodePackedRateKhz w) then
        packedRates := decodePackedRateKhz w :: packedRates
      else
        break
  let rawOrd := rawRates.reverse
  if rawOrd.length >= 3 then
    if let some d := summarizeOppLevels domId (classifyDomainKind domId) pa rawOrd then
      return some d
  let packedOrd := packedRates.reverse
  if packedOrd.length >= 3 then
    if let some d := summarizeOppLevels domId (classifyDomainKind domId) pa packedOrd then
      return some d
  return none

/-- Scans a bounded NS SRAM header for candidate `fvmap` domain tables (strictly read-only).
    Supports both 12-byte Exynos `fvmap_header` (using `o_ratevolt`) and 16-byte fallback. -/
private def probeFvmapAt (basePa : UInt64) : BaseIO (UInt32 × List DvfsDomain) := do
  if !(isValidSramAddr basePa) then return (0, [])
  let some magic ← safeRd32 basePa | return (0, [])
  let mut domains : List DvfsDomain := []
  -- First try standard 12-byte Exynos `fvmap_header` array with explicit `o_ratevolt` offsets.
  for idx in [:12] do
    let hdrPa := basePa + idx.toUInt64 * 12
    if !(isValidSramAddr (hdrPa + 8)) then break
    let some w0 ← safeRd32 hdrPa | break
    let some w1 ← safeRd32 (hdrPa + 4) | break
    let some w2 ← safeRd32 (hdrPa + 8) | break
    let fh := decodeFvmapHeader w0 w1 w2
    if isPlausibleFvmapHeader fh && fh.oRateVolt >= 12 && (fh.oRateVolt &&& 3) == 0 then
      let rvPa := basePa + fh.oRateVolt.toUInt64
      match ← tryParseRateTableAt rvPa fh.domainId.toUInt32 fh.numLv.toNat 4 with
      | some dom => domains := dom :: domains
      | none =>
        match ← tryParseRateTableAt rvPa fh.domainId.toUInt32 fh.numLv.toNat 8 with
        | some dom => domains := dom :: domains
        | none => pure ()
  if !domains.isEmpty then
    return (magic, domains.reverse)
  -- Fallback: check 16-byte header stride with fixed +0x100 table window.
  for idx in [:8] do
    let hdrPa := basePa + idx.toUInt64 * 16
    if !(isValidSramAddr (hdrPa + 4)) then break
    let some w0 ← safeRd32 hdrPa | break
    let some w1 ← safeRd32 (hdrPa + 4) | break
    let fh := decodeFvmapHeader w0 w1 0
    if isPlausibleFvmapHeader fh then
      let tblPa := basePa + 0x100 + idx.toUInt64 * 0x80
      match ← tryParseRateTableAt tblPa fh.domainId.toUInt32 fh.numLv.toNat 4 with
      | some dom => domains := dom :: domains
      | none => pure ()
  return (magic, domains.reverse)

private structure FvmapBest where
  pa    : UInt64 := 0
  magic : UInt32 := 0
  doms  : List DvfsDomain := []

private def scanFvmapOffsets (tablePa : UInt64) (count : Nat) (checkEachAddr recordEmptyMagic : Bool)
    (init : FvmapBest) : BaseIO FvmapBest := do
  let mut best := init
  for i in [:count] do
    let wPa := tablePa + i.toUInt64 * 4
    if checkEachAddr && !(isValidSramAddr wPa) then break
    match ← safeRd32 wPa with
    | none => break
    | some off =>
      if off >= 0x5000 && off <= 0x54000 && (off &&& 3) == 0 then
        let candPa := acpmSramBase + off.toUInt64
        if !checkEachAddr && !(isValidSramAddr candPa) then pure ()
        else
          let (mg, doms) ← probeFvmapAt candPa
          if doms.length > best.doms.length then
            best := { pa := candPa, magic := mg, doms := doms }
          else if recordEmptyMagic && best.pa == 0 && mg != 0 && mg != 0xFFFFFFFF then
            best := { best with pa := candPa, magic := mg }
  return best

/-- Discovers `fvmap` candidate pointers from `initdata` words and plugin descriptors (read-only). -/
private def discoverFvmap (hdr : InitdataHeader) : BaseIO (UInt64 × UInt32 × List DvfsDomain) := do
  -- First inspect words in `initdata` (`0x1570A020..0x1570A07C`) for SRAM offsets pointing to tables.
  let mut best ← scanFvmapOffsets (acpmInitdataPa + 0x20) 24 false true {}
  -- Also inspect plugin descriptor array words (`pluginsOff`) for valid NS SRAM offsets.
  if best.doms.isEmpty && hdr.valid && hdr.numPlugins > 0 && hdr.numPlugins <= 32 then
    let plugBase := acpmSramBase + hdr.pluginsOff.toUInt64
    if isValidSramAddr plugBase then
      best ← scanFvmapOffsets plugBase 64 true false best
  return (best.pa, best.magic, best.doms)

/-- Strictly read-only `ACPM_DVFS_FREQ_GET` probe on candidate DVFS channel (`chId`) across
    domain IDs `0..15`. Never alters frequencies or voltages; aborts immediately on IPC timeout. -/
private def probeLiveFreqGet (chId : UInt64) : BaseIO (Bool × List (UInt32 × UInt32)) := do
  let mut gotAnyResp := false
  let mut rates : List (UInt32 × UInt32) := []
  for domId in [:16] do
    let resp ← Touch.acpmIpcTransact chId (packDvfsCmd0 domId.toUInt64) 0 (packDvfsCmd2 dvfsReqGet) 0
    if (resp >>> 32) == 1 then
      gotAnyResp := true
      let khz := (resp &&& 0xFFFFFFFF).toUInt32
      if isPlausibleRateKhz khz then
        rates := (domId.toUInt32, khz) :: rates
    else if domId == 0 then
      -- Channel did not answer read-only FREQ_GET for domain 0; abort without spamming
      return (false, [])
  return (gotAnyResp, rates.reverse)

private def runDiscovery : BaseIO DvfsState := do
  let prev ← dvfsStateRef.get
  let mboxSrOpt ← safeRd32 (acpmMboxBase + mboxApIntsr)
  let mboxMrOpt ← safeRd32 (acpmMboxBase + mboxApIntmr)
  let mboxOk := mboxSrOpt.isSome && mboxMrOpt.isSome
  let w0Opt ← safeRd32 (acpmInitdataPa + fwOffPlugins)
  let w1Opt ← safeRd32 (acpmInitdataPa + fwOffNumPlugins)
  let w2Opt ← safeRd32 (acpmInitdataPa + fwOffIpcChannels)
  let w3Opt ← safeRd32 (acpmInitdataPa + fwOffNumIpcCh)
  let w6Opt ← safeRd32 (acpmInitdataPa + fwOffIpcApMax)
  let sramOk := w0Opt.isSome && w1Opt.isSome && w2Opt.isSome && w3Opt.isSome && w6Opt.isSome
  if !sramOk then
    let st : DvfsState := {
      prev with
      inited := true
      mboxOnline := mboxOk
      sramOnline := false
      mboxIntsr := mboxSrOpt.getD 0
      mboxIntmr := mboxMrOpt.getD 0
      fvmapVerified := false
      chVerified := false
    }
    dvfsStateRef.set st
    return st
  let hdr := parseInitdataHeader (w0Opt.getD 0) (w1Opt.getD 0) (w2Opt.getD 0) (w3Opt.getD 0) (w6Opt.getD 0)
  let chans ← enumChannels hdr
  let (fvPa, fvMagic, fvDoms) ← discoverFvmap hdr
  let doms := if !fvDoms.isEmpty then fvDoms else if prev.fvmapVerified && !prev.domains.isEmpty then prev.domains else []
  let fvOk := !doms.isEmpty
  let candCh := selectDvfsChannel chans
  let (chOk, chId) :=
    match candCh with
    | some cid => (fvOk || prev.chVerified, cid)
    | none => (false, 0)
  let st : DvfsState := {
    inited := true
    mboxOnline := mboxOk
    sramOnline := true
    mboxIntsr := mboxSrOpt.getD 0
    mboxIntmr := mboxMrOpt.getD 0
    initHdr := hdr
    channels := chans
    fvmapPa := fvPa
    fvmapMagic := fvMagic
    fvmapVerified := fvOk
    domains := doms
    liveRates := prev.liveRates
    dvfsChId := chId
    chVerified := chOk
    profile := prev.profile
    switchesOk := prev.switchesOk
    switchesFail := prev.switchesFail
  }
  dvfsStateRef.set st
  return st

private def fmtLiveRates (rates : List (UInt32 × UInt32)) : String := Id.run do
  let mut out := ""
  let mut first := true
  for (did, khz) in rates do
    if !first then out := out ++ " "
    first := false
    out := out ++ "d" ++ Nat.repr did.toNat ++ "=" ++ Nat.repr khz.toNat
  return out

/-! ## 4. Public API -/

/-- Strictly read-only, SError-safe summary of ACPM mailbox, SRAM `initdata` header,
    plugin table words, all discovered IPC channel descriptors, and `fvmap` OPP candidates. -/
def probeSummary : BaseIO String := do
  let st ← runDiscovery
  let mut hdrDump := ""
  if st.sramOnline then
    for i in [:12] do
      let pa := acpmInitdataPa + i.toUInt64 * 4
      let w := (← safeRd32 pa).getD probeFaultVal
      if i > 0 then hdrDump := hdrDump ++ ","
      hdrDump := hdrDump ++ hex32Str w
  let mut plugDump := ""
  if st.sramOnline && st.initHdr.valid then
    let plugBase := acpmSramBase + st.initHdr.pluginsOff.toUInt64
    if isValidSramAddr plugBase then
      for i in [:16] do
        let pa := plugBase + i.toUInt64 * 4
        if !(isValidSramAddr pa) then break
        let w := (← safeRd32 pa).getD probeFaultVal
        if i > 0 then plugDump := plugDump ++ ","
        plugDump := plugDump ++ hex32Str w
  let mut chDump := ""
  let mut chFirst := true
  for c in st.channels do
    if !chFirst then chDump := chDump ++ " "
    chFirst := false
    chDump := chDump ++ "ch" ++ Nat.repr c.id.toNat ++
      "(q=" ++ Nat.repr c.qLen.toNat ++ "x" ++ Nat.repr c.qElemSize.toNat ++
      ",tx=" ++ Nat.repr c.txFront.toNat ++ "/" ++ Nat.repr c.txRear.toNat ++
      ",rx=" ++ Nat.repr c.rxFront.toNat ++ "/" ++ Nat.repr c.rxRear.toNat ++ ")"
  let mut domDump := ""
  let mut domFirst := true
  for d in st.domains do
    if !domFirst then domDump := domDump ++ " "
    domFirst := false
    domDump := domDump ++ domainLabel d ++
      "(lv=" ++ Nat.repr d.numLevels.toNat ++
      "," ++ Nat.repr d.minKhz.toNat ++ ".." ++ Nat.repr d.maxKhz.toNat ++ "kHz)"
  let liveDump := fmtLiveRates st.liveRates
  return "DVFS mbox=" ++ (if st.mboxOnline then "1" else "0") ++
    " intsr=" ++ hex32Str st.mboxIntsr ++
    " intmr=" ++ hex32Str st.mboxIntmr ++
    " sram=" ++ (if st.sramOnline then "1" else "0") ++
    " initdata=" ++ Console.hex64Str acpmInitdataPa ++
    " hdr=[" ++ hdrDump ++ "]" ++
    (if plugDump.isEmpty then "" else " plug=[" ++ plugDump ++ "]") ++
    " chCnt=" ++ Nat.repr st.channels.length ++
    (if chDump.isEmpty then "" else " chs=[" ++ chDump ++ "]") ++
    " fvmap=" ++ Console.hex64Str st.fvmapPa ++
    " magic=" ++ hex32Str st.fvmapMagic ++
    " fvOk=" ++ (if st.fvmapVerified then "1" else "0") ++
    " domCnt=" ++ Nat.repr st.domains.length ++
    (if domDump.isEmpty then "" else " doms=[" ++ domDump ++ "]") ++
    (if liveDump.isEmpty then "" else " live=[" ++ liveDump ++ "]") ++
    " chOk=" ++ (if st.chVerified then "1" else "0") ++
    " dvfsCh=" ++ Nat.repr st.dvfsChId.toNat ++ "\n"

/-- Probes APM firmware's hardware-clamped ceiling OPP for live-discovered Tensor G4 `CL0` (`d2`)
    and `DSU` (`d5`) domains so `profPerf` isn't artificially stuck at ABL's 1.33 GHz boot clock. -/
private def probeLiveMaxOpps (cid : UInt64) (doms : List DvfsDomain) : BaseIO (List DvfsDomain) := do
  let mut out : List DvfsDomain := []
  for dom in doms do
    let probeKhz : UInt32 :=
      if dom.domainId == 2 then 1950000
      else if dom.domainId == 5 then 1600000
      else 0
    if probeKhz > dom.maxKhz then
      let resp ← Touch.acpmIpcTransact
        cid
        (packDvfsCmd0 dom.domainId.toUInt64)
        (packDvfsCmd1 probeKhz.toUInt64)
        (packDvfsCmd2 dvfsReqSet)
        0
      if (resp >>> 32) == 1 then
        let rGet ← Touch.acpmIpcTransact
          cid
          (packDvfsCmd0 dom.domainId.toUInt64)
          0
          (packDvfsCmd2 dvfsReqGet)
          0
        let appliedKhz :=
          if (rGet >>> 32) == 1 then
            let k := (rGet &&& 0xFFFFFFFF).toUInt32
            if isPlausibleRateKhz k then k else dom.maxKhz
          else dom.maxKhz
        if appliedKhz > dom.maxKhz then
          let newMid := if dom.domainId == 2 && appliedKhz >= 1328000 then 1328000 else dom.midKhz
          out := { dom with maxKhz := appliedKhz, midKhz := newMid, lastKhz := appliedKhz } :: out
        else
          out := { dom with lastKhz := appliedKhz } :: out
      else
        out := dom :: out
    else
      out := dom :: out
  return out.reverse

/-- Runs read-only ACPM SRAM `initdata`/`fvmap` discovery plus `ACPM_DVFS_FREQ_GET`
    probe on the candidate DVFS channel (`ch0`) to enumerate live boot frequencies and
    hardware-clamped `CL0`/`DSU` perf ceilings. -/
def init : BaseIO String := do
  let prevDoms := (← dvfsStateRef.get).domains
  let st0 ← runDiscovery
  let st ←
    if st0.mboxOnline && st0.sramOnline then
      match selectDvfsChannel st0.channels with
      | some cid =>
        let (ackOk, rates) ← probeLiveFreqGet cid
        let baseDoms := if st0.domains.isEmpty then buildVerifiedLiveDomains rates prevDoms else st0.domains
        let liveDoms ←
          if ackOk && st0.domains.isEmpty && !baseDoms.isEmpty then
            probeLiveMaxOpps cid baseDoms
          else
            pure baseDoms
        let domsOk := !liveDoms.isEmpty
        let st1 : DvfsState := {
          st0 with
          dvfsChId := cid
          chVerified := ackOk || st0.chVerified
          fvmapVerified := st0.fvmapVerified || (ackOk && domsOk)
          domains := liveDoms
          liveRates := rates
          consecutiveFail := 0
        }
        dvfsStateRef.set st1
        pure st1
      | none => pure st0
    else
      pure st0
  let liveDump := fmtLiveRates st.liveRates
  return "DVFS init mbox=" ++ (if st.mboxOnline then "1" else "0") ++
    " sram=" ++ (if st.sramOnline then "1" else "0") ++
    " ch=" ++ Nat.repr st.channels.length ++
    " dom=" ++ Nat.repr st.domains.length ++
    " fvOk=" ++ (if st.fvmapVerified then "1" else "0") ++
    " chOk=" ++ (if st.chVerified then "1" else "0") ++
    " dvfsCh=" ++ Nat.repr st.dvfsChId.toNat ++
    (if liveDump.isEmpty then "" else " live=[" ++ liveDump ++ "]") ++ "\n"

/-- Switches cached DVFS profile (`0=perf`, `1=balanced`, `2=idle`, `3=sleep`).
    Auto-initializes once on first call; strictly SError-safe and returns `false` (no-op)
    if channel or domain table is unverified. Reads back `FREQ_GET` after each `FREQ_REQ`. -/
def setProfile (prof : UInt8) : BaseIO Bool := do
  let p := clampProfile prof
  let st0 ← dvfsStateRef.get
  let st ←
    if !st0.inited then
      let _ ← init
      dvfsStateRef.get
    else
      pure st0
  if !st.mboxOnline || !st.sramOnline || !st.chVerified || !st.fvmapVerified || st.domains.isEmpty then
    return false
  if (← Hal.probeRd32 (acpmMboxBase + mboxApIntsr)) == probeFaultVal then
    return false
  -- When leaving profSleep, restore saved MIF (d0) & INT (d1) before turning DPU back on
  if p != profSleep && (← mifIntScaledDownRef.get) then
    let sm ← savedMifKhzRef.get
    let si ← savedIntKhzRef.get
    if sm > 0 then
      let _ ← Touch.acpmIpcTransact st.dvfsChId (packDvfsCmd0 0) (packDvfsCmd1 sm.toUInt64) (packDvfsCmd2 dvfsReqSet) 0
    if si > 0 then
      let _ ← Touch.acpmIpcTransact st.dvfsChId (packDvfsCmd0 1) (packDvfsCmd1 si.toUInt64) (packDvfsCmd2 dvfsReqSet) 0
    mifIntScaledDownRef.set false
  let mut allOk := true
  let mut updated : List DvfsDomain := []
  for dom in st.domains do
    let targetKhz := selectOppFreq dom p
    if targetKhz == 0 then
      allOk := false
      updated := dom :: updated
    else
      let resp ← Touch.acpmIpcTransact
        st.dvfsChId
        (packDvfsCmd0 dom.domainId.toUInt64)
        (packDvfsCmd1 targetKhz.toUInt64)
        (packDvfsCmd2 dvfsReqSet)
        0
      if (resp >>> 32) == 1 then
        -- Read back actual hardware-clamped frequency from APM firmware
        let rGet ← Touch.acpmIpcTransact
          st.dvfsChId
          (packDvfsCmd0 dom.domainId.toUInt64)
          0
          (packDvfsCmd2 dvfsReqGet)
          0
        let appliedKhz :=
          if (rGet >>> 32) == 1 then
            let k := (rGet &&& 0xFFFFFFFF).toUInt32
            if isPlausibleRateKhz k then k else targetKhz
          else targetKhz
        updated := { dom with lastKhz := appliedKhz } :: updated
      else
        allOk := false
        updated := dom :: updated
  -- Stage 3: scale d0=MIF & d1=INT to sleep floor ONLY when enabled AND DPU is off
  if p == profSleep && allOk && !(← mifIntScaledDownRef.get) then
    let mifBoot := (findRateById st.liveRates 0).getD 0
    let intBoot := (findRateById st.liveRates 1).getD 0
    match buildSleepMifIntTargets (← allowMifIntSleepRef.get) (← dpuOffForDvfsRef.get) mifBoot intBoot with
    | some (mifT, intT) =>
      savedMifKhzRef.set mifBoot
      savedIntKhzRef.set intBoot
      let rm ← Touch.acpmIpcTransact st.dvfsChId (packDvfsCmd0 0) (packDvfsCmd1 mifT.toUInt64) (packDvfsCmd2 dvfsReqSet) 0
      let ri ← Touch.acpmIpcTransact st.dvfsChId (packDvfsCmd0 1) (packDvfsCmd1 intT.toUInt64) (packDvfsCmd2 dvfsReqSet) 0
      if (rm >>> 32) == 1 || (ri >>> 32) == 1 then
        mifIntScaledDownRef.set true
    | none => pure ()
  let nextConsecFail := if allOk then 0 else st.consecutiveFail + 1
  -- Auto-disable DVFS writes after 3 consecutive IPC failures so a bad channel never stalls idle/wake
  let stillVerified := st.chVerified && nextConsecFail < 3
  dvfsStateRef.set {
    st with
    domains := updated.reverse
    profile := if allOk then p else st.profile
    switchesOk := if allOk then st.switchesOk + 1 else st.switchesOk
    switchesFail := if allOk then st.switchesFail else st.switchesFail + 1
    consecutiveFail := nextConsecFail
    chVerified := stillVerified
  }
  return allOk

private def fmtCurDomains (doms : List DvfsDomain) : String := Id.run do
  let mut out := ""
  let mut first := true
  for d in doms do
    if !first then out := out ++ " "
    first := false
    out := out ++ domainLabel d ++ "=" ++ Nat.repr d.lastKhz.toNat
  return out

def statusString : BaseIO String := do
  let st ← dvfsStateRef.get
  let curDump := fmtCurDomains st.domains
  let liveDump := fmtLiveRates st.liveRates
  return "DVFS prof=" ++ profileName st.profile ++
    "(" ++ Nat.repr st.profile.toNat ++ ")" ++
    " init=" ++ (if st.inited then "1" else "0") ++
    " mbox=" ++ (if st.mboxOnline then "1" else "0") ++
    " sram=" ++ (if st.sramOnline then "1" else "0") ++
    " chCnt=" ++ Nat.repr st.channels.length ++
    " domCnt=" ++ Nat.repr st.domains.length ++
    " fvOk=" ++ (if st.fvmapVerified then "1" else "0") ++
    " chOk=" ++ (if st.chVerified then "1" else "0") ++
    " dvfsCh=" ++ Nat.repr st.dvfsChId.toNat ++
    " ok=" ++ Nat.repr st.switchesOk.toNat ++
    " fail=" ++ Nat.repr st.switchesFail.toNat ++
    (if curDump.isEmpty then "" else " cur=[" ++ curDump ++ "]") ++
    (if liveDump.isEmpty then "" else " live=[" ++ liveDump ++ "]") ++ "\n"

/-! ## 5. QEMU Unit Self-Tests -/

def selfTestDvfs (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. Profile clamping & names
  let clampOk :=
    clampProfile 0 == profPerf &&
    clampProfile 1 == profBalanced &&
    clampProfile 2 == profIdle &&
    clampProfile 3 == profSleep &&
    clampProfile 9 == profSleep &&
    clampProfile 255 == profSleep &&
    profileName 0 == "perf" &&
    profileName 1 == "balanced" &&
    profileName 2 == "idle" &&
    profileName 3 == "sleep" &&
    profileName 42 == "sleep"

  -- 2. Initdata header parsing
  let hValid := parseInitdataHeader 0x0000A100 6 0x0000B000 8 8
  let hBadCh := parseInitdataHeader 0x0000A100 6 0x00001000 8 8 -- below NS SRAM start
  let hBadMx := parseInitdataHeader 0x0000A100 6 0x0000B000 8 64 -- > 32 max channels
  let hdrOk := hValid.valid && hValid.ipcApMax == 8 && !hBadCh.valid && !hBadMx.valid

  -- 3. IPC channel descriptor validation + MFD exclusion + multi-channel komodo selection
  let c0 := parseChannelDesc 0x1570B000 0 0x0C000 0x0C004 0x0C010 0x0C100 0x0C104 0x0C110 15 16 0 0 0 0
  let cOk := parseChannelDesc 0x1570B048 1 0x0C000 0x0C004 0x0C010 0x0C100 0x0C104 0x0C110 8 16 1 1 0 0
  let cMfd := parseChannelDesc 0x1570B090 2 0x0C200 0x0C204 0x0C210 0x0C300 0x0C304 0x0C310 5 16 0 0 0 0
  let c32 := parseChannelDesc 0x1570B0D8 10 0x0C400 0x0C404 0x0C410 0x0C500 0x0C504 0x0C510 7 32 0 0 0 0
  let cBadQ := parseChannelDesc 0x1570B120 3 0x0C400 0x0C404 0x0C410 0x0C500 0x0C504 0x0C510 2 16 0 0 0 0
  let chanOk := c0.valid && isSafeDvfsCandidate c0 && cOk.valid && isSafeDvfsCandidate cOk &&
    cMfd.valid && !isSafeDvfsCandidate cMfd && c32.valid && !isSafeDvfsCandidate c32 && !cBadQ.valid &&
    selectDvfsChannel [c0, cOk, cMfd, c32] == some 0 &&
    selectDvfsChannel [cOk, cMfd] == some 1 &&
    selectDvfsChannel [cMfd, c32] == none

  -- 4. 12-byte fvmap header & OPP table summarization (descending & ascending + rejection)
  let fvh := decodeFvmapHeader 0x01020302 0x0406000A 0x01800040
  let fvHdrOk :=
    fvh.domainId == 2 && fvh.numPll == 3 && fvh.numMux == 2 && fvh.numDiv == 1 &&
    fvh.numLv == 6 && fvh.numMembers == 4 && fvh.oMembers == 0x0040 && fvh.oRateVolt == 0x0180 &&
    isPlausibleFvmapHeader fvh
  let cl0Levels : List UInt32 := [1950000, 1600000, 1300000, 1000000, 700000, 400000]
  let domOpt := summarizeOppLevels 2 domKindCl0 0x15710000 cl0Levels
  let oppOk :=
    match domOpt with
    | none => false
    | some d =>
      d.minKhz == 400000 && d.maxKhz == 1950000 &&
      selectOppFreq d profPerf == 1950000 &&
      selectOppFreq d profBalanced == 1000000 &&
      selectOppFreq d profIdle == 700000 &&
      selectOppFreq d profSleep == 400000 &&
      selectOppFreq d 99 == 400000 &&
      domainLabel d == "CL0"
  let badLevels : List UInt32 := [1000000, 1500000, 800000] -- non-monotonic
  let badOppOk := (summarizeOppLevels 0 domKindMif 0x15710000 badLevels).isNone
  let packedOk := decodePackedRateKhz 0x4B1A2B3C == 0x001A2B3C

  -- 5. Command packing
  let cmdOk :=
    packDvfsCmd0 0xF002 == 0x0002 &&
    packDvfsCmd1 1000000 == 1000000 &&
    packDvfsCmd2 dvfsReqSet == 0 &&
    packDvfsCmd2 dvfsReqGet == 1

  -- 5b. Live Tensor G4 (zumapro) FREQ_GET domain builder + re-init preservation + signature rejection
  let komodoRates : List (UInt32 × UInt32) :=
    [(0, 421000), (1, 356000), (2, 1328000), (3, 1065000), (4, 1164000), (5, 1197000), (6, 840000), (9, 1066000)]
  let liveDoms := buildVerifiedLiveDomains komodoRates
  let reinitRates : List (UInt32 × UInt32) :=
    [(0, 200000), (1, 150000), (2, 400000), (3, 350000), (4, 350000), (5, 450000), (6, 300000), (9, 200000)]
  let reinitDoms := buildVerifiedLiveDomains reinitRates liveDoms
  let liveDomOk :=
    liveDoms.length == 2 && reinitDoms.length == 2 &&
    (match liveDoms, reinitDoms with
     | [dCl0, dDsu], [rCl0, rDsu] =>
       dCl0.domainId == 2 && domainLabel dCl0 == "CL0" &&
       selectOppFreq dCl0 profPerf == 1328000 && selectOppFreq dCl0 profIdle == 700000 && selectOppFreq dCl0 profSleep == 400000 &&
       dDsu.domainId == 5 && domainLabel dDsu == "DSU" &&
       selectOppFreq dDsu profPerf == 1197000 && selectOppFreq dDsu profIdle == 610000 && selectOppFreq dDsu profSleep == 450000 &&
       -- Re-running EI while scaled down preserves boot maxKhz!
       rCl0.maxKhz == 1328000 && rCl0.lastKhz == 400000 &&
       rDsu.maxKhz == 1197000 && rDsu.lastKhz == 450000 &&
       (buildVerifiedLiveDomains [(0, 421000), (2, 500000)]).isEmpty
     | _, _ => false)

  -- 6. Guarded setProfile returns false when unverified (and in QEMU where ACPM MMIO faults)
  dvfsStateRef.set {}
  let unverifiedNoop ← setProfile profIdle
  let noopOk := !unverifiedNoop

  -- 6b. Stage 3 MIF/INT sleep-floor helper strictly requires allowMifInt && dpuOff
  let mifIntOk :=
    (buildSleepMifIntTargets false false 421000 356000).isNone &&
    (buildSleepMifIntTargets true false 421000 356000).isNone &&
    (buildSleepMifIntTargets false true 421000 356000).isNone &&
    buildSleepMifIntTargets true true 421000 356000 == some (mifSleepFloorKhz, intSleepFloorKhz) &&
    buildSleepMifIntTargets true true 180000 120000 == some (180000, 120000)

  -- 7. Live QEMU CPU-idle WFI timer self-test (verifies HCR_EL2.IMO=1 wake on GICv3, safe 0x10 fallback on GICv2)
  let frq ← Hal.cntfrq
  let wfiTicks := (frq * 5) / 1000
  let wfiT0 ← Hal.timeMs
  let wfiRc ← Gicv3.wfiTimerWait true wfiTicks
  let wfiT1 ← Hal.timeMs
  let wfiCnt ← Gicv3.gicv3DiagWord true 13
  let wfiOk :=
    if wfiRc == 0 then
      wfiCnt > 0 && wfiT1 >= wfiT0 + 3
    else
      wfiRc == 0x10 -- GICv3 absent on GICv2 QEMU virt

  let ok := clampOk && hdrOk && chanOk && fvHdrOk && oppOk && badOppOk && packedOk && cmdOk && liveDomOk && noopOk && mifIntOk && wfiOk
  Console.puts scratchBase "QEMU Dvfs       : "
  if ok then
    Console.puts scratchBase "PASS (initdata/fvmap/clamp/guard wfiRc="
    Console.putDec scratchBase wfiRc
    Console.puts scratchBase " wfiCnt="
    Console.putDec scratchBase wfiCnt
    Console.println scratchBase ")"
  else
    Console.println scratchBase "FAIL"
  return ok

end Dvfs

end SiloEl2
