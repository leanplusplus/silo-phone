import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Stage2
import SiloEl2.Vault
import SiloEl2.WifiPcie

/-! Pure Lean 4 Silo Kexec Handoff (`SILOKX01`), BCM4390 L2 MsgBuf Data Plane (DMA + TCM),
    and Constant-Time Authenticated `SDV1` UDP/5111 Wi-Fi Dev Server (`SiloEl2.Vault`). -/

namespace SiloEl2

namespace WifiKexec

def kexecKernelPa  : UInt64 := 0x87000000
def kexecKernelMax : UInt64 := 0x00180000
def kexecEl1Pa     : UInt64 := 0x87200000
def kexecEl1Max    : UInt64 := 0x00200000
def kexecHandoffPa : UInt64 := 0x87400000
def kexecHandoffSz : Nat    := 712
def kexecMagic     : UInt64 := 0x3130584B4F4C4953 -- "SILOKX01" LE

-- 100% unreserved Normal WB DRAM on both Pixel 10a (`stallion`) and Pixel 9 Pro XL (`komodo`)
-- (verified against live FDT: 15.5 MiB above `seclog_mem@0xC3080000`, 256+ MiB below `header@0xD8100000`).
def otaStagePa     : UInt64 := 0xC4000000
def otaStageMax    : UInt64 := 0x04000000 -- 64 MiB (`boot_b` exact partition size)
def otaBitmapPa    : UInt64 := 0xC8000000 -- 8 KiB chunk-received bitmap (65536 chunks × 1024 B = 64 MiB)
def otaBitmapBytes : UInt64 := 8192

-- Aggregated Work Item constants (verified against bcm4390/include/{bcmpcie,bcmmsgbuf}.h)
def msgTypeRxPost     : UInt8  := 0x11 -- MSG_TYPE_RXBUF_POST
def msgTypeRxCmpl     : UInt8  := 0x12 -- MSG_TYPE_RXBUF_CMPLT
def msgTypeRxPostAggr : UInt8  := 0x31 -- MSG_TYPE_RXBUF_POST_AGGR (2 items / 32 B slot)
def msgTypeRxCmplAggr : UInt8  := 0x32 -- MSG_TYPE_RX_CMPLT_AGGR (head: 2 items, ext: 5 items / 40 B slot)
def aggrWiRxPost      : UInt8  := 0x02 -- PCIE_AGGR_WI_RXPOST (1 << 1)
def aggrWiTxCpl       : UInt8  := 0x04 -- PCIE_AGGR_WI_TXCPL  (1 << 2)
def aggrWiRxCpl       : UInt8  := 0x08 -- PCIE_AGGR_WI_RXCPL  (1 << 3)
def dhdAggrWiEn       : UInt8  := 0x0E -- RXPOST | TXCPL | RXCPL
def txFlushBatchMax   : Nat    := 48   -- TXP_FLUSH_MAX_ITEMS_FLUSH_CNT

/-- Safe/Turbo Wi-Fi DMA ring profile boundary (Core 0 Simple Default Wi-Fi fail-open
    inside 2 MiB `[0x84000000, 0x84200000)` vs Turbo 8 MiB `[0x85000000, 0x85800000)`). -/
structure WifiDmaProfile where
  turbo        : Bool
  base         : UInt64
  size         : UInt64
  rxPostRingPa : UInt64
  rxCmplRingPa : UInt64
  rxPoolPa     : UInt64
  txDataPoolPa : UInt64
  txFlowRingPa : UInt64
  txCmplRingPa : UInt64
  rxPostItems  : UInt32
  rxCmplItems  : UInt32
  rxPoolCount  : UInt32
  txItems      : UInt32
  txInFlightCap : UInt32
  rxPktIdBase  : UInt32
  txPktIdBase  : UInt32
  aggrWiEn     : UInt8
  deriving Inhabited

def safeWifiProfile : WifiDmaProfile :=
  let b : UInt64 := 0x84000000
  { turbo         := false
    base          := b
    size          := 0x00200000
    rxPostRingPa  := b + 0x060000 -- 512 x 32 B = 16 KiB
    rxCmplRingPa  := b + 0x064000 -- 512 x 40 B = 20 KiB
    rxPoolPa      := b + 0x080000 -- 256 x 2 KiB = 512 KiB
    txDataPoolPa  := b + 0x100000 -- 256 x 2 KiB = 512 KiB
    txFlowRingPa  := b + 0x180000 -- 256 x 48 B = 12 KiB
    txCmplRingPa  := b + 0x184000 -- 256 x 24 B = 6 KiB
    rxPostItems   := 512
    rxCmplItems   := 512
    rxPoolCount   := 256
    txItems       := 256
    txInFlightCap := 24
    rxPktIdBase   := 0x0200
    txPktIdBase   := 0x0300
    aggrWiEn      := 0 }

def turboWifiProfile : WifiDmaProfile :=
  let b : UInt64 := 0x85000000
  { turbo         := true
    base          := b
    size          := 0x00800000
    rxPostRingPa  := b + 0x020000 -- 2048 x 32 B = 64 KiB
    rxCmplRingPa  := b + 0x030000 -- 2048 x 40 B = 80 KiB
    txFlowRingPa  := b + 0x050000 -- 1024 x 48 B = 48 KiB
    txCmplRingPa  := b + 0x060000 -- 1024 x 24 B = 24 KiB
    txDataPoolPa  := b + 0x100000 -- 1024 x 2 KiB = 2 MiB
    rxPoolPa      := b + 0x300000 -- 1536 x 2 KiB = 3 MiB
    rxPostItems   := 2048
    rxCmplItems   := 2048
    rxPoolCount   := 1536
    txItems       := 1024
    txInFlightCap := 24
    rxPktIdBase   := 0x0200       -- [0x0200..0x07FF] disjoint from event [0x0100..0x010F], ctrl [0x0001..0x01FF], and TX [0x0800..0x0BFF]
    txPktIdBase   := 0x0800
    aggrWiEn      := aggrWiRxPost ||| aggrWiRxCpl }

theorem wifi_profiles_bounds_and_disjoint :
    safeWifiProfile.rxPoolPa + safeWifiProfile.rxPoolCount.toUInt64 * 2048 <= safeWifiProfile.txDataPoolPa ∧
    safeWifiProfile.txDataPoolPa + safeWifiProfile.txItems.toUInt64 * 2048 <= safeWifiProfile.txFlowRingPa ∧
    safeWifiProfile.txCmplRingPa + safeWifiProfile.txItems.toUInt64 * 24 <= safeWifiProfile.base + safeWifiProfile.size ∧
    turboWifiProfile.rxPostRingPa + turboWifiProfile.rxPostItems.toUInt64 * 32 <= turboWifiProfile.rxCmplRingPa ∧
    turboWifiProfile.rxCmplRingPa + turboWifiProfile.rxCmplItems.toUInt64 * 40 <= turboWifiProfile.txFlowRingPa ∧
    turboWifiProfile.txFlowRingPa + turboWifiProfile.txItems.toUInt64 * 48 <= turboWifiProfile.txCmplRingPa ∧
    turboWifiProfile.txCmplRingPa + turboWifiProfile.txItems.toUInt64 * 24 <= turboWifiProfile.txDataPoolPa ∧
    turboWifiProfile.txDataPoolPa + turboWifiProfile.txItems.toUInt64 * 2048 <= turboWifiProfile.rxPoolPa ∧
    turboWifiProfile.rxPoolPa + turboWifiProfile.rxPoolCount.toUInt64 * 2048 <= turboWifiProfile.base + turboWifiProfile.size ∧
    turboWifiProfile.rxPktIdBase + turboWifiProfile.rxPoolCount <= turboWifiProfile.txPktIdBase ∧
    turboWifiProfile.txPktIdBase + turboWifiProfile.txItems <= 0x0C00 := by
  decide

-- Default safe-mode compatibility aliases (2 MiB cage [0x84000000, 0x84200000))
def wifiDmaBase    : UInt64 := safeWifiProfile.base
def rxPostRingPa   : UInt64 := safeWifiProfile.rxPostRingPa
def rxCmplRingPa   : UInt64 := safeWifiProfile.rxCmplRingPa
def rxPool256Pa    : UInt64 := safeWifiProfile.rxPoolPa
def txDataPoolPa   : UInt64 := safeWifiProfile.txDataPoolPa
def txFlowRing0Pa  : UInt64 := safeWifiProfile.txFlowRingPa
def txCmplRingPa   : UInt64 := safeWifiProfile.txCmplRingPa
def txRingItems    : UInt32 := safeWifiProfile.txItems
def txRingMask     : UInt32 := safeWifiProfile.txItems - 1
def txRingMask16   : UInt16 := (safeWifiProfile.txItems - 1).toUInt16
def txInFlightCap  : UInt32 := safeWifiProfile.txInFlightCap

initialize activeProfileRef : IO.Ref WifiDmaProfile ← IO.mkRef safeWifiProfile
initialize rxAggrCplEnRef   : IO.Ref Bool ← IO.mkRef false
initialize rxAggrPostEnRef  : IO.Ref Bool ← IO.mkRef false
initialize rxAggrRemRef     : IO.Ref Nat  ← IO.mkRef 0
initialize rxPostEpochRef   : IO.Ref UInt8 ← IO.mkRef 0
initialize rxPostPairRef    : IO.Ref (Option UInt32) ← IO.mkRef none

def getActiveProfile : BaseIO WifiDmaProfile := activeProfileRef.get

def setAggrModes (rxPostAggr rxCplAggr : Bool) : BaseIO Unit := do
  rxAggrPostEnRef.set rxPostAggr
  rxAggrCplEnRef.set rxCplAggr
  rxAggrRemRef.set 0
  rxPostPairRef.set none
  rxPostEpochRef.set 0

/-- Switches back to Core 0 Simple Default Wi-Fi (2 MiB safe cage, non-aggregated MsgBuf). -/
def resetToSafeProfile : BaseIO Unit := do
  activeProfileRef.set safeWifiProfile
  WifiS2mpu.setTurboProfileActive false
  setAggrModes false false

/-- Requests the 8 MiB Turbo Wi-Fi 7 DMA profile (`[0x85000000, 0x85800000)`).
    Fails closed back to `safeWifiProfile` (2 MiB) if S2MPU caging does not succeed. -/
def requestTurboProfile (isQemuVirt : Bool) (ufsWin : @& Hal.S2mpuWindow) (smptPa : UInt64) : BaseIO Bool := do
  let res ← WifiS2mpu.cageHsi2 isQemuVirt (WifiS2mpu.mkTurboWifiWindow ()) ufsWin smptPa 1
  if (res >>> 32) == 0 then
    resetToSafeProfile
    return false
  WifiS2mpu.setTurboProfileActive true
  activeProfileRef.set turboWifiProfile
  setAggrModes false false
  return true

def pcie1Cfg0Base  : UInt64 := 0x60FFE000

def sdv1Port       : UInt16 := 5111
def sdv1Magic      : UInt32 := 0x31564453 -- "SDV1" LE
def el1FbMagic     : UInt64 := 0x46314C454F4C4953 -- "SILOEL1F" LE
def l2MaxFrame     : Nat    := 1536

initialize manifestInstallHookRef : IO.Ref (UInt64 → UInt64 → UInt64 → BaseIO Bool) ←
  IO.mkRef (fun _ _ _ => pure true)

initialize otaCommitHookRef : IO.Ref (UInt64 → UInt64 → ByteArray → BaseIO (Bool × String)) ←
  IO.mkRef (fun _ _ _ => pure (false, "ERR OTA hook_not_wired\n"))

initialize otaRebootHookRef : IO.Ref (BaseIO Unit) ←
  IO.mkRef (pure ())

initialize consoleCmdHookRef : IO.Ref (ByteArray → BaseIO String) ←
  IO.mkRef (fun _ => pure "ERR console_not_wired\n")

initialize consoleCmdPayRef : IO.Ref ByteArray ←
  IO.mkRef (ByteArray.emptyWithCapacity 0)

initialize otaStageActiveRef : IO.Ref Bool ← IO.mkRef false
initialize otaLastPktMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize otaExpSha256Ref : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize txInFlightRef : IO.Ref UInt32 ← IO.mkRef 0
initialize txBusy0Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy1Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy2Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy3Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy4Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy5Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy6Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy7Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy8Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy9Ref  : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy10Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy11Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy12Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy13Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy14Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize txBusy15Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize cachedBar0Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize cachedBar0WinRef : IO.Ref UInt32 ← IO.mkRef 0
initialize cachedRxWidxRef : IO.Ref UInt16 ← IO.mkRef 0
initialize rxRepostPendingRef : IO.Ref UInt32 ← IO.mkRef 0
initialize lastTx0Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize lastTx1Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize lastTx2Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize lastTx3Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize lastCmpl0Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize lastCmpl1Ref : IO.Ref UInt64 ← IO.mkRef 0
initialize txDupCntRef : IO.Ref UInt32 ← IO.mkRef 0
initialize txBadCmplRef : IO.Ref UInt32 ← IO.mkRef 0

private def txBusyWordRef (wIdx : UInt32) : IO.Ref UInt64 :=
  match wIdx with
  | 0 => txBusy0Ref | 1 => txBusy1Ref | 2 => txBusy2Ref | 3 => txBusy3Ref
  | 4 => txBusy4Ref | 5 => txBusy5Ref | 6 => txBusy6Ref | 7 => txBusy7Ref
  | 8 => txBusy8Ref | 9 => txBusy9Ref | 10 => txBusy10Ref | 11 => txBusy11Ref
  | 12 => txBusy12Ref | 13 => txBusy13Ref | 14 => txBusy14Ref | _ => txBusy15Ref

private def txBusyClearAll : BaseIO Unit := do
  txBusy0Ref.set 0; txBusy1Ref.set 0; txBusy2Ref.set 0; txBusy3Ref.set 0
  txBusy4Ref.set 0; txBusy5Ref.set 0; txBusy6Ref.set 0; txBusy7Ref.set 0
  txBusy8Ref.set 0; txBusy9Ref.set 0; txBusy10Ref.set 0; txBusy11Ref.set 0
  txBusy12Ref.set 0; txBusy13Ref.set 0; txBusy14Ref.set 0; txBusy15Ref.set 0

private def txBusyGet (slot : UInt32) : BaseIO Bool := do
  if slot >= 1024 then return true
  let w ← (txBusyWordRef (slot >>> 6)).get
  return ((w >>> (slot &&& 63).toUInt64) &&& 1) != 0

private def txBusySet (slot : UInt32) (busy : Bool) : BaseIO Bool := do
  if slot >= 1024 then return false
  let ref := txBusyWordRef (slot >>> 6)
  let w ← ref.get
  let bit : UInt64 := (1 : UInt64) <<< (slot &&& 63).toUInt64
  let wasBusy := (w &&& bit) != 0
  if busy then
    ref.set (w ||| bit)
    return !wasBusy
  else
    ref.set (w &&& (~~~bit))
    return wasBusy

private def findFreeTxSlot (prof : WifiDmaProfile) (start : UInt32) : BaseIO (Option UInt32) := do
  let n := prof.txItems.toNat
  let mask := prof.txItems - 1
  let mut idx := start &&& mask
  for _ in [:n] do
    if !(← txBusyGet idx) then return some idx
    idx := (idx + 1) &&& mask
  return none

def invalidateDoorbellCache : BaseIO Unit := do
  cachedBar0WinRef.set 0

def resetTxInFlight : BaseIO Unit := do
  txInFlightRef.set 0
  txDupCntRef.set 0
  txBadCmplRef.set 0
  txBusyClearAll
  cachedBar0Ref.set 0
  cachedBar0WinRef.set 0
  cachedRxWidxRef.set 0
  rxRepostPendingRef.set 0
  rxAggrRemRef.set 0
  rxPostPairRef.set none
  rxPostEpochRef.set 0

def getTxDebugStr : BaseIO String := do
  let inFl ← txInFlightRef.get
  let dup ← txDupCntRef.get
  let bad ← txBadCmplRef.get
  let t0 ← lastTx0Ref.get
  let t1 ← lastTx1Ref.get
  let t2 ← lastTx2Ref.get
  let t3 ← lastTx3Ref.get
  let c0 ← lastCmpl0Ref.get
  let c1 ← lastCmpl1Ref.get
  return "txDbg(inFl=" ++ Nat.repr inFl.toNat ++ " dup=" ++ Nat.repr dup.toNat ++
    " badC=" ++ Nat.repr bad.toNat ++
    " last=[" ++ Console.hex64Str t3 ++ "," ++ Console.hex64Str t2 ++ "," ++
    Console.hex64Str t1 ++ "," ++ Console.hex64Str t0 ++ "]" ++
    " cpl=[" ++ Console.hex64Str c1 ++ "," ++ Console.hex64Str c0 ++ "])"

def isOtaStagingActive : BaseIO Bool := otaStageActiveRef.get

-- Handoff byte offsets (`sizeof(struct silo_kexec_handoff) == 712`)
private def hoKexecCnt   : UInt64 := 16
private def hoEl1Staged  : UInt64 := 20
private def hoDevKey     : UInt64 := 24
private def hoEl1Len     : UInt64 := 32
private def hoEl1Hash    : UInt64 := 40
private def hoPcie2Core  : UInt64 := 96
private def hoBooted     : UInt64 := 128
private def hoH2dWidxTcm : UInt64 := 136
private def hoD2hWidxTcm : UInt64 := 140
private def hoD2hRidxTcm : UInt64 := 144
private def hoDmaIdx     : UInt64 := 148
private def hoIdx2b      : UInt64 := 152
private def hoRev7       : UInt64 := 156
private def hoRxOffset   : UInt64 := 176
private def hoRxpostWidx : UInt64 := 192
private def hoD2hTxRidx  : UInt64 := 194
private def hoD2hRxRidx  : UInt64 := 196
private def hoFlowWidx0  : UInt64 := 198
private def hoTxSlot     : UInt64 := 212
private def hoDhcpIp     : UInt64 := 216
private def hoDhcpMask   : UInt64 := 220
private def hoGwIp       : UInt64 := 224
private def hoDnsIp      : UInt64 := 228
private def hoMyMacHi    : UInt64 := 232
private def hoMyMacLo    : UInt64 := 236
private def hoGwMacHi    : UInt64 := 240
private def hoGwMacLo    : UInt64 := 244
private def hoChecksum   : UInt64 := 704

-- Shared L2 / Ctrl offsets (`ln_unikernel_abi.h`)
private def ctrlOff    : UInt64 := 0x00800
private def l2RxOff    : UInt64 := 0x08000
private def l2TxOff    : UInt64 := 0x18000
private def l2Slots    : UInt32 := 31

/-- Non-escaping fixed-layout `SDV1` header metadata (`StackAlloc` candidate). -/
private structure Sdv1Hdr where
  cmd    : UInt8
  flags  : UInt8
  payLen : UInt16
  seq    : UInt32
  arg0   : UInt32
  arg1   : UInt32

structure WdevState where
  fdtPa        : UInt64
  runtimeBase  : UInt64
  isStallion   : Bool := true
  active       : Bool := false
  kexecCount   : UInt32 := 0
  devKey       : UInt64 := 0
  pcie2Core    : UInt64 := 0
  booted       : Bool := false
  h2dWidxTcm   : UInt32 := 0
  d2hWidxTcm   : UInt32 := 0
  d2hRidxTcm   : UInt32 := 0
  dmaIdx       : Bool := true
  idx2b        : Bool := false
  rev7         : Bool := true
  dmaRxOffset  : UInt32 := 0
  rxpostWidx   : UInt16 := 0
  d2hTxRidx    : UInt16 := 0
  d2hRxRidx    : UInt16 := 0
  flowWidx0    : UInt16 := 0
  txSlot       : UInt32 := 0
  dhcpIp       : UInt32 := 0
  dhcpMask     : UInt32 := 0
  gwIp         : UInt32 := 0
  dnsIp        : UInt32 := 0
  myMacHi      : UInt32 := 0
  myMacLo      : UInt32 := 0
  gwMacHi      : UInt32 := 0
  gwMacLo      : UInt32 := 0
  stageActive  : Bool := false
  stageTarget  : UInt32 := 0
  stageTotLen  : UInt32 := 0
  stageMaxOff  : UInt32 := 0
  stageExpHash : UInt64 := 0
  el1Ready     : Bool := false
  el1Len       : UInt32 := 0
  el1Hash      : UInt64 := 0
  kernReady    : Bool := false
  kernLen      : UInt32 := 0
  kernHash     : UInt64 := 0
  otaActive    : Bool := false
  otaTotLen    : UInt32 := 0
  otaNumChunks : UInt32 := 0
  otaChunkSize : UInt32 := 1024
  pendActive   : Bool := false
  pendCmd      : UInt8 := 0
  pendSeq      : UInt32 := 0
  pendArg0     : UInt32 := 0
  pendArg1     : UInt32 := 0
  pendPeerIp   : UInt32 := 0
  pendPort     : UInt16 := 0
  pendMacHi    : UInt32 := 0
  pendMacLo    : UInt32 := 0
  rxFrames     : UInt32 := 0
  arpRx        : UInt32 := 0
  arpTx        : UInt32 := 0
  sdvRx        : UInt32 := 0
  sdvAuthOk    : UInt32 := 0
  sdvTx        : UInt32 := 0
  lastEtype    : UInt16 := 0

initialize rawHandoffRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)

private def mkSdv1Hdr20 (cmd flags : UInt8) (payLen : UInt16) (seq arg0 arg1 : UInt32) : ByteArray :=
  let h := ByteArray.emptyWithCapacity 20
  let h := SiloPlatform.pushLe32 h sdv1Magic
  let h := (h.push cmd).push flags
  let h := (h.push payLen.toUInt8).push (payLen >>> 8).toUInt8
  let h := SiloPlatform.pushLe32 h seq
  let h := SiloPlatform.pushLe32 h arg0
  SiloPlatform.pushLe32 h arg1

def selfTestVaultAndAuth (scratchBase : UInt64) : BaseIO Bool := do
  let h20 := mkSdv1Hdr20 1 0 4 1 0 0
  let pay := "PING".toUTF8
  let ph := Hal.fnv1a64Bytes pay pay.size
  let key : UInt64 := 0x0123456789ABCDEF
  let tag := Vault.signSdv1 key h20 ph
  let okSign := tag == 0x0CA53BBF92F5BF30
  let okVerHit := Vault.verifySdv1 key h20 ph 0x0CA53BBF92F5BF30
  let okVerMiss := !(Vault.verifySdv1 key h20 ph 0x0CA53BBF92F5BF31)
  let okPinHit := Vault.verifyPinWords 0x31323334 0x35363738 0x31323334 0x35363738
  let okPinMiss := !(Vault.verifyPinWords 0x31323334 0x35363738 0x31323334 0x35363739)
  let okBufHit := Vault.verifyPinSecretBuf 0x31323334 0x35363738 0x31323334 0x35363738
  let okBufMiss := !(Vault.verifyPinSecretBuf 0x31323334 0x35363738 0x31323334 0x35363739)
  let okNv1 := Vault.selfTestNv1
  let vaultOk := okVerHit && okVerMiss && okPinHit && okPinMiss && okBufHit && okBufMiss && okNv1
  Console.puts scratchBase "QEMU Vault/@[secret] : "
  Console.println scratchBase (if vaultOk then "PASS (CT HMAC + SecretBuffer wipe)" else "FAIL")
  Console.puts scratchBase "QEMU WiFiDev/Kexec : "
  Console.puts scratchBase (if okSign && vaultOk then "PASS auth=" else "FAIL auth=")
  Console.putHex64 scratchBase tag
  Console.println scratchBase ""
  return okSign && vaultOk

-- ============================================================================
-- Kexec Handoff Restore / Capture (`SILOKX01` @ 0x87400000)
-- ============================================================================

def syncCtrlNet (sharedBase : UInt64) (w : WdevState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let c := sharedBase + ctrlOff
  Hal.wr64 c 0x4C4E554B30303031
  Hal.wr8 (c + 28) ((w.myMacHi >>> 8) &&& 0xFF).toUInt8
  Hal.wr8 (c + 29) (w.myMacHi &&& 0xFF).toUInt8
  Hal.wr8 (c + 30) ((w.myMacLo >>> 24) &&& 0xFF).toUInt8
  Hal.wr8 (c + 31) ((w.myMacLo >>> 16) &&& 0xFF).toUInt8
  Hal.wr8 (c + 32) ((w.myMacLo >>> 8) &&& 0xFF).toUInt8
  Hal.wr8 (c + 33) (w.myMacLo &&& 0xFF).toUInt8
  Hal.wr8 (c + 34) (if w.booted && w.dhcpIp != 0 then 1 else 0)
  Hal.wr32 (c + 36) w.dhcpIp
  Hal.wr32 (c + 40) w.gwIp
  Hal.wr32 (c + 44) w.dhcpMask
  Hal.wr32 (c + 48) w.dnsIp
  Hal.dcacheCivac c 512

def tryRestoreHandoff (wRef : IO.Ref WdevState) (stRef : IO.Ref Stage2.TrapState) : BaseIO Bool := do
  Hal.dcacheCivac kexecHandoffPa 4096
  let magic ← Hal.rd64LeMem kexecHandoffPa
  let ver ← Hal.rd32LeMem (kexecHandoffPa + 8)
  let sz ← Hal.rd32LeMem (kexecHandoffPa + 12)
  if magic != kexecMagic || ver != 1 || sz.toNat != kexecHandoffSz then
    return false
  let csum ← Hal.fnv1a64Mem kexecHandoffPa 704
  let expCsum ← Hal.rd64LeMem (kexecHandoffPa + hoChecksum)
  if csum != expCsum then
    return false

  let raw ← Hal.readBytes kexecHandoffPa kexecHandoffSz.toUInt32
  let w ← wRef.get
  let booted := (← Hal.rd32LeMem (kexecHandoffPa + hoBooted)) != 0
  let w' : WdevState := { w with
    active      := booted
    kexecCount  := ← Hal.rd32LeMem (kexecHandoffPa + hoKexecCnt)
    devKey      := ← Hal.rd64LeMem (kexecHandoffPa + hoDevKey)
    pcie2Core   := ← Hal.rd64LeMem (kexecHandoffPa + hoPcie2Core)
    booted      := booted
    h2dWidxTcm  := ← Hal.rd32LeMem (kexecHandoffPa + hoH2dWidxTcm)
    d2hWidxTcm  := ← Hal.rd32LeMem (kexecHandoffPa + hoD2hWidxTcm)
    d2hRidxTcm  := ← Hal.rd32LeMem (kexecHandoffPa + hoD2hRidxTcm)
    dmaIdx      := (← Hal.rd32LeMem (kexecHandoffPa + hoDmaIdx)) != 0
    idx2b       := (← Hal.rd32LeMem (kexecHandoffPa + hoIdx2b)) != 0
    rev7        := (← Hal.rd32LeMem (kexecHandoffPa + hoRev7)) != 0
    dmaRxOffset := ← Hal.rd32LeMem (kexecHandoffPa + hoRxOffset)
    rxpostWidx  := ← Hal.rd16LeMem (kexecHandoffPa + hoRxpostWidx)
    d2hTxRidx   := ← Hal.rd16LeMem (kexecHandoffPa + hoD2hTxRidx)
    d2hRxRidx   := ← Hal.rd16LeMem (kexecHandoffPa + hoD2hRxRidx)
    flowWidx0   := ← Hal.rd16LeMem (kexecHandoffPa + hoFlowWidx0)
    txSlot      := ← Hal.rd32LeMem (kexecHandoffPa + hoTxSlot)
    dhcpIp      := ← Hal.rd32LeMem (kexecHandoffPa + hoDhcpIp)
    dhcpMask    := ← Hal.rd32LeMem (kexecHandoffPa + hoDhcpMask)
    gwIp        := ← Hal.rd32LeMem (kexecHandoffPa + hoGwIp)
    dnsIp       := ← Hal.rd32LeMem (kexecHandoffPa + hoDnsIp)
    myMacHi     := ← Hal.rd32LeMem (kexecHandoffPa + hoMyMacHi)
    myMacLo     := ← Hal.rd32LeMem (kexecHandoffPa + hoMyMacLo)
    gwMacHi     := ← Hal.rd32LeMem (kexecHandoffPa + hoGwMacHi)
    gwMacLo     := ← Hal.rd32LeMem (kexecHandoffPa + hoGwMacLo)
  }
  rawHandoffRef.set raw
  Hal.memzero kexecHandoffPa kexecHandoffSz.toUInt64
  Hal.dcacheCivac kexecHandoffPa 4096
  wRef.set w'
  let st ← stRef.get
  syncCtrlNet st.sharedBase w'
  return true

private def saveHandoffForKexec (w : WdevState) (useEl1 : Bool) : BaseIO Unit := do
  let raw ← rawHandoffRef.get
  if raw.size == kexecHandoffSz then
    Hal.writeBytes kexecHandoffPa raw 0 kexecHandoffSz.toUInt32
  else
    Hal.memzero kexecHandoffPa kexecHandoffSz.toUInt64
  Hal.wr64LeMem kexecHandoffPa kexecMagic
  Hal.wr32LeMem (kexecHandoffPa + 8) 1
  Hal.wr32LeMem (kexecHandoffPa + 12) kexecHandoffSz.toUInt32
  Hal.wr32LeMem (kexecHandoffPa + hoKexecCnt) (w.kexecCount + 1)
  Hal.wr32LeMem (kexecHandoffPa + hoEl1Staged) (if useEl1 then 1 else 0)
  Hal.wr64LeMem (kexecHandoffPa + hoDevKey) w.devKey
  Hal.wr64LeMem (kexecHandoffPa + hoEl1Len) (if useEl1 then w.el1Len.toUInt64 else 0)
  Hal.wr64LeMem (kexecHandoffPa + hoEl1Hash) (if useEl1 then w.el1Hash else 0)
  Hal.wr64LeMem (kexecHandoffPa + hoPcie2Core) w.pcie2Core
  Hal.wr32LeMem (kexecHandoffPa + hoBooted) (if w.booted then 1 else 0)
  Hal.wr32LeMem (kexecHandoffPa + hoH2dWidxTcm) w.h2dWidxTcm
  Hal.wr32LeMem (kexecHandoffPa + hoD2hWidxTcm) w.d2hWidxTcm
  Hal.wr32LeMem (kexecHandoffPa + hoD2hRidxTcm) w.d2hRidxTcm
  Hal.wr32LeMem (kexecHandoffPa + hoDmaIdx) (if w.dmaIdx then 1 else 0)
  Hal.wr32LeMem (kexecHandoffPa + hoIdx2b) (if w.idx2b then 1 else 0)
  Hal.wr32LeMem (kexecHandoffPa + hoRev7) (if w.rev7 then 1 else 0)
  Hal.wr32LeMem (kexecHandoffPa + hoRxOffset) w.dmaRxOffset
  Hal.wr16LeMem (kexecHandoffPa + hoRxpostWidx) w.rxpostWidx
  Hal.wr16LeMem (kexecHandoffPa + hoD2hTxRidx) w.d2hTxRidx
  Hal.wr16LeMem (kexecHandoffPa + hoD2hRxRidx) w.d2hRxRidx
  Hal.wr16LeMem (kexecHandoffPa + hoFlowWidx0) w.flowWidx0
  Hal.wr32LeMem (kexecHandoffPa + hoTxSlot) w.txSlot
  Hal.wr32LeMem (kexecHandoffPa + hoDhcpIp) w.dhcpIp
  Hal.wr32LeMem (kexecHandoffPa + hoDhcpMask) w.dhcpMask
  Hal.wr32LeMem (kexecHandoffPa + hoGwIp) w.gwIp
  Hal.wr32LeMem (kexecHandoffPa + hoDnsIp) w.dnsIp
  Hal.wr32LeMem (kexecHandoffPa + hoMyMacHi) w.myMacHi
  Hal.wr32LeMem (kexecHandoffPa + hoMyMacLo) w.myMacLo
  Hal.wr32LeMem (kexecHandoffPa + hoGwMacHi) w.gwMacHi
  Hal.wr32LeMem (kexecHandoffPa + hoGwMacLo) w.gwMacLo
  let csum ← Hal.fnv1a64Mem kexecHandoffPa 704
  Hal.wr64LeMem (kexecHandoffPa + hoChecksum) csum
  Hal.dcacheCivac kexecHandoffPa 4096

-- ============================================================================
-- Pure Lean 4 BCM4390 MsgBuf TX / RX Engine (DMA + TCM Index Paths)
-- ============================================================================

private def msgbufRingBase (prof : WifiDmaProfile) (ringId : UInt64) : UInt64 :=
  if ringId == 0 then prof.base + 0x00000
  else if ringId == 1 then prof.base + 0x01000
  else if ringId == 2 then prof.base + 0x02000
  else if ringId == 3 then prof.txCmplRingPa
  else if ringId == 4 then prof.base + 0x04000
  else if ringId == 5 then prof.base + 0x05000
  else if ringId == 6 then prof.base + 0x05400
  else if ringId == 7 then prof.base + 0x05800
  else if ringId == 8 then prof.base + 0x05C00
  else 0

private def bcmDoorbell (pcie2Core ringIdx : UInt64) (widx : UInt16) : BaseIO Unit := do
  let pcie2B := pcie2Core &&& 0xFFFFF000
  if pcie2B == 0 then return ()
  let word : UInt32 := (0xFF000000 : UInt32) ||| ((ringIdx.toUInt32 &&& 0xFF) <<< 16) ||| widx.toUInt32
  if !(← WifiPcie.isAspmL1Enabled) then
    let cb0 ← cachedBar0Ref.get
    let cwin ← cachedBar0WinRef.get
    if cb0 != 0 && cwin == pcie2B.toUInt32 then
      let hwWin ← Hal.probeRd32 (pcie1Cfg0Base + 0x80)
      if hwWin == 0xDEADFA17 then return ()
      if (hwWin &&& 0xFFFFF000) != pcie2B.toUInt32 then
        let _ ← Hal.probeWr32 (pcie1Cfg0Base + 0x80) pcie2B.toUInt32
        let _ ← Hal.probeRd32 (pcie1Cfg0Base + 0x80)
      Hal.dmb
      Hal.wr32 (cb0 + WifiPcie.bcmPcie2DarH2dDb0) word
      return ()
  if !(← WifiPcie.ensurePcie1AwakeForMmio) then return ()
  let rawB0 ← Hal.probeRd32 (pcie1Cfg0Base + 0x10)
  if rawB0 == 0xDEADFA17 then
    WifiPcie.allowPcie1L1Again
    return ()
  let b0 := rawB0.toUInt64 &&& 0xFFFFFFF0
  if b0 == 0 then
    WifiPcie.allowPcie1L1Again
    return ()
  let _ ← Hal.probeWr32 (pcie1Cfg0Base + 0x80) pcie2B.toUInt32
  let _ ← Hal.probeRd32 (pcie1Cfg0Base + 0x80)
  cachedBar0Ref.set b0
  cachedBar0WinRef.set pcie2B.toUInt32
  let _ ← Hal.probeWr32 (b0 + WifiPcie.bcmPcie2DarH2dDb0) word
  WifiPcie.allowPcie1L1Again

private def bcmGetBar2Base : BaseIO UInt64 := do
  let raw ← Hal.probeRd32 (pcie1Cfg0Base + 0x18)
  if raw == 0xDEADFA17 then return 0
  return raw.toUInt64 &&& 0xFFFFFFF0

private def bcmEnsureBar1Win (bpAddr : UInt32) : BaseIO Bool := do
  let wantWin : UInt32 := bpAddr &&& (0xFFC00000 : UInt32)
  let rawCur ← Hal.probeRd32 (pcie1Cfg0Base + 0x84)
  if rawCur == 0xDEADFA17 then return false
  let curWin : UInt32 := rawCur &&& (0xFFC00000 : UInt32)
  if curWin != wantWin then
    let _ ← Hal.probeWr32 (pcie1Cfg0Base + 0x84) wantWin
    let _ ← Hal.probeRd32 (pcie1Cfg0Base + 0x84)
  return true

private def bcmRamRead32 (bpAddr : UInt32) : BaseIO UInt32 := do
  let a64 := bpAddr.toUInt64
  if (a64 &&& 3) != 0 || a64 >= 0x01000000 then return 0xFFFFFFFF
  if !(← WifiPcie.ensurePcie1AwakeForMmio) then return 0xFFFFFFFF
  let b2 ← bcmGetBar2Base
  if b2 == 0 then
    WifiPcie.allowPcie1L1Again
    return 0xFFFFFFFF
  if !(← bcmEnsureBar1Win bpAddr) then
    WifiPcie.allowPcie1L1Again
    return 0xFFFFFFFF
  let v ← Hal.probeRd32 (b2 + (a64 &&& 0x003FFFFC))
  WifiPcie.allowPcie1L1Again
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v

private def bcmRamWrite32 (bpAddr val : UInt32) : BaseIO Unit := do
  let a64 := bpAddr.toUInt64
  if (a64 &&& 3) != 0 || a64 >= 0x01000000 then return ()
  if !(← WifiPcie.ensurePcie1AwakeForMmio) then return ()
  let b2 ← bcmGetBar2Base
  if b2 == 0 then
    WifiPcie.allowPcie1L1Again
    return ()
  if !(← bcmEnsureBar1Win bpAddr) then
    WifiPcie.allowPcie1L1Again
    return ()
  let _ ← Hal.probeWr32 (b2 + (a64 &&& 0x003FFFFC)) val
  WifiPcie.allowPcie1L1Again

private def tcmWriteU16Idx (idx2b : Bool) (baseBp ringIdx : UInt32) (val : UInt16) : BaseIO Unit := do
  if idx2b then
    let byteOff := ringIdx * 2
    let wordBp := baseBp + (byteOff &&& (0xFFFFFFFC : UInt32))
    let cur ← bcmRamRead32 wordBp
    let next : UInt32 :=
      if (byteOff &&& 2) != 0 then (cur &&& (0x0000FFFF : UInt32)) ||| (val.toUInt32 <<< 16)
      else (cur &&& (0xFFFF0000 : UInt32)) ||| val.toUInt32
    bcmRamWrite32 wordBp next
  else
    bcmRamWrite32 (baseBp + ringIdx * 4) val.toUInt32

private def tcmReadU16Idx (idx2b : Bool) (baseBp ringIdx : UInt32) : BaseIO UInt16 := do
  if idx2b then
    let byteOff := ringIdx * 2
    let cur ← bcmRamRead32 (baseBp + (byteOff &&& (0xFFFFFFFC : UInt32)))
    let w : UInt32 := if (byteOff &&& 2) != 0 then (cur >>> 16) else (cur &&& (0xFFFF : UInt32))
    return w.toUInt16
  else
    return ((← bcmRamRead32 (baseBp + ringIdx * 4)) &&& (0xFFFF : UInt32)).toUInt16

private def writeH2dWidx (w : WdevState) (ringId : UInt64) (v : UInt16) : BaseIO Unit := do
  if w.dmaIdx then
    let prof ← activeProfileRef.get
    let pa := msgbufRingBase prof 5
    if w.idx2b then Hal.wr16LeMem (pa + ringId * 2) v
    else Hal.wr32LeMem (pa + ringId * 4) v.toUInt32
    Hal.dcacheCivac pa 64
  else if w.h2dWidxTcm != 0 then
    tcmWriteU16Idx w.idx2b w.h2dWidxTcm ringId.toUInt32 v

private def readD2hWidx (w : WdevState) (ringId : UInt64) : BaseIO UInt16 := do
  if w.dmaIdx then
    let prof ← activeProfileRef.get
    let pa := msgbufRingBase prof 7
    Hal.dcacheCivac pa 64
    if w.idx2b then Hal.rd16LeMem (pa + ringId * 2)
    else return (← Hal.rd32LeMem (pa + ringId * 4)).toUInt16
  else if w.d2hWidxTcm != 0 then
    tcmReadU16Idx w.idx2b w.d2hWidxTcm ringId.toUInt32
  else
    return 0

private def writeD2hRidx (w : WdevState) (ringId : UInt64) (v : UInt16) : BaseIO Unit := do
  if w.dmaIdx then
    let prof ← activeProfileRef.get
    let pa := msgbufRingBase prof 8
    if w.idx2b then Hal.wr16LeMem (pa + ringId * 2) v
    else Hal.wr32LeMem (pa + ringId * 4) v.toUInt32
    Hal.dcacheCivac pa 64
  else if w.d2hRidxTcm != 0 then
    tcmWriteU16Idx w.idx2b w.d2hRidxTcm ringId.toUInt32 v

def drainTxCmpl (wRef : IO.Ref WdevState) : BaseIO UInt32 := do
  let prof ← activeProfileRef.get
  let mask := prof.txItems - 1
  let mask16 := mask.toUInt16
  let w ← wRef.get
  let itemSz : UInt64 := if w.rev7 then 24 else 16
  let ridx := w.d2hTxRidx
  let widx ← readD2hWidx w 1
  if widx.toUInt32 >= prof.txItems || ridx == widx then return 0
  let cnt : UInt32 := (widx.toUInt32 + prof.txItems - ridx.toUInt32) &&& mask
  let mut cur := ridx
  let mut cleared : UInt32 := 0
  for _ in [:cnt.toNat] do
    let cplPa := prof.txCmplRingPa + cur.toUInt64 * itemSz
    let line0 := cplPa &&& (~~~(63 : UInt64))
    let line1 := (cplPa + itemSz - 1) &&& (~~~(63 : UInt64))
    Hal.dcacheCivac line0 (if line1 != line0 then 128 else 64)
    let reqId ← Hal.rd32LeMem (cplPa + 4)
    lastCmpl1Ref.set (← lastCmpl0Ref.get)
    lastCmpl0Ref.set ((cur.toUInt64 <<< 32) ||| reqId.toUInt64)
    if reqId >= prof.txPktIdBase then
      let slot := reqId - prof.txPktIdBase
      if slot < prof.txItems then
        if ← txBusySet slot false then
          cleared := cleared + 1
        else
          txBadCmplRef.set ((← txBadCmplRef.get) + 1)
      else
        txBadCmplRef.set ((← txBadCmplRef.get) + 1)
    else
      txBadCmplRef.set ((← txBadCmplRef.get) + 1)
    cur := (cur + 1) &&& mask16
  writeD2hRidx w 1 widx
  wRef.set { w with d2hTxRidx := widx }
  let curInFl ← txInFlightRef.get
  txInFlightRef.set (if curInFl > cleared then curInFl - cleared else 0)
  return cnt

/-- Enqueues one Ethernet frame into Flowring #2 without ringing the PCIe doorbell yet.
    Uses exact `request_id`-tracked free-slot recycling so out-of-order A-MPDU completions
    never cause duplicate `request_id`s or overwrite an in-flight 2 KiB DMA buffer.
    Caller must call `flushTxDoorbell` after a burst (or use `txEthFrame` for single-frame TX). -/
@[noinline]
def txEthFrameNoBell (wRef : IO.Ref WdevState) (eth : @& ByteArray) : BaseIO Bool := do
  if eth.size < 14 || eth.size > 1518 then return false
  let prof ← activeProfileRef.get
  let mask := prof.txItems - 1
  let mut inFl ← txInFlightRef.get
  if inFl >= prof.txInFlightCap then
    let _ ← drainTxCmpl wRef
    inFl ← txInFlightRef.get
    if inFl >= prof.txInFlightCap then return false
  let mut w ← wRef.get
  let mut slot? ← findFreeTxSlot prof w.txSlot
  if slot?.isNone then
    let _ ← drainTxCmpl wRef
    inFl ← txInFlightRef.get
    w ← wRef.get
    slot? ← findFreeTxSlot prof w.txSlot
  let some slot := slot? | return false
  let dataPa := prof.txDataPoolPa + slot.toUInt64 * 2048
  let descPa := prof.txFlowRingPa + (w.flowWidx0.toUInt64 &&& mask.toUInt64) * 48
  let wifiWin := if prof.turbo then Hal.mintTurboWifiS2mpuWindow () else Hal.mintDefaultWifiS2mpuWindow ()
  let nw? ← Hal.withTxDmaSlotN wifiWin prof.txItems slot w.flowWidx0 dataPa descPa fun dmaSlot => do
    Hal.writeBytes dmaSlot.dataPa eth 0 eth.size.toUInt32
    Hal.dcacheCivac dmaSlot.dataPa ((eth.size.toUInt64 + 63) &&& (~~~(63 : UInt64)))
    Hal.wr64LeMem (dmaSlot.descPa + 0) ((prof.txPktIdBase + dmaSlot.slot).toUInt64 <<< 32 ||| 0x0F)
    Hal.writeBytes (dmaSlot.descPa + 8) eth 0 14
    Hal.wr8 (dmaSlot.descPa + 0x16) 0x01
    Hal.wr8 (dmaSlot.descPa + 0x17) 1
    Hal.wr64LeMem (dmaSlot.descPa + 0x18) 0
    Hal.wr64LeMem (dmaSlot.descPa + 0x20) (dmaSlot.dataPa + 14)
    Hal.wr64LeMem (dmaSlot.descPa + 0x28) (((eth.size.toUInt64 - 14) &&& 0xFFFF) <<< 16)
    Hal.dcacheCivac dmaSlot.descPa 64
  match nw? with
  | none => return false
  | some nw =>
    if !(← txBusySet slot true) then
      txDupCntRef.set ((← txDupCntRef.get) + 1)
    lastTx3Ref.set (← lastTx2Ref.get)
    lastTx2Ref.set (← lastTx1Ref.get)
    lastTx1Ref.set (← lastTx0Ref.get)
    lastTx0Ref.set ((w.flowWidx0.toUInt64 <<< 48) ||| (slot.toUInt64 <<< 32) ||| (prof.txPktIdBase + slot).toUInt64)
    wRef.set { w with txSlot := (slot + 1) &&& mask, flowWidx0 := nw }
    txInFlightRef.set (inFl + 1)
    return true

def flushTxDoorbell (wRef : IO.Ref WdevState) : BaseIO Unit := do
  let w ← wRef.get
  writeH2dWidx w 2 w.flowWidx0
  bcmDoorbell w.pcie2Core 2 w.flowWidx0

@[noinline]
def txEthFrame (wRef : IO.Ref WdevState) (eth : @& ByteArray) : BaseIO Bool := do
  if ← txEthFrameNoBell wRef eth then
    flushTxDoorbell wRef
    return true
  return false

/-- Posts a single 32-byte `MSG_TYPE_RXBUF_POST (0x11)` descriptor into `rxPostRing`. -/
private def writeSingleRxPost (wRef : IO.Ref WdevState) (prof : WifiDmaProfile) (slot : UInt32) : BaseIO Unit := do
  let w ← wRef.get
  let s := if slot < prof.rxPoolCount then slot else 0
  let mask : UInt64 := (prof.rxPostItems - 1).toUInt64
  let bufPa := prof.rxPoolPa + s.toUInt64 * 2048
  let dst := prof.rxPostRingPa + (w.rxpostWidx.toUInt64 &&& mask) * 32
  Hal.wr64LeMem (dst + 0) (((prof.rxPktIdBase + s).toUInt64 <<< 32) ||| msgTypeRxPost.toUInt64)
  Hal.wr64LeMem (dst + 8) ((2048 : UInt64) <<< 16)
  Hal.wr64LeMem (dst + 16) 0
  Hal.wr64LeMem (dst + 24) bufPa
  Hal.dcacheCivac dst 64
  let nw := (w.rxpostWidx + 1) &&& (prof.rxPostItems - 1).toUInt16
  wRef.set { w with rxpostWidx := nw }
  rxRepostPendingRef.set ((← rxRepostPendingRef.get) + 1)

/-- Posts 2 RX buffers in a single 32-byte `host_rxbuf_post_aggr_t` (`MSG_TYPE_RXBUF_POST_AGGR = 0x31`,
    verified against `bcm4390/include/bcmmsgbuf.h:1716-1727`). -/
private def writeAggrRxPostPair (wRef : IO.Ref WdevState) (prof : WifiDmaProfile) (s0 s1 : UInt32) : BaseIO Unit := do
  let w ← wRef.get
  let mask : UInt64 := (prof.rxPostItems - 1).toUInt64
  let ep ← rxPostEpochRef.get
  let dst := prof.rxPostRingPa + (w.rxpostWidx.toUInt64 &&& mask) * 32
  let hdr : UInt32 :=
    msgTypeRxPostAggr.toUInt32 ||| ((2 : UInt32) <<< 8) ||| (ep.toUInt32 <<< 24)
  Hal.wr32LeMem (dst + 0) hdr
  Hal.wr16LeMem (dst + 4) 2048
  Hal.wr16LeMem (dst + 6) 2048
  Hal.wr32LeMem (dst + 8) (prof.rxPktIdBase + s0)
  Hal.wr32LeMem (dst + 12) (prof.rxPktIdBase + s1)
  Hal.wr64LeMem (dst + 16) (prof.rxPoolPa + s0.toUInt64 * 2048)
  Hal.wr64LeMem (dst + 24) (prof.rxPoolPa + s1.toUInt64 * 2048)
  Hal.dcacheCivac dst 64
  rxPostEpochRef.set (ep + 1)
  let nw := (w.rxpostWidx + 1) &&& (prof.rxPostItems - 1).toUInt16
  wRef.set { w with rxpostWidx := nw }
  rxRepostPendingRef.set ((← rxRepostPendingRef.get) + 1)

private def postOneRxNoBell (wRef : IO.Ref WdevState) (slot : UInt32) : BaseIO Unit := do
  let prof ← activeProfileRef.get
  if slot >= prof.rxPoolCount then return ()
  if ← rxAggrPostEnRef.get then
    match ← rxPostPairRef.get with
    | none => rxPostPairRef.set (some slot)
    | some prev =>
      rxPostPairRef.set none
      writeAggrRxPostPair wRef prof prev slot
  else
    writeSingleRxPost wRef prof slot

def flushRxIndices (wRef : IO.Ref WdevState) : BaseIO Unit := do
  -- Flush any odd pending RX post slot if RXPOST aggregation is active
  if ← rxAggrPostEnRef.get then
    if let some odd := ← rxPostPairRef.get then
      rxPostPairRef.set none
      let prof ← activeProfileRef.get
      writeSingleRxPost wRef prof odd
  let pend ← rxRepostPendingRef.get
  if pend == 0 then return ()
  let w ← wRef.get
  writeD2hRidx w 2 w.d2hRxRidx
  writeH2dWidx w 1 w.rxpostWidx
  bcmDoorbell w.pcie2Core 1 w.rxpostWidx
  rxRepostPendingRef.set 0

private def postOneRx (wRef : IO.Ref WdevState) (slot : UInt32) : BaseIO Unit := do
  postOneRxNoBell wRef slot
  flushRxIndices wRef

/-- Reads one `host_rxbuf_cmpl_item_t` (8 B at `itemPa`: `data_offset` u8, `flags` u8,
    `data_len` u16 LE, `request_id` u32 LE) from `MSG_TYPE_RX_CMPLT_AGGR` head or ext slot. -/
private def readRxCmplAggrItem (itemPa : UInt64) : BaseIO (UInt8 × UInt16 × UInt32) := do
  let doff ← Hal.rd8 itemPa
  let dlen ← Hal.rd16LeMem (itemPa + 2)
  let pid  ← Hal.rd32LeMem (itemPa + 4)
  return (doff, dlen, pid)

private partial def pollRxEthLoop (wRef : IO.Ref WdevState) (fuel : Nat) : BaseIO (Option ByteArray) := do
  if fuel == 0 then
    flushRxIndices wRef
    return none
  let prof ← activeProfileRef.get
  let cmplMask : UInt64 := (prof.rxCmplItems - 1).toUInt64
  let w ← wRef.get
  let mut widx ← cachedRxWidxRef.get
  if widx.toUInt32 >= prof.rxCmplItems || widx == w.d2hRxRidx then
    widx ← readD2hWidx w 2
    cachedRxWidxRef.set widx
    if widx.toUInt32 >= prof.rxCmplItems || widx == w.d2hRxRidx then
      flushRxIndices wRef
      return none
  let itemSz : UInt64 := if w.rev7 then 40 else 32
  let cplPa := prof.rxCmplRingPa + (w.d2hRxRidx.toUInt64 &&& cmplMask) * itemSz
  Hal.dcacheCivac cplPa 64
  let nr := (w.d2hRxRidx + 1) &&& (prof.rxCmplItems - 1).toUInt16
  wRef.set { w with d2hRxRidx := nr }

  let aggrRem ← rxAggrRemRef.get
  if aggrRem > 0 then
    -- Continuation `host_rxbuf_cmpl_aggr_ext_t` (up to 5 x 8 B items per 40 B entry)
    let cnt := if aggrRem < 5 then aggrRem else 5
    rxAggrRemRef.set (aggrRem - cnt)
    let mut firstPkt : Option ByteArray := none
    for i in [:cnt] do
      let (doff0, dataLen, pktId) ← readRxCmplAggrItem (cplPa + i.toUInt64 * 8)
      if pktId >= prof.rxPktIdBase && pktId < prof.rxPktIdBase + prof.rxPoolCount then
        let slot := pktId - prof.rxPktIdBase
        let mut dataOff := doff0.toUInt16
        if dataOff == 0 then dataOff := w.dmaRxOffset.toUInt16
        if firstPkt.isNone && dataLen > 0 && dataOff.toNat + dataLen.toNat <= 2048 then
          let bufPa := prof.rxPoolPa + slot.toUInt64 * 2048
          let flushLen := ((dataOff.toUInt64 + dataLen.toUInt64 + 63) &&& (~~~(63 : UInt64)))
          Hal.dcacheCivac bufPa (if flushLen <= 2048 then flushLen else 2048)
          let take := if dataLen.toNat <= l2MaxFrame then dataLen else l2MaxFrame.toUInt16
          firstPkt := some (← Hal.readBytes (bufPa + dataOff.toUInt64) take.toUInt32)
        postOneRxNoBell wRef slot
    if (← rxRepostPendingRef.get) >= 16 || nr == widx then flushRxIndices wRef
    match firstPkt with
    | some bytes => return some bytes
    | none => return ← pollRxEthLoop wRef (fuel - 1)

  let mt ← Hal.rd8 cplPa
  if mt == msgTypeRxCmplAggr && (← rxAggrCplEnRef.get) then
    -- Head `host_rxbuf_cmpl_aggr_t`: 4B cmn_aggr + 4B compl_aggr + 2 x 8B items (+ext slots if >2)
    let totalCnt := (← Hal.rd8 (cplPa + 1)).toNat
    let headCnt := if totalCnt < 2 then totalCnt else 2
    if totalCnt > 2 then rxAggrRemRef.set (totalCnt - 2)
    let mut firstPkt : Option ByteArray := none
    for i in [:headCnt] do
      let (doff0, dataLen, pktId) ← readRxCmplAggrItem (cplPa + 8 + i.toUInt64 * 8)
      if pktId >= prof.rxPktIdBase && pktId < prof.rxPktIdBase + prof.rxPoolCount then
        let slot := pktId - prof.rxPktIdBase
        let mut dataOff := doff0.toUInt16
        if dataOff == 0 then dataOff := w.dmaRxOffset.toUInt16
        if firstPkt.isNone && dataLen > 0 && dataOff.toNat + dataLen.toNat <= 2048 then
          let bufPa := prof.rxPoolPa + slot.toUInt64 * 2048
          let flushLen := ((dataOff.toUInt64 + dataLen.toUInt64 + 63) &&& (~~~(63 : UInt64)))
          Hal.dcacheCivac bufPa (if flushLen <= 2048 then flushLen else 2048)
          let take := if dataLen.toNat <= l2MaxFrame then dataLen else l2MaxFrame.toUInt16
          firstPkt := some (← Hal.readBytes (bufPa + dataOff.toUInt64) take.toUInt32)
        postOneRxNoBell wRef slot
    if (← rxRepostPendingRef.get) >= 16 || nr == widx then flushRxIndices wRef
    match firstPkt with
    | some bytes => return some bytes
    | none => return ← pollRxEthLoop wRef (fuel - 1)

  let pktId ← Hal.rd32LeMem (cplPa + 4)
  let hasSlot := pktId >= prof.rxPktIdBase && pktId < prof.rxPktIdBase + prof.rxPoolCount
  let slot := if hasSlot then pktId - prof.rxPktIdBase else 0
  if mt != msgTypeRxCmpl || !hasSlot then
    if hasSlot then postOneRxNoBell wRef slot
    if (← rxRepostPendingRef.get) >= 16 then flushRxIndices wRef
    return ← pollRxEthLoop wRef (fuel - 1)
  let dataLen ← Hal.rd16LeMem (cplPa + 0x0E)
  let mut dataOff ← Hal.rd16LeMem (cplPa + 0x10)
  if dataOff == 0 then dataOff := w.dmaRxOffset.toUInt16
  let out ←
    if dataLen > 0 && dataOff.toNat + dataLen.toNat <= 2048 then
      let bufPa := prof.rxPoolPa + slot.toUInt64 * 2048
      let flushLen := ((dataOff.toUInt64 + dataLen.toUInt64 + 63) &&& (~~~(63 : UInt64)))
      Hal.dcacheCivac bufPa (if flushLen <= 2048 then flushLen else 2048)
      let take := if dataLen.toNat <= l2MaxFrame then dataLen else l2MaxFrame.toUInt16
      let bytes ← Hal.readBytes (bufPa + dataOff.toUInt64) take.toUInt32
      pure (some bytes)
    else
      pure none
  postOneRxNoBell wRef slot
  if (← rxRepostPendingRef.get) >= 16 || nr == widx then
    flushRxIndices wRef
  match out with
  | some bytes => return some bytes
  | none => pollRxEthLoop wRef (fuel - 1)

def pollRxEth (wRef : IO.Ref WdevState) : BaseIO (Option ByteArray) :=
  pollRxEthLoop wRef 16

def postRxPool (wRef : IO.Ref WdevState) (count : UInt32) : BaseIO Unit := do
  let prof ← activeProfileRef.get
  let n := if count <= prof.rxPoolCount then count.toNat else prof.rxPoolCount.toNat
  for i in [:n] do
    postOneRxNoBell wRef i.toUInt32
  flushRxIndices wRef

-- ============================================================================
-- Shared EL1 L2 Ring Push/Pop (`ln_spsc_l2_rx` / `ln_spsc_l2_tx`)
-- ============================================================================

private def l2PopTx (sharedBase : UInt64) : BaseIO (Option ByteArray) := do
  if sharedBase == 0 then return none
  let r := sharedBase + l2TxOff
  let t ← Hal.rd32 (r + 64)
  Hal.dmb
  let h ← Hal.rd32 r
  if h == t then return none
  let idx := (t % l2Slots).toUInt64
  let slotPa := r + 2048 + idx * 2048
  let len ← Hal.rd16 slotPa
  let take := if len.toNat <= l2MaxFrame then len else l2MaxFrame.toUInt16
  let bytes ← Hal.readBytes (slotPa + 64) take.toUInt32
  Hal.dmb
  Hal.wr32 (r + 64) (t + 1)
  Hal.dmb
  return some bytes

private def l2PushRx (sharedBase : UInt64) (frame : @& ByteArray) : BaseIO Unit := do
  if sharedBase == 0 || frame.size == 0 || frame.size > l2MaxFrame then return ()
  let r := sharedBase + l2RxOff
  let h ← Hal.rd32 r
  Hal.dmb
  let t ← Hal.rd32 (r + 64)
  if (h - t) >= l2Slots then
    let drops ← Hal.rd32 (r + 132)
    Hal.wr32 (r + 132) (drops + 1)
    return ()
  let idx := (h % l2Slots).toUInt64
  let slotPa := r + 2048 + idx * 2048
  Hal.wr16 slotPa frame.size.toUInt16
  Hal.wr16 (slotPa + 2) 0
  Hal.writeBytes (slotPa + 64) frame 0 frame.size.toUInt32
  Hal.dmb
  Hal.wr32 r (h + 1)
  Hal.dmb

-- ============================================================================
-- LAN ARP Auto-Responder + Authenticated SDV1 Protocol Dispatch
-- ============================================================================

def maybeReplyArp (wRef : IO.Ref WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  if eth.size < 42 then return ()
  let ethHdr : SiloPlatform.EthHdr := ⟨
    SiloPlatform.read16Be eth 0, SiloPlatform.read32Be eth 2,
    SiloPlatform.read16Be eth 6, SiloPlatform.read32Be eth 8,
    SiloPlatform.read16Be eth 12
  ⟩
  if !SiloPlatform.ethHdrSrcMatch ethHdr 0x0806 then return ()
  let w ← wRef.get
  wRef.set { w with arpRx := w.arpRx + 1 }
  let arpHdr : SiloPlatform.ArpHdr := ⟨
    SiloPlatform.read16Be eth 20, SiloPlatform.read16Be eth 22, SiloPlatform.read32Be eth 24,
    SiloPlatform.read32Be eth 28, SiloPlatform.read32Be eth 38
  ⟩
  if !SiloPlatform.arpMatchesTarget arpHdr w.dhcpIp then return ()
  let rep := ByteArray.emptyWithCapacity 42
  let rep := SiloPlatform.pushBe16 rep arpHdr.shaHi
  let rep := SiloPlatform.pushBe32 rep arpHdr.shaLo
  let rep := SiloPlatform.pushBe16 rep w.myMacHi.toUInt16
  let rep := SiloPlatform.pushBe32 rep w.myMacLo
  let rep := SiloPlatform.pushBe16 rep 0x0806
  let rep := SiloPlatform.pushBe16 rep 1
  let rep := SiloPlatform.pushBe16 rep 0x0800
  let rep := (rep.push 6).push 4
  let rep := SiloPlatform.pushBe16 rep 2
  let rep := SiloPlatform.pushBe16 rep w.myMacHi.toUInt16
  let rep := SiloPlatform.pushBe32 rep w.myMacLo
  let rep := SiloPlatform.pushBe32 rep w.dhcpIp
  let rep := SiloPlatform.pushBe16 rep arpHdr.shaHi
  let rep := SiloPlatform.pushBe32 rep arpHdr.shaLo
  let rep := SiloPlatform.pushBe32 rep arpHdr.spa
  if ← txEthFrame wRef rep then
    let w2 ← wRef.get
    wRef.set { w2 with arpTx := w2.arpTx + 1 }

/-- Zero-allocation batched RX drain for UDP throughput benchmarking (`NET_BENCH` mode 2).
    Inspects Ethernet/IPv4/UDP headers directly in DMA memory (flushing only the header cache lines),
    handles ARP replies cleanly, reposts all drained RX slots, and rings ONE PCIe doorbell per batch. -/
def pollRxUdpBenchBatch (wRef : IO.Ref WdevState) (targetPort : UInt16) (maxBatch : Nat := 64) :
    BaseIO (UInt64 × UInt64) := do
  let prof ← activeProfileRef.get
  let cmplMask : UInt64 := (prof.rxCmplItems - 1).toUInt64
  let cmplMask16 : UInt16 := (prof.rxCmplItems - 1).toUInt16
  let aggrCplEn ← rxAggrCplEnRef.get
  let w0 ← wRef.get
  let mut widx ← cachedRxWidxRef.get
  if widx.toUInt32 >= prof.rxCmplItems || widx == w0.d2hRxRidx then
    widx ← readD2hWidx w0 2
    cachedRxWidxRef.set widx
    if widx.toUInt32 >= prof.rxCmplItems || widx == w0.d2hRxRidx then
      flushRxIndices wRef
      return (0, 0)
  let itemSz : UInt64 := if w0.rev7 then 40 else 32
  let mut ridx := w0.d2hRxRidx
  let mut aggrRem ← rxAggrRemRef.get
  let mut pkts : UInt64 := 0
  let mut bytes : UInt64 := 0
  let mut handled : Nat := 0
  let mut lastArp : Option ByteArray := none
  let handleItem (itemSlot itemLen : UInt32) (itemOff0 : UInt16) : BaseIO (UInt64 × UInt64 × Option ByteArray) := do
    let mut pAdd : UInt64 := 0
    let mut bAdd : UInt64 := 0
    let mut arpOpt : Option ByteArray := none
    let mut dataOff := itemOff0
    if dataOff == 0 then dataOff := w0.dmaRxOffset.toUInt16
    if itemLen >= 42 && dataOff.toNat + itemLen.toNat <= 2048 then
      let bufPa := prof.rxPoolPa + itemSlot.toUInt64 * 2048
      let hdrPa := bufPa + dataOff.toUInt64
      let hdrEnd := ((dataOff.toUInt64 + 64 + 63) &&& (~~~(63 : UInt64)))
      Hal.dcacheCivac bufPa (if hdrEnd <= 2048 then hdrEnd else 2048)
      let etHi ← Hal.rd8 (hdrPa + 12)
      let etLo ← Hal.rd8 (hdrPa + 13)
      let et : UInt16 := (etHi.toUInt16 <<< 8) ||| etLo.toUInt16
      if et == 0x0800 then
        let proto ← Hal.rd8 (hdrPa + 23)
        if proto == 17 then
          let ihl := ((← Hal.rd8 (hdrPa + 14)) &&& 0x0F).toUInt64 * 4
          if ihl >= 20 && 14 + ihl + 8 <= itemLen.toUInt64 then
            let uPa := hdrPa + 14 + ihl
            let dpHi ← Hal.rd8 (uPa + 2)
            let dpLo ← Hal.rd8 (uPa + 3)
            let dp : UInt16 := (dpHi.toUInt16 <<< 8) ||| dpLo.toUInt16
            if dp == targetPort then
              let ulHi ← Hal.rd8 (uPa + 4)
              let ulLo ← Hal.rd8 (uPa + 5)
              let uLen : UInt64 := ((ulHi.toUInt64 <<< 8) ||| ulLo.toUInt64)
              if uLen >= 8 then
                pAdd := 1
                bAdd := uLen - 8
      else if et == 0x0806 then
        let arpBytes ← Hal.readBytes hdrPa (if itemLen <= 64 then itemLen else 64)
        arpOpt := some arpBytes
    return (pAdd, bAdd, arpOpt)
  wRef.set w0
  while handled < maxBatch && ridx != widx do
    let cplPa := prof.rxCmplRingPa + (ridx.toUInt64 &&& cmplMask) * itemSz
    Hal.dcacheCivac cplPa 64
    ridx := (ridx + 1) &&& cmplMask16
    handled := handled + 1
    if aggrRem > 0 then
      -- Continuation `host_rxbuf_cmpl_aggr_ext_t` (up to 5 items per 40 B slot)
      let cnt := if aggrRem < 5 then aggrRem else 5
      aggrRem := aggrRem - cnt
      for i in [:cnt] do
        let (doff0, dataLen, pktId) ← readRxCmplAggrItem (cplPa + i.toUInt64 * 8)
        if pktId >= prof.rxPktIdBase && pktId < prof.rxPktIdBase + prof.rxPoolCount then
          let slot := pktId - prof.rxPktIdBase
          let (pAdd, bAdd, arpOpt) ← handleItem slot dataLen.toUInt32 doff0.toUInt16
          pkts := pkts + pAdd
          bytes := bytes + bAdd
          if arpOpt.isSome then lastArp := arpOpt
          postOneRxNoBell wRef slot
    else
      let mt ← Hal.rd8 cplPa
      if mt == msgTypeRxCmplAggr && aggrCplEn then
        let totalCnt := (← Hal.rd8 (cplPa + 1)).toNat
        let headCnt := if totalCnt < 2 then totalCnt else 2
        if totalCnt > 2 then aggrRem := totalCnt - 2
        for i in [:headCnt] do
          let (doff0, dataLen, pktId) ← readRxCmplAggrItem (cplPa + 8 + i.toUInt64 * 8)
          if pktId >= prof.rxPktIdBase && pktId < prof.rxPktIdBase + prof.rxPoolCount then
            let slot := pktId - prof.rxPktIdBase
            let (pAdd, bAdd, arpOpt) ← handleItem slot dataLen.toUInt32 doff0.toUInt16
            pkts := pkts + pAdd
            bytes := bytes + bAdd
            if arpOpt.isSome then lastArp := arpOpt
            postOneRxNoBell wRef slot
      else
        let pktId ← Hal.rd32LeMem (cplPa + 4)
        if pktId >= prof.rxPktIdBase && pktId < prof.rxPktIdBase + prof.rxPoolCount then
          let slot := pktId - prof.rxPktIdBase
          if mt == msgTypeRxCmpl then
            let dataLen ← Hal.rd16LeMem (cplPa + 0x0E)
            let dataOff ← Hal.rd16LeMem (cplPa + 0x10)
            let (pAdd, bAdd, arpOpt) ← handleItem slot dataLen.toUInt32 dataOff
            pkts := pkts + pAdd
            bytes := bytes + bAdd
            if arpOpt.isSome then lastArp := arpOpt
          postOneRxNoBell wRef slot
  rxAggrRemRef.set aggrRem
  if handled > 0 then
    let w1 ← wRef.get
    wRef.set { w1 with d2hRxRidx := ridx }
    flushRxIndices wRef
    if let some af := lastArp then
      maybeReplyArp wRef af
  return (pkts, bytes)

def sendGratuitousArp (wRef : IO.Ref WdevState) : BaseIO Unit := do
  let w ← wRef.get
  if !w.booted || w.dhcpIp == 0 then return ()
  let rep := ByteArray.emptyWithCapacity 42
  let rep := SiloPlatform.pushBe16 rep 0xFFFF
  let rep := SiloPlatform.pushBe32 rep 0xFFFFFFFF
  let rep := SiloPlatform.pushBe16 rep w.myMacHi.toUInt16
  let rep := SiloPlatform.pushBe32 rep w.myMacLo
  let rep := SiloPlatform.pushBe16 rep 0x0806
  let rep := SiloPlatform.pushBe16 rep 1
  let rep := SiloPlatform.pushBe16 rep 0x0800
  let rep := (rep.push 6).push 4
  let rep := SiloPlatform.pushBe16 rep 1
  let rep := SiloPlatform.pushBe16 rep w.myMacHi.toUInt16
  let rep := SiloPlatform.pushBe32 rep w.myMacLo
  let rep := SiloPlatform.pushBe32 rep w.dhcpIp
  let rep := SiloPlatform.pushBe16 rep 0
  let rep := SiloPlatform.pushBe32 rep 0
  let rep := SiloPlatform.pushBe32 rep w.dhcpIp
  if ← txEthFrame wRef rep then
    let w2 ← wRef.get
    wRef.set { w2 with arpTx := w2.arpTx + 1 }

def diagStatus (wRef : IO.Ref WdevState) : BaseIO String := do
  let w ← wRef.get
  let r4w ← if w.booted then readD2hWidx w 2 else pure 0
  let r3w ← if w.booted then readD2hWidx w 1 else pure 0
  let ipStr :=
    if w.dhcpIp == 0 then "0.0.0.0"
    else
      Nat.repr ((w.dhcpIp >>> 24) &&& 0xFF).toNat ++ "." ++
      Nat.repr ((w.dhcpIp >>> 16) &&& 0xFF).toNat ++ "." ++
      Nat.repr ((w.dhcpIp >>> 8) &&& 0xFF).toNat ++ "." ++
      Nat.repr (w.dhcpIp &&& 0xFF).toNat
  return "WIFI DIAG: act=" ++ (if w.active then "1" else "0") ++
    " boot=" ++ (if w.booted then "1" else "0") ++
    " IP=" ++ ipStr ++
    " key=" ++ (if w.devKey != 0 then "1" else "0") ++
    " r4r=" ++ Nat.repr w.d2hRxRidx.toNat ++ " r4w=" ++ Nat.repr r4w.toNat ++
    " r3r=" ++ Nat.repr w.d2hTxRidx.toNat ++ " r3w=" ++ Nat.repr r3w.toNat ++
    " flw=" ++ Nat.repr w.flowWidx0.toNat ++
    " rx=" ++ Nat.repr w.rxFrames.toNat ++
    " arp=" ++ Nat.repr w.arpRx.toNat ++ "/" ++ Nat.repr w.arpTx.toNat ++
    " sdv=" ++ Nat.repr w.sdvRx.toNat ++ "/" ++ Nat.repr w.sdvAuthOk.toNat ++ "/" ++ Nat.repr w.sdvTx.toNat ++
    " etype=" ++ Console.hex64Str w.lastEtype.toUInt64 ++ "\n"

private def sendSdv1Reply (wRef : IO.Ref WdevState)
    (peerIp : UInt32) (peerPort : UInt16) (pmhi pmlo : UInt32)
    (cmd flags : UInt8) (seq arg0 arg1 : UInt32) (pay : @& ByteArray) : BaseIO Unit := do
  let w ← wRef.get
  if w.dhcpIp == 0 || peerIp == 0 || pay.size > 1024 then return ()
  let (dhi, dlo) :=
    if (pmhi ||| pmlo) == 0 then (w.gwMacHi, w.gwMacLo) else (pmhi, pmlo)
  if (dhi ||| dlo) == 0 then return ()

  let h20 := mkSdv1Hdr20 cmd flags pay.size.toUInt16 seq arg0 arg1
  let ph := Hal.fnv1a64Bytes pay pay.size
  let auth64 := Vault.signSdv1 w.devKey h20 ph

  let udpLen : UInt16 := (8 + 28 + pay.size).toUInt16
  let ipLen : UInt16 := 20 + udpLen
  let mut eth := ByteArray.emptyWithCapacity (14 + ipLen.toNat)
  eth := (eth.push ((dhi >>> 8) &&& 0xFF).toUInt8).push (dhi &&& 0xFF).toUInt8
  eth := SiloPlatform.pushBe32 eth dlo
  eth := (eth.push ((w.myMacHi >>> 8) &&& 0xFF).toUInt8).push (w.myMacHi &&& 0xFF).toUInt8
  eth := SiloPlatform.pushBe32 eth w.myMacLo
  eth := SiloPlatform.pushBe16 eth 0x0800

  let ipStart := eth.size
  eth := (eth.push 0x45).push 0x00
  eth := SiloPlatform.pushBe16 eth ipLen
  eth := SiloPlatform.pushBe16 eth (seq &&& 0xFFFF).toUInt16
  eth := SiloPlatform.pushBe16 eth 0x4000
  eth := (eth.push 64).push 17
  eth := SiloPlatform.pushBe16 eth 0
  eth := SiloPlatform.pushBe32 eth w.dhcpIp
  eth := SiloPlatform.pushBe32 eth peerIp
  let mut csum : UInt32 := 0
  for i in [:10] do
    csum := csum + (SiloPlatform.read16Be eth (ipStart + i * 2)).toUInt32
  for _ in [:4] do
    let hi := csum >>> 16
    if hi == 0 then break
    csum := (csum &&& 0xFFFF) + hi
  let ipCsum := ~~~csum.toUInt16
  eth := (eth.set! (ipStart + 10) (ipCsum >>> 8).toUInt8).set! (ipStart + 11) ipCsum.toUInt8

  eth := SiloPlatform.pushBe16 eth sdv1Port
  eth := SiloPlatform.pushBe16 eth peerPort
  eth := SiloPlatform.pushBe16 eth udpLen
  eth := SiloPlatform.pushBe16 eth 0
  for i in [:20] do eth := eth.push (h20.get! i)
  eth := SiloPlatform.pushLe64 eth auth64
  for i in [:pay.size] do eth := eth.push (pay.get! i)
  if ← txEthFrame wRef eth then
    let w2 ← wRef.get
    wRef.set { w2 with sdvTx := w2.sdvTx + 1 }

private partial def readOtaSyncMaskLoop (baseChunk numChunks j cnt lo hi : UInt32) : BaseIO UInt64 := do
  if j >= cnt then
    return (hi.toUInt64 <<< 32) ||| lo.toUInt64
  let ci := baseChunk + j
  if ci < numChunks then
    let b ← Hal.rd8 (otaBitmapPa + (ci >>> 3).toUInt64)
    let bit : UInt8 := (1 : UInt8) <<< (ci &&& 7).toUInt8
    if (b &&& bit) != 0 then
      if j < 32 then
        readOtaSyncMaskLoop baseChunk numChunks (j + 1) cnt (lo ||| ((1 : UInt32) <<< j)) hi
      else
        readOtaSyncMaskLoop baseChunk numChunks (j + 1) cnt lo (hi ||| ((1 : UInt32) <<< (j - 32)))
    else
      readOtaSyncMaskLoop baseChunk numChunks (j + 1) cnt lo hi
  else
    readOtaSyncMaskLoop baseChunk numChunks (j + 1) cnt lo hi

private partial def countMissingOtaChunksLoop (idx total missing firstMiss : UInt32) : BaseIO UInt64 := do
  if idx >= total then
    return (missing.toUInt64 <<< 32) ||| firstMiss.toUInt64
  let b ← Hal.rd8 (otaBitmapPa + (idx >>> 3).toUInt64)
  let bit : UInt8 := (1 : UInt8) <<< (idx &&& 7).toUInt8
  if (b &&& bit) == 0 then
    let fm := if missing == 0 then idx else firstMiss
    countMissingOtaChunksLoop (idx + 1) total (missing + 1) fm
  else
    countMissingOtaChunksLoop (idx + 1) total missing firstMiss

def tryHandleSdv1 (wRef : IO.Ref WdevState) (stRef : IO.Ref Stage2.TrapState) (eth : @& ByteArray) : BaseIO Bool := do
  let w ← wRef.get
  if w.devKey == 0 || eth.size < 70 then return false
  let ethHdr : SiloPlatform.EthHdr := ⟨
    SiloPlatform.read16Be eth 0, SiloPlatform.read32Be eth 2,
    SiloPlatform.read16Be eth 6, SiloPlatform.read32Be eth 8,
    SiloPlatform.read16Be eth 12
  ⟩
  if !SiloPlatform.ethHdrSrcMatch ethHdr 0x0800 then return false
  let ihl := ((eth.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || 14 + ihl + 36 > eth.size then return false
  let udpOff := 14 + ihl
  let ipHdr : SiloPlatform.Ipv4Hdr := ⟨
    SiloPlatform.read32Be eth 26, SiloPlatform.read32Be eth 30,
    eth.get! 23, ihl.toUInt16, SiloPlatform.read16Be eth 16
  ⟩
  let udpHdr : SiloPlatform.UdpHdr := ⟨
    SiloPlatform.read16Be eth udpOff,
    SiloPlatform.read16Be eth (udpOff + 2),
    SiloPlatform.read16Be eth (udpOff + 4)
  ⟩
  if !SiloPlatform.ipv4IsUdpFor ipHdr udpHdr sdv1Port then return false
  wRef.set { w with sdvRx := w.sdvRx + 1 }
  let ulen := udpHdr.len.toNat
  if ulen < 36 || 14 + ihl + ulen > eth.size then return false

  let sdOff := udpOff + 8
  let magic := SiloPlatform.read32Le eth sdOff
  let hdr : Sdv1Hdr := ⟨
    eth.get! (sdOff + 4),
    eth.get! (sdOff + 5),
    SiloPlatform.read16Le eth (sdOff + 6),
    SiloPlatform.read32Le eth (sdOff + 8),
    SiloPlatform.read32Le eth (sdOff + 12),
    SiloPlatform.read32Le eth (sdOff + 16)
  ⟩
  let gotAuth := SiloPlatform.read64Le eth (sdOff + 20)
  if magic != sdv1Magic || hdr.flags != 0 || hdr.payLen.toNat > 1408 || ulen != 8 + 28 + hdr.payLen.toNat then
    return false

  let mut h20 := ByteArray.emptyWithCapacity 20
  for i in [:20] do h20 := h20.push (eth.get! (sdOff + i))
  let mut pay := ByteArray.emptyWithCapacity hdr.payLen.toNat
  for i in [:hdr.payLen.toNat] do pay := pay.push (eth.get! (sdOff + 28 + i))
  let ph := Hal.fnv1a64Bytes pay pay.size
  if !Vault.verifySdv1 w.devKey h20 ph gotAuth then return false
  let wAuth ← wRef.get
  wRef.set { wAuth with sdvAuthOk := wAuth.sdvAuthOk + 1 }

  let peerIp := ipHdr.srcIp
  let pmhi := ethHdr.srcHi.toUInt32
  let pmlo := ethHdr.srcLo
  let sport := udpHdr.srcPort
  let st ← stRef.get

  if hdr.cmd == 0x01 then
    let blen ← Console.bootLogLen st.scratchBase
    let board := if w.isStallion then "stallion" else "komodo"
    let msg := "OK board=" ++ board ++ " kexec=" ++ Nat.repr w.kexecCount.toNat ++
      " faults=" ++ Nat.repr st.faultTotal.toNat ++
      " el1=0 nodes=0 fb=0x0000000000000000 loglen=" ++ Nat.repr blen.toNat ++ " key=1\n"
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq w.kexecCount blen msg.toUTF8
    return true

  if hdr.cmd == 0x02 then
    let tot ← Console.bootLogLen st.scratchBase
    let off := if hdr.arg0 < tot then hdr.arg0 else tot
    let mut n := tot - off
    if hdr.arg1 < n then n := hdr.arg1
    if n > 1024 then n := 1024
    let bytes ← Hal.readBytes (st.scratchBase + Console.bootLogOff + off.toUInt64) n
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq tot n bytes
    return true

  if hdr.cmd == 0x03 then
    let msg := "FAULTS total=" ++ Nat.repr st.faultTotal.toNat ++
      " guard=0 lastSubsys=CORE lastOp=0 s2mpuHsi1Flt=0x0000000000000000\n"
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq st.faultTotal.toUInt32 0 msg.toUTF8
    return true

  if hdr.cmd == 0x10 then
    let maxSz := if hdr.arg0 == 0 then kexecEl1Max.toUInt32 else kexecKernelMax.toUInt32
    if (hdr.arg0 != 0 && hdr.arg0 != 1) || hdr.arg1 < 64 || hdr.arg1 > maxSz || hdr.payLen != 8 then
      sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.arg0 hdr.arg1 "ERR STAGE_BEGIN bad args\n".toUTF8
      return true
    let expH := SiloPlatform.read64Le pay 0
    let w1 :=
      if hdr.arg0 == 0 then { w with stageActive := true, stageTarget := hdr.arg0, stageTotLen := hdr.arg1, stageMaxOff := 0, stageExpHash := expH, el1Ready := false, el1Len := 0, el1Hash := 0 }
      else { w with stageActive := true, stageTarget := hdr.arg0, stageTotLen := hdr.arg1, stageMaxOff := 0, stageExpHash := expH, kernReady := false, kernLen := 0, kernHash := 0 }
    wRef.set w1
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq hdr.arg0 hdr.arg1 "OK STAGE_BEGIN\n".toUTF8
    return true

  if hdr.cmd == 0x11 then
    if !w.stageActive || w.stageTarget != hdr.arg0 || hdr.arg1 > w.stageTotLen || hdr.payLen.toUInt32 > w.stageTotLen - hdr.arg1 then
      sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.arg0 hdr.arg1 "ERR STAGE_CHUNK bounds\n".toUTF8
      return true
    let basePa := if hdr.arg0 == 0 then kexecEl1Pa else kexecKernelPa
    Hal.writeBytes (basePa + hdr.arg1.toUInt64) pay 0 hdr.payLen.toUInt32
    let endOff := hdr.arg1 + hdr.payLen.toUInt32
    let mut w1 := { w with stageMaxOff := if endOff > w.stageMaxOff then endOff else w.stageMaxOff }
    if endOff == w.stageTotLen then
      let gotH ← Hal.fnv1a64Mem basePa w.stageTotLen.toNat
      if gotH == w.stageExpHash then
        w1 :=
          if hdr.arg0 == 0 then { w1 with el1Ready := true, el1Len := w.stageTotLen, el1Hash := gotH }
          else { w1 with kernReady := true, kernLen := w.stageTotLen, kernHash := gotH }
    wRef.set w1
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq hdr.arg1 hdr.payLen.toUInt32 "OK".toUTF8
    return true

  if hdr.cmd == 0x12 || hdr.cmd == 0x13 || hdr.cmd == 0x17 then
    wRef.set { wAuth with pendActive := true, pendCmd := hdr.cmd, pendSeq := hdr.seq, pendArg0 := hdr.arg0, pendArg1 := hdr.arg1, pendPeerIp := peerIp, pendPort := sport, pendMacHi := pmhi, pendMacLo := pmlo }
    return true

  if hdr.cmd == 0x14 then -- OTA_BEGIN: arg0=(chunkSz<<16)|0 (chunkSz 0=>1024, or 512..1408), arg1=totalBytes, pay=32B SHA-256
    let target := hdr.arg0 &&& 0xFFFF
    let reqChunk := hdr.arg0 >>> 16
    let chunkSz : UInt32 := if reqChunk == 0 then 1024 else reqChunk
    let chunkOk := chunkSz >= 512 && chunkSz <= 1408 && (chunkSz &&& 3) == 0
    if st.isQemuVirt || target != 0 || !chunkOk || hdr.arg1 < 8192 || hdr.arg1.toUInt64 > otaStageMax || hdr.payLen != 32 then
      sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.arg0 hdr.arg1 "ERR OTA_BEGIN bad args\n".toUTF8
      return true
    let nChunks : UInt32 := (hdr.arg1 + chunkSz - 1) / chunkSz
    if nChunks == 0 || nChunks > 65536 then
      sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.arg0 hdr.arg1 "ERR OTA_BEGIN chunks\n".toUTF8
      return true
    Hal.memzero otaBitmapPa otaBitmapBytes
    otaStageActiveRef.set true
    otaLastPktMsRef.set (← Hal.timeMs)
    otaExpSha256Ref.set pay
    wRef.set { wAuth with
      otaActive    := true
      otaTotLen    := hdr.arg1
      otaNumChunks := nChunks
      otaChunkSize := chunkSz
    }
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq hdr.arg1 nChunks "OK OTA_BEGIN\n".toUTF8
    return true

  if hdr.cmd == 0x15 then -- OTA_CHUNK (windowed, no per-packet reply): arg0=chunkIdx, arg1=byteOff
    if !wAuth.otaActive || st.isQemuVirt then return true
    let cIdx := hdr.arg0
    let off  := hdr.arg1
    let cSz  := if wAuth.otaChunkSize == 0 then 1024 else wAuth.otaChunkSize
    if cIdx >= wAuth.otaNumChunks || off != cIdx * cSz || hdr.payLen == 0 ||
       hdr.payLen.toUInt32 > cSz || off > wAuth.otaTotLen || hdr.payLen.toUInt32 > wAuth.otaTotLen - off then
      return true
    Hal.writeBytes (otaStagePa + off.toUInt64) pay 0 hdr.payLen.toUInt32
    let bPa := otaBitmapPa + (cIdx >>> 3).toUInt64
    let cur ← Hal.rd8 bPa
    let bit : UInt8 := (1 : UInt8) <<< (cIdx &&& 7).toUInt8
    Hal.wr8 bPa (cur ||| bit)
    return true

  if hdr.cmd == 0x16 then -- OTA_SYNC: arg0=baseChunk, arg1=count (1..64) -> returns 64-bit received mask in (rarg0, rarg1)
    if !wAuth.otaActive || st.isQemuVirt || hdr.arg1 == 0 || hdr.arg1 > 64 then
      sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.arg0 hdr.arg1 "ERR OTA_SYNC\n".toUTF8
      return true
    otaLastPktMsRef.set (← Hal.timeMs)
    let mask64 ← readOtaSyncMaskLoop hdr.arg0 wAuth.otaNumChunks 0 hdr.arg1 0 0
    let lo : UInt32 := (mask64 &&& 0xFFFFFFFF).toUInt32
    let hi : UInt32 := (mask64 >>> 32).toUInt32
    sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 1 hdr.seq lo hi "OK".toUTF8
    return true

  if hdr.cmd == 0x18 then -- CONSOLE_CMD: payload = console bytes (1..128 B)
    if pay.size == 0 || pay.size > 128 then
      sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.arg0 hdr.arg1 "ERR console len\n".toUTF8
      return true
    consoleCmdPayRef.set pay
    wRef.set { wAuth with
      pendActive := true
      pendCmd := 0x18
      pendSeq := hdr.seq
      pendArg0 := hdr.arg0
      pendArg1 := hdr.arg1
      pendPeerIp := peerIp
      pendPort := sport
      pendMacHi := pmhi
      pendMacLo := pmlo
    }
    return true

  sendSdv1Reply wRef peerIp sport pmhi pmlo hdr.cmd 2 hdr.seq hdr.cmd.toUInt32 0 "ERR unsupported cmd\n".toUTF8
  return true

def pumpL2Once (wRef : IO.Ref WdevState) (stRef : IO.Ref Stage2.TrapState) (pumpRx : Bool) : BaseIO Unit := do
  let w ← wRef.get
  if !w.active || !w.booted then return ()
  let st ← stRef.get
  if st.isQemuVirt || st.sharedBase == 0 then return ()
  -- Batch up to 48 TX frames (TXP_FLUSH_MAX_ITEMS_FLUSH_CNT) with a single PCIe doorbell flush
  let mut sent : Nat := 0
  for _ in [:txFlushBatchMax] do
    match ← l2PopTx st.sharedBase with
    | none => break
    | some frame =>
      if ← txEthFrameNoBell wRef frame then
        sent := sent + 1
      else
        break
  if sent > 0 then
    flushTxDoorbell wRef
    let _ ← drainTxCmpl wRef
  if pumpRx then
    for _ in [:16] do
      match ← pollRxEth wRef with
      | none => break
      | some eth =>
        maybeReplyArp wRef eth
        if !(← tryHandleSdv1 wRef stRef eth) then
          if eth.size >= 42 then
            l2PushRx st.sharedBase eth

def pumpKeepAlive (wRef : IO.Ref WdevState) : BaseIO Unit := do
  let w0 ← wRef.get
  if !w0.active || !w0.booted then return ()
  let _ ← drainTxCmpl wRef
  for _ in [:8] do
    match ← pollRxEth wRef with
    | none => break
    | some eth => maybeReplyArp wRef eth

def pollWifiDevOnce (wRef : IO.Ref WdevState) (stRef : IO.Ref Stage2.TrapState)
    (onNonSdv1Eth : ByteArray → BaseIO Unit := fun _ => pure ()) : BaseIO Unit := do
  let w0 ← wRef.get
  if !w0.active || !w0.booted then return ()
  let _ ← drainTxCmpl wRef
  let rxBudget : Nat := if ← otaStageActiveRef.get then 256 else 32
  for _ in [:rxBudget] do
    match ← pollRxEth wRef with
    | none => break
    | some eth =>
      let w1 ← wRef.get
      let et : UInt16 := if eth.size >= 14 then SiloPlatform.read16Be eth 12 else w1.lastEtype
      wRef.set { w1 with rxFrames := w1.rxFrames + 1, lastEtype := et }
      maybeReplyArp wRef eth
      if !(← tryHandleSdv1 wRef stRef eth) then
        onNonSdv1Eth eth
  let w ← wRef.get
  if w.pendActive then
    wRef.set { w with pendActive := false }
    let st ← stRef.get
    if w.pendCmd == 0x12 then
      let imgH ← Hal.fnv1a64Mem kexecEl1Pa w.el1Len.toNat
      let magic ← Hal.rd64LeMem kexecEl1Pa
      let plen ← Hal.rd64LeMem (kexecEl1Pa + 8)
      let ehash ← Hal.rd64LeMem (kexecEl1Pa + 16)
      let manOff := (← Hal.rd32 (kexecEl1Pa + 32)).toUInt64
      let manLen := (← Hal.rd32 (kexecEl1Pa + 36)).toUInt64
      let manBoundsOk := manLen == 0 || (manOff <= plen && manLen >= 32 && manLen <= 16384 && manOff + manLen <= plen)
      let okHdr := w.el1Ready && w.el1Len > 64 && w.el1Len.toUInt64 <= kexecEl1Max &&
        imgH == w.el1Hash && magic == el1FbMagic && plen > 0 && (64 + plen) == w.el1Len.toUInt64 && manBoundsOk
      if !okHdr then
        sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 2 w.pendSeq w.el1Len 0 "EL1 MIRAGE: ERR bad_hdr\n".toUTF8
      else
        let payH ← Hal.fnv1a64Mem (kexecEl1Pa + 64) plen.toNat
        if payH != ehash then
          sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 2 w.pendSeq w.el1Len 0 "EL1 MIRAGE: ERR hash\n".toUTF8
        else
          Hal.memmove st.guestBase (kexecEl1Pa + 64) plen
          Stage2.resetSharedAndSentinel st.sharedBase st.guestBase
          syncCtrlNet st.sharedBase w
          Console.clearEl1Capture st.scratchBase
          Hal.dcacheCivac st.guestBase plen
          let manOk ← (← manifestInstallHookRef.get) st.guestBase manOff manLen
          if !manOk then
            sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 2 w.pendSeq w.el1Len 0 "EL1 MIRAGE: ERR manifest\n".toUTF8
          else
            Hal.icIallu
            let t0 ← Hal.timeMs
            let rc ← Hal.callEl1 st.guestBase (st.guestBase + 0x00300000) 0 st.sharedBase st.guestBase (st.guestBase + Stage2.guestSize)
            let t1 ← Hal.timeMs
            if rc == 0xFFFFFFFFFFFFFFFF then
              sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 2 w.pendSeq w.el1Len 0 "EL1 MIRAGE: ERR trap\n".toUTF8
            else
              let cap ← Console.readEl1Capture st.scratchBase
              let mut reply := ("EL1 MIRAGE: OK payload=" ++ Nat.repr plen.toNat ++
                " rc=" ++ Nat.repr rc.toNat ++ " ms=" ++ Nat.repr (t1 - t0).toNat ++ "\n").toUTF8
              let maxCap := if reply.size < 999 then 999 - reply.size else 0
              let takeCap := if cap.size < maxCap then cap.size else maxCap
              for i in [:takeCap] do reply := reply.push (cap.get! i)
              if reply.size > 0 && reply.get! (reply.size - 1) != 10 then reply := reply.push 10
              sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 1 w.pendSeq w.el1Len 0 reply
    else if w.pendCmd == 0x13 then
      let useEl1 := (w.pendArg0 &&& 1) != 0
      let kh ← Hal.fnv1a64Mem kexecKernelPa w.kernLen.toNat
      let armMagic ← Hal.rd32LeMem (kexecKernelPa + 0x38)
      let okKern := w.kernReady && w.kernLen >= 64 && kh == w.kernHash && armMagic == 0x644D5241 && w.fdtPa != 0 && w.runtimeBase != 0
      let okEl1 ←
        if !useEl1 then pure true
        else do
          let eh ← Hal.fnv1a64Mem kexecEl1Pa w.el1Len.toNat
          pure (w.el1Ready && w.el1Len > 64 && eh == w.el1Hash)
      if !okKern || !okEl1 then
        sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 2 w.pendSeq w.kexecCount 0 "ERR KEXEC validation\n".toUTF8
      else
        let nextK := w.kexecCount + 1
        let msg := "OK KEXEC next=" ++ Nat.repr nextK.toNat ++ "\n"
        sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 1 w.pendSeq nextK w.kernLen msg.toUTF8
        let _ ← drainTxCmpl wRef
        Hal.delayMs 50
        let wFinal ← wRef.get
        saveHandoffForKexec wFinal useEl1
        Hal.dcacheCivac wifiDmaBase 0x00200000
        if useEl1 then Hal.dcacheCivac kexecEl1Pa ((wFinal.el1Len.toUInt64 + 63) &&& (~~~(63 : UInt64)))
        Hal.kexecJump kexecKernelPa wFinal.runtimeBase ((wFinal.kernLen.toUInt64 + 7) &&& (~~~(7 : UInt64))) wFinal.fdtPa 0x00200000
    else if w.pendCmd == 0x17 then
      let expSha ← otaExpSha256Ref.get
      let missRes : UInt64 ←
        if w.otaActive && w.otaNumChunks > 0 && expSha.size == 32 then
          countMissingOtaChunksLoop 0 w.otaNumChunks 0 0
        else
          pure ((1 : UInt64) <<< 32)
      let missing : UInt32 := (missRes >>> 32).toUInt32
      let firstMiss : UInt32 := (missRes &&& 0xFFFFFFFF).toUInt32
      if missing != 0 then
        let msg := "ERR OTA missing_chunks=" ++ Nat.repr missing.toNat ++
          " first=" ++ Nat.repr firstMiss.toNat ++ "\n"
        sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 2 w.pendSeq missing firstMiss msg.toUTF8
      else
        otaStageActiveRef.set false
        wRef.set { w with pendActive := false, otaActive := false }
        let hook ← otaCommitHookRef.get
        let (ok, msg) ← hook otaStagePa w.otaTotLen.toUInt64 expSha
        pumpKeepAlive wRef
        sendGratuitousArp wRef
        Hal.delayMs 20
        let flag : UInt8 := if ok then 1 else 2
        let msgBytes := msg.toUTF8
        sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd flag w.pendSeq w.otaTotLen 0 msgBytes
        let mut drained : UInt32 := 0
        for _ in [:12] do
          Hal.delayMs 15
          drained := drained + (← drainTxCmpl wRef)
          if drained > 0 then break
        if ok then
          for _ in [:2] do
            Hal.delayMs 60
            sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 1 w.pendSeq w.otaTotLen 0 msgBytes
            for _ in [:8] do
              Hal.delayMs 15
              if (← drainTxCmpl wRef) > 0 then break
          Hal.delayMs 120
          let reb ← otaRebootHookRef.get
          reb
    else if w.pendCmd == 0x18 then
      let pay ← consoleCmdPayRef.get
      consoleCmdPayRef.set (ByteArray.emptyWithCapacity 0)
      let hook ← consoleCmdHookRef.get
      let reply ← hook pay
      let rawBytes := reply.toUTF8
      let outBytes :=
        if rawBytes.size <= 1400 then rawBytes
        else Id.run do
          let mut b := ByteArray.emptyWithCapacity 1400
          for i in [:1400] do b := b.push (rawBytes.get! i)
          return b
      sendSdv1Reply wRef w.pendPeerIp w.pendPort w.pendMacHi w.pendMacLo w.pendCmd 1 w.pendSeq outBytes.size.toUInt32 0 outBytes

partial def runWifiDevLoop (wRef : IO.Ref WdevState) (stRef : IO.Ref Stage2.TrapState)
    (tickFn : BaseIO Unit := pure ()) : BaseIO Unit := do
  tickFn
  let w0 ← wRef.get
  if !w0.active || !w0.booted then return ()
  pollWifiDevOnce wRef stRef
  runWifiDevLoop wRef stRef tickFn

end WifiKexec

end SiloEl2
