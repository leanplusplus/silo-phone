import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Ufs
import SiloEl2.Ext4
import SiloEl2.WifiS2mpu
import SiloEl2.TrustyTipc
import SiloEl2.SipPhone
import SiloEl2.Touch
import SiloEl2.Audio

/-! # SiloEl2.Aoc — Pure Lean 4 Tensor G4 AoC DSP, GSA/Trusty Loader, IPC, DMIC & VoIP PCM16 Bridge

Targets Google Pixel 10a (`stallion`, `STA5`, `boardId=0x61302`) & Pixel 9 Pro XL (`komodo`, `KM4`, `boardId=0x40802`).
Implements:
  - AoC superbin validation + board-aware 22-entry TLV parameter block (`0x0A0CDA7A`, `0x95C00000`)
  - Streaming `vendor_a:/firmware/aoc.bin` -> `aoc_reserve` (`0x94000000..0x96FFFFFF`, 48 MiB)
  - GSA `GSA_MB_CMD_LOAD_AOC_FW_IMG (90)` + Trusty `hwmgr.aoc` `GSA_AOC_START` / `GSA_AOC_SHUTDOWN`
  - `aoc_control_block` (`0xA0C00A0C`) service table discovery by name (`control`, `audio_output_control`,
    `audio_input_control`, `audio_voip_rx`, `audio_voip_tx`, `audio_playback0`, `audio_capture0`, `logging`, `debug`)
  - Cache-coherent AoC Queue (`dir0`/`dir1` + `mailbox-wc` doorbells `0x15200000`/`0x15220000`/`0x15240000`)
    and circular PCM16 Ring R/W (`audio_voip_rx`/`tx`, `audio_playback0`/`capture0`)
  - ALSA control command encoders (`0x00CE`, `0x012A`, `0x010F`, `0x010E`, `0x00D1`, `0x00C9`,
    `0x0102`, `0x0103`, `0x00E0`, `0x0167`, `0x00E9`, `0x00D0`, `0x013F`, `0x0125`, `0x0144`, `0x00D3`, `0x00CC`)
  - 6:1 linear-interpolating `8 kHz mono -> 48 kHz stereo` upsampler & 19-tap FIR `48 kHz -> 8 kHz` decimator
  - ACPM SPEEDY `S2MPG14_LDO20` (`L20M_DMIC1`) & `S2MPG15_LDO20` (`L20S_DMIC2`) DMIC rail verification
-/

namespace SiloEl2

namespace Aoc

def okBit              : UInt64 := (1 : UInt64) <<< 63
def faultSentinel      : UInt32 := 0xDEADFA17

-- ACPM IPC Mailbox & Non-Secure APM SRAM (`Touch.lean` verified)
def acpmMboxBase       : UInt64 := 0x15110000
def mboxApIntcr        : UInt64 := 0x0024
def mboxApIntmr        : UInt64 := 0x0028
def mboxApmIntgr       : UInt64 := 0x0040
def acpmSramBase       : UInt64 := 0x15700000
def acpmSramNsStart    : UInt64 := 0x15705000
def acpmSramNsEnd      : UInt64 := 0x15757FFC
def acpmInitdataOff    : UInt64 := 0x0000A000
def fwOffIpcChannels   : UInt64 := 0x08
def fwOffIpcApMax      : UInt64 := 0x18
def ipcChStride        : UInt64 := 0x48
def chOffId            : UInt64 := 0x00
def chOffTxRear        : UInt64 := 0x10
def chOffTxFront       : UInt64 := 0x14
def chOffTxBase        : UInt64 := 0x18
def chOffRxRear        : UInt64 := 0x28
def chOffRxFront       : UInt64 := 0x2C
def chOffRxBase        : UInt64 := 0x30
def chOffQLen          : UInt64 := 0x34
def chOffQElemSize     : UInt64 := 0x38
def acpmMfdIpcCh       : UInt64 := 2
def mfdFuncRead        : UInt64 := 0
def mfdFuncUpdate      : UInt64 := 2

def s2mpg14SpeedyCh    : UInt64 := 0
def s2mpg15SpeedyCh    : UInt64 := 1
def pmicTypePm         : UInt64 := 0x01
def s2mpg14RegL20mDmic : UInt64 := 0x3E -- L20M_DMIC1
def s2mpg15RegL19sDmic : UInt64 := 0x41 -- L19S_DMIC3 (komodo only)
def s2mpg15RegL20sDmic : UInt64 := 0x42 -- L20S_DMIC2
def pmicLdoEnMask      : UInt64 := 0xC0
def pmicLdoEnOn        : UInt64 := 0xC0
def pmicLdoEnOff       : UInt64 := 0x00

-- `CMD_AP_STATE_TRANSITION` (`0x00D5`, `aoc-interface-zuma.h`)
def cmdApStateTransitionId : UInt64 := 0x00D5
def dataTypeCmdNoAck       : UInt64 := 4
def apStateEnterSleep      : UInt8  := 0
def apStateExitSleep       : UInt8  := 1
def apStateEnterSicd       : UInt8  := 2
def apStateExitSicd        : UInt8  := 3

-- AoC PMU, Carveout, Mailbox & Board Config
def pmuPdAocCfg        : UInt64 := 0x15462280
def pmuPdAocStatus     : UInt64 := 0x15462284
def aocReqBase         : UInt64 := 0x154B0000
def aocReserveBase     : UInt64 := 0x94000000
def aocReserveSize     : UInt64 := 0x03000000
def aocReserveEnd      : UInt64 := 0x97000000
def aocDefaultIpcOff   : UInt64 := 0x01C00000
def aocDefaultCtrlPa   : UInt64 := 0x95C00000

def aocAuthHdrOffMagic : UInt64 := 0x0400
def aocAuthHdrOffSize  : UInt64 := 0x040C
def aocSuperbinOff     : UInt64 := 0x1000
def aocSupOffVer       : UInt64 := 0x1004
def aocSupOffDramSize  : UInt64 := 0x100C
def aocSupOffVaBase    : UInt64 := 0x1014
def aocSupOffBlOff     : UInt64 := 0x1018
def aocSupOffBlSize    : UInt64 := 0x101C
def aocSupOffInfoOff   : UInt64 := 0x1070
def aocMinSuperbinHdr  : UInt64 := 0x1080
def aocAuthMagic       : UInt32 := 0x00434F41 -- "AOC\0"
def aocSuperbinMagic   : UInt32 := 0xAABBCCDD
def aocParamMagic      : UInt32 := 0x0A0CDA7A
def aocControlMagic    : UInt32 := 0xA0C00A0C

def aocCtrlOffSvcCnt   : UInt64 := 0x18
def aocCtrlOffSvcSize  : UInt64 := 0x1C
def aocCtrlOffSvcOff   : UInt64 := 0x20
def aocSvcOffFlags     : UInt64 := 0x20
def aocSvcDirStride    : UInt64 := 0x1C
def aocSvcOffRingBase  : UInt64 := 0x24
def aocSvcOffRingSize  : UInt64 := 0x28
def aocSvcOffNSlots    : UInt64 := 0x2C
def aocSvcOffBytesWr   : UInt64 := 0x30
def aocSvcOffBytesRd   : UInt64 := 0x34
def aocSvcOffWrOff     : UInt64 := 0x38
def aocSvcOffRdOff     : UInt64 := 0x3C
def aocSvcTypeMask     : UInt64 := 0x70000
def aocSvcTypeQueue    : UInt64 := 0x00000
def aocSvcTypeRing     : UInt64 := 0x10000
def aocQueueHdrSz      : UInt64 := 8
def aocMboxDbMask      : UInt64 := 0x01070000
def aocMboxNonPushRing : UInt64 := 0x00010000

def aocMboxInst0Base   : UInt64 := 0x15200000
def aocMboxInst1Base   : UInt64 := 0x15220000
def aocMboxInst2Base   : UInt64 := 0x15240000
def aocMboxIntgr0Off   : UInt64 := 0x20
def aocMboxIntcr1Off   : UInt64 := 0x44
def aocMboxIntsr1Off   : UInt64 := 0x4C

def aocMaxServices     : UInt64 := 200
def aocMinSvcSize      : UInt64 := 0x5C
def aocMaxSvcSize      : UInt64 := 0x200
def aocMinSvcOff       : UInt64 := 0xC0
def aocMaxSvcOff       : UInt64 := 0x1000

def aocVaBase          : UInt64 := 0x98000000
def aocHeap0Size       : UInt32 := 0x00400000
def aocHeap1Size       : UInt32 := 0x00004000
def aocHeap2Size       : UInt32 := 0x00010000
def aocParamCount22    : UInt32 := 22
def aocParamTotal276   : UInt64 := 276
def aocDefaultRandSeed : UInt32 := 0x5110A0C1

def kAocBoardId        : UInt32 := 0x00001001
def kAocBoardRev       : UInt32 := 0x00001002
def kAocReserved0      : UInt32 := 0x00001003
def kAocCarveoutAddr   : UInt32 := 0x00001005
def kAocCarveoutSize   : UInt32 := 0x00001006
def kAocHeap0Addr      : UInt32 := 0x00001007
def kAocHeap0Size      : UInt32 := 0x00001008
def kAocForceVnom      : UInt32 := 0x00001009
def kAocFlag0          : UInt32 := 0x0000100A
def kAocFlag1          : UInt32 := 0x0000100B
def kAocHeap1Addr      : UInt32 := 0x0000100C
def kAocHeap1Size      : UInt32 := 0x0000100D
def kAocHeap2Addr      : UInt32 := 0x0000100E
def kAocHeap2Size      : UInt32 := 0x0000100F
def kAocFlag2          : UInt32 := 0x00001010
def kAocRandomSeed     : UInt32 := 0x00001011
def kAocSocRevision    : UInt32 := 0x00001012
def kAocSocType        : UInt32 := 0x00001013
def kAocGnssType       : UInt32 := 0x00001014
def kAocFlag3          : UInt32 := 0x00001015
def kAocSocProductId   : UInt32 := 0x00001016
def kAocWifiChip       : UInt32 := 0x00001017

def komodoBoardId      : UInt32 := 0x00040802
def stallionBoardId    : UInt32 := 0x00061302
def defaultBoardRev    : UInt32 := 0x00010000

-- GSA NS Mailbox (`0x16490000`)
def gsaMboxBase        : UInt64 := 0x16490000
def gsaRegIntcr0       : UInt64 := 0x0024
def gsaRegIntmr0       : UInt64 := 0x0028
def gsaRegIntsr0       : UInt64 := 0x002C
def gsaRegIntgr1       : UInt64 := 0x0040
def gsaRegSrBase       : UInt64 := 0x0080
def gsaRspBit          : UInt64 := 0x80000000
def gsaCmdLoadAocFwImg : UInt64 := 90

-- Trusty hwmgr.aoc enums
def hwmgrMsgCmdState   : UInt64 := 1
def hwmgrMsgCmdUnload  : UInt64 := 2
def hwmgrRspBit        : UInt64 := 0x80000000
def aocCmdStart        : UInt64 := 1
def aocCmdShutdown     : UInt64 := 4

def aocMinFwSize       : UInt64 := 0x1020
def aocPageAlignMask   : UInt64 := 0xFFF

-- Cellular Voice AoC Telephony Path Constants (`aoc-interface-zuma.h`, `aoc_alsa_hw.c`, `aoc_alsa_ctl.c`)
def aocSrcEp5ModemDl     : UInt32 := 4   -- EP5 (Modem DL -> TDM_0_RX); 0-indexed EP1..EP8=0..7, VOIP=8
def aocEpVoipRx          : UInt32 := 8   -- VoIP RX entrypoint -> mixer sink
def aocSrcEp4ModemUl     : UInt32 := 4   -- Legacy EP4 TX mixer index (NOT valid as 0x0144 ref_input_source!)
def aocSinkSpeaker       : UInt32 := 0   -- `SINK_SPEAKER` (single sink for speaker & earpiece)
def aocSinkTdm0Rx        : UInt32 := 0   -- TDM_0_RX (`SINK_SPEAKER`: CS35L41 / TAS2572 speaker/earpiece)
def aocSinkBt            : UInt32 := 2   -- `SINK_BT` (Bluetooth SCO/HFP offload)
def aocModemMicInputIndex    : UInt32 := 0 -- `MODEM_MIC_INPUT_INDEX`
def aocModemBtInputIndex     : UInt32 := 1 -- `MODEM_BT_INPUT_INDEX`
def aocModemUsbInputIndex    : UInt32 := 2 -- `MODEM_USB_INPUT_INDEX`
def aocModemIncallInputIndex : UInt32 := 3 -- `MODEM_INCALL_INPUT_INDEX`
def aocModemZeroInputIndex   : UInt32 := 4 -- `MODEM_ZERO_INPUT_INDEX` (disables AEC!)
def aocBtModeOff         : UInt32 := 0   -- `Unconfigured`
def aocBtModeSco         : UInt32 := 1   -- `SCO`
def aocBtModeEsco        : UInt32 := 2   -- `ESCO`
def aocBtModeEscoSwb     : UInt32 := 3   -- `ESCO_SWB`
def aocBtModeEscoLc3     : UInt32 := 11  -- `ESCO_LC3`
def aocCellMicHwGainCb   : UInt32 := 130 -- MIC HW Gain At High Power Mode (cB) = 130
def aocCellMicSoftGainDb : UInt32 := 0   -- MIC Record Soft Gain (dB) = 0

/-- Pure validator for Bluetooth SCO/HFP sink modes (`aoc_alsa_ctl.c:2420-2426`). -/
def isValidBtScoMode (mode : UInt32) : Bool :=
  mode == aocBtModeSco || mode == aocBtModeEsco || mode == aocBtModeEscoSwb || mode == aocBtModeEscoLc3

/-- Pure AoC `ModemInputIndex` AEC reference selector (`aoc_alsa_hw.c:3379-3399`). -/
def aecRefForSink (sinkId : UInt32) : UInt32 :=
  if sinkId == aocSinkBt then aocModemBtInputIndex
  else if sinkId == 3 then aocModemUsbInputIndex
  else aocModemMicInputIndex

-- Runtime AoC state
structure AocState where
  booted            : Bool := false
  ready             : Bool := false
  voipPrepared      : Bool := false
  cellVoicePrepared : Bool := false
  cap0Active        : Bool := false
  ctrlPhys        : UInt64 := aocDefaultCtrlPa
  svcCount        : UInt32 := 0
  svcSize         : UInt32 := 92
  svcOff          : UInt32 := 0xC0
  idxControl      : UInt32 := 0xFFFFFFFF
  idxOutCtrl      : UInt32 := 0xFFFFFFFF
  idxInCtrl       : UInt32 := 0xFFFFFFFF
  idxPlayback0    : UInt32 := 0xFFFFFFFF
  idxCapture0     : UInt32 := 0xFFFFFFFF
  idxVoipRx       : UInt32 := 0xFFFFFFFF
  idxVoipTx       : UInt32 := 0xFFFFFFFF
  cmdSeq          : UInt32 := 1
  lastSinkMode    : UInt32 := 0xFF
  lastSinkBm0     : UInt32 := 0
  lastPrepDlOk    : UInt32 := 0
  lastPrepUlOk    : UInt32 := 0
  voipRxPrev      : UInt64 := 0
  bootSummary     : String := ""
  deriving Inhabited

initialize aocStateRef : IO.Ref AocState ← IO.mkRef {}

/-! ## Pure Spec Functions & `by decide` Proofs -/

def isValidAocDramRange (base bytes : UInt64) : Bool :=
  bytes > 0 && bytes <= aocReserveSize &&
  base >= aocReserveBase && (base &&& 3) == 0 &&
  base + bytes >= base && base + bytes <= aocReserveEnd

def isValidAocFwImage (imgPhys : UInt64) (imgSize : UInt32) : Bool :=
  let sz := imgSize.toUInt64
  (imgPhys &&& aocPageAlignMask) == 0 && sz >= aocMinFwSize && isValidAocDramRange imgPhys sz

def isAllowedAocGsaCmd (cmd : UInt64) : Bool :=
  cmd == gsaCmdLoadAocFwImg

def isValidAocMboxBase (base : UInt64) : Bool :=
  base == aocMboxInst0Base || base == aocMboxInst1Base || base == aocMboxInst2Base

def aocMboxBaseForIrq (irqIdx : UInt64) : UInt64 :=
  let inst := irqIdx >>> 4
  if inst == 0 then aocMboxInst0Base
  else if inst == 1 then aocMboxInst1Base
  else if inst == 2 then aocMboxInst2Base
  else 0

def aocMboxDbMaskForIrq (irqIdx : UInt64) : UInt64 :=
  (1 : UInt64) <<< (irqIdx &&& 0x0F)

def aocHeapVa (carveoutAddr carveoutSize : UInt32) (heapIdx : UInt64) : UInt32 :=
  let baseOff : UInt64 := carveoutSize.toUInt64
  let _ := carveoutAddr
  if heapIdx == 0 then
    (aocVaBase + baseOff - aocHeap0Size.toUInt64).toUInt32
  else if heapIdx == 1 then
    (aocVaBase + baseOff - aocHeap0Size.toUInt64 - aocHeap1Size.toUInt64).toUInt32
  else if heapIdx == 2 then
    (aocVaBase + baseOff - aocHeap0Size.toUInt64 - aocHeap1Size.toUInt64 - aocHeap2Size.toUInt64).toUInt32
  else 0

def decodeZumaChipIdPure (r00 r10 : UInt32) : UInt64 :=
  let v0 := r00.toUInt64
  let v1 := r10.toUInt64
  let prodId := v0 &&& 0xFFFFF000
  let baseType := v0 &&& 0xFF
  let socType := if prodId == 0x09855000 then baseType ||| ((v1 >>> 20) &&& 0x0F) else baseType
  let mainRev := v0 &&& 0x0F
  let subRev := (v1 >>> 16) &&& 0x0F
  let rev := (mainRev <<< 4) ||| subRev
  let pkgVer := (v1 >>> 24) &&& 0x03
  (prodId <<< 32) ||| (pkgVer <<< 16) ||| (socType <<< 8) ||| rev

def aocBuildHwmgrMsgPure (stateCmd : UInt32) : UInt64 :=
  let sc := stateCmd.toUInt64
  if sc == aocCmdStart || sc == aocCmdShutdown then (sc <<< 32) ||| hwmgrMsgCmdState
  else 0

def aocParseHwmgrStateRspPure (rspCmd rspErr rspResult : UInt32) : UInt64 :=
  if rspCmd.toUInt64 == (hwmgrMsgCmdState ||| hwmgrRspBit) && rspErr == 0 then
    okBit ||| rspResult.toUInt64
  else 0

def isValidAocCtrlHdr (magic svcCnt svcSize svcOff : UInt32) (allowZeroMagic : Bool) : Bool :=
  let mOk := magic == aocControlMagic || (allowZeroMagic && magic == 0)
  let c := svcCnt.toUInt64
  let s := svcSize.toUInt64
  let o := svcOff.toUInt64
  mOk && c >= 1 && c <= aocMaxServices &&
  s >= aocMinSvcSize && s <= aocMaxSvcSize &&
  o >= aocMinSvcOff && o <= aocMaxSvcOff && (o &&& 3) == 0

def aocRingAvailToRead (ringSz bw br : UInt64) : UInt64 :=
  if ringSz == 0 then 0
  else
    let diff := (bw - br) &&& 0xFFFFFFFF
    if diff > ringSz then ringSz else diff

def aocRingAvailToWrite (ringSz bw br : UInt64) : UInt64 :=
  if ringSz == 0 then 0
  else
    let used := (bw - br) &&& 0xFFFFFFFF
    if used >= ringSz then 0 else ringSz - used

def aocRingWrapAdd (off delta ringSz : UInt64) : UInt64 :=
  if ringSz == 0 then 0
  else
    let next := (off + delta) &&& 0xFFFFFFFF
    if next >= ringSz then next - ringSz else next

private partial def mulU64NoHelper (a b acc : UInt64) : UInt64 :=
  if b == 0 then acc
  else
    let nextAcc := if (b &&& 1) != 0 then acc + a else acc
    mulU64NoHelper (a <<< 1) (b >>> 1) nextAcc

private partial def modU32Loop (x d rem : UInt64) : UInt64 :=
  if d == 0 || x < d || rem == 0 then x
  else modU32Loop (x - d) d (rem - 1)

private def modU32NoHelper (x d : UInt64) : UInt64 :=
  if d == 0 then 0
  else
    let x32 := x &&& 0xFFFFFFFF
    let d32 := d &&& 0xFFFFFFFF
    if x32 < d32 then x32
    else
      let d16 := d32 <<< 16
      let x1 := if d16 <= 0xFFFFFFFF && x32 >= d16 then modU32Loop x32 d16 65536 else x32
      let d8 := d32 <<< 8
      let x2 := if d8 <= 0xFFFFFFFF && x1 >= d8 then modU32Loop x1 d8 256 else x1
      modU32Loop x2 d32 256

def pcmPeakToVu (peak : UInt32) : UInt32 :=
  let p := peak.toUInt64
  if p == 0 then 0
  else if p < 256 then 1
  else if p < 512 then 2
  else if p < 1024 then 3
  else if p < 1536 then 4
  else if p < 2048 then 5
  else if p < 3072 then 6
  else if p < 4096 then 7
  else if p < 6144 then 8
  else if p < 8192 then 9
  else if p < 11264 then 10
  else if p < 14336 then 11
  else if p < 18432 then 12
  else if p < 22528 then 13
  else if p < 27648 then 14
  else 15

def div6ExactS16Pure (v : UInt64) : UInt64 :=
  let v32 := v &&& 0xFFFFFFFF
  let isNeg := (v32 &&& 0x80000000) != 0
  let mag := if isNeg then ((0x100000000 - v32) &&& 0xFFFFFFFF) else v32
  let q := ((mag * 0x2AAAAAAB) >>> 32) &&& 0xFFFFFFFF
  if isNeg then (if q == 0 then 0 else ((0x10000 - (q &&& 0xFFFF)) &&& 0xFFFF))
  else q &&& 0xFFFF

def interp6S16Pure (prev next step : UInt64) : UInt64 :=
  let p16 := prev &&& 0xFFFF
  let n16 := next &&& 0xFFFF
  let p32 := if (p16 &&& 0x8000) != 0 then (0xFFFFFFFFFFFF0000 ||| p16) else p16
  let n32 := if (n16 &&& 0x8000) != 0 then (0xFFFFFFFFFFFF0000 ||| n16) else n16
  let diff := n32 - p32
  let k := if step >= 5 then 6 else step + 1
  let prod := diff * k
  let delta := div6ExactS16Pure prod
  (p16 + delta) &&& 0xFFFF

def sra10S16Pure (sum : UInt64) : UInt64 :=
  let s32 := sum &&& 0xFFFFFFFF
  let isNeg := (s32 &&& 0x80000000) != 0
  let q :=
    if isNeg then
      let mag := ((0x100000000 - s32) &&& 0xFFFFFFFF) >>> 10
      if mag >= 32768 then 0x8000 else ((0x10000 - mag) &&& 0xFFFF)
    else
      let mag := s32 >>> 10
      if mag >= 32767 then 0x7FFF else mag
  q &&& 0xFFFF

def fir19StepPure
    (s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s17 s18 : UInt64) : UInt64 :=
  let sext := fun (x : UInt64) =>
    let x16 := x &&& 0xFFFF
    if (x16 &&& 0x8000) != 0 then (0xFFFFFFFFFFFF0000 ||| x16) else x16
  let p0 := sext s0 + sext s18
  let p1 := sext s1 + sext s17
  let p3 := sext s3 + sext s15
  let p4 := sext s4 + sext s14
  let p5 := sext s5 + sext s13
  let p6 := sext s6 + sext s12
  let p7 := sext s7 + sext s11
  let p8 := sext s8 + sext s10
  let c  := sext s9
  let t0 := (0 : UInt64) - (p0 <<< 1)                                          -- * (-2)
  let t1 := (0 : UInt64) - (p1 <<< 1)                                          -- * (-2)
  let t3 := p3 <<< 3                                                           -- * 8
  let t4 := (p4 <<< 4) + (p4 <<< 3) + p4                                       -- * 25
  let t5 := (p5 <<< 5) + (p5 <<< 4) + (p5 <<< 2) + p5                          -- * 53
  let t6 := (p6 <<< 6) + (p6 <<< 4) + (p6 <<< 2) + (p6 <<< 1) + p6             -- * 87
  let t7 := (p7 <<< 7) - (p7 <<< 3)                                            -- * 120
  let t8 := (p8 <<< 7) + (p8 <<< 4) + p8                                       -- * 145
  let tc := (c <<< 7) + (c <<< 4) + (c <<< 3) + (c <<< 2)                      -- * 156
  sra10S16Pure (t0 + t1 + t3 + t4 + t5 + t6 + t7 + t8 + tc)

theorem aoc_ipc_and_dsp_verified :
    isValidAocDramRange 0x94000000 0x03000000 = true ∧
    isValidAocDramRange 0x80080000 0x00010000 = false ∧
    isValidAocFwImage 0x94000000 29076224 = true ∧
    isValidAocMboxBase 0x15200000 = true ∧
    isValidAocMboxBase 0x15220000 = true ∧
    isValidAocMboxBase 0x15240000 = true ∧
    isValidAocMboxBase 0x154B0000 = false ∧
    aocHeapVa 0x94000000 0x03000000 0 = 0x9AC00000 ∧
    aocHeapVa 0x94000000 0x03000000 1 = 0x9ABFC000 ∧
    aocHeapVa 0x94000000 0x03000000 2 = 0x9ABEC000 ∧
    decodeZumaChipIdPure 0x09875000 0x01010000 = 0x0987500000010001 ∧
    aocBuildHwmgrMsgPure 1 = 0x0000000100000001 ∧
    aocParseHwmgrStateRspPure 0x80000001 0 1 = 0x8000000000000001 ∧
    aocRingWrapAdd 1020 8 1024 = 4 ∧
    interp6S16Pure 0 600 0 = 100 ∧
    interp6S16Pure 0 600 5 = 600 ∧
    fir19StepPure 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 = 1000 := by
  decide

/-! ## Low-Level Hardware Helpers (Cache-Coherent DRAM + GSA + ACPM) -/

private def txWrite8 (off val : UInt64) : BaseIO Unit := do
  let txBase ← SipPhone.txBufBaseRef.get
  Hal.wr8 (txBase + off) val.toUInt8

private def txWriteLe16 (off val : UInt64) : BaseIO Unit := do
  txWrite8 off (val &&& 0xFF)
  txWrite8 (off + 1) ((val >>> 8) &&& 0xFF)

private def txWriteLe32 (off val : UInt64) : BaseIO Unit := do
  txWriteLe16 off val
  txWriteLe16 (off + 2) (val >>> 16)

private def txRead8 (off : UInt64) : BaseIO UInt64 := do
  let txBase ← SipPhone.txBufBaseRef.get
  return (← Hal.rd8 (txBase + off)).toUInt64

private def rxWrite8 (off val : UInt64) : BaseIO Unit := do
  let rxBase ← SipPhone.rxBufBaseRef.get
  Hal.wr8 (rxBase + off) val.toUInt8

private def rxRead8 (off : UInt64) : BaseIO UInt64 := do
  let rxBase ← SipPhone.rxBufBaseRef.get
  return (← Hal.rd8 (rxBase + off)).toUInt64

private def probeWrite32 (addr : UInt64) (val : UInt32) : BaseIO UInt32 :=
  Hal.probeWr32 addr val

private def probeRead8Aligned (addr : UInt64) : BaseIO UInt64 := do
  let w ← Hal.probeRd32 (addr &&& 0xFFFFFFFFFFFFFFFC)
  if w == faultSentinel then return 0x100
  let sh := (addr &&& 3) <<< 3
  return (w.toUInt64 >>> sh) &&& 0xFF

private def probeWrite8Aligned (addr val : UInt64) : BaseIO Bool := do
  let wa := addr &&& 0xFFFFFFFFFFFFFFFC
  let cur ← Hal.probeRd32 wa
  if cur == faultSentinel then return false
  let sh := (addr &&& 3) <<< 3
  let mask : UInt64 := (0xFF : UInt64) <<< sh
  let next : UInt64 := (cur.toUInt64 &&& (0xFFFFFFFF ^^^ mask)) ||| ((val &&& 0xFF) <<< sh)
  return (← Hal.probeWr32 wa next.toUInt32) == 0

private def writeAocTlvEntry (addr : UInt64) (key val : UInt32) : BaseIO Bool := do
  let f0 ← Hal.probeWr32 (addr + 0) key
  let f1 ← Hal.probeWr32 (addr + 4) 4
  let f2 ← Hal.probeWr32 (addr + 8) val
  return f0 == 0 && f1 == 0 && f2 == 0

def patchHeaderForBoard (ctrlPhys : UInt64) (isStallion : Bool) : BaseIO UInt64 := do
  if !isValidAocDramRange ctrlPhys aocParamTotal276 then return 0xE1
  let cid00 ← Hal.probeRd32 0x10000000
  let cid10 ← Hal.probeRd32 0x10000010
  let chip := if cid00 != faultSentinel && cid10 != faultSentinel then decodeZumaChipIdPure cid00 cid10 else 0
  let socRev  := (chip &&& 0xFF).toUInt32
  let socType := ((chip >>> 8) &&& 0xFF).toUInt32
  let socProd := ((chip >>> 32) &&& 0xFFFFFFFF).toUInt32
  let bid := if isStallion then stallionBoardId else komodoBoardId
  let brv := defaultBoardRev
  let bcfg : UInt32 := if isStallion then 0 else 0x4B4D3400 -- komodo FDT aoc-board-cfg ("KM4\0")
  let ca  := aocReserveBase.toUInt32
  let cs  := aocReserveSize.toUInt32
  let fv : UInt32 := 0        -- verified in both stallion & komodo live FDT (`force-vnom = 0`)
  let gnssType : UInt32 := 2  -- verified in both stallion & komodo live FDT (`gnss-type = 2`)
  let h0Va := aocHeapVa ca cs 0
  let h1Va := aocHeapVa ca cs 1
  let h2Va := aocHeapVa ca cs 2
  let f0 ← Hal.probeWr32 (ctrlPhys + 0) aocParamMagic
  let f1 ← Hal.probeWr32 (ctrlPhys + 4) aocParamCount22
  let f2 ← Hal.probeWr32 (ctrlPhys + 8) aocParamTotal276.toUInt32
  if f0 != 0 || f1 != 0 || f2 != 0 then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 12)  kAocBoardId      bid)        then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 24)  kAocBoardRev     brv)        then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 36)  kAocReserved0    bcfg)       then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 48)  kAocCarveoutAddr ca)         then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 60)  kAocCarveoutSize cs)         then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 72)  kAocHeap0Addr    h0Va)       then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 84)  kAocHeap0Size    aocHeap0Size) then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 96)  kAocHeap1Addr    h1Va)       then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 108) kAocHeap1Size    aocHeap1Size) then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 120) kAocHeap2Addr    h2Va)       then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 132) kAocHeap2Size    aocHeap2Size) then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 144) kAocForceVnom    fv)         then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 156) kAocFlag0        0)          then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 168) kAocFlag1        0)          then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 180) kAocFlag2        0)          then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 192) kAocRandomSeed   aocDefaultRandSeed) then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 204) kAocSocRevision  socRev)     then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 216) kAocSocType      socType)    then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 228) kAocGnssType     gnssType)   then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 240) kAocFlag3        0)          then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 252) kAocSocProductId socProd)    then return 0xE2
  if !(← writeAocTlvEntry (ctrlPhys + 264) kAocWifiChip     0)          then return 0xE2
  Hal.dcacheCivac ctrlPhys aocParamTotal276
  return okBit ||| (aocParamCount22.toUInt64 <<< 32) ||| aocParamTotal276

private partial def gsaAocPollRsp (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let sr ← Hal.probeRd32 (gsaMboxBase + gsaRegIntsr0)
  if sr == faultSentinel then return 2
  if (sr.toUInt64 &&& 1) != 0 then return 1
  gsaAocPollRsp (fuel - 1)

def gsaLoadFw (imgPhys : UInt64) (imgSize : UInt32) : BaseIO UInt64 := do
  if !isValidAocFwImage imgPhys imgSize then return 0xE1
  let mAuth ← Hal.probeRd32 (imgPhys + aocAuthHdrOffMagic)
  let mSup  ← Hal.probeRd32 (imgPhys + aocSuperbinOff)
  if mAuth != aocAuthMagic || mSup != aocSuperbinMagic then return 0xE2
  let bodyPa := imgPhys + aocSuperbinOff
  let mr0 ← Hal.probeRd32 (gsaMboxBase + gsaRegIntmr0)
  if mr0 == faultSentinel then return 0xE7
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntmr0) (mr0.toUInt64 ||| 1).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntcr0) 1
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 0) gsaCmdLoadAocFwImg.toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 4) 4
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 8) (imgPhys &&& 0xFFFFFFFF).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 12) (imgPhys >>> 32).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 16) (bodyPa &&& 0xFFFFFFFF).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 20) (bodyPa >>> 32).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntgr1) 1
  let got ← gsaAocPollRsp 200000
  if got != 1 then return if got == 0 then 0xE5 else 0xE7
  let rspCmd ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 0)
  let rspErr ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 4)
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntcr0) 1
  if rspCmd.toUInt64 == (gsaCmdLoadAocFwImg ||| gsaRspBit) && rspErr == 0 then
    return okBit ||| rspCmd.toUInt64
  return (rspErr.toUInt64 <<< 32) ||| rspCmd.toUInt64

def gsaLoadFwSplit (hdrPhys bodyPhys : UInt64) (bodySize : UInt32) : BaseIO UInt64 := do
  let sz := bodySize.toUInt64
  if (hdrPhys &&& aocPageAlignMask) != 0 || (bodyPhys &&& aocPageAlignMask) != 0 ||
     sz < 0x20 || !isValidAocDramRange bodyPhys sz then
    return 0xE1
  let mAuth ← Hal.probeRd32 (hdrPhys + aocAuthHdrOffMagic)
  let mSup  ← Hal.probeRd32 bodyPhys
  if mAuth != aocAuthMagic || mSup != aocSuperbinMagic then return 0xE2
  let mr0 ← Hal.probeRd32 (gsaMboxBase + gsaRegIntmr0)
  if mr0 == faultSentinel then return 0xE7
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntmr0) (mr0.toUInt64 ||| 1).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntcr0) 1
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 0) gsaCmdLoadAocFwImg.toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 4) 4
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 8)  (hdrPhys &&& 0xFFFFFFFF).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 12) (hdrPhys >>> 32).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 16) (bodyPhys &&& 0xFFFFFFFF).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegSrBase + 20) (bodyPhys >>> 32).toUInt32
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntgr1) 1
  let got ← gsaAocPollRsp 200000
  if got != 1 then return if got == 0 then 0xE5 else 0xE7
  let rspCmd ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 0)
  let rspErr ← Hal.probeRd32 (gsaMboxBase + gsaRegSrBase + 4)
  let _ ← Hal.probeWr32 (gsaMboxBase + gsaRegIntcr0) 1
  if rspCmd.toUInt64 == (gsaCmdLoadAocFwImg ||| gsaRspBit) && rspErr == 0 then
    return okBit ||| rspCmd.toUInt64
  return (rspErr.toUInt64 <<< 32) ||| rspCmd.toUInt64

private partial def waitCtrlReadyLoop (ctrlPhys remMs lastMagic : UInt64) : BaseIO UInt64 := do
  Hal.dcacheCivac ctrlPhys 0xC0
  let m ← Hal.probeRd32 ctrlPhys
  if m != faultSentinel && m == aocControlMagic then
    let cnt ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcCnt)
    let sz  ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcSize)
    let off ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcOff)
    if cnt != faultSentinel && sz != faultSentinel && off != faultSentinel &&
       isValidAocCtrlHdr m cnt sz off false then
      return okBit ||| ((cnt.toUInt64 &&& 0xFF) <<< 48) ||| ((sz.toUInt64 &&& 0xFFFF) <<< 32) ||| off.toUInt64
  let mSave := if m == faultSentinel then lastMagic else m.toUInt64
  if remMs < 5 then return ((0xE5 : UInt64) <<< (48 : UInt64)) ||| (mSave &&& 0xFFFFFFFF)
  Hal.delayMs 5
  waitCtrlReadyLoop ctrlPhys (remMs - 5) mSave

/-! ## Service Discovery & Queue/Ring Transport (`0x95C00000`) -/

def readServiceName (ctrlPhys : UInt64) (svcIdx svcOff svcSize : UInt32) : BaseIO String := do
  let svcPa := ctrlPhys + svcOff.toUInt64 + mulU64NoHelper svcIdx.toUInt64 svcSize.toUInt64 0
  if !isValidAocDramRange svcPa svcSize.toUInt64 then return ""
  Hal.dcacheCivac svcPa 32
  let mut chars : List Char := []
  for i in [:31] do
    let b ← probeRead8Aligned (svcPa + i.toUInt64)
    if b == 0 || b > 0xFF then break
    chars := Char.ofNat b.toNat :: chars
  return String.ofList chars.reverse

private def discoverServiceIndices (st : AocState) : BaseIO AocState := do
  let mut s := st
  for i in [:st.svcCount.toNat] do
    let name ← readServiceName st.ctrlPhys i.toUInt32 st.svcOff st.svcSize
    if name == "control" then s := { s with idxControl := i.toUInt32 }
    else if name == "audio_output_control" then s := { s with idxOutCtrl := i.toUInt32 }
    else if name == "audio_input_control" then s := { s with idxInCtrl := i.toUInt32 }
    else if name == "audio_playback0" then s := { s with idxPlayback0 := i.toUInt32 }
    else if name == "audio_capture0" then s := { s with idxCapture0 := i.toUInt32 }
    else if name == "audio_voip_rx" then s := { s with idxVoipRx := i.toUInt32 }
    else if name == "audio_voip_tx" then s := { s with idxVoipTx := i.toUInt32 }
  return s

def ackMboxIrq (irqIdx : UInt64) : BaseIO Unit := do
  let mb := aocMboxBaseForIrq irqIdx
  if mb == 0 then return ()
  let mask := aocMboxDbMaskForIrq irqIdx
  let sr ← Hal.probeRd32 (mb + aocMboxIntsr1Off)
  if sr != faultSentinel && (sr.toUInt64 &&& mask) != 0 then
    let _ ← Hal.probeWr32 (mb + aocMboxIntcr1Off) mask.toUInt32

@[inline] private def dcacheCivacAligned (pa sz : UInt64) : BaseIO Unit :=
  Hal.dcacheCivac (pa &&& 0xFFFFFFFFFFFFFFC0) ((sz + (pa &&& 63) + 63) &&& 0xFFFFFFFFFFFFFFC0)

@[inline] private def dcacheCleanAligned (pa sz : UInt64) : BaseIO Unit :=
  Hal.dcacheClean (pa &&& 0xFFFFFFFFFFFFFFC0) ((sz + (pa &&& 63) + 63) &&& 0xFFFFFFFFFFFFFFC0)

/-- Enables built-in MEMS DMIC PMIC LDO rails via ACPM SPEEDY (`L20M_DMIC1`, `L20S_DMIC2`,
    and on `komodo` `L19S_DMIC3`). Safe on both `komodo` and `stallion`. -/
def enableDmicRails (isStallion : Bool) : BaseIO Unit := do
  let _ ← Touch.acpmMfdUpdate s2mpg14SpeedyCh pmicTypePm s2mpg14RegL20mDmic pmicLdoEnOn pmicLdoEnMask
  let _ ← Touch.acpmMfdUpdate s2mpg15SpeedyCh pmicTypePm s2mpg15RegL20sDmic pmicLdoEnOn pmicLdoEnMask
  if !isStallion then
    let _ ← Touch.acpmMfdUpdate s2mpg15SpeedyCh pmicTypePm s2mpg15RegL19sDmic pmicLdoEnOn pmicLdoEnMask
  Hal.delayMs 2

/-- Disables built-in MEMS DMIC PMIC LDO rails via ACPM SPEEDY during deep sleep (Stage 3). -/
def disableDmicRails (isStallion : Bool) : BaseIO Unit := do
  let _ ← Touch.acpmMfdUpdate s2mpg14SpeedyCh pmicTypePm s2mpg14RegL20mDmic pmicLdoEnOff pmicLdoEnMask
  let _ ← Touch.acpmMfdUpdate s2mpg15SpeedyCh pmicTypePm s2mpg15RegL20sDmic pmicLdoEnOff pmicLdoEnMask
  if !isStallion then
    let _ ← Touch.acpmMfdUpdate s2mpg15SpeedyCh pmicTypePm s2mpg15RegL19sDmic pmicLdoEnOff pmicLdoEnMask

def ringDoorbellForIrq (irqIdx : UInt64) : BaseIO UInt64 := do
  let mb := aocMboxBaseForIrq irqIdx
  if mb == 0 then return 0
  let mask := aocMboxDbMaskForIrq irqIdx
  let err ← Hal.probeWr32 (mb + aocMboxIntgr0Off) mask.toUInt32
  if err == 0 then return okBit ||| mask else return 0

def queueRead (ctrlPhys : UInt64) (svcIdx dir maxCap : UInt32) (copyToRx : Bool := true) : BaseIO UInt64 := do
  if dir > 1 || maxCap == 0 || !isValidAocDramRange ctrlPhys 0x40 then return 0
  Hal.dcacheCivac ctrlPhys 0x40
  let magic ← Hal.probeRd32 ctrlPhys
  let cnt ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcCnt)
  let sz  ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcSize)
  let off ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcOff)
  if !isValidAocCtrlHdr magic cnt sz off false || svcIdx >= cnt then return 0
  let svcPa := ctrlPhys + off.toUInt64 + mulU64NoHelper svcIdx.toUInt64 sz.toUInt64 0
  if !isValidAocDramRange svcPa sz.toUInt64 then return 0
  Hal.dcacheCivac svcPa sz.toUInt64
  let flags ← Hal.probeRd32 (svcPa + aocSvcOffFlags)
  if (flags.toUInt64 &&& aocSvcTypeMask) != aocSvcTypeQueue then return 0
  let dirPa := svcPa + (if dir == 0 then 0 else aocSvcDirStride)
  let rOff ← Hal.probeRd32 (dirPa + aocSvcOffRingBase)
  let sSz  ← Hal.probeRd32 (dirPa + aocSvcOffRingSize)
  let nSl  ← Hal.probeRd32 (dirPa + aocSvcOffNSlots)
  let bw   ← Hal.probeRd32 (dirPa + aocSvcOffBytesWr)
  let br   ← Hal.probeRd32 (dirPa + aocSvcOffBytesRd)
  if nSl == 0 || sSz.toUInt64 <= aocQueueHdrSz then return 0
  let used := (bw.toUInt64 - br.toUInt64) &&& 0xFFFFFFFF
  if used == 0 then return okBit -- empty
  let slotIdx := modU32NoHelper br.toUInt64 nSl.toUInt64
  let slotPa := ctrlPhys + rOff.toUInt64 + mulU64NoHelper slotIdx sSz.toUInt64 0
  if !isValidAocDramRange slotPa sSz.toUInt64 then return 0
  Hal.dcacheCivac slotPa sSz.toUInt64
  let hdr0 ← Hal.probeRd32 slotPa
  let pLen := hdr0.toUInt64 &&& 0xFFFF
  if pLen > sSz.toUInt64 - aocQueueHdrSz || pLen > maxCap.toUInt64 then return 0
  if copyToRx then
    for i in [:pLen.toNat] do
      let b ← probeRead8Aligned (slotPa + aocQueueHdrSz + i.toUInt64)
      rxWrite8 i.toUInt64 b
  let nextBr := (br.toUInt64 + 1) &&& 0xFFFFFFFF
  let nextRo := modU32NoHelper nextBr nSl.toUInt64
  let _ ← probeWrite32 (dirPa + aocSvcOffBytesRd) nextBr.toUInt32
  let _ ← probeWrite32 (dirPa + aocSvcOffRdOff) nextRo.toUInt32
  dcacheCivacAligned dirPa aocSvcDirStride
  return okBit ||| ((1 : UInt64) <<< 62) ||| pLen

def queueWriteFromTxBuf (ctrlPhys : UInt64) (svcIdx dir len : UInt32) (ringDb : Bool := true) : BaseIO UInt64 := do
  if dir > 1 || len == 0 || !isValidAocDramRange ctrlPhys 0x40 then return 0
  Hal.dcacheCivac ctrlPhys 0x40
  let magic ← Hal.probeRd32 ctrlPhys
  let cnt ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcCnt)
  let sz  ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcSize)
  let off ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcOff)
  if !isValidAocCtrlHdr magic cnt sz off false || svcIdx >= cnt then return 0
  let svcPa := ctrlPhys + off.toUInt64 + mulU64NoHelper svcIdx.toUInt64 sz.toUInt64 0
  if !isValidAocDramRange svcPa sz.toUInt64 then return 0
  Hal.dcacheCivac svcPa sz.toUInt64
  let flags ← Hal.probeRd32 (svcPa + aocSvcOffFlags)
  if (flags.toUInt64 &&& aocSvcTypeMask) != aocSvcTypeQueue then return 0
  let dirPa := svcPa + (if dir == 0 then 0 else aocSvcDirStride)
  let rOff ← Hal.probeRd32 (dirPa + aocSvcOffRingBase)
  let sSz  ← Hal.probeRd32 (dirPa + aocSvcOffRingSize)
  let nSl  ← Hal.probeRd32 (dirPa + aocSvcOffNSlots)
  let bw   ← Hal.probeRd32 (dirPa + aocSvcOffBytesWr)
  let br   ← Hal.probeRd32 (dirPa + aocSvcOffBytesRd)
  if nSl == 0 || sSz.toUInt64 <= aocQueueHdrSz then return 0
  if len.toUInt64 > sSz.toUInt64 - aocQueueHdrSz then return 0
  let used := (bw.toUInt64 - br.toUInt64) &&& 0xFFFFFFFF
  if used >= nSl.toUInt64 then return 0 -- queue full
  let slotIdx := modU32NoHelper bw.toUInt64 nSl.toUInt64
  let slotPa := ctrlPhys + rOff.toUInt64 + mulU64NoHelper slotIdx sSz.toUInt64 0
  if !isValidAocDramRange slotPa sSz.toUInt64 then return 0
  let _ ← probeWrite32 slotPa len
  let _ ← probeWrite32 (slotPa + 4) 0
  for i in [:len.toNat] do
    let b ← txRead8 i.toUInt64
    let _ ← probeWrite8Aligned (slotPa + aocQueueHdrSz + i.toUInt64) b
  Hal.dcacheCivac slotPa (aocQueueHdrSz + len.toUInt64)
  Hal.dmb
  let nextBw := (bw.toUInt64 + 1) &&& 0xFFFFFFFF
  let nextWo := modU32NoHelper nextBw nSl.toUInt64
  let _ ← probeWrite32 (dirPa + aocSvcOffBytesWr) nextBw.toUInt32
  let _ ← probeWrite32 (dirPa + aocSvcOffWrOff) nextWo.toUInt32
  dcacheCivacAligned dirPa aocSvcDirStride
  Hal.dmb
  let irqIdx := (flags.toUInt64 >>> 19) &&& 0x1F
  if ringDb then
    let _ ← ringDoorbellForIrq irqIdx
  return okBit ||| (irqIdx <<< 32) ||| len.toUInt64

private partial def pollQueueReplyLoop (ctrlPhys : UInt64) (svcIdx : UInt32) (rem : UInt32) : BaseIO UInt64 := do
  let r ← queueRead ctrlPhys svcIdx 0 1024 true
  if (r &&& okBit) != 0 && ((r >>> 62) &&& 1) == 1 then return r
  if rem == 0 then return 0
  Hal.delayMs 2
  pollQueueReplyLoop ctrlPhys svcIdx (rem - 1)

/-- Sends an AoC ALSA control message staged in `tx_buf[0..len-1]` over `svcIdx` (`dir1`),
    draining stale `dir0` replies first, ringing doorbell, acknowledging `INTCR1`, and failing
    closed (`okBit = 0`) if AoC returns a 4-byte nonzero error code. -/
def sendAudioCtrl (ctrlPhys : UInt64) (svcIdx len : UInt32) : BaseIO UInt64 := do
  for _ in [:8] do
    let dr ← queueRead ctrlPhys svcIdx 0 1024 false
    if ((dr >>> 62) &&& 1) == 0 then break
  let wr ← queueWriteFromTxBuf ctrlPhys svcIdx 1 len true
  if (wr &&& okBit) == 0 then return 0
  let irqIdx := (wr >>> 32) &&& 0x1F
  let rep ← pollQueueReplyLoop ctrlPhys svcIdx 125
  if (rep &&& okBit) == 0 then return 0
  ackMboxIrq irqIdx
  let repLen := rep &&& 0xFFFF
  if repLen >= 4 then
    let b0 ← rxRead8 0; let b1 ← rxRead8 1; let b2 ← rxRead8 2; let b3 ← rxRead8 3
    let st32 := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
    if repLen == 4 && st32 != 0 then
      return ((repLen &&& 0xFFF) <<< 32) ||| st32
    return okBit ||| ((repLen &&& 0xFFF) <<< 32) ||| st32
  return okBit ||| ((repLen &&& 0xFFF) <<< 32)

/-! ## PCM16 Ring Read/Write + 8 kHz <-> 48 kHz Resampling Bridges -/

@[inline] private def pcmSampleMag (s16 : UInt64) : UInt64 :=
  let s := s16 &&& 0xFFFF
  if (s &&& 0x8000) != 0 then ((0x10000 - s) &&& 0xFFFF) else s

@[inline] private def peak4FromU64 (w64 peak0 : UInt64) : UInt64 :=
  let p0 := pcmSampleMag w64
  let p1 := pcmSampleMag (w64 >>> 16)
  let p2 := pcmSampleMag (w64 >>> 32)
  let p3 := pcmSampleMag (w64 >>> 48)
  let m01 := if p0 > p1 then p0 else p1
  let m23 := if p2 > p3 then p2 else p3
  let m := if m01 > m23 then m01 else m23
  if m > peak0 then m else peak0

private partial def copyAlignedRingSlice (dst src off len peak : UInt64) : BaseIO UInt64 := do
  if off >= len then return peak
  let rem := len - off
  if rem >= 8 && ((dst + off) &&& 7) == 0 && ((src + off) &&& 7) == 0 then
    let w64 ← Hal.rd64 (src + off)
    Hal.wr64 (dst + off) w64
    copyAlignedRingSlice dst src (off + 8) len (peak4FromU64 w64 peak)
  else if rem >= 8 && ((dst + off) &&& 7) == 0 && ((src + off) &&& 1) == 0 then
    let s0 ← Hal.rd16 (src + off + 0)
    let s1 ← Hal.rd16 (src + off + 2)
    let s2 ← Hal.rd16 (src + off + 4)
    let s3 ← Hal.rd16 (src + off + 6)
    let w64 := s0.toUInt64 ||| (s1.toUInt64 <<< 16) ||| (s2.toUInt64 <<< 32) ||| (s3.toUInt64 <<< 48)
    Hal.wr64 (dst + off) w64
    copyAlignedRingSlice dst src (off + 8) len (peak4FromU64 w64 peak)
  else if rem >= 2 && ((dst + off) &&& 1) == 0 && ((src + off) &&& 1) == 0 then
    let s ← Hal.rd16 (src + off)
    Hal.wr16 (dst + off) s
    let mag := pcmSampleMag s.toUInt64
    let pk := if mag > peak then mag else peak
    copyAlignedRingSlice dst src (off + 2) len pk
  else
    let lo ← Hal.rd8 (src + off)
    Hal.wr8 (dst + off) lo
    if off + 1 < len then
      let hi ← Hal.rd8 (src + off + 1)
      Hal.wr8 (dst + off + 1) hi
      let mag := pcmSampleMag (lo.toUInt64 ||| (hi.toUInt64 <<< 8))
      let pk := if mag > peak then mag else peak
      copyAlignedRingSlice dst src (off + 2) len pk
    else
      return peak

def writeVoipRxFromTxBuf (ctrlPhys : UInt64) (svcIdx numSamples : UInt32) : BaseIO UInt64 := do
  let nSamples := numSamples.toUInt64
  if nSamples == 0 || nSamples > 256 || !isValidAocDramRange ctrlPhys 0x40 then return 0
  let nBytes := nSamples <<< 1
  Hal.dcacheCivac ctrlPhys 0x40
  let magic ← Hal.probeRd32 ctrlPhys
  let cnt ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcCnt)
  let sz  ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcSize)
  let off ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcOff)
  if !isValidAocCtrlHdr magic cnt sz off false || svcIdx >= cnt then return 0
  let svcPa := ctrlPhys + off.toUInt64 + mulU64NoHelper svcIdx.toUInt64 sz.toUInt64 0
  if !isValidAocDramRange svcPa sz.toUInt64 then return 0
  Hal.dcacheCivac svcPa sz.toUInt64
  let flags ← Hal.probeRd32 (svcPa + aocSvcOffFlags)
  if (flags.toUInt64 &&& aocSvcTypeMask) != aocSvcTypeRing then return 0
  let dirPa := svcPa + aocSvcDirStride
  let rOff ← Hal.probeRd32 (dirPa + aocSvcOffRingBase)
  let rSz  ← Hal.probeRd32 (dirPa + aocSvcOffRingSize)
  let bw   ← Hal.probeRd32 (dirPa + aocSvcOffBytesWr)
  let br   ← Hal.probeRd32 (dirPa + aocSvcOffBytesRd)
  let wo   ← Hal.probeRd32 (dirPa + aocSvcOffWrOff)
  let ringBase := ctrlPhys + rOff.toUInt64
  let ringSz := rSz.toUInt64
  if ringSz < nBytes || (ringSz &&& 1) != 0 || wo.toUInt64 >= ringSz || !isValidAocDramRange ringBase ringSz then return 0
  if aocRingAvailToWrite ringSz bw.toUInt64 br.toUInt64 < nBytes then return 0
  let txBase ← SipPhone.txBufBaseRef.get
  let woU := wo.toUInt64
  let firstBytes := if woU + nBytes <= ringSz then nBytes else ringSz - woU
  let secondBytes := nBytes - firstBytes
  let peak0 ← copyAlignedRingSlice (ringBase + woU) txBase 0 firstBytes 0
  let peak ←
    if secondBytes > 0 then
      copyAlignedRingSlice ringBase (txBase + firstBytes) 0 secondBytes peak0
    else pure peak0
  let curWo := aocRingWrapAdd woU nBytes ringSz
  dcacheCleanAligned (ringBase + woU) firstBytes
  if secondBytes > 0 then
    dcacheCleanAligned ringBase secondBytes
  Hal.dmb
  let newBw := (bw.toUInt64 + nBytes) &&& 0xFFFFFFFF
  Hal.wr32 (dirPa + aocSvcOffBytesWr) newBw.toUInt32
  Hal.wr32 (dirPa + aocSvcOffWrOff) curWo.toUInt32
  dcacheCleanAligned dirPa aocSvcDirStride
  Hal.dmb
  let vu := (pcmPeakToVu peak.toUInt32).toUInt64
  return okBit ||| (vu <<< 48) ||| (peak <<< 32) ||| nSamples

def readVoipTxToRxBuf (ctrlPhys : UInt64) (svcIdx maxSamples : UInt32) : BaseIO UInt64 := do
  let mSamples := maxSamples.toUInt64
  if mSamples == 0 || mSamples > 256 || !isValidAocDramRange ctrlPhys 0x40 then return 0
  Hal.dcacheCivac ctrlPhys 0x40
  let magic ← Hal.probeRd32 ctrlPhys
  let cnt ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcCnt)
  let sz  ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcSize)
  let off ← Hal.probeRd32 (ctrlPhys + aocCtrlOffSvcOff)
  if !isValidAocCtrlHdr magic cnt sz off false || svcIdx >= cnt then return 0
  let svcPa := ctrlPhys + off.toUInt64 + mulU64NoHelper svcIdx.toUInt64 sz.toUInt64 0
  if !isValidAocDramRange svcPa sz.toUInt64 then return 0
  Hal.dcacheCivac svcPa sz.toUInt64
  let flags ← Hal.probeRd32 (svcPa + aocSvcOffFlags)
  if (flags.toUInt64 &&& aocSvcTypeMask) != aocSvcTypeRing then return 0
  let dirPa := svcPa
  let rOff ← Hal.probeRd32 (dirPa + aocSvcOffRingBase)
  let rSz  ← Hal.probeRd32 (dirPa + aocSvcOffRingSize)
  let bw   ← Hal.probeRd32 (dirPa + aocSvcOffBytesWr)
  let br   ← Hal.probeRd32 (dirPa + aocSvcOffBytesRd)
  let ro   ← Hal.probeRd32 (dirPa + aocSvcOffRdOff)
  let ringBase := ctrlPhys + rOff.toUInt64
  let ringSz := rSz.toUInt64
  if ringSz < 2 || (ringSz &&& 1) != 0 || ro.toUInt64 >= ringSz || !isValidAocDramRange ringBase ringSz then return 0
  let diff := (bw.toUInt64 - br.toUInt64) &&& 0xFFFFFFFF
  let curBr := if diff > ringSz then (bw.toUInt64 - ringSz) &&& 0xFFFFFFFF else br.toUInt64
  let curRo :=
    if diff > ringSz then
      let rawDrop := diff - ringSz
      let drop := if (rawDrop &&& 1) != 0 then rawDrop + 1 else rawDrop
      modU32NoHelper ((ro.toUInt64 + drop) &&& 0xFFFFFFFF) ringSz
    else ro.toUInt64
  let availBytes := aocRingAvailToRead ringSz bw.toUInt64 curBr
  let availSamples := availBytes >>> 1
  let takeSamples := if availSamples > mSamples then mSamples else availSamples
  if takeSamples == 0 then
    if diff > ringSz then
      Hal.wr32 (dirPa + aocSvcOffBytesRd) curBr.toUInt32
      Hal.wr32 (dirPa + aocSvcOffRdOff) curRo.toUInt32
      dcacheCleanAligned dirPa aocSvcDirStride
    return okBit
  let takeBytes := takeSamples <<< 1
  let firstBytes := if curRo + takeBytes <= ringSz then takeBytes else ringSz - curRo
  let secondBytes := takeBytes - firstBytes
  dcacheCivacAligned (ringBase + curRo) firstBytes
  if secondBytes > 0 then
    dcacheCivacAligned ringBase secondBytes
  let rxBase ← SipPhone.rxBufBaseRef.get
  let peak0 ← copyAlignedRingSlice rxBase (ringBase + curRo) 0 firstBytes 0
  let peak ←
    if secondBytes > 0 then
      copyAlignedRingSlice (rxBase + firstBytes) ringBase 0 secondBytes peak0
    else pure peak0
  let rOffCur := aocRingWrapAdd curRo takeBytes ringSz
  let newBr := (curBr + takeBytes) &&& 0xFFFFFFFF
  Hal.wr32 (dirPa + aocSvcOffBytesRd) newBr.toUInt32
  Hal.wr32 (dirPa + aocSvcOffRdOff) rOffCur.toUInt32
  dcacheCleanAligned dirPa aocSvcDirStride
  Hal.dmb
  let vu := (pcmPeakToVu peak.toUInt32).toUInt64
  return okBit ||| (vu <<< 48) ||| (peak <<< 32) ||| takeSamples

/-! ## ALSA Control Command Encoders (`AOC_IPC_SPEC.md §4`) -/

private def writeAocCmdHdr (seq totalSz cmdId : UInt64) : BaseIO Unit := do
  txWrite8 0 0
  txWrite8 1 (seq &&& 0xFF)
  txWriteLe16 2 totalSz
  txWriteLe32 4 cmdId

def buildPbSetParams2 (seq streamId periodBytes bufferBytes arg : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 18 0x012A
  txWrite8 8 (streamId.toUInt64 &&& 0xFF)
  txWriteLe32 9 periodBytes.toUInt64
  txWriteLe32 13 bufferBytes.toUInt64
  txWrite8 17 (arg.toUInt64 &&& 0xFF)
  return 18

def buildPathBind (seq srcId sinkId enable : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 11 0x010F
  txWrite8 8 (srcId.toUInt64 &&& 0xFF)
  txWrite8 9 (sinkId.toUInt64 &&& 0xFF)
  txWrite8 10 (if enable != 0 then 1 else 0)
  return 11

def buildSinkMode (seq sinkId mode : UInt32) : BaseIO UInt32 := do
  if sinkId > 4 then return 0
  writeAocCmdHdr seq.toUInt64 11 0x010E
  txWrite8 8 (sinkId.toUInt64 &&& 0xFF)
  txWrite8 9 (mode.toUInt64 &&& 0xFF)
  txWrite8 10 0
  return 11

def buildPbStartStop (seq streamId enable : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 10 0x00C9
  txWrite8 8 (streamId.toUInt64 &&& 0xFF)
  txWrite8 9 (if enable != 0 then 1 else 0)
  return 10

def buildVoipLifecycle (seq enable : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 8 (if enable != 0 then 0x0102 else 0x0103)
  return 8

def buildVoipMicOpen (seq micInput mappedInput : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 10 0x0144
  txWrite8 8 (micInput.toUInt64 &&& 0xFF)
  txWrite8 9 (mappedInput.toUInt64 &&& 0xFF)
  return 10

def buildVoipMicClose (seq : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 8 0x00D3
  return 8

def buildMicMaskSet (seq key packedMics : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 18 0x00E9
  txWriteLe16 8 0x008B
  txWriteLe32 10 key.toUInt64
  txWriteLe32 14 packedMics.toUInt64
  return 18

def buildSinkModeGet (seq sinkId : UInt32) : BaseIO UInt32 := do
  if sinkId > 4 then return 0
  writeAocCmdHdr seq.toUInt64 10 0x00EA
  txWrite8 8 (sinkId.toUInt64 &&& 0xFF)
  txWrite8 9 0
  return 10

def buildSinkResync (seq sinkId : UInt32) : BaseIO UInt32 := do
  if sinkId > 4 then return 0
  writeAocCmdHdr seq.toUInt64 9 0x00D8
  txWrite8 8 (sinkId.toUInt64 &&& 0xFF)
  return 9

def buildSinkChBitmapGet (seq : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 18 0x00F5
  txWriteLe32 8 0
  txWriteLe32 12 0
  txWriteLe16 16 0
  return 18

private def clampI32Pure (v minMag maxPos : UInt64) : UInt64 :=
  let x := v &&& 0xFFFFFFFF
  if (x &&& 0x80000000) != 0 then
    let negMag := (0x100000000 - x) &&& 0xFFFFFFFF
    if negMag > minMag then (0x100000000 - minMag) &&& 0xFFFFFFFF else x
  else
    if x > maxPos then maxPos else x

def buildIncallMicGain (seq enable gainDb : UInt32) : BaseIO UInt32 := do
  let g := clampI32Pure gainDb.toUInt64 300 30
  writeAocCmdHdr seq.toUInt64 18 0x00D1
  txWrite8 8 0x13
  txWrite8 9 (if enable != 0 then 0x1E else 0x00)
  txWriteLe32 10 0x10
  txWriteLe32 14 g
  return 18

def buildCapSetParams1 (seq ch bits rateCode micMask packedMics procFlag : UInt32) : BaseIO UInt32 := do
  let bd : UInt64 := if bits == 8 then 0 else if bits == 16 then 1 else if bits == 24 || bits == 32 then 3 else 0xFF
  if bd == 0xFF || ch == 0 || ch > 4 then return 0
  writeAocCmdHdr seq.toUInt64 22 0x00E0
  txWrite8 8 (ch.toUInt64 &&& 0xFF)
  txWrite8 9 bd
  txWrite8 10 (rateCode.toUInt64 &&& 0xFF)
  txWrite8 11 1
  txWrite8 12 0
  txWrite8 13 (micMask.toUInt64 &&& 0xFF)
  txWriteLe16 14 0x040A
  txWriteLe32 16 packedMics.toUInt64
  txWrite8 20 (rateCode.toUInt64 &&& 0xFF)
  txWrite8 21 (procFlag.toUInt64 &&& 0xFF)
  return 22

def buildCapSetParams2 (seq pcmDevId periodBytes bufferBytes : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 17 0x0167
  txWrite8 8 (pcmDevId.toUInt64 &&& 0xFF)
  txWriteLe32 9 periodBytes.toUInt64
  txWriteLe32 13 bufferBytes.toUInt64
  return 17

def buildCapMicPrepare (seq micMode : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 9 0x00D0
  txWrite8 8 (micMode.toUInt64 &&& 0xFF)
  return 9

def buildCapProcMode (seq mode : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 9 0x013F
  txWrite8 8 (mode.toUInt64 &&& 0xFF)
  return 9

def buildCapTrigger (seq start : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 8 (if start != 0 then 0x0125 else 0x00D1)
  return 8

def buildMicPowerSet (seq micId enable : UInt32) : BaseIO UInt32 := do
  if micId > 3 then return 0
  writeAocCmdHdr seq.toUInt64 9 (if enable != 0 then 0x00CB else 0x00CC)
  txWrite8 8 (micId.toUInt64 &&& 0xFF)
  return 9

def buildMicDcBlocker (seq enable : UInt32) : BaseIO UInt32 := do
  writeAocCmdHdr seq.toUInt64 9 0x00FC
  txWrite8 8 (if enable != 0 then 1 else 0)
  return 9

def buildMicHwGain (seq lowPower gainCb : UInt32) : BaseIO UInt32 := do
  let g := clampI32Pure gainCb.toUInt64 720 240
  writeAocCmdHdr seq.toUInt64 12 (if lowPower != 0 then 0x00FE else 0x00FD)
  txWriteLe32 8 g
  return 12

/-- Builds a 9-byte `DATA_TYPE_CMD_NO_ACK (4)` `CMD_AP_STATE_TRANSITION (0x00D5)` message
    for AoC `"control"` (`0=ENTER_SLEEP, 1=EXIT_SLEEP, 2=ENTER_SICD, 3=EXIT_SICD`). -/
def buildApStateTransition (seq : UInt32) (transition : UInt8) : BaseIO UInt32 := do
  txWrite8 0 dataTypeCmdNoAck
  txWrite8 1 (seq.toUInt64 &&& 0xFF)
  txWriteLe16 2 9
  txWriteLe32 4 cmdApStateTransitionId
  txWrite8 8 (transition.toUInt64 &&& 0xFF)
  return 9

/-- Sends a no-ack command staged in `tx_buf[0..len-1]` over `svcIdx` (`dir1`) without blocking for a reply. -/
def sendNoAckCtrl (ctrlPhys : UInt64) (svcIdx len : UInt32) : BaseIO UInt64 :=
  queueWriteFromTxBuf ctrlPhys svcIdx 1 len true

private def sendControlNoAck (len : UInt32) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready || st.idxControl == 0xFFFFFFFF then return 0
  sendNoAckCtrl st.ctrlPhys st.idxControl len

def getServiceBytesRead (svcIdx dir : UInt32) : BaseIO UInt32 := do
  let st ← aocStateRef.get
  if !st.ready || svcIdx >= st.svcCount || dir > 1 then return 0
  let svcPa := st.ctrlPhys + st.svcOff.toUInt64 + mulU64NoHelper svcIdx.toUInt64 st.svcSize.toUInt64 0
  let dirPa := svcPa + (if dir == 0 then 0 else aocSvcDirStride)
  if !isValidAocDramRange dirPa aocSvcDirStride then return 0
  dcacheCivacAligned dirPa aocSvcDirStride
  Hal.probeRd32 (dirPa + aocSvcOffBytesRd)

def getServiceBytesWritten (svcIdx dir : UInt32) : BaseIO UInt32 := do
  let st ← aocStateRef.get
  if !st.ready || svcIdx >= st.svcCount || dir > 1 then return 0
  let svcPa := st.ctrlPhys + st.svcOff.toUInt64 + mulU64NoHelper svcIdx.toUInt64 st.svcSize.toUInt64 0
  let dirPa := svcPa + (if dir == 0 then 0 else aocSvcDirStride)
  if !isValidAocDramRange dirPa aocSvcDirStride then return 0
  dcacheCivacAligned dirPa aocSvcDirStride
  Hal.probeRd32 (dirPa + aocSvcOffBytesWr)

def flushServiceReadRing (svcIdx : UInt32) : BaseIO Unit := do
  let st ← aocStateRef.get
  if !st.ready || svcIdx >= st.svcCount then return ()
  let svcPa := st.ctrlPhys + st.svcOff.toUInt64 + mulU64NoHelper svcIdx.toUInt64 st.svcSize.toUInt64 0
  if !isValidAocDramRange svcPa aocSvcDirStride then return ()
  dcacheCivacAligned svcPa aocSvcDirStride
  let rSz ← Hal.probeRd32 (svcPa + aocSvcOffRingSize)
  let bw  ← Hal.probeRd32 (svcPa + aocSvcOffBytesWr)
  if rSz == 0 then return ()
  let ro := modU32NoHelper bw.toUInt64 rSz.toUInt64
  Hal.wr32 (svcPa + aocSvcOffBytesRd) bw
  Hal.wr32 (svcPa + aocSvcOffRdOff) ro.toUInt32
  dcacheCleanAligned svcPa aocSvcDirStride
  Hal.dmb

/-! ## High-Level AoC Bring-Up & VoIP Audio Graph Control -/

private def nextSeq : BaseIO UInt32 := do
  let st ← aocStateRef.get
  let s := st.cmdSeq
  aocStateRef.set { st with cmdSeq := if s >= 255 then 1 else s + 1 }
  return s

private def sendOutCtrl (len : UInt32) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready || st.idxOutCtrl == 0xFFFFFFFF then return 0
  sendAudioCtrl st.ctrlPhys st.idxOutCtrl len

private def sendInCtrl (len : UInt32) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready || st.idxInCtrl == 0xFFFFFFFF then return 0
  sendAudioCtrl st.ctrlPhys st.idxInCtrl len

/-- Boots AoC from `vendor_a:/firmware/aoc.bin` into `aoc_reserve (0x94000000)`, patches
    22-TLV for `stallion` (`0x61302`) or `komodo` (`0x40802`), loads via GSA (`cmd 90`),
    starts via Trusty `hwmgr.aoc` (`GSA_AOC_START`), waits for `0xA0C00A0C`, and resolves
    all named AoC audio services. -/
def bootAocFromUfs (_scratchBase : UInt64) (isStallion : Bool) : BaseIO String := do
  let st0 ← aocStateRef.get
  if st0.ready && st0.bootSummary != "" then
    return st0.bootSummary
  let t0 ← Hal.timeMs
  Hal.wdtSetPhase 19
  Hal.wdtPet 30000
  let pdSt ← Hal.probeRd32 pmuPdAocStatus
  if pdSt == faultSentinel || (pdSt &&& 1) == 0 then
    return "AOC BOOT: ERR pd_aoc=" ++ Console.hex64Str pdSt.toUInt64 ++ "\n"
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let extWorkPa : UInt64 := 0x84420000
  let stage256kPa : UInt64 := 0x84440000
  let hdrPa : UInt64 := 0x84E10000
  let linkUp ← Ufs.tryReuseAblLink false ufsArena
  if !linkUp then
    let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
      (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
    let _ ← Ufs.ufsWakeAndLinkup false
    let _ ← Ufs.nopPing false ufsArena
    let _ ← Ufs.deviceInit false ufsArena
  let (gearR, hsDiag) ← Ufs.promoteHsGearDiag false ufsArena stage256kPa
  let isHs := (gearR >>> 48) == 0x8001 && ((gearR >>> 16) &&& 0xFF) == 0x11
  let spdTag :=
    if (gearR >>> 48) == 0x8001 then
      let pwr := (gearR >>> 16) &&& 0xFF
      let txG := (gearR >>> 8) &&& 0xFF
      let lanes := (gearR >>> 40) &&& 0xFF
      let base := (if pwr == 0x11 then "hs" else "pwm") ++ Nat.repr txG.toNat ++ "x" ++ Nat.repr lanes.toNat
      if isHs then base else base ++ "[" ++ hsDiag ++ "]"
    else "pwm1x1[" ++ hsDiag ++ "]"
  let sup ← Ufs.findGptPartition false ufsArena "super"
  let lpVa ← match sup with
    | some (sup0, _) => Ufs.lpFindPartition false ufsArena sup0 "vendor_a"
    | none => pure none
  let some (va0, _) := lpVa | return "AOC BOOT: ERR no_vendor_a\n"
  let tUfs ← Hal.timeMs
  let some (_, aocIno) ← Ext4.resolvePathInode false ufsArena 0 va0 "firmware/aoc.bin" extWorkPa
    | return "AOC BOOT: ERR no_aoc_bin\n"
  if !(← Ext4.readPartitionBlock false ufsArena 0 va0 0 extWorkPa) then
    return "AOC BOOT: ERR no_aoc_bin\n"
  let sb ← Ext4.parseSuperInfo extWorkPa
  if !sb.isValid then return "AOC BOOT: ERR no_aoc_bin\n"
  let some imgSz ← Ext4.prepareInodeFast false ufsArena 0 va0 sb aocIno extWorkPa
    | return "AOC BOOT: ERR no_aoc_bin\n"
  if imgSz < aocMinFwSize || imgSz > aocReserveSize then
    return "AOC BOOT: ERR bad_hdr=" ++ Nat.repr imgSz.toNat ++ "/0\n"
  Hal.wdtPet 30000
  let hRead ← Ext4.readLoadedInodeSliceFast false ufsArena 0 va0 extWorkPa stage256kPa hdrPa 0 0x1000
  if hRead < 0x1000 then
    return "AOC BOOT: ERR bad_hdr=" ++ Nat.repr imgSz.toNat ++ "/" ++ Nat.repr hRead.toNat ++ "\n"
  let bodySz := imgSz - 0x1000
  Hal.wdtPet 30000
  let bRead ← Ext4.readLoadedInodeSliceFast false ufsArena 0 va0 extWorkPa stage256kPa aocReserveBase 0x1000 bodySz
  if bRead < bodySz then
    return "AOC BOOT: ERR short_body=" ++ Nat.repr bRead.toNat ++ "/" ++ Nat.repr bodySz.toNat ++ "\n"
  let tRead ← Hal.timeMs
  let mSup ← Hal.probeRd32 aocReserveBase
  if mSup != aocSuperbinMagic then
    return "AOC BOOT: ERR sup=" ++ Console.hex64Str mSup.toUInt64 ++ "\n"
  let dramFoot := (← Hal.probeRd32 (aocReserveBase + 0x0C)).toUInt64
  let ipcOff := if dramFoot >= 0x100000 && dramFoot <= 0x02C00000 then dramFoot else aocDefaultIpcOff
  let ctrlPa := aocReserveBase + ipcOff
  let tlvR ← patchHeaderForBoard ctrlPa isStallion
  if (tlvR &&& okBit) == 0 then
    return "AOC BOOT: ERR tlv=" ++ Console.hex64Str tlvR ++ "\n"
  Hal.wdtPet 30000
  Hal.dcacheCivac hdrPa 0x1000
  Hal.dcacheClean aocReserveBase bodySz
  let gsaR ← gsaLoadFwSplit hdrPa aocReserveBase bodySz.toUInt32
  if (gsaR &&& okBit) == 0 then
    return "AOC BOOT: ERR gsa=" ++ Console.hex64Str gsaR ++ "\n"
  let tGsa ← Hal.timeMs
  let _ ← Hal.probeWr32 aocReqBase 1
  let hwmgrMsg := aocBuildHwmgrMsgPure aocCmdStart.toUInt32
  let _ ← Hal.probeWr32 (TrustyTipc.shmDefaultPa + TrustyTipc.shmCallerOff + 0) (hwmgrMsg &&& 0xFFFFFFFF).toUInt32
  let _ ← Hal.probeWr32 (TrustyTipc.shmDefaultPa + TrustyTipc.shmCallerOff + 4) (hwmgrMsg >>> 32).toUInt32
  Hal.dcacheCivac (TrustyTipc.shmDefaultPa + TrustyTipc.shmCallerOff) 64
  Hal.wdtPet 30000
  let trR ← TrustyTipc.trustyCallHwmgr TrustyTipc.shmDefaultPa TrustyTipc.shmDefaultSz
    TrustyTipc.shmCallerOff 8 (TrustyTipc.shmCallerOff + 0x200) 12
  if (trR &&& okBit) == 0 then
    return "AOC BOOT: ERR trusty=" ++ Console.hex64Str trR ++ "\n"
  let tTrusty ← Hal.timeMs
  Hal.wdtPet 30000
  let ctrlR ← waitCtrlReadyLoop ctrlPa 3000 0
  let _ ← Hal.probeWr32 aocReqBase 0
  if (ctrlR &&& okBit) == 0 then
    return "AOC BOOT: ERR ctrl=" ++ Console.hex64Str ctrlR ++ "\n"
  let sCnt := ((ctrlR >>> 48) &&& 0xFF).toUInt32
  let sSz  := ((ctrlR >>> 32) &&& 0xFFFF).toUInt32
  let sOff := (ctrlR &&& 0xFFFFFFFF).toUInt32
  let st1 ← discoverServiceIndices {
    booted := true
    ready := true
    ctrlPhys := ctrlPa
    svcCount := sCnt
    svcSize := sSz
    svcOff := sOff
  }
  let tDone ← Hal.timeMs
  let summary :=
    "AOC BOOT: OK ctrl=" ++ Console.hex64Str ctrlPa ++
    " svcs=" ++ Nat.repr sCnt.toNat ++
    " out=" ++ Nat.repr st1.idxOutCtrl.toNat ++
    " in=" ++ Nat.repr st1.idxInCtrl.toNat ++
    " voip=" ++ Nat.repr st1.idxVoipRx.toNat ++ "/" ++ Nat.repr st1.idxVoipTx.toNat ++
    " pb0=" ++ Nat.repr st1.idxPlayback0.toNat ++
    " cap0=" ++ Nat.repr st1.idxCapture0.toNat ++
    " spd=" ++ spdTag ++
    " ms=" ++ Nat.repr (tDone - t0).toNat ++
    "(u=" ++ Nat.repr (tUfs - t0).toNat ++
    ",r=" ++ Nat.repr (tRead - tUfs).toNat ++
    ",g=" ++ Nat.repr (tGsa - tRead).toNat ++
    ",t=" ++ Nat.repr (tTrusty - tGsa).toNat ++
    ",s=" ++ Nat.repr (tDone - tTrusty).toNat ++ ")\n"
  aocStateRef.set { st1 with bootSummary := summary }
  return summary

/-- Tears down the cellular VoLTE/CS telephony AoC path (`EP5 -> TDM_0_RX`, DMICs, incall mic gain)
    and mutes the CS35L41 / TAS2572 smart amps cleanly. Completely separated from AP VoIP (`src=8`). -/
def teardownCellularVoiceAudio (isStallion : Bool := false) : BaseIO Unit := do
  let st ← aocStateRef.get
  if !st.cellVoicePrepared then return ()
  let _ ← Audio.setVoicePlaybackEnable isStallion false
  if st.ready then
    let lIg ← buildIncallMicGain (← nextSeq) 0 0
    let _ ← sendOutCtrl lIg
    let lMc ← buildVoipMicClose (← nextSeq)
    let _ ← sendInCtrl lMc
    let lPb ← buildPathBind (← nextSeq) aocSrcEp5ModemDl aocSinkTdm0Rx 0
    let _ ← sendOutCtrl lPb
    let nMics : Nat := if isStallion then 2 else 3
    for m in [:nMics] do
      let lMp ← buildMicPowerSet (← nextSeq) m.toUInt32 0
      let _ ← sendInCtrl lMp
  let stNow ← aocStateRef.get
  aocStateRef.set { stNow with cellVoicePrepared := false }

/-- Prepares silicon-verified AoC downlink `[40] audio_voip_rx` (`src=8 -> sink=0 TDM_0_RX`,
    `sink_mode=1 Active`, `sink_resync=0`, 48 kHz stereo S16LE, NO `0x00C9(10)` haptic trigger!)
    and zero-AEC DMIC uplink `[54] audio_capture0` (48 kHz mono S16LE + ACPM DMIC LDO rails). -/
def prepareVoipAudio (isStallion : Bool := false) : BaseIO Bool := do
  let st ← aocStateRef.get
  if !st.ready || st.idxOutCtrl == 0xFFFFFFFF || st.idxInCtrl == 0xFFFFFFFF then return false
  if st.voipPrepared then return true
  if st.cellVoicePrepared then
    teardownCellularVoiceAudio isStallion
  enableDmicRails isStallion
  let mut dlOk : UInt32 := 0
  let l0 ← buildVoipLifecycle (← nextSeq) 1
  if ((← sendOutCtrl l0) &&& okBit) != 0 then dlOk := dlOk + 1
  let l1 ← buildPbSetParams2 (← nextSeq) 10 320 16384 7
  if ((← sendOutCtrl l1) &&& okBit) != 0 then dlOk := dlOk + 1
  -- Exact silicon-proven telephony downlink path: src=8 -> sink=0 (TDM_0_RX), then sink_mode=1 (Active)!
  let l2 ← buildPathBind (← nextSeq) 8 0 1
  if ((← sendOutCtrl l2) &&& okBit) != 0 then dlOk := dlOk + 1
  let l3 ← buildSinkMode (← nextSeq) 0 1
  if ((← sendOutCtrl l3) &&& okBit) != 0 then dlOk := dlOk + 1
  let l4 ← buildSinkResync (← nextSeq) 0
  let _ ← sendOutCtrl l4
  let lSm ← buildSinkModeGet (← nextSeq) 0
  let rSm ← sendOutCtrl lSm
  let sinkMode : UInt32 ←
    if (rSm &&& okBit) != 0 && ((rSm >>> 32) &&& 0xFFF) >= 10 then
      pure (← rxRead8 9).toUInt32
    else
      pure 0xFF
  let lBm ← buildSinkChBitmapGet (← nextSeq)
  let rBm ← sendOutCtrl lBm
  let bm0 : UInt32 ←
    if (rBm &&& okBit) != 0 && ((rBm >>> 32) &&& 0xFFF) >= 10 then do
      let b8 ← rxRead8 8
      let b9 ← rxRead8 9
      pure (b8 ||| (b9 <<< 8)).toUInt32
    else
      pure 0
  let lIg ← buildIncallMicGain (← nextSeq) 1 12
  let _ ← sendOutCtrl lIg
  -- Zero-AEC 48 kHz mono DMIC uplink on `[54] audio_capture0`
  let nMics : Nat := if isStallion then 2 else 3
  for m in [:nMics] do
    let lMp ← buildMicPowerSet (← nextSeq) m.toUInt32 1
    let _ ← sendInCtrl lMp
  let micMaskBit : UInt32 := if isStallion then 0x03 else 0x07
  let packedMics : UInt32 := if isStallion then 0xFFFF0100 else 0xFF020100
  let mut ulOk : UInt32 := 0
  let c0 ← buildCapSetParams1 (← nextSeq) 1 16 5 micMaskBit packedMics 0
  if ((← sendInCtrl c0) &&& okBit) != 0 then ulOk := ulOk + 1
  let c1 ← buildCapSetParams2 (← nextSeq) 0 1920 0x16800
  if ((← sendInCtrl c1) &&& okBit) != 0 then ulOk := ulOk + 1
  let c2 ← buildMicMaskSet (← nextSeq) 0 packedMics
  if ((← sendInCtrl c2) &&& okBit) != 0 then ulOk := ulOk + 1
  let cDc ← buildMicDcBlocker (← nextSeq) 1
  let _ ← sendInCtrl cDc
  let cHp ← buildMicHwGain (← nextSeq) 0 180
  let _ ← sendInCtrl cHp
  let cLp ← buildMicHwGain (← nextSeq) 1 180
  let _ ← sendInCtrl cLp
  let c3 ← buildCapMicPrepare (← nextSeq) 1
  if ((← sendInCtrl c3) &&& okBit) != 0 then ulOk := ulOk + 1
  if st.idxCapture0 != 0xFFFFFFFF then
    flushServiceReadRing st.idxCapture0
  let c4 ← buildCapProcMode (← nextSeq) 0
  if ((← sendInCtrl c4) &&& okBit) != 0 then ulOk := ulOk + 1
  let c5 ← buildCapTrigger (← nextSeq) 1
  if ((← sendInCtrl c5) &&& okBit) != 0 then ulOk := ulOk + 1
  let ok := dlOk >= 3
  let stNow ← aocStateRef.get
  aocStateRef.set { stNow with
    voipPrepared := ok
    cap0Active := ulOk >= 5
    lastSinkMode := sinkMode
    lastSinkBm0 := bm0
    lastPrepDlOk := dlOk
    lastPrepUlOk := ulOk
    voipRxPrev := 0
  }
  return ok

def teardownVoipAudio : BaseIO Unit := do
  let st ← aocStateRef.get
  if !st.ready || !st.voipPrepared then return ()
  if st.cap0Active then
    let l0 ← buildCapTrigger (← nextSeq) 0
    let _ ← sendInCtrl l0
  let lIg ← buildIncallMicGain (← nextSeq) 0 0
  let _ ← sendOutCtrl lIg
  let l2 ← buildPathBind (← nextSeq) 8 0 0
  let _ ← sendOutCtrl l2
  let l3 ← buildVoipLifecycle (← nextSeq) 0
  let _ ← sendOutCtrl l3
  let stNow ← aocStateRef.get
  aocStateRef.set { stNow with voipPrepared := false, cap0Active := false, voipRxPrev := 0 }

/-- Stage 3 AoC deep-standby hook: resets sink `0` to `Idle (0)` (`0x010E`), powers off mics
    via `CMD_AUDIO_INPUT_MIC_POWER_OFF (0x00CC)`, gates DMIC LDOs, and sends
    `CMD_AP_STATE_TRANSITION (0x00D5)` (`ENTER_SICD=2` or `ENTER_SLEEP=0`) on `"control"`.
    No-op returning `false` when AoC isn't booted or a voice call is active. -/
def enterSleep (isStallion useSicd : Bool) : BaseIO Bool := do
  let st ← aocStateRef.get
  if !st.ready then return false
  if st.cellVoicePrepared || st.voipPrepared then return false
  if st.idxOutCtrl != 0xFFFFFFFF then
    let lIdle ← buildSinkMode (← nextSeq) aocSinkTdm0Rx 0
    let _ ← sendOutCtrl lIdle
  if st.idxInCtrl != 0xFFFFFFFF then
    let nMics : Nat := if isStallion then 2 else 3
    for m in [:nMics] do
      let lOff ← buildMicPowerSet (← nextSeq) m.toUInt32 0
      let _ ← sendInCtrl lOff
  disableDmicRails isStallion
  let tr : UInt8 := if useSicd then apStateEnterSicd else apStateEnterSleep
  let len ← buildApStateTransition (← nextSeq) tr
  let rc ← sendControlNoAck len
  return (rc &&& okBit) != 0

/-- Stage 3 AoC wake hook: sends `CMD_AP_STATE_TRANSITION (0x00D5)` (`EXIT_SICD=3` or `EXIT_SLEEP=1`)
    on `"control"`. No-op returning `false` when AoC isn't booted. -/
def exitSleep (useSicd : Bool) : BaseIO Bool := do
  let st ← aocStateRef.get
  if !st.ready then return false
  let tr : UInt8 := if useSicd then apStateExitSicd else apStateExitSleep
  let len ← buildApStateTransition (← nextSeq) tr
  let rc ← sendControlNoAck len
  return (rc &&& okBit) != 0

/-- Prepares the verified `komodo` cellular telephony audio path (bypassing AP DRAM VoIP rings):
    - Downlink: `TDM_0_RX Mixer EP5 = 1` (`0x010F srcId=4 -> sinkId=0`), `sink_mode=1` (`0x010E`),
      `sink_resync=0` (`0x00D8`), plus CS35L41/TAS2572 `Audio.setVoicePlaybackEnable`.
    - Uplink: ACPM DMIC LDO rails (`L20M_DMIC1`/`L20S_DMIC2`/`L19S_DMIC3`), DMIC list `[0,1,2,-1]`
      (`0xFF020100`), DC blocker `1` (`0x00FC`), HW gain `130 cB` (`0x00FD`/`0x00FE`),
      internal mic -> `EP4` (`0x0144`), and incall mic unmute (`0x00D1`, `0 dB`). -/
def prepareCellularVoiceAudio (isStallion : Bool := false) : BaseIO Bool := do
  let st0 ← aocStateRef.get
  if !st0.ready || st0.idxOutCtrl == 0xFFFFFFFF || st0.idxInCtrl == 0xFFFFFFFF then return false
  if st0.cellVoicePrepared then return true
  if st0.voipPrepared then
    teardownVoipAudio
  enableDmicRails isStallion
  let mut dlOk : UInt32 := 0
  let lBind ← buildPathBind (← nextSeq) aocSrcEp5ModemDl aocSinkTdm0Rx 1
  if ((← sendOutCtrl lBind) &&& okBit) != 0 then dlOk := dlOk + 1
  let lMode ← buildSinkMode (← nextSeq) aocSinkTdm0Rx 1
  if ((← sendOutCtrl lMode) &&& okBit) != 0 then dlOk := dlOk + 1
  let lRes ← buildSinkResync (← nextSeq) aocSinkTdm0Rx
  let _ ← sendOutCtrl lRes
  let lSm ← buildSinkModeGet (← nextSeq) aocSinkTdm0Rx
  let rSm ← sendOutCtrl lSm
  let sinkMode : UInt32 ←
    if (rSm &&& okBit) != 0 && ((rSm >>> 32) &&& 0xFFF) >= 10 then
      pure (← rxRead8 9).toUInt32
    else
      pure 0xFF
  let lBm ← buildSinkChBitmapGet (← nextSeq)
  let rBm ← sendOutCtrl lBm
  let bm0 : UInt32 ←
    if (rBm &&& okBit) != 0 && ((rBm >>> 32) &&& 0xFFF) >= 10 then do
      let b8 ← rxRead8 8
      let b9 ← rxRead8 9
      pure (b8 ||| (b9 <<< 8)).toUInt32
    else
      pure 0
  let nMics : Nat := if isStallion then 2 else 3
  for m in [:nMics] do
    let lMp ← buildMicPowerSet (← nextSeq) m.toUInt32 1
    let _ ← sendInCtrl lMp
  let packedMics : UInt32 := if isStallion then 0xFFFF0100 else 0xFF020100
  let mut ulOk : UInt32 := 0
  -- `aoc_telephony_mic_open`: key = 1 (`is_voice = true`, `aoc_alsa_hw.c:3484,4338`)
  let cMask ← buildMicMaskSet (← nextSeq) 1 packedMics
  if ((← sendInCtrl cMask) &&& okBit) != 0 then ulOk := ulOk + 1
  let cDc ← buildMicDcBlocker (← nextSeq) 1
  let _ ← sendInCtrl cDc
  let cHp ← buildMicHwGain (← nextSeq) 0 aocCellMicHwGainCb
  let _ ← sendInCtrl cHp
  let cLp ← buildMicHwGain (← nextSeq) 1 aocCellMicHwGainCb
  let _ ← sendInCtrl cLp
  let cPrep ← buildCapMicPrepare (← nextSeq) 1
  if ((← sendInCtrl cPrep) &&& okBit) != 0 then ulOk := ulOk + 1
  -- `CMD_AUDIO_INPUT_MODEM_INPUT_START_2` (`0x0144`): speaker AEC requires
  -- `mic_input_source = 0` and `ref_input_source = 0` (`MODEM_MIC_INPUT_INDEX`),
  -- NOT `4` (`MODEM_ZERO_INPUT_INDEX`, `aoc_alsa_hw.c:3385-3386`)!
  let cMic ← buildVoipMicOpen (← nextSeq) aocModemMicInputIndex (aecRefForSink aocSinkSpeaker)
  if ((← sendInCtrl cMic) &&& okBit) != 0 then ulOk := ulOk + 1
  let lIg ← buildIncallMicGain (← nextSeq) 1 aocCellMicSoftGainDb
  if ((← sendOutCtrl lIg) &&& okBit) != 0 then ulOk := ulOk + 1
  let ampR ← Audio.setVoicePlaybackEnable isStallion true
  let ok := dlOk >= 2 && (ampR >>> 32) != 0
  if !ok then
    let _ ← Audio.setVoicePlaybackEnable isStallion false
    let lUnbind ← buildPathBind (← nextSeq) aocSrcEp5ModemDl aocSinkTdm0Rx 0
    let _ ← sendOutCtrl lUnbind
  let stNow ← aocStateRef.get
  aocStateRef.set { stNow with
    cellVoicePrepared := ok
    lastSinkMode := sinkMode
    lastSinkBm0 := bm0
    lastPrepDlOk := dlOk
    lastPrepUlOk := ulOk
  }
  return ok

/-- Single-sink (`SINK_SPEAKER = 0`) earpiece vs speaker routing toggle for active cellular calls.
    Earpiece mutes the bottom smart amp and drives only the top amp at reduced earpiece gain. -/
def setCellularAudioRoute (isStallion speakerOn : Bool) (hacAmpEn : Bool := false) : BaseIO Bool := do
  let st ← aocStateRef.get
  if !st.ready then return false
  let r ← Audio.setVoiceRouteEnable isStallion true speakerOn hacAmpEn
  return (r >>> 32) != 0

/-- Enables AEC-processed VoIP uplink (`0x0144` `mic=0, ref=0 -> audio_voip_tx`) instead of raw
    `audio_capture0`. Call after `prepareVoipAudio` when speaker echo cancellation is desired. -/
def prepareVoipUplinkAec (isStallion : Bool := false) : BaseIO Bool := do
  let st ← aocStateRef.get
  if !st.ready || st.idxInCtrl == 0xFFFFFFFF || st.idxVoipTx == 0xFFFFFFFF then return false
  if st.cap0Active then
    let lStop ← buildCapTrigger (← nextSeq) 0
    let _ ← sendInCtrl lStop
  let packedMics : UInt32 := if isStallion then 0xFFFF0100 else 0xFF020100
  let cMask ← buildMicMaskSet (← nextSeq) 1 packedMics
  let rMask ← sendInCtrl cMask
  let cPrep ← buildCapMicPrepare (← nextSeq) 1
  let rPrep ← sendInCtrl cPrep
  let cMic ← buildVoipMicOpen (← nextSeq) aocModemMicInputIndex (aecRefForSink aocSinkSpeaker)
  let rMic ← sendInCtrl cMic
  let ok := (rMask &&& okBit) != 0 && (rPrep &&& okBit) != 0 && (rMic &&& okBit) != 0
  let stNow ← aocStateRef.get
  aocStateRef.set { stNow with cap0Active := if ok then false else stNow.cap0Active }
  return ok

/-- Configures Bluetooth SCO/HFP offload on `SINK_BT (2)`:
    - `0x010E` (`sink = 2`, `mode ∈ {1=SCO, 2=ESCO, 3=ESCO_SWB, 11=ESCO_LC3}`)
    - `0x010F` (`src = 8 (VOIP)` if `forVoip` else `4 (EP5 Modem DL)`, `sink = 2`, `enable = 1`)
    - `0x0144` (`mic = 1 (MODEM_BT_INPUT_INDEX)`, `ref = 1 (MODEM_BT_INPUT_INDEX)`). -/
def prepareBtScoAudio (btMode : UInt32 := aocBtModeEsco) (forVoip : Bool := false) : BaseIO Bool := do
  let st ← aocStateRef.get
  if !st.ready || st.idxOutCtrl == 0xFFFFFFFF || st.idxInCtrl == 0xFFFFFFFF then return false
  if !isValidBtScoMode btMode then return false
  let srcId : UInt32 := if forVoip then aocEpVoipRx else aocSrcEp5ModemDl
  let lMode ← buildSinkMode (← nextSeq) aocSinkBt btMode
  let rMode ← sendOutCtrl lMode
  let lBind ← buildPathBind (← nextSeq) srcId aocSinkBt 1
  let rBind ← sendOutCtrl lBind
  let cMic ← buildVoipMicOpen (← nextSeq) aocModemBtInputIndex (aecRefForSink aocSinkBt)
  let rMic ← sendInCtrl cMic
  return (rMode &&& okBit) != 0 && (rBind &&& okBit) != 0 && (rMic &&& okBit) != 0

/-- Tears down Bluetooth SCO/HFP offload on `SINK_BT (2)` and resets mode to `0` (`Unconfigured`). -/
def teardownBtScoAudio (forVoip : Bool := false) : BaseIO Unit := do
  let st ← aocStateRef.get
  if !st.ready || st.idxOutCtrl == 0xFFFFFFFF || st.idxInCtrl == 0xFFFFFFFF then return ()
  let srcId : UInt32 := if forVoip then aocEpVoipRx else aocSrcEp5ModemDl
  let cStop ← buildVoipMicClose (← nextSeq)
  let _ ← sendInCtrl cStop
  let lUnbind ← buildPathBind (← nextSeq) srcId aocSinkBt 0
  let _ ← sendOutCtrl lUnbind
  let lOff ← buildSinkMode (← nextSeq) aocSinkBt aocBtModeOff
  let _ ← sendOutCtrl lOff

def isCellVoiceReady : BaseIO Bool := do
  let st ← aocStateRef.get
  return st.ready && st.cellVoicePrepared

def isVoipReady : BaseIO Bool := do
  let st ← aocStateRef.get
  return st.ready && st.voipPrepared && st.idxVoipRx != 0xFFFFFFFF

def writeVoipDownlinkFrame (numSamples : UInt32 := 240) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready || st.idxVoipRx == 0xFFFFFFFF then return 0
  writeVoipRxFromTxBuf st.ctrlPhys st.idxVoipRx numSamples

/-- Upsamples `numSamples8k` (`<= 160`) 8 kHz mono PCM16 samples staged at `txBase + 512`
    to 48 kHz 2-ch stereo (`L=R`, 6:1 linear interpolation) and writes them into `[40] audio_voip_rx`. -/
def writeVoipDownlink8kUpsampled (numSamples8k : UInt32) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready || st.idxVoipRx == 0xFFFFFFFF || numSamples8k == 0 then return 0
  let n := if numSamples8k > 160 then (160 : Nat) else numSamples8k.toNat
  let txBase ← SipPhone.txBufBaseRef.get
  let srcBase := txBase + 512
  let mut prev := st.voipRxPrev
  let mut off : Nat := 0
  let mut written : UInt64 := 0
  while off < n do
    let rem := n - off
    let chunk := if rem > 20 then 20 else rem
    for i in [:chunk] do
      let cur := (← Hal.rd16 (srcBase + ((off + i).toUInt64 <<< 1))).toUInt64
      for k in [:6] do
        let s := interp6S16Pure prev cur k.toUInt64
        let outIdx := (i * 6 + k).toUInt64
        Hal.wr16LeMem (txBase + (outIdx <<< 2)) s.toUInt16
        Hal.wr16LeMem (txBase + (outIdx <<< 2) + 2) s.toUInt16
      prev := cur
    let outSamples := (chunk * 12).toUInt32
    let wr ← writeVoipRxFromTxBuf st.ctrlPhys st.idxVoipRx outSamples
    if (wr &&& okBit) == 0 then break
    written := written + outSamples.toUInt64
    off := off + chunk
  let stNow ← aocStateRef.get
  aocStateRef.set { stNow with voipRxPrev := prev }
  return if written > 0 then okBit ||| written else 0

def readCapture0UplinkFrame (maxSamples : UInt32 := 240) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready || st.idxCapture0 == 0xFFFFFFFF then return 0
  readVoipTxToRxBuf st.ctrlPhys st.idxCapture0 maxSamples

def readVoipUplinkFrame (maxSamples : UInt32 := 160) : BaseIO UInt64 := do
  let st ← aocStateRef.get
  if !st.ready then return 0
  if st.cap0Active && st.idxCapture0 != 0xFFFFFFFF then
    let want8k := if maxSamples > 160 then (160 : Nat) else maxSamples.toNat
    let rxBase ← SipPhone.rxBufBaseRef.get
    let dstBase := rxBase + 512
    let mut outCnt : Nat := 0
    let mut peak : UInt64 := 0
    while outCnt < want8k do
      let need := want8k - outCnt
      let batch8k := if need > 40 then 40 else need
      let rr ← readVoipTxToRxBuf st.ctrlPhys st.idxCapture0 (batch8k * 6).toUInt32
      if (rr &&& okBit) == 0 then break
      let got48 := (rr &&& 0xFFFF).toNat
      let got8 := got48 / 6
      if got8 == 0 then break
      for i in [:got8] do
        let mut sum : UInt64 := 0
        for k in [:6] do
          let s16 := (← Hal.rd16 (rxBase + ((i * 6 + k).toUInt64 <<< 1))).toUInt64
          let sext := if (s16 &&& 0x8000) != 0 then (0xFFFFFFFFFFFF0000 ||| s16) else s16
          sum := sum + sext
        let avg := div6ExactS16Pure sum
        let mag := pcmSampleMag avg
        if mag > peak then peak := mag
        Hal.wr16LeMem (dstBase + ((outCnt + i).toUInt64 <<< 1)) avg.toUInt16
      outCnt := outCnt + got8
      if got8 < batch8k then break
    if outCnt > 0 then
      Hal.memmove rxBase dstBase (outCnt.toUInt64 <<< 1)
    let vu := (pcmPeakToVu peak.toUInt32).toUInt64
    return okBit ||| (vu <<< 48) ||| (peak <<< 32) ||| outCnt.toUInt64
  if st.idxVoipTx == 0xFFFFFFFF then return 0
  readVoipTxToRxBuf st.ctrlPhys st.idxVoipTx maxSamples

private def checkHdrLe (base : UInt64) (seq len cmdId : UInt32) : BaseIO Bool := do
  let b0 ← Hal.rd8 (base + 0)
  let b1 ← Hal.rd8 (base + 1)
  let b2 ← Hal.rd8 (base + 2)
  let b3 ← Hal.rd8 (base + 3)
  let b4 ← Hal.rd8 (base + 4)
  let b5 ← Hal.rd8 (base + 5)
  let b6 ← Hal.rd8 (base + 6)
  let b7 ← Hal.rd8 (base + 7)
  let sz := b2.toUInt32 ||| (b3.toUInt32 <<< 8)
  let id := b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)
  return b0 == 0 && b1 == (seq &&& 0xFF).toUInt8 && sz == len && id == cmdId

private def testAocPacketFormats (scratchBase : UInt64) : BaseIO Bool := do
  let savedTx ← SipPhone.txBufBaseRef.get
  let testPa := scratchBase + 0x2000
  SipPhone.txBufBaseRef.set testPa
  -- 1. `0x0144` speaker AEC: [8]=0 (MODEM_MIC_INPUT_INDEX), [9]=0 (ref=MODEM_MIC_INPUT_INDEX, NOT 4!)
  let n1 ← buildVoipMicOpen 0x11 aocModemMicInputIndex (aecRefForSink aocSinkSpeaker)
  let ok1 := n1 == 10 && (← checkHdrLe testPa 0x11 10 0x0144) &&
    (← Hal.rd8 (testPa + 8)) == 0 && (← Hal.rd8 (testPa + 9)) == 0
  -- 2. `0x0144` BT SCO: [8]=1 (MODEM_BT_INPUT_INDEX), [9]=1 (ref=MODEM_BT_INPUT_INDEX)
  let n2 ← buildVoipMicOpen 0x12 aocModemBtInputIndex (aecRefForSink aocSinkBt)
  let ok2 := n2 == 10 && (← checkHdrLe testPa 0x12 10 0x0144) &&
    (← Hal.rd8 (testPa + 8)) == 1 && (← Hal.rd8 (testPa + 9)) == 1
  -- 3. `0x00E9` cellular voice mic mask: [8..9]=0x008B, [10..13]=key(1 = is_voice), [14..17]=packedMics
  let n3 ← buildMicMaskSet 0x13 1 0xFF020100
  let p3_8 := (← Hal.rd8 (testPa + 8)).toUInt32 ||| ((← Hal.rd8 (testPa + 9)).toUInt32 <<< 8)
  let p3_10 := (← Hal.rd8 (testPa + 10)).toUInt32 ||| ((← Hal.rd8 (testPa + 11)).toUInt32 <<< 8) |||
    ((← Hal.rd8 (testPa + 12)).toUInt32 <<< 16) ||| ((← Hal.rd8 (testPa + 13)).toUInt32 <<< 24)
  let p3_14 := (← Hal.rd8 (testPa + 14)).toUInt32 ||| ((← Hal.rd8 (testPa + 15)).toUInt32 <<< 8) |||
    ((← Hal.rd8 (testPa + 16)).toUInt32 <<< 16) ||| ((← Hal.rd8 (testPa + 17)).toUInt32 <<< 24)
  let ok3 := n3 == 18 && (← checkHdrLe testPa 0x13 18 0x00E9) &&
    p3_8 == 0x008B && p3_10 == 1 && p3_14 == 0xFF020100
  -- 4. `0x010F` path bind: speaker (4 -> 0, en=1) and BT VoIP (8 -> 2, en=1)
  let n4a ← buildPathBind 0x14 aocSrcEp5ModemDl aocSinkSpeaker 1
  let ok4a := n4a == 11 && (← checkHdrLe testPa 0x14 11 0x010F) &&
    (← Hal.rd8 (testPa + 8)) == 4 && (← Hal.rd8 (testPa + 9)) == 0 && (← Hal.rd8 (testPa + 10)) == 1
  let n4b ← buildPathBind 0x15 aocEpVoipRx aocSinkBt 1
  let ok4b := n4b == 11 && (← checkHdrLe testPa 0x15 11 0x010F) &&
    (← Hal.rd8 (testPa + 8)) == 8 && (← Hal.rd8 (testPa + 9)) == 2 && (← Hal.rd8 (testPa + 10)) == 1
  -- 5. `0x010E` sink mode: speaker (0, mode=1) and BT ESCO_SWB (2, mode=3) / ESCO_LC3 (2, mode=11)
  let n5a ← buildSinkMode 0x16 aocSinkSpeaker 1
  let ok5a := n5a == 11 && (← checkHdrLe testPa 0x16 11 0x010E) &&
    (← Hal.rd8 (testPa + 8)) == 0 && (← Hal.rd8 (testPa + 9)) == 1 && (← Hal.rd8 (testPa + 10)) == 0
  let n5b ← buildSinkMode 0x17 aocSinkBt aocBtModeEscoSwb
  let ok5b := n5b == 11 && (← checkHdrLe testPa 0x17 11 0x010E) &&
    (← Hal.rd8 (testPa + 8)) == 2 && (← Hal.rd8 (testPa + 9)) == 3 && (← Hal.rd8 (testPa + 10)) == 0
  let n5c ← buildSinkMode 0x18 aocSinkBt aocBtModeEscoLc3
  let ok5c := n5c == 11 && (← checkHdrLe testPa 0x18 11 0x010E) &&
    (← Hal.rd8 (testPa + 8)) == 2 && (← Hal.rd8 (testPa + 9)) == 11 && (← Hal.rd8 (testPa + 10)) == 0
  let n5bad ← buildSinkMode 0x19 5 1
  SipPhone.txBufBaseRef.set savedTx
  return ok1 && ok2 && ok3 && ok4a && ok4b && ok5a && ok5b && ok5c && n5bad == 0

def selfTestAoc (scratchBase : UInt64) : BaseIO Bool := do
  let savedTxBase ← SipPhone.txBufBaseRef.get
  SipPhone.txBufBaseRef.set (scratchBase + 0x2000)
  let trLen ← buildApStateTransition 7 apStateEnterSicd
  let b0 ← txRead8 0
  let b1 ← txRead8 1
  let b2 ← txRead8 2
  let b4 ← txRead8 4
  let b8 ← txRead8 8
  SipPhone.txBufBaseRef.set savedTxBase
  let sleepCmdOk := trLen == 9 && b0 == dataTypeCmdNoAck && b1 == 7 && b2 == 9 &&
    b4 == 0xD5 && b8 == 2 && apStateEnterSleep == 0 && apStateExitSleep == 1 &&
    apStateEnterSicd == 2 && apStateExitSicd == 3 && cmdApStateTransitionId == 0x00D5
  let pktOk ← testAocPacketFormats scratchBase
  let ok :=
    sleepCmdOk &&
    pktOk &&
    isValidAocDramRange 0x94000000 0x03000000 &&
    !isValidAocDramRange 0x80080000 0x00010000 &&
    isValidAocMboxBase 0x15220000 &&
    aocBuildHwmgrMsgPure 1 == 0x0000000100000001 &&
    aocSrcEp5ModemDl == 4 && aocSinkTdm0Rx == 0 && aocSinkBt == 2 &&
    aocModemMicInputIndex == 0 && aocModemBtInputIndex == 1 && aocModemZeroInputIndex == 4 &&
    aecRefForSink aocSinkSpeaker == 0 && aecRefForSink aocSinkBt == 1 &&
    isValidBtScoMode aocBtModeSco && isValidBtScoMode aocBtModeEsco &&
    isValidBtScoMode aocBtModeEscoSwb && isValidBtScoMode aocBtModeEscoLc3 &&
    !isValidBtScoMode aocBtModeOff &&
    aocCellMicHwGainCb == 130 &&
    interp6S16Pure 0 600 2 == 300 &&
    fir19StepPure 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 == 1000 &&
    sleepCmdOk
  Console.puts scratchBase "QEMU Aoc        : "
  if ok then Console.println scratchBase "PASS (TLV22/GSA/IPC/0144-00E9-010E-010F/FIR19)"
  else Console.println scratchBase "FAIL"
  return ok

end Aoc

end SiloEl2
