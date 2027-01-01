import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.ModemPcie
import SiloEl2.ModemCanary
import SiloEl2.ModemFs
import SiloEl2.ModemAims
import SiloEl2.ModemSms
import SiloEl2.Ufs
import SiloEl2.Ext4
import SiloEl2.WifiS2mpu
import SiloEl2.WifiKexec
import SiloEl2.Fdt
import SiloEl2.Touch
import SiloEl2.Power
import SiloEl2.Usb

/-! Pure Lean 4 Exynos 5400 5G Modem Lifecycle Orchestrator (`S2MPU_HSI1`, `s5910` SPMI,
    PCIe0 Gen1 L0, Inbound SHMEM/MSI, UDL, `PKTPROC` UL/DL, 24B Exynos `SIT` RIL + PDP,
    `rmnet0` L2<->L3 bridge, and automatic Wi-Fi -> LTE routing). -/

namespace SiloEl2

namespace Modem

def modemDmaBase      : UInt64 := 0x84200000
def modemStageBufPa   : UInt64 := 0x84280000
def modemShmemGb3Base : UInt64 := 0xE8000000
def modemPktprocUlBase : UInt64 := 0xE9C00000
def modemIpcShmemBase : UInt64 := 0xEA400000
def modemMsiRmemBase  : UInt64 := 0xF6200000
def modemSmpt0Pa      : UInt64 := 0x84490000
def modemSmpt1Pa      : UInt64 := 0x84492000
def modemSmptAocPa    : UInt64 := 0x84540000 -- 128 KiB 4K SMPT for GB 0 AOC_PCIE_WINDOW (0x84540000..0x8455FFFF)
def modemExt4WorkPa   : UInt64 := 0x84420000
def modemUfsStagePa   : UInt64 := 0x84440000 -- 256 KiB inside UFS S2MPU 0x84400000..0x84480000
def modemStage1Bl1Len : UInt32 := 0x0000B400 -- 46,080 B signed Stage-1 BL1 slice inside TOC[1] BOOT

-- `ap2cp_united_status` (`SHMEM_IPC + 0x0808`) bitfields (`modem_ctrl_s5100.c:668-675`, `r11_cp.dtsi`):
-- `sbi_ds_det_mask = 0x3`, `sbi_ds_det_pos = 14`, `ds_det = 1` (DSDS), bit 5 = `pda_active`.
def shmemAp2CpUnitedStatusOff : UInt64 := 0x0808
def sbiDsDetMask              : UInt32 := 0x00000003
def sbiDsDetPos               : UInt32 := 14
def sbiPdaActiveBit           : UInt32 := 0x00000020
def ap2cpUnitedStatusDefault  : UInt32 := ((1 &&& sbiDsDetMask) <<< sbiDsDetPos) ||| sbiPdaActiveBit

theorem ap2cp_united_status_ds_det_exact :
    ap2cpUnitedStatusDefault = 0x00004020 ∧
    ((ap2cpUnitedStatusDefault >>> sbiDsDetPos) &&& sbiDsDetMask) = 1 := by
  decide

-- Disjoint cached RAM staging buffers (`0x86000000..0x86CFFFFF`)
def rfCfgRawPa        : UInt64 := 0x86000000
def rfCfgRawMax       : UInt64 := 0x00800000 -- 8 MiB
def rfCfgGzPa         : UInt64 := 0x86800000
def rfCfgGzMax        : UInt64 := 0x00400000 -- 4 MiB
def udlFramePa        : UInt64 := 0x86C00000 -- 64 KiB UDL / FMT scratch
def fwStreamPa        : UInt64 := 0x86C80000 -- 256 KiB UFS prefetch cache for MAIN
def fwStreamChunkSz   : UInt64 := 0x00040000 -- 256 KiB

abbrev SimStatus := UInt8

def simUnknown   : SimStatus := 0
def simNoSim     : SimStatus := 1
def simEseReady  : SimStatus := 2
def simPinLocked : SimStatus := 3
def simReady     : SimStatus := 4

def simStatusCode (s : SimStatus) : UInt8 := s

def simStatusStr (s : SimStatus) : String :=
  if s == simNoSim then "no_sim"
  else if s == simEseReady then "no_sim(eSE_ready)"
  else if s == simPinLocked then "pin_locked"
  else if s == simReady then "ready"
  else "unknown"

structure TocEntry where
  name  : String := ""
  bOff  : UInt32 := 0
  mOff  : UInt32 := 0
  size  : UInt32 := 0
  crc   : UInt32 := 0
  deriving Inhabited

structure ModemToc where
  valid    : Bool   := false
  bootOff  : UInt32 := 0
  bootSize : UInt32 := 0
  pspOff   : UInt32 := 0
  pspSize  : UInt32 := 0
  mainOff  : UInt32 := 0
  mainSize : UInt32 := 0
  vssOff   : UInt32 := 0
  vssSize  : UInt32 := 0
  infoOff  : UInt32 := 0
  infoSize : UInt32 := 0
  entries  : List TocEntry := []
  deriving Nonempty

structure ModemState where
  cellEn      : Bool      := false
  powered     : Bool      := false
  pcieUp      : Bool      := false
  s2mpuMode   : UInt8     := 0 -- 0=OFF, 1=LOCKED, 2=CAGED
  simStatus   : SimStatus := simUnknown
  pcieWord    : UInt64              := 0
  epWord      : UInt64              := 0
  vidDid      : UInt32              := 0
  barEnum     : ModemPcie.EpBarEnum := {}
  cageWord    : UInt64              := 0
  shmemWord   : UInt64    := 0
  bootromWord : UInt64    := 0
  stage1Word  : UInt64    := 0
  stage2Word  : UInt64    := 0
  simDetWord  : UInt64    := 0
  modemALba   : UInt64    := 0
  modemBinIno : UInt64    := 0
  modemBinSz  : UInt64    := 0
  toc         : ModemToc  := {}
  fwStage     : UInt8     := 0 -- 0=OFF, 1=ROM, 2=BL1, 3=BOOTLOADER/STAGE2, 4=MAIN_RDY
  deriving Nonempty

initialize modemRef : IO.Ref ModemState ← IO.mkRef {}
initialize isStallionRef : IO.Ref Bool ← IO.mkRef false
initialize fdtInfoRef : IO.Ref Fdt.FdtInfo ← IO.mkRef {}
initialize hardKillCancelRef : IO.Ref Bool ← IO.mkRef false

private def canaryIsHardLocked : BaseIO Bool :=
  ModemCanary.isHardLocked

private def canaryInspectSitFrame (ch msgType : UInt8) (msgId : UInt16) (payload : @& ByteArray) : BaseIO UInt8 :=
  ModemCanary.inspectSitFrame ch msgType msgId payload

private def canaryPollHardwareTripwire (isQemuVirt modemCaged : Bool) : BaseIO Bool :=
  ModemCanary.pollHardwareTripwire isQemuVirt modemCaged

private def pcieArmWatermark (isQemuVirt : Bool) : BaseIO Unit :=
  ModemPcie.armShmemCanaryWatermark isQemuVirt

private def pcieDisarmWatermark : BaseIO Unit :=
  ModemPcie.disarmShmemCanaryWatermark

def setBoardContext (isStallion : Bool) (fdt : Fdt.FdtInfo) : BaseIO Unit := do
  isStallionRef.set isStallion
  fdtInfoRef.set fdt

/-! ## Exynos 5400 `SHMEM_IPC`, `STD_UDL`, `PKTPROC` & 24B `SIT` Protocol -/

def exynosFmtCh0            : UInt8  := 245
def exynosFmtCh1            : UInt8  := 246
def exynosBootCh            : UInt8  := 241
def exynosPdpChBase         : UInt8  := 180 -- EXYNOS_CH_EX_ID_PDP_0 = 181..211 (180 + cid)

def sitMsgTypeReq           : UInt8  := 0x00
def sitMsgTypeRsp           : UInt8  := 0x01
def sitMsgTypeInd           : UInt8  := 0x02

-- Verified Exynos 5400 SIT message IDs (`SiloModemControl.lean`)
def sitGetSimStatus         : UInt16 := 0x0200
def sitOpenLogicalChannel   : UInt16 := 0x020D
def sitCloseLogicalChannel  : UInt16 := 0x020E
def sitTransmitApduLogical  : UInt16 := 0x020F
def sitSetUiccSub           : UInt16 := 0x0249
def sitSetupDataCall        : UInt16 := 0x0600
def sitGetDataCallList      : UInt16 := 0x0602
def sitSetIaApn             : UInt16 := 0x0603
def sitIndDataCallListChanged : UInt16 := 0x0604
def sitSetMobileData        : UInt16 := 0x0625
def sitGetPsRegState        : UInt16 := 0x0701
def sitGetSignal            : UInt16 := 0x0704
def sitSetPsService         : UInt16 := 0x0710
def sitSetPrefData          : UInt16 := 0x0740
def sitSetAllowedNtw        : UInt16 := 0x074F
def sitSetRadioPower        : UInt16 := 0x0800
def sitSetScreenState       : UInt16 := 0x0902
def sitIndNitzTime          : UInt16 := 0x0905
def sitIndSignalFlood       : UInt16 := 0x0906
def sitSetVoiceOperation    : UInt16 := 0x091A
def sitSetDevInfo           : UInt16 := 0x0922
def sitSetUnsolFilter       : UInt16 := 0x0928
def sitSetModemsConfig      : UInt16 := 0x093F
def sitSetApSystemTime      : UInt16 := 0x0949
def sitGetNitzTime          : UInt16 := 0x0955
def sitOemSetCarrierCfg     : UInt16 := 0x4600
def sitOemInd4601           : UInt16 := 0x4601
def sitOemSetSgcVal         : UInt16 := 0x4605

-- Exynos `s5400` SHMEM_IPC (`0xEA400000`) & PKTPROC (`0xE8000000`) offsets
def shmemFmtHtOff           : UInt64 := 0x0008
def shmemRawHtOff           : UInt64 := 0x0018
def shmemFmtTxBaseOff       : UInt64 := 0x1000
def shmemFmtRxBaseOff       : UInt64 := 0x2000
def shmemFmtQSize           : UInt64 := 0x1000
def shmemRawTxBaseOff       : UInt64 := 0x3000
def shmemRawRxBaseOff       : UInt64 := 0x200000
def shmemRawTxQSize         : UInt64 := 0x1FD000
def shmemRawRxQSize         : UInt64 := 0x200000

abbrev NetRoute := UInt8

def routeNone  : NetRoute := 0
def routeWifi  : NetRoute := 1
def routeRmnet : NetRoute := 2

structure RmnetState where
  up            : Bool      := false
  radioOn       : Bool      := false
  cid           : UInt8     := 0
  slot          : UInt8     := 1 -- 0=SIM0(ch245,cid1), 1=eSIM1(ch246,cid17)
  regState      : UInt8     := 0
  rat           : UInt8     := 0
  ipv4Be        : UInt32    := 0
  dnsBe         : UInt32    := 0
  mtu           : UInt16    := 1420
  simStatus     : SimStatus := simUnknown
  txSeq         : UInt16    := 1
  rxSeq         : UInt16    := 0
  txPkts        : UInt32    := 0
  rxPkts        : UInt32    := 0
  lastSitCmd    : UInt16    := 0
  lastSitStatus : UInt32    := 0
  deriving Nonempty

initialize rmnetRef : IO.Ref RmnetState ← IO.mkRef {}

def defaultSlot0Apn : String := "fast.t-mobile.com"
def defaultSlot1Apn : String := "h2g2"

initialize slot0ApnRef : IO.Ref String ← IO.mkRef defaultSlot0Apn
initialize slot1ApnRef : IO.Ref String ← IO.mkRef defaultSlot1Apn
initialize slot0ApnManualRef : IO.Ref Bool ← IO.mkRef false
initialize slot1ApnManualRef : IO.Ref Bool ← IO.mkRef false

/-- Validates a 3GPP APN string: non-empty printable non-whitespace ASCII (`0x21..0x7E`), `<= 63` chars. -/
def isValidApnString (apn : String) : Bool := Id.run do
  let bs := apn.toUTF8
  if bs.size == 0 || bs.size > 63 then return false
  for h : i in [:bs.size] do
    let b := bs[i]
    if b < 0x21 || b > 0x7E then return false
  return true

def setSlotApn (slot : UInt8) (apn : String) : BaseIO Bool := do
  if slot > 1 || !isValidApnString apn then return false
  if slot == 0 then
    slot0ApnRef.set apn
    slot0ApnManualRef.set true
  else
    slot1ApnRef.set apn
    slot1ApnManualRef.set true
  return true

def clearSlotApnOverride (slot : UInt8) : BaseIO Unit := do
  if slot == 0 then
    slot0ApnManualRef.set false
  else if slot == 1 then
    slot1ApnManualRef.set false

def getSlotApn (slot : UInt8) : BaseIO String := do
  if slot == 0 then slot0ApnRef.get else slot1ApnRef.get

/-- Extracts leading 5-6 ASCII digit MCC+MNC from `"<mccmnc>/<spn>/<pnn>"`, ignoring `""`, `"?"`, and `"999*"` test PLMNs. -/
def extractMccMnc (carrierTag : String) : String := Id.run do
  let bs := carrierTag.toUTF8
  let mut out := ByteArray.emptyWithCapacity 6
  for i in [:bs.size] do
    let b := bs.get! i
    if b == 0x2F then break -- '/'
    if b >= 0x30 && b <= 0x39 then
      if out.size < 6 then out := out.push b
      else return ""
    else
      return ""
  if out.size < 5 || out.size > 6 then return ""
  match String.fromUTF8? out with
  | some s => if s.startsWith "999" then "" else s
  | none => ""

/-- Carrier APN candidates ordered by preference for known MCC+MNC PLMNs. -/
def apnsForPlmn (carrierTag : String) : List String :=
  match extractMccMnc carrierTag with
  | "26001" => ["internet", "plus", ""] -- Plus Poland / SilentLink eSIM
  | "45400" | "45403" | "45406" | "45412" | "23410" | "20404" =>
      ["globaldata", "wbdata", "internet", ""] -- Airalo / global roaming eSIMs
  | "310260" | "310120" | "311580" =>
      ["h2g2", "fast.t-mobile.com", "wholesale", "reseller", ""] -- Google Fi / T-Mobile US
  | "311480" => ["vzwinternet", ""] -- Verizon US
  | "310410" => ["broadband", "nxtgenphone", ""] -- AT&T US
  | _ => []

def selectPrimaryApnPure (manualOverride : Bool) (slotApn carrierTag : String) : String :=
  if manualOverride then slotApn
  else
    match (apnsForPlmn carrierTag).find? (· != "") with
    | some apn => apn
    | none => slotApn

private def pushUniqueApnPair (arr : Array (String × UInt8)) (apn : String) (pdpT : UInt8) : Array (String × UInt8) :=
  if arr.any (fun (a, t) => a == apn && t == pdpT) then arr else arr.push (apn, pdpT)

/-- Builds a deduplicated `(apn, pdpType)` attempt list prioritizing explicit manual overrides,
    then detected SIM PLMN APNs (IPv4 `pdpType=1` first, then IPv4v6 `pdpType=3`), then universal fallbacks. -/
def buildEffectivePdpApnList (manualOverride : Bool) (slotApn altApn carrierTag : String) : Array (String × UInt8) := Id.run do
  let plmnApns := apnsForPlmn carrierTag
  let mut out : Array (String × UInt8) := #[]
  if manualOverride then
    out := pushUniqueApnPair out slotApn 1
    out := pushUniqueApnPair out slotApn 3
    for a in plmnApns do
      if a != "" then
        out := pushUniqueApnPair out a 1
        out := pushUniqueApnPair out a 3
  else if !plmnApns.isEmpty then
    for a in plmnApns do
      if a != "" then
        out := pushUniqueApnPair out a 1
        out := pushUniqueApnPair out a 3
      else
        out := pushUniqueApnPair out "" 3
    out := pushUniqueApnPair out slotApn 1
    out := pushUniqueApnPair out slotApn 3
  else
    out := pushUniqueApnPair out slotApn 1
    out := pushUniqueApnPair out slotApn 3
    out := pushUniqueApnPair out "internet" 1
    out := pushUniqueApnPair out "internet" 3
    out := pushUniqueApnPair out "plus" 1
    out := pushUniqueApnPair out "globaldata" 3
  if altApn != "" then
    out := pushUniqueApnPair out altApn 3
  out := pushUniqueApnPair out "" 3
  out := pushUniqueApnPair out "vzwinternet" 3
  out := pushUniqueApnPair out "broadband" 3
  return out

private structure LroState where
  active  : Bool := false
  hdr     : ByteArray := ByteArray.emptyWithCapacity 0
  nextSeq : UInt32 := 0
  ihl     : Nat := 20
  deriving Nonempty

private structure IpcSeqState where
  udlFrameSeq : UInt16 := 0
  udlChSeq    : UInt8  := 0
  fmtFrameSeq : UInt16 := 0
  fmtChSeq    : UInt8  := 0
  dlDone0     : UInt32 := 0
  dlDone1     : UInt32 := 0
  dlDone2     : UInt32 := 0
  dlDone3     : UInt32 := 0
  lro0        : LroState := {}
  lro1        : LroState := {}
  lro2        : LroState := {}
  lro3        : LroState := {}
  deriving Nonempty

initialize ipcSeqRef : IO.Ref IpcSeqState ← IO.mkRef {}
initialize dlLroFirstRef : IO.Ref UInt32 ← IO.mkRef 0
initialize dlLroMidRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize dlLroLastRef  : IO.Ref UInt32 ← IO.mkRef 0
initialize dlNormV4Ref   : IO.Ref UInt32 ← IO.mkRef 0
initialize dlDropRef     : IO.Ref UInt32 ← IO.mkRef 0
initialize dlStMaskRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize dlLroMaskRef  : IO.Ref UInt32 ← IO.mkRef 0
initialize rawV4Ref      : IO.Ref UInt32 ← IO.mkRef 0
initialize rawV6Ref      : IO.Ref UInt32 ← IO.mkRef 0
initialize rawSkipRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize rawBigPdpRef  : IO.Ref UInt32 ← IO.mkRef 0
initialize rawBadRef     : IO.Ref UInt32 ← IO.mkRef 0
initialize rawMaxLenRef  : IO.Ref UInt32 ← IO.mkRef 0

def getAndResetDlDiag : BaseIO String := do
  let f ← dlLroFirstRef.get
  let m ← dlLroMidRef.get
  let l ← dlLroLastRef.get
  let n ← dlNormV4Ref.get
  let d ← dlDropRef.get
  let sm ← dlStMaskRef.get
  let lm ← dlLroMaskRef.get
  let rv4 ← rawV4Ref.get
  let rv6 ← rawV6Ref.get
  let rsk ← rawSkipRef.get
  let rbg ← rawBigPdpRef.get
  let rbd ← rawBadRef.get
  let rmx ← rawMaxLenRef.get
  let mSt ← modemRef.get
  let c2a ← if mSt.cellEn && mSt.pcieUp && mSt.fwStage >= 4 then do
      Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
      Hal.rd32LeMem (modemIpcShmemBase + 0x0804)
    else pure 0
  dlLroFirstRef.set 0; dlLroMidRef.set 0; dlLroLastRef.set 0
  dlNormV4Ref.set 0; dlDropRef.set 0; dlStMaskRef.set 0; dlLroMaskRef.set 0
  rawV4Ref.set 0; rawV6Ref.set 0; rawSkipRef.set 0
  rawBigPdpRef.set 0; rawBadRef.set 0; rawMaxLenRef.set 0
  return "dl=" ++ Nat.repr n.toNat ++ "/" ++ Nat.repr f.toNat ++ "/" ++ Nat.repr m.toNat ++ "/" ++
    Nat.repr l.toNat ++ "/drp=" ++ Nat.repr d.toNat ++ "/sm=" ++ Console.hex64Str sm.toUInt64 ++
    "/lm=" ++ Console.hex64Str lm.toUInt64 ++
    " raw=" ++ Nat.repr rv4.toNat ++ "/" ++ Nat.repr rv6.toNat ++ "/" ++ Nat.repr rsk.toNat ++
    "/" ++ Nat.repr rbg.toNat ++ "/" ++ Nat.repr rbd.toNat ++ "/mx=" ++ Nat.repr rmx.toNat ++
    " c2a=" ++ Console.hex64Str c2a.toUInt64
initialize seen4601MaskRef : IO.Ref UInt8 ← IO.mkRef 0
initialize cc4601OkRef : IO.Ref Bool ← IO.mkRef false
initialize radioStateCh1Ref : IO.Ref UInt8 ← IO.mkRef 0
initialize simCarrier0Ref : IO.Ref String ← IO.mkRef ""
initialize simCarrier1Ref : IO.Ref String ← IO.mkRef ""
initialize resolvedHwCfgRef : IO.Ref (Option (ModemFs.HwCfgMatch × Bool × String)) ← IO.mkRef none
initialize lastRfRawSzRef : IO.Ref UInt32 ← IO.mkRef 3309444

def effectivePrimaryApnForSlot (slot : UInt8) : BaseIO String := do
  let manual ← if slot == 0 then slot0ApnManualRef.get else slot1ApnManualRef.get
  let slotApn ← getSlotApn slot
  let carTag ← if slot == 0 then simCarrier0Ref.get else simCarrier1Ref.get
  return selectPrimaryApnPure manual slotApn carTag

def effectivePdpApnsForSlot (slot : UInt8) : BaseIO (Array (String × UInt8)) := do
  let manual ← if slot == 0 then slot0ApnManualRef.get else slot1ApnManualRef.get
  let slotApn ← getSlotApn slot
  let altApn ← getSlotApn (if slot == 0 then 1 else 0)
  let carTag ← if slot == 0 then simCarrier0Ref.get else simCarrier1Ref.get
  return buildEffectivePdpApnList manual slotApn altApn carTag
initialize carrierShaRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize plusCarrierShaRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize defaultCarrierShaRef : IO.Ref ByteArray ← IO.mkRef (ByteArray.emptyWithCapacity 0)
initialize indLogRef : IO.Ref (List String) ← IO.mkRef []
initialize indLogCntRef : IO.Ref Nat ← IO.mkRef 0
initialize ind0906CntRef : IO.Ref Nat ← IO.mkRef 0
initialize screenStateRef : IO.Ref Bool ← IO.mkRef true
initialize unsolFilterRef : IO.Ref UInt32 ← IO.mkRef 0x1E
initialize screenTokRef : IO.Ref UInt32 ← IO.mkRef 0x09020000
initialize lastBringUpErrRef : IO.Ref String ← IO.mkRef ""

def getLastBringUpErr : BaseIO String :=
  lastBringUpErrRef.get

private def ensureCpAwakeForDoorbell : BaseIO Unit := do
  if !(← ModemPcie.isAspmL1Enabled) then return ()
  -- Exit PCIe0 ASPM L1/L1.2 cleanly to S_L0 via ELBI handshake before ringing BAR0 doorbells,
  -- avoiding 20ms stalls and dropped uplink ACKs when traffic fires while screen-sleeping.
  let _ ← ModemPcie.setAspmL1 false
  ModemPcie.setAp2CpWakeup true

def sitOemInd4602      : UInt16 := 0x4602
def sitSetSimCardPower : UInt16 := 0x024C
def sitSetDataProfile  : UInt16 := 0x0613
def sitSetStackStatus  : UInt16 := 0x080F

def selectActiveRoute (wifiUp rmnetUp : Bool) : NetRoute :=
  if wifiUp then routeWifi
  else if rmnetUp then routeRmnet
  else routeNone

private def extractBytes (b : @& ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let s := if start < b.size then start else b.size
  let e := if stop <= b.size then stop else b.size
  if e <= s then return ByteArray.emptyWithCapacity 0
  let mut out := ByteArray.emptyWithCapacity (e - s)
  for i in [s:e] do
    out := out.push (if h : i < b.size then b[i] else 0)
  return out

private def pushLe16Modem (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def pushLe32Modem (b : ByteArray) (v : UInt32) : ByteArray :=
  let b := b.push v.toUInt8
  let b := b.push (v >>> 8).toUInt8
  let b := b.push (v >>> 16).toUInt8
  b.push (v >>> 24).toUInt8

private def readLe16At (b : @& ByteArray) (off : Nat) : UInt16 :=
  if h : off + 1 < b.size then
    b[off].toUInt16 ||| ((b[off + 1]).toUInt16 <<< 8)
  else 0

private def readLe32At (b : @& ByteArray) (off : Nat) : UInt32 :=
  if h : off + 3 < b.size then
    b[off].toUInt32 ||| ((b[off + 1]).toUInt32 <<< 8) |||
    ((b[off + 2]).toUInt32 <<< 16) ||| ((b[off + 3]).toUInt32 <<< 24)
  else 0

private def readBe32At (b : @& ByteArray) (off : Nat) : UInt32 :=
  if h : off + 3 < b.size then
    ((b[off]).toUInt32 <<< 24) ||| ((b[off + 1]).toUInt32 <<< 16) |||
    ((b[off + 2]).toUInt32 <<< 8) ||| (b[off + 3]).toUInt32
  else 0

@[inline]
private def exynosPad8 (len : UInt32) : UInt32 :=
  let r := len &&& 7
  if r == 0 then 0 else 8 - r

@[inline]
private def circSpace (qsize head tail : UInt32) : UInt32 :=
  if qsize == 0 || head >= qsize || tail >= qsize then 0
  else
    let used := if head >= tail then head - tail else (qsize - tail) + head
    if used + 1 >= qsize then 0 else qsize - used - 1

@[inline]
private def circUsage (qsize head tail : UInt32) : UInt32 :=
  if qsize == 0 || head >= qsize || tail >= qsize then 0
  else if head >= tail then head - tail
  else (qsize - tail) + head

@[inline]
private def circAdvance (qsize ptr delta : UInt32) : UInt32 :=
  if qsize == 0 || ptr >= qsize || delta >= qsize then 0
  else
    let s := ptr + delta
    if s >= qsize then s - qsize else s

@[inline]
private def udlCmdPair (opKind stageId isBoot : UInt32) : UInt64 :=
  let s4 := (stageId <<< 4) &&& 0xFFFFFFFF
  if opKind == 0 then
    let req := if stageId == 0xF then 0xA400 else 0xA100 ||| (s4 &&& 0xFFF0)
    let exp := if stageId == 0xF then 0xC400 else 0xC100 ||| (s4 &&& 0xFFF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else if opKind == 1 then
    let req := 0xA10B ||| (s4 &&& 0xFFF0)
    let exp := 0xC10B ||| (s4 &&& 0xFFF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else if opKind == 2 then
    let req := 0xA301 ||| (s4 &&& 0xFFF0)
    let exp := 0xC300 ||| (s4 &&& 0xFFF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else if opKind == 3 then
    let req := if isBoot != 0 then 0xA00B ||| (s4 &&& 0x5FF0) else 0xA10D ||| (s4 &&& 0x5EF0)
    let exp := if isBoot != 0 then 0xC00B ||| (s4 &&& 0x3FF0) else 0xC10D ||| (s4 &&& 0x3EF0)
    (exp.toUInt64 <<< 32) ||| req.toUInt64
  else 0

/-- Encodes a 12-byte Exynos Link Header (`0xABCD` LE) + 12-byte RCM REQ (`type=0`) + payload (`24B + pay`). -/
def buildExynosSitReq (ch : UInt8) (fseq : UInt16) (cseq : UInt8)
    (msgId : UInt16) (token : UInt32) (payload : @& ByteArray) : ByteArray := Id.run do
  let rcmLen : UInt16 := (12 + payload.size).toUInt16
  let flen : UInt16 := (24 + payload.size).toUInt16
  let mut out := ByteArray.emptyWithCapacity flen.toNat
  -- 12 B Exynos link header
  out := pushLe16Modem out 0xABCD
  out := pushLe16Modem out fseq
  out := pushLe16Modem out 0xC000
  out := pushLe16Modem out flen
  out := (((out.push ch).push cseq).push 0).push 0
  -- 12 B RCM REQ header: <BBHHIBB
  out := (out.push sitMsgTypeReq).push 0
  out := pushLe16Modem out msgId
  out := pushLe16Modem out rcmLen
  out := pushLe32Modem out token
  out := (out.push 0).push 0
  for h : i in [:payload.size] do
    out := out.push payload[i]
  return out

/-- Builds an unaligned 12-byte Exynos Link frame (`0xABCD`) wrapping arbitrary raw payload (e.g. UDL / raw IPv4). -/
def buildExynosLinkFrame (ch : UInt8) (fseq : UInt16) (cseq : UInt8) (payload : @& ByteArray) : ByteArray := Id.run do
  let flen : UInt16 := (12 + payload.size).toUInt16
  let mut out := ByteArray.emptyWithCapacity flen.toNat
  out := pushLe16Modem out 0xABCD
  out := pushLe16Modem out fseq
  out := pushLe16Modem out 0xC000
  out := pushLe16Modem out flen
  out := (((out.push ch).push cseq).push 0).push 0
  for h : i in [:payload.size] do
    out := out.push payload[i]
  return out

/-- Parses a 12-byte Exynos Link frame (`0xABCD`) -> `(ch, payload)`. -/
def parseExynosLinkFrame (frame : @& ByteArray) : Option (UInt8 × ByteArray) :=
  if frame.size < 12 then none
  else
    let sync := readLe16At frame 0
    let flen := readLe16At frame 6
    if sync != 0xABCD || flen.toNat < 12 || flen.toNat > frame.size then none
    else some (frame.get! 8, extractBytes frame 12 flen.toNat)

/-- Parses 12-byte Exynos RCM RESP (`type=1`) header -> `(msgId, rcmLen, token, err, payload)`. -/
def parseExynosRcmResp (rcm : @& ByteArray) : Option (UInt16 × UInt16 × UInt32 × UInt8 × ByteArray) :=
  if rcm.size < 12 then none
  else
    let rtype  := rcm.get! 0
    let msgId  := readLe16At rcm 2
    let rcmLen := readLe16At rcm 4
    let token  := readLe32At rcm 6
    let err    := rcm.get! 10
    if rcmLen.toNat < 12 || rcmLen.toNat > rcm.size then none
    else if rtype != sitMsgTypeRsp then none
    else some (msgId, rcmLen, token, err, extractBytes rcm 12 rcmLen.toNat)

/-- Classifies `SIT_GET_SIM_STATUS (0x0200)` RESP payload (`rx[24..]`, matches `modem_ctl.py:decode_sim_status`). -/
def parseSitSimStatusRsp (sitPayload : @& ByteArray) : SimStatus :=
  if sitPayload.size < 3 then simUnknown
  else
    let rawCs := sitPayload.get! 0
    let numApps := sitPayload.get! 2
    let cardState : UInt8 := if rawCs == 3 then 1 else rawCs
    let effApps : UInt8 := if rawCs == 3 then 0 else numApps
    if cardState == 0 || cardState == 2 then simNoSim
    else if (cardState == 1 || cardState == 4) && effApps >= 1 && sitPayload.size >= 66 then
      let appState := sitPayload.get! 4
      let pin1St   := sitPayload.get! 60
      if appState == 5 || pin1St == 3 || pin1St == 2 then simReady
      else if appState == 2 || pin1St == 1 || pin1St == 4 then simPinLocked
      else simReady
    else if cardState == 1 || cardState == 4 then
      if effApps == 0 then simNoSim else simReady
    else simUnknown

def classifyHardwareSimDet (simDetWord : UInt64) (sitSimRsp : Option ByteArray) : SimStatus :=
  match sitSimRsp with
  | some p => parseSitSimStatusRsp p
  | none =>
    let eseEn := (simDetWord &&& 0x3) == 0x3
    if eseEn then simEseReady else simNoSim

/-- Parses `SIT_SETUP_DATA_CALL (0x0600)` RESP payload (`sit_pdp_data_call_item` at `+24`) -> `(cid, ipv4Be, dnsBe)`.
    Layout: `+0 status(u16LE), +2 cid(u8), +3 active(u8), +4 pdpType(u8), +5..8 ipv4(BE),
    +25 dnsType(u8), +26..29 dns_v4[0](BE)`. Falls back to `1.1.1.1` if carrier omits DNSv4. -/
def parseSitDataCallRsp (p : @& ByteArray) : Option (UInt8 × UInt32 × UInt32) :=
  if p.size < 67 then none
  else
    let status  := readLe16At p 0
    let cid     := p.get! 2
    let active  := p.get! 3
    let pdpType := p.get! 4
    let ipBe    := readBe32At p 5
    let dnsType := p.get! 25
    let dnsRaw  := if dnsType == 1 || dnsType == 3 then readBe32At p 26 else 0
    let dnsBe   := if dnsRaw != 0 then dnsRaw else 0x01010101
    if status != 0 || (active != 1 && active != 2) || (pdpType != 1 && pdpType != 3) || ipBe == 0 then none
    else some (cid, ipBe, dnsBe)

/-- Parses `0x0604 SIT_IND_DATA_CALL_LIST_CHANGED` / `0x0602` (`count:u8 + count * 292 B`) for `targetCid`.
    Returns:
      - `some (true, ipv4Be, dnsBe, mtu)` if `targetCid` is active (`1` or `2`) with a valid IPv4
      - `some (false, 0, 0, 1420)` if `targetCid` is missing or inactive (e.g. carrier/EMM drop!)
      - `none` if payload is truncated/malformed. -/
def parseDataCallListForCid (p : @& ByteArray) (targetCid : UInt8) : Option (Bool × UInt32 × UInt32 × UInt16) := Id.run do
  if p.size < 1 then return none
  let cnt := (p.get! 0).toNat
  if cnt > 8 || 1 + cnt * 292 > p.size then return none
  for i in [:cnt] do
    let off := 1 + i * 292
    let cid := p.get! (off + 2)
    if cid == targetCid then
      let status  := readLe16At p off
      let active  := p.get! (off + 3)
      let pdpType := p.get! (off + 4)
      let ipBe    := readBe32At p (off + 5)
      let dnsType := p.get! (off + 25)
      let dnsRaw  := if dnsType == 1 || dnsType == 3 then readBe32At p (off + 26) else 0
      let dnsBe   := if dnsRaw != 0 then dnsRaw else 0x01010101
      let mtuRaw  := readLe32At p (off + 0x7F)
      let mtu : UInt16 := if mtuRaw >= 576 && mtuRaw <= 9000 then mtuRaw.toUInt16 else 1420
      if status == 0 && (active == 1 || active == 2) && (pdpType == 1 || pdpType == 3) && ipBe != 0 then
        return some (true, ipBe, dnsBe, mtu)
      else
        return some (false, 0, 0, 1420)
  return some (false, 0, 0, 1420)

/-- Strips 14-byte Ethernet II (`0x0800` IPv4) header for raw-IP `rmnet0` TX. -/
def rmnetStripEthToIpv4 (eth : @& ByteArray) : Option ByteArray :=
  if eth.size < 34 then none
  else if eth.get! 12 != 0x08 || eth.get! 13 != 0x00 then none
  else if (eth.get! 14 &&& 0xF0) != 0x40 then none
  else
    let ipTot := ((eth.get! 16).toNat <<< 8) ||| (eth.get! 17).toNat
    if ipTot < 20 || ipTot > 1500 || 14 + ipTot > eth.size then none
    else some (extractBytes eth 14 (14 + ipTot))

/-- Wraps a raw IPv4 packet from `rmnet0` into a synthetic 802.3 frame so `Beeper`/`VoiceCall`/`Tls13`
    can consume cellular IP traffic uniformly without touching Wi-Fi driver paths. -/
def rmnetWrapIpv4ToEth (ipv4 : @& ByteArray) (dstMacHi dstMacLo srcMacHi srcMacLo : UInt32) : Option ByteArray :=
  if ipv4.size < 20 || ipv4.size > 1600 then none
  else if (ipv4.get! 0 &&& 0xF0) != 0x40 then none
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity (14 + ipv4.size)
    out := (out.push (dstMacHi >>> 8).toUInt8).push dstMacHi.toUInt8
    out := (out.push (dstMacLo >>> 24).toUInt8).push (dstMacLo >>> 16).toUInt8
    out := (out.push (dstMacLo >>> 8).toUInt8).push dstMacLo.toUInt8
    out := (out.push (srcMacHi >>> 8).toUInt8).push srcMacHi.toUInt8
    out := (out.push (srcMacLo >>> 24).toUInt8).push (srcMacLo >>> 16).toUInt8
    out := (out.push (srcMacLo >>> 8).toUInt8).push srcMacLo.toUInt8
    out := (out.push 0x08).push 0x00
    for h : i in [:ipv4.size] do
      out := out.push ipv4[i]
    return some out

def isRmnetReady : BaseIO Bool := do
  let m ← modemRef.get
  let r ← rmnetRef.get
  return m.cellEn && m.pcieUp && m.fwStage >= 4 && r.up && r.simStatus == simReady && r.ipv4Be != 0

def getRmnetIpv4 : BaseIO UInt32 := do
  let m ← modemRef.get
  let r ← rmnetRef.get
  if m.cellEn && m.pcieUp && m.fwStage >= 4 && r.up && r.simStatus == simReady then
    return r.ipv4Be
  return 0

/-! ## Hardware `PKTPROC` UL TX & `PKTPROC` DL / `RAW_RXQ` RX -/

def rmnetTxIpPacket (isQemuVirt : Bool) (ipv4 : @& ByteArray) : BaseIO Bool := do
  if ipv4.size < 20 || ipv4.size > 1500 then return false
  let m ← modemRef.get
  let r ← rmnetRef.get
  if !m.cellEn || !m.pcieUp || m.fwStage < 3 || !r.up || r.simStatus != simReady then
    return false
  if isQemuVirt then
    rmnetRef.set { r with txPkts := r.txPkts + 1, txSeq := r.txSeq + 1 }
    return true
  Hal.dcacheCivac modemIpcShmemBase 64
  let ipcMagic ← Hal.rd32LeMem modemIpcShmemBase
  if ipcMagic != 0x000000AA then return false
  let chId : UInt32 := exynosPdpChBase.toUInt32 + r.cid.toUInt32
  -- komodo FDT sets `pktproc_ul_hiprio_ack_only = 0x1` (`Q0` reserved for pure TCP ACKs):
  -- route all IPv4 uplink frames strictly FIFO through `Q1` (`NORM`, 880 x 2048 B slots).
  let qIdx : UInt32 := 1
  let ulInfoPa := modemPktprocUlBase
  Hal.dcacheCivac ulInfoPa 0x1000
  let info0 ← Hal.rd32LeMem ulInfoPa
  let endOwner := (info0 >>> 24) &&& 1
  let qBase : UInt64 := if qIdx == 0 then 2 else 7
  let numDesc ← Hal.rd32LeMem (ulInfoPa + (qBase + 1) * 4)
  let fore    ← Hal.rd32LeMem (ulInfoPa + (qBase + 3) * 4)
  let rear    ← Hal.rd32LeMem (ulInfoPa + (qBase + 4) * 4)
  let expNd : UInt32 := if qIdx == 0 then 1760 else 880
  if numDesc != expNd || fore >= numDesc || rear >= numDesc then return false
  let nextFore := (fore + 1) % numDesc
  if nextFore == rear then return false
  let slotSz : UInt64 := if qIdx == 0 then 1024 else 2048
  let buffBaseAp : UInt64 := ulInfoPa + (if qIdx == 0 then 0x00090000 else 0x00248000)
  let buffAp := buffBaseAp + fore.toUInt64 * slotSz
  let buffCp : UInt32 := (if qIdx == 0 then 0x21C90000 else 0x21E48000) + fore * slotSz.toUInt32
  let plen := ipv4.size.toUInt32
  Hal.writeBytes buffAp ipv4 0 plen
  Hal.memzero (buffAp + plen.toUInt64) 76
  let bCbase := buffAp &&& (~~~(63 : UInt64))
  let bCend := (buffAp + plen.toUInt64 + 76 + 63) &&& (~~~(63 : UInt64))
  Hal.dcacheClean bCbase (bCend - bCbase)
  let descBaseAp : UInt64 := ulInfoPa + (if qIdx == 0 then 0x1000 else 0xEC00)
  let descAp := descBaseAp + fore.toUInt64 * 32
  let w0 := (plen + 76) &&& 0xFFFFF
  let w4 : UInt32 := if endOwner == 0 then 1 else 0
  let w5 : UInt32 := (chId &&& 0xFF) <<< 8
  Hal.wr32LeMem (descAp + 0) w0
  Hal.wr32LeMem (descAp + 4) w0
  Hal.wr32LeMem (descAp + 8) buffCp
  Hal.wr32LeMem (descAp + 12) 0
  Hal.wr32LeMem (descAp + 16) w4
  Hal.wr32LeMem (descAp + 20) w5
  Hal.wr32LeMem (descAp + 24) 0
  Hal.wr32LeMem (descAp + 28) 0
  let dCbase := descAp &&& (~~~(63 : UInt64))
  let dCend := (descAp + 32 + 63) &&& (~~~(63 : UInt64))
  Hal.dcacheClean dCbase (dCend - dCbase)
  Hal.wr32LeMem (ulInfoPa + (qBase + 3) * 4) nextFore
  Hal.dcacheClean ulInfoPa 0x1000
  Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x0081
  Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
  ensureCpAwakeForDoorbell
  if (((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4) == 0 then
    ModemPcie.setAp2CpWakeup true
  ModemPcie.modemWriteBar0 0 0x00010000
  let _ ← ModemPcie.modemReadBar0 0
  rmnetRef.set { r with txPkts := r.txPkts + 1, txSeq := r.txSeq + 1 }
  return true

def rmnetTxEthBridged (isQemuVirt : Bool) (eth : @& ByteArray) : BaseIO Bool := do
  match rmnetStripEthToIpv4 eth with
  | some ipv4 => rmnetTxIpPacket isQemuVirt ipv4
  | none => return false

private def getDlDone (st : IpcSeqState) (q : UInt32) : UInt32 :=
  if q == 0 then st.dlDone0 else if q == 1 then st.dlDone1 else if q == 2 then st.dlDone2 else st.dlDone3

private def setDlDone (st : IpcSeqState) (q v : UInt32) : IpcSeqState :=
  if q == 0 then { st with dlDone0 := v }
  else if q == 1 then { st with dlDone1 := v }
  else if q == 2 then { st with dlDone2 := v }
  else { st with dlDone3 := v }

private def getLroSt (st : IpcSeqState) (q : UInt32) : LroState :=
  if q == 0 then st.lro0 else if q == 1 then st.lro1 else if q == 2 then st.lro2 else st.lro3

private def setLroSt (st : IpcSeqState) (q : UInt32) (v : LroState) : IpcSeqState :=
  if q == 0 then { st with lro0 := v }
  else if q == 1 then { st with lro1 := v }
  else if q == 2 then { st with lro2 := v }
  else { st with lro3 := v }

/-- Splits Exynos 5400 PKTPROC DL hardware LRO (`LRO_FIRST_SEG=0x04`, `LRO_MID_SEG=0x02`, `LRO_LAST_SEG=0x01`)
    descriptors back into standalone IPv4+TCP packets so `Beeper`/`Tls13` receives every coalesced segment. -/
private def decodePktprocDlSeg (lro : UInt32) (raw : ByteArray) (st : LroState) : Option ByteArray × LroState := Id.run do
  let isFirst := (lro &&& 0x04) != 0
  let isMidOrLast := (lro &&& 0x03) != 0
  let isLast := (lro &&& 0x01) != 0
  if isFirst then
    if raw.size < 20 || (raw.get! 0 &&& 0xF0) != 0x40 then
      return (none, {})
    let tot := raw.size
    let mut pkt := (raw.set! 2 (tot >>> 8).toUInt8).set! 3 tot.toUInt8
    if pkt.get! 9 != 6 then
      return (some pkt, {})
    let ihl := ((pkt.get! 0) &&& 0x0F).toNat * 4
    if ihl < 20 || ihl + 20 > tot then
      return (some pkt, {})
    let doff := ((pkt.get! (ihl + 12) >>> 4) &&& 0x0F).toNat * 4
    let hdrLen := ihl + doff
    if doff < 20 || hdrLen > tot then
      return (some pkt, {})
    let tpl := extractBytes pkt 0 hdrLen
    if isLast then
      return (some pkt, {})
    -- Defer FIN until LRO_LAST_SEG; save template header + next TCP seq for MID/LAST descriptors
    pkt := pkt.set! (ihl + 13) (pkt.get! (ihl + 13) &&& 0xFE)
    let seq0 := readBe32At pkt (ihl + 4)
    let payLen := tot - hdrLen
    return (some pkt, { active := true, hdr := tpl, nextSeq := seq0 + payLen.toUInt32, ihl := ihl })
  else if isMidOrLast then
    if !st.active || st.hdr.size < 40 || st.ihl + 14 > st.hdr.size || raw.size == 0 then
      return (none, {})
    let tot := st.hdr.size + raw.size
    if tot > 1600 then
      return (none, {})
    let mut out := ByteArray.emptyWithCapacity tot
    for i in [:st.hdr.size] do out := out.push (st.hdr.get! i)
    for i in [:raw.size] do out := out.push (raw.get! i)
    out := (out.set! 2 (tot >>> 8).toUInt8).set! 3 tot.toUInt8
    let sq := st.nextSeq
    out := (out.set! (st.ihl + 4) (sq >>> 24).toUInt8).set! (st.ihl + 5) (sq >>> 16).toUInt8
    out := (out.set! (st.ihl + 6) (sq >>> 8).toUInt8).set! (st.ihl + 7) sq.toUInt8
    if !isLast then
      out := out.set! (st.ihl + 13) (out.get! (st.ihl + 13) &&& 0xFE)
    let nextSt : LroState := if isLast then {} else { st with nextSeq := sq + raw.size.toUInt32 }
    return (some out, nextSt)
  else
    if raw.size >= 20 && (raw.get! 0 &&& 0xF0) == 0x40 then
      return (some raw, {})
    return (none, {})

private def ringCopyOut (qBase : UInt64) (qSize tail : UInt32) (dstPa : UInt64) (len : UInt32) : BaseIO Unit := do
  let mut first := qSize - tail
  if first > len then first := len
  let second := len - first
  Hal.dcacheCivac (qBase + tail.toUInt64) first.toUInt64
  Hal.memmove dstPa (qBase + tail.toUInt64) first.toUInt64
  if second > 0 then
    Hal.dcacheCivac qBase second.toUInt64
    Hal.memmove (dstPa + first.toUInt64) qBase second.toUInt64

private def ringCopyIn (qBase : UInt64) (qSize head : UInt32) (srcPa : UInt64) (len : UInt32) : BaseIO Unit := do
  let mut first := qSize - head
  if first > len then first := len
  let second := len - first
  Hal.memmove (qBase + head.toUInt64) srcPa first.toUInt64
  Hal.dcacheClean (qBase + head.toUInt64) first.toUInt64
  if second > 0 then
    Hal.memmove qBase (srcPa + first.toUInt64) second.toUInt64
    Hal.dcacheClean qBase second.toUInt64

/-- Strictly iterative (zero-recursion, stack-safe) Exynos 5400 `PKTPROC` DL poller across Q0..Q3
    with per-queue hardware LRO splitting (`LRO_FIRST_SEG`/`LRO_MID_SEG`/`LRO_LAST_SEG`). -/
private def pollPktprocDlOnce (r : RmnetState) : BaseIO (Option ByteArray) := do
  let dlInfoPa := modemShmemGb3Base
  for _ in [:32] do
    Hal.dcacheCivac dlInfoPa 0x1000
    let st ← ipcSeqRef.get
    let mut processed := false
    for q in [:4] do
      let qU := q.toUInt32
      let qOff : UInt64 := (1 + q * 5).toUInt64 * 4
      let numDesc ← Hal.rd32LeMem (dlInfoPa + qOff + 4)
      let fore    ← Hal.rd32LeMem (dlInfoPa + qOff + 12)
      let rear    ← Hal.rd32LeMem (dlInfoPa + qOff + 16)
      let done := getDlDone st qU
      if numDesc == 2048 && rear < 2048 && done != rear then
        processed := true
        let idx := done &&& 2047
        let descAp := dlInfoPa + 0x1000 + q.toUInt64 * 0x8000 + idx.toUInt64 * 16
        Hal.dcacheCivac (descAp &&& (~~~(63 : UInt64))) 64
        let w0 ← Hal.rd32LeMem (descAp + 0)
        let w1 ← Hal.rd32LeMem (descAp + 4)
        let w2 ← Hal.rd32LeMem (descAp + 8)
        let cpPaddr := w0.toUInt64 ||| ((w1.toUInt64 &&& 0x0F) <<< 32)
        let dlStatus := (w1 >>> 16) &&& 0xFF
        let dlLro    := (w1 >>> 24) &&& 0x1F
        let pktLen   := w2 &&& 0xFFFF
        dlStMaskRef.set ((← dlStMaskRef.get) ||| dlStatus)
        dlLroMaskRef.set ((← dlLroMaskRef.get) ||| dlLro)
        let cpBuffBase : UInt64 := 0x20100000 + q.toUInt64 * 0x006C0000
        let mut retPkt : Option ByteArray := none
        let mut nextLro : LroState := getLroSt st qU
        if (dlStatus &&& 1) != 0 && pktLen >= 1 && pktLen <= 1584 && cpPaddr >= cpBuffBase then
          let buffOff := cpPaddr - cpBuffBase
          if buffOff + pktLen.toUInt64 <= 0x006C0000 then
            let pktAp := dlInfoPa + 0x100000 + q.toUInt64 * 0x006C0000 + buffOff
            let pcbase := pktAp &&& (~~~(63 : UInt64))
            let pclen := ((pktAp + pktLen.toUInt64 + 63) &&& (~~~(63 : UInt64))) - pcbase
            Hal.dcacheCivac pcbase pclen
            let isLroCont := (dlLro &&& 0x03) != 0 && (dlLro &&& 0x04) == 0
            let firstByte ← Hal.rd8 pktAp
            -- Avoid allocating a ByteArray for non-IPv4 packets (e.g. IPv6 RA/ND) when not in an LRO chain
            if isLroCont || (pktLen >= 20 && (firstByte &&& 0xF0) == 0x40) then
              let raw ← Hal.readBytes pktAp pktLen
              let (decoded, lro') := decodePktprocDlSeg dlLro raw nextLro
              retPkt := decoded
              nextLro := lro'
              if decoded.isSome then
                if (dlLro &&& 0x04) != 0 then dlLroFirstRef.set ((← dlLroFirstRef.get) + 1)
                else if (dlLro &&& 0x02) != 0 then dlLroMidRef.set ((← dlLroMidRef.get) + 1)
                else if (dlLro &&& 0x01) != 0 then dlLroLastRef.set ((← dlLroLastRef.get) + 1)
                else dlNormV4Ref.set ((← dlNormV4Ref.get) + 1)
              else
                dlDropRef.set ((← dlDropRef.get) + 1)
            else
              nextLro := {}
              dlDropRef.set ((← dlDropRef.get) + 1)
          else
            dlDropRef.set ((← dlDropRef.get) + 1)
        else
          dlDropRef.set ((← dlDropRef.get) + 1)
        -- Recycle 16B DL descriptor
        let newCp := cpBuffBase + (idx.toUInt64 <<< 11)
        let ctlHi : UInt32 := (if idx == 0 then 0x00008000 else 0) ||| (if idx == 2047 then 0x00000800 else 0)
        Hal.wr32LeMem (descAp + 0) newCp.toUInt32
        Hal.wr32LeMem (descAp + 4) ctlHi
        Hal.wr32LeMem (descAp + 8) 0
        Hal.wr32LeMem (descAp + 12) 0
        Hal.dcacheClean (descAp &&& (~~~(63 : UInt64))) 64
        let st1 := setDlDone st qU ((idx + 1) &&& 2047)
        ipcSeqRef.set (setLroSt st1 qU nextLro)
        Hal.wr32LeMem (dlInfoPa + qOff + 12) ((fore + 1) &&& 2047)
        Hal.dcacheClean dlInfoPa 0x1000
        match retPkt with
        | some pkt =>
          rmnetRef.set { r with rxPkts := r.rxPkts + 1, rxSeq := r.rxSeq + 1 }
          return some pkt
        | none => break
    if !processed then break
  return none

def rmnetPollRxIpPacket (isQemuVirt : Bool) : BaseIO (Option ByteArray) := do
  let m ← modemRef.get
  let r ← rmnetRef.get
  if !m.cellEn || !m.pcieUp || m.fwStage < 3 || !r.up || r.simStatus != simReady then
    return none
  if isQemuVirt then return none
  match ← pollPktprocDlOnce r with
  | some pkt => return some pkt
  | none =>
    -- Drain `RAW_RXQ` (`0xEA600000`) iteratively: always advance `tail` past non-PDP (`ch=41` RFS),
    -- IPv6, or oversized (`flen > 1600`) frames and resync on bad headers so the ring can never wedge.
    let htPa := modemIpcShmemBase + shmemRawHtOff + 8
    let qSz := shmemRawRxQSize.toUInt32
    let qBase := modemIpcShmemBase + shmemRawRxBaseOff
    for _ in [:32] do
      Hal.dcacheCivac modemIpcShmemBase 64
      let head ← Hal.rd32LeMem htPa
      let tail ← Hal.rd32LeMem (htPa + 4)
      if head == tail || head >= qSz || tail >= qSz then break
      let usage := circUsage qSz head tail
      if usage < 12 then break
      ringCopyOut qBase qSz tail udlFramePa 12
      let sync ← Hal.rd16LeMem udlFramePa
      let flen := (← Hal.rd16LeMem (udlFramePa + 6)).toUInt32
      let ch ← Hal.rd8 (udlFramePa + 8)
      if sync != 0xABCD || flen < 12 || flen > 65536 then
        rawBadRef.set ((← rawBadRef.get) + 1)
        let step : UInt32 := if usage >= 8 then 8 else usage
        Hal.wr32LeMem (htPa + 4) (circAdvance qSz tail step)
        Hal.dcacheCivac modemIpcShmemBase 64
      else
        let tot := flen + exynosPad8 flen
        if usage < tot then break
        if flen > (← rawMaxLenRef.get) then rawMaxLenRef.set flen
        if ch >= 180 && flen >= 32 && flen <= 1600 then
          -- Single-copy: header bytes [0..11] already copied into EL2 `udlFramePa`; copy only payload [12..flen) once.
          ringCopyOut qBase qSz (circAdvance qSz tail 12) (udlFramePa + 12) (flen - 12)
          Hal.wr32LeMem (htPa + 4) (circAdvance qSz tail tot)
          Hal.dcacheCivac modemIpcShmemBase 64
          let v0 ← Hal.rd8 (udlFramePa + 12)
          if (v0 &&& 0xF0) == 0x40 then
            rawV4Ref.set ((← rawV4Ref.get) + 1)
            let pkt ← Hal.readBytes (udlFramePa + 12) (flen - 12)
            rmnetRef.set { r with rxPkts := r.rxPkts + 1, rxSeq := r.rxSeq + 1 }
            return some pkt
          else
            rawV6Ref.set ((← rawV6Ref.get) + 1)
        else
          Hal.wr32LeMem (htPa + 4) (circAdvance qSz tail tot)
          Hal.dcacheCivac modemIpcShmemBase 64
          if ch >= 180 && flen > 1600 then
            rawBigPdpRef.set ((← rawBigPdpRef.get) + 1)
          else
            rawSkipRef.set ((← rawSkipRef.get) + 1)
    return none

/-! ## Unified Wi-Fi -> LTE (`rmnet0`) Network Routing Helpers & Route Epoch -/

initialize routeEpochRef   : IO.Ref UInt32 ← IO.mkRef 1
initialize lastRouteSigRef : IO.Ref UInt64 ← IO.mkRef 0

def getRouteEpoch : BaseIO UInt32 := routeEpochRef.get

def bumpRouteEpoch : BaseIO Unit :=
  routeEpochRef.modify (· + 1)

/-- Computes the active route signature `(ifaceKind << 32) | myIp` (`1=wifi, 2=lte, 0=none`)
    and automatically bumps `routeEpochRef` whenever the active interface or IPv4 changes. -/
def refreshRouteEpoch (wRef : @& IO.Ref WifiKexec.WdevState) : BaseIO UInt32 := do
  let w ← wRef.get
  let sig : UInt64 ←
    if w.active && w.dhcpIp != 0 then
      pure (((1 : UInt64) <<< 32) ||| w.dhcpIp.toUInt64)
    else if ← isRmnetReady then
      let r ← rmnetRef.get
      pure (((2 : UInt64) <<< 32) ||| r.ipv4Be.toUInt64)
    else
      pure 0
  let prev ← lastRouteSigRef.get
  if sig != prev then
    lastRouteSigRef.set sig
    routeEpochRef.modify (· + 1)
  routeEpochRef.get

def activeRouteTag (wRef : @& IO.Ref WifiKexec.WdevState) : BaseIO String := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then return "wifi"
  if ← isRmnetReady then return "lte"
  return "none"

def isNetReady (wRef : @& IO.Ref WifiKexec.WdevState) : BaseIO Bool := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then return true
  isRmnetReady

/-- Returns `(myIp, myMacHi, myMacLo, subnetMask, dnsIp)` preferring Wi-Fi if active, else `rmnet0`. -/
def netCfg (wRef : @& IO.Ref WifiKexec.WdevState) : BaseIO (Option (UInt32 × UInt32 × UInt32 × UInt32 × UInt32)) := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then
    let dns := if w.dnsIp != 0 then w.dnsIp else 0x01010101
    return some (w.dhcpIp, w.myMacHi, w.myMacLo, w.dhcpMask, dns)
  if ← isRmnetReady then
    let r ← rmnetRef.get
    let dns := if r.dnsBe != 0 then r.dnsBe else 0x01010101
    return some (r.ipv4Be, 0x0200, 0x00000002, 0xFFFFFFFF, dns)
  return none

def netMaybeReplyArp (wRef : @& IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Unit := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then
    WifiKexec.maybeReplyArp wRef eth

def netTxEth (wRef : @& IO.Ref WifiKexec.WdevState) (eth : @& ByteArray) : BaseIO Bool := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then
    WifiKexec.txEthFrame wRef eth
  else
    rmnetTxEthBridged false eth

initialize ulKickLastMsRef : IO.Ref UInt64 ← IO.mkRef 0

def netDrainTxCmpl (wRef : @& IO.Ref WifiKexec.WdevState) : BaseIO Unit := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then
    let _ ← WifiKexec.drainTxCmpl wRef
  else if ← isRmnetReady then
    let now ← Hal.timeMs
    let last ← ulKickLastMsRef.get
    if last == 0 || now >= last + 25 then
      ulKickLastMsRef.set now
      Hal.dcacheCivac modemIpcShmemBase 64
      if (← Hal.rd32LeMem modemIpcShmemBase) == 0x000000AA then
        let ulInfoPa := modemPktprocUlBase
        Hal.dcacheCivac ulInfoPa 0x1000
        let numDesc ← Hal.rd32LeMem (ulInfoPa + 32)
        let fore    ← Hal.rd32LeMem (ulInfoPa + 40)
        let rear    ← Hal.rd32LeMem (ulInfoPa + 44)
        if numDesc == 880 && fore < numDesc && rear < numDesc && fore != rear then
          ensureCpAwakeForDoorbell
          if (((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4) == 0 then
            ModemPcie.setAp2CpWakeup true
          Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x0081
          Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
          ModemPcie.modemWriteBar0 0 0x00010000
          let _ ← ModemPcie.modemReadBar0 0

def netPollRxEth (wRef : @& IO.Ref WifiKexec.WdevState) : BaseIO (Option ByteArray) := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then
    WifiKexec.pollRxEth wRef
  else if ← isRmnetReady then
    match ← rmnetPollRxIpPacket false with
    | some ipv4 => pure (rmnetWrapIpv4ToEth ipv4 0x0200 0x00000001 0x0200 0x00000002)
    | none => pure none
  else
    return none

def netResolveNextHopMac (wRef : @& IO.Ref WifiKexec.WdevState) (dstIp : UInt32)
    (wifiArpFn : (@& IO.Ref WifiKexec.WdevState) → UInt32 → BaseIO (Option (UInt32 × UInt32))) : BaseIO (Option (UInt32 × UInt32)) := do
  let w ← wRef.get
  if w.active && w.dhcpIp != 0 then
    wifiArpFn wRef dstIp
  else if ← isRmnetReady then
    return some (0x0200, 0x00000001)
  else
    return none

/-! ## `modem_a` / `efs` / `modem_userdata` / `persist` Discovery & Samsung TOC -/

private def readAsciiName (pa : UInt64) (maxBytes : Nat) : BaseIO String := do
  let mut out : List Char := []
  for i in [:maxBytes] do
    let b ← Hal.rd8 (pa + i.toUInt64)
    if b == 0 then break
    out := Char.ofNat b.toNat :: out
  return String.ofList out.reverse

private def findModemBinInode
    (ufsArena : @& Hal.UfsDmaArena) (modemALba0 workAreaPa : UInt64) : BaseIO (Option (Ext4.SuperInfo × UInt64 × UInt64 × String)) := do
  let workBlkPa := workAreaPa + 0x0000
  let fInoPa    := workAreaPa + 0x6000
  if !(← Ext4.readPartitionBlock false ufsArena 0 modemALba0 0 workBlkPa) then
    return none
  let sb ← Ext4.parseSuperInfo workBlkPa
  if !sb.isValid then return none
  match ← Ext4.resolvePathInode false ufsArena 0 modemALba0 "images/default" workAreaPa with
  | some (ft, linkIno) =>
    let info ← Ext4.loadInode false ufsArena 0 modemALba0 sb linkIno workBlkPa fInoPa
    let fSz := info.sizeLo.toUInt64
    if (ft == 7 || (info.valid && !info.isDir)) && fSz > 0 && fSz <= 60 then
      let target ← readAsciiName fInoPa fSz.toNat
      let dirPath := "images/" ++ target
      match ← Ext4.resolvePathInode false ufsArena 0 modemALba0 (dirPath ++ "/modem.bin") workAreaPa with
      | some (_, binIno) =>
        let bInfo ← Ext4.loadInode false ufsArena 0 modemALba0 sb binIno workBlkPa fInoPa
        if bInfo.valid && !bInfo.isDir && bInfo.sizeLo > 0 then
          return some (sb, binIno, bInfo.sizeLo.toUInt64, dirPath)
      | none => pure ()
  | none => pure ()
  for p in ["modem.bin", "images/modem.bin"] do
    match ← Ext4.resolvePathInode false ufsArena 0 modemALba0 p workAreaPa with
    | some (_, binIno) =>
      let bInfo ← Ext4.loadInode false ufsArena 0 modemALba0 sb binIno workBlkPa fInoPa
      if bInfo.valid && !bInfo.isDir && bInfo.sizeLo > 0 then
        let dirPath := if p == "images/modem.bin" then "images" else ""
        return some (sb, binIno, bInfo.sizeLo.toUInt64, dirPath)
    | none => pure ()
  return none

private def parseModemTocFromExt4
    (ufsArena : @& Hal.UfsDmaArena) (modemALba0 : UInt64) (sb : @& Ext4.SuperInfo)
    (binIno binSz workAreaPa tocBufPa : UInt64) : BaseIO ModemToc := do
  let rdLen := if binSz < 512 then binSz else 512
  let n ← Ext4.readFileRange false ufsArena 0 modemALba0 sb binIno 0 rdLen tocBufPa workAreaPa
  if n < 64 then return {}
  let mut toc : ModemToc := {}
  let mut sawToc := false
  let mut ents : List TocEntry := []
  for i in [:16] do
    let entPa := tocBufPa + i.toUInt64 * 32
    let nm ← readAsciiName entPa 12
    let eOff  ← Hal.rd32LeMem (entPa + 12)
    let eMOff ← Hal.rd32LeMem (entPa + 16)
    let eSize ← Hal.rd32LeMem (entPa + 20)
    let eCrc  ← Hal.rd32LeMem (entPa + 24)
    if nm != "" then
      ents := { name := nm, bOff := eOff, mOff := eMOff, size := eSize, crc := eCrc } :: ents
    if nm == "TOC" then
      sawToc := true
    else if nm == "BOOT" then
      toc := { toc with bootOff := eOff, bootSize := eSize }
    else if nm == "PSP" then
      toc := { toc with pspOff := eOff, pspSize := eSize }
    else if nm == "MAIN" then
      toc := { toc with mainOff := eOff, mainSize := eSize }
    else if nm == "VSS" then
      toc := { toc with vssOff := eOff, vssSize := eSize }
    else if nm == "INFO" then
      toc := { toc with infoOff := eOff, infoSize := eSize }
  return { toc with valid := sawToc && toc.bootSize > 0, entries := ents.reverse }

private def stageExt4SliceToDma
    (ufsArena : @& Hal.UfsDmaArena) (modemALba0 : UInt64) (sb : @& Ext4.SuperInfo)
    (binIno fileOff len dstPa workAreaPa : UInt64) : BaseIO UInt64 := do
  if len == 0 then return 0
  let n ← Ext4.readFileRange false ufsArena 0 modemALba0 sb binIno fileOff len dstPa workAreaPa
  if n > 0 then
    Hal.dcacheCivac dstPa ((n + 63) &&& (~~~(63 : UInt64)))
  return n

private def findModemAPartitionLba (scratchBase : UInt64) : BaseIO UInt64 := do
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
  if !alreadyUp then
    if scratchBase != 0 then
      let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
        (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
    let _ ← Ufs.ufsWakeAndLinkup false
    let _ ← Ufs.nopPing false ufsArena
    let _ ← Ufs.deviceInit false ufsArena
  match ← Ufs.findGptPartition false ufsArena "modem_a" with
  | some (lba, _) => return lba
  | none => return 0

/-! ## Exynos 5400 `SHMEM_IPC` + `PKTPROC` Init + Handover Block -/

private def initPktprocDl : BaseIO Unit := do
  let st ← ipcSeqRef.get
  ipcSeqRef.set { st with dlDone0 := 0, dlDone1 := 0, dlDone2 := 0, dlDone3 := 0, lro0 := {}, lro1 := {}, lro2 := {}, lro3 := {} }
  let dlInfoPa := modemShmemGb3Base
  Hal.memzero dlInfoPa 0x1000
  Hal.wr32LeMem dlInfoPa 0x00063054
  for q in [:4] do
    let cpDesc : UInt32 := 0x20001000 + q.toUInt32 * 0x00008000
    let cpBuff : UInt32 := 0x20100000 + q.toUInt32 * 0x006C0000
    let descBase := dlInfoPa + 0x1000 + q.toUInt64 * 0x8000
    for i in [:2048] do
      let ctlHi : UInt32 := (if i == 0 then 0x00008000 else 0) ||| (if i == 2047 then 0x00000800 else 0)
      let d := descBase + i.toUInt64 * 16
      Hal.wr32LeMem (d + 0) (cpBuff + i.toUInt32 * 2048)
      Hal.wr32LeMem (d + 4) ctlHi
      Hal.wr32LeMem (d + 8) 0
      Hal.wr32LeMem (d + 12) 0
    let baseOff := (1 + q * 5).toUInt64 * 4
    Hal.wr32LeMem (dlInfoPa + baseOff + 0) cpDesc
    Hal.wr32LeMem (dlInfoPa + baseOff + 4) 2048
    Hal.wr32LeMem (dlInfoPa + baseOff + 8) cpBuff
    Hal.wr32LeMem (dlInfoPa + baseOff + 12) 2047
    Hal.wr32LeMem (dlInfoPa + baseOff + 16) 0
  Hal.dcacheClean dlInfoPa 0x21000

private def initPktprocUl (preserveCpHdr : Bool) : BaseIO Unit := do
  let ulInfoPa := modemPktprocUlBase
  if !preserveCpHdr then
    Hal.memzero ulInfoPa 0x1000
    Hal.memzero (ulInfoPa + 0x1000) 0x14A00
    Hal.wr32LeMem (ulInfoPa + 0) 2
    Hal.wr32LeMem (ulInfoPa + 4) 0
  else
    Hal.dcacheCivac ulInfoPa 0x1000
    let w0 ← Hal.rd32LeMem ulInfoPa
    Hal.wr32LeMem ulInfoPa ((w0 &&& 0xFFFFFFF0) ||| 2)
  -- Q0: HIPRIO (1760 * 1024 B)
  Hal.wr32LeMem (ulInfoPa + 8)  0x21C01000
  Hal.wr32LeMem (ulInfoPa + 12) 1760
  Hal.wr32LeMem (ulInfoPa + 16) 0x21C90000
  Hal.wr32LeMem (ulInfoPa + 20) 0
  Hal.wr32LeMem (ulInfoPa + 24) 0
  -- Q1: NORM (880 * 2048 B)
  Hal.wr32LeMem (ulInfoPa + 28) 0x21C0EC00
  Hal.wr32LeMem (ulInfoPa + 32) 880
  Hal.wr32LeMem (ulInfoPa + 36) 0x21E48000
  Hal.wr32LeMem (ulInfoPa + 40) 0
  Hal.wr32LeMem (ulInfoPa + 44) 0
  Hal.dcacheClean ulInfoPa (if preserveCpHdr then 0x1000 else 0x15A00)

private def resolveAndCacheHwCfg (ufsArena : @& Hal.UfsDmaArena) (modemALba : UInt64)
    (dirPathOpt : Option String := none) (sbOpt : Option Ext4.SuperInfo := none)
    : BaseIO (ModemFs.HwCfgMatch × Bool × String) := do
  let fdt ← fdtInfoRef.get
  let plat  : UInt32 := if fdt.cdtValid then fdt.cdtPlatform else 6
  let prod  : UInt32 := if fdt.cdtValid then fdt.cdtProduct  else 8
  let stage : UInt32 := if fdt.cdtValid then fdt.cdtStage    else 6
  let maj   : UInt32 := if fdt.cdtValid then fdt.cdtMajor    else 1
  let minr  : UInt32 := if fdt.cdtValid then fdt.cdtMinor    else 0
  let sku   : UInt32 := if fdt.cdtValid then fdt.cdtRfSku    else 0
  let mhw   : UInt32 := if fdt.cdtValid then fdt.cdtModemHw  else 0
  let rfsub : UInt32 := if fdt.cdtValid then fdt.cdtRfSub    else 0
  if modemALba != 0 then
    let sbDirOpt ←
      match sbOpt, dirPathOpt with
      | some sb, some dp => pure (some (sb, dp))
      | _, _ =>
        match ← findModemBinInode ufsArena modemALba modemExt4WorkPa with
        | some (sb, _, _, dp) => pure (some (sb, dp))
        | none => pure none
    if let some (sb, dirPath) := sbDirOpt then
      let cands :=
        if dirPath == "" then ["hardware_config.json", "image/hardware_config.json"]
        else [dirPath ++ "/hardware_config.json", "hardware_config.json"]
      for cand in cands do
        match ← Ext4.resolvePathInode false ufsArena 0 modemALba cand modemExt4WorkPa with
        | some (_, jIno) =>
          match ← Ext4.prepareInodeFast false ufsArena 0 modemALba sb jIno modemExt4WorkPa with
          | some jSz =>
            if jSz > 0 && jSz <= rfCfgGzMax then
              let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 modemALba modemExt4WorkPa modemUfsStagePa rfCfgGzPa 0 jSz
              if got == jSz then
                let bs ← Hal.readBytes rfCfgGzPa got.toUInt32
                if let some d := ModemFs.parseHardwareConfigJsonDiag bs plat prod stage maj minr sku rfsub mhw then
                  let tag := "json(stg=" ++ Nat.repr d.stage.toNat ++ "/" ++ Nat.repr d.major.toNat ++ "/" ++
                    Nat.repr d.minor.toNat ++ ",c=" ++ Nat.repr d.candCount ++ ",t=" ++ Nat.repr d.tier ++ ")"
                  resolvedHwCfgRef.set (some (d.matched, true, tag))
                  return (d.matched, true, tag)
          | none => pure ()
        | none => pure ()
  let fb := ModemFs.resolveHwCfgMatch plat prod sku rfsub
  resolvedHwCfgRef.set (some (fb, false, "fallback"))
  return (fb, false, "fallback")

private def writeHandoverBlock (cpsig : @& ByteArray) : BaseIO Unit := do
  let fdt ← fdtInfoRef.get
  let plat  : UInt32 := if fdt.cdtValid then fdt.cdtPlatform else 6
  let prod  : UInt32 := if fdt.cdtValid then fdt.cdtProduct  else 8
  let stage : UInt32 := if fdt.cdtValid then fdt.cdtStage    else 6
  let maj   : UInt32 := if fdt.cdtValid then fdt.cdtMajor    else 1
  let minr  : UInt32 := if fdt.cdtValid then fdt.cdtMinor    else 0
  let var   : UInt32 := if fdt.cdtValid then fdt.cdtVariant  else 0
  let sku   : UInt32 := if fdt.cdtValid then fdt.cdtRfSku    else 0
  let mhw   : UInt32 := if fdt.cdtValid then fdt.cdtModemHw  else 0
  let rfsub : UInt32 := if fdt.cdtValid then fdt.cdtRfSub    else 0
  let m ← match ← resolvedHwCfgRef.get with
    | some (cached, _, _) => pure cached
    | none => pure (ModemFs.resolveHwCfgMatch plat prod sku rfsub)
  let rfid : UInt32 := if fdt.platRfidValid && fdt.platRfid != 0 then fdt.platRfid else m.rfid
  let hbPa := modemIpcShmemBase + 0x082C
  Hal.memzero hbPa 164
  Hal.wr32LeMem (hbPa + 0x00) 1
  Hal.wr32LeMem (hbPa + 0x04) plat
  Hal.wr32LeMem (hbPa + 0x08) m.hwinfo
  Hal.wr32LeMem (hbPa + 0x0C) maj
  Hal.wr32LeMem (hbPa + 0x10) minr
  Hal.wr32LeMem (hbPa + 0x14) sku
  Hal.wr32LeMem (hbPa + 0x18) mhw
  Hal.wr32LeMem (hbPa + 0x1C) 0
  Hal.wr32LeMem (hbPa + 0x20) 0
  Hal.wr32LeMem (hbPa + 0x24) (if fdt.modemFlagValid then fdt.modemFlag else 0)
  Hal.wr32LeMem (hbPa + 0x28) rfsub
  Hal.wr32LeMem (hbPa + 0x2C) rfid
  Hal.wr32LeMem (hbPa + 0x30) prod
  Hal.wr32LeMem (hbPa + 0x34) stage
  Hal.wr32LeMem (hbPa + 0x38) var
  Hal.wr32LeMem (hbPa + 0x3C) 0
  let n1 := if fdt.imei1.size <= 15 then fdt.imei1.size else 15
  for i in [:n1] do Hal.wr8 (hbPa + 0x40 + i.toUInt64) (fdt.imei1.get! i)
  let n2 := if fdt.imei2.size <= 15 then fdt.imei2.size else 15
  for i in [:n2] do Hal.wr8 (hbPa + 0x50 + i.toUInt64) (fdt.imei2.get! i)
  let ns := if cpsig.size <= 64 then cpsig.size else 64
  for i in [:ns] do Hal.wr8 (hbPa + 0x60 + i.toUInt64) (cpsig.get! i)

private def initShmemIpc (cpsig : @& ByteArray) : BaseIO Unit := do
  ipcSeqRef.set {}
  Hal.memzero modemShmemGb3Base 0x1000
  Hal.memzero modemPktprocUlBase 0x1000
  Hal.memzero modemMsiRmemBase 0x1000
  Hal.dcacheClean modemShmemGb3Base 0x1000
  Hal.dcacheClean modemPktprocUlBase 0x1000
  Hal.dcacheClean modemMsiRmemBase 0x1000
  initPktprocUl false
  Hal.memzero modemIpcShmemBase 0x4000
  Hal.memzero (modemIpcShmemBase + 0x00400000) 0x1000
  Hal.dcacheClean (modemIpcShmemBase + 0x00400000) 0x1000
  Hal.wr32LeMem (modemIpcShmemBase + 0x0000) 0x0000BDBD
  Hal.wr32LeMem (modemIpcShmemBase + 0x0004) 1
  Hal.wr32LeMem (modemIpcShmemBase + 0x0064) 0x00400000
  Hal.wr32LeMem (modemIpcShmemBase + 0x0070) 0x000000A0
  Hal.wr32LeMem (modemIpcShmemBase + shmemAp2CpUnitedStatusOff) ap2cpUnitedStatusDefault
  writeHandoverBlock cpsig
  Hal.dcacheClean modemIpcShmemBase 0x4000
  pcieArmWatermark false

/-! ## Exynos 5400 `STD_UDL` Firmware Upload & Online Handshake -/

private def checkUdlVolDownAbort : BaseIO Bool := do
  if ((← Power.readButtons false) &&& Power.btnVolDown) != 0 then
    let _ ← Usb.rebootToFastboot false
    return true
  return false

private def udlTxFrame (payLen timeoutMs : UInt32) : BaseIO Bool := do
  let st ← ipcSeqRef.get
  let fseq := st.udlFrameSeq + 1
  let cseq := st.udlChSeq + 1
  ipcSeqRef.set { st with udlFrameSeq := fseq, udlChSeq := cseq }
  let flen := 12 + payLen
  let pad := exynosPad8 flen
  let total := flen + pad
  Hal.wr16LeMem (udlFramePa + 0) 0xABCD
  Hal.wr16LeMem (udlFramePa + 2) fseq
  Hal.wr16LeMem (udlFramePa + 4) 0xC000
  Hal.wr16LeMem (udlFramePa + 6) flen.toUInt16
  Hal.wr8 (udlFramePa + 8) exynosBootCh
  Hal.wr8 (udlFramePa + 9) cseq
  Hal.wr8 (udlFramePa + 10) 0
  Hal.wr8 (udlFramePa + 11) 0
  if pad > 0 then Hal.memzero (udlFramePa + flen.toUInt64) pad.toUInt64
  let qSz := shmemRawTxQSize.toUInt32
  let htPa := modemIpcShmemBase + shmemRawHtOff
  let frq ← Hal.cntfrq
  let ticks := (frq / 1000) * (if timeoutMs != 0 then timeoutMs.toUInt64 else 3000)
  let btnStep := frq / 10
  let t0 ← Hal.cntpct
  let mut nextBtn := t0 + btnStep
  let mut txH : UInt32 := 0
  let mut ok := false
  while !ok do
    Hal.dcacheCivac modemIpcShmemBase 64
    txH ← Hal.rd32LeMem htPa
    let txT ← Hal.rd32LeMem (htPa + 4)
    if circSpace qSz txH txT >= total then
      ok := true
    else
      let now ← Hal.cntpct
      if now >= nextBtn then
        if ← checkUdlVolDownAbort then return false
        nextBtn := now + btnStep
      if now - t0 >= ticks then return false
  ringCopyIn (modemIpcShmemBase + shmemRawTxBaseOff) qSz txH udlFramePa total
  Hal.wr32LeMem htPa (circAdvance qSz txH total)
  Hal.dcacheCivac modemIpcShmemBase 64
  return true

private def udlRxU32 (timeoutMs : UInt32) : BaseIO (Option UInt32) := do
  let qSz := shmemRawRxQSize.toUInt32
  let htPa := modemIpcShmemBase + shmemRawHtOff + 8
  let qBase := modemIpcShmemBase + shmemRawRxBaseOff
  let frq ← Hal.cntfrq
  let ticks := (frq / 1000) * (if timeoutMs != 0 then timeoutMs.toUInt64 else 3000)
  let btnStep := frq / 10
  let t0 ← Hal.cntpct
  let mut nextBtn := t0 + btnStep
  let mut rxT : UInt32 := 0
  let mut usage : UInt32 := 0
  while usage < 16 do
    Hal.dcacheCivac modemIpcShmemBase 64
    let rxH ← Hal.rd32LeMem htPa
    rxT ← Hal.rd32LeMem (htPa + 4)
    usage := circUsage qSz rxH rxT
    if usage < 16 then
      let now ← Hal.cntpct
      if now >= nextBtn then
        if ← checkUdlVolDownAbort then return none
        nextBtn := now + btnStep
      if now - t0 >= ticks then return none
  ringCopyOut qBase qSz rxT (udlFramePa + 0xF000) 16
  let sync ← Hal.rd16LeMem (udlFramePa + 0xF000)
  let flen := (← Hal.rd16LeMem (udlFramePa + 0xF006)).toUInt32
  if sync != 0xABCD || flen < 16 || flen > 0x1000 then return none
  let total := flen + exynosPad8 flen
  while usage < total do
    let now ← Hal.cntpct
    if now >= nextBtn then
      if ← checkUdlVolDownAbort then return none
      nextBtn := now + btnStep
    if now - t0 >= ticks then return none
    Hal.dcacheCivac modemIpcShmemBase 64
    let rxH ← Hal.rd32LeMem htPa
    rxT ← Hal.rd32LeMem (htPa + 4)
    usage := circUsage qSz rxH rxT
  let resp ← Hal.rd32LeMem (udlFramePa + 0xF00C)
  Hal.wr32LeMem (htPa + 4) (circAdvance qSz rxT total)
  Hal.dcacheCivac modemIpcShmemBase 64
  return some resp

private def udlSendCtrlStep (opKind stageId isBoot : UInt32) (hasArg : Bool) (argU32 timeoutMs : UInt32) : BaseIO Bool := do
  let pair := udlCmdPair opKind stageId isBoot
  let req := pair.toUInt32
  let exp := (pair >>> 32).toUInt32
  Hal.wr32LeMem (udlFramePa + 12) req
  let plen : UInt32 := if hasArg then 8 else 4
  if hasArg then Hal.wr32LeMem (udlFramePa + 16) argU32
  if !(← udlTxFrame plen timeoutMs) then return false
  match ← udlRxU32 timeoutMs with
  | some rx => return rx == exp
  | none => return false

private inductive UdlSrc
  | none
  | ext4Preloaded (baseOff : UInt64)
  | mem (basePa : UInt64) (lim : UInt32)
  | f2fs (fs : ModemFs.F2fsCtx) (f : ModemFs.F2fsFile) (lim : UInt32)

private def findTocEntryAt : List TocEntry → Nat → Option TocEntry
  | [], _ => none
  | e :: _, 0 => some e
  | _ :: rest, n + 1 => findTocEntryAt rest n

private def udlRunStage (ufsArena : @& Hal.UfsDmaArena) (modemALba0 : UInt64) (toc : @& ModemToc)
    (stageId flags srcKind timeoutMs : UInt32) (rfRawSz : UInt32)
    (efsOpt : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile × ModemFs.F2fsFile))
    (udataOpt : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile))
    (scratchBase : UInt64) (logStep : String → BaseIO Unit) : BaseIO Bool := do
  let emit := fun (msg : String) => do
    if scratchBase != 0 then Console.println scratchBase msg
    logStep msg
  let tocIdx : Nat := if stageId == 1 then 0 else if stageId == 0 then 1 else stageId.toNat
  let mut boff : UInt32 := 0
  let mut totalSz : UInt32 := 0
  let mut crc : UInt32 := 0
  if (flags &&& 0x06) != 0 then
    let some ent := findTocEntryAt toc.entries tocIdx | return false
    boff := ent.bOff
    totalSz := ent.size
    crc := ent.crc
    if (flags &&& 0x02) != 0 && totalSz == 0 then return false
  let verbose := stageId == 3 || totalSz >= 0x100000
  if verbose then
    emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " sz=" ++ Nat.repr totalSz.toNat ++ " ctrl_start")
  if (flags &&& 0x01) != 0 then
    if !(← udlSendCtrlStep 0 stageId 0 false 0 timeoutMs) then
      if verbose then emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " ctrl_fail")
      return false
  if (flags &&& 0x02) != 0 then
    let cpair := udlCmdPair 1 stageId 0
    let creq := cpair.toUInt32
    let cexp := (cpair >>> 32).toUInt32
    let mss : UInt32 := if (flags &&& 0x20) != 0 then 0x7D00 else 0xC000
    let mut srcLim := totalSz
    let mut src : UdlSrc := UdlSrc.none
    if srcKind == 0 then
      src := UdlSrc.ext4Preloaded boff.toUInt64
    else if srcKind == 2 && rfRawSz > 0 then
      let lim := if rfRawSz <= totalSz then rfRawSz else totalSz
      srcLim := lim
      src := UdlSrc.mem rfCfgRawPa lim
    else if srcKind == 3 then
      if let some (fs, nvN, _) := efsOpt then
        let lim := if nvN.size < srcLim.toUInt64 then nvN.size.toUInt32 else srcLim
        srcLim := lim
        src := UdlSrc.f2fs fs nvN lim
    else if srcKind == 4 then
      if let some (fs, _, nvP) := efsOpt then
        let lim := if nvP.size < srcLim.toUInt64 then nvP.size.toUInt32 else srcLim
        srcLim := lim
        src := UdlSrc.f2fs fs nvP lim
    else if srcKind == 5 then
      if let some (fs, rpl) := udataOpt then
        let lim := if rpl.size < srcLim.toUInt64 then rpl.size.toUInt32 else srcLim
        srcLim := lim
        src := UdlSrc.f2fs fs rpl lim
    if srcKind == 2 && rfRawSz > 0 && rfRawSz <= totalSz then
      totalSz := rfRawSz
    let frq ← Hal.cntfrq
    let maxMs : UInt64 := if totalSz >= 0x1000000 then 180000 else 30000
    let stageTicks := (frq / 1000) * maxMs
    let stageT0 ← Hal.cntpct
    let mut cacheBase : UInt64 := 0xFFFFFFFFFFFFFFFF
    let mut cacheLen : UInt64 := 0
    let mut off : UInt32 := 0
    let mut chunkIdx : UInt32 := 0
    while off < totalSz do
      if (chunkIdx &&& 31) == 0 then
        if ← checkUdlVolDownAbort then return false
        let now ← Hal.cntpct
        if now - stageT0 >= stageTicks then
          emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " timeout off=" ++ Nat.repr off.toNat)
          return false
      if stageId == 3 && totalSz > 0 && (chunkIdx &&& 63) == 0 then
        let pct : UInt64 := 45 + (off.toUInt64 * 20) / totalSz.toUInt64
        let doneMb : UInt64 := off.toUInt64 / 1048576
        let totMb : UInt64 := (totalSz.toUInt64 + 1048575) / 1048576
        emit ("[CELL] udl_prog " ++ Nat.repr pct.toNat ++ " " ++ Nat.repr doneMb.toNat ++ "/" ++ Nat.repr totMb.toNat ++ "MB")
      if verbose && (chunkIdx &&& 255) == 0 then
        emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " tx=" ++ Nat.repr off.toNat ++ "/" ++ Nat.repr totalSz.toNat)
      let rem := totalSz - off
      let chunk := if rem > mss then mss else rem
      Hal.wr16LeMem (udlFramePa + 12) creq.toUInt16
      Hal.wr16LeMem (udlFramePa + 14) (chunk + 8).toUInt16
      Hal.wr32LeMem (udlFramePa + 16) totalSz
      Hal.wr32LeMem (udlFramePa + 20) off
      let dstPay := udlFramePa + 24
      match src with
      | .ext4Preloaded baseOff =>
        let absOff := baseOff + off.toUInt64
        let needEnd := absOff + chunk.toUInt64
        if absOff < cacheBase || needEnd > cacheBase + cacheLen then
          let alignedOff := absOff &&& (~~~(4095 : UInt64))
          let totFileRem := (baseOff + totalSz.toUInt64) - alignedOff
          let fetchSz := if totFileRem < fwStreamChunkSz then totFileRem else fwStreamChunkSz
          let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 modemALba0 modemExt4WorkPa modemUfsStagePa fwStreamPa alignedOff fetchSz
          if got < (absOff - alignedOff) + chunk.toUInt64 then
            emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " ufs_short off=" ++ Nat.repr off.toNat ++ " got=" ++ Nat.repr got.toNat)
            return false
          cacheBase := alignedOff
          cacheLen := got
        Hal.memmove dstPay (fwStreamPa + (absOff - cacheBase)) chunk.toUInt64
      | .mem basePa lim =>
        if off < lim then
          let rdLen := if lim - off < chunk then lim - off else chunk
          Hal.memmove dstPay (basePa + off.toUInt64) rdLen.toUInt64
          if rdLen < chunk then Hal.memzero (dstPay + rdLen.toUInt64) (chunk - rdLen).toUInt64
        else
          Hal.memzero dstPay chunk.toUInt64
      | .f2fs fs f lim =>
        if off < lim then
          let rdLen := if lim - off < chunk then lim - off else chunk
          let got ← ModemFs.f2fsReadBytesToPhys false ufsArena fs f off.toUInt64 dstPay rdLen.toUInt64
          if got < chunk.toUInt64 then Hal.memzero (dstPay + got) (chunk.toUInt64 - got)
        else
          Hal.memzero dstPay chunk.toUInt64
      | .none =>
        Hal.memzero dstPay chunk.toUInt64
      if !(← udlTxFrame (12 + chunk) timeoutMs) then
        emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " tx_fail off=" ++ Nat.repr off.toNat)
        return false
      match ← udlRxU32 timeoutMs with
      | some rx =>
        if rx != cexp then
          emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " rx_mismatch off=" ++ Nat.repr off.toNat)
          return false
      | none =>
        emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " rx_tmo off=" ++ Nat.repr off.toNat)
        return false
      off := off + chunk
      chunkIdx := chunkIdx + 1
    if verbose then
      emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " tx_done sz=" ++ Nat.repr totalSz.toNat)
  if (flags &&& 0x04) != 0 then
    if verbose then
      emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " crc_wait")
    let crcTmo := if timeoutMs < 15000 then 15000 else timeoutMs
    if !(← udlSendCtrlStep 2 stageId 0 true crc crcTmo) then
      emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " crc_fail")
      return false
  if (flags &&& 0x08) != 0 then
    if verbose then
      emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " done_wait")
    if !(← udlSendCtrlStep 3 stageId 0 false 0 timeoutMs) then
      emit ("[CELL] udl_st=" ++ Nat.repr stageId.toNat ++ " done_fail")
      return false
  return true

private def kerneltimeWord (frq : UInt64) : BaseIO UInt32 := do
  let ticks ← Hal.cntpct
  let sec := ticks / frq
  let usec := ((ticks % frq) * 1000000) / frq
  return (((sec &&& 0xFFF).toUInt32) <<< 20) ||| ((usec &&& 0xFFFFF).toUInt32)

private def modemOnlineHandshake (timeoutMs : UInt32) : BaseIO Bool := do
  let frq ← Hal.cntfrq
  let ticks := (frq / 1000) * (if timeoutMs != 0 then timeoutMs.toUInt64 else 15000)
  let t0 ← Hal.cntpct
  let mut cp2apMsg : UInt32 := 0
  while cp2apMsg != 0x00C1 && cp2apMsg != 0x00C8 do
    Hal.dcacheCivac modemIpcShmemBase 0x1000
    let magic ← Hal.rd32LeMem (modemIpcShmemBase + 0x0000)
    cp2apMsg ← Hal.rd32LeMem (modemIpcShmemBase + 0x0804)
    if magic == 0xDEADDEAD then return false
    if cp2apMsg != 0x00C1 && cp2apMsg != 0x00C8 then
      let now ← Hal.cntpct
      if now - t0 >= ticks then return false
      Hal.delayMs 1
  if cp2apMsg == 0x00C1 then
    initPktprocDl
    initPktprocUl false
    Hal.wr32LeMem (modemIpcShmemBase + 0x00A0) 0x00000003
    Hal.wr32LeMem (modemIpcShmemBase + 0x00A8) 0
    Hal.wr32LeMem (modemIpcShmemBase + 0x0824) (← kerneltimeWord frq)
    Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x00CD
    Hal.dcacheClean modemIpcShmemBase 0x1000
    ModemPcie.modemWriteBar0 0 0x00010000
    let _ ← ModemPcie.modemReadBar0 0
    let t1 ← Hal.cntpct
    while cp2apMsg != 0x00C8 do
      Hal.dcacheCivac modemIpcShmemBase 0x1000
      let magic ← Hal.rd32LeMem (modemIpcShmemBase + 0x0000)
      cp2apMsg ← Hal.rd32LeMem (modemIpcShmemBase + 0x0804)
      if magic == 0xDEADDEAD then return false
      if cp2apMsg != 0x00C8 then
        let now ← Hal.cntpct
        if now - t1 >= ticks then return false
        Hal.delayMs 1
  if cp2apMsg == 0x00C8 then
    initPktprocUl true
    for off in [0, 4, 8, 12, 16, 20, 24, 28, 32, 36] do
      Hal.wr32LeMem (modemIpcShmemBase + off.toUInt64) 0
    let st ← ipcSeqRef.get
    ipcSeqRef.set { st with udlFrameSeq := 0, udlChSeq := 0, fmtFrameSeq := 0, fmtChSeq := 0 }
    Hal.dcacheClean modemIpcShmemBase 0x1000
    Hal.wr32LeMem (modemIpcShmemBase + 0x0000) 0x000000AA
    Hal.wr32LeMem (modemIpcShmemBase + 0x0004) 1
    Hal.wr32LeMem (modemIpcShmemBase + shmemAp2CpUnitedStatusOff) ap2cpUnitedStatusDefault
    Hal.wr32LeMem (modemIpcShmemBase + 0x0824) (← kerneltimeWord frq)
    Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x00C2
    Hal.dcacheClean modemIpcShmemBase 0x1000
    ModemPcie.modemWriteBar0 0 0x00010000
    let _ ← ModemPcie.modemReadBar0 0
    let t2 ← Hal.cntpct
    let settleTicks := (frq / 1000) * 200
    let actTicks := (frq / 1000) * 1000
    while true do
      Hal.dcacheCivac modemIpcShmemBase 0x1000
      let magic ← Hal.rd32LeMem (modemIpcShmemBase + 0x0000)
      if magic == 0xDEADDEAD then return false
      let gpa5 := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x7
      let dt := (← Hal.cntpct) - t2
      if (gpa5 &&& 0x4) != 0 && dt >= settleTicks then break
      if dt >= actTicks then break
      Hal.delayMs 1
  Hal.dcacheCivac modemIpcShmemBase 0x1000
  let ok := (← Hal.rd32LeMem modemIpcShmemBase) == 0x000000AA
  if ok then pcieArmWatermark false
  return ok

/-! ## Exynos 5400 `FMT` Control (`24B SIT` over `FMT_TXQ`/`FMT_RXQ`) & Live SIM/Attach/PDP -/

private def parseSitStrAt (p : @& ByteArray) (off maxLen : Nat) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity maxLen
  for i in [:maxLen] do
    if off + i >= p.size then break
    let b := p.get! (off + i)
    if b == 0 then break
    if b >= 32 && b < 127 then
      out := out.push b
  return match String.fromUTF8? out with | some s => s | none => ""

private def parseSitDigitsAt (p : @& ByteArray) (off len : Nat) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    if off + i >= p.size then break
    let b := p.get! (off + i)
    if b >= 0x30 && b <= 0x39 then
      out := out.push b
    else
      break
  return match String.fromUTF8? out with | some s => s | none => ""

/-- Privacy-safe `0x4602` carrier summary: extracts ONLY public MCC+MNC, SPN, and PNN (never reads `p[0..24]`). -/
private def parseSitCarrierInfoSafe (p : @& ByteArray) : String := Id.run do
  if p.size < 138 then return "sz=" ++ Nat.repr p.size
  let mncLen := (p.get! 57).toNat
  let mccmnc :=
    if mncLen == 2 || mncLen == 3 then
      let m1 := parseSitDigitsAt p 25 (3 + mncLen)
      if m1.length >= 5 then m1 else parseSitDigitsAt p 41 (3 + mncLen)
    else ""
  let spn := parseSitStrAt p 58 16
  let pnn := parseSitStrAt p 74 64
  let s1 := if mccmnc == "" then "?" else mccmnc
  let s2 := if spn == "" then "-" else spn
  let s3 := if pnn == "" then "-" else pnn
  return s1 ++ "/" ++ s2 ++ "/" ++ s3

private def hexNibChar (n : UInt8) : UInt8 :=
  if n < 10 then 0x30 + n else 0x57 + n

private def hex16Str (v : UInt16) : String :=
  let b := ByteArray.emptyWithCapacity 4
  let b := b.push (hexNibChar ((v >>> 12).toUInt8 &&& 0xF))
  let b := b.push (hexNibChar ((v >>> 8).toUInt8 &&& 0xF))
  let b := b.push (hexNibChar ((v >>> 4).toUInt8 &&& 0xF))
  let b := b.push (hexNibChar (v.toUInt8 &&& 0xF))
  match String.fromUTF8? b with | some s => s | none => "0000"

private def flushIndLog (logStep : String → BaseIO Unit) (tag : String) : BaseIO Unit := do
  let items := (← indLogRef.get).reverse
  let n906 ← ind0906CntRef.get
  indLogRef.set []
  indLogCntRef.set 0
  ind0906CntRef.set 0
  if items.isEmpty && n906 == 0 then return ()
  if items.isEmpty then
    logStep ("[CELL] inds(" ++ tag ++ ",n906=" ++ Nat.repr n906 ++ ")")
    return ()
  let mut line := ""
  let mut cnt : Nat := 0
  let mut first := true
  for s in items do
    line := if cnt == 0 then s else line ++ " " ++ s
    cnt := cnt + 1
    if cnt >= 8 then
      let hdr := if first then "[CELL] inds(" ++ tag ++ ",n906=" ++ Nat.repr n906 ++ ") "
                 else "[CELL] inds(" ++ tag ++ "+) "
      logStep (hdr ++ line)
      first := false
      line := ""
      cnt := 0
  if cnt > 0 then
    let hdr := if first then "[CELL] inds(" ++ tag ++ ",n906=" ++ Nat.repr n906 ++ ") "
               else "[CELL] inds(" ++ tag ++ "+) "
    logStep (hdr ++ line)

private def ipcExtraDiag : BaseIO String := do
  Hal.dcacheCivac modemIpcShmemBase 0x100
  Hal.dcacheCivac modemPktprocUlBase 64
  Hal.dcacheCivac modemMsiRmemBase 64
  let rawTxH ← Hal.rd32LeMem (modemIpcShmemBase + 0x18)
  let rawTxT ← Hal.rd32LeMem (modemIpcShmemBase + 0x1C)
  let rawRxH ← Hal.rd32LeMem (modemIpcShmemBase + 0x20)
  let rawRxT ← Hal.rd32LeMem (modemIpcShmemBase + 0x24)
  let cpCap0 ← Hal.rd32LeMem (modemIpcShmemBase + 0xA4)
  let cpCap1 ← Hal.rd32LeMem (modemIpcShmemBase + 0xAC)
  let ul0    ← Hal.rd32LeMem (modemPktprocUlBase + 0)
  let ul1    ← Hal.rd32LeMem (modemPktprocUlBase + 4)
  let msi0   ← Hal.rd32LeMem (modemMsiRmemBase + 0)
  return "rawTx=(" ++ Console.hex64Str rawTxH.toUInt64 ++ "," ++ Console.hex64Str rawTxT.toUInt64 ++ ")" ++
    " rawRx=(" ++ Console.hex64Str rawRxH.toUInt64 ++ "," ++ Console.hex64Str rawRxT.toUInt64 ++ ")" ++
    " cpCap=(" ++ Console.hex64Str cpCap0.toUInt64 ++ "," ++ Console.hex64Str cpCap1.toUInt64 ++ ")" ++
    " ul=(" ++ Console.hex64Str ul0.toUInt64 ++ "," ++ Console.hex64Str ul1.toUInt64 ++ ")" ++
    " msi0=" ++ Console.hex64Str msi0.toUInt64

private inductive PdnRecoverPhase where
  | idle
  | waitDelay (untilMs : UInt64)
  | checkReg (sent : Bool) (deadlineMs : UInt64)
  | setVoiceOff (sent : Bool) (deadlineMs : UInt64)
  | radioLpm (sent : Bool) (deadlineMs : UInt64)
  | radioPause (untilMs : UInt64)
  | preAttachCfg (idx : Nat) (sent : Bool) (deadlineMs : UInt64)
  | radioOn (sent : Bool) (deadlineMs : UInt64)
  | postRadioCfg (idx : Nat) (sent : Bool) (deadlineMs : UInt64)
  | setPsOn (sent : Bool) (deadlineMs : UInt64)
  | waitAttach (pollsLeft : Nat) (sent : Bool) (deadlineMs : UInt64) (nextPollMs : UInt64)
  | setupPdp (tryIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (rat : UInt8)
  deriving Nonempty

/-- Exponential cooldown between consecutive forced radio cycles when downlink `rxPkts`
    has not yet advanced cleanly: `0 ms` (initial) -> `120_000 ms` -> `300_000 ms` -> `600_000 ms`. -/
def forcedHealCooldownMs (streak : Nat) : UInt64 :=
  match streak with
  | 0 => 0
  | 1 => 120000
  | 2 => 300000
  | _ => 600000

private structure PdnRecoverState where
  phase            : PdnRecoverPhase := .idle
  retries          : Nat             := 0
  recoveredCnt     : Nat             := 0
  lastAttemptMs    : UInt64          := 0
  nextTok          : UInt32          := 0x06A00001
  forceRadioCycle  : Bool            := false
  forceCycleStreak : Nat             := 0
  lastForceCycleMs : UInt64          := 0
  rxBaselineAtHeal : UInt32          := 0
  awaitingRxReset  : Bool            := false
  deriving Nonempty

private structure DeadDlWatchState where
  active      : Bool   := false
  windowStart : UInt64 := 0
  baseTxPkts  : UInt32 := 0
  baseRxPkts  : UInt32 := 0
  deriving Nonempty

initialize pdnRecoverRef : IO.Ref PdnRecoverState ← IO.mkRef {}
initialize deadDlWatchRef : IO.Ref DeadDlWatchState ← IO.mkRef {}
initialize volteAutoEnableRef : IO.Ref Bool ← IO.mkRef false

/-- Pure dead-downlink window evaluator (`>= 6` unanswered `rmnet` TX packets over `>= 45_000 ms`
    with `0` RX packets). Anchors `windowStart` when unanswered TX traffic begins so idle silence
    with `0` TX packets never pre-ages the window. -/
private def stepDeadDlWatchPure (w : DeadDlWatchState) (now : UInt64) (txPkts rxPkts : UInt32)
    : DeadDlWatchState × Bool :=
  if !w.active || txPkts < w.baseTxPkts || rxPkts < w.baseRxPkts then
    ({ active := true, windowStart := now, baseTxPkts := txPkts, baseRxPkts := rxPkts }, false)
  else if rxPkts > w.baseRxPkts then
    ({ active := true, windowStart := now, baseTxPkts := txPkts, baseRxPkts := rxPkts }, false)
  else if txPkts == w.baseTxPkts then
    ({ w with windowStart := now }, false)
  else
    let txDelta := txPkts - w.baseTxPkts
    if txDelta >= 6 && now >= w.windowStart + 45000 then
      ({ active := true, windowStart := now, baseTxPkts := txPkts, baseRxPkts := rxPkts }, true)
    else
      (w, false)

def setVolteAutoEnable (en : Bool) : BaseIO Unit :=
  volteAutoEnableRef.set en

private def resetPdnRecover : BaseIO Unit := do
  pdnRecoverRef.set {}
  deadDlWatchRef.set {}

def isPdnRecoverActive : BaseIO Bool := do
  match (← pdnRecoverRef.get).phase with
  | .idle => return false
  | _ => return true

def lockAndPowerOff (isQemuVirt : Bool) : BaseIO String := do
  lastBringUpErrRef.set ""
  ModemAims.onModemReset
  ModemSms.onModemReset
  resetPdnRecover
  pcieDisarmWatermark
  if !isQemuVirt then
    Hal.memzero modemDmaBase 0x10000
    Hal.dcacheCivac modemDmaBase 0x10000
    ModemPcie.powerOffS5400
  let m0 ← modemRef.get
  modemRef.set { m0 with
    cellEn := false, powered := false, pcieUp := false, s2mpuMode := 1,
    simStatus := simUnknown, fwStage := 0 }
  rmnetRef.set {}
  bumpRouteEpoch
  return "MODEM LOCK: OK s2mpu_hsi1=DENY_ALL\n"

/-- Immediate <1 ms hardware kill-switch (`S2MPU_HSI1 DENY ALL` + `PERST#` + `AP2CP_CP_PWR_ON=0` +
    `s5910` SPMI off) and AIMS/bringup teardown invoked on any `ModemCanary` Hard-Kill tripwire. -/
def hardKillNow (isQemuVirt : Bool) : BaseIO Unit := do
  hardKillCancelRef.set true
  let _ ← lockAndPowerOff isQemuVirt

private def recordSitIndFromPay (fch rtype : UInt8) (rmid : UInt16) (frameLen : Nat) (sitPay : @& ByteArray) : BaseIO Bool := do
  if rtype != sitMsgTypeInd then return false
  if rmid == sitIndSignalFlood then
    ind0906CntRef.set ((← ind0906CntRef.get) + 1)
    return false
  let curCnt ← indLogCntRef.get
  if curCnt < 48 then
    let mut entry := Nat.repr fch.toNat ++ ":" ++ hex16Str rmid ++ "(" ++ Nat.repr frameLen ++ ")"
    -- Never log raw bytes of SMS (0x01xx), SIM (0x02xx), NITZ (0x0905), IMEI/dev (0x04xx), or AIMS (0x0Dxx) indications
    let allowBytes :=
      (rmid < 0x4000 && rmid != 0x0905 && (rmid < 0x0100 || rmid >= 0x0200) &&
       (rmid < 0x0200 || rmid >= 0x0300) && (rmid < 0x0400 || rmid >= 0x0500) &&
       (rmid < 0x0D00 || rmid >= 0x0E00)) ||
      rmid == sitOemInd4601
    if sitPay.size >= 4 && allowBytes then
      let b0 := sitPay.get! 0
      let b1 := sitPay.get! 1
      let b2 := sitPay.get! 2
      let b3 := sitPay.get! 3
      entry := entry ++ "=" ++ Nat.repr b0.toNat ++ "/" ++ Nat.repr b1.toNat ++ "/" ++ Nat.repr b2.toNat ++ "/" ++ Nat.repr b3.toNat
      if rmid == sitOemInd4601 && sitPay.size >= 8 then
        let b4 := sitPay.get! 4
        let b5 := sitPay.get! 5
        let b6 := sitPay.get! 6
        let b7 := sitPay.get! 7
        entry := entry ++ "/" ++ Nat.repr b4.toNat ++ "/" ++ Nat.repr b5.toNat ++ "/" ++ Nat.repr b6.toNat ++ "/" ++ Nat.repr b7.toNat
    indLogRef.set (entry :: (← indLogRef.get))
    indLogCntRef.set (curCnt + 1)
  if rmid == 0x0802 && fch == exynosFmtCh1 && sitPay.size >= 4 then
    radioStateCh1Ref.set (sitPay.get! 0)
  if rmid == sitOemInd4601 then
    let bit : UInt8 := if fch == exynosFmtCh0 then 1 else if fch == exynosFmtCh1 then 2 else 4
    seen4601MaskRef.set ((← seen4601MaskRef.get) ||| bit)
    if fch == exynosFmtCh1 && sitPay.size >= 8 then
      if sitPay.get! 4 == 0 then
        cc4601OkRef.set true
    return true
  if rmid == sitOemInd4602 && sitPay.size > 0 then
    let info := parseSitCarrierInfoSafe sitPay
    if fch == exynosFmtCh0 then
      simCarrier0Ref.set info
    else if fch == exynosFmtCh1 then
      simCarrier1Ref.set info
  return false

private inductive FmtSnapResult where
  | empty
  | incomplete
  | badHeader
  | frame (ch : UInt8) (rcm : ByteArray)

/-- Single-copy `SHMEM_IPC` `FMT_RXQ` snapshot extraction: copies the 12 B link header once,
    validates `sync`/`rlen`, copies the remaining `rlen - 12` RCM bytes ONCE from `rxT + 12`
    into EL2-private RAM (`udlFramePa`), advances `rxT`, and returns an immutable EL2 `ByteArray`
    so neither `ModemCanary` nor `ModemAims` ever double-fetches modem DMA RAM (zero TOCTOU). -/
private def readFmtRxSnapshot : BaseIO FmtSnapResult := do
  let qSz := shmemFmtQSize.toUInt32
  let htPa := modemIpcShmemBase + shmemFmtHtOff + 8
  let rxBase := modemIpcShmemBase + shmemFmtRxBaseOff
  Hal.dcacheCivac modemIpcShmemBase 64
  let rxH ← Hal.rd32LeMem htPa
  let rxT ← Hal.rd32LeMem (htPa + 4)
  if rxH == rxT || rxH >= qSz || rxT >= qSz then return .empty
  let usage := circUsage qSz rxH rxT
  if usage < 12 then return .incomplete
  ringCopyOut rxBase qSz rxT udlFramePa 12
  let sync ← Hal.rd16LeMem udlFramePa
  let rlen := (← Hal.rd16LeMem (udlFramePa + 6)).toUInt32
  let fch  ← Hal.rd8 (udlFramePa + 8)
  if sync != 0xABCD || rlen < 12 || rlen > qSz then
    let step : UInt32 := if usage >= 8 then 8 else usage
    Hal.wr32LeMem (htPa + 4) (circAdvance qSz rxT step)
    Hal.dcacheCivac modemIpcShmemBase 64
    return .badHeader
  let rtot := rlen + exynosPad8 rlen
  if usage < rtot then return .incomplete
  let rcmLen := rlen - 12
  if rcmLen > 0 then
    ringCopyOut rxBase qSz (circAdvance qSz rxT 12) (udlFramePa + 12) rcmLen
  Hal.wr32LeMem (htPa + 4) (circAdvance qSz rxT rtot)
  Hal.dcacheCivac modemIpcShmemBase 64
  let rcm ← if rcmLen > 0 then Hal.readBytes (udlFramePa + 12) rcmLen else pure (ByteArray.emptyWithCapacity 0)
  return .frame fch rcm

private inductive FmtDemuxResult where
  | hardKilled
  | dropped
  | allowed (fch rtype : UInt8) (rmid : UInt16) (rtok : UInt32) (rerr : UInt8) (rcm sitPay : ByteArray) (seen4601 : Bool)

private def armPdnRecover (delayMs : UInt64 := 400) (forceRadioCycle : Bool := false) : BaseIO Unit := do
  let st ← pdnRecoverRef.get
  let now ← Hal.timeMs
  let r ← rmnetRef.get
  if forceRadioCycle then
    let cd := forcedHealCooldownMs st.forceCycleStreak
    if st.forceCycleStreak > 0 && st.lastForceCycleMs != 0 && now < st.lastForceCycleMs + cd then
      return ()
    match st.phase with
    | .idle =>
      deadDlWatchRef.set {}
      pdnRecoverRef.set {
        st with
        phase := .waitDelay (now + delayMs),
        lastAttemptMs := now,
        forceRadioCycle := true,
        forceCycleStreak := st.forceCycleStreak + 1,
        lastForceCycleMs := now,
        rxBaselineAtHeal := r.rxPkts,
        awaitingRxReset := true
      }
    | .waitDelay untilMs =>
      if !st.forceRadioCycle then
        deadDlWatchRef.set {}
        let target := if now + delayMs < untilMs then now + delayMs else untilMs
        pdnRecoverRef.set {
          st with
          phase := .waitDelay target,
          lastAttemptMs := now,
          forceRadioCycle := true,
          forceCycleStreak := st.forceCycleStreak + 1,
          lastForceCycleMs := now,
          rxBaselineAtHeal := r.rxPkts,
          awaitingRxReset := true
        }
    | _ => return ()
  else
    match st.phase with
    | .idle =>
      if st.retries >= 5 then return ()
      if st.lastAttemptMs != 0 && now < st.lastAttemptMs + 12000 then return ()
      pdnRecoverRef.set { st with phase := .waitDelay (now + delayMs), lastAttemptMs := now, forceRadioCycle := false }
    | _ => return ()

/-- Requests a forced radio-cycle auto-heal for a stale LTE SGs/CGNAT bearer (subject to
    the `120s -> 300s -> 600s` exponential cooldown, reset once `rxPkts` advances cleanly). -/
def requestStaleSessionHeal : BaseIO Unit :=
  armPdnRecover 200 true

private def handleDataCallListInd (fch : UInt8) (sitPay : @& ByteArray) : BaseIO Unit := do
  let r ← rmnetRef.get
  let expectedCh : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
  if fch != expectedCh || r.cid == 0 then return ()
  match parseDataCallListForCid sitPay r.cid with
  | none => return ()
  | some (true, ipBe, dnsBe, mtu) =>
    let changed := !r.up || r.ipv4Be != ipBe
    rmnetRef.set { r with up := true, ipv4Be := ipBe, dnsBe := dnsBe, mtu := mtu }
    if changed then bumpRouteEpoch
    let pr ← pdnRecoverRef.get
    if pr.retries != 0 then pdnRecoverRef.set { pr with retries := 0 }
  | some (false, _, _, _) =>
    -- Active default data PDN (`cid=17`/`1`) vanished from CP list (e.g. 3GPP Voice-Centric EMM drop)
    if r.up then
      rmnetRef.set { r with up := false }
      bumpRouteEpoch
    armPdnRecover 600

/-- Runs `ModemCanary.inspectSitFrame` FIRST on the single-copy EL2 snapshot, then updates
    indication counters, handles `0x0604` (`DATA_CALL_LIST_CHANGED`) for `rmnet0` stall prevention,
    and forwards `0x0Dxx` (AIMS) / `0x0Axx` (CP Audio) frames to `ModemAims`. -/
private def processFmtSnapshot (isQemuVirt : Bool) (fch : UInt8) (rcm : ByteArray) : BaseIO FmtDemuxResult := do
  if rcm.size < 8 then
    -- Still check rogue IPC channel even on short control frames
    let act ← canaryInspectSitFrame fch 0 0 rcm
    if act == 2 then
      hardKillNow isQemuVirt
      return .hardKilled
    if act == 1 then return .dropped
    if ModemCanary.isSilentDropFmtChannel fch then return .dropped
    return .allowed fch 0 0 0 0 rcm (ByteArray.emptyWithCapacity 0) false
  let rtype  := rcm.get! 0
  let rmid   := readLe16At rcm 2
  let rcmLen := (readLe16At rcm 4).toNat
  let hdrSz  := if rtype == sitMsgTypeInd then 8 else 12
  let payEnd := if rcmLen >= hdrSz && rcmLen <= rcm.size then rcmLen else rcm.size
  let sitPay := if payEnd > hdrSz then extractBytes rcm hdrSz payEnd else ByteArray.emptyWithCapacity 0
  let rtok   := if rtype == sitMsgTypeRsp && rcm.size >= 12 then readLe32At rcm 6 else 0
  let rerr   := if rtype == sitMsgTypeRsp && rcm.size >= 12 then rcm.get! 10 else 0
  let act ← canaryInspectSitFrame fch rtype rmid sitPay
  if act == 2 then
    hardKillNow isQemuVirt
    return .hardKilled
  if act == 1 then
    return .dropped
  if ModemCanary.isSilentDropFmtChannel fch then
    return .dropped
  if ModemCanary.isBenignStkProactiveFrame rtype rmid sitPay then
    return .dropped
  let seen4601 ← recordSitIndFromPay fch rtype rmid (12 + rcm.size) sitPay
  if rtype == sitMsgTypeInd && rmid == sitIndDataCallListChanged then
    handleDataCallListInd fch sitPay
  let hi := rmid &&& 0xFF00
  if hi == 0x0100 || (rtype == sitMsgTypeInd && rmid == ModemSms.sitIndAimsNewSms) then
    ModemSms.handleSitFrame rtype rmid rerr sitPay
  if hi == 0x0D00 || hi == 0x0A00 then
    ModemAims.handleSitFrame rtype rmid rerr sitPay
    -- On `0x0D05` `IMS_SERVICE_REGISTER_FAIL` (`cpReason=5`), verify PS/PDN health after 1.5s
    -- so a 3GPP Voice-Centric `reg=20` EMM detach never leaves `rmnet0` blackholed.
    if rtype == sitMsgTypeInd && rmid == ModemAims.sitIndAimsRegistration then
      match ModemAims.parseAimsRegInd sitPay with
      | some ri =>
        if ri.regState != ModemAims.aimsRegVolteRegistered && ri.cpReason == 5 then
          armPdnRecover 1500
      | none => pure ()
  return .allowed fch rtype rmid rtok rerr rcm sitPay seen4601

private def fmtDrainInd (waitMs quietMs : UInt32) : BaseIO Bool := do
  let frq ← Hal.cntfrq
  let t0 ← Hal.cntpct
  let totalTicks := (frq / 1000) * waitMs.toUInt64
  let quietTicks := (frq / 1000) * quietMs.toUInt64
  let mut lastRxT := t0
  let mut seen4601 := false
  while true do
    let now0 ← Hal.cntpct
    if now0 - t0 >= totalTicks || now0 - lastRxT >= quietTicks then break
    match ← readFmtRxSnapshot with
    | .empty => Hal.delayMs 5
    | .incomplete => Hal.delayMs 1
    | .badHeader => break
    | .frame fch rcm =>
      match ← processFmtSnapshot false fch rcm with
      | .hardKilled => return false
      | .dropped => lastRxT ← Hal.cntpct
      | .allowed _ _ _ _ _ _ _ s4601 =>
        if s4601 then seen4601 := true
        lastRxT ← Hal.cntpct
  return seen4601

/-- Non-blocking single-pass drain of up to 8 pending unsolicited frames from the 4 KiB `FMT_RXQ`
    ring (`modemIpcShmemBase + 0x0010`) through single-copy `ModemCanary` + `ModemAims` demux.
    Zero delays, safe to call from the main loop. -/
def drainFmtRxqOnce (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let m ← modemRef.get
  if !m.cellEn || !m.pcieUp || m.fwStage < 4 then return ()
  Hal.dcacheCivac modemIpcShmemBase 64
  let magic ← Hal.rd32LeMem modemIpcShmemBase
  if magic != 0x000000AA then return ()
  for _ in [:8] do
    match ← readFmtRxSnapshot with
    | .empty | .incomplete | .badHeader => break
    | .frame fch rcm =>
      match ← processFmtSnapshot isQemuVirt fch rcm with
      | .hardKilled => break
      | _ => pure ()

private def fmtSendAndWait (ch : UInt8) (msgId : UInt16) (token : UInt32)
    (payload : @& ByteArray) (timeoutMs : UInt32) : BaseIO (UInt32 × Option ByteArray) := do
  let st ← ipcSeqRef.get
  let fseq := st.fmtFrameSeq + 1
  let cseq := st.fmtChSeq + 1
  ipcSeqRef.set { st with fmtFrameSeq := fseq, fmtChSeq := cseq }
  let frm := buildExynosSitReq ch fseq cseq msgId token payload
  let flen := frm.size.toUInt32
  let pad := exynosPad8 flen
  let tot := flen + pad
  Hal.writeBytes udlFramePa frm 0 flen
  if pad > 0 then Hal.memzero (udlFramePa + flen.toUInt64) pad.toUInt64
  let frq ← Hal.cntfrq
  let ticks := (frq / 1000) * (if timeoutMs != 0 then timeoutMs.toUInt64 else 5000)
  let t0 ← Hal.cntpct
  let qSz := shmemFmtQSize.toUInt32
  let txHtPa := modemIpcShmemBase + shmemFmtHtOff
  let mut txH : UInt32 := 0
  let btnStep := frq / 10
  let mut nextBtn := t0 + btnStep
  let mut cp0Since : UInt64 := 0
  if (((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4) == 0 then
    cp0Since ← Hal.cntpct
    while (((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4) == 0 do
      Hal.dcacheCivac modemIpcShmemBase 64
      if (← Hal.rd32LeMem modemIpcShmemBase) == 0xDEADDEAD then return (7, none)
      let now ← Hal.cntpct
      if now >= nextBtn then
        if ← checkUdlVolDownAbort then return (3, none)
        nextBtn := now + btnStep
      if now - cp0Since >= frq then return (8, none)
      Hal.delayMs 5
    cp0Since := 0
  while true do
    Hal.dcacheCivac modemIpcShmemBase 64
    if (← Hal.rd32LeMem modemIpcShmemBase) == 0xDEADDEAD then return (7, none)
    txH ← Hal.rd32LeMem txHtPa
    let txT ← Hal.rd32LeMem (txHtPa + 4)
    if circSpace qSz txH txT >= tot then break
    let now ← Hal.cntpct
    if now >= nextBtn then
      if ← checkUdlVolDownAbort then return (3, none)
      nextBtn := now + btnStep
    if now - t0 >= ticks then return (4, none)
    Hal.delayMs 1
  ringCopyIn (modemIpcShmemBase + shmemFmtTxBaseOff) qSz txH udlFramePa tot
  Hal.wr32LeMem txHtPa (circAdvance qSz txH tot)
  Hal.dcacheCivac modemIpcShmemBase 64
  Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x0082
  Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
  ensureCpAwakeForDoorbell
  ModemPcie.modemWriteBar0 0 0x00010000
  let _ ← ModemPcie.modemReadBar0 0
  for _ in [:16384] do
    if (← Hal.cntpct) - t0 >= ticks then return (1, none)
    Hal.dcacheCivac modemIpcShmemBase 64
    if (← Hal.rd32LeMem modemIpcShmemBase) == 0xDEADDEAD then return (7, none)
    match ← readFmtRxSnapshot with
    | .empty | .incomplete =>
      let now ← Hal.cntpct
      if (((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4) == 0 then
        if cp0Since == 0 then cp0Since := now
        else if now - cp0Since >= frq then return (8, none)
      else
        cp0Since := 0
      if now >= nextBtn then
        if ← checkUdlVolDownAbort then return (3, none)
        nextBtn := now + btnStep
      if now - t0 >= ticks then return (1, none)
      Hal.delayMs 2
    | .badHeader => return (5, none)
    | .frame fch rcm =>
      match ← processFmtSnapshot false fch rcm with
      | .hardKilled => return (7, none)
      | .dropped => pure ()
      | .allowed ch' rtype rmid rtok _ rcm' _ _ =>
        if rcm'.size >= 12 && ch' == ch && rtype == sitMsgTypeRsp && rmid == msgId && rtok == token then
          Hal.delayMs 80
          return (0, some rcm')
  return (1, none)

-- Live PMIC S2MPG14 RTC reader (`ch=0, slaveType=0x02`, strictly read-only) for `0x0949`
private def bcdToBin (b : UInt64) : UInt64 :=
  let hi := (b >>> 4) &&& 0xF
  let lo := b &&& 0xF
  if hi <= 9 && lo <= 9 then hi * 10 + lo else 0xFF

private def readLiveRtcYmdHms : BaseIO (Option (UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8)) := do
  let rCtrl ← Touch.acpmMfdRead 0 0x02 0x00
  let rSec  ← Touch.acpmMfdRead 0 0x02 0x06
  let rMin  ← Touch.acpmMfdRead 0 0x02 0x07
  let rHour ← Touch.acpmMfdRead 0 0x02 0x08
  let rDay  ← Touch.acpmMfdRead 0 0x02 0x0A
  let rMon  ← Touch.acpmMfdRead 0 0x02 0x0B
  let rYear ← Touch.acpmMfdRead 0 0x02 0x0C
  if (rCtrl >>> 32) != 1 || (rYear >>> 32) != 1 || (rSec >>> 32) != 1 then return none
  let isBcd := (rCtrl &&& 0x01) != 0
  let is24h := (rCtrl &&& 0x02) != 0
  let dec (v : UInt64) := if isBcd then bcdToBin v else v
  let sec  := dec (rSec &&& 0x7F)
  let min  := dec (rMin &&& 0x7F)
  let hour :=
    if is24h then dec (rHour &&& 0x3F)
    else
      let h12 := dec (rHour &&& 0x1F)
      if h12 >= 1 && h12 <= 12 then
        if (rHour &&& 0x40) != 0 then (if h12 == 12 then 12 else h12 + 12)
        else (if h12 == 12 then 0 else h12)
      else 0xFF
  let day  := dec (rDay &&& 0x3F)
  let mon  := dec (rMon &&& 0x1F)
  let yOff := dec (rYear &&& 0x7F)
  if sec > 59 || min > 59 || hour > 23 || day < 1 || day > 31 || mon < 1 || mon > 12 || yOff < 20 || yOff > 99 then
    return none
  return some ((100 + yOff).toUInt8, (mon - 1).toUInt8, day.toUInt8, hour.toUInt8, min.toUInt8, sec.toUInt8)

-- Exynos RIL payload builders
private def payLe32 (v : UInt32) : ByteArray := pushLe32Modem (ByteArray.emptyWithCapacity 4) v

private def payDevInfo (_ : Unit) : ByteArray :=
  "CellInfo=5,CellIdentity=5,SignalStrength=5\x00".toUTF8

private def hexNibByte (b : UInt8) : Option UInt8 :=
  if b >= 48 && b <= 57 then some (b - 48)
  else if b >= 65 && b <= 70 then some (b - 55)
  else if b >= 97 && b <= 102 then some (b - 87)
  else none

private def readVendorCarrierSha (ufsArena : @& Hal.UfsDmaArena) : BaseIO (ByteArray × String × String) := do
  let empty := ByteArray.emptyWithCapacity 0
  let some (sup0, _) ← Ufs.findGptPartition false ufsArena "super" | return (empty, "no_super", "")
  let some (va0, _) ← Ufs.lpFindPartition false ufsArena sup0 "vendor_a" | return (empty, "no_vendor_a", "")
  if !(← Ext4.readPartitionBlock false ufsArena 0 va0 0 modemExt4WorkPa) then return (empty, "rd_err", "")
  let sbVa ← Ext4.parseSuperInfo modemExt4WorkPa
  if !sbVa.isValid then return (empty, "bad_sb", "")
  let some (_, fIno) ← Ext4.resolvePathInode false ufsArena 0 va0 "firmware/carrierconfig/manifests_symbolic_link_mapping" modemExt4WorkPa
    | return (empty, "no_map", "")
  let n ← Ext4.readFileRange false ufsArena 0 va0 sbVa fIno 0 65536 rfCfgGzPa modemExt4WorkPa
  let bs ← Hal.readBytes rfCfgGzPa n.toUInt32
  let mut hitLines : List String := []
  let mut fiHash := empty
  let mut plusHash := empty
  let mut defHash := empty
  let mut ls : Nat := 0
  let containsCi := fun (s needle : String) => Id.run do
    let hb := s.toUTF8
    let nb := needle.toUTF8
    if nb.size == 0 || nb.size > hb.size then return false
    for i in [:hb.size - nb.size + 1] do
      let mut ok := true
      for j in [:nb.size] do
        let a := hb.get! (i + j)
        let b := nb.get! j
        let al := if a >= 65 && a <= 90 then a + 32 else a
        let bl := if b >= 65 && b <= 90 then b + 32 else b
        if al != bl then ok := false; break
      if ok then return true
    return false
  let parseHex40 := fun (s : String) => Id.run do
    let sb := s.toUTF8
    if sb.size < 40 then return empty
    for start in [:sb.size - 39] do
      let mut ok := true
      for k in [:40] do
        if (hexNibByte (sb.get! (start + k))).isNone then ok := false; break
      if ok then
        let prevOk := if start == 0 then true else (hexNibByte (sb.get! (start - 1))).isNone
        let nextOk := if start + 40 >= sb.size then true else (hexNibByte (sb.get! (start + 40))).isNone
        if prevOk && nextOk then
          let mut out := ByteArray.emptyWithCapacity 20
          for k in [:20] do
            match hexNibByte (sb.get! (start + k * 2)), hexNibByte (sb.get! (start + k * 2 + 1)) with
            | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
            | _, _ => pure ()
          if out.size == 20 then return out
    return empty
  for i in [:bs.size + 1] do
    let isEnd := if i == bs.size then true else (bs.get! i == 10 || bs.get! i == 13)
    if isEnd then
      if i > ls then
        let line := match String.fromUTF8? (extractBytes bs ls i) with | some s => s | none => ""
        let isFi := containsCi line "us_tmo_fi" || containsCi line "google_fi" || containsCi line "googlefi"
        let isPlus := containsCi line "pl_plus" || containsCi line "polkomtel" || containsCi line "26001" || containsCi line "_plus"
        let isDef := containsCi line "default" || containsCi line "generic" || containsCi line "openmarket"
        if isFi || isPlus || isDef || containsCi line "us_tmo" || containsCi line "b4194948" then
          if hitLines.length < 10 then
            hitLines := line :: hitLines
          if fiHash.size == 0 && isFi then
            let h := parseHex40 line
            if h.size == 20 then fiHash := h
          if plusHash.size == 0 && isPlus then
            let h := parseHex40 line
            if h.size == 20 then plusHash := h
          if defHash.size == 0 && isDef then
            let h := parseHex40 line
            if h.size == 20 then defHash := h
      ls := i + 1
  plusCarrierShaRef.set plusHash
  defaultCarrierShaRef.set defHash
  return (fiHash, "sz=" ++ Nat.repr bs.size ++ "/fi=" ++ Nat.repr fiHash.size ++ "/pl=" ++ Nat.repr plusHash.size ++ "/df=" ++ Nat.repr defHash.size, String.intercalate " | " hitLines.reverse)

private def payCarrierManifestFi (hash : @& ByteArray := ByteArray.emptyWithCapacity 0) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 520
  b := pushLe32Modem b 30
  let p := "/vendor/firmware/carrierconfig".toUTF8
  for i in [:p.size] do b := b.push (p.get! i)
  while b.size < 260 do b := b.push 0
  if hash.size > 0 && hash.size <= 64 then
    b := pushLe32Modem b hash.size.toUInt32
    for i in [:hash.size] do b := b.push (hash.get! i)
  else
    b := pushLe32Modem b 20
    b := b.push 0xB4 |>.push 0x19 |>.push 0x49 |>.push 0x48 |>.push 0xD0
           |>.push 0xC3 |>.push 0xE1 |>.push 0xAE |>.push 0xD4 |>.push 0x8C
           |>.push 0x91 |>.push 0xC2 |>.push 0x69 |>.push 0x1F |>.push 0x83
           |>.push 0xF7 |>.push 0x5B |>.push 0x5F |>.push 0xDE |>.push 0x8D
  while b.size < 520 do b := b.push 0
  return b

private def payDataProfile (apn : String) (profileId : UInt32) (pdpType roamPdpType : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 234
  for _ in [:234] do b := b.push 0
  let p0 := pushLe32Modem (ByteArray.emptyWithCapacity 4) profileId
  for i in [:4] do b := b.set! i (p0.get! i)
  let ab := apn.toUTF8
  let take := if ab.size > 99 then 99 else ab.size
  for i in [:take] do b := b.set! (4 + i) (ab.get! i)
  b := b.set! 105 pdpType
  b := b.set! 106 roamPdpType
  b := b.set! 107 0
  b := b.set! 209 1
  b := b.set! 221 1
  b := b.set! 222 0x11
  return b

private def payIaApn (cid pdpType roamPdpType : UInt8) (apn : String) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 239
  for _ in [:239] do b := b.push 0
  let protoRat : UInt8 := if pdpType == 5 || roamPdpType == 5 then 0x16 else 0x0E
  b := b.set! 0 cid
  b := b.set! 1 protoRat
  b := b.set! 3 0
  let ab := apn.toUTF8
  let take := if ab.size > 64 then 64 else ab.size
  for i in [:take] do b := b.set! (4 + i) (ab.get! i)
  b := b.set! 206 pdpType
  b := b.set! 236 roamPdpType
  return b

private def paySetupDataCall (cid rat pdpType apnType : UInt8) (apn : String) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 234
  for _ in [:234] do b := b.push 0
  b := b.set! 0 cid
  b := b.set! 1 rat
  b := b.set! 3 apnType
  let ab := apn.toUTF8
  let take := if ab.size > 64 then 64 else ab.size
  for i in [:take] do b := b.set! (4 + i) (ab.get! i)
  b := b.set! 206 pdpType
  return b

private def parsePsRegPay (p : @& ByteArray) : Option (UInt8 × UInt8 × UInt8) :=
  if p.size < 4 then none
  else some (p.get! 0, p.get! 1, p.get! 3) -- (rawReg, rejCause, sitRat)

private def sitStep (ch : UInt8) (msgId : UInt16) (token : UInt32) (pay : @& ByteArray) (tmo : UInt32 := 6000) : BaseIO (UInt32 × Option ByteArray) := do
  let (rc, rcmOpt) ← fmtSendAndWait ch msgId token pay tmo
  if rc != 0 then return (rc, none)
  match rcmOpt with
  | none => return (1, none)
  | some rcm =>
    match parseExynosRcmResp rcm with
    | some (_, _, _, err, rspPay) =>
      if err != 0 then return (6, some rspPay)
      return (0, some rspPay)
    | none => return (5, none)

private def sitStepErr (ch : UInt8) (msgId : UInt16) (token : UInt32) (pay : @& ByteArray) (tmo : UInt32 := 6000)
    : BaseIO (UInt32 × UInt8 × Option ByteArray) := do
  let (rc, rcmOpt) ← fmtSendAndWait ch msgId token pay tmo
  if rc != 0 then return (rc, 0, none)
  match rcmOpt with
  | none => return (1, 0, none)
  | some rcm =>
    match parseExynosRcmResp rcm with
    | some (_, _, _, err, rspPay) =>
      if err != 0 then return (6, err, some rspPay)
      return (0, 0, some rspPay)
    | none => return (5, 0, none)

private def sanitizeSrinfoBytes (raw : @& ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity 170
  let mut digitBuf := ByteArray.emptyWithCapacity 16
  let mut lastSpace := true
  let flushDigits := fun (o : ByteArray) (d : ByteArray) => Id.run do
    if d.size == 0 then return o
    if d.size >= 8 then
      return (((o.push 0x3C).push 0x4E).push 0x3E) -- "<N>"
    let mut acc := o
    for j in [:d.size] do
      if acc.size < 160 then acc := acc.push (d.get! j)
    return acc
  for i in [:raw.size] do
    if out.size >= 160 then break
    let b := raw.get! i
    if b >= 0x30 && b <= 0x39 then
      digitBuf := digitBuf.push b
    else
      if digitBuf.size > 0 then
        out := flushDigits out digitBuf
        digitBuf := ByteArray.emptyWithCapacity 16
        lastSpace := false
      if b > 0x20 && b <= 0x7E then
        out := out.push b
        lastSpace := false
      else
        if !lastSpace && out.size > 0 && out.size < 160 then
          out := out.push 0x20
          lastSpace := true
  if digitBuf.size > 0 && out.size < 160 then
    out := flushDigits out digitBuf
  let mut endLen := out.size
  while endLen > 0 && out.get! (endLen - 1) == 0x20 do
    endLen := endLen - 1
  if endLen > 160 then endLen := 160
  if endLen == 0 then return "<empty>"
  match String.fromUTF8? (extractBytes out 0 endLen) with
  | some s => return s
  | none => return "<invalid>"

private def readSrinfoSafe : BaseIO (UInt32 × UInt32 × UInt32 × UInt64 × String) := do
  let srBase := modemIpcShmemBase + 0x00400000
  Hal.dcacheCivac srBase 0x400
  let sr0 ← Hal.rd32LeMem srBase
  let sr1 ← Hal.rd32LeMem (srBase + 4)
  let flt830 ← Hal.rd32LeMem (modemIpcShmemBase + 0x0830)
  let pcieP ← ModemPcie.modemProbeSafe
  let raw ← Hal.readBytes srBase 384
  return (sr0, sr1, flt830, pcieP, sanitizeSrinfoBytes raw)

private def dumpRawRxqSafe : BaseIO String := do
  Hal.dcacheCivac modemIpcShmemBase 64
  let rawH ← Hal.rd32LeMem (modemIpcShmemBase + 0x20)
  let rawT ← Hal.rd32LeMem (modemIpcShmemBase + 0x24)
  let qSz := shmemRawRxQSize.toUInt32
  let usage := circUsage qSz rawH rawT
  if usage < 12 then return "empty"
  let take := if usage > 512 then 512 else usage
  ringCopyOut (modemIpcShmemBase + shmemRawRxBaseOff) qSz rawT udlFramePa take
  let mut pos : UInt32 := 0
  let mut frames : List String := []
  let mut idx : Nat := 0
  while pos + 12 <= take && idx < 6 do
    let sync ← Hal.rd16LeMem (udlFramePa + pos.toUInt64)
    let flen := (← Hal.rd16LeMem (udlFramePa + pos.toUInt64 + 6)).toUInt32
    let fch  ← Hal.rd8 (udlFramePa + pos.toUInt64 + 8)
    let cseq ← Hal.rd8 (udlFramePa + pos.toUInt64 + 9)
    if sync != 0xABCD || flen < 12 || pos + flen > take then
      frames := ("@off=" ++ Nat.repr pos.toNat ++ ":sync=" ++ hex16Str sync ++ ",len=" ++ Nat.repr flen.toNat) :: frames
      break
    let pLen := flen - 12
    let pRaw ← Hal.readBytes (udlFramePa + pos.toUInt64 + 12) (if pLen > 120 then 120 else pLen)
    let mut hdrHex := ""
    let hLim := if pRaw.size > 16 then 16 else pRaw.size
    for i in [:hLim] do
      let b := pRaw.get! i
      let bs := (ByteArray.emptyWithCapacity 2).push (hexNibChar (b >>> 4)) |>.push (hexNibChar (b &&& 0xF))
      let pair := match String.fromUTF8? bs with | some s => s | none => "00"
      hdrHex := if i == 0 then pair else hdrHex ++ " " ++ pair
    let txt := if pLen > 16 then " txt=" ++ sanitizeSrinfoBytes pRaw else ""
    frames := ("#" ++ Nat.repr idx ++ "(ch=" ++ Nat.repr fch.toNat ++ ",seq=" ++ Nat.repr cseq.toNat ++
      ",len=" ++ Nat.repr flen.toNat ++ ",hex=[" ++ hdrHex ++ "]" ++ txt ++ ")") :: frames
    pos := pos + flen + exynosPad8 flen
    idx := idx + 1
  return "use=" ++ Nat.repr usage.toNat ++ " " ++ String.intercalate " ; " frames.reverse

private def logCpDropDiag (logStep : String → BaseIO Unit) (tag : String) (rc : UInt32) : BaseIO Unit := do
  Hal.dcacheCivac modemIpcShmemBase 64
  Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
  let magic ← Hal.rd32LeMem modemIpcShmemBase
  let txH   ← Hal.rd32LeMem (modemIpcShmemBase + 0x08)
  let txT   ← Hal.rd32LeMem (modemIpcShmemBase + 0x0C)
  let rxH   ← Hal.rd32LeMem (modemIpcShmemBase + 0x10)
  let rxT   ← Hal.rd32LeMem (modemIpcShmemBase + 0x14)
  let cp2ap ← Hal.rd32LeMem (modemIpcShmemBase + 0x0804)
  let cpSt  ← Hal.rd32LeMem (modemIpcShmemBase + 0x080C)
  let simW  ← ModemPcie.modemProbeSimDet
  let flt1  ← Hal.probeRd32 0x12092000
  let flt2  ← Hal.probeRd32 0x131F2000
  logStep ("[CELL] cp_drop(" ++ tag ++ ") rc=" ++ Nat.repr rc.toNat ++
    " magic=" ++ Console.hex64Str magic.toUInt64 ++
    " tx=(" ++ Console.hex64Str txH.toUInt64 ++ "," ++ Console.hex64Str txT.toUInt64 ++ ")" ++
    " rx=(" ++ Console.hex64Str rxH.toUInt64 ++ "," ++ Console.hex64Str rxT.toUInt64 ++ ")" ++
    " cp2ap=" ++ Console.hex64Str cp2ap.toUInt64 ++
    " cpSt=" ++ Console.hex64Str cpSt.toUInt64 ++
    " simdet=" ++ Console.hex64Str simW ++
    " s2h1=" ++ Console.hex64Str flt1.toUInt64 ++
    " s2h2=" ++ Console.hex64Str flt2.toUInt64)
  let (sr0, sr1, flt830, pcieP, srTxt) ← readSrinfoSafe
  logStep ("[CELL] srinfo sr0=" ++ Console.hex64Str sr0.toUInt64 ++
    " sr1=" ++ Console.hex64Str sr1.toUInt64 ++
    " flt830=" ++ Console.hex64Str flt830.toUInt64 ++
    " pcieP=" ++ Console.hex64Str pcieP ++
    " txt=" ++ srTxt)
  let extra ← ipcExtraDiag
  logStep ("[CELL] ipc_extra " ++ extra)
  let rawDiag ← dumpRawRxqSafe
  logStep ("[CELL] raw_rxq " ++ rawDiag)
  flushIndLog logStep "drop"

private def simTagStr (rc : UInt32) (pOpt : Option ByteArray) : String :=
  match pOpt with
  | none => "rc=" ++ Nat.repr rc.toNat ++ "(none)"
  | some p => "rc=" ++ Nat.repr rc.toNat ++ "/sz=" ++ Nat.repr p.size ++
      "/b0=" ++ Nat.repr (if p.size > 0 then (p.get! 0).toNat else 255) ++
      "/n=" ++ Nat.repr (if p.size > 2 then (p.get! 2).toNat else 255) ++
      "/a=" ++ Nat.repr (if p.size > 4 then (p.get! 4).toNat else 255)

private def logReg20Snap (logStep : String → BaseIO Unit) (dataCh : UInt8) (tokBase : UInt32) : BaseIO Unit := do
  let (smRc, smPay) ← sitStep dataCh sitGetSimStatus (tokBase + 0x100) (ByteArray.emptyWithCapacity 0) 3000
  let (csRc, csPay) ← sitStep dataCh 0x0700 (tokBase + 0x101) (ByteArray.emptyWithCapacity 0) 3000
  let (opRc, opPay) ← sitStep dataCh 0x0702 (tokBase + 0x102) (ByteArray.emptyWithCapacity 0) 3000
  let (dcRc, dcPay) ← sitStep dataCh 0x0602 (tokBase + 0x103) (ByteArray.emptyWithCapacity 0) 3000
  let csTag :=
    match csPay with
    | some p =>
      if csRc == 0 && p.size >= 4 then
        Nat.repr (p.get! 0).toNat ++ "/" ++ Nat.repr (p.get! 1).toNat ++ "/" ++ Nat.repr (p.get! 3).toNat
      else "rc=" ++ Nat.repr csRc.toNat
    | none => "rc=" ++ Nat.repr csRc.toNat
  let opTag :=
    match opPay with
    | some p =>
      if opRc == 0 && p.size >= 16 then
        let plmn := parseSitDigitsAt p 0 6
        let shrt := parseSitStrAt p 16 (if p.size > 48 then 32 else p.size - 16)
        (if plmn == "" then "-" else plmn) ++ "/" ++ (if shrt == "" then "-" else shrt)
      else "rc=" ++ Nat.repr opRc.toNat ++ "/sz=" ++ Nat.repr p.size
    | none => "rc=" ++ Nat.repr opRc.toNat
  let dcSz := match dcPay with | some p => p.size | none => 0
  let rawDiag ← dumpRawRxqSafe
  logStep ("[CELL] on_reg20 sim=" ++ simTagStr smRc smPay ++ " cs=" ++ csTag ++
    " op=" ++ opTag ++ " dcl=" ++ Nat.repr dcRc.toNat ++ "/" ++ Nat.repr dcSz)
  logStep ("[CELL] on_reg20_raw " ++ rawDiag)

private partial def pollAttachLoop (logStep : String → BaseIO Unit) (dataCh : UInt8) (tokBase : UInt32) (pollsLeft : Nat)
    (lastReg lastRej lastRat : UInt8) : BaseIO (UInt8 × UInt8 × UInt8) := do
  if pollsLeft == 0 then return (lastReg, lastRej, lastRat)
  let (rc, payOpt) ← sitStep dataCh sitGetPsRegState tokBase (ByteArray.emptyWithCapacity 0) 5000
  let mut reg := lastReg
  let mut rej := lastRej
  let mut rat := lastRat
  if rc == 0 then
    match payOpt with
    | some p =>
      match parsePsRegPay p with
      | some (rg, rj, rt) =>
        reg := rg; rej := rj; rat := rt
        if reg != lastReg || rat != lastRat || (pollsLeft % 5 == 0) then
          let b2 := if p.size > 2 then (p.get! 2).toNat else 255
          let b4 := if p.size > 4 then (p.get! 4).toNat else 255
          let b5 := if p.size > 5 then (p.get! 5).toNat else 255
          let b6 := if p.size > 6 then (p.get! 6).toNat else 255
          let b7 := if p.size > 7 then (p.get! 7).toNat else 255
          logStep ("[CELL] poll rem=" ++ Nat.repr pollsLeft ++ " reg=" ++ Nat.repr reg.toNat ++
            " rej=" ++ Nat.repr rej.toNat ++ " b2=" ++ Nat.repr b2 ++ " rat=" ++ Nat.repr rat.toNat ++
            " b4=" ++ Nat.repr b4 ++ " b5=" ++ Nat.repr b5 ++ " b6=" ++ Nat.repr b6 ++
            " b7=" ++ Nat.repr b7 ++ " sz=" ++ Nat.repr p.size)
        if reg == 20 && lastReg != 20 then
          logReg20Snap logStep dataCh tokBase
        if reg == 1 || reg == 5 then return (reg, rej, rat)
      | none => pure ()
    | none => pure ()
  else if rc == 3 then
    return (reg, rej, rat)
  else if rc == 7 || rc == 8 then
    logCpDropDiag logStep ("poll" ++ Nat.repr pollsLeft) rc
    return (reg, rej, rat)
  else if pollsLeft % 5 == 0 then
    logStep ("[CELL] poll rem=" ++ Nat.repr pollsLeft ++ " rc=" ++ Nat.repr rc.toNat)
  Hal.delayMs 1000
  pollAttachLoop logStep dataCh (tokBase + 1) (pollsLeft - 1) reg rej rat

private def resetSitIndState (preserveCarrier : Bool := false) : BaseIO Unit := do
  seen4601MaskRef.set 0
  cc4601OkRef.set false
  radioStateCh1Ref.set 0
  if !preserveCarrier then
    simCarrier0Ref.set ""
    simCarrier1Ref.set ""
  indLogRef.set []
  indLogCntRef.set 0
  ind0906CntRef.set 0

private def sitBringUpKomodo (logStep : String → BaseIO Unit) (rfRawSz : UInt32) (resetInds : Bool := true)
    (preserveCarrier : Bool := false)
    : BaseIO (UInt8 × SimStatus × RmnetState × String) := do
  if resetInds then
    resetSitIndState preserveCarrier
  let _ ← fmtDrainInd 1500 400
  let simTag := simTagStr
  -- 7. Exact interleaved DSDS init on Slot 0 (ch=245) + Slot 1 (ch=246 eSIM) + Carrier Config
  let rtcOpt ← readLiveRtcYmdHms
  let (r0_0, r1_0) ← match rtcOpt with
    | some (yOff, mon0, dy, hr, mi, sc) =>
      let tp := ByteArray.mk #[yOff, mon0, dy, hr, mi, sc]
      let (a0, _) ← sitStep exynosFmtCh0 sitSetApSystemTime 0x0401 tp 8000
      let a ← if a0 == 0 then pure a0 else do
        Hal.delayMs 300
        let (a1, _) ← sitStep exynosFmtCh0 sitSetApSystemTime 0x0408 tp 6000
        pure a1
      let (b, _) ← sitStep exynosFmtCh1 sitSetApSystemTime 0x0411 tp 8000
      pure (a, b)
    | none => pure (99, 99)
  let (r0_1, _) ← sitStep exynosFmtCh0 sitSetDevInfo 0x0402 (payDevInfo ()) 5000
  let (r1_1, _) ← sitStep exynosFmtCh1 sitSetDevInfo 0x0412 (payDevInfo ()) 5000
  let (r0_2, _) ← sitStep exynosFmtCh0 sitSetModemsConfig 0x0403 (ByteArray.mk #[1]) 5000
  let (r0_3, _) ← sitStep exynosFmtCh0 sitSetUnsolFilter 0x0404 (payLe32 0x1E) 5000
  let (r1_2, _) ← sitStep exynosFmtCh1 sitSetUnsolFilter 0x0413 (payLe32 0x1E) 5000
  let (r0_4, _) ← sitStep exynosFmtCh0 sitSetScreenState 0x0405 (payLe32 1) 5000
  let (r1_3, _) ← sitStep exynosFmtCh1 sitSetScreenState 0x0414 (payLe32 1) 8000
  let (r0_5, _) ← sitStep exynosFmtCh0 sitSetPrefData 0x0406 (ByteArray.mk #[1]) 5000
  let (uiccRc, _) ← sitStep exynosFmtCh1 sitSetUiccSub 0x0415 (ByteArray.mk #[1]) 8000
  let (r1_5, _) ← sitStep exynosFmtCh1 sitSetPsService 0x0416 (ByteArray.mk #[1]) 5000
  let (r1_6, _) ← sitStep exynosFmtCh1 sitSetMobileData 0x0417 (ByteArray.mk #[1, 1]) 5000
  -- Apply SGC, Carrier Config (`0x4600`), Allowed Network (`0x074F` LTE), and IA APN (`0x0603` `h2g2`)
  -- WHILE RADIO IS STILL OFF (`0802=0`), BEFORE turning radio ON (`sitSetRadioPower=2`).
  -- Sending `0x4600` after `sitSetRadioPower(2)` triggers an in-flight RF teardown that drops `CP_ACTIVE` at 14.6s.
  let rawPreCc ← dumpRawRxqSafe
  let (sgcRc, _) ← sitStep exynosFmtCh1 sitOemSetSgcVal 0x0419 ("01".toUTF8) 10000
  let ccHash ← carrierShaRef.get
  let m4601PreCc ← seen4601MaskRef.get
  cc4601OkRef.set false
  let (ccRc, ccPay) ← sitStep exynosFmtCh1 sitOemSetCarrierCfg 0x041A (payCarrierManifestFi ccHash) 10000
  let tCcW0 ← Hal.timeMs
  let mut ccOk ← cc4601OkRef.get
  for _ in [:24] do
    if ccOk then break
    let cpActW := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
    if cpActW == 0 then break
    let _ ← fmtDrainInd 500 500
    ccOk ← cc4601OkRef.get
    if ccOk then
      let _ ← fmtDrainInd 400 200
  let tCcW1 ← Hal.timeMs
  if m4601PreCc != 0 then
    seen4601MaskRef.set ((← seen4601MaskRef.get) ||| m4601PreCc)
  let rawPostCc ← dumpRawRxqSafe
  -- 8. Set `0x091A=3` (`turnOnIms`; `0x091A=0` breaks Fi LTE DL) + IMS PS Voice Preferred (`0x092F=3`),
  --    register Dual-PDN Data Profiles ("h2g2" profile 0 + "ims" profile 2, apnMask=0x40), Allowed Network
  --    (`0x00000080` LTE) + IA APN (`h2g2`) while radio is OFF, then Radio-ON (`2`) ONCE
  let s1Apn ← effectivePrimaryApnForSlot 1
  let _ ← sitStep exynosFmtCh1 sitSetVoiceOperation 0x040C (ModemAims.buildSetVoiceOperationReq true) 5000
  let _ ← sitStep exynosFmtCh1 ModemAims.sitSetPreferredCallCapa 0x040D (ModemAims.buildSetPreferredCallCapaReq 3) 5000
  let (ntwRc, _) ← sitStep exynosFmtCh1 sitSetAllowedNtw 0x041B (payLe32 0x00000080) 8000
  let _ ← sitStep exynosFmtCh1 sitSetDataProfile 0x040E (ModemAims.buildSetDataProfileReq s1Apn 0 3 3 0x11) 6000
  let _ ← sitStep exynosFmtCh1 sitSetDataProfile 0x040F (ModemAims.buildSetDataProfileReq "ims" 2 2 2 0x40) 6000
  let (iaRc, _) ← sitStep exynosFmtCh1 sitSetIaApn 0x041C (payIaApn 17 1 1 s1Apn) 8000
  let (rpRc, _) ← sitStep exynosFmtCh1 sitSetRadioPower 0x0418 (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
  let _ ← fmtDrainInd 1500 400
  let _ ← sitStep exynosFmtCh1 sitSetPsService 0x041D (ByteArray.mk #[1]) 6000
  let _ ← fmtDrainInd 600 300
  ccOk ← cc4601OkRef.get
  let r0802 ← radioStateCh1Ref.get
  let seen4601 := (← seen4601MaskRef.get) != 0
  Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
  let ccCpSt ← Hal.rd32LeMem (modemIpcShmemBase + 0x080C)
  let ccGpa5 := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x7
  let ccHead := match ccPay with | some p => if p.size > 0 then (p.get! 0).toNat else 255 | none => 255
  let r0Tag := Nat.repr r0_0.toNat ++ "/" ++ Nat.repr r0_1.toNat ++ "/" ++ Nat.repr r0_2.toNat ++ "/" ++ Nat.repr r0_3.toNat ++ "/" ++ Nat.repr r0_4.toNat ++ "/" ++ Nat.repr r0_5.toNat
  let r1Tag := Nat.repr r1_0.toNat ++ "/" ++ Nat.repr r1_1.toNat ++ "/" ++ Nat.repr r1_2.toNat ++ "/" ++ Nat.repr r1_3.toNat ++ "/" ++ Nat.repr uiccRc.toNat ++ "/" ++ Nat.repr r1_5.toNat ++ "/" ++ Nat.repr r1_6.toNat ++ "/" ++ Nat.repr sgcRc.toNat ++ "/" ++ Nat.repr ccRc.toNat ++ "/" ++ Nat.repr rpRc.toNat
  let rtcTag := match rtcOpt with
    | some (y, m, d, h, mi, s) =>
      "1(" ++ Nat.repr (1900 + y.toNat) ++ "-" ++ Nat.repr (m.toNat + 1) ++ "-" ++ Nat.repr d.toNat ++
      "_" ++ Nat.repr h.toNat ++ ":" ++ Nat.repr mi.toNat ++ ":" ++ Nat.repr s.toNat ++ ")"
    | none => "0"
  let ccRawDiag ← dumpRawRxqSafe
  logStep ("[CELL] cc rtc=" ++ rtcTag ++ " cc_sha=" ++ Nat.repr ccHash.size ++ " r0=" ++ r0Tag ++ " r1=" ++ r1Tag ++
    " m=" ++ Nat.repr ccHead ++ " 4601=" ++ (if ccOk then "ok" else if seen4601 then "1" else "0") ++ "/" ++ Nat.repr (← seen4601MaskRef.get).toNat ++
    " r0802=" ++ Nat.repr r0802.toNat ++ " wait=" ++ Nat.repr (tCcW1 - tCcW0).toNat ++
    " cpSt=" ++ Console.hex64Str ccCpSt.toUInt64 ++ " gpa5=" ++ Nat.repr ccGpa5.toNat ++
    " rawPre=[" ++ rawPreCc ++ "] rawPost=[" ++ rawPostCc ++ "] raw=[" ++ ccRawDiag ++ "]")
  let nwAutoRc : UInt32 := iaRc
  let isRealCar := fun (c : String) => c != "" && !(c.startsWith "999")
  let c1Pre ← simCarrier1Ref.get
  let c0Pre ← simCarrier0Ref.get
  let m4601Pre ← seen4601MaskRef.get
  let mut sim1St : SimStatus := simUnknown
  let mut sim0St : SimStatus := simUnknown
  if isRealCar c1Pre || (m4601Pre != 0 && uiccRc == 0 && r1_5 == 0) then
    sim1St := simReady
    logStep ("[CELL] sim1=ready(cc) ntw=" ++ Nat.repr ntwRc.toNat ++ "/" ++ Nat.repr nwAutoRc.toNat ++ " m4601=" ++ Nat.repr m4601Pre.toNat ++ " car1=" ++ (if c1Pre == "" then "none" else c1Pre) ++ " car0=" ++ (if c0Pre == "" then "none" else c0Pre))
  else
    let (s1Rc0, sim1Pay0) ← sitStep exynosFmtCh1 sitGetSimStatus 0x0201 (ByteArray.emptyWithCapacity 0) 5000
    let (s1RcInit, sim1PayInit) ← if s1Rc0 == 0 then pure (s1Rc0, sim1Pay0) else do
      Hal.delayMs 300
      sitStep exynosFmtCh1 sitGetSimStatus 0x0204 (ByteArray.emptyWithCapacity 0) 5000
    let mut s1Rc := s1RcInit
    let mut sim1PayOpt := sim1PayInit
    sim1St := match sim1PayOpt with | some p => parseSitSimStatusRsp p | none => simUnknown
    let (s0RcInit, sim0PayInit) ← sitStep exynosFmtCh0 sitGetSimStatus 0x0202 (ByteArray.emptyWithCapacity 0) 5000
    let mut s0Rc := s0RcInit
    let mut sim0PayOpt := sim0PayInit
    sim0St := match sim0PayOpt with | some p => parseSitSimStatusRsp p | none => simUnknown
    if sim1St != simReady && !isRealCar (← simCarrier1Ref.get) then
      let _ ← sitStep exynosFmtCh1 sitSetSimCardPower 0x0210 (ByteArray.mk #[0]) 6000
      Hal.delayMs 250
      let _ ← sitStep exynosFmtCh1 sitSetSimCardPower 0x0211 (ByteArray.mk #[1]) 6000
      let _ ← fmtDrainInd 3000 400
      let _ ← sitStep exynosFmtCh0 sitSetPrefData 0x021A (ByteArray.mk #[1]) 5000
      if !isRealCar (← simCarrier1Ref.get) then
        let _ ← sitStep exynosFmtCh1 sitSetUiccSub 0x0212 (ByteArray.mk #[0]) 6000
        let _ ← sitStep exynosFmtCh1 sitSetUiccSub 0x0213 (ByteArray.mk #[1]) 6000
        let _ ← fmtDrainInd 2500 400
      let _ ← sitStep exynosFmtCh1 sitSetPsService 0x021B (ByteArray.mk #[1]) 5000
      let _ ← sitStep exynosFmtCh1 sitSetMobileData 0x021C (ByteArray.mk #[1, 1]) 5000
      let (s1Rc', sim1Pay') ← sitStep exynosFmtCh1 sitGetSimStatus 0x0218 (ByteArray.emptyWithCapacity 0) 5000
      s1Rc := s1Rc'; sim1PayOpt := sim1Pay'
      sim1St := match sim1PayOpt with | some p => parseSitSimStatusRsp p | none => simUnknown
    if sim1St != simReady && sim0St != simReady then
      let _ ← sitStep exynosFmtCh0 sitSetSimCardPower 0x0214 (ByteArray.mk #[1]) 6000
      let _ ← fmtDrainInd 2500 400
      if !isRealCar (← simCarrier0Ref.get) then
        let _ ← sitStep exynosFmtCh0 sitSetUiccSub 0x0216 (ByteArray.mk #[1]) 6000
        let _ ← fmtDrainInd 2500 400
      let (s0Rc', sim0Pay') ← sitStep exynosFmtCh0 sitGetSimStatus 0x0219 (ByteArray.emptyWithCapacity 0) 5000
      s0Rc := s0Rc'; sim0PayOpt := sim0Pay'
      sim0St := match sim0PayOpt with | some p => parseSitSimStatusRsp p | none => simUnknown
    let c1Tag ← simCarrier1Ref.get
    let c0Tag ← simCarrier0Ref.get
    logStep ("[CELL] sim1=" ++ simStatusStr sim1St ++ "(" ++ simTag s1Rc sim1PayOpt ++ ") sim0=" ++ simStatusStr sim0St ++ "(" ++ simTag s0Rc sim0PayOpt ++ ") ntw=" ++ Nat.repr ntwRc.toNat ++ "/" ++ Nat.repr nwAutoRc.toNat ++ " m4601=" ++ Nat.repr (← seen4601MaskRef.get).toNat ++ " car1=" ++ (if c1Tag == "" then "none" else c1Tag) ++ " car0=" ++ (if c0Tag == "" then "none" else c0Tag))
  flushIndLog logStep "cc"
  let useSlot0 := sim1St == simNoSim && sim0St == simReady
  let mut activeSlot : UInt8 := if useSlot0 then 0 else 1
  let mut dataCh     : UInt8 := if useSlot0 then exynosFmtCh0 else exynosFmtCh1
  let mut dataCid    : UInt8 := if useSlot0 then 1 else 17
  let mut simSt      : SimStatus := if useSlot0 then sim0St else (if sim1St != simUnknown then sim1St else sim0St)
  if useSlot0 then
    let _ ← sitStep exynosFmtCh0 sitSetPrefData 0x0407 (ByteArray.mk #[0]) 4000
    let _ ← sitStep exynosFmtCh0 sitSetUiccSub 0x0415 (ByteArray.mk #[1]) 6000
    let _ ← sitStep exynosFmtCh0 sitSetPsService 0x0416 (ByteArray.mk #[1]) 5000
    let _ ← sitStep exynosFmtCh0 sitSetMobileData 0x0417 (ByteArray.mk #[1, 1]) 5000
    let _ ← sitStep exynosFmtCh0 sitOemSetSgcVal 0x0419 ("01".toUTF8) 10000
    let _ ← sitStep exynosFmtCh0 sitOemSetCarrierCfg 0x041A (payCarrierManifestFi (ByteArray.emptyWithCapacity 0)) 10000
    let _ ← sitStep exynosFmtCh0 sitSetAllowedNtw 0x041B (payLe32 0x00000080) 6000
    let _ ← sitStep exynosFmtCh0 sitSetRadioPower 0x0418 (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
  -- 9. PS Reg poll (12 direct pre_cyc polls after clean Radio-ON) + fallback radio cycles (`cyc1`/`cyc2`)
  let prePolls : Nat := if rpRc == 0 && ntwRc == 0 then 12 else 3
  let (reg0, rej0, rat0) ← pollAttachLoop logStep dataCh 0x0420 prePolls 0 0 0
  logStep ("[CELL] pre_cyc reg=" ++ Nat.repr reg0.toNat ++ " rej=" ++ Nat.repr rej0.toNat ++ " rat=" ++ Nat.repr rat0.toNat ++ " m4601=" ++ Nat.repr (← seen4601MaskRef.get).toNat)
  let mut reg := reg0
  let mut rej := rej0
  let mut rat := rat0
  let mut earlyDataUp := false
  let mut earlyCid : UInt8 := dataCid
  let mut earlyIp : UInt32 := 0
  let mut earlyDns : UInt32 := 0
  let iaApn ← effectivePrimaryApnForSlot activeSlot
  let isCpAlive : BaseIO Bool := do
    let frq ← Hal.cntfrq
    let t0 ← Hal.cntpct
    while true do
      Hal.dcacheCivac modemIpcShmemBase 64
      let magic ← Hal.rd32LeMem modemIpcShmemBase
      if magic == 0xDEADDEAD then return false
      let cpAct := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
      if cpAct != 0 then return true
      if (← Hal.cntpct) - t0 >= frq then return false
      Hal.delayMs 5
    return false
  if reg != 1 && reg != 5 && (← isCpAlive) then
    let (cy0, _) ← sitStep dataCh sitSetRadioPower 0x0428 (ByteArray.mk #[1, 0, 0, 0, 0, 0]) 20000
    Hal.delayMs (if cy0 == 0 then 500 else 1500)
    let (cy1, _) ← sitStep dataCh sitSetAllowedNtw 0x0429 (payLe32 0x00000080) 12000
    let (cy2, _) ← sitStep dataCh sitSetIaApn 0x042A (payIaApn dataCid 1 1 iaApn) 12000
    let (cy3, _) ← sitStep dataCh sitSetRadioPower 0x042B (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
    Hal.delayMs 500
    let (cy4, _) ← sitStep dataCh sitSetPsService 0x042C (ByteArray.mk #[1]) 8000
    logStep ("[CELL] cyc1=" ++ Nat.repr cy0.toNat ++ "/" ++ Nat.repr cy1.toNat ++ "/" ++ Nat.repr cy2.toNat ++ "/" ++ Nat.repr cy3.toNat ++ "/" ++ Nat.repr cy4.toNat ++ " raw=[" ++ (← dumpRawRxqSafe) ++ "]")
    flushIndLog logStep "cyc1"
    let (r', rj', rt') ← pollAttachLoop logStep dataCh 0x0430 25 reg rej rat
    reg := r'; rej := rj'; rat := rt'
    if reg != 1 && reg != 5 && (← isCpAlive) then
      let (csRc, csPay) ← sitStep dataCh 0x0700 0x043E (ByteArray.emptyWithCapacity 0) 3000
      let (opRc, opPay) ← sitStep dataCh 0x0702 0x043F (ByteArray.emptyWithCapacity 0) 3000
      let (smRc, smPay) ← sitStep dataCh sitGetSimStatus 0x043C (ByteArray.emptyWithCapacity 0) 3000
      let (dclRc, dclPay) ← sitStep dataCh 0x0602 0x043D (ByteArray.emptyWithCapacity 0) 3000
      let csTag :=
        match csPay with
        | some p =>
          if csRc == 0 && p.size >= 4 then
            Nat.repr (p.get! 0).toNat ++ "/" ++ Nat.repr (p.get! 1).toNat ++ "/" ++ Nat.repr (p.get! 3).toNat
          else "rc=" ++ Nat.repr csRc.toNat
        | none => "rc=" ++ Nat.repr csRc.toNat
      let opTag :=
        match opPay with
        | some p =>
          if opRc == 0 && p.size >= 16 then
            let plmn := parseSitDigitsAt p 0 6
            let shrt := parseSitStrAt p 16 (if p.size > 48 then 32 else p.size - 16)
            (if plmn == "" then "-" else plmn) ++ "/" ++ (if shrt == "" then "-" else shrt)
          else "rc=" ++ Nat.repr opRc.toNat ++ "/sz=" ++ Nat.repr p.size
        | none => "rc=" ++ Nat.repr opRc.toNat
      let dclSz := match dclPay with | some p => p.size | none => 0
      logStep ("[CELL] diag cs_reg=" ++ csTag ++ " op=" ++ opTag ++
        " sim=" ++ simTag smRc smPay ++ " dcl=" ++ Nat.repr dclRc.toNat ++ "/" ++ Nat.repr dclSz)
      if ← isCpAlive then
        let earlyRat : UInt8 := if rat == 14 || rat == 20 || rat == 21 then rat else 14
        let (ecRc, ecErr, ecPayOpt) ← sitStepErr dataCh sitSetupDataCall 0x043B (paySetupDataCall dataCid earlyRat 1 1 iaApn) 10000
        if ecRc == 0 then
          match ecPayOpt with
          | some p =>
            match parseSitDataCallRsp p with
            | some (c, ip, dns) =>
              earlyCid := c; earlyIp := ip; earlyDns := dns; earlyDataUp := true
              logStep ("[CELL] pre_cyc2_pdp UP apn=" ++ iaApn ++ " cid=" ++ Nat.repr c.toNat)
            | none =>
              let st16 := if p.size >= 2 then (readLe16At p 0).toNat else 999
              let act8 := if p.size >= 4 then (p.get! 3).toNat else 999
              let pt8  := if p.size >= 5 then (p.get! 4).toNat else 999
              logStep ("[CELL] pre_cyc2_pdp FAIL apn=" ++ iaApn ++ " sz=" ++ Nat.repr p.size ++ " st=" ++ Nat.repr st16 ++ " act=" ++ Nat.repr act8 ++ " pt=" ++ Nat.repr pt8)
          | none =>
            logStep ("[CELL] pre_cyc2_pdp none apn=" ++ iaApn)
        else
          logStep ("[CELL] pre_cyc2_pdp rc=" ++ Nat.repr ecRc.toNat ++ " err=" ++ Nat.repr ecErr.toNat ++ " apn=" ++ iaApn)
      if !earlyDataUp && (← isCpAlive) then
        let (d0, _) ← sitStep dataCh sitSetRadioPower 0x0440 (ByteArray.mk #[1, 0, 0, 0, 0, 0]) 15000
        Hal.delayMs (if d0 == 0 then 500 else 1500)
        let (d1, _) ← sitStep dataCh sitSetAllowedNtw 0x0441 (payLe32 0x000403FE) 12000
        let (d2, _) ← sitStep dataCh sitSetDataProfile 0x044F (ModemAims.buildSetDataProfileReq iaApn 0 3 3 0x11) 8000
        let _ ← sitStep dataCh sitSetDataProfile 0x044E (ModemAims.buildSetDataProfileReq "ims" 2 2 2 0x40) 8000
        let (d3, _) ← sitStep dataCh sitSetIaApn 0x0442 (payIaApn dataCid 3 3 iaApn) 12000
        let (d4, _) ← sitStep dataCh sitSetRadioPower 0x0443 (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
        Hal.delayMs 500
        let (d5, _) ← sitStep dataCh sitSetPsService 0x0444 (ByteArray.mk #[1]) 8000
        logStep ("[CELL] cyc2(v4v6," ++ iaApn ++ ")=" ++ Nat.repr d0.toNat ++ "/" ++ Nat.repr d1.toNat ++ "/" ++ Nat.repr d2.toNat ++ "/" ++ Nat.repr d3.toNat ++ "/" ++ Nat.repr d4.toNat ++ "/" ++ Nat.repr d5.toNat)
        let (r2, rj2, rt2) ← pollAttachLoop logStep dataCh 0x0445 20 reg rej rat
        reg := r2; rej := rj2; rat := rt2
      if !earlyDataUp && reg != 1 && reg != 5 && (← isCpAlive) then
        let (e0, _) ← sitStep dataCh sitSetRadioPower 0x0460 (ByteArray.mk #[1, 0, 0, 0, 0, 0]) 15000
        Hal.delayMs (if e0 == 0 then 500 else 1500)
        let (e1, _) ← sitStep dataCh sitSetAllowedNtw 0x0461 (payLe32 0x00000080) 12000
        let (e2, _) ← sitStep dataCh sitSetDataProfile 0x0462 (payDataProfile "" 0 3 3) 8000
        let (e3, _) ← sitStep dataCh sitSetIaApn 0x0463 (payIaApn dataCid 3 3 "") 12000
        let (e4, _) ← sitStep dataCh sitSetRadioPower 0x0464 (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
        Hal.delayMs 500
        let (e5, _) ← sitStep dataCh sitSetPsService 0x0465 (ByteArray.mk #[1]) 8000
        logStep ("[CELL] cyc3(empty)=" ++ Nat.repr e0.toNat ++ "/" ++ Nat.repr e1.toNat ++ "/" ++ Nat.repr e2.toNat ++ "/" ++ Nat.repr e3.toNat ++ "/" ++ Nat.repr e4.toNat ++ "/" ++ Nat.repr e5.toNat)
        let (r3, rj3, rt3) ← pollAttachLoop logStep dataCh 0x0466 15 reg rej rat
        reg := r3; rej := rj3; rat := rt3
        flushIndLog logStep "cyc3"
  -- 10. Activate PDP Call (`0x0600`) -> real carrier IPv4 + DNS
  logStep ("[CELL] attach reg=" ++ Nat.repr reg.toNat ++ " rej=" ++ Nat.repr rej.toNat ++ " rat=" ++ Nat.repr rat.toNat)
  let callRat : UInt8 := if rat == 14 || rat == 20 || rat == 21 then rat else 14
  let mut dataCidOut : UInt8 := earlyCid
  let mut ipBe : UInt32 := earlyIp
  let mut dnsBe : UInt32 := earlyDns
  let mut dataUp := earlyDataUp
  if !dataUp then
    if !(← isCpAlive) then
      logCpDropDiag logStep "pre_pdp" 8
    else
      let pdpApns ← effectivePdpApnsForSlot activeSlot
      for apnIdx in [:pdpApns.size] do
        if !dataUp then
          let (apn, pdpT) := pdpApns[apnIdx]!
          let (dcRc, dcErr, dcPayOpt) ← sitStepErr dataCh sitSetupDataCall (0x0450 + apnIdx.toUInt32) (paySetupDataCall dataCid callRat pdpT 1 apn) 15000
          if dcRc == 0 then
            match dcPayOpt with
            | some p =>
              match parseSitDataCallRsp p with
              | some (c, ip, dns) =>
                dataCidOut := c; ipBe := ip; dnsBe := dns; dataUp := true
                logStep ("[CELL] pdp UP apn=" ++ (if apn == "" then "<empty>" else apn) ++ " cid=" ++ Nat.repr c.toNat)
              | none =>
                let st16 := if p.size >= 2 then (readLe16At p 0).toNat else 999
                let act8 := if p.size >= 4 then (p.get! 3).toNat else 999
                let pt8  := if p.size >= 5 then (p.get! 4).toNat else 999
                logStep ("[CELL] pdp FAIL apn=" ++ (if apn == "" then "<empty>" else apn) ++ " sz=" ++ Nat.repr p.size ++ " st=" ++ Nat.repr st16 ++ " act=" ++ Nat.repr act8 ++ " pt=" ++ Nat.repr pt8)
            | none =>
              logStep ("[CELL] pdp none apn=" ++ (if apn == "" then "<empty>" else apn))
          else
            logStep ("[CELL] pdp rc=" ++ Nat.repr dcRc.toNat ++ " err=" ++ Nat.repr dcErr.toNat ++ " apn=" ++ (if apn == "" then "<empty>" else apn))
  -- 11. Automatic DSDS Slot 0 (`ch=245`, `cid=1`) fallback only when Slot 0 actually has a READY SIM app
  if !dataUp && !useSlot0 && (← isCpAlive) then
    let (s0Rc, s0Pay) ← sitStep exynosFmtCh0 sitGetSimStatus 0x0500 (ByteArray.emptyWithCapacity 0) 5000
    let s0St0 := match s0Pay with | some p => parseSitSimStatusRsp p | none => simUnknown
    let s0Apps : UInt8 := match s0Pay with | some p => if p.size > 2 then p.get! 2 else 0 | none => 0
    let c0Now ← simCarrier0Ref.get
    logStep ("[CELL] slot0_probe sim0=" ++ simStatusStr s0St0 ++ "(" ++ simTag s0Rc s0Pay ++ ") car0=" ++ (if c0Now == "" then "none" else c0Now))
    if s0Rc == 0 && (s0St0 == simReady || s0Apps > 0) then
      let (p0, _) ← sitStep exynosFmtCh0 sitSetPrefData 0x0501 (ByteArray.mk #[0]) 5000
      if s0St0 != simReady then
        let _ ← sitStep exynosFmtCh0 sitSetSimCardPower 0x0502 (ByteArray.mk #[1]) 6000
        let _ ← fmtDrainInd 1500 400
      let (p1, _) ← sitStep exynosFmtCh0 sitSetUiccSub 0x0503 (ByteArray.mk #[1]) 6000
      let (p2, _) ← sitStep exynosFmtCh0 sitSetPsService 0x0504 (ByteArray.mk #[1]) 5000
      let (p3, _) ← sitStep exynosFmtCh0 sitSetMobileData 0x0505 (ByteArray.mk #[1, 1]) 5000
      let (p4, _) ← sitStep exynosFmtCh0 sitSetRadioPower 0x0506 (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
      let (p5, _) ← sitStep exynosFmtCh0 sitSetAllowedNtw 0x0507 (payLe32 0x00000080) 6000
      let (p6, _) ← sitStep exynosFmtCh0 0x0704 0x0508 (ByteArray.emptyWithCapacity 0) 10000
      let _ ← fmtDrainInd 1500 400
      let (s0Rc2, s0Pay2) ← sitStep exynosFmtCh0 sitGetSimStatus 0x0509 (ByteArray.emptyWithCapacity 0) 5000
      let s0St2 := match s0Pay2 with | some p => parseSitSimStatusRsp p | none => simUnknown
      let c0After ← simCarrier0Ref.get
      logStep ("[CELL] slot0_init sim0=" ++ simStatusStr s0St2 ++ "(" ++ simTag s0Rc2 s0Pay2 ++ ") car0=" ++
        (if c0After == "" then "none" else c0After) ++ " rc=" ++
        Nat.repr p0.toNat ++ "/" ++ Nat.repr p1.toNat ++ "/" ++ Nat.repr p2.toNat ++ "/" ++
        Nat.repr p3.toNat ++ "/" ++ Nat.repr p4.toNat ++ "/" ++ Nat.repr p5.toNat ++ "/" ++ Nat.repr p6.toNat)
      flushIndLog logStep "slot0"
      if (s0St2 == simReady || isRealCar c0After) && (← isCpAlive) then
        let (r0a, rj0a, rt0a) ← pollAttachLoop logStep exynosFmtCh0 0x0520 15 0 0 0
        let mut regS0 := r0a
        let mut rejS0 := rj0a
        let mut ratS0 := rt0a
        if regS0 != 1 && regS0 != 5 && (← isCpAlive) then
          let (sc0, _) ← sitStep exynosFmtCh0 sitSetRadioPower 0x0530 (ByteArray.mk #[1, 0, 0, 0, 0, 0]) 15000
          Hal.delayMs (if sc0 == 0 then 500 else 1500)
          let (sc1, _) ← sitStep exynosFmtCh0 sitSetAllowedNtw 0x0531 (payLe32 0x000403FE) 12000
          let (sc2, _) ← sitStep exynosFmtCh0 sitSetIaApn 0x0532 (payIaApn 1 3 3 "") 12000
          let (sc3, _) ← sitStep exynosFmtCh0 sitSetRadioPower 0x0533 (ByteArray.mk #[2, 0, 0, 0, 0, 0]) 25000
          Hal.delayMs 500
          let (sc4, _) ← sitStep exynosFmtCh0 sitSetPsService 0x0534 (ByteArray.mk #[1]) 8000
          logStep ("[CELL] slot0_cyc=" ++ Nat.repr sc0.toNat ++ "/" ++ Nat.repr sc1.toNat ++ "/" ++
            Nat.repr sc2.toNat ++ "/" ++ Nat.repr sc3.toNat ++ "/" ++ Nat.repr sc4.toNat)
          let (r0b, rj0b, rt0b) ← pollAttachLoop logStep exynosFmtCh0 0x0535 15 regS0 rejS0 ratS0
          regS0 := r0b; rejS0 := rj0b; ratS0 := rt0b
        logStep ("[CELL] slot0_attach reg=" ++ Nat.repr regS0.toNat ++ " rej=" ++ Nat.repr rejS0.toNat ++ " rat=" ++ Nat.repr ratS0.toNat)
        if ← isCpAlive then
          let s0Rat : UInt8 := if ratS0 == 14 || ratS0 == 20 || ratS0 == 21 then ratS0 else 14
          let s0PdpApns ← effectivePdpApnsForSlot 0
          for apnIdx in [:s0PdpApns.size] do
            if !dataUp then
              let (apn, pdpT) := s0PdpApns[apnIdx]!
              let (dcRc, dcErr, dcPayOpt) ← sitStepErr exynosFmtCh0 sitSetupDataCall (0x0550 + apnIdx.toUInt32) (paySetupDataCall 1 s0Rat pdpT 1 apn) 15000
              if dcRc == 0 then
                match dcPayOpt with
                | some p =>
                  match parseSitDataCallRsp p with
                  | some (c, ip, dns) =>
                    activeSlot := 0; dataCidOut := c; ipBe := ip; dnsBe := dns; dataUp := true
                    reg := regS0; rej := rejS0; rat := ratS0; simSt := simReady
                    logStep ("[CELL] slot0 pdp UP apn=" ++ (if apn == "" then "<empty>" else apn) ++ " cid=" ++ Nat.repr c.toNat)
                  | none =>
                    let st16 := if p.size >= 2 then (readLe16At p 0).toNat else 999
                    let act8 := if p.size >= 4 then (p.get! 3).toNat else 999
                    let pt8  := if p.size >= 5 then (p.get! 4).toNat else 999
                    logStep ("[CELL] slot0 pdp FAIL apn=" ++ (if apn == "" then "<empty>" else apn) ++ " sz=" ++ Nat.repr p.size ++ " st=" ++ Nat.repr st16 ++ " act=" ++ Nat.repr act8 ++ " pt=" ++ Nat.repr pt8)
                | none =>
                  logStep ("[CELL] slot0 pdp none apn=" ++ (if apn == "" then "<empty>" else apn))
              else
                logStep ("[CELL] slot0 pdp rc=" ++ Nat.repr dcRc.toNat ++ " err=" ++ Nat.repr dcErr.toNat ++ " apn=" ++ (if apn == "" then "<empty>" else apn))
  -- 12. Dual-PDN Coexistence: once primary `"h2g2"` (`rmnet0`) is UP, activate secondary `"ims"`
  --     PDN (`cid=18` on `ch 246`, or `cid=2` on `ch 245`, `apnType=2`, IPv6 / IPv4v6) WITHOUT
  --     disrupting `rmnet0`, parse UE IPv6 + DNSv6 + P-CSCF + MTU from the 292 B response, and
  --     start the non-blocking `ModemAims` VoLTE state machine!
  let mut imsUpTag := "standby"
  if dataUp && (← isCpAlive) then
    let dataChSms : UInt8 := if activeSlot == 0 then exynosFmtCh0 else exynosFmtCh1
    ModemSms.onModemAttached dataChSms activeSlot
    if ← volteAutoEnableRef.get then
      let imsCh  : UInt8 := if activeSlot == 0 then exynosFmtCh0 else exynosFmtCh1
      let imsCid : UInt8 := if activeSlot == 0 then 2 else 18
      let imsRat : UInt8 := if rat == 14 || rat == 20 || rat == 21 then rat else 14
      let mut imsOk := false
      for (imsPdpT, tryIdx) in [((3 : UInt8), (0 : UInt32)), (2, 1)] do
        if !imsOk then
          let (iRc, _, iPayOpt) ← sitStepErr imsCh sitSetupDataCall (0x0490 + tryIdx)
            (ModemAims.buildSetupDataCallReq imsCid imsRat imsPdpT 2 "ims" 2) 12000
          if iRc == 0 then
            if let some ipay := iPayOpt then
              if let some imsInfo := ModemAims.parseSitImsDataCallRsp ipay then
                ModemAims.onImsPdnUp imsCh activeSlot imsInfo
                imsOk := true
                imsUpTag := "up(cid=" ++ Nat.repr imsInfo.cid.toNat ++
                  ",pcscf6=" ++ Nat.repr imsInfo.pcscfV6Count ++
                  ",mtu=" ++ Nat.repr imsInfo.mtu.toNat ++ ")"
                logStep ("[CELL] dual-pdn ims UP " ++ imsUpTag)
    else
      ModemAims.queueQuiesceUnusedIms dataChSms activeSlot
  let rmState : RmnetState := {
    up := dataUp, radioOn := true, cid := dataCidOut, slot := activeSlot,
    regState := reg, rat := rat, ipv4Be := ipBe, dnsBe := dnsBe, simStatus := if dataUp then simReady else simSt
  }
  if dataUp then
    lastBringUpErrRef.set ""
  else
    let alive ← isCpAlive
    if !alive then
      lastBringUpErrRef.set "CP DROP (SIT)"
    else if rmState.simStatus != simReady then
      lastBringUpErrRef.set ("SIM " ++ simStatusStr rmState.simStatus)
    else if reg != 1 && reg != 5 then
      lastBringUpErrRef.set ("NO ATTACH REG=" ++ Nat.repr reg.toNat)
    else
      lastBringUpErrRef.set "PDP ACTIVATION FAIL"
  let diag := "rf=" ++ Nat.repr rfRawSz.toNat ++
    " slot=" ++ Nat.repr rmState.slot.toNat ++
    " reg=" ++ Nat.repr reg.toNat ++
    " rat=" ++ Nat.repr rat.toNat ++
    " cid=" ++ Nat.repr dataCidOut.toNat ++
    " pdp=" ++ (if dataUp then "up" else "down") ++
    " ims=" ++ imsUpTag
  return (4, rmState.simStatus, rmState, diag)

private def bringUpKomodoLte (ufsArena : @& Hal.UfsDmaArena) (modemALba0 : UInt64)
    (sb : @& Ext4.SuperInfo) (binIno : UInt64) (dirPath : String) (toc : @& ModemToc)
    (scratchBase : UInt64) (logStep : String → BaseIO Unit)
    : BaseIO (UInt8 × SimStatus × RmnetState × String) := do
  -- 1. Re-arm BAR0 after Stage-2a relink & fast-promote UFS to 2-lane PWM-G1 (~20 ms, skips 5 failing HS resets)
  let _ ← ModemPcie.modemPcie0EnumBars
  Ufs.ensureFastPwm2Lane false ufsArena modemUfsStagePa
  logStep "[CELL] ufs_pwm2lane"
  -- 2. Resolve & gunzip matching carrier RF_CFG from modem_a
  let fdt ← fdtInfoRef.get
  let plat  : UInt32 := if fdt.cdtValid then fdt.cdtPlatform else 6
  let prod  : UInt32 := if fdt.cdtValid then fdt.cdtProduct  else 8
  let sku   : UInt32 := if fdt.cdtValid then fdt.cdtRfSku    else 0
  let rfsub : UInt32 := if fdt.cdtValid then fdt.cdtRfSub    else 0
  let (hwCfg, _, hwSrc) ← match ← resolvedHwCfgRef.get with
    | some v => pure v
    | none => resolveAndCacheHwCfg ufsArena modemALba0 (some dirPath) (some sb)
  let effRfid : UInt32 := if fdt.platRfidValid && fdt.platRfid != 0 then fdt.platRfid else hwCfg.rfid
  let countAsciiDigits := fun (bs : @& ByteArray) => Id.run do
    let mut c : Nat := 0
    for i in [:bs.size] do
      let b := bs.get! i
      if b >= 0x30 && b <= 0x39 then c := c + 1
    return c
  let i1Dig := countAsciiDigits fdt.imei1
  let i2Dig := countAsciiDigits fdt.imei2
  logStep ("[CELL] fdt cdt=" ++ (if fdt.cdtValid then "1" else "0") ++
    " plat=" ++ Nat.repr plat.toNat ++
    " prod=" ++ Nat.repr prod.toNat ++
    " hwinfo=" ++ Nat.repr hwCfg.hwinfo.toNat ++
    " rfid=" ++ Nat.repr effRfid.toNat ++
    " src=" ++ hwSrc ++
    " rfcfg=" ++ hwCfg.rfCfgName ++
    " stg=" ++ Nat.repr fdt.cdtStage.toNat ++
    " maj=" ++ Nat.repr fdt.cdtMajor.toNat ++
    " min=" ++ Nat.repr fdt.cdtMinor.toNat ++
    " var=" ++ Nat.repr fdt.cdtVariant.toNat ++
    " sku=" ++ Nat.repr sku.toNat ++
    " mhw=" ++ Nat.repr fdt.cdtModemHw.toNat ++
    " rfsub=" ++ Nat.repr rfsub.toNat ++
    " mflag=" ++ Console.hex64Str (if fdt.modemFlagValid then fdt.modemFlag.toUInt64 else 0) ++
    " imei_len=" ++ Nat.repr fdt.imei1.size ++ "/" ++ Nat.repr fdt.imei2.size ++
    " imei_dig=" ++ Nat.repr i1Dig ++ "/" ++ Nat.repr i2Dig)
  let mut rfRawSz : UInt32 := 0
  let mut rfRawCrc : UInt32 := 0
  let rfPath := if dirPath == "" then hwCfg.rfCfgName else dirPath ++ "/" ++ hwCfg.rfCfgName
  for cand in [rfPath, rfPath ++ ".gz"] do
    if rfRawSz == 0 then
      match ← Ext4.resolvePathInode false ufsArena 0 modemALba0 cand modemExt4WorkPa with
      | some (_, rfIno) =>
        match ← Ext4.prepareInodeFast false ufsArena 0 modemALba0 sb rfIno modemExt4WorkPa with
        | some rfSz =>
          if rfSz >= 18 && rfSz <= rfCfgGzMax then
            let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 modemALba0 modemExt4WorkPa modemUfsStagePa rfCfgGzPa 0 rfSz
            if got == rfSz then
              let (gErr, gLen, gCrc) ← ModemFs.gunzipMem rfCfgGzPa rfSz rfCfgRawPa rfCfgRawMax
              if gErr == 0 && gLen > 0 then
                rfRawSz := gLen
                rfRawCrc := gCrc
                lastRfRawSzRef.set gLen
        | none => pure ()
      | none => pure ()
  logStep ("[CELL] rfcfg_raw=" ++ Nat.repr rfRawSz.toNat ++ " crc=" ++ Console.hex64Str rfRawCrc.toUInt64)
  -- 3. Mount F2FS efs / modem_userdata / persist for NV_NORM, NV_PROT, REPLAY, and handover cpsha
  let mut efsOpt : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile × ModemFs.F2fsFile) := none
  let mut udataOpt : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile) := none
  let mut cpsig := ByteArray.emptyWithCapacity 0
  match ← Ufs.findGptPartition false ufsArena "efs" with
  | some (efsLba, _) =>
    match ← ModemFs.f2fsMount false ufsArena efsLba with
    | some fs =>
      let nOpt ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "nv_normal.bin"
      let pOpt ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "nv_protected.bin"
      match nOpt, pOpt with
      | some nf, some pf => efsOpt := some (fs, nf, pf)
      | _, _ => pure ()
    | none => pure ()
  | none => pure ()
  match ← Ufs.findGptPartition false ufsArena "modem_userdata" with
  | some (udLba, _) =>
    match ← ModemFs.f2fsMount false ufsArena udLba with
    | some fs =>
      match ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "replay_region.bin" with
      | some rf => udataOpt := some (fs, rf)
      | none => pure ()
    | none => pure ()
  | none => pure ()
  match ← Ufs.findGptPartition false ufsArena "persist" with
  | some (pLba, _) =>
    match ← ModemFs.f2fsMount false ufsArena pLba with
    | some fs =>
      match ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "modem" true with
      | some md =>
        match ← ModemFs.f2fsFindInDir false ufsArena fs md.ino "cpsha" false with
        | some cf =>
          let raw ← ModemFs.f2fsReadBytes false ufsArena fs cf 0 64
          let mut n := raw.size
          while n > 0 && (raw.get! (n - 1) == 10 || raw.get! (n - 1) == 13) do n := n - 1
          cpsig := extractBytes raw 0 n
        | none => pure ()
      | none => pure ()
    | none => pure ()
  | none => pure ()
  if cpsig.size > 0 then
    writeHandoverBlock cpsig
    Hal.dcacheClean modemIpcShmemBase 0x4000
  let (nvNSz, nvPSz) := match efsOpt with | some (_, nf, pf) => (nf.size, pf.size) | none => (0, 0)
  let rplSz := match udataOpt with | some (_, rf) => rf.size | none => 0
  logStep ("[CELL] f2fs cpsig=" ++ Nat.repr cpsig.size ++ " efs=" ++ (if efsOpt.isSome then "1" else "0") ++
    " nvN=" ++ Nat.repr nvNSz.toNat ++ " nvP=" ++ Nat.repr nvPSz.toNat ++ " udata=" ++ Nat.repr rplSz.toNat)
  let (vSha, vRaw, mList) ← readVendorCarrierSha ufsArena
  carrierShaRef.set vSha
  logStep ("[CELL] cc_map=" ++ vRaw ++ " fi_sha=" ++ Nat.repr vSha.size ++ " hits=[" ++ mList ++ "]")
  -- 4. Pre-load modem.bin inode & stream UDL stages [1..10, 15]
  if (← Ext4.prepareInodeFast false ufsArena 0 modemALba0 sb binIno modemExt4WorkPa).isNone then
    lastBringUpErrRef.set "BIN INODE ERR"
    return (3, simEseReady, {}, "udl=no_bin_inode")
  let udlStages : List (UInt32 × UInt32 × UInt32 × UInt32) := [
    (1, 0x0B, 0, 3000), (2, 0x0B, 0, 3000), (3, 0x0F, 0, 12000), (4, 0x0F, 0, 3000),
    (5, 0x0F, 0, 3000), (6, 0x0F, 0, 3000), (7, 0x0B, 2, 3000), (8, 0x0B, 3, 3000),
    (9, 0x0B, 4, 3000), (10, 0x0B, 5, 3000), (15, 0x01, 0, 3000)
  ]
  let tUdl0 ← Hal.timeMs
  for (stId, fl, sk, tmo) in udlStages do
    let tSt0 ← Hal.timeMs
    logStep ("[CELL] udl_st=" ++ Nat.repr stId.toNat)
    if !(← udlRunStage ufsArena modemALba0 toc stId fl sk tmo rfRawSz efsOpt udataOpt scratchBase logStep) then
      lastBringUpErrRef.set ("UDL FAIL ST=" ++ Nat.repr stId.toNat)
      return (3, simEseReady, {}, "udl_fail_st=" ++ Nat.repr stId.toNat)
    let tSt1 ← Hal.timeMs
    if tSt1 - tSt0 >= 1000 then
      logStep ("[CELL] udl_st=" ++ Nat.repr stId.toNat ++ " ms=" ++ Nat.repr (tSt1 - tSt0).toNat)
  let tUdl1 ← Hal.timeMs
  logStep ("[CELL] udl_total_ms=" ++ Nat.repr (tUdl1 - tUdl0).toNat)
  -- 5. Online Handshake (`0x00C1 -> PKTPROC -> 0x00CD -> 0x00C8 -> 0x00C2`) -> fwStage = 4
  logStep "[CELL] online_hs"
  if !(← modemOnlineHandshake 15000) then
    lastBringUpErrRef.set "ONLINE HS TIMEOUT"
    return (3, simEseReady, {}, "online_hs_fail")
  Hal.dcacheCivac (modemIpcShmemBase + 0x00400000) 64
  let sr0Boot ← Hal.rd32LeMem (modemIpcShmemBase + 0x00400000)
  let sr1Boot ← Hal.rd32LeMem (modemIpcShmemBase + 0x00400004)
  let extraBoot ← ipcExtraDiag
  logStep ("[CELL] online_hs_ok sr0=" ++ Console.hex64Str sr0Boot.toUInt64 ++
    " sr1=" ++ Console.hex64Str sr1Boot.toUInt64 ++ " " ++ extraBoot)
  -- 6. Settle 13s for boot carrier-config while continuously draining the 4 KiB FMT_RXQ ring
  resetSitIndState
  logStep "[CELL] settle_13s"
  let tSet0 ← Hal.timeMs
  let mut settleAlive := true
  for _ in [:26] do
    Hal.pumpUsbKeepAlive
    if ← checkUdlVolDownAbort then
      settleAlive := false
      break
    Hal.dcacheCivac modemIpcShmemBase 64
    let mg ← Hal.rd32LeMem modemIpcShmemBase
    let cpA := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
    if mg == 0xDEADDEAD || cpA == 0 then
      settleAlive := false
      break
    let _ ← fmtDrainInd 500 500
    if (← Hal.timeMs) - tSet0 >= 13000 then break
  Hal.dcacheCivac modemIpcShmemBase 64
  let magicAfterSettle ← Hal.rd32LeMem modemIpcShmemBase
  let cpAct := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
  let settleRaw ← dumpRawRxqSafe
  logStep ("[CELL] settle_done ms=" ++ Nat.repr ((← Hal.timeMs) - tSet0).toNat ++
    " cpAct=" ++ (if cpAct != 0 then "1" else "0") ++ " raw=[" ++ settleRaw ++ "]")
  if !settleAlive || magicAfterSettle == 0xDEADDEAD || cpAct == 0 then
    lastBringUpErrRef.set "CP DROP (SETTLE)"
    return (4, simEseReady, {}, "cp_drop_after_settle")
  sitBringUpKomodo logStep rfRawSz false

private def readPersistCpsha (ufsArena : @& Hal.UfsDmaArena) : BaseIO ByteArray := do
  match ← Ufs.findGptPartition false ufsArena "persist" with
  | some (pLba, _) =>
    match ← ModemFs.f2fsMount false ufsArena pLba with
    | some fs =>
      match ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "modem" true with
      | some md =>
        match ← ModemFs.f2fsFindInDir false ufsArena fs md.ino "cpsha" false with
        | some cf =>
          let raw ← ModemFs.f2fsReadBytes false ufsArena fs cf 0 64
          let mut n := raw.size
          while n > 0 && (raw.get! (n - 1) == 10 || raw.get! (n - 1) == 13) do n := n - 1
          return extractBytes raw 0 n
        | none => return ByteArray.emptyWithCapacity 0
      | none => return ByteArray.emptyWithCapacity 0
    | none => return ByteArray.emptyWithCapacity 0
  | none => return ByteArray.emptyWithCapacity 0

private def bringUpModemOnce (isStallion : Bool) (scratchBase : UInt64)
    (logStep : String → BaseIO Unit) : BaseIO (Bool × String) := do
  let lba ← findModemAPartitionLba scratchBase
  let ufsArena := Hal.mintHwUfsDmaArena ()
  logStep ("[CELL] s2mpu_deny plat=" ++ (if isStallion then "stallion" else "komodo"))
  let _ ← ModemPcie.modemS2mpuCage modemDmaBase 0x200000 0
  ModemPcie.powerOffS5400
  let (hwPre, _, hwSrcPre) ← resolveAndCacheHwCfg ufsArena lba
  let cpsigPre ← if lba != 0 then readPersistCpsha ufsArena else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero modemDmaBase 0x1000
  Hal.dcacheClean modemDmaBase 0x1000
  logStep ("[CELL] shmem_init cpsig=" ++ Nat.repr cpsigPre.size ++
    " hwcfg=" ++ hwSrcPre ++ " hwinfo=" ++ Nat.repr hwPre.hwinfo.toNat ++
    " rfid=" ++ Nat.repr hwPre.rfid.toNat ++ " rf=" ++ hwPre.rfCfgName)
  initShmemIpc cpsigPre
  logStep "[CELL] pcie_bringup"
  let pcieW ← ModemPcie.modemPcie0Bringup 1
  let epW ← ModemPcie.modemPcie0ProbeEp
  let vidDid ← ModemPcie.modemPcie0ReadCfg 0
  let simW ← ModemPcie.modemProbeSimDet
  let simSt0 := classifyHardwareSimDet simW none
  logStep ("[CELL] pcie=" ++ Console.hex64Str pcieW ++ " vid=" ++ Console.hex64Str vidDid.toUInt64)
  let epUp := vidDid == 0xA5A5144D || (epW &&& 0xFFFF) == 0x144D || (pcieW &&& 0xFFFF) == 0x144D
  if !epUp then
    lastBringUpErrRef.set "PCIE/MODEM NO LINK"
    let _ ← ModemPcie.modemS2mpuCage modemDmaBase 0x200000 0
    let m0 ← modemRef.get
    modemRef.set { m0 with
      cellEn := false, powered := false, pcieUp := false, s2mpuMode := 1,
      simStatus := simSt0, pcieWord := pcieW, epWord := epW, vidDid := vidDid,
      simDetWord := simW, fwStage := 0 }
    return (false, "MODEM UP: ERR pcie=" ++ Console.hex64Str pcieW ++
      " ep=" ++ Console.hex64Str epW ++
      " vid=" ++ Console.hex64Str vidDid.toUInt64 ++
      " sim=" ++ simStatusStr simSt0 ++ "(" ++ Console.hex64Str simW ++ ")\n")

  logStep "[CELL] smpt_cage"
  let barEnum ← ModemPcie.modemPcie0EnumBars
  populateSmptTables
  let cageW ← ModemPcie.modemS2mpuCageDual modemDmaBase 0x200000 modemSmpt0Pa modemShmemGb3Base 0x3000000 modemSmpt1Pa modemSmptAocPa
  Hal.memzero modemDmaBase 0x10000
  Hal.dcacheCivac modemDmaBase 0x10000
  let shmW ← ModemPcie.modemSetupInboundShmem modemDmaBase modemDmaBase 0x200000
  let brW ← ModemPcie.modemProbeBootrom
  logStep ("[CELL] cage=" ++ Console.hex64Str cageW ++ " bar=" ++ barEnum.diagStr)

  let mut binIno : UInt64 := 0
  let mut binSz  : UInt64 := 0
  let mut toc    : ModemToc := {}
  let mut st1W   : UInt64 := 0
  let mut st2W   : UInt64 := 0
  let mut fwSt   : UInt8 := 1
  let mut simSt  : SimStatus := simSt0
  let mut rmState : RmnetState := { up := false, simStatus := simSt0, cid := 1 }
  let mut lteDiag := ""
  if lba != 0 then
    match ← findModemBinInode ufsArena lba modemExt4WorkPa with
    | some (sb, ino, sz, dirPath) =>
      binIno := ino
      binSz  := sz
      toc ← parseModemTocFromExt4 ufsArena lba sb ino sz modemExt4WorkPa (modemExt4WorkPa + 0x7000)
      if toc.valid && toc.bootSize >= 4 then
        let hasPsp := toc.entries.any (·.name == "PSP")
        let st1Len : UInt32 := if hasPsp && toc.bootSize > modemStage1Bl1Len then modemStage1Bl1Len else toc.bootSize
        let n1 ← stageExt4SliceToDma ufsArena lba sb ino toc.bootOff.toUInt64 st1Len.toUInt64 modemStageBufPa modemExt4WorkPa
        if n1 == st1Len.toUInt64 then
          logStep "[CELL] st1_start"
          st1W ← ModemPcie.modemPcie0BootStage1 modemStageBufPa st1Len
          logStep ("[CELL] st1=" ++ Console.hex64Str st1W)
          let st1Code := st1W >>> 48
          if st1Code == 0x5401 || st1Code == 0x5402 then
            fwSt := 2
            let st2aLen := if hasPsp && toc.bootSize > modemStage1Bl1Len then toc.bootSize - modemStage1Bl1Len else toc.bootSize
            let st2aOff := if hasPsp && toc.bootSize > modemStage1Bl1Len then toc.bootOff.toUInt64 + modemStage1Bl1Len.toUInt64 else toc.bootOff.toUInt64
            let n2 ← stageExt4SliceToDma ufsArena lba sb ino st2aOff st2aLen.toUInt64 modemStageBufPa modemExt4WorkPa
            if n2 == st2aLen.toUInt64 then
              logStep "[CELL] st2_start"
              st2W ← ModemPcie.modemPcie0BootStage2Psp modemStageBufPa (0x80000000 ||| st2aLen)
              let gw ← ModemPcie.getLastRelinkGenWidth
              let pf ← ModemPcie.getLastPhyLockFlags
              logStep ("[CELL] st2=" ++ Console.hex64Str st2W ++
                " relink=gen" ++ Nat.repr (gw >>> 8).toNat ++ "x" ++ Nat.repr (gw &&& 0xFF).toNat ++
                " phy=" ++ Nat.repr pf.toNat)
              if (st2W >>> 48) == 0x5420 then
                fwSt := 3
                let (fw', ss', rm', dg') ← bringUpKomodoLte ufsArena lba sb ino dirPath toc scratchBase logStep
                fwSt := fw'; simSt := ss'; rmState := rm'; lteDiag := dg'
              else
                lastBringUpErrRef.set "STAGE2 PSP FAIL"
            else
              lastBringUpErrRef.set "STAGE2 READ ERR"
          else
            lastBringUpErrRef.set "STAGE1 BL1 FAIL"
        else
          lastBringUpErrRef.set "STAGE1 READ ERR"
      else
        lastBringUpErrRef.set "BAD MODEM TOC"
    | none => lastBringUpErrRef.set "NO MODEM.BIN"
  else
    lastBringUpErrRef.set "NO MODEM_A PART"

  if (← canaryIsHardLocked) || (← hardKillCancelRef.get) then
    lastBringUpErrRef.set "CANARY HARD-LOCK"
    return (false, "MODEM UP: ABORTED (CANARY HARD-LOCK)\n")

  let flt ← Hal.rd32 0x12092000
  Hal.dcacheCivac modemDmaBase 128
  let subSt ← Hal.rd32 (modemDmaBase + ModemPcie.msiRegOffSubStage)
  let errSt ← Hal.rd32 (modemDmaBase + ModemPcie.msiRegOffErrReport)
  let m0 ← modemRef.get
  modemRef.set { m0 with
    cellEn := true, powered := true, pcieUp := true, s2mpuMode := 2, simStatus := simSt,
    pcieWord := pcieW, epWord := epW, vidDid := vidDid, barEnum := barEnum, cageWord := cageW,
    shmemWord := shmW, bootromWord := brW, stage1Word := st1W, stage2Word := st2W,
    simDetWord := simW, modemALba := lba, modemBinIno := binIno, modemBinSz := binSz,
    toc := toc, fwStage := fwSt }
  rmnetRef.set rmState
  let msg := "MODEM UP: OK vid=" ++ Console.hex64Str vidDid.toUInt64 ++
    " pcie=" ++ Console.hex64Str pcieW ++
    " bar=" ++ barEnum.diagStr ++
    " st1=" ++ Console.hex64Str st1W ++
    " st2=" ++ Console.hex64Str st2W ++
    " sub=" ++ Console.hex64Str subSt.toUInt64 ++
    " err=" ++ Console.hex64Str errSt.toUInt64 ++
    " fw=" ++ Nat.repr fwSt.toNat ++
    " sim=" ++ simStatusStr simSt ++
    (if lteDiag != "" then " " ++ lteDiag else "") ++
    " flt=" ++ Console.hex64Str flt.toUInt64 ++ "\n"
  return (rmState.up, msg)
where
  populateSmptTables : BaseIO Unit := do
    for w in [:2048] do
      let w0 := ModemPcie.exportBuildCageSmptWord (modemDmaBase >>> 30) w.toUInt64 modemDmaBase 0x200000
      let w1 := ModemPcie.exportBuildGb3SmptWord w.toUInt64
      Hal.wr32LeMem (modemSmpt0Pa + w.toUInt64 * 4) w0.toUInt32
      Hal.wr32LeMem (modemSmpt1Pa + w.toUInt64 * 4) w1.toUInt32
    Hal.memzero modemSmptAocPa 0x20000
    Hal.wr32LeMem (modemSmptAocPa + 12991 * 4) (ModemPcie.buildModemAocSmptWord 12991)
    Hal.dcacheClean modemSmpt0Pa 8192
    Hal.dcacheClean modemSmpt1Pa 8192
    Hal.dcacheClean modemSmptAocPa 0x20000

def bringUpModem (isQemuVirt : Bool) (scratchBase : UInt64 := 0)
    (logStep : String → BaseIO Unit := fun _ => pure ()) : BaseIO String := do
  if isQemuVirt then
    return "MODEM UP: QEMU skipped\n"
  if ← canaryIsHardLocked then
    lastBringUpErrRef.set "CANARY HARD-LOCK"
    return "MODEM UP: BLOCKED (CANARY HARD-LOCK)\n"
  hardKillCancelRef.set false
  lastBringUpErrRef.set ""
  let isStallion ← isStallionRef.get
  let mPrev ← modemRef.get
  if mPrev.fwStage >= 4 then
    Hal.dcacheCivac modemIpcShmemBase 64
    let magic ← Hal.rd32LeMem modemIpcShmemBase
    let cpAct := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
    if magic == 0x000000AA && cpAct != 0 then
      logStep "[CELL] already_online"
      let (fwSt, simSt, rmState, lteDiag) ← sitBringUpKomodo logStep (← lastRfRawSzRef.get) true true
      if (← canaryIsHardLocked) || (← hardKillCancelRef.get) then
        lastBringUpErrRef.set "CANARY HARD-LOCK"
        return "MODEM UP: ABORTED (CANARY HARD-LOCK)\n"
      modemRef.set { mPrev with simStatus := simSt, fwStage := fwSt }
      rmnetRef.set rmState
      return "MODEM UP: OK already_online fw=" ++ Nat.repr fwSt.toNat ++
        " sim=" ++ simStatusStr simSt ++ " " ++ lteDiag ++ "\n"
  let (up1, msg1) ← bringUpModemOnce isStallion scratchBase logStep
  if (← canaryIsHardLocked) || (← hardKillCancelRef.get) then
    lastBringUpErrRef.set "CANARY HARD-LOCK"
    return "MODEM UP: ABORTED (CANARY HARD-LOCK)\n"
  if !up1 then
    let r1 ← rmnetRef.get
    Hal.dcacheCivac modemIpcShmemBase 64
    let magic1 ← Hal.rd32LeMem modemIpcShmemBase
    let s2h1 ← Hal.probeRd32 0x12092000
    let mut gpa5 := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x7
    let wasCpDropped := (gpa5 &&& 4) == 0
    if magic1 == 0x000000AA && s2h1 == 0 && wasCpDropped then
      ModemPcie.modemWriteBar0 0 0x00010000
      let _ ← ModemPcie.modemReadBar0 0
      for _ in [:20] do
        Hal.delayMs 50
        gpa5 := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x7
        if (gpa5 &&& 4) != 0 then break
      logStep ("[CELL] wake_probe gpa5=" ++ Nat.repr gpa5.toNat)
    if wasCpDropped && magic1 == 0x000000AA && s2h1 == 0 && (gpa5 &&& 4) != 0 && r1.regState != 1 && r1.regState != 5 then
      logStep "[CELL] soft_retry 1/1 after wake_probe"
      Hal.delayMs 500
      let (fwSt, simSt, rmState, lteDiag) ← sitBringUpKomodo logStep (← lastRfRawSzRef.get) true true
      if (← canaryIsHardLocked) || (← hardKillCancelRef.get) then
        lastBringUpErrRef.set "CANARY HARD-LOCK"
        return "MODEM UP: ABORTED (CANARY HARD-LOCK)\n"
      let mCur ← modemRef.get
      modemRef.set { mCur with simStatus := simSt, fwStage := fwSt }
      rmnetRef.set rmState
      return "MODEM UP: OK soft_retry fw=" ++ Nat.repr fwSt.toNat ++
        " sim=" ++ simStatusStr simSt ++ " " ++ lteDiag ++ "\n"
    else if (gpa5 &&& 4) == 0 && r1.regState != 1 && r1.regState != 5 then
      if (← canaryIsHardLocked) || (← hardKillCancelRef.get) then
        lastBringUpErrRef.set "CANARY HARD-LOCK"
        return "MODEM UP: ABORTED (CANARY HARD-LOCK)\n"
      logStep "[CELL] retry 1/1 after cp_drop"
      ModemPcie.powerOffS5400
      Hal.delayMs 2000
      let (_, msg2) ← bringUpModemOnce isStallion scratchBase logStep
      return msg2
  return msg1

def toggleCellular (isQemuVirt : Bool) (scratchBase : UInt64 := 0)
    (logStep : String → BaseIO Unit := fun _ => pure ()) : BaseIO String := do
  let m ← modemRef.get
  if m.cellEn then lockAndPowerOff isQemuVirt
  else bringUpModem isQemuVirt scratchBase logStep

def getUiStatus : BaseIO (Bool × Bool × UInt8) := do
  let m ← modemRef.get
  let r ← rmnetRef.get
  return (m.cellEn, m.pcieUp && r.up, m.s2mpuMode)

/-- Sends `SIT_SET_UNSOL_FILTER (0x0928)` (`0x00` on sleep to suppress signal-strength wake floods,
    `0x1E` on wake) and `SIT_SET_SCREEN_STATE (0x0902)` (`1` on wake, `0` on sleep) on the active
    and secondary Exynos FMT channels (`exynosFmtCh0`/`exynosFmtCh1`) to enable Exynos 5400 DRX
    screen-off power saving. Strictly gated on `fwStage >= 4`, `magic == 0xAA`, and `CP_ACTIVE == 1`;
    non-disruptive to `rmnet0`, bounded 1500 ms per step. -/
def setScreenState (screenOn : Bool) : BaseIO Bool := do
  let m ← modemRef.get
  if m.fwStage < 4 || !m.cellEn || !m.pcieUp then
    return false
  Hal.dcacheCivac modemIpcShmemBase 64
  let magic ← Hal.rd32LeMem modemIpcShmemBase
  if magic != 0x000000AA then
    return false
  let cpAct := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
  if cpAct == 0 then
    return false
  if ← ModemPcie.isAspmL1Enabled then
    ensureCpAwakeForDoorbell
  let r ← rmnetRef.get
  let primCh : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
  let secCh  : UInt8 := if r.slot == 0 then exynosFmtCh1 else exynosFmtCh0
  let scrVal : UInt32 := if screenOn then 1 else 0
  let filVal : UInt32 := if screenOn then 0x1E else 0x00
  let tBase ← screenTokRef.get
  screenTokRef.set (tBase + 4)
  let _ ← sitStep primCh sitSetUnsolFilter tBase (payLe32 filVal) 600
  let _ ← sitStep secCh sitSetUnsolFilter (tBase + 1) (payLe32 filVal) 150
  let (rPrim, _) ← sitStep primCh sitSetScreenState (tBase + 2) (payLe32 scrVal) 600
  let (rSec, _) ← sitStep secCh sitSetScreenState (tBase + 3) (payLe32 scrVal) 150
  let ok := rPrim == 0 || rSec == 0
  if ok then
    screenStateRef.set screenOn
    unsolFilterRef.set filVal
  return ok

def getScreenState : BaseIO Bool :=
  screenStateRef.get

def getUnsolFilter : BaseIO UInt32 :=
  unsolFilterRef.get

/-! ## Cooperative Non-Blocking Async Modem Bring-Up (`ModemBringupJob`)

Splits the ~45s Exynos 5400 cold bring-up (PCIe0, BL1, PSP, RF_CFG, F2FS, 86 MB UDL streaming,
online handshake, 13s carrier-config settle, SIT init, PS attach poll, and PDP activation) into
bounded `<= 15 ms` cooperative ticks so Core 0 touch, USB, OLED, and BCM4390 Wi-Fi keepalive
NEVER freeze during modem bring-up! -/

private def udlTxFrameNonBlock (payLen : UInt32) : BaseIO Bool := do
  let flen := 12 + payLen
  let pad := exynosPad8 flen
  let total := flen + pad
  let qSz := shmemRawTxQSize.toUInt32
  let htPa := modemIpcShmemBase + shmemRawHtOff
  Hal.dcacheCivac modemIpcShmemBase 64
  let txH ← Hal.rd32LeMem htPa
  let txT ← Hal.rd32LeMem (htPa + 4)
  if circSpace qSz txH txT < total then return false
  let st ← ipcSeqRef.get
  let fseq := st.udlFrameSeq + 1
  let cseq := st.udlChSeq + 1
  ipcSeqRef.set { st with udlFrameSeq := fseq, udlChSeq := cseq }
  Hal.wr16LeMem (udlFramePa + 0) 0xABCD
  Hal.wr16LeMem (udlFramePa + 2) fseq
  Hal.wr16LeMem (udlFramePa + 4) 0xC000
  Hal.wr16LeMem (udlFramePa + 6) flen.toUInt16
  Hal.wr8 (udlFramePa + 8) exynosBootCh
  Hal.wr8 (udlFramePa + 9) cseq
  Hal.wr8 (udlFramePa + 10) 0
  Hal.wr8 (udlFramePa + 11) 0
  if pad > 0 then Hal.memzero (udlFramePa + flen.toUInt64) pad.toUInt64
  ringCopyIn (modemIpcShmemBase + shmemRawTxBaseOff) qSz txH udlFramePa total
  Hal.wr32LeMem htPa (circAdvance qSz txH total)
  Hal.dcacheCivac modemIpcShmemBase 64
  return true

private def udlRxU32NonBlock : BaseIO (Option UInt32) := do
  let qSz := shmemRawRxQSize.toUInt32
  let htPa := modemIpcShmemBase + shmemRawHtOff + 8
  let qBase := modemIpcShmemBase + shmemRawRxBaseOff
  Hal.dcacheCivac modemIpcShmemBase 64
  let rxH ← Hal.rd32LeMem htPa
  let rxT ← Hal.rd32LeMem (htPa + 4)
  let usage := circUsage qSz rxH rxT
  if usage < 16 then return none
  ringCopyOut qBase qSz rxT (udlFramePa + 0xF000) 16
  let sync ← Hal.rd16LeMem (udlFramePa + 0xF000)
  let flen := (← Hal.rd16LeMem (udlFramePa + 0xF006)).toUInt32
  if sync != 0xABCD || flen < 16 || flen > 0x1000 then return none
  let total := flen + exynosPad8 flen
  if usage < total then return none
  let resp ← Hal.rd32LeMem (udlFramePa + 0xF00C)
  Hal.wr32LeMem (htPa + 4) (circAdvance qSz rxT total)
  Hal.dcacheCivac modemIpcShmemBase 64
  return some resp

private def drainFmtIndNonBlock : BaseIO Bool := do
  Hal.dcacheCivac modemIpcShmemBase 64
  if (← Hal.rd32LeMem modemIpcShmemBase) != 0x000000AA then return false
  let mut seen4601 := false
  for _ in [:8] do
    match ← readFmtRxSnapshot with
    | .empty | .incomplete | .badHeader => break
    | .frame fch rcm =>
      match ← processFmtSnapshot false fch rcm with
      | .hardKilled => return false
      | .dropped => pure ()
      | .allowed _ _ _ _ _ _ _ s4601 =>
        if s4601 then seen4601 := true
  return seen4601

initialize fmtBusySinceMsRef : IO.Ref UInt64 ← IO.mkRef 0

/-- Non-blocking `FMT` SIT request transmit: returns `0` on TX queued, `2` if ring busy/CP waking,
    `7` if SHMEM magic lost or CP/ring stalled > 2.5s. Zero `delayMs` spinning! -/
private def fmtSendAsync (ch : UInt8) (msgId : UInt16) (token : UInt32) (payload : @& ByteArray) : BaseIO UInt32 := do
  Hal.dcacheCivac modemIpcShmemBase 64
  if (← Hal.rd32LeMem modemIpcShmemBase) != 0x000000AA then
    fmtBusySinceMsRef.set 0
    return 7
  if (((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4) == 0 then
    ensureCpAwakeForDoorbell
    -- Actively assert AP2CP_WAKEUP and ring BAR0 doorbell so Exynos 5400 exits LPM/sleep even when ASPM L1 is off
    ModemPcie.setAp2CpWakeup true
    ModemPcie.modemWriteBar0 0 0x00010000
    let _ ← ModemPcie.modemReadBar0 0
    let now ← Hal.timeMs
    let b0 ← fmtBusySinceMsRef.get
    if b0 == 0 then
      fmtBusySinceMsRef.set now
      return 2
    else if now >= b0 + 4000 then
      fmtBusySinceMsRef.set 0
      return 7
    return 2
  let st ← ipcSeqRef.get
  let fseq := st.fmtFrameSeq + 1
  let cseq := st.fmtChSeq + 1
  let frm := buildExynosSitReq ch fseq cseq msgId token payload
  let flen := frm.size.toUInt32
  let pad := exynosPad8 flen
  let tot := flen + pad
  let qSz := shmemFmtQSize.toUInt32
  let txHtPa := modemIpcShmemBase + shmemFmtHtOff
  let txH ← Hal.rd32LeMem txHtPa
  let txT ← Hal.rd32LeMem (txHtPa + 4)
  if circSpace qSz txH txT < tot then
    let now ← Hal.timeMs
    let b0 ← fmtBusySinceMsRef.get
    if b0 == 0 then
      fmtBusySinceMsRef.set now
      return 2
    else if now >= b0 + 2500 then
      fmtBusySinceMsRef.set 0
      return 7
    return 2
  fmtBusySinceMsRef.set 0
  ipcSeqRef.set { st with fmtFrameSeq := fseq, fmtChSeq := cseq }
  Hal.writeBytes udlFramePa frm 0 flen
  if pad > 0 then Hal.memzero (udlFramePa + flen.toUInt64) pad.toUInt64
  ringCopyIn (modemIpcShmemBase + shmemFmtTxBaseOff) qSz txH udlFramePa tot
  Hal.wr32LeMem txHtPa (circAdvance qSz txH tot)
  Hal.dcacheCivac modemIpcShmemBase 64
  Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x0082
  Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
  ensureCpAwakeForDoorbell
  ModemPcie.modemWriteBar0 0 0x00010000
  let _ ← ModemPcie.modemReadBar0 0
  return 0

/-- Non-blocking `FMT_RXQ` poll for matching `(ch, msgId, token)` response; drains unsolicited IND
    frames via `recordSitInd`. Returns `(0, some pay)` on match, `(6, some pay)` on SIT error,
    `(99, none)` if still pending, `(7, none)` on CP crash/SHMEM drop. -/
private def fmtPollRespOnce (ch : UInt8) (msgId : UInt16) (token : UInt32) : BaseIO (UInt32 × Option ByteArray) := do
  Hal.dcacheCivac modemIpcShmemBase 64
  if (← Hal.rd32LeMem modemIpcShmemBase) != 0x000000AA then return (7, none)
  for _ in [:8] do
    match ← readFmtRxSnapshot with
    | .empty | .incomplete => break
    | .badHeader => return (5, none)
    | .frame fch rcm =>
      match ← processFmtSnapshot false fch rcm with
      | .hardKilled => return (7, none)
      | .dropped => pure ()
      | .allowed ch' rtype rmid rtok rerr rcm' sitPay _ =>
        if rcm'.size >= 12 && ch' == ch && rtype == sitMsgTypeRsp && rmid == msgId && rtok == token then
          return (if rerr == 0 then 0 else 6, some sitPay)
  return (99, none)

private inductive AsyncModemPhase where
  | idle
  | pcieAndS2mpu
  | stage1Bl1
  | stage2Psp
  | ufsRfCfg
  | f2fsMount
  | udlStageInit (stIdx : Nat)
  | udlCtrlSend (stIdx : Nat) (opKind : UInt32) (hasArg : Bool) (argU32 : UInt32) (tmoMs : UInt64)
  | udlCtrlWait (stIdx : Nat) (opKind : UInt32) (expResp : UInt32) (deadlineMs : UInt64)
  | udlDataChunk (stIdx : Nat) (creq cexp mss totalSz off chunkIdx : UInt32) (cacheBase cacheLen : UInt64) (deadlineMs : UInt64) (waitingRx : Bool)
  | onlineHs (hsPhase : UInt8) (t0Ms : UInt64)
  | settle13s (t0Ms : UInt64)
  | sitInit (stepIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (nextStepMs : UInt64)
  | cc4601Wait (t0Ms : UInt64)
  | postCcInit (stepIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (nextStepMs : UInt64)
  | simWake (stepIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (nextStepMs : UInt64)
  | pollAttach (cycIdx : UInt8) (rem : Nat) (sent : Bool) (tok : UInt32) (deadlineMs : UInt64) (nextPollMs : UInt64) (reg rej rat : UInt8)
  | radioCycle (cycIdx : UInt8) (subIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (nextMs : UInt64) (reg rej rat : UInt8)
  | setupPdp (apnIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (reg rej rat : UInt8)
  | setupImsPdn (tryIdx : Nat) (sent : Bool) (deadlineMs : UInt64) (rmUp : RmnetState)
  | done
  | failed
  deriving Inhabited

private structure AsyncBringupCtx where
  phase         : AsyncModemPhase := .idle
  isStallion    : Bool   := false
  scratchBase   : UInt64 := 0
  saveAuto      : Bool   := false
  lba           : UInt64 := 0
  pcieW         : UInt64 := 0
  epW           : UInt64 := 0
  vidDid        : UInt32 := 0
  simW          : UInt64 := 0
  simSt         : SimStatus           := simUnknown
  barEnum       : ModemPcie.EpBarEnum := {}
  cageW         : UInt64              := 0
  shmW          : UInt64 := 0
  brW           : UInt64 := 0
  sb            : Ext4.SuperInfo := {}
  binIno        : UInt64 := 0
  binSz         : UInt64 := 0
  dirPath       : String := ""
  toc           : ModemToc := {}
  st1W          : UInt64 := 0
  st2W          : UInt64 := 0
  fwSt          : UInt8  := 0
  rfRawSz       : UInt32 := 0
  efsOpt        : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile × ModemFs.F2fsFile) := none
  udataOpt      : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile) := none
  udlSrc        : UdlSrc := .none
  udlBoff       : UInt32 := 0
  udlTotalSz    : UInt32 := 0
  udlCrc        : UInt32 := 0
  dataCh        : UInt8  := exynosFmtCh1
  dataCid       : UInt8  := 17
  activeSlot    : UInt8  := 1
  progressTag   : String := ""
  deriving Inhabited

initialize asyncBringupRef : IO.Ref AsyncBringupCtx ← IO.mkRef {}
initialize pendingAsyncDoneRef : IO.Ref (Option (Bool × String)) ← IO.mkRef none

private def asyncUdlStages : Array (UInt32 × UInt32 × UInt32 × UInt32) := #[
  (1, 0x0B, 0, 8000), (2, 0x0B, 0, 5000), (3, 0x0F, 0, 15000), (4, 0x0F, 0, 5000),
  (5, 0x0F, 0, 8000), (6, 0x0F, 0, 5000), (7, 0x0B, 2, 5000), (8, 0x0B, 3, 5000),
  (9, 0x0B, 4, 5000), (10, 0x0B, 5, 5000), (15, 0x01, 0, 5000)
]

def isBringupActive : BaseIO Bool := do
  if (← pendingAsyncDoneRef.get).isSome then return true
  match (← asyncBringupRef.get).phase with
  | .idle | .done | .failed => return false
  | _ => return true

/-- True only during high-rate firmware UDL DMA streaming and online handshake (~8s),
    where 0 ms loop latency maximizes PCIe throughput. False during low-rate SIT/settle/attach
    polling so Core 0 sleeps in WFET and background Beeper push / SIP never starve. -/
def isBringupFastSpin : BaseIO Bool := do
  match (← asyncBringupRef.get).phase with
  | .pcieAndS2mpu | .stage1Bl1 | .stage2Psp | .ufsRfCfg | .f2fsMount
  | .udlStageInit _ | .udlCtrlSend _ _ _ _ _ | .udlCtrlWait _ _ _ _ | .udlDataChunk _ _ _ _ _ _ _ _ _ _ _
  | .onlineHs _ _ => return true
  | _ => return false

def bringupProgressTag : BaseIO String :=
  return (← asyncBringupRef.get).progressTag

def cancelBringupAsync : BaseIO Unit := do
  fmtBusySinceMsRef.set 0
  pendingAsyncDoneRef.set none
  asyncBringupRef.set {}

def shouldSaveAutoAfterAsync : BaseIO Bool :=
  return (← asyncBringupRef.get).saveAuto

private def finalizeAsyncBringup (ctx : AsyncBringupCtx) (rmState : RmnetState) (lteDiag : String) (ok : Bool)
    : BaseIO (Bool × String) := do
  let flt ← Hal.probeRd32 0x12092000
  let m0 ← modemRef.get
  modemRef.set { m0 with
    cellEn := ok || ctx.fwSt >= 3, powered := ok || ctx.fwSt >= 3, pcieUp := ctx.pcieW != 0,
    s2mpuMode := if ok || ctx.fwSt >= 3 then 2 else 1, simStatus := rmState.simStatus,
    pcieWord := ctx.pcieW, epWord := ctx.epW, vidDid := ctx.vidDid, barEnum := ctx.barEnum,
    cageWord := ctx.cageW, shmemWord := ctx.shmW, bootromWord := ctx.brW,
    stage1Word := ctx.st1W, stage2Word := ctx.st2W, simDetWord := ctx.simW,
    modemALba := ctx.lba, modemBinIno := ctx.binIno, modemBinSz := ctx.binSz,
    toc := ctx.toc, fwStage := ctx.fwSt }
  let cur ← rmnetRef.get
  let rmMerged : RmnetState :=
    if rmState.up && cur.up && cur.cid == rmState.cid && cur.ipv4Be == rmState.ipv4Be then
      { rmState with txPkts := cur.txPkts, rxPkts := cur.rxPkts, txSeq := cur.txSeq, rxSeq := cur.rxSeq }
    else rmState
  rmnetRef.set rmMerged
  if !cur.up || cur.ipv4Be != rmMerged.ipv4Be || cur.cid != rmMerged.cid then
    bumpRouteEpoch
  resetPdnRecover
  asyncBringupRef.set { ctx with phase := if rmState.up then .done else .failed, progressTag := "" }
  let msg := "MODEM UP: " ++ (if rmState.up then "OK" else "DONE") ++
    " fw=" ++ Nat.repr ctx.fwSt.toNat ++
    " sim=" ++ simStatusStr rmState.simStatus ++
    (if lteDiag != "" then " " ++ lteDiag else "") ++
    " flt=" ++ Console.hex64Str flt.toUInt64 ++ "\n"
  return (rmState.up, msg)

/-- Starts a non-blocking cooperative modem bring-up job driven by `stepBringupAsync` in the
    Core 0 interactive loop (0 ms freeze on boot, UI tap, or `'c'`!). -/
def startBringupAsync (isQemuVirt : Bool) (scratchBase : UInt64 := 0) (saveAutoOnSuccess : Bool := false) : BaseIO Bool := do
  if isQemuVirt then return false
  if ← canaryIsHardLocked then
    lastBringUpErrRef.set "CANARY HARD-LOCK"
    return false
  if ← isBringupActive then return true
  hardKillCancelRef.set false
  fmtBusySinceMsRef.set 0
  pendingAsyncDoneRef.set none
  lastBringUpErrRef.set ""
  resetPdnRecover
  let isStallion ← isStallionRef.get
  let mPrev ← modemRef.get
  if mPrev.fwStage >= 4 then
    Hal.dcacheCivac modemIpcShmemBase 64
    let magic ← Hal.rd32LeMem modemIpcShmemBase
    let cpAct := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
    if magic == 0x000000AA && cpAct != 0 then
      resetSitIndState true
      let lastRf ← lastRfRawSzRef.get
      asyncBringupRef.set {
        phase := .sitInit 0 false 0 0, isStallion := isStallion, scratchBase := scratchBase,
        saveAuto := saveAutoOnSuccess, fwSt := 4, rfRawSz := lastRf,
        pcieW := mPrev.pcieWord, epW := mPrev.epWord, vidDid := mPrev.vidDid,
        barEnum := mPrev.barEnum, cageW := mPrev.cageWord, shmW := mPrev.shmemWord,
        brW := mPrev.bootromWord, st1W := mPrev.stage1Word, st2W := mPrev.stage2Word,
        lba := mPrev.modemALba, binIno := mPrev.modemBinIno, binSz := mPrev.modemBinSz,
        toc := mPrev.toc, simW := mPrev.simDetWord, simSt := mPrev.simStatus,
        progressTag := "MODEM: SIT INIT"
      }
      return true
  asyncBringupRef.set {
    phase := .pcieAndS2mpu, isStallion := isStallion, scratchBase := scratchBase,
    saveAuto := saveAutoOnSuccess, progressTag := "MODEM: PCIE0"
  }
  return true

private def buildSitInitCmd (stepIdx : Nat) (rtcOpt : Option (UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × UInt8))
    (ccHash : @& ByteArray) : Option (UInt8 × UInt16 × UInt32 × ByteArray × UInt64) :=
  match stepIdx with
  | 0 => match rtcOpt with
    | some (y, m, d, h, mi, s) => some (exynosFmtCh0, sitSetApSystemTime, 0x0401, ByteArray.mk #[y, m, d, h, mi, s], 5000)
    | none => some (exynosFmtCh0, sitSetDevInfo, 0x0402, payDevInfo (), 5000)
  | 1 => match rtcOpt with
    | some (y, m, d, h, mi, s) => some (exynosFmtCh1, sitSetApSystemTime, 0x0411, ByteArray.mk #[y, m, d, h, mi, s], 5000)
    | none => some (exynosFmtCh1, sitSetDevInfo, 0x0412, payDevInfo (), 5000)
  | 2  => some (exynosFmtCh0, sitSetDevInfo,      0x0402, payDevInfo (), 5000)
  | 3  => some (exynosFmtCh1, sitSetDevInfo,      0x0412, payDevInfo (), 5000)
  | 4  => some (exynosFmtCh0, sitSetModemsConfig, 0x0403, ByteArray.mk #[1], 5000)
  | 5  => some (exynosFmtCh0, sitSetUnsolFilter,  0x0404, payLe32 0x1E, 5000)
  | 6  => some (exynosFmtCh1, sitSetUnsolFilter,  0x0413, payLe32 0x1E, 5000)
  | 7  => some (exynosFmtCh0, sitSetScreenState,  0x0405, payLe32 1, 5000)
  | 8  => some (exynosFmtCh1, sitSetScreenState,  0x0414, payLe32 1, 6000)
  | 9  => some (exynosFmtCh0, sitSetPrefData,     0x0406, ByteArray.mk #[1], 5000)
  | 10 => some (exynosFmtCh1, sitSetUiccSub,      0x0415, ByteArray.mk #[1], 6000)
  | 11 => some (exynosFmtCh1, sitSetPsService,    0x0416, ByteArray.mk #[1], 5000)
  | 12 => some (exynosFmtCh1, sitSetMobileData,   0x0417, ByteArray.mk #[1, 1], 5000)
  | 13 => some (exynosFmtCh1, sitOemSetSgcVal,    0x0419, "01".toUTF8, 8000)
  | 14 => some (exynosFmtCh1, sitOemSetCarrierCfg, 0x041A, payCarrierManifestFi ccHash, 8000)
  | _  => none

def isFiOrUnknownPlmn (carrierTag : String) : Bool :=
  let plmn := extractMccMnc carrierTag
  plmn == "" || plmn == "310260" || plmn == "310120"

private def selectCarrierCfgHashForSlot1 : BaseIO (Option ByteArray × String) := do
  let plmn := extractMccMnc (← simCarrier1Ref.get)
  let fiH ← carrierShaRef.get
  let plH ← plusCarrierShaRef.get
  let dfH ← defaultCarrierShaRef.get
  if plmn == "26001" then
    if plH.size == 20 then return (some plH, "plus")
    else if dfH.size == 20 then return (some dfH, "def")
    else return (none, "skip")
  else if plmn != "" && plmn != "310260" && plmn != "310120" then
    if dfH.size == 20 then return (some dfH, "def")
    else return (none, "skip")
  else
    return (some fiH, "fi")

private def buildPostCcCmd (stepIdx : Nat) (s1Apn : String) (volteAuto : Bool := false) : Option (UInt8 × UInt16 × UInt32 × ByteArray × UInt64) :=
  match stepIdx with
  | 0 => some (exynosFmtCh1, sitSetVoiceOperation,              0x040C, ModemAims.buildSetVoiceOperationReq true, 5000)
  | 1 => some (exynosFmtCh1, ModemAims.sitSetPreferredCallCapa, 0x040D, ModemAims.buildSetPreferredCallCapaReq 3, 5000)
  | 2 => some (exynosFmtCh1, sitSetAllowedNtw,                  0x041B, payLe32 0x00000080, 8000)
  | 3 => some (exynosFmtCh1, sitSetDataProfile,                 0x040E, ModemAims.buildSetDataProfileReq s1Apn 0 3 3 0x11, 6000)
  | 4 => some (exynosFmtCh1, sitSetDataProfile,                 0x040F, ModemAims.buildSetDataProfileReq "ims" 2 2 2 0x40, 6000)
  | 5 => some (exynosFmtCh1, sitSetIaApn,                       0x041C, payIaApn 17 1 1 s1Apn, 8000)
  | 6 => some (exynosFmtCh1, sitSetRadioPower,                  0x0418, ByteArray.mk #[2, 0, 0, 0, 0, 0], 20000)
  | 7 => some (exynosFmtCh1, sitSetPsService,                   0x041D, ByteArray.mk #[1], 6000)
  | 8 => if volteAuto then none else some (exynosFmtCh1, ModemAims.sitAimsDelPdnInfo, 0x041E, ModemAims.buildAimsDelPdnInfoReq 1 2 0, 5000)
  | 9 => if volteAuto then none else some (exynosFmtCh1, ModemAims.sitAimsStackStop,  0x041F, ModemAims.buildAimsStackStopReq 1 2, 5000)
  | _ => none

private def buildSimWakeCmd (stepIdx : Nat) : Option (UInt8 × UInt16 × UInt32 × ByteArray × UInt64 × UInt64) :=
  match stepIdx with
  | 0 => some (exynosFmtCh1, sitGetSimStatus,  0x0201, ByteArray.emptyWithCapacity 0, 5000, 200)
  | 1 => some (exynosFmtCh0, sitSetPrefData,   0x021A, ByteArray.mk #[1],             5000, 100)
  | 2 => some (exynosFmtCh1, sitSetUiccSub,    0x0213, ByteArray.mk #[1],             6000, 1200)
  | 3 => some (exynosFmtCh1, sitSetPsService,  0x021B, ByteArray.mk #[1],             5000, 100)
  | 4 => some (exynosFmtCh1, sitSetMobileData, 0x021C, ByteArray.mk #[1, 1],          5000, 100)
  | 5 => some (exynosFmtCh1, sitGetSimStatus,  0x0218, ByteArray.emptyWithCapacity 0, 5000, 200)
  | _ => none

private def buildRadioCycleCmd (cycIdx : UInt8) (subIdx : Nat) (ch cid : UInt8) (slotApn : String) : Option (UInt8 × UInt16 × UInt32 × ByteArray × UInt64) :=
  let tokBase : UInt32 := if cycIdx == 0 then 0x0428 else 0x0440
  let ntwMask : UInt32 := if cycIdx == 0 then 0x00000080 else 0x000403FE
  let pdpT    : UInt8  := if cycIdx == 0 then 1 else 3
  let stackT  : UInt8  := if ch == exynosFmtCh0 then 1 else 2
  match subIdx with
  | 0  => some (ch, ModemAims.sitAimsDelPdnInfo, tokBase + 8,  ModemAims.buildAimsDelPdnInfoReq 1 2 0, 5000)
  | 1  => some (ch, ModemAims.sitAimsStackStop,  tokBase + 9,  ModemAims.buildAimsStackStopReq 1 stackT, 5000)
  | 2  => some (ch, sitSetVoiceOperation,        tokBase + 7,  ModemAims.buildSetVoiceOperationReq false, 5000)
  | 3  => some (ch, sitSetRadioPower,            tokBase + 0,  ByteArray.mk #[1, 0, 0, 0, 0, 0], 15000)
  | 4  => some (ch, sitSetAllowedNtw,            tokBase + 1,  payLe32 ntwMask, 10000)
  | 5  => some (ch, sitSetDataProfile,           tokBase + 5,  ModemAims.buildSetDataProfileReq slotApn 0 3 3 0x11, 8000)
  | 6  => some (ch, sitSetDataProfile,           tokBase + 6,  ModemAims.buildSetDataProfileReq "ims" 2 2 2 0x40, 8000)
  | 7  => some (ch, sitSetIaApn,                 tokBase + 2,  payIaApn cid pdpT pdpT slotApn, 10000)
  | 8  => some (ch, sitSetRadioPower,            tokBase + 3,  ByteArray.mk #[2, 0, 0, 0, 0, 0], 20000)
  | 9  => some (ch, sitSetVoiceOperation,        tokBase + 10, ModemAims.buildSetVoiceOperationReq true, 5000)
  | 10 => some (ch, ModemAims.sitAimsStackStop,  tokBase + 11, ModemAims.buildAimsStackStopReq 1 stackT, 5000)
  | 11 => some (ch, sitSetPsService,             tokBase + 4,  ByteArray.mk #[1], 8000)
  | _  => none

/-- Advances the cooperative async modem bring-up state machine by at most `maxBudgetMs` (default 15 ms).
    Returns `none` while still in progress, or `some (isRmnetUp, summaryMsg)` on completion/failure. -/
def stepBringupAsync (maxBudgetMs : UInt64 := 15) (logStep : String → BaseIO Unit := fun _ => pure ())
    : BaseIO (Option (Bool × String)) := do
  if let some done ← pendingAsyncDoneRef.swap none then
    return some done
  if (← canaryIsHardLocked) || (← hardKillCancelRef.get) then
    let ctx ← asyncBringupRef.get
    match ctx.phase with
    | .idle | .done | .failed => return none
    | _ =>
      cancelBringupAsync
      lastBringUpErrRef.set "CANARY HARD-LOCK"
      return some (false, "MODEM UP: ABORTED (CANARY HARD-LOCK)\n")
  let ctx ← asyncBringupRef.get
  let now ← Hal.timeMs
  let ufsArena := Hal.mintHwUfsDmaArena ()
  match ctx.phase with
  | .idle | .done | .failed => return none
  | .pcieAndS2mpu =>
    let lba ← findModemAPartitionLba ctx.scratchBase
    let _ ← ModemPcie.modemS2mpuCage modemDmaBase 0x200000 0
    ModemPcie.powerOffS5400
    let (hwPre, _, hwSrcPre) ← resolveAndCacheHwCfg ufsArena lba
    let cpsigPre ← if lba != 0 then readPersistCpsha ufsArena else pure (ByteArray.emptyWithCapacity 0)
    Hal.memzero modemDmaBase 0x1000
    Hal.dcacheClean modemDmaBase 0x1000
    logStep ("[CELL] async hwcfg=" ++ hwSrcPre ++ " hwinfo=" ++ Nat.repr hwPre.hwinfo.toNat ++
      " rfid=" ++ Nat.repr hwPre.rfid.toNat ++ " rf=" ++ hwPre.rfCfgName)
    initShmemIpc cpsigPre
    let pcieW ← ModemPcie.modemPcie0Bringup 1
    let epW ← ModemPcie.modemPcie0ProbeEp
    let vidDid ← ModemPcie.modemPcie0ReadCfg 0
    let simW ← ModemPcie.modemProbeSimDet
    let simSt0 := classifyHardwareSimDet simW none
    let epUp := vidDid == 0xA5A5144D || (epW &&& 0xFFFF) == 0x144D || (pcieW &&& 0xFFFF) == 0x144D
    if !epUp then
      lastBringUpErrRef.set "PCIE/MODEM NO LINK"
      let _ ← ModemPcie.modemS2mpuCage modemDmaBase 0x200000 0
      let r ← finalizeAsyncBringup { ctx with lba, pcieW, epW, vidDid, simW, simSt := simSt0, fwSt := 0 }
        { up := false, simStatus := simSt0, cid := 1 } "no_link" false
      return some r
    let barEnum ← ModemPcie.modemPcie0EnumBars
    for w in [:2048] do
      let w0 := ModemPcie.exportBuildCageSmptWord (modemDmaBase >>> 30) w.toUInt64 modemDmaBase 0x200000
      let w1 := ModemPcie.exportBuildGb3SmptWord w.toUInt64
      Hal.wr32LeMem (modemSmpt0Pa + w.toUInt64 * 4) w0.toUInt32
      Hal.wr32LeMem (modemSmpt1Pa + w.toUInt64 * 4) w1.toUInt32
    Hal.dcacheClean modemSmpt0Pa 8192
    Hal.dcacheClean modemSmpt1Pa 8192
    Hal.memzero modemSmptAocPa 0x20000
    Hal.wr32LeMem (modemSmptAocPa + 12991 * 4) (ModemPcie.buildModemAocSmptWord 12991)
    Hal.dcacheClean modemSmptAocPa 0x20000
    let cageW ← ModemPcie.modemS2mpuCageDual modemDmaBase 0x200000 modemSmpt0Pa modemShmemGb3Base 0x3000000 modemSmpt1Pa modemSmptAocPa
    Hal.memzero modemDmaBase 0x10000
    Hal.dcacheCivac modemDmaBase 0x10000
    let shmW ← ModemPcie.modemSetupInboundShmem modemDmaBase modemDmaBase 0x200000
    let brW ← ModemPcie.modemProbeBootrom
    logStep ("[CELL] async pcie=" ++ Console.hex64Str pcieW ++ " vid=" ++ Console.hex64Str vidDid.toUInt64)
    asyncBringupRef.set { ctx with
      phase := .stage1Bl1, lba, pcieW, epW, vidDid, simW, simSt := simSt0,
      barEnum, cageW, shmW, brW, fwSt := 1, progressTag := "MODEM: BL1" }
    return none

  | .stage1Bl1 =>
    if ctx.lba == 0 then
      lastBringUpErrRef.set "NO MODEM_A PART"
      let r ← finalizeAsyncBringup ctx { up := false, simStatus := ctx.simSt, cid := 1 } "no_modem_a" false
      return some r
    match ← findModemBinInode ufsArena ctx.lba modemExt4WorkPa with
    | none =>
      lastBringUpErrRef.set "NO MODEM.BIN"
      let r ← finalizeAsyncBringup ctx { up := false, simStatus := ctx.simSt, cid := 1 } "no_modem_bin" false
      return some r
    | some (sb, ino, sz, dirPath) =>
      let toc ← parseModemTocFromExt4 ufsArena ctx.lba sb ino sz modemExt4WorkPa (modemExt4WorkPa + 0x7000)
      if !toc.valid || toc.bootSize < 4 then
        lastBringUpErrRef.set "BAD MODEM TOC"
        let r ← finalizeAsyncBringup { ctx with sb, binIno := ino, binSz := sz, dirPath, toc }
          { up := false, simStatus := ctx.simSt, cid := 1 } "bad_toc" false
        return some r
      let hasPsp := toc.entries.any (·.name == "PSP")
      let st1Len : UInt32 := if hasPsp && toc.bootSize > modemStage1Bl1Len then modemStage1Bl1Len else toc.bootSize
      let n1 ← stageExt4SliceToDma ufsArena ctx.lba sb ino toc.bootOff.toUInt64 st1Len.toUInt64 modemStageBufPa modemExt4WorkPa
      if n1 != st1Len.toUInt64 then
        lastBringUpErrRef.set "STAGE1 READ ERR"
        let r ← finalizeAsyncBringup { ctx with sb, binIno := ino, binSz := sz, dirPath, toc }
          { up := false, simStatus := ctx.simSt, cid := 1 } "st1_read_err" false
        return some r
      let st1W ← ModemPcie.modemPcie0BootStage1 modemStageBufPa st1Len
      logStep ("[CELL] async st1=" ++ Console.hex64Str st1W)
      let st1Code := st1W >>> 48
      if st1Code != 0x5401 && st1Code != 0x5402 then
        lastBringUpErrRef.set "STAGE1 BL1 FAIL"
        let r ← finalizeAsyncBringup { ctx with sb, binIno := ino, binSz := sz, dirPath, toc, st1W }
          { up := false, simStatus := ctx.simSt, cid := 1 } "st1_fail" false
        return some r
      asyncBringupRef.set { ctx with
        phase := .stage2Psp, sb, binIno := ino, binSz := sz, dirPath, toc, st1W, fwSt := 2,
        progressTag := "MODEM: PSP" }
      return none

  | .stage2Psp =>
    let hasPsp := ctx.toc.entries.any (·.name == "PSP")
    let st2aLen := if hasPsp && ctx.toc.bootSize > modemStage1Bl1Len then ctx.toc.bootSize - modemStage1Bl1Len else ctx.toc.bootSize
    let st2aOff := if hasPsp && ctx.toc.bootSize > modemStage1Bl1Len then ctx.toc.bootOff.toUInt64 + modemStage1Bl1Len.toUInt64 else ctx.toc.bootOff.toUInt64
    let n2 ← stageExt4SliceToDma ufsArena ctx.lba ctx.sb ctx.binIno st2aOff st2aLen.toUInt64 modemStageBufPa modemExt4WorkPa
    if n2 != st2aLen.toUInt64 then
      lastBringUpErrRef.set "STAGE2 READ ERR"
      let r ← finalizeAsyncBringup ctx { up := false, simStatus := ctx.simSt, cid := 1 } "st2_read_err" false
      return some r
    let st2W ← ModemPcie.modemPcie0BootStage2Psp modemStageBufPa (0x80000000 ||| st2aLen)
    logStep ("[CELL] async st2=" ++ Console.hex64Str st2W)
    if (st2W >>> 48) != 0x5420 then
      lastBringUpErrRef.set "STAGE2 PSP FAIL"
      let r ← finalizeAsyncBringup { ctx with st2W } { up := false, simStatus := ctx.simSt, cid := 1 } "st2_fail" false
      return some r
    asyncBringupRef.set { ctx with phase := .ufsRfCfg, st2W, fwSt := 3, progressTag := "MODEM: RFCFG" }
    return none

  | .ufsRfCfg =>
    let _ ← ModemPcie.modemPcie0EnumBars
    Ufs.ensureFastPwm2Lane false ufsArena modemUfsStagePa
    let (hwCfg, _, hwSrc) ← match ← resolvedHwCfgRef.get with
      | some v => pure v
      | none => resolveAndCacheHwCfg ufsArena ctx.lba (some ctx.dirPath) (some ctx.sb)
    let mut rfRawSz : UInt32 := 0
    let rfPath := if ctx.dirPath == "" then hwCfg.rfCfgName else ctx.dirPath ++ "/" ++ hwCfg.rfCfgName
    for cand in [rfPath, rfPath ++ ".gz"] do
      if rfRawSz == 0 then
        match ← Ext4.resolvePathInode false ufsArena 0 ctx.lba cand modemExt4WorkPa with
        | some (_, rfIno) =>
          match ← Ext4.prepareInodeFast false ufsArena 0 ctx.lba ctx.sb rfIno modemExt4WorkPa with
          | some rfSz =>
            if rfSz >= 18 && rfSz <= rfCfgGzMax then
              let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 ctx.lba modemExt4WorkPa modemUfsStagePa rfCfgGzPa 0 rfSz
              if got == rfSz then
                let (gErr, gLen, _) ← ModemFs.gunzipMem rfCfgGzPa rfSz rfCfgRawPa rfCfgRawMax
                if gErr == 0 && gLen > 0 then
                  rfRawSz := gLen
                  lastRfRawSzRef.set gLen
          | none => pure ()
        | none => pure ()
    logStep ("[CELL] async rfcfg src=" ++ hwSrc ++ " hwinfo=" ++ Nat.repr hwCfg.hwinfo.toNat ++
      " rfid=" ++ Nat.repr hwCfg.rfid.toNat ++ " raw=" ++ Nat.repr rfRawSz.toNat)
    asyncBringupRef.set { ctx with phase := .f2fsMount, rfRawSz, progressTag := "MODEM: F2FS" }
    return none

  | .f2fsMount =>
    let mut efsOpt : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile × ModemFs.F2fsFile) := none
    let mut udataOpt : Option (ModemFs.F2fsCtx × ModemFs.F2fsFile) := none
    if let some (efsLba, _) ← Ufs.findGptPartition false ufsArena "efs" then
      if let some fs ← ModemFs.f2fsMount false ufsArena efsLba then
        let nOpt ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "nv_normal.bin"
        let pOpt ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "nv_protected.bin"
        match nOpt, pOpt with
        | some nf, some pf => efsOpt := some (fs, nf, pf)
        | _, _ => pure ()
    if let some (udLba, _) ← Ufs.findGptPartition false ufsArena "modem_userdata" then
      if let some fs ← ModemFs.f2fsMount false ufsArena udLba then
        if let some rf ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "replay_region.bin" then
          udataOpt := some (fs, rf)
    let cpsig ← readPersistCpsha ufsArena
    if cpsig.size > 0 then
      writeHandoverBlock cpsig
      Hal.dcacheClean modemIpcShmemBase 0x4000
    let (vSha, vRaw, mList) ← readVendorCarrierSha ufsArena
    carrierShaRef.set vSha
    logStep ("[CELL] async cc_map=" ++ vRaw ++ " hits=[" ++ mList ++ "]")
    if (← Ext4.prepareInodeFast false ufsArena 0 ctx.lba ctx.sb ctx.binIno modemExt4WorkPa).isNone then
      lastBringUpErrRef.set "BIN INODE ERR"
      let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "udl=no_bin_inode" false
      return some r
    logStep "[CELL] async udl_start"
    asyncBringupRef.set { ctx with phase := .udlStageInit 0, efsOpt, udataOpt, progressTag := "MODEM: UDL 0%" }
    return none

  | .udlStageInit stIdx =>
    if stIdx >= asyncUdlStages.size then
      logStep "[CELL] async online_hs"
      asyncBringupRef.set { ctx with phase := .onlineHs 0 now, progressTag := "MODEM: HS" }
      return none
    let (stageId, flags, srcKind, tmo) := asyncUdlStages[stIdx]!
    let tocIdx : Nat := if stageId == 1 then 0 else if stageId == 0 then 1 else stageId.toNat
    let mut boff : UInt32 := 0
    let mut totalSz : UInt32 := 0
    let mut crc : UInt32 := 0
    if (flags &&& 0x06) != 0 then
      match findTocEntryAt ctx.toc.entries tocIdx with
      | none =>
        lastBringUpErrRef.set ("UDL NO TOC ST=" ++ Nat.repr stageId.toNat)
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "udl_no_toc" false
        return some r
      | some ent =>
        boff := ent.bOff; totalSz := ent.size; crc := ent.crc
        if (flags &&& 0x02) != 0 && totalSz == 0 then
          lastBringUpErrRef.set ("UDL ZERO ST=" ++ Nat.repr stageId.toNat)
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "udl_zero" false
          return some r
    let mut srcLim := totalSz
    let mut src : UdlSrc := .none
    if srcKind == 0 then src := .ext4Preloaded boff.toUInt64
    else if srcKind == 2 && ctx.rfRawSz > 0 then
      let lim := if ctx.rfRawSz <= totalSz then ctx.rfRawSz else totalSz
      srcLim := lim; src := .mem rfCfgRawPa lim
      if ctx.rfRawSz <= totalSz then totalSz := ctx.rfRawSz
    else if srcKind == 3 then
      if let some (fs, nvN, _) := ctx.efsOpt then
        let lim := if nvN.size < srcLim.toUInt64 then nvN.size.toUInt32 else srcLim
        srcLim := lim; src := .f2fs fs nvN lim
    else if srcKind == 4 then
      if let some (fs, _, nvP) := ctx.efsOpt then
        let lim := if nvP.size < srcLim.toUInt64 then nvP.size.toUInt32 else srcLim
        srcLim := lim; src := .f2fs fs nvP lim
    else if srcKind == 5 then
      if let some (fs, rpl) := ctx.udataOpt then
        let lim := if rpl.size < srcLim.toUInt64 then rpl.size.toUInt32 else srcLim
        srcLim := lim; src := .f2fs fs rpl lim
    let ctx' := { ctx with udlSrc := src, udlBoff := boff, udlTotalSz := totalSz, udlCrc := crc }
    if (flags &&& 0x01) != 0 then
      let pair := udlCmdPair 0 stageId 0
      Hal.wr32LeMem (udlFramePa + 12) pair.toUInt32
      if ← udlTxFrameNonBlock 4 then
        asyncBringupRef.set { ctx' with phase := .udlCtrlWait stIdx 0 (pair >>> 32).toUInt32 (now + tmo.toUInt64) }
      else
        asyncBringupRef.set ctx'
      return none
    if (flags &&& 0x02) != 0 then
      let cpair := udlCmdPair 1 stageId 0
      let mss : UInt32 := if (flags &&& 0x20) != 0 then 0x7D00 else 0xC000
      let maxMs : UInt64 := if totalSz >= 0x1000000 then 180000 else 30000
      asyncBringupRef.set { ctx' with
        phase := .udlDataChunk stIdx cpair.toUInt32 (cpair >>> 32).toUInt32 mss totalSz 0 0 0xFFFFFFFFFFFFFFFF 0 (now + maxMs) false }
      return none
    asyncBringupRef.set { ctx' with phase := .udlStageInit (stIdx + 1) }
    return none

  | .udlCtrlSend stIdx opKind hasArg argU32 tmoMs =>
    let (stageId, _, _, _) := asyncUdlStages[stIdx]!
    let pair := udlCmdPair opKind stageId 0
    Hal.wr32LeMem (udlFramePa + 12) pair.toUInt32
    let payLen : UInt32 := if hasArg then 8 else 4
    if hasArg then Hal.wr32LeMem (udlFramePa + 16) argU32
    if ← udlTxFrameNonBlock payLen then
      let tNow ← Hal.timeMs
      asyncBringupRef.set { ctx with phase := .udlCtrlWait stIdx opKind (pair >>> 32).toUInt32 (tNow + tmoMs) }
    return none

  | .udlCtrlWait stIdx opKind expResp deadlineMs =>
    let (stageId, flags, _, tmo) := asyncUdlStages[stIdx]!
    match ← udlRxU32NonBlock with
    | some rx =>
      if rx != expResp then
        lastBringUpErrRef.set ("UDL CTRL FAIL ST=" ++ Nat.repr stageId.toNat)
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } ("udl_ctrl_fail=" ++ Nat.repr stageId.toNat) false
        return some r
      if opKind == 0 then
        if (flags &&& 0x02) != 0 then
          let cpair := udlCmdPair 1 stageId 0
          let mss : UInt32 := if (flags &&& 0x20) != 0 then 0x7D00 else 0xC000
          let maxMs : UInt64 := if ctx.udlTotalSz >= 0x1000000 then 180000 else 30000
          asyncBringupRef.set { ctx with
            phase := .udlDataChunk stIdx cpair.toUInt32 (cpair >>> 32).toUInt32 mss ctx.udlTotalSz 0 0 0xFFFFFFFFFFFFFFFF 0 (now + maxMs) false }
        else
          asyncBringupRef.set { ctx with phase := .udlStageInit (stIdx + 1) }
      else if opKind == 2 then
        if (flags &&& 0x08) != 0 then
          asyncBringupRef.set { ctx with phase := .udlCtrlSend stIdx 3 false 0 tmo.toUInt64 }
        else
          asyncBringupRef.set { ctx with phase := .udlStageInit (stIdx + 1) }
      else
        asyncBringupRef.set { ctx with phase := .udlStageInit (stIdx + 1) }
      return none
    | none =>
      if now >= deadlineMs then
        lastBringUpErrRef.set ("UDL CTRL TMO ST=" ++ Nat.repr stageId.toNat)
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } ("udl_ctrl_tmo=" ++ Nat.repr stageId.toNat) false
        return some r
      return none

  | .udlDataChunk stIdx creq cexp mss totalSz off0 chunkIdx0 cacheBase0 cacheLen0 deadlineMs waitingRx0 =>
    let (stageId, flags, _, tmo) := asyncUdlStages[stIdx]!
    let mut off := off0
    let mut chunkIdx := chunkIdx0
    let mut cacheBase := cacheBase0
    let mut cacheLen := cacheLen0
    let mut waitingRx := waitingRx0
    let mut chunksThisTick : Nat := 0
    while off < totalSz && chunksThisTick < 6 do
      if (← Hal.timeMs) - now >= maxBudgetMs then break
      if waitingRx then
        match ← udlRxU32NonBlock with
        | some rx =>
          if rx != cexp then
            lastBringUpErrRef.set ("UDL RX ERR ST=" ++ Nat.repr stageId.toNat)
            let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "udl_rx_err" false
            return some r
          let rem := totalSz - off
          let chunk := if rem > mss then mss else rem
          off := off + chunk
          chunkIdx := chunkIdx + 1
          waitingRx := false
          chunksThisTick := chunksThisTick + 1
        | none =>
          if (← Hal.timeMs) >= deadlineMs then
            lastBringUpErrRef.set ("UDL RX TMO ST=" ++ Nat.repr stageId.toNat)
            let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "udl_rx_tmo" false
            return some r
          break
      else
        let rem := totalSz - off
        let chunk := if rem > mss then mss else rem
        Hal.wr16LeMem (udlFramePa + 12) creq.toUInt16
        Hal.wr16LeMem (udlFramePa + 14) (chunk + 8).toUInt16
        Hal.wr32LeMem (udlFramePa + 16) totalSz
        Hal.wr32LeMem (udlFramePa + 20) off
        let dstPay := udlFramePa + 24
        match ctx.udlSrc with
        | .ext4Preloaded baseOff =>
          let absOff := baseOff + off.toUInt64
          let needEnd := absOff + chunk.toUInt64
          if absOff < cacheBase || needEnd > cacheBase + cacheLen then
            let alignedOff := absOff &&& (~~~(4095 : UInt64))
            let totFileRem := (baseOff + totalSz.toUInt64) - alignedOff
            let fetchSz := if totFileRem < fwStreamChunkSz then totFileRem else fwStreamChunkSz
            let got ← Ext4.readLoadedInodeSliceFast false ufsArena 0 ctx.lba modemExt4WorkPa modemUfsStagePa fwStreamPa alignedOff fetchSz
            if got < (absOff - alignedOff) + chunk.toUInt64 then
              lastBringUpErrRef.set ("UDL UFS ERR ST=" ++ Nat.repr stageId.toNat)
              let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "udl_ufs_err" false
              return some r
            cacheBase := alignedOff
            cacheLen := got
          Hal.memmove dstPay (fwStreamPa + (absOff - cacheBase)) chunk.toUInt64
        | .mem basePa lim =>
          if off < lim then
            let rdLen := if lim - off < chunk then lim - off else chunk
            Hal.memmove dstPay (basePa + off.toUInt64) rdLen.toUInt64
            if rdLen < chunk then Hal.memzero (dstPay + rdLen.toUInt64) (chunk - rdLen).toUInt64
          else Hal.memzero dstPay chunk.toUInt64
        | .f2fs fs f lim =>
          if off < lim then
            let rdLen := if lim - off < chunk then lim - off else chunk
            let got ← ModemFs.f2fsReadBytesToPhys false ufsArena fs f off.toUInt64 dstPay rdLen.toUInt64
            if got < chunk.toUInt64 then Hal.memzero (dstPay + got) (chunk.toUInt64 - got)
          else Hal.memzero dstPay chunk.toUInt64
        | .none => Hal.memzero dstPay chunk.toUInt64
        if !(← udlTxFrameNonBlock (12 + chunk)) then break
        waitingRx := true
    if off >= totalSz then
      if (flags &&& 0x04) != 0 then
        let crcTmo := if tmo < 15000 then (15000 : UInt64) else tmo.toUInt64
        asyncBringupRef.set { ctx with phase := .udlCtrlSend stIdx 2 true ctx.udlCrc crcTmo }
      else if (flags &&& 0x08) != 0 then
        asyncBringupRef.set { ctx with phase := .udlCtrlSend stIdx 3 false 0 tmo.toUInt64 }
      else
        asyncBringupRef.set { ctx with phase := .udlStageInit (stIdx + 1) }
    else
      let pct := if totalSz > 0 then ((off.toUInt64 * 100) / totalSz.toUInt64).toNat else 0
      let tag := if stageId == 3 then "MODEM: UDL " ++ Nat.repr pct ++ "%" else ctx.progressTag
      asyncBringupRef.set { ctx with
        phase := .udlDataChunk stIdx creq cexp mss totalSz off chunkIdx cacheBase cacheLen deadlineMs waitingRx,
        progressTag := tag }
    return none

  | .onlineHs hsPhase t0Ms =>
    let frq ← Hal.cntfrq
    Hal.dcacheCivac modemIpcShmemBase 0x1000
    let magic ← Hal.rd32LeMem modemIpcShmemBase
    let cp2apMsg ← Hal.rd32LeMem (modemIpcShmemBase + 0x0804)
    if magic == 0xDEADDEAD || now >= t0Ms + 15000 then
      lastBringUpErrRef.set "ONLINE HS TIMEOUT"
      let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "online_hs_fail" false
      return some r
    if hsPhase == 0 then
      if cp2apMsg == 0x00C1 then
        initPktprocDl
        initPktprocUl false
        Hal.wr32LeMem (modemIpcShmemBase + 0x00A0) 0x00000003
        Hal.wr32LeMem (modemIpcShmemBase + 0x00A8) 0
        Hal.wr32LeMem (modemIpcShmemBase + 0x0824) (← kerneltimeWord frq)
        Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x00CD
        Hal.dcacheClean modemIpcShmemBase 0x1000
        ModemPcie.modemWriteBar0 0 0x00010000
        let _ ← ModemPcie.modemReadBar0 0
        asyncBringupRef.set { ctx with phase := .onlineHs 1 now }
      else if cp2apMsg == 0x00C8 then
        asyncBringupRef.set { ctx with phase := .onlineHs 1 t0Ms }
      return none
    else if hsPhase == 1 then
      if cp2apMsg == 0x00C8 then
        initPktprocUl true
        for off in [0, 4, 8, 12, 16, 20, 24, 28, 32, 36] do
          Hal.wr32LeMem (modemIpcShmemBase + off.toUInt64) 0
        let st ← ipcSeqRef.get
        ipcSeqRef.set { st with udlFrameSeq := 0, udlChSeq := 0, fmtFrameSeq := 0, fmtChSeq := 0 }
        Hal.dcacheClean modemIpcShmemBase 0x1000
        Hal.wr32LeMem (modemIpcShmemBase + 0x0000) 0x000000AA
        Hal.wr32LeMem (modemIpcShmemBase + 0x0004) 1
        Hal.wr32LeMem (modemIpcShmemBase + shmemAp2CpUnitedStatusOff) ap2cpUnitedStatusDefault
        Hal.wr32LeMem (modemIpcShmemBase + 0x0824) (← kerneltimeWord frq)
        Hal.wr32LeMem (modemIpcShmemBase + 0x0800) 0x00C2
        Hal.dcacheClean modemIpcShmemBase 0x1000
        ModemPcie.modemWriteBar0 0 0x00010000
        let _ ← ModemPcie.modemReadBar0 0
        asyncBringupRef.set { ctx with phase := .onlineHs 2 now }
      return none
    else
      let gpa5 := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x7
      if ((gpa5 &&& 0x4) != 0 && now >= t0Ms + 200) || now >= t0Ms + 1000 then
        if magic != 0x000000AA then
          lastBringUpErrRef.set "ONLINE HS MAGIC ERR"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "online_hs_magic" false
          return some r
        pcieArmWatermark false
        resetSitIndState
        logStep "[CELL] async settle_13s"
        asyncBringupRef.set { ctx with phase := .settle13s now, fwSt := 4, progressTag := "MODEM: SETTLE" }
      return none

  | .settle13s t0Ms =>
    Hal.dcacheCivac modemIpcShmemBase 64
    let mg ← Hal.rd32LeMem modemIpcShmemBase
    let cpA := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
    if mg == 0xDEADDEAD || cpA == 0 then
      lastBringUpErrRef.set "CP DROP (SETTLE)"
      let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_settle" false
      return some r
    let _ ← drainFmtIndNonBlock
    if now - t0Ms >= 13000 then
      logStep "[CELL] async sit_init"
      asyncBringupRef.set { ctx with phase := .sitInit 0 false 0 0, progressTag := "MODEM: SIT" }
    return none

  | .sitInit stepIdx sent deadlineMs nextStepMs =>
    if now < nextStepMs then
      let _ ← drainFmtIndNonBlock
      return none
    let rtcOpt ← if stepIdx <= 1 then readLiveRtcYmdHms else pure none
    if stepIdx == 0 && !sent && rtcOpt.isNone then
      asyncBringupRef.set { ctx with phase := .sitInit 2 false 0 now }
      return none
    let (ccHashOpt, ccSrc) ← if stepIdx == 14 then selectCarrierCfgHashForSlot1 else pure (some (ByteArray.emptyWithCapacity 0), "")
    if stepIdx == 14 && !sent && ccHashOpt.isNone then
      logStep ("[CELL] async sit14 cc=skip car1=" ++ (← simCarrier1Ref.get))
      asyncBringupRef.set { ctx with phase := .cc4601Wait now, progressTag := "MODEM: CC4601" }
      return none
    let ccHash := ccHashOpt.getD (ByteArray.emptyWithCapacity 0)
    match buildSitInitCmd stepIdx rtcOpt ccHash with
    | none =>
      asyncBringupRef.set { ctx with phase := .cc4601Wait now, progressTag := "MODEM: CC4601" }
      return none
    | some (ch, mid, tok, pay, tmoMs) =>
      if !sent then
        if stepIdx == 14 then
          cc4601OkRef.set false
          logStep ("[CELL] async sit14 cc=" ++ ccSrc ++ " sha=" ++ Nat.repr ccHash.size ++ " car1=" ++ (← simCarrier1Ref.get))
        let rc ← fmtSendAsync ch mid tok pay
        if rc == 0 then
          asyncBringupRef.set { ctx with phase := .sitInit stepIdx true (now + tmoMs) 0 }
        else if rc == 7 then
          logCpDropDiag logStep ("sit_tx_" ++ Nat.repr stepIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (SIT)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_sit" false
          return some r
        return none
      else
        let (rc, _) ← fmtPollRespOnce ch mid tok
        if rc == 7 then
          logCpDropDiag logStep ("sit_rx_" ++ Nat.repr stepIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (SIT)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_sit" false
          return some r
        if rc != 99 || now >= deadlineMs then
          let pauseMs : UInt64 := if stepIdx == 10 then 350 else 80
          asyncBringupRef.set { ctx with phase := .sitInit (stepIdx + 1) false 0 (now + pauseMs) }
        return none

  | .cc4601Wait t0Ms =>
    let _ ← drainFmtIndNonBlock
    let cpA := ((← ModemPcie.modemProbeSimDet) >>> 8) &&& 0x4
    if (← cc4601OkRef.get) || cpA == 0 || now >= t0Ms + 8000 then
      let c1 ← simCarrier1Ref.get
      let c0 ← simCarrier0Ref.get
      let s1Apn ← effectivePrimaryApnForSlot 1
      logStep ("[CELL] async cc_done ok=" ++ (if ← cc4601OkRef.get then "1" else "0") ++
        " m4601=" ++ Nat.repr (← seen4601MaskRef.get).toNat ++
        " cpA=" ++ (if cpA != 0 then "1" else "0") ++
        " car1=" ++ (if c1 == "" then "none" else c1) ++
        " car0=" ++ (if c0 == "" then "none" else c0) ++
        " apn1=" ++ s1Apn ++ " vop=1")
      asyncBringupRef.set { ctx with phase := .postCcInit 0 false 0 (now + 200), progressTag := "MODEM: RADIO ON" }
    return none

  | .postCcInit stepIdx sent deadlineMs nextStepMs =>
    if now < nextStepMs then
      let _ ← drainFmtIndNonBlock
      return none
    let s1Apn ← effectivePrimaryApnForSlot 1
    let vAuto ← volteAutoEnableRef.get
    match buildPostCcCmd stepIdx s1Apn vAuto with
    | none =>
      let c1 ← simCarrier1Ref.get
      let realCar := c1 != "" && !(c1.startsWith "999")
      if realCar || (← seen4601MaskRef.get) != 0 then
        logStep ("[CELL] async poll_attach (cc_ready) car1=" ++ (if c1 == "" then "none" else c1) ++ " apn1=" ++ s1Apn)
        asyncBringupRef.set { ctx with phase := .pollAttach 0 12 false 0x0420 0 (now + 200) 0 0 0, progressTag := "MODEM: ATTACH" }
      else
        logStep "[CELL] async sim_wake"
        asyncBringupRef.set { ctx with phase := .simWake 0 false 0 (now + 200), progressTag := "MODEM: ESIM" }
      return none
    | some (ch, mid, tok, pay, tmoMs) =>
      if !sent then
        let rc ← fmtSendAsync ch mid tok pay
        if rc == 0 then
          asyncBringupRef.set { ctx with phase := .postCcInit stepIdx true (now + tmoMs) 0 }
        else if rc == 7 then
          logCpDropDiag logStep ("radio_tx_" ++ Nat.repr stepIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (RADIO)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_radio" false
          return some r
        return none
      else
        let (rc, _) ← fmtPollRespOnce ch mid tok
        if rc == 7 then
          logCpDropDiag logStep ("radio_rx_" ++ Nat.repr stepIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (RADIO)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_radio" false
          return some r
        if rc != 99 || now >= deadlineMs then
          let pauseMs : UInt64 := if stepIdx == 6 then 1500 else if stepIdx == 7 then 600 else 100
          asyncBringupRef.set { ctx with phase := .postCcInit (stepIdx + 1) false 0 (now + pauseMs) }
        return none

  | .simWake stepIdx sent deadlineMs nextStepMs =>
    if now < nextStepMs then
      let _ ← drainFmtIndNonBlock
      return none
    match buildSimWakeCmd stepIdx with
    | none =>
      logStep "[CELL] async poll_attach (after_sim_wake)"
      asyncBringupRef.set { ctx with phase := .pollAttach 0 12 false 0x0420 0 (now + 200) 0 0 0, progressTag := "MODEM: ATTACH" }
      return none
    | some (ch, mid, tok, pay, tmoMs, postPauseMs) =>
      if !sent then
        let rc ← fmtSendAsync ch mid tok pay
        if rc == 0 then
          asyncBringupRef.set { ctx with phase := .simWake stepIdx true (now + tmoMs) 0 }
        else if rc == 7 then
          logCpDropDiag logStep ("sim_tx_" ++ Nat.repr stepIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (SIM)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_sim" false
          return some r
        return none
      else
        let (rc, payOpt) ← fmtPollRespOnce ch mid tok
        if rc == 7 then
          logCpDropDiag logStep ("sim_rx_" ++ Nat.repr stepIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (SIM)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_sim" false
          return some r
        if rc == 99 && now < deadlineMs then return none
        let c1 ← simCarrier1Ref.get
        let realCar := c1 != "" && !(c1.startsWith "999")
        let s1St : SimStatus :=
          if rc == 0 then
            match payOpt with | some p => parseSitSimStatusRsp p | none => simUnknown
          else simUnknown
        if stepIdx == 0 && (s1St == simReady || realCar) then
          logStep ("[CELL] async sim1=ready car1=" ++ (if c1 == "" then "none" else c1))
          asyncBringupRef.set { ctx with phase := .pollAttach 0 12 false 0x0420 0 (now + 200) 0 0 0, progressTag := "MODEM: ATTACH" }
        else
          if stepIdx == 5 then
            logStep ("[CELL] async sim1=" ++ simStatusStr s1St ++ " car1=" ++ (if c1 == "" then "none" else c1))
          asyncBringupRef.set { ctx with phase := .simWake (stepIdx + 1) false 0 (now + postPauseMs) }
        return none

  | .pollAttach cycIdx rem sent tok deadlineMs nextPollMs reg rej rat =>
    if rem == 0 then
      if reg == 1 || reg == 5 then
        asyncBringupRef.set { ctx with phase := .setupPdp 0 false 0 reg rej rat, progressTag := "MODEM: PDP" }
        return none
      else if cycIdx < 2 then
        let tag := if cycIdx == 0 then "MODEM: REATTACH" else "MODEM: REATTACH2"
        logStep ("[CELL] async radio_cycle=" ++ Nat.repr cycIdx.toNat ++ " reg=" ++ Nat.repr reg.toNat)
        asyncBringupRef.set { ctx with phase := .radioCycle cycIdx 0 false 0 now reg rej rat, progressTag := tag }
        return none
      else
        let rmFail : RmnetState := { up := false, radioOn := true, cid := ctx.dataCid, slot := ctx.activeSlot, regState := reg, rat := rat, simStatus := simReady }
        lastBringUpErrRef.set ("NO ATTACH REG=" ++ Nat.repr reg.toNat)
        let r ← finalizeAsyncBringup ctx rmFail ("no_attach_reg=" ++ Nat.repr reg.toNat) false
        return some r
    if !sent then
      if now < nextPollMs then
        let _ ← drainFmtIndNonBlock
        return none
      let rc ← fmtSendAsync ctx.dataCh sitGetPsRegState tok (ByteArray.emptyWithCapacity 0)
      if rc == 0 then
        asyncBringupRef.set { ctx with phase := .pollAttach cycIdx rem true tok (now + 4000) 0 reg rej rat }
      else if rc == 7 then
        logCpDropDiag logStep ("poll_tx_c" ++ Nat.repr cycIdx.toNat) rc
        lastBringUpErrRef.set "CP DROP (POLL)"
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_poll" false
        return some r
      return none
    else
      let (rc, payOpt) ← fmtPollRespOnce ctx.dataCh sitGetPsRegState tok
      if rc == 7 then
        logCpDropDiag logStep ("poll_rx_c" ++ Nat.repr cycIdx.toNat) rc
        lastBringUpErrRef.set "CP DROP (POLL)"
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_poll" false
        return some r
      if rc == 99 && now < deadlineMs then return none
      let mut rg := reg; let mut rj := rej; let mut rt := rat
      if rc == 0 then
        if let some p := payOpt then
          if let some (g, j, t) := parsePsRegPay p then
            rg := g; rj := j; rt := t
      if rg != reg || rt != rat || rem == 12 || rem == 6 || rem == 1 then
        logStep ("[CELL] async poll cyc=" ++ Nat.repr cycIdx.toNat ++ " rem=" ++ Nat.repr rem ++
          " reg=" ++ Nat.repr rg.toNat ++ " rej=" ++ Nat.repr rj.toNat ++ " rat=" ++ Nat.repr rt.toNat)
      if rg == 1 || rg == 5 then
        logStep ("[CELL] async attached reg=" ++ Nat.repr rg.toNat ++ " rat=" ++ Nat.repr rt.toNat)
        asyncBringupRef.set { ctx with phase := .setupPdp 0 false 0 rg rj rt, progressTag := "MODEM: PDP" }
      else if rg == 20 && cycIdx < 2 && rem <= 8 then
        -- 3GPP Voice-Centric EMM detach (`reg=20`): immediately switch to data-centric (`0x091A=0`) and cycle radio
        let tag := if cycIdx == 0 then "MODEM: REATTACH" else "MODEM: REATTACH2"
        logStep ("[CELL] async radio_cycle=" ++ Nat.repr cycIdx.toNat ++ " reg=20(voice_centric)")
        flushIndLog logStep "reg20"
        asyncBringupRef.set { ctx with phase := .radioCycle cycIdx 0 false 0 now rg rj rt, progressTag := tag }
      else
        asyncBringupRef.set { ctx with phase := .pollAttach cycIdx (rem - 1) false (tok + 1) 0 (now + 1000) rg rj rt }
      return none

  | .radioCycle cycIdx subIdx sent deadlineMs nextMs reg rej rat =>
    if now < nextMs then
      let _ ← drainFmtIndNonBlock
      return none
    let slotApn ← effectivePrimaryApnForSlot ctx.activeSlot
    match buildRadioCycleCmd cycIdx subIdx ctx.dataCh ctx.dataCid slotApn with
    | none =>
      let nextTok : UInt32 := if cycIdx == 0 then 0x0430 else 0x0450
      let nextTag : String := if cycIdx == 0 then "MODEM: ATTACH2" else "MODEM: ATTACH3"
      logStep ("[CELL] async radio_cycle=" ++ Nat.repr cycIdx.toNat ++ " done apn=" ++ slotApn ++ " vop=1")
      asyncBringupRef.set { ctx with phase := .pollAttach (cycIdx + 1) 15 false nextTok 0 now reg rej rat, progressTag := nextTag }
      return none
    | some (ch, mid, tok, pay, tmoMs) =>
      if !sent then
        let rc ← fmtSendAsync ch mid tok pay
        if rc == 0 then
          asyncBringupRef.set { ctx with phase := .radioCycle cycIdx subIdx true (now + tmoMs) 0 reg rej rat }
        else if rc == 7 then
          logCpDropDiag logStep ("cyc" ++ Nat.repr cycIdx.toNat ++ "_tx_" ++ Nat.repr subIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (CYC)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_cyc" false
          return some r
        return none
      else
        let (rc, _) ← fmtPollRespOnce ch mid tok
        if rc == 7 then
          logCpDropDiag logStep ("cyc" ++ Nat.repr cycIdx.toNat ++ "_rx_" ++ Nat.repr subIdx ++ "_m" ++ hex16Str mid) rc
          lastBringUpErrRef.set "CP DROP (CYC)"
          let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := 1 } "cp_drop_cyc" false
          return some r
        if rc != 99 || now >= deadlineMs then
          let pauseMs : UInt64 := if subIdx == 3 || subIdx == 8 then 1200 else 150
          asyncBringupRef.set { ctx with phase := .radioCycle cycIdx (subIdx + 1) false 0 (now + pauseMs) reg rej rat }
        return none

  | .setupPdp apnIdx sent deadlineMs reg rej rat =>
    let apnList ← effectivePdpApnsForSlot ctx.activeSlot
    if apnIdx >= apnList.size then
      let rmFail : RmnetState := { up := false, radioOn := true, cid := ctx.dataCid, slot := ctx.activeSlot, regState := reg, rat := rat, simStatus := simReady }
      lastBringUpErrRef.set (if reg != 1 && reg != 5 then "NO ATTACH REG=" ++ Nat.repr reg.toNat else "PDP ACTIVATION FAIL")
      let r ← finalizeAsyncBringup ctx rmFail ("reg=" ++ Nat.repr reg.toNat ++ " pdp=down") false
      return some r
    let (apn, pdpT) := apnList[apnIdx]!
    let callRat : UInt8 := if rat == 14 || rat == 20 || rat == 21 then rat else 14
    let tok : UInt32 := 0x0480 + apnIdx.toUInt32
    if !sent then
      let rc ← fmtSendAsync ctx.dataCh sitSetupDataCall tok (paySetupDataCall ctx.dataCid callRat pdpT 1 apn)
      if rc == 0 then
        asyncBringupRef.set { ctx with phase := .setupPdp apnIdx true (now + 12000) reg rej rat }
      else if rc == 7 then
        logCpDropDiag logStep ("pdp_tx_" ++ Nat.repr apnIdx) rc
        lastBringUpErrRef.set "CP DROP (PDP)"
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := ctx.dataCid } "cp_drop_pdp" false
        return some r
      return none
    else
      let (rc, payOpt) ← fmtPollRespOnce ctx.dataCh sitSetupDataCall tok
      if rc == 7 then
        logCpDropDiag logStep ("pdp_rx_" ++ Nat.repr apnIdx) rc
        lastBringUpErrRef.set "CP DROP (PDP)"
        let r ← finalizeAsyncBringup ctx { up := false, simStatus := simEseReady, cid := ctx.dataCid } "cp_drop_pdp" false
        return some r
      if rc == 99 && now < deadlineMs then return none
      if rc == 0 then
        if let some p := payOpt then
          if let some (cidOut, ipBe, dnsBe) := parseSitDataCallRsp p then
            let rmUp : RmnetState := {
              up := true, radioOn := true, cid := cidOut, slot := ctx.activeSlot,
              regState := reg, rat := rat, ipv4Be := ipBe, dnsBe := dnsBe, simStatus := simReady
            }
            lastBringUpErrRef.set ""
            logStep ("[CELL] async pdp UP apn=" ++ (if apn == "" then "<empty>" else apn) ++ " pt=" ++ Nat.repr pdpT.toNat ++ " cid=" ++ Nat.repr cidOut.toNat)
            -- Publish `rmnet0` immediately so cellular IPv4 data works while secondary `"ims"` activates
            let m0 ← modemRef.get
            modemRef.set { m0 with
              cellEn := true, powered := true, pcieUp := true, s2mpuMode := 2,
              simStatus := simReady, fwStage := ctx.fwSt }
            rmnetRef.set rmUp
            bumpRouteEpoch
            ModemSms.onModemAttached ctx.dataCh ctx.activeSlot
            if ← volteAutoEnableRef.get then
              asyncBringupRef.set { ctx with phase := .setupImsPdn 0 false 0 rmUp, progressTag := "MODEM: IMS PDN" }
              return none
            else
              ModemAims.queueQuiesceUnusedIms ctx.dataCh ctx.activeSlot
              let r ← finalizeAsyncBringup ctx rmUp ("slot=" ++ Nat.repr ctx.activeSlot.toNat ++ " reg=" ++ Nat.repr rmUp.regState.toNat ++ " pdp=up sms=ready ims=standby") true
              return some r
          else
            let st16 := if p.size >= 2 then (readLe16At p 0).toNat else 999
            let act8 := if p.size >= 4 then (p.get! 3).toNat else 999
            let pt8  := if p.size >= 5 then (p.get! 4).toNat else 999
            logStep ("[CELL] async pdp FAIL apn=" ++ (if apn == "" then "<empty>" else apn) ++ " pt=" ++ Nat.repr pdpT.toNat ++ " st=" ++ Nat.repr st16 ++ " act=" ++ Nat.repr act8 ++ " rpt=" ++ Nat.repr pt8)
      else
        logStep ("[CELL] async pdp rc=" ++ Nat.repr rc.toNat ++ " apn=" ++ (if apn == "" then "<empty>" else apn) ++ " pt=" ++ Nat.repr pdpT.toNat)
      asyncBringupRef.set { ctx with phase := .setupPdp (apnIdx + 1) false 0 reg rej rat }
      return none

  | .setupImsPdn tryIdx sent deadlineMs rmUp =>
    -- Dual-PDN secondary `"ims"` activation (`cid=18` on slot 1, `cid=2` on slot 0).
    -- Never disrupts already-active `"h2g2"` (`rmnet0`) even if carrier rejects IMS PDN!
    if tryIdx >= 2 then
      let r ← finalizeAsyncBringup ctx rmUp ("slot=" ++ Nat.repr ctx.activeSlot.toNat ++ " reg=" ++ Nat.repr rmUp.regState.toNat ++ " pdp=up ims=down") true
      return some r
    let imsCid : UInt8 := if ctx.activeSlot == 0 then 2 else 18
    let imsRat : UInt8 := if rmUp.rat == 14 || rmUp.rat == 20 || rmUp.rat == 21 then rmUp.rat else 14
    -- Live-verified on komodo (`aims_aoc_spec.md` §3.1/§9.1): `pdpType=3` (IPv4v6) + `pcscfReqType=2` first
    let imsPdpT : UInt8 := if tryIdx == 0 then 3 else 2
    let tok : UInt32 := 0x0490 + tryIdx.toUInt32
    if !sent then
      let rc ← fmtSendAsync ctx.dataCh sitSetupDataCall tok (ModemAims.buildSetupDataCallReq imsCid imsRat imsPdpT 2 "ims" 2)
      if rc == 0 then
        asyncBringupRef.set { ctx with phase := .setupImsPdn tryIdx true (now + 10000) rmUp }
      else if rc == 7 then
        let r ← finalizeAsyncBringup ctx rmUp ("slot=" ++ Nat.repr ctx.activeSlot.toNat ++ " pdp=up ims=cp_drop") true
        return some r
      return none
    else
      let (rc, payOpt) ← fmtPollRespOnce ctx.dataCh sitSetupDataCall tok
      if rc == 7 then
        let r ← finalizeAsyncBringup ctx rmUp ("slot=" ++ Nat.repr ctx.activeSlot.toNat ++ " pdp=up ims=cp_drop") true
        return some r
      if rc == 99 && now < deadlineMs then return none
      if rc == 0 then
        if let some p := payOpt then
          if let some imsInfo := ModemAims.parseSitImsDataCallRsp p then
            ModemAims.onImsPdnUp ctx.dataCh ctx.activeSlot imsInfo
            let imsTag := "ims=up(cid=" ++ Nat.repr imsInfo.cid.toNat ++
              ",pcscf6=" ++ Nat.repr imsInfo.pcscfV6Count ++
              ",mtu=" ++ Nat.repr imsInfo.mtu.toNat ++ ")"
            logStep ("[CELL] async dual-pdn " ++ imsTag)
            let r ← finalizeAsyncBringup ctx rmUp ("slot=" ++ Nat.repr ctx.activeSlot.toNat ++ " reg=" ++ Nat.repr rmUp.regState.toNat ++ " pdp=up " ++ imsTag) true
            return some r
      asyncBringupRef.set { ctx with phase := .setupImsPdn (tryIdx + 1) false 0 rmUp }
      return none

/-- Advances an active UDL firmware upload slice during synchronous network waits so heavy
    boot-time HTTPS syncs (e.g. MailVault/Winnow) never starve Exynos 5400 UDL handshakes. -/
def pumpUdlSliceFromNetWait : BaseIO Unit := do
  match (← asyncBringupRef.get).phase with
  | .udlStageInit _ | .udlCtrlSend _ _ _ _ _ | .udlCtrlWait _ _ _ _ | .udlDataChunk _ _ _ _ _ _ _ _ _ _ _ =>
    if let some r ← stepBringupAsync 4 (fun _ => pure ()) then
      pendingAsyncDoneRef.set (some r)
  | _ => return ()

/-- Non-blocking cooperative `rmnet0` default-PDN auto-recovery state machine.
    Invoked from `pollCanaryAndVolte` when `0x0604` reports our active `cid` (`17`/`1`) dropped,
    `0x0D05 cpReason=5` triggers a 3GPP Voice-Centric `reg=20` EMM detach, or stale-SGs / dead-downlink
    auto-heal arms `forceRadioCycle == true`. Never blocks the UI loop. -/
private def stepPdnRecoverOnce (now : UInt64) : BaseIO Unit := do
  let st ← pdnRecoverRef.get
  match st.phase with
  | .idle => return ()
  | .waitDelay untilMs =>
    if now >= untilMs then
      pdnRecoverRef.set { st with phase := .checkReg false 0 }
  | .checkReg sent deadlineMs =>
    let r ← rmnetRef.get
    if st.forceRadioCycle then
      -- Stale SGs / CGNAT / dead downlink: skip `.checkReg` (`reg == 1 && r.up`) early-exit
      -- and proceed directly through `.setVoiceOff` -> `.radioLpm` -> ... -> `.setupPdp`.
      if r.up then
        rmnetRef.set { r with up := false }
        bumpRouteEpoch
      pdnRecoverRef.set { st with phase := .setVoiceOff false 0, forceRadioCycle := false }
    else
      let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
      let tok := st.nextTok
      if !sent then
        let rc ← fmtSendAsync ch sitGetPsRegState tok (ByteArray.emptyWithCapacity 0)
        if rc == 0 then
          pdnRecoverRef.set { st with phase := .checkReg true (now + 3000) }
        else if rc == 7 then
          pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
      else
        let (rc, payOpt) ← fmtPollRespOnce ch sitGetPsRegState tok
        if rc == 99 && now < deadlineMs then return ()
        let (reg, rat) := match payOpt with
          | some p => match parsePsRegPay p with | some (rg, _, rt) => (rg, rt) | none => (0, 14)
          | none => (0, 14)
        if rc == 0 && (reg == 1 || reg == 5) then
          if r.up then
            -- Both PS reg and rmnet0 are healthy; nothing to recover
            pdnRecoverRef.set { st with phase := .idle, nextTok := tok + 1 }
          else
            pdnRecoverRef.set { st with phase := .setupPdp 0 false 0 rat, nextTok := tok + 1 }
        else
          -- Detached (`reg=20` / `reg=0`): switch to data-centric and cycle radio cleanly
          if r.up then
            rmnetRef.set { r with up := false, regState := reg }
            bumpRouteEpoch
          pdnRecoverRef.set { st with phase := .setVoiceOff false 0, nextTok := tok + 1 }
  | .setVoiceOff sent deadlineMs =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let tok := st.nextTok
    if !sent then
      let rc ← fmtSendAsync ch sitSetVoiceOperation tok (ModemAims.buildSetVoiceOperationReq false)
      if rc == 0 then
        pdnRecoverRef.set { st with phase := .setVoiceOff true (now + 3000) }
      else if rc == 7 then
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
    else
      let (rc, _) ← fmtPollRespOnce ch sitSetVoiceOperation tok
      if rc == 99 && now < deadlineMs then return ()
      pdnRecoverRef.set { st with phase := .radioLpm false 0, nextTok := tok + 1 }
  | .radioLpm sent deadlineMs =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let tok := st.nextTok
    if !sent then
      let rc ← fmtSendAsync ch sitSetRadioPower tok (ByteArray.mk #[1, 0, 0, 0, 0, 0])
      if rc == 0 then
        pdnRecoverRef.set { st with phase := .radioLpm true (now + 6000) }
      else if rc == 7 then
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
    else
      let (rc, _) ← fmtPollRespOnce ch sitSetRadioPower tok
      if rc == 99 && now < deadlineMs then return ()
      pdnRecoverRef.set { st with phase := .radioPause (now + 1200), nextTok := tok + 1 }
  | .radioPause untilMs =>
    if now >= untilMs then
      pdnRecoverRef.set { st with phase := .preAttachCfg 0 false 0 }
  | .preAttachCfg idx sent deadlineMs =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let apn ← effectivePrimaryApnForSlot r.slot
    let cid : UInt8 := if r.cid != 0 then r.cid else (if r.slot == 0 then 1 else 17)
    let tok := st.nextTok
    let cfgOpt : Option (UInt8 × UInt16 × ByteArray × UInt64) :=
      match idx with
      | 0 => some (ch, sitSetAllowedNtw, payLe32 0x00000080, 6000)
      | 1 => some (ch, sitSetDataProfile, ModemAims.buildSetDataProfileReq apn 0 3 3 0x11, 5000)
      | 2 => some (ch, sitSetIaApn, payIaApn cid 1 1 apn, 6000)
      | 3 => some (exynosFmtCh0, sitSetPrefData, ByteArray.mk #[r.slot], 4000)
      | 4 => some (ch, sitSetMobileData, ByteArray.mk #[1, 1], 4000)
      | _ => none
    match cfgOpt with
    | none =>
      pdnRecoverRef.set { st with phase := .radioOn false 0 }
    | some (cCh, cMid, cPay, cTmo) =>
      if !sent then
        let rc ← fmtSendAsync cCh cMid tok cPay
        if rc == 0 then
          pdnRecoverRef.set { st with phase := .preAttachCfg idx true (now + cTmo) }
        else if rc == 7 then
          pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
      else
        let (rc, _) ← fmtPollRespOnce cCh cMid tok
        if rc == 99 && now < deadlineMs then return ()
        pdnRecoverRef.set { st with phase := .preAttachCfg (idx + 1) false 0, nextTok := tok + 1 }
  | .radioOn sent deadlineMs =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let tok := st.nextTok
    if !sent then
      let rc ← fmtSendAsync ch sitSetRadioPower tok (ByteArray.mk #[2, 0, 0, 0, 0, 0])
      if rc == 0 then
        pdnRecoverRef.set { st with phase := .radioOn true (now + 10000) }
      else if rc == 7 then
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
    else
      let (rc, _) ← fmtPollRespOnce ch sitSetRadioPower tok
      if rc == 99 && now < deadlineMs then return ()
      pdnRecoverRef.set { st with phase := .postRadioCfg 0 false 0, nextTok := tok + 1 }
  | .postRadioCfg idx sent deadlineMs =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let stackT : UInt8 := if ch == exynosFmtCh0 then 1 else 2
    let vAuto ← volteAutoEnableRef.get
    let tok := st.nextTok
    let cfgOpt : Option (UInt16 × ByteArray × UInt64) :=
      match idx with
      | 0 => some (sitSetVoiceOperation, ModemAims.buildSetVoiceOperationReq true, 5000)
      | 1 => if vAuto then none else some (ModemAims.sitAimsStackStop, ModemAims.buildAimsStackStopReq 1 stackT, 5000)
      | _ => none
    match cfgOpt with
    | none =>
      pdnRecoverRef.set { st with phase := .setPsOn false 0 }
    | some (cMid, cPay, cTmo) =>
      if !sent then
        let rc ← fmtSendAsync ch cMid tok cPay
        if rc == 0 then
          pdnRecoverRef.set { st with phase := .postRadioCfg idx true (now + cTmo) }
        else if rc == 7 then
          pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
      else
        let (rc, _) ← fmtPollRespOnce ch cMid tok
        if rc == 99 && now < deadlineMs then return ()
        pdnRecoverRef.set { st with phase := .postRadioCfg (idx + 1) false 0, nextTok := tok + 1 }
  | .setPsOn sent deadlineMs =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let tok := st.nextTok
    if !sent then
      let rc ← fmtSendAsync ch sitSetPsService tok (ByteArray.mk #[1])
      if rc == 0 then
        pdnRecoverRef.set { st with phase := .setPsOn true (now + 4000) }
      else if rc == 7 then
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
    else
      let (rc, _) ← fmtPollRespOnce ch sitSetPsService tok
      if rc == 99 && now < deadlineMs then return ()
      pdnRecoverRef.set { st with phase := .waitAttach 30 false 0 (now + 1000), nextTok := tok + 1 }
  | .waitAttach pollsLeft sent deadlineMs nextPollMs =>
    if pollsLeft == 0 then
      let m ← modemRef.get
      let r ← rmnetRef.get
      if m.cellEn && !r.up && st.retries < 5 then
        pdnRecoverRef.set { st with phase := .waitDelay (now + 15000), retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
      else
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
      return ()
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let tok := st.nextTok
    if !sent then
      if now < nextPollMs then return ()
      let rc ← fmtSendAsync ch sitGetPsRegState tok (ByteArray.emptyWithCapacity 0)
      if rc == 0 then
        pdnRecoverRef.set { st with phase := .waitAttach pollsLeft true (now + 2500) nextPollMs }
      else if rc == 7 then
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
    else
      let (rc, payOpt) ← fmtPollRespOnce ch sitGetPsRegState tok
      if rc == 99 && now < deadlineMs then return ()
      let (reg, rat) := match payOpt with
        | some p => match parsePsRegPay p with | some (rg, _, rt) => (rg, rt) | none => (0, 14)
        | none => (0, 14)
      if rc == 0 && (reg == 1 || reg == 5) then
        if !(← volteAutoEnableRef.get) then
          ModemAims.queueQuiesceUnusedIms ch r.slot
        pdnRecoverRef.set { st with phase := .setupPdp 0 false 0 rat, nextTok := tok + 1 }
      else
        pdnRecoverRef.set { st with phase := .waitAttach (pollsLeft - 1) false 0 (now + 1000), nextTok := tok + 1 }
  | .setupPdp tryIdx sent deadlineMs rat =>
    let r ← rmnetRef.get
    let ch : UInt8 := if r.slot == 0 then exynosFmtCh0 else exynosFmtCh1
    let apnList ← effectivePdpApnsForSlot r.slot
    let fallbackApn ← effectivePrimaryApnForSlot r.slot
    let maxTries : Nat := if apnList.size == 0 then 2 else min apnList.size 4
    let (apn, pdpT) :=
      if tryIdx < apnList.size then apnList[tryIdx]!
      else (fallbackApn, if tryIdx == 0 then (1 : UInt8) else 3)
    let cid : UInt8 := if r.cid != 0 then r.cid else (if r.slot == 0 then 1 else 17)
    let callRat : UInt8 := if rat == 14 || rat == 20 || rat == 21 then rat else 14
    let tok := st.nextTok
    if !sent then
      let rc ← fmtSendAsync ch sitSetupDataCall tok (paySetupDataCall cid callRat pdpT 1 apn)
      if rc == 0 then
        pdnRecoverRef.set { st with phase := .setupPdp tryIdx true (now + 8000) rat }
      else if rc == 7 then
        pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, forceRadioCycle := false }
    else
      let (rc, payOpt) ← fmtPollRespOnce ch sitSetupDataCall tok
      if rc == 99 && now < deadlineMs then return ()
      if rc == 0 then
        if let some p := payOpt then
          if let some (cidOut, ipBe, dnsBe) := parseSitDataCallRsp p then
            rmnetRef.set { r with up := true, cid := cidOut, regState := 1, rat := callRat, ipv4Be := ipBe, dnsBe := dnsBe }
            bumpRouteEpoch
            deadDlWatchRef.set {}
            ModemSms.onModemAttached ch r.slot
            pdnRecoverRef.set {
              st with
              phase := .idle,
              retries := 0,
              recoveredCnt := st.recoveredCnt + 1,
              lastAttemptMs := now,
              nextTok := tok + 1,
              forceRadioCycle := false,
              rxBaselineAtHeal := r.rxPkts,
              awaitingRxReset := st.awaitingRxReset
            }
            return ()
      if tryIdx + 1 < maxTries then
        pdnRecoverRef.set { st with phase := .setupPdp (tryIdx + 1) false 0 rat, nextTok := tok + 1 }
      else
        let m ← modemRef.get
        if m.cellEn && !r.up && st.retries < 5 then
          pdnRecoverRef.set { st with phase := .waitDelay (now + 15000), retries := st.retries + 1, lastAttemptMs := now, nextTok := tok + 1, forceRadioCycle := false }
        else
          pdnRecoverRef.set { st with phase := .idle, retries := st.retries + 1, lastAttemptMs := now, nextTok := tok + 1, forceRadioCycle := false }

/-! ## Exynos 5400 SIT UICC Logical-Channel APDU Transceiver (`0x020D` / `0x020F` / `0x020E`) -/

initialize logicalApduTokRef : IO.Ref UInt32 ← IO.mkRef 0x020D0001

private def nextLogicalApduTok : BaseIO UInt32 := do
  let t ← logicalApduTokRef.get
  logicalApduTokRef.set (t + 1)
  return t

/-- Builds `0x020D SIT_OPEN_LOGICAL_CHANNEL` payload (`[aidLen:u8] ++ aid_padded_16B` = 17 B). -/
def buildSitOpenLogicalChannelReq (aid : @& ByteArray) : Option ByteArray :=
  if aid.size == 0 || aid.size > 16 then none
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity 17
    out := out.push aid.size.toUInt8
    for h : i in [:aid.size] do
      out := out.push aid[i]
    while out.size < 17 do
      out := out.push 0
    return some out

/-- Parses `0x020D SIT_OPEN_LOGICAL_CHANNEL` response (`<u32_le sessionId>` when `rsp.size >= 6`). -/
def parseSitOpenLogicalChannelRsp (rsp : @& ByteArray) : Option UInt32 :=
  if rsp.size < 6 then none
  else
    let sid := readLe32At rsp 0
    if sid == 0 || sid > 19 then none
    else some sid

/-- Builds `0x020E SIT_CLOSE_LOGICAL_CHANNEL` payload (`<u32_le sessionId>` = 4 B). -/
def buildSitCloseLogicalChannelReq (sid : UInt32) : ByteArray :=
  payLe32 sid

/-- Encodes ISO 7816-4 basic (`1..3`) or extended (`4..19`) logical channel into `baseCla`
    (`0x00 -> 0x01..0x03 / 0x40..0x4F`, `0x80 -> 0x81..0x83 / 0xC0..0xCF`; idempotent). -/
def applyLogicalChannelCla (baseCla : UInt8) (sid : UInt32) : UInt8 :=
  let hi := baseCla &&& 0x80
  if sid < 4 then
    (hi ||| (baseCla &&& 0x1C)) ||| (sid.toUInt8 &&& 0x03)
  else
    (hi ||| 0x40 ||| (baseCla &&& 0x20)) ||| ((sid - 4).toUInt8 &&& 0x0F)

/-- Parses an ISO 7816-4 short APDU (Cases 1, 2S, 3S, 4S) into `(cla, ins, p1, p2, p3, data)`. -/
def parseIso7816ShortApdu (apdu : @& ByteArray) : Option (UInt8 × UInt8 × UInt8 × UInt8 × UInt32 × ByteArray) :=
  if apdu.size < 4 then none
  else
    let cla := apdu.get! 0
    let ins := apdu.get! 1
    let p1  := apdu.get! 2
    let p2  := apdu.get! 3
    if apdu.size == 4 then
      some (cla, ins, p1, p2, 0, ByteArray.emptyWithCapacity 0)
    else if apdu.size == 5 then
      some (cla, ins, p1, p2, (apdu.get! 4).toUInt32, ByteArray.emptyWithCapacity 0)
    else
      let lc := (apdu.get! 4).toNat
      if lc > 0 && (apdu.size == 5 + lc || apdu.size == 6 + lc) then
        some (cla, ins, p1, p2, lc.toUInt32, extractBytes apdu 5 (5 + lc))
      else
        none

/-- Builds `0x020F SIT_TRANSMIT_APDU_LOGICAL` payload:
    `<u32_le sid, u32_le cla, u32_le ins, u32_le p1, u32_le p2, u32_le p3, u16_le dataLen> ++ data`. -/
def buildSitTransmitApduLogicalReq (sid : UInt32) (cla ins p1 p2 : UInt8) (p3 : UInt32) (data : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (26 + data.size)
  out := pushLe32Modem out sid
  out := pushLe32Modem out cla.toUInt32
  out := pushLe32Modem out ins.toUInt32
  out := pushLe32Modem out p1.toUInt32
  out := pushLe32Modem out p2.toUInt32
  out := pushLe32Modem out p3
  out := pushLe16Modem out data.size.toUInt16
  for h : i in [:data.size] do
    out := out.push data[i]
  return out

/-- Parses `0x020F SIT_TRANSMIT_APDU_LOGICAL` response (`[sw1:u8, sw2:u8, len:u16_le, data...]`). -/
def parseSitTransmitApduLogicalRsp (rsp : @& ByteArray) : Option (UInt8 × UInt8 × ByteArray) :=
  if rsp.size < 4 then none
  else
    let sw1 := rsp.get! 0
    let sw2 := rsp.get! 1
    let ln  := (readLe16At rsp 2).toNat
    if 4 + ln > rsp.size then none
    else some (sw1, sw2, extractBytes rsp 4 (4 + ln))

/-- Bounded SIT logical-channel transaction over `fmtSendAsync`/`fmtPollRespOnce` (keeps USB alive,
    runs `ModemCanary` single-copy demux on interleaved frames, and never touches UI button state). -/
private def sitLogicalTransact (ch : UInt8) (msgId : UInt16) (payload : @& ByteArray) (timeoutMs : UInt32)
    : BaseIO (UInt32 × Option ByteArray) := do
  let effTmo : UInt64 := (if timeoutMs == 0 then 4000 else if timeoutMs > 10000 then 10000 else timeoutMs).toUInt64
  let tok ← nextLogicalApduTok
  let t0 ← Hal.timeMs
  let deadline := t0 + effTmo
  let mut sent := false
  while !sent do
    let rc ← fmtSendAsync ch msgId tok payload
    if rc == 0 then
      sent := true
    else if rc == 2 then
      if (← Hal.timeMs) >= deadline then return (4, none)
      Hal.pumpUsbKeepAlive
      Hal.delayMs 2
    else
      return (rc, none)
  while (← Hal.timeMs) <= deadline do
    let (rc, payOpt) ← fmtPollRespOnce ch msgId tok
    if rc != 99 then
      return (rc, payOpt)
    Hal.pumpUsbKeepAlive
    Hal.delayMs 2
  return (1, none)

/-- Opens a UICC logical channel to `aid` (`0x020D`), transmits `apdus` sequentially (`0x020F`,
    automatically chaining `SW1 == 0x61` `GET RESPONSE` `0xC0` and `SW1 == 0x6C` Le retries),
    and ALWAYS closes the logical channel (`0x020E`) before returning on every exit path.
    Gated on `!(← isBringupActive) && !(← isPdnRecoverActive)` and active caged SHMEM (`0xAA`). -/
def transceiveLogicalApdu (slot : UInt8) (aid : ByteArray) (apdus : List ByteArray) (timeoutMs : UInt32 := 4000)
    : BaseIO (Option (List (UInt8 × UInt8 × ByteArray))) := do
  if slot > 1 then return none
  let some openReq := buildSitOpenLogicalChannelReq aid | return none
  if (← canaryIsHardLocked) || (← isBringupActive) || (← isPdnRecoverActive) then return none
  let m ← modemRef.get
  if !m.cellEn || !m.pcieUp || m.fwStage < 4 then return none
  Hal.dcacheCivac modemIpcShmemBase 64
  if (← Hal.rd32LeMem modemIpcShmemBase) != 0x000000AA then return none
  let ch : UInt8 := if slot == 0 then exynosFmtCh0 else exynosFmtCh1
  let effTmo : UInt32 := if timeoutMs == 0 then 4000 else if timeoutMs > 10000 then 10000 else timeoutMs
  let (openRc, openPay?) ← sitLogicalTransact ch sitOpenLogicalChannel openReq effTmo
  if openRc != 0 then return none
  let some openPay := openPay? | return none
  let some sid := parseSitOpenLogicalChannelRsp openPay | return none
  -- Channel `sid` is now open: NO early `return` allowed before `sitCloseLogicalChannel` (`0x020E`)!
  let mut failed := false
  let mut results : List (UInt8 × UInt8 × ByteArray) := []
  for rawApdu in apdus do
    if !failed then
      match parseIso7816ShortApdu rawApdu with
      | none =>
        failed := true
      | some (baseCla, ins, p1, p2, p3, data) =>
        let cla := applyLogicalChannelCla baseCla sid
        let req0 := buildSitTransmitApduLogicalReq sid cla ins p1 p2 p3 data
        let (rc0, rsp0?) ← sitLogicalTransact ch sitTransmitApduLogical req0 effTmo
        match (if rc0 == 0 then rsp0?.bind parseSitTransmitApduLogicalRsp else none) with
        | none =>
          failed := true
        | some (sw1Init, sw2Init, chunkInit) =>
          let mut curSw1 := sw1Init
          let mut curSw2 := sw2Init
          let mut accData := chunkInit
          if data.size == 0 && curSw1 == 0x6C then
            let req6c := buildSitTransmitApduLogicalReq sid cla ins p1 p2 curSw2.toUInt32 data
            let (rc6c, rsp6c?) ← sitLogicalTransact ch sitTransmitApduLogical req6c effTmo
            match (if rc6c == 0 then rsp6c?.bind parseSitTransmitApduLogicalRsp else none) with
            | none => failed := true
            | some (s1, s2, c2) =>
              curSw1 := s1; curSw2 := s2; accData := c2
          let getRespCla := applyLogicalChannelCla 0x00 sid
          let mut chainSteps : Nat := 0
          while !failed && curSw1 == 0x61 do
            if chainSteps >= 32 || accData.size > 16384 then
              failed := true
            else
              let grReq := buildSitTransmitApduLogicalReq sid getRespCla 0xC0 0x00 0x00 curSw2.toUInt32 (ByteArray.emptyWithCapacity 0)
              let (grRc, grRsp?) ← sitLogicalTransact ch sitTransmitApduLogical grReq effTmo
              match (if grRc == 0 then grRsp?.bind parseSitTransmitApduLogicalRsp else none) with
              | none =>
                failed := true
              | some (gs1, gs2, gChunk) =>
                curSw1 := gs1
                curSw2 := gs2
                accData := accData ++ gChunk
                chainSteps := chainSteps + 1
          if !failed then
            results := (curSw1, curSw2, accData) :: results
  let _ ← sitLogicalTransact ch sitCloseLogicalChannel (buildSitCloseLogicalChannelReq sid) effTmo
  if failed then
    return none
  return some results.reverse

/-- Non-blocking unified tick for `Core.lean`'s main interactive loop:
    1) Polls hardware `S2MPU_HSI1` fault syndrome + `SHMEM_IPC` canary watermark -> immediate
       `<1 ms` `hardKillNow` on violation.
    2) Drains pending `FMT_RXQ` frames through single-copy `ModemCanary` + `ModemAims` demux
       (including `0x0604` `DATA_CALL_LIST_CHANGED` `rmnet0` stall protection).
    3) Steps `ModemAims` + `ModemSms` + dead-downlink / stale-SGs auto-heal + non-blocking `rmnet0`
       PDN recovery and transmits queued outbound SIT requests.
    Returns `(hardKilledNow, audioShouldBeActive)`. -/
def pollCanaryAndVolte (isQemuVirt : Bool) : BaseIO (Bool × Bool) := do
  let m ← modemRef.get
  let modemCaged := m.cellEn && m.pcieUp && m.s2mpuMode == 2
  if ← canaryPollHardwareTripwire isQemuVirt modemCaged then
    hardKillNow isQemuVirt
    return (true, false)
  if ← canaryIsHardLocked then
    if m.cellEn || m.powered || m.pcieUp then
      hardKillNow isQemuVirt
    return (false, false)
  let now ← Hal.timeMs
  if !isQemuVirt && m.cellEn && m.pcieUp && m.fwStage >= 4 && !(← isBringupActive) then
    Hal.dcacheCivac modemIpcShmemBase 64
    if (← Hal.rd32LeMem modemIpcShmemBase) == 0x000000AA then
      let recoverActive := match (← pdnRecoverRef.get).phase with
        | .idle | .waitDelay _ => false
        | _ => true
      if recoverActive then
        stepPdnRecoverOnce now
      else
        for _ in [:8] do
          match ← readFmtRxSnapshot with
          | .empty | .incomplete | .badHeader => break
          | .frame fch rcm =>
            match ← processFmtSnapshot isQemuVirt fch rcm with
            | .hardKilled => return (true, false)
            | _ => pure ()
        stepPdnRecoverOnce now
      ModemAims.stepTick now
      ModemSms.stepTick now
      if ← ModemSms.takeHealRequest then
        armPdnRecover 200 true
      let prNow ← pdnRecoverRef.get
      let rNow ← rmnetRef.get
      let recoverBusy := match prNow.phase with | .idle => false | _ => true
      if m.cellEn && rNow.up && !recoverBusy then
        if prNow.awaitingRxReset && rNow.rxPkts > prNow.rxBaselineAtHeal then
          pdnRecoverRef.set { prNow with forceCycleStreak := 0, lastForceCycleMs := 0, awaitingRxReset := false }
        let (wNext, deadDl) := stepDeadDlWatchPure (← deadDlWatchRef.get) now rNow.txPkts rNow.rxPkts
        deadDlWatchRef.set wNext
        if deadDl then
          armPdnRecover 200 true
      else
        deadDlWatchRef.set {}
      let txAllowed := match (← pdnRecoverRef.get).phase with | .idle => true | _ => false
      -- Drain up to 2 queued outbound AIMS/Audio & Native SMS SIT commands non-blockingly
      if txAllowed then
        for _ in [:2] do
          match ← ModemAims.peekTxReq with
          | none => break
          | some req =>
            let rc ← fmtSendAsync req.ch req.msgId req.token req.payload
            if rc == 0 then
              ModemAims.dropTxReq
            else if rc == 2 then
              break -- ring busy / CP waking: keep req at head for next tick
            else
              ModemAims.dropTxReq
              break
        for _ in [:2] do
          match ← ModemSms.peekTxReq with
          | none => break
          | some req =>
            let rc ← fmtSendAsync req.ch req.msgId req.token req.payload
            if rc == 0 then
              ModemSms.dropTxReq
            else if rc == 2 then
              break
            else
              ModemSms.dropTxReq
              break
  else
    ModemAims.stepTick now
    ModemSms.stepTick now
  return (false, ← ModemAims.isAudioActive)

def statusString : BaseIO String := do
  let m ← modemRef.get
  let r ← rmnetRef.get
  let mut qDiag := ""
  if m.cellEn && m.pcieUp && m.fwStage >= 4 then
    Hal.dcacheCivac modemIpcShmemBase 64
    let magic ← Hal.rd32LeMem modemIpcShmemBase
    if magic == 0x000000AA then
      let rawH ← Hal.rd32LeMem (modemIpcShmemBase + shmemRawHtOff + 8)
      let rawT ← Hal.rd32LeMem (modemIpcShmemBase + shmemRawHtOff + 12)
      let ulInfoPa := modemPktprocUlBase
      Hal.dcacheCivac ulInfoPa 64
      let ul0F ← Hal.rd32LeMem (ulInfoPa + 20)
      let ul0R ← Hal.rd32LeMem (ulInfoPa + 24)
      let ul1F ← Hal.rd32LeMem (ulInfoPa + 40)
      let ul1R ← Hal.rd32LeMem (ulInfoPa + 44)
      let dlInfoPa := modemShmemGb3Base
      Hal.dcacheCivac dlInfoPa 128
      let dlInfo0 ← Hal.rd32LeMem dlInfoPa
      let dl0R ← Hal.rd32LeMem (dlInfoPa + 20)
      let dl1R ← Hal.rd32LeMem (dlInfoPa + 40)
      let dl2R ← Hal.rd32LeMem (dlInfoPa + 60)
      let dl3R ← Hal.rd32LeMem (dlInfoPa + 80)
      Hal.dcacheCivac (modemIpcShmemBase + 0x0800) 64
      let c2a ← Hal.rd32LeMem (modemIpcShmemBase + 0x0804)
      qDiag := " ul0=" ++ Nat.repr ul0F.toNat ++ "/" ++ Nat.repr ul0R.toNat ++
        " ul1=" ++ Nat.repr ul1F.toNat ++ "/" ++ Nat.repr ul1R.toNat ++
        " dl0=" ++ Console.hex64Str dlInfo0.toUInt64 ++
        " dlR=" ++ Nat.repr dl0R.toNat ++ "/" ++ Nat.repr dl1R.toNat ++ "/" ++ Nat.repr dl2R.toNat ++ "/" ++ Nat.repr dl3R.toNat ++
        " raw=" ++ Nat.repr rawH.toNat ++ "/" ++ Nat.repr rawT.toNat ++
        " c2a=" ++ Console.hex64Str c2a.toUInt64
  return "MODEM status: en=" ++ (if m.cellEn then "1" else "0") ++
    " pcie=" ++ (if m.pcieUp then "1" else "0") ++
    " s2mpu=" ++ Nat.repr m.s2mpuMode.toNat ++
    " fw=" ++ Nat.repr m.fwStage.toNat ++
    " sim=" ++ simStatusStr m.simStatus ++
    " rmnet=" ++ (if r.up then "up" else "standby") ++
    " cid=" ++ Nat.repr r.cid.toNat ++
    " slot=" ++ Nat.repr r.slot.toNat ++
    " reg=" ++ Nat.repr r.regState.toNat ++
    " rat=" ++ Nat.repr r.rat.toNat ++
    " tx=" ++ Nat.repr r.txPkts.toNat ++
    " rx=" ++ Nat.repr r.rxPkts.toNat ++
    " ims=" ++ (if ← ModemAims.isImsPdnUp then "up" else "down") ++
    " volte=" ++ (if ← ModemAims.isRegistered then "reg" else "off") ++
    " rec=" ++ Nat.repr (← pdnRecoverRef.get).recoveredCnt ++
    (if ← isPdnRecoverActive then "(act)" else "") ++ qDiag ++ "\n"

def selfTestModem (scratchBase : UInt64) : BaseIO Bool := do
  let w132 := ModemPcie.exportBuildCageSmptWord 2 132 0x84200000 0x200000 == 0xDDDDDDDD
  let w0 := ModemPcie.exportBuildCageSmptWord 2 0 0x84200000 0x200000 == 0x11111111
  let wGb3 := ModemPcie.exportBuildGb3SmptWord 2047 == 0x11111111
  let bsOk := ModemPcie.decodeBootStage5400 0x0041 != 0
  -- 24B Exynos Link + RCM SIT round-trip + SIM status decode + PDP data call decode + RMNET L2/L3
  let sitReq := buildExynosSitReq exynosFmtCh1 1 1 sitGetSimStatus 7 (ByteArray.emptyWithCapacity 0)
  let exOk := match parseExynosLinkFrame sitReq with
    | some (ch, pay) =>
      ch == exynosFmtCh1 && pay.size == 12 && readLe16At pay 2 == sitGetSimStatus && readLe32At pay 6 == 7
    | none => false
  let mut simReadyPay := ByteArray.emptyWithCapacity 66
  for _ in [:66] do simReadyPay := simReadyPay.push 0
  simReadyPay := (simReadyPay.set! 0 1).set! 2 2 |>.set! 4 5 |>.set! 60 3
  let simAbsentOk := parseSitSimStatusRsp (ByteArray.mk #[0, 0, 0]) == simNoSim &&
                     parseSitSimStatusRsp (ByteArray.mk #[3, 0, 2]) == simNoSim
  let simReadyOk  := parseSitSimStatusRsp simReadyPay == simReady
  let hwSimOk     := classifyHardwareSimDet 0x5101000a00611003 none == simEseReady &&
                     classifyHardwareSimDet 0x5101000a00611000 none == simNoSim
  let routeOk     := selectActiveRoute true true == routeWifi &&
                     selectActiveRoute false true == routeRmnet &&
                     selectActiveRoute false false == routeNone
  let mut fakeIp := ByteArray.emptyWithCapacity 20
  for _ in [:20] do fakeIp := fakeIp.push 0
  fakeIp := (fakeIp.set! 0 0x45).set! 3 20 |>.set! 8 64 |>.set! 9 17
    |>.set! 12 10 |>.set! 15 2 |>.set! 16 1 |>.set! 17 1 |>.set! 18 1 |>.set! 19 1
  let rmnetBridgeOk := match rmnetWrapIpv4ToEth fakeIp 0x0200 0x00000001 0x0200 0x00000002 with
    | some eth =>
      match rmnetStripEthToIpv4 eth with
      | some ip2 => ip2.size == 20 && ip2.get! 0 == 0x45 && ip2.get! 19 == 1
      | none => false
    | none => false
  let mut dcPay := ByteArray.emptyWithCapacity 67
  for _ in [:67] do dcPay := dcPay.push 0
  dcPay := (dcPay.set! 2 17).set! 3 1 |>.set! 4 1
    |>.set! 5 10 |>.set! 6 20 |>.set! 7 30 |>.set! 8 40
    |>.set! 25 1 |>.set! 26 8 |>.set! 27 8 |>.set! 28 8 |>.set! 29 8
  let dcOk := match parseSitDataCallRsp dcPay with
    | some (cid, ipBe, dnsBe) => cid == 17 && ipBe == 0x0A141E28 && dnsBe == 0x08080808
    | none => false
  let udlOk := udlCmdPair 0 3 0 == 0xC1300000A130 && udlCmdPair 1 3 0 == 0xC13B0000A13B &&
               udlCmdPair 2 3 0 == 0xC3300000A331 && udlCmdPair 3 1 1 == 0xC01B0000A01B &&
               udlCmdPair 0 15 0 == 0xC4000000A400
  -- Verify Exynos 5400 hardware LRO splitter (`FIRST_SEG` -> `MID_SEG` -> `LAST_SEG`)
  let mut lroSeg0 := ByteArray.emptyWithCapacity 44
  for _ in [:40] do lroSeg0 := lroSeg0.push 0
  lroSeg0 := (lroSeg0.set! 0 0x45).set! 2 0x0E |>.set! 3 0x44 |>.set! 9 6 -- inflated coalesced tot_len=0x0E44
    |>.set! 24 0x00 |>.set! 25 0x00 |>.set! 26 0x03 |>.set! 27 0xE8        -- TCP seq = 1000
    |>.set! 32 0x50 |>.set! 33 0x19                                        -- doff=20, flags=ACK|PSH|FIN
  lroSeg0 := (((lroSeg0.push 0x41).push 0x42).push 0x43).push 0x44          -- "ABCD"
  let (d0Opt, st1) := decodePktprocDlSeg 0x14 lroSeg0 {}
  let (d1Opt, st2) := decodePktprocDlSeg 0x12 ("EFGH".toUTF8) st1
  let (d2Opt, st3) := decodePktprocDlSeg 0x11 ("IJ".toUTF8) st2
  let lroOk := match d0Opt, d1Opt, d2Opt with
    | some p0, some p1, some p2 =>
      p0.size == 44 && p0.get! 2 == 0 && p0.get! 3 == 44 && p0.get! 33 == 0x18 &&
      p1.size == 44 && p1.get! 3 == 44 && readBe32At p1 24 == 1004 && p1.get! 33 == 0x18 && p1.get! 40 == 0x45 &&
      p2.size == 42 && p2.get! 3 == 42 && readBe32At p2 24 == 1008 && p2.get! 33 == 0x19 && p2.get! 40 == 0x49 &&
      !st3.active
    | _, _, _ => false
  let fsOk ← ModemFs.selfTestModemFs scratchBase
  let aimsOk ← ModemAims.runSelfTest
  let smsOk ← ModemSms.runSelfTest
  -- Verify `0x0604` (`SIT_IND_DATA_CALL_LIST_CHANGED`) active IPv4 update and dropped-`cid=17` detection
  let mut dcl2 := ByteArray.emptyWithCapacity (1 + 292 * 2)
  for _ in [:(1 + 292 * 2)] do dcl2 := dcl2.push 0
  dcl2 := (dcl2.set! 0 2).set! (1 + 2) 17 |>.set! (1 + 3) 1 |>.set! (1 + 4) 1
    |>.set! (1 + 5) 10 |>.set! (1 + 6) 20 |>.set! (1 + 7) 30 |>.set! (1 + 8) 40
    |>.set! (1 + 0x7F) 0x9C |>.set! (1 + 0x80) 0x05 -- MTU 1436
    |>.set! (1 + 292 + 2) 18 |>.set! (1 + 292 + 3) 1 |>.set! (1 + 292 + 4) 2
  let mut dclDrop := ByteArray.emptyWithCapacity (1 + 292)
  for _ in [:(1 + 292)] do dclDrop := dclDrop.push 0
  dclDrop := (dclDrop.set! 0 1).set! (1 + 2) 18 |>.set! (1 + 3) 1 |>.set! (1 + 4) 2
  let dcl0604Ok :=
    (match parseDataCallListForCid dcl2 17 with
     | some (true, ip, _, mtu) => ip == 0x0A141E28 && mtu == 1436
     | _ => false) &&
    (match parseDataCallListForCid dclDrop 17 with
     | some (false, _, _, _) => true
     | _ => false) &&
    (parseDataCallListForCid (ByteArray.mk #[1, 0, 0]) 17).isNone
  -- Verify Dynamic APN validation, per-slot get/set, and PLMN-aware APN auto-selection
  let s0Saved ← getSlotApn 0
  let s1Saved ← getSlotApn 1
  let s0ManSaved ← slot0ApnManualRef.get
  let s1ManSaved ← slot1ApnManualRef.get
  let longApn := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  let apnSet0 ← setSlotApn 0 "internet.mvno"
  let apnSet1 ← setSlotApn 1 "reseller"
  let apnBadEmpty ← setSlotApn 0 ""
  let apnBadLong ← setSlotApn 1 longApn
  let apnBadSpace ← setSlotApn 1 "bad apn"
  let apnBadSlot ← setSlotApn 2 "h2g2"
  let apnRead0 ← getSlotApn 0
  let apnRead1 ← getSlotApn 1
  let _ ← setSlotApn 0 s0Saved
  let _ ← setSlotApn 1 s1Saved
  slot0ApnManualRef.set s0ManSaved
  slot1ApnManualRef.set s1ManSaved
  let plmnPlus := buildEffectivePdpApnList false "h2g2" "fast.t-mobile.com" "26001/Plus/Plus"
  let plmnAiralo := buildEffectivePdpApnList false "h2g2" "fast.t-mobile.com" "45400/Airalo/-"
  let plmnFi := buildEffectivePdpApnList false "internet" "fast.t-mobile.com" "310260/Google Fi/-"
  let plmnManual := buildEffectivePdpApnList true "custom.apn" "fast.t-mobile.com" "26001/Plus/Plus"
  let plmnOk :=
    extractMccMnc "26001/Plus/Plus" == "26001" &&
    extractMccMnc "310260/Google Fi/-" == "310260" &&
    extractMccMnc "99901/Test/-" == "" &&
    extractMccMnc "?/-/-" == "" &&
    extractMccMnc "" == "" &&
    selectPrimaryApnPure false "h2g2" "26001/Plus/Plus" == "internet" &&
    selectPrimaryApnPure false "h2g2" "45400/Airalo/-" == "globaldata" &&
    selectPrimaryApnPure false "internet" "310260/Google Fi/-" == "h2g2" &&
    selectPrimaryApnPure true "custom.apn" "26001/Plus/Plus" == "custom.apn" &&
    selectPrimaryApnPure false "h2g2" "?/-/-" == "h2g2" &&
    plmnPlus.size >= 4 && plmnPlus[0]! == ("internet", 1) && plmnPlus[1]! == ("internet", 3) &&
    plmnPlus[2]! == ("plus", 1) &&
    plmnAiralo.size >= 2 && plmnAiralo[0]! == ("globaldata", 1) &&
    plmnFi.size >= 2 && plmnFi[0]! == ("h2g2", 1) &&
    plmnManual.size >= 2 && plmnManual[0]! == ("custom.apn", 1) && plmnManual[1]! == ("custom.apn", 3) &&
    !isFiOrUnknownPlmn "26001/Plus/Plus" && !isFiOrUnknownPlmn "45400/Airalo/-" &&
    isFiOrUnknownPlmn "310260/Google Fi/-" && isFiOrUnknownPlmn ""
  let apnOk := apnSet0 && apnSet1 && !apnBadEmpty && !apnBadLong && !apnBadSpace && !apnBadSlot &&
               apnRead0 == "internet.mvno" && apnRead1 == "reseller" &&
               (← getSlotApn 0) == defaultSlot0Apn && (← getSlotApn 1) == defaultSlot1Apn && plmnOk
  -- Verify `0x091A=3` + `0x092F=3` always enabled for LTE DL and `resetSitIndState true` preserves carriers
  let vopCmdOk :=
    (match buildPostCcCmd 0 "internet" false with
     | some (_, mid, _, pay, _) => mid == sitSetVoiceOperation && pay == ModemAims.buildSetVoiceOperationReq true
     | none => false) &&
    (match buildPostCcCmd 1 "internet" false with
     | some (_, mid, _, pay, _) => mid == ModemAims.sitSetPreferredCallCapa && pay == ModemAims.buildSetPreferredCallCapaReq 3
     | none => false) &&
    (match buildRadioCycleCmd 0 9 exynosFmtCh1 17 "internet" with
     | some (_, mid, _, pay, _) => mid == sitSetVoiceOperation && pay == ModemAims.buildSetVoiceOperationReq true
     | none => false)
  let c0Saved ← simCarrier0Ref.get
  let c1Saved ← simCarrier1Ref.get
  simCarrier0Ref.set "45435/Connect/-"
  simCarrier1Ref.set "26001/IMSIM/-"
  resetSitIndState true
  let keepCarOk := (← simCarrier0Ref.get) == "45435/Connect/-" && (← simCarrier1Ref.get) == "26001/IMSIM/-"
  resetSitIndState false
  let clearCarOk := (← simCarrier0Ref.get) == "" && (← simCarrier1Ref.get) == ""
  simCarrier0Ref.set c0Saved
  simCarrier1Ref.set c1Saved
  let vopCarOk := vopCmdOk && keepCarOk && clearCarOk
  -- Verify forced heal exponential cooldown (`0 -> 120s -> 300s -> 600s`) + dead-downlink detector
  let cdOk := forcedHealCooldownMs 0 == 0 && forcedHealCooldownMs 1 == 120000 &&
              forcedHealCooldownMs 2 == 300000 && forcedHealCooldownMs 3 == 600000 &&
              forcedHealCooldownMs 9 == 600000
  let (dw0, dt0) := stepDeadDlWatchPure {} 1000 10 20
  let (dw1, dt1) := stepDeadDlWatchPure dw0 60000 10 20 -- 59s idle with 0 TX must NOT pre-age window
  let (dw2, dt2) := stepDeadDlWatchPure dw1 61000 16 20 -- +6 TX over 1s (<45s) -> false
  let (dw3, dt3) := stepDeadDlWatchPure dw2 104999 16 20 -- 44,999ms -> false
  let (dw4, dt4) := stepDeadDlWatchPure dw3 105000 16 20 -- 45,000ms with +6 TX, +0 RX -> true!
  let (_, dt5)   := stepDeadDlWatchPure dw4 155000 25 21 -- +1 RX resets window -> false
  let deadDlOk := !dt0 && !dt1 && !dt2 && !dt3 && dt4 && !dt5
  -- Verify Exynos 5400 `0x020D` / `0x020E` / `0x020F` logical-channel APDU codec & offline guard
  let isdrAid := ByteArray.mk #[0xA0, 0x00, 0x00, 0x05, 0x59, 0x10, 0x10, 0xFF,
                                0xFF, 0xFF, 0xFF, 0x89, 0x00, 0x00, 0x01, 0x00]
  let openOk := match buildSitOpenLogicalChannelReq isdrAid with
    | some req => req.size == 17 && req.get! 0 == 16 && req.get! 1 == 0xA0 && req.get! 15 == 0x01
    | none => false
  let openRspOk := parseSitOpenLogicalChannelRsp (ByteArray.mk #[2, 0, 0, 0, 2, 0x90, 0x00]) == some 2 &&
                   (parseSitOpenLogicalChannelRsp (ByteArray.mk #[0, 0, 0, 0, 0, 0])).isNone &&
                   (parseSitOpenLogicalChannelRsp (ByteArray.mk #[1, 0, 0])).isNone
  let closeOk := (buildSitCloseLogicalChannelReq 3).size == 4 && readLe32At (buildSitCloseLogicalChannelReq 3) 0 == 3
  let claOk := applyLogicalChannelCla 0x80 1 == 0x81 && applyLogicalChannelCla 0x80 5 == 0xC1 &&
               applyLogicalChannelCla 0x00 2 == 0x02 && applyLogicalChannelCla 0x00 6 == 0x42 &&
               applyLogicalChannelCla 0xC1 5 == 0xC1
  let storeDataApdu := ByteArray.mk #[0x80, 0xE2, 0x91, 0x00, 0x03, 0xBF, 0x20, 0x00]
  let apduCodecOk := match parseIso7816ShortApdu storeDataApdu with
    | some (cla, ins, p1, p2, p3, dat) =>
      let sitTx := buildSitTransmitApduLogicalReq 2 (applyLogicalChannelCla cla 2) ins p1 p2 p3 dat
      let sitRx := ByteArray.mk #[0x61, 0x03, 0x03, 0x00, 0xBF, 0x20, 0x00]
      sitTx.size == 29 && readLe32At sitTx 0 == 2 && readLe32At sitTx 4 == 0x82 &&
      readLe32At sitTx 8 == 0xE2 && readLe32At sitTx 20 == 3 && readLe16At sitTx 24 == 3 &&
      (match parseSitTransmitApduLogicalRsp sitRx with
       | some (sw1, sw2, d) => sw1 == 0x61 && sw2 == 0x03 && d.size == 3 && d.get! 0 == 0xBF
       | none => false)
    | none => false
  let offlineApduNone := (← transceiveLogicalApdu 1 isdrAid [storeDataApdu] 500).isNone
  let ok := w132 && w0 && wGb3 && bsOk && exOk && simAbsentOk && simReadyOk &&
            hwSimOk && routeOk && rmnetBridgeOk && dcOk && udlOk && lroOk && fsOk &&
            aimsOk && smsOk && dcl0604Ok && apnOk && vopCarOk && cdOk && deadDlOk &&
            openOk && openRspOk && closeOk && claOk && apduCodecOk && offlineApduNone
  Console.puts scratchBase "QEMU Modem      : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

private def probePartitionMagic (ufsArena : @& Hal.UfsDmaArena) (name : String) (workPa : UInt64) : BaseIO String := do
  match ← Ufs.findGptPartition false ufsArena name with
  | none => return name ++ "=none"
  | some (pLba, _) =>
    if !(← Ext4.readPartitionBlock false ufsArena 0 pLba 0 workPa) then
      return name ++ "=rd_err"
    let ext4M ← Hal.rd16LeMem (workPa + 0x438)
    let f2fsM ← Hal.rd32LeMem (workPa + 0x400)
    if ext4M == 0xEF53 then
      let ls ← Ext4.listDirSummary false ufsArena 0 pLba workPa "" 24 ""
      return name ++ "=ext4(" ++ ls ++ ")"
    else if f2fsM == 0xF2F52010 then
      return name ++ "=f2fs@" ++ Console.hex64Str pLba
    else
      return name ++ "=magic(" ++ Console.hex64Str f2fsM.toUInt64 ++ ")"

/-- 100% SError-safe read-only Pixel (`komodo` / `stallion`) modem silicon, SIM/eSIM, RMNET & `modem_a` TOC probe. -/
def probeStallionLayout (_fdtPa scratchBase : UInt64) : BaseIO String := do
  let safeW ← ModemPcie.modemProbeSafe
  let simW  ← ModemPcie.modemProbeSimDet
  let simSt := classifyHardwareSimDet simW none
  let lba ← findModemAPartitionLba scratchBase
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let mut tocStr := "none"
  let mut tocAllStr := ""
  let mut dirStr := ""
  let mut foundSb : Option Ext4.SuperInfo := none
  let mut foundDir : Option String := none
  if lba != 0 then
    match ← findModemBinInode ufsArena lba modemExt4WorkPa with
    | some (sb, ino, sz, dirPath) =>
      foundSb := some sb
      foundDir := some dirPath
      let toc ← parseModemTocFromExt4 ufsArena lba sb ino sz modemExt4WorkPa (modemExt4WorkPa + 0x7000)
      let hasPsp := toc.entries.any (·.name == "PSP")
      let splitTag :=
        if !hasPsp then "no_psp"
        else if toc.bootSize > modemStage1Bl1Len then "ok_0xB400"
        else "short_boot"
      let st1Split := if hasPsp && toc.bootSize > modemStage1Bl1Len then modemStage1Bl1Len else toc.bootSize
      let st2aSplit := if hasPsp && toc.bootSize > modemStage1Bl1Len then toc.bootSize - modemStage1Bl1Len else toc.bootSize
      let st2aOff := if hasPsp && toc.bootSize > modemStage1Bl1Len then toc.bootOff.toUInt64 + modemStage1Bl1Len.toUInt64 else toc.bootOff.toUInt64
      tocStr := "ino=" ++ Nat.repr ino.toNat ++ " sz=" ++ Console.hex64Str sz ++
        " boot=" ++ Console.hex64Str toc.bootOff.toUInt64 ++ "+" ++ Console.hex64Str toc.bootSize.toUInt64 ++
        " psp=" ++ Console.hex64Str toc.pspOff.toUInt64 ++ "+" ++ Console.hex64Str toc.pspSize.toUInt64 ++
        " main=" ++ Console.hex64Str toc.mainOff.toUInt64 ++ "+" ++ Console.hex64Str toc.mainSize.toUInt64 ++
        " split=" ++ splitTag ++
        "(st1=" ++ Console.hex64Str st1Split.toUInt64 ++
        ",st2a=" ++ Console.hex64Str st2aOff ++ "+" ++ Console.hex64Str st2aSplit.toUInt64 ++ ")"
      let mut items : List String := []
      for ent in toc.entries do
        items := (ent.name ++ "@" ++ Console.hex64Str ent.bOff.toUInt64 ++ "+" ++ Console.hex64Str ent.size.toUInt64) :: items
      tocAllStr := String.intercalate " " items.reverse
      dirStr ← Ext4.listDirSummary false ufsArena 0 lba modemExt4WorkPa dirPath 32 ""
    | none => tocStr := "no_modem_bin"
  let fdt ← fdtInfoRef.get
  let (hwCfg, _, hwSrc) ← resolveAndCacheHwCfg ufsArena lba foundDir foundSb
  let cdtTag := "valid=" ++ (if fdt.cdtValid then "1" else "0") ++
    " plat=" ++ Nat.repr fdt.cdtPlatform.toNat ++
    " prod=" ++ Nat.repr fdt.cdtProduct.toNat ++
    " stg=" ++ Nat.repr fdt.cdtStage.toNat ++
    " maj=" ++ Nat.repr fdt.cdtMajor.toNat ++
    " min=" ++ Nat.repr fdt.cdtMinor.toNat ++
    " var=" ++ Nat.repr fdt.cdtVariant.toNat ++
    " sku=" ++ Nat.repr fdt.cdtRfSku.toNat ++
    " mhw=" ++ Nat.repr fdt.cdtModemHw.toNat ++
    " rfsub=" ++ Nat.repr fdt.cdtRfSub.toNat ++
    " rfid=" ++ Nat.repr fdt.platRfid.toNat ++
    " src=" ++ hwSrc ++
    " hwinfo=" ++ Nat.repr hwCfg.hwinfo.toNat ++
    " cfg_rfid=" ++ Nat.repr hwCfg.rfid.toNat ++
    " -> " ++ hwCfg.rfCfgName
  let mut efsDiag := "efs=none"
  match ← Ufs.findGptPartition false ufsArena "efs" with
  | some (efsLba, _) =>
    match ← ModemFs.f2fsMount false ufsArena efsLba with
    | some fs =>
      let nOpt ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "nv_normal.bin"
      let pOpt ← ModemFs.f2fsFindInDir false ufsArena fs fs.rootIno "nv_protected.bin"
      let chk := fun (lbl : String) (fo : Option ModemFs.F2fsFile) => do
        match fo with
        | none => pure (lbl ++ "=none")
        | some f =>
          let got ← ModemFs.f2fsReadBytesToPhys false ufsArena fs f 0 modemStageBufPa 4096
          let mut nz := false
          for i in [:got.toNat] do
            if (← Hal.rd8 (modemStageBufPa + i.toUInt64)) != 0 then
              nz := true; break
          let h ← Hal.fnv1a64Mem modemStageBufPa got.toNat
          pure (lbl ++ "=" ++ Nat.repr f.size.toNat ++ "/rd=" ++ Nat.repr got.toNat ++ "/" ++ (if nz then "nz" else "zero") ++ "/" ++ Console.hex64Str h)
      efsDiag := (← chk "nvN" nOpt) ++ " " ++ (← chk "nvP" pOpt)
    | none => efsDiag := "efs=mount_fail"
  | none => pure ()
  let efsInfo ← probePartitionMagic ufsArena "efs" modemExt4WorkPa
  let udataInfo ← probePartitionMagic ufsArena "modem_userdata" modemExt4WorkPa
  let prstInfo ← probePartitionMagic ufsArena "persist" modemExt4WorkPa
  let stStr ← statusString
  return stStr ++
    "MODEM PROBE: safe=" ++ Console.hex64Str safeW ++
    " sim=" ++ simStatusStr simSt ++ "(" ++ Console.hex64Str simW ++ ")" ++
    " modem_a=" ++ Console.hex64Str lba ++
    " toc=[" ++ tocStr ++ "]\n" ++
    "CDT_RFCFG: " ++ cdtTag ++ "\n" ++
    "EFS_NV: " ++ efsDiag ++ "\n" ++
    "TOC_ALL: " ++ tocAllStr ++ "\n" ++
    "MODEM_DIR: " ++ dirStr ++ "\n" ++
    "PART_PROBE: " ++ efsInfo ++ " | " ++ udataInfo ++ " | " ++ prstInfo ++ "\n"

end Modem

end SiloEl2
