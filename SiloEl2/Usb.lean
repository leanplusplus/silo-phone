import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Power
import SiloEl2.Oled

/-! Pure Lean 4 Tensor G4 Synopsys DWC3 USB-C Gadget Console Driver (`usb@11210000`).

- Zero C DWC3/USB driver code: all MMIO, DMA, TRBs, EP0 enumeration, and Bulk IN/OUT run in Pure Lean 4.
- Uses linear (`@*`) `Hal.UsbDmaArena` (`0x84300000` hardware / `0x46480000` QEMU scratch, 16 KiB).
- Exposes `silo_ctl.py`-compatible ASCII console commands:
  - `'P'` : Ping / alive status
  - `'?'` : Help / board / heap / trap summary
  - `'V'` : Vault / version status
  - `'F'` : Reboot to ABL Fastboot (`SYSIP_DAT0 = 0xFC` + PSCI reset; no-op in QEMU self-test)
-/

namespace SiloEl2

namespace Usb

def hwDmaArenaBase   : UInt64 := 0x84300000
def qemuDmaArenaBase : UInt64 := 0x46480000

def dwc3Base         : UInt64 := 0x11210000
def usbconLinkCtrl   : UInt64 := 0x11100004
def usbconClkRst     : UInt64 := 0x1110000C
def usbconUtmiCtrl   : UInt64 := 0x11100010

def eusbRstCtrl      : UInt64 := 0x11110000
def eusbCmnCtrl      : UInt64 := 0x11110004
def eusbPllCfg0      : UInt64 := 0x11110008
def eusbPllCfg1      : UInt64 := 0x1111000C
def eusbUtmi         : UInt64 := 0x1111001C
def eusbTestSe       : UInt64 := 0x11110020

def pmuRebootCmdAddr : UInt64 := 0x15460810
def pmuUsbPhyIsol    : UInt64 := 0x15463EB0
def pmuPdHsi0Cfg     : UInt64 := 0x15462A80
def pmuPdHsi0Status  : UInt64 := 0x15462A84
def utmiForceSuspendBit : UInt32 := 0x00000002 -- UTMI_FORCE_SUSPEND (bit 1)
def utmiForceSleepBit   : UInt32 := 0x00000001 -- UTMI_FORCE_SLEEP (bit 0)
def eusbPhyEnableBit    : UInt32 := 0x00000001 -- EUSBCON_REG_CMN_CTRL.phy_enable (bit 0)
def eusbPhyResetBit     : UInt32 := 0x00000001 -- EUSBCON_REG_RST_CTRL.phy_reset (bit 0)
def eusbTestIddqBit     : UInt32 := 0x00000040 -- EUSBCON_REG_TESTSE.test_iddq (bit 6)
def usbdpPmaLowPwrBit   : UInt32 := 0x00000010 -- PMA_LOW_PWR (bit 4)
def smcCmdPrivReg    : UInt64 := 0x82000504
def psciSystemReset  : UInt64 := 0x84000009
def psciSystemReset2 : UInt64 := 0xC4000012
def rebootBootloader : UInt32 := 0xFC
def gpa4DatAddr      : UInt64 := 0x154D0084
def gpa4VolDownMask  : UInt32 := 0x00000002
def hsi2c6Base       : UInt64 := 0x108D0000
def max77779SpAddr   : UInt64 := 0x60
def bmsRsbmValid     : UInt64 := 0x80000000

def regGsbuscfg0     : UInt64 := 0xC100
def regGctl          : UInt64 := 0xC110
def regGsnpsid       : UInt64 := 0xC120
def regGusb2phycfg   : UInt64 := 0xC200
def regGusb3pipectl  : UInt64 := 0xC2C0
def regGevntadrlo0   : UInt64 := 0xC400
def regGevntadrhi0   : UInt64 := 0xC404
def regGevntsiz0     : UInt64 := 0xC408
def regGevntcount0   : UInt64 := 0xC40C

def regDcfg          : UInt64 := 0xC700
def regDctl          : UInt64 := 0xC704
def regDevten        : UInt64 := 0xC708
def regDsts          : UInt64 := 0xC70C
def regDalepena      : UInt64 := 0xC720
def regDepBase       : UInt64 := 0xC800

def depCmdSetEpCfg     : UInt64 := 0x01
def depCmdSetXferRsc   : UInt64 := 0x02
def depCmdSetStall     : UInt64 := 0x04
def depCmdClearStall   : UInt64 := 0x05
def depCmdStartXfer    : UInt64 := 0x06
def depCmdEndXfer      : UInt64 := 0x08
def depCmdStartCfg     : UInt64 := 0x09
def depCmdActBit       : UInt64 := 0x00000400
def depCmdHiPriForceRm : UInt64 := 0x00000800

def dctlRunStopBit     : UInt32 := 0x80000000
def dctlCsftRstBit     : UInt32 := 0x40000000
def dstsDevCtrlHltBit  : UInt32 := 0x00400000
def gevntSizMaskPolled : UInt32 := 0x80001000
def devtenMask         : UInt32 := 0x0000080F

def trbCtrlNormal      : UInt32 := 0x00000C13
def trbCtrlSetup       : UInt32 := 0x00000C23
def trbCtrlStatus2     : UInt32 := 0x00000C33
def trbCtrlStatus3     : UInt32 := 0x00000C43
def trbCtrlData        : UInt32 := 0x00000C53

def devEvtDisconnect   : UInt64 := 0
def devEvtReset        : UInt64 := 1
def devEvtConnectDone  : UInt64 := 2
def devEvtUlstChng     : UInt64 := 3
def depEvtXferComplete : UInt64 := 1

initialize vbusLastPresRef   : IO.Ref Bool   ← IO.mkRef true
initialize vbusLastPollMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize replugCountRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize txAbortCountRef   : IO.Ref UInt32 ← IO.mkRef 0
initialize bulkInArmMsRef    : IO.Ref UInt64 ← IO.mkRef 0
initialize bulkOutArmMsRef   : IO.Ref UInt64 ← IO.mkRef 0
initialize outAbortCountRef  : IO.Ref UInt32 ← IO.mkRef 0
initialize devEvtDisconnRef  : IO.Ref UInt32 ← IO.mkRef 0
initialize usbInitializedRef : IO.Ref Bool   ← IO.mkRef false
initialize usbSuspendedRef   : IO.Ref Bool   ← IO.mkRef false
initialize usbSuspendCntRef  : IO.Ref UInt32 ← IO.mkRef 0
def depEvtXferNotReady : UInt64 := 3
def depEvtStatCtrlStat : UInt64 := 2

def usbReqGetStatus        : UInt64 := 0x00
def usbReqClearFeature     : UInt64 := 0x01
def usbReqSetAddress       : UInt64 := 0x05
def usbReqGetDescriptor    : UInt64 := 0x06
def usbReqGetConfiguration : UInt64 := 0x08
def usbReqSetConfiguration : UInt64 := 0x09
def usbReqSetInterface     : UInt64 := 0x0B
def usbReqSetSel           : UInt64 := 0x30
def usbReqSetIsochDelay    : UInt64 := 0x31

def usbDescDevice          : UInt64 := 0x01
def usbDescConfig          : UInt64 := 0x02
def usbDescString          : UInt64 := 0x03
def usbDescDevQual         : UInt64 := 0x06
def usbDescOtherSpeed      : UInt64 := 0x07
def usbDescBos             : UInt64 := 0x0F

def dmaEvtBufOff       : UInt64 := 0x0000
def dmaEvtBufSize      : UInt64 := 0x1000
def dmaEp0TrbOff       : UInt64 := 0x1000
def dmaBulkOutTrbOff   : UInt64 := 0x1040
def dmaBulkInTrbOff    : UInt64 := 0x1080
def dmaSetupBufOff     : UInt64 := 0x1100
def dmaEp0DataBufOff   : UInt64 := 0x1200
def dmaBulkOutBufOff   : UInt64 := 0x1400
def dmaBulkInBufOff    : UInt64 := 0x1800

def stEvtOffset        : UInt64 := 0x1C08
def stEp0State         : UInt64 := 0x1C0C
def stConfigured       : UInt64 := 0x1C10
def stDevAddr          : UInt64 := 0x1C14
def stSpeed            : UInt64 := 0x1C18
def stBulkInBusy       : UInt64 := 0x1C1C
def stBulkOutReady     : UInt64 := 0x1C20
def stBulkOutLen       : UInt64 := 0x1C24
def stBulkOutPos       : UInt64 := 0x1C28
def stBulkOutRscIdx    : UInt64 := 0x1C2C
def stBulkInRscIdx     : UInt64 := 0x1C30
def stEvtCount         : UInt64 := 0x1C34
def stSetupCount       : UInt64 := 0x1C38
def stLastSetupW0      : UInt64 := 0x1C3C
def stEp0InRscIdx      : UInt64 := 0x1C40
def stResetCount       : UInt64 := 0x1C44
def stBulkOutActive    : UInt64 := 0x1C48
def stEp0OutRscIdx     : UInt64 := 0x1C4C
def stBoardId          : UInt64 := 0x1C50

def ep0StateSetup        : UInt64 := 0
def ep0StateWaitStatus2  : UInt64 := 1
def ep0StateDataIn       : UInt64 := 2
def ep0StateDataOut      : UInt64 := 3
def ep0StateWaitStatus3  : UInt64 := 4
def ep0StateStatusActive : UInt64 := 5

def descDevW2Komodo      : UInt32 := 0x511018D1
def descDevW2Stallion    : UInt32 := 0x511118D1
def descCfgW0            : UInt32 := 0x00200209

/-! ## 1. Pure DWC3 Offset/Event Decoders & Formal Proofs -/

def isValidDwc3Offset (off : UInt64) : Bool :=
  (off &&& 3) == 0 && off >= 0xC100 && off < 0xD000

def isValidDmaOffset (off : UInt64) : Bool :=
  (off &&& 3) == 0 && off < 0x4000

@[inline] def isDeviceEvent (ev : UInt32) : Bool :=
  let v := ev.toUInt64
  (v &&& 1) == 1 && (v &&& 0xFE) == 0

@[inline] def devEventType (ev : UInt32) : UInt64 :=
  (ev.toUInt64 >>> 8) &&& 0xF

@[inline] def isEpEvent (ev : UInt32) : Bool :=
  (ev.toUInt64 &&& 1) == 0

@[inline] def epEventNum (ev : UInt32) : UInt64 :=
  (ev.toUInt64 >>> 1) &&& 0x1F

@[inline] def epEventType (ev : UInt32) : UInt64 :=
  (ev.toUInt64 >>> 6) &&& 0xF

@[inline] def epEventStatus (ev : UInt32) : UInt64 :=
  (ev.toUInt64 >>> 12) &&& 0xF

@[inline] def mkDepCfgParam0 (epType mps fifoNum action : UInt64) : UInt32 :=
  (((action &&& 3) <<< 30) ||| ((fifoNum &&& 0x1F) <<< 17) |||
   ((mps &&& 0x7FF) <<< 3) ||| ((epType &&& 3) <<< 1)).toUInt32

@[inline] def mkDepCfgParam1 (epNum enableXferNrdy : UInt64) : UInt32 :=
  let nrdy : UInt64 := if enableXferNrdy != 0 then 0x00000400 else 0
  (((epNum &&& 0x1F) <<< 25) ||| nrdy ||| 0x00000100).toUInt32

theorem dwc3_offsets_valid :
    isValidDwc3Offset regGsbuscfg0 = true ∧
    isValidDwc3Offset regGctl = true ∧
    isValidDwc3Offset regGsnpsid = true ∧
    isValidDwc3Offset regGevntadrlo0 = true ∧
    isValidDwc3Offset regDctl = true ∧
    isValidDmaOffset stBoardId = true := by
  decide

theorem dwc3_event_decoders :
    isDeviceEvent 0x00000101 = true ∧
    devEventType 0x00000201 = 2 ∧
    isEpEvent 0x00002046 = true ∧
    epEventNum 0x00002046 = 3 ∧
    epEventType 0x00002046 = 1 := by
  decide

/-! ## 2. Safe DMA Arena & DWC3 Register Helpers -/

@[inline] private def usbRead32 (off : UInt64) : BaseIO UInt32 :=
  Hal.rd32 (dwc3Base + off)

@[inline] private def usbWrite32 (off : UInt64) (val : UInt32) : BaseIO Unit :=
  Hal.wr32 (dwc3Base + off) val

@[inline] private def dmaRead32 (arena : @& Hal.UsbDmaArena) (off : UInt64) : BaseIO UInt32 := do
  if !isValidDmaOffset off then return 0
  Hal.rd32 (arena.dmaBase + off)

@[inline] private def dmaWrite32 (arena : @& Hal.UsbDmaArena) (off : UInt64) (val : UInt32) : BaseIO Unit := do
  if isValidDmaOffset off then
    Hal.wr32 (arena.dmaBase + off) val

@[inline] private def dmaSync (arena : @& Hal.UsbDmaArena) (off len : UInt64) : BaseIO Unit := do
  if off < 0x4000 then
    Hal.dcacheCivac (arena.dmaBase + off) len

@[inline] private def stRead (arena : @& Hal.UsbDmaArena) (off : UInt64) : BaseIO UInt64 := do
  return (← dmaRead32 arena off).toUInt64

@[inline] private def stWrite (arena : @& Hal.UsbDmaArena) (off val : UInt64) : BaseIO Unit :=
  dmaWrite32 arena off val.toUInt32

private partial def pollDctlClearMs (mask : UInt32) (tries : UInt32) : BaseIO UInt64 := do
  if tries == 0 then return 0
  let v ← usbRead32 regDctl
  if (v &&& mask) == 0 then return 1
  Hal.delayMs 5
  pollDctlClearMs mask (tries - 1)

private partial def pollDstsSetMs (mask : UInt32) (tries : UInt32) : BaseIO UInt64 := do
  if tries == 0 then return 0
  let v ← usbRead32 regDsts
  if (v &&& mask) != 0 then return 1
  Hal.delayMs 2
  pollDstsSetMs mask (tries - 1)

private partial def pollDepCmdDone (cmdAddr : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let v ← Hal.rd32 cmdAddr
  if (v.toUInt64 &&& depCmdActBit) == 0 then
    return ((1 : UInt64) <<< 32) ||| v.toUInt64
  pollDepCmdDone cmdAddr (fuel - 1)

private def sendDepCmd (ep cmd : UInt64) (p0 p1 p2 : UInt32) : BaseIO UInt64 := do
  let base := dwc3Base + regDepBase + (ep <<< 4)
  Hal.wr32 (base + 0x00) p2
  Hal.wr32 (base + 0x04) p1
  Hal.wr32 (base + 0x08) p0
  Hal.wr32 (base + 0x0C) (cmd ||| depCmdActBit).toUInt32
  pollDepCmdDone (base + 0x0C) 200000

private def writeTrb (arena : @& Hal.UsbDmaArena) (trbOff bufOff size : UInt64) (ctrl : UInt32) : BaseIO Unit := do
  let bufPhys := arena.dmaBase + bufOff
  dmaWrite32 arena (trbOff + 0x0) bufPhys.toUInt32
  dmaWrite32 arena (trbOff + 0x4) (bufPhys >>> 32).toUInt32
  dmaWrite32 arena (trbOff + 0x8) (size &&& 0x00FFFFFF).toUInt32
  dmaWrite32 arena (trbOff + 0xC) ctrl
  dmaSync arena trbOff 64

private def startEpXfer (arena : @& Hal.UsbDmaArena) (ep trbOff : UInt64) : BaseIO UInt64 := do
  let trbPhys := arena.dmaBase + trbOff
  let r ← sendDepCmd ep depCmdStartXfer (trbPhys >>> 32).toUInt32 trbPhys.toUInt32 0
  if (r >>> 32) == 0 then return 0
  return (r >>> 16) &&& 0x7F

private def endEpXfer (ep rscIdx : UInt64) : BaseIO Unit := do
  let _ ← sendDepCmd ep (depCmdEndXfer ||| depCmdHiPriForceRm ||| ((rscIdx &&& 0x7F) <<< 16)) 0 0 0

private def currentBulkMps (arena : @& Hal.UsbDmaArena) : BaseIO UInt64 := do
  let spd ← stRead arena stSpeed
  if spd >= 4 then return 1024
  else if spd == 1 then return 64
  else return 512

private def armEp0Setup (arena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  dmaSync arena dmaSetupBufOff 64
  writeTrb arena dmaEp0TrbOff dmaSetupBufOff 8 trbCtrlSetup
  let _ ← startEpXfer arena 0 dmaEp0TrbOff
  stWrite arena stEp0State ep0StateSetup

private def stallAndRestartEp0 (arena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  let _ ← sendDepCmd 0 depCmdSetStall 0 0 0
  armEp0Setup arena

private def armBulkOut (arena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  if (← stRead arena stBulkOutActive) != 0 then
    let prevRsc ← stRead arena stBulkOutRscIdx
    if prevRsc != 0 then
      endEpXfer 2 prevRsc
  let mps ← currentBulkMps arena
  dmaSync arena dmaBulkOutBufOff 1024
  writeTrb arena dmaBulkOutTrbOff dmaBulkOutBufOff mps trbCtrlNormal
  let rsc ← startEpXfer arena 2 dmaBulkOutTrbOff
  stWrite arena stBulkOutRscIdx rsc
  if rsc != 0 then
    stWrite arena stBulkOutActive 1
    bulkOutArmMsRef.set (← Hal.timeMs)
  else
    stWrite arena stBulkOutActive 0
    bulkOutArmMsRef.set 0
  stWrite arena stBulkOutReady 0
  stWrite arena stBulkOutLen 0
  stWrite arena stBulkOutPos 0

private def ensureBulkOutArmed (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  if (← stRead arena stConfigured) != 0 &&
     (← stRead arena stBulkOutReady) == 0 &&
     (← stRead arena stBulkOutActive) == 0 then
    armBulkOut arena

private def unconfigureBulkEndpoints (arena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  let cfg ← stRead arena stConfigured
  if cfg != 0 then
    if (← stRead arena stBulkOutActive) != 0 then
      let rOut ← stRead arena stBulkOutRscIdx
      if rOut != 0 then endEpXfer 2 rOut
    if (← stRead arena stBulkInBusy) != 0 then
      let rIn ← stRead arena stBulkInRscIdx
      if rIn != 0 then endEpXfer 3 rIn
  usbWrite32 regDalepena 0x00000003
  stWrite arena stConfigured 0
  stWrite arena stBulkInBusy 0
  stWrite arena stBulkOutActive 0
  stWrite arena stBulkOutReady 0
  stWrite arena stBulkOutLen 0
  stWrite arena stBulkOutPos 0
  stWrite arena stBulkOutRscIdx 0
  stWrite arena stBulkInRscIdx 0
  bulkOutArmMsRef.set 0
  bulkInArmMsRef.set 0

private def configureBulkEndpoints (arena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  if (← stRead arena stConfigured) != 0 then
    unconfigureBulkEndpoints arena
  let mps ← currentBulkMps arena
  let _ ← sendDepCmd 0 (depCmdStartCfg ||| ((2 : UInt64) <<< 16)) 0 0 0
  let _ ← sendDepCmd 2 depCmdSetEpCfg (mkDepCfgParam0 2 mps 0 0) (mkDepCfgParam1 2 0) 0
  let _ ← sendDepCmd 2 depCmdSetXferRsc 1 0 0
  let _ ← sendDepCmd 3 depCmdSetEpCfg (mkDepCfgParam0 2 mps 1 0) (mkDepCfgParam1 3 0) 0
  let _ ← sendDepCmd 3 depCmdSetXferRsc 1 0 0
  usbWrite32 regDalepena 0x0000000F
  stWrite arena stConfigured 1
  stWrite arena stBulkInBusy 0
  stWrite arena stBulkInRscIdx 0
  bulkInArmMsRef.set 0
  armBulkOut arena

/-! ## 3. USB Descriptors & EP0 Control State Machine -/

private def loadDescriptor (arena : @& Hal.UsbDmaArena) (descType descIdx : UInt64) : BaseIO UInt64 := do
  let spd ← stRead arena stSpeed
  let isSs : Bool := spd >= 4
  if descType == usbDescDevice then
    dmaWrite32 arena (dmaEp0DataBufOff + 0x00) (if isSs then 0x03000112 else 0x02000112)
    dmaWrite32 arena (dmaEp0DataBufOff + 0x04) (if isSs then 0x09000000 else 0x40000000)
    let bid ← stRead arena stBoardId
    dmaWrite32 arena (dmaEp0DataBufOff + 0x08) (if bid == 1 then descDevW2Stallion else descDevW2Komodo)
    dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x02010100
    dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x00000103
    return 18
  else if descType == usbDescBos then
    dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x00160F05
    dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0x02100702
    dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x00000002
    dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x0003100A
    dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x0A01000E
    dmaWrite32 arena (dmaEp0DataBufOff + 0x14) 0x000007FF
    return 22
  else if descType == usbDescDevQual then
    if isSs then return 0
    dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x0200060A
    dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0x40000000
    dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x00000001
    return 10
  else if descType == usbDescConfig || descType == usbDescOtherSpeed then
    if isSs && descType == usbDescConfig then
      dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x002C0209
      dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0xC0000101
      dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x00040932
      dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x51FF0200
      dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x05070201
      dmaWrite32 arena (dmaEp0DataBufOff + 0x14) 0x04000201
      dmaWrite32 arena (dmaEp0DataBufOff + 0x18) 0x00300600
      dmaWrite32 arena (dmaEp0DataBufOff + 0x1C) 0x07000000
      dmaWrite32 arena (dmaEp0DataBufOff + 0x20) 0x00028105
      dmaWrite32 arena (dmaEp0DataBufOff + 0x24) 0x30060004
      dmaWrite32 arena (dmaEp0DataBufOff + 0x28) 0x00000000
      return 44
    let useFs : Bool := if descType == usbDescConfig then spd == 1 else spd != 1
    let w0 : UInt32 := if descType == usbDescConfig then descCfgW0 else 0x00200709
    let w5 : UInt32 := if useFs then 0x00400201 else 0x02000201
    let w7 : UInt32 := if useFs then 0x00004002 else 0x00020002
    dmaWrite32 arena (dmaEp0DataBufOff + 0x00) w0
    dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0xC0000101
    dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x000409FA
    dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x51FF0200
    dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x05070201
    dmaWrite32 arena (dmaEp0DataBufOff + 0x14) w5
    dmaWrite32 arena (dmaEp0DataBufOff + 0x18) 0x81050700
    dmaWrite32 arena (dmaEp0DataBufOff + 0x1C) w7
    return 32
  else if descType == usbDescString then
    if descIdx == 0 then
      dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x04090304
      return 4
    else if descIdx == 1 then
      dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x00530310
      dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0x006C0069
      dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x0020006F
      dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x0053004F
      return 16
    else if descIdx == 2 then
      dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x00530322
      dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0x006C0069
      dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x0020006F
      dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x004C0045
      dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x00200032
      dmaWrite32 arena (dmaEp0DataBufOff + 0x14) 0x006F0043
      dmaWrite32 arena (dmaEp0DataBufOff + 0x18) 0x0073006E
      dmaWrite32 arena (dmaEp0DataBufOff + 0x1C) 0x006C006F
      dmaWrite32 arena (dmaEp0DataBufOff + 0x20) 0x00000065
      return 34
    else if descIdx == 3 then
      let bid ← stRead arena stBoardId
      if bid == 1 then
        dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x0053031A
        dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0x00410054
        dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x004C004C
        dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x004F0049
        dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x002D004E
        dmaWrite32 arena (dmaEp0DataBufOff + 0x14) 0x004C0045
        dmaWrite32 arena (dmaEp0DataBufOff + 0x18) 0x00000032
        return 26
      dmaWrite32 arena (dmaEp0DataBufOff + 0x00) 0x004B0316
      dmaWrite32 arena (dmaEp0DataBufOff + 0x04) 0x004D004F
      dmaWrite32 arena (dmaEp0DataBufOff + 0x08) 0x0044004F
      dmaWrite32 arena (dmaEp0DataBufOff + 0x0C) 0x002D004F
      dmaWrite32 arena (dmaEp0DataBufOff + 0x10) 0x004C0045
      dmaWrite32 arena (dmaEp0DataBufOff + 0x14) 0x00000032
      return 22
    return 0
  return 0

private def startEp0DataIn (arena : @& Hal.UsbDmaArena) (len : UInt64) : BaseIO Unit := do
  dmaSync arena dmaEp0DataBufOff 64
  writeTrb arena dmaEp0TrbOff dmaEp0DataBufOff len trbCtrlData
  let rsc ← startEpXfer arena 1 dmaEp0TrbOff
  stWrite arena stEp0InRscIdx rsc
  stWrite arena stEp0State ep0StateDataIn

private def startEp0DataOut (arena : @& Hal.UsbDmaArena) (len : UInt64) : BaseIO Unit := do
  dmaSync arena dmaEp0DataBufOff 64
  writeTrb arena dmaEp0TrbOff dmaEp0DataBufOff len trbCtrlData
  let _ ← startEpXfer arena 0 dmaEp0TrbOff
  stWrite arena stEp0State ep0StateDataOut

private def handleEp0Setup (arena : @& Hal.UsbDmaArena) : BaseIO Unit := do
  dmaSync arena dmaSetupBufOff 64
  let w0 := (← dmaRead32 arena (dmaSetupBufOff + 0x0)).toUInt64
  let w1 := (← dmaRead32 arena (dmaSetupBufOff + 0x4)).toUInt64
  stWrite arena stSetupCount ((← stRead arena stSetupCount) + 1)
  stWrite arena stLastSetupW0 w0
  let bmReqType := w0 &&& 0xFF
  let bRequest  := (w0 >>> 8) &&& 0xFF
  let wValue    := (w0 >>> 16) &&& 0xFFFF
  let wIndex    := w1 &&& 0xFFFF
  let wLength   := (w1 >>> 16) &&& 0xFFFF
  if ((bmReqType >>> 5) &&& 0x3) != 0 then
    stallAndRestartEp0 arena
    return ()
  if bRequest == usbReqSetAddress then
    let addr := wValue &&& 0x7F
    let dcfg0 ← usbRead32 regDcfg
    usbWrite32 regDcfg ((dcfg0.toUInt64 &&& (0xFFFFFC07 : UInt64)) ||| (addr <<< 3)).toUInt32
    stWrite arena stDevAddr addr
    stWrite arena stEp0State ep0StateWaitStatus2
  else if bRequest == usbReqSetConfiguration then
    let cfgVal := wValue &&& 0xFF
    if cfgVal == 0 then
      unconfigureBulkEndpoints arena
      stWrite arena stEp0State ep0StateWaitStatus2
    else if cfgVal == 1 then
      configureBulkEndpoints arena
      stWrite arena stEp0State ep0StateWaitStatus2
    else
      stallAndRestartEp0 arena
  else if bRequest == usbReqGetDescriptor then
    let avail ← loadDescriptor arena ((wValue >>> 8) &&& 0xFF) (wValue &&& 0xFF)
    if avail == 0 then stallAndRestartEp0 arena
    else startEp0DataIn arena (if avail <= wLength then avail else wLength)
  else if bRequest == usbReqGetConfiguration then
    dmaWrite32 arena dmaEp0DataBufOff (← stRead arena stConfigured).toUInt32
    startEp0DataIn arena (if wLength >= 1 then 1 else wLength)
  else if bRequest == usbReqGetStatus then
    let recip := bmReqType &&& 0x1F
    dmaWrite32 arena dmaEp0DataBufOff (if recip == 0 then 1 else 0)
    startEp0DataIn arena (if wLength <= 2 then wLength else 2)
  else if bRequest == usbReqSetInterface then
    if wIndex == 0 && wValue == 0 then
      ensureBulkOutArmed arena false
      stWrite arena stEp0State ep0StateWaitStatus2
    else stallAndRestartEp0 arena
  else if bRequest == usbReqClearFeature then
    if (bmReqType &&& 0x1F) == 2 && wValue == 0 then
      if wIndex == 0x01 then
        if (← stRead arena stBulkOutActive) != 0 then
          let rOut ← stRead arena stBulkOutRscIdx
          if rOut != 0 then endEpXfer 2 rOut
        let _ ← sendDepCmd 2 depCmdClearStall 0 0 0
        stWrite arena stBulkOutActive 0
        stWrite arena stBulkOutRscIdx 0
        bulkOutArmMsRef.set 0
        if (← stRead arena stConfigured) != 0 then
          armBulkOut arena
      else if wIndex == 0x81 then
        if (← stRead arena stBulkInBusy) != 0 then
          let rIn ← stRead arena stBulkInRscIdx
          if rIn != 0 then endEpXfer 3 rIn
        let _ ← sendDepCmd 3 depCmdClearStall 0 0 0
        stWrite arena stBulkInBusy 0
        stWrite arena stBulkInRscIdx 0
        bulkInArmMsRef.set 0
    stWrite arena stEp0State ep0StateWaitStatus2
  else if bRequest == usbReqSetSel then
    let rxLen := if wLength <= 64 then wLength else 6
    if rxLen > 0 then startEp0DataOut arena rxLen
    else stWrite arena stEp0State ep0StateWaitStatus2
  else if bRequest == usbReqSetIsochDelay then
    stWrite arena stEp0State ep0StateWaitStatus2
  else
    stallAndRestartEp0 arena

private def handleEp0Event (arena : @& Hal.UsbDmaArena) (epnum evType status : UInt64) : BaseIO Unit := do
  let st ← stRead arena stEp0State
  if evType == depEvtXferComplete then
    if epnum == 1 then stWrite arena stEp0InRscIdx 0
    if st == ep0StateSetup && epnum == 0 then handleEp0Setup arena
    else if st == ep0StateDataIn && epnum == 1 then
      stWrite arena stEp0State ep0StateWaitStatus3
    else if st == ep0StateDataOut && epnum == 0 then
      stWrite arena stEp0State ep0StateWaitStatus3
    else
      armEp0Setup arena
  else if evType == depEvtXferNotReady && status == depEvtStatCtrlStat then
    if st == ep0StateWaitStatus2 then
      writeTrb arena dmaEp0TrbOff dmaSetupBufOff 0 trbCtrlStatus2
      let rsc ← startEpXfer arena epnum dmaEp0TrbOff
      if epnum == 1 then stWrite arena stEp0InRscIdx rsc
      stWrite arena stEp0State ep0StateStatusActive
    else if st == ep0StateWaitStatus3 then
      writeTrb arena dmaEp0TrbOff dmaSetupBufOff 0 trbCtrlStatus3
      let rsc ← startEpXfer arena epnum dmaEp0TrbOff
      if epnum == 1 then stWrite arena stEp0InRscIdx rsc
      stWrite arena stEp0State ep0StateStatusActive

private def handleDeviceEvent (arena : @& Hal.UsbDmaArena) (evType : UInt64) : BaseIO Unit := do
  if evType == devEvtReset then
    stWrite arena stResetCount ((← stRead arena stResetCount) + 1)
    let dcfg0 ← usbRead32 regDcfg
    usbWrite32 regDcfg (dcfg0 &&& 0xFFFFFC07)
    stWrite arena stDevAddr 0
    unconfigureBulkEndpoints arena
    let r0 ← stRead arena stEp0InRscIdx
    if r0 != 0 then
      endEpXfer 1 r0
      stWrite arena stEp0InRscIdx 0
    armEp0Setup arena
  else if evType == devEvtConnectDone then
    let spd := (← usbRead32 regDsts).toUInt64 &&& 0x7
    stWrite arena stSpeed spd
    let ep0Mps : UInt64 := if spd == 4 || spd == 5 then 512 else 64
    let p0 := mkDepCfgParam0 0 ep0Mps 0 2
    let _ ← sendDepCmd 0 depCmdSetEpCfg p0 (mkDepCfgParam1 0 1) 0
    let _ ← sendDepCmd 1 depCmdSetEpCfg p0 (mkDepCfgParam1 1 1) 0
    if (← stRead arena stEp0State) != ep0StateSetup then
      armEp0Setup arena
  else if evType == devEvtDisconnect then
    devEvtDisconnRef.set ((← devEvtDisconnRef.get) + 1)
    unconfigureBulkEndpoints arena
    let dcfg0 ← usbRead32 regDcfg
    usbWrite32 regDcfg (dcfg0 &&& 0xFFFFFC07)
    stWrite arena stDevAddr 0
    let r0 ← stRead arena stEp0InRscIdx
    if r0 != 0 then
      endEpXfer 1 r0
      stWrite arena stEp0InRscIdx 0
    armEp0Setup arena
  else if evType == devEvtUlstChng then
    let linkSt := ((← usbRead32 regDsts).toUInt64 >>> 18) &&& 0xF
    if linkSt == 0 then
      ensureBulkOutArmed arena false

private def handleBulkEvent (arena : @& Hal.UsbDmaArena) (epnum evType : UInt64) : BaseIO Unit := do
  if epnum == 2 then
    if evType == depEvtXferComplete then
      dmaSync arena dmaBulkOutTrbOff 64
      let remain := (← dmaRead32 arena (dmaBulkOutTrbOff + 0x8)).toUInt64 &&& 0x00FFFFFF
      let mps ← currentBulkMps arena
      let got := if remain <= mps then mps - remain else 0
      stWrite arena stBulkOutActive 0
      stWrite arena stBulkOutRscIdx 0
      bulkOutArmMsRef.set 0
      if got > 0 then
        dmaSync arena dmaBulkOutBufOff 1024
        stWrite arena stBulkOutLen got
        stWrite arena stBulkOutPos 0
        stWrite arena stBulkOutReady 1
      else
        armBulkOut arena
    else if evType == depEvtXferNotReady then
      ensureBulkOutArmed arena false
  else if epnum == 3 then
    if evType == depEvtXferComplete then
      stWrite arena stBulkInBusy 0
      stWrite arena stBulkInRscIdx 0
      bulkInArmMsRef.set 0

private partial def pollEventsLoop (arena : @& Hal.UsbDmaArena) (fuel : UInt32) (doneCnt : UInt64) : BaseIO UInt64 := do
  if fuel == 0 then return doneCnt
  let cntBytes := (← usbRead32 regGevntcount0).toUInt64 &&& 0xFFFC
  if cntBytes == 0 then return doneCnt
  let off ← stRead arena stEvtOffset
  dmaSync arena (off &&& 0xFFFFFFC0) 64
  let ev ← dmaRead32 arena (dmaEvtBufOff + off)
  stWrite arena stEvtOffset ((off + 4) &&& 0x0FFC)
  usbWrite32 regGevntcount0 4
  stWrite arena stEvtCount ((← stRead arena stEvtCount) + 1)
  if isDeviceEvent ev then
    handleDeviceEvent arena (devEventType ev)
  else if isEpEvent ev then
    let epnum := epEventNum ev
    if epnum <= 1 then handleEp0Event arena epnum (epEventType ev) (epEventStatus ev)
    else if epnum == 2 || epnum == 3 then handleBulkEvent arena epnum (epEventType ev)
  pollEventsLoop arena (fuel - 1) (doneCnt + 1)

/-! ## 4. Hardware Init, Bulk TX/RX, Fastboot Reset & `silo_ctl.py` Console -/

private partial def pollI2cDone (fuel : UInt32) : BaseIO UInt32 := do
  if fuel == 0 then return 0
  let st ← Hal.rd32 (hsi2c6Base + 0x24)
  if (st &&& 0x0F80) != 0 then
    Hal.wr32 (hsi2c6Base + 0x24) st
    return st
  pollI2cDone (fuel - 1)

private def spWrite16 (reg val16 : UInt64) : BaseIO UInt32 := do
  let st0 ← Hal.rd32 (hsi2c6Base + 0x24)
  Hal.wr32 (hsi2c6Base + 0x24) st0
  Hal.wr32 (hsi2c6Base + 0x70) ((max77779SpAddr <<< 10).toUInt32)
  Hal.wr32 (hsi2c6Base + 0x04) 0x00010013
  let ctl0 ← Hal.rd32 (hsi2c6Base + 0x00)
  Hal.wr32 (hsi2c6Base + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089)
  let conf0 ← Hal.rd32 (hsi2c6Base + 0x40)
  Hal.wr32 (hsi2c6Base + 0x40) (conf0 ||| 0x80000000)
  Hal.wr32 (hsi2c6Base + 0x20) 0x0FC3
  Hal.wr32 (hsi2c6Base + 0x44) 0x80020003
  Hal.wr32 (hsi2c6Base + 0x34) (reg &&& 0xFF).toUInt32
  Hal.wr32 (hsi2c6Base + 0x34) (val16 &&& 0xFF).toUInt32
  Hal.wr32 (hsi2c6Base + 0x34) ((val16 >>> 8) &&& 0xFF).toUInt32
  let st ← pollI2cDone 200000
  Hal.wr32 (hsi2c6Base + 0x20) 0
  return st

private def writeMax77779Rsbm (mode : UInt32) : BaseIO Bool := do
  let full : UInt64 := mode.toUInt64 ||| bmsRsbmValid
  let s0 ← spWrite16 0x70 0x0000
  let s1 ← spWrite16 0x80 (full &&& 0xFFFF)
  let s2 ← spWrite16 0x81 ((full >>> 16) &&& 0xFFFF)
  return (s0 &&& 0x0080) != 0 && (s1 &&& 0x0080) != 0 && (s2 &&& 0x0080) != 0

def isVolDownPressed (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then return false
  let gpa4 ← Hal.rd32 gpa4DatAddr
  return (gpa4 &&& gpa4VolDownMask) == 0

def rebootToFastboot (isQemuVirt : Bool) : BaseIO UInt64 := do
  Hal.wdtDisarm
  if isQemuVirt then return 0
  let smcRet ← Hal.smc4Allowlisted false smcCmdPrivReg pmuRebootCmdAddr 1 rebootBootloader.toUInt64
  if smcRet != 0 then
    Hal.wr32 pmuRebootCmdAddr rebootBootloader
  let rsbmOk ← writeMax77779Rsbm rebootBootloader
  if rsbmOk then
    let r1 ← Hal.smc4Allowlisted false psciSystemReset 0 0 0
    let r2 ← Hal.smc4Allowlisted false psciSystemReset2 0 0 0
    return r1 ||| r2
  else
    let r2 ← Hal.smc4Allowlisted false psciSystemReset2 0 0 0
    let r1 ← Hal.smc4Allowlisted false psciSystemReset 0 0 0
    return r2 ||| r1

private partial def zeroDmaWords (arena : @& Hal.UsbDmaArena) (off : UInt64) (rem : UInt32) : BaseIO Unit := do
  if rem == 0 then return ()
  dmaWrite32 arena off 0
  zeroDmaWords arena (off + 4) (rem - 1)

def usbInit (arena : @& Hal.UsbDmaArena) (isQemuVirt isStallion : Bool) : BaseIO UInt64 := do
  zeroDmaWords arena dmaEvtBufOff 1024
  zeroDmaWords arena dmaEp0TrbOff 48
  zeroDmaWords arena 0x1C00 24
  stWrite arena stBoardId (if isStallion then 1 else 0)
  dmaSync arena dmaEvtBufOff dmaEvtBufSize
  if isQemuVirt then
    return 0x5533330A00000000
  let gsnpsid ← usbRead32 regGsnpsid
  if gsnpsid == 0 || gsnpsid == 0xFFFFFFFF then return 0x0000E000

  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuUsbPhyIsol 1 1
  Hal.delayMs 1
  let lc0 ← Hal.rd32 usbconLinkCtrl
  Hal.wr32 usbconLinkCtrl ((lc0 &&& 0xFFFDFFFF) ||| 0x00051FF0)
  let cr0 ← Hal.rd32 usbconClkRst
  Hal.wr32 usbconClkRst (cr0 &&& 0xFFFFFFFC)
  let utmi0 ← Hal.rd32 usbconUtmiCtrl
  Hal.wr32 usbconUtmiCtrl (utmi0 &&& 0xFFFFFFFC)

  let ecmn0 ← Hal.rd32 eusbCmnCtrl
  if gsnpsid != 0x5533330A then
    let erst0 ← Hal.rd32 eusbRstCtrl
    Hal.wr32 eusbRstCtrl (erst0 ||| 0x00000033)
    let c1 := (ecmn0 &&& 0xFFFFFF8E) ||| 0x00000402
    Hal.wr32 eusbCmnCtrl c1
    let p0 ← Hal.rd32 eusbPllCfg0
    Hal.wr32 eusbPllCfg0 ((p0 &&& 0xFFF000FF) ||| 0x00017000)
    let p1 ← Hal.rd32 eusbPllCfg1
    Hal.wr32 eusbPllCfg1 (p1 &&& 0xFFFFF0FF)
    let tse ← Hal.rd32 eusbTestSe
    Hal.wr32 eusbTestSe (tse &&& 0xFFFFFFBF)
    Hal.delayMs 1
    let erst1 ← Hal.rd32 eusbRstCtrl
    Hal.wr32 eusbRstCtrl (erst1 &&& 0xFFFFFFFE)
    Hal.delayMs 1
    Hal.wr32 eusbCmnCtrl (c1 ||| 0x00000001)
    Hal.delayMs 5
    let erst2 ← Hal.rd32 eusbRstCtrl
    Hal.wr32 eusbRstCtrl (erst2 &&& 0xFFFFFFCF)
    Hal.delayMs 2

  let phy2 ← usbRead32 regGusb2phycfg
  usbWrite32 regGusb2phycfg (phy2 &&& 0xFFFFFEBF)
  let phy3 ← usbRead32 regGusb3pipectl
  usbWrite32 regGusb3pipectl (phy3 &&& 0xFFFDFFFF)
  let dctl0 ← usbRead32 regDctl
  usbWrite32 regDctl (dctl0 &&& 0x7FF7FE1F)
  let _ ← pollDstsSetMs dstsDevCtrlHltBit 25
  Hal.delayMs 40

  let dctl1 ← usbRead32 regDctl
  usbWrite32 regDctl ((dctl1 &&& 0x7FF7FE1F) ||| dctlCsftRstBit)
  let rstOk ← pollDctlClearMs dctlCsftRstBit 40
  if rstOk == 0 then
    usbWrite32 regDctl ((← usbRead32 regDctl) &&& 0x3FF7FE1F)
    Hal.delayMs 5

  let gctl0 ← usbRead32 regGctl
  usbWrite32 regGctl ((gctl0 &&& 0xFFFFCFFF) ||| 0x00002000)
  let sbus0 ← usbRead32 regGsbuscfg0
  usbWrite32 regGsbuscfg0 (sbus0 ||| 0x0000000F)

  let staleCnt ← usbRead32 regGevntcount0
  if (staleCnt &&& 0xFFFC) != 0 then
    usbWrite32 regGevntcount0 (staleCnt &&& 0xFFFC)
  let evAddr := arena.dmaBase + dmaEvtBufOff
  usbWrite32 regGevntadrlo0 evAddr.toUInt32
  usbWrite32 regGevntadrhi0 (evAddr >>> 32).toUInt32
  usbWrite32 regGevntsiz0 gevntSizMaskPolled
  usbWrite32 regGevntcount0 0

  let dcfg0 ← usbRead32 regDcfg
  usbWrite32 regDcfg ((dcfg0 &&& 0xFFC1FC00) ||| 0x00080000)
  usbWrite32 regDevten devtenMask

  let rStart ← sendDepCmd 0 depCmdStartCfg 0 0 0
  if (rStart >>> 32) == 0 then return 0x0000E002
  let ep0P0 := mkDepCfgParam0 0 64 0 0
  if (← sendDepCmd 0 depCmdSetEpCfg ep0P0 (mkDepCfgParam1 0 1) 0) >>> 32 == 0 then return 0x0000E003
  if (← sendDepCmd 0 depCmdSetXferRsc 1 0 0) >>> 32 == 0 then return 0x0000E004
  if (← sendDepCmd 1 depCmdSetEpCfg ep0P0 (mkDepCfgParam1 1 1) 0) >>> 32 == 0 then return 0x0000E005
  if (← sendDepCmd 1 depCmdSetXferRsc 1 0 0) >>> 32 == 0 then return 0x0000E006

  usbWrite32 regDalepena 0x00000003
  armEp0Setup arena
  let eutmi ← Hal.rd32 eusbUtmi
  Hal.wr32 eusbUtmi (eutmi ||| 0x00001800)
  let utmi1 ← Hal.rd32 usbconUtmiCtrl
  Hal.wr32 usbconUtmiCtrl (utmi1 ||| 0x00000003)
  let dctl2 ← usbRead32 regDctl
  usbWrite32 regDctl ((dctl2 &&& 0x7FF7FE1F) ||| dctlRunStopBit)
  bulkInArmMsRef.set 0
  usbInitializedRef.set true
  let dsts ← usbRead32 regDsts
  return (gsnpsid.toUInt64 <<< (32 : UInt64)) ||| (dsts.toUInt64 &&& (0x3FFFFFFF : UInt64)) ||| (rstOk <<< (31 : UInt64))

def isUsbInitialized : BaseIO Bool :=
  usbInitializedRef.get

def isUsbSuspended : BaseIO Bool :=
  usbSuspendedRef.get

def isUsbConfigured (arena : @& Hal.UsbDmaArena) : BaseIO Bool := do
  return (← stRead arena stConfigured) != 0

/-- Pure Stage 4 safety guard: USB PHY suspend + `PD_HSI0` off is STRICTLY forbidden
    whenever VBUS is present (or unknown) so USB console/bench stays 100% live! -/
def canSuspendUsbPhy (stage4Enabled vbusPresent : Bool) : Bool :=
  stage4Enabled && !vbusPresent

/-- Stage 4: Suspends eUSB (`0x11110004/0000/0020`), UTMI (`0x11100010`), USBDP (`PMA_LOW_PWR`),
    asserts `pmuUsbPhyIsol (0x15463EB0 = 0)`, and powers off `PD_HSI0 (0x15462A80)` ONLY when
    `!vbusPres`. Fails safe (refuses to suspend) if TCPC VBUS read returns `none`. -/
def suspendUsbIfUnplugged (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO Bool := do
  if ← usbSuspendedRef.get then return true
  let vbusOpt ←
    if isQemuVirt then pure (some false)
    else Power.readTcpcVbus false
  -- Fail-safe: unknown VBUS is treated as plugged in!
  let vbusPres := vbusOpt.getD true
  if !canSuspendUsbPhy true vbusPres then return false
  if isQemuVirt then
    usbSuspendedRef.set true
    usbSuspendCntRef.set ((← usbSuspendCntRef.get) + 1)
    return true
  -- 1. Halt DWC3 device RUN_STOP
  let dctl0 ← Hal.probeRd32 (dwc3Base + regDctl)
  if dctl0 != 0xDEADFA17 then
    let _ ← Hal.probeWr32 (dwc3Base + regDctl) (dctl0 &&& (~~~dctlRunStopBit))
  unconfigureBulkEndpoints arena
  -- 2. eUSB terminate sequence (`phy-exynos-eusb.c:353-360`):
  --    phy_enable=0 (0x11110004), phy_reset=1 (0x11110000), test_iddq=1 (0x11110020 bit 6)
  let ecmn ← Hal.probeRd32 eusbCmnCtrl
  if ecmn != 0xDEADFA17 then
    let _ ← Hal.probeWr32 eusbCmnCtrl (ecmn &&& (~~~eusbPhyEnableBit))
  let erst ← Hal.probeRd32 eusbRstCtrl
  if erst != 0xDEADFA17 then
    let _ ← Hal.probeWr32 eusbRstCtrl (erst ||| eusbPhyResetBit)
  let etst ← Hal.probeRd32 eusbTestSe
  if etst != 0xDEADFA17 then
    let _ ← Hal.probeWr32 eusbTestSe (etst ||| eusbTestIddqBit)
  -- 3. UTMI FORCE_SUSPEND (bit 1) | FORCE_SLEEP (bit 0)
  let utmi ← Hal.probeRd32 usbconUtmiCtrl
  if utmi != 0xDEADFA17 then
    let _ ← Hal.probeWr32 usbconUtmiCtrl (utmi ||| utmiForceSuspendBit ||| utmiForceSleepBit)
  -- 4. USBDP PMA_LOW_PWR (bit 4) on link control if accessible
  let lc ← Hal.probeRd32 usbconLinkCtrl
  if lc != 0xDEADFA17 then
    let _ ← Hal.probeWr32 usbconLinkCtrl (lc ||| usbdpPmaLowPwrBit)
  -- 5. Assert PMU USB PHY isolation (`0x15463EB0 = 0`)
  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuUsbPhyIsol 1 0
  -- 6. Power off `PD_HSI0` (`0x15462A80` bit 0 = 0) and poll status
  let cfg0 ← Hal.probeRd32 pmuPdHsi0Cfg
  if cfg0 != 0xDEADFA17 then
    let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuPdHsi0Cfg 1 0
    for _ in [:2000] do
      let st ← Hal.probeRd32 pmuPdHsi0Status
      if st == 0xDEADFA17 || (st &&& 1) == 0 then break
  usbSuspendedRef.set true
  usbSuspendCntRef.set ((← usbSuspendCntRef.get) + 1)
  return true

/-- Stage 4 wake: powers `PD_HSI0` back on, releases `pmuUsbPhyIsol`, clears UTMI/PMA sleep bits,
    and re-initializes DWC3 gadget console cleanly on VBUS attach or system wake. -/
def resumeUsbIfSuspended (arena : @& Hal.UsbDmaArena) (isQemuVirt isStallion : Bool) : BaseIO Bool := do
  if !(← usbSuspendedRef.get) then return false
  if isQemuVirt then
    usbSuspendedRef.set false
    return true
  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuPdHsi0Cfg 1 1
  for _ in [:5000] do
    let st ← Hal.probeRd32 pmuPdHsi0Status
    if st == 0xDEADFA17 || (st &&& 1) == 1 then break
  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuUsbPhyIsol 1 1
  Hal.delayMs 1
  let lc ← Hal.probeRd32 usbconLinkCtrl
  if lc != 0xDEADFA17 then
    let _ ← Hal.probeWr32 usbconLinkCtrl (lc &&& (~~~usbdpPmaLowPwrBit))
  let utmi ← Hal.probeRd32 usbconUtmiCtrl
  if utmi != 0xDEADFA17 then
    let _ ← Hal.probeWr32 usbconUtmiCtrl (utmi &&& (~~~(utmiForceSuspendBit ||| utmiForceSleepBit)))
  let _ ← usbInit arena false isStallion
  usbSuspendedRef.set false
  return true

def stepVbusHotReplug (prevVbus curVbus : Bool) : UInt8 :=
  if prevVbus && !curVbus then 1
  else if !prevVbus && curVbus then 2
  else 0

def abortStuckBulkIn (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO Unit := do
  if (← stRead arena stBulkInBusy) == 0 then return ()
  if !isQemuVirt then
    let rsc ← stRead arena stBulkInRscIdx
    if rsc != 0 then
      endEpXfer 3 rsc
  stWrite arena stBulkInBusy 0
  stWrite arena stBulkInRscIdx 0
  bulkInArmMsRef.set 0
  txAbortCountRef.set ((← txAbortCountRef.get) + 1)

private def checkVbusHotReplug (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let now ← Hal.timeMs
  let prevPoll ← vbusLastPollMsRef.get
  if prevPoll != 0 && now < prevPoll + 250 then return ()
  vbusLastPollMsRef.set now
  match ← Power.readTcpcVbus false with
  | none => return ()
  | some curVbus =>
    let prevVbus ← vbusLastPresRef.get
    let act := stepVbusHotReplug prevVbus curVbus
    if act != 0 then
      vbusLastPresRef.set curVbus
      if act == 1 then
        devEvtDisconnRef.set ((← devEvtDisconnRef.get) + 1)
        unconfigureBulkEndpoints arena
        let dcfg0 ← usbRead32 regDcfg
        usbWrite32 regDcfg (dcfg0 &&& 0xFFFFFC07)
        stWrite arena stDevAddr 0
        let dctl0 ← usbRead32 regDctl
        usbWrite32 regDctl (dctl0 &&& (~~~dctlRunStopBit))
      else if act == 2 then
        replugCountRef.set ((← replugCountRef.get) + 1)
        let isStallion := (← stRead arena stBoardId) == 1
        let _ ← usbInit arena false isStallion

def usbTxBytes (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) (bs : @& ByteArray) : BaseIO Bool := do
  if isQemuVirt then
    let n := if bs.size <= 512 then bs.size else 512
    for i in [:n] do
      let b := if h : i < bs.size then bs[i] else 0
      Hal.wr8 (arena.dmaBase + dmaBulkInBufOff + i.toUInt64) b
    return true
  if (← stRead arena stConfigured) == 0 then return false
  if (← stRead arena stBulkInBusy) != 0 then
    let _ ← pollEventsLoop arena 8 0
    if (← stRead arena stBulkInBusy) != 0 then return false
  let n := if bs.size == 0 then 0 else if bs.size <= 512 then bs.size else 512
  if n == 0 then return true
  for i in [:n] do
    let b := if h : i < bs.size then bs[i] else 0
    Hal.wr8 (arena.dmaBase + dmaBulkInBufOff + i.toUInt64) b
  dmaSync arena dmaBulkInBufOff 512
  writeTrb arena dmaBulkInTrbOff dmaBulkInBufOff n.toUInt64 trbCtrlNormal
  let rsc ← startEpXfer arena 3 dmaBulkInTrbOff
  stWrite arena stBulkInRscIdx rsc
  stWrite arena stBulkInBusy 1
  bulkInArmMsRef.set (← Hal.timeMs)
  return true

def usbRxByte (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO (Option UInt8) := do
  if (← stRead arena stConfigured) == 0 || (← stRead arena stBulkOutReady) == 0 then return none
  let len ← stRead arena stBulkOutLen
  let pos ← stRead arena stBulkOutPos
  if pos >= len then
    if !isQemuVirt then armBulkOut arena
    else stWrite arena stBulkOutReady 0
    return none
  let raw ← dmaRead32 arena (dmaBulkOutBufOff + (pos &&& 0xFFFFFFFC))
  let b := ((raw.toUInt64 >>> ((pos &&& 3) <<< 3)) &&& 0xFF).toUInt8
  let nextPos := pos + 1
  if nextPos >= len then
    if !isQemuVirt then armBulkOut arena
    else stWrite arena stBulkOutReady 0
  else
    stWrite arena stBulkOutPos nextPos
  return some b

private partial def waitBulkInIdle (arena : @& Hal.UsbDmaArena) (tries : UInt32) : BaseIO Bool := do
  if (← stRead arena stBulkInBusy) == 0 then
    bulkInArmMsRef.set 0
    return true
  if tries == 0 then
    abortStuckBulkIn arena false
    return false
  let _ ← pollEventsLoop arena 256 0
  if (← stRead arena stBulkInBusy) == 0 then
    bulkInArmMsRef.set 0
    return true
  Hal.delayMs 1
  waitBulkInIdle arena (tries - 1)

private partial def usbTxChunkLoop (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (bs : @& ByteArray) (off : Nat) : BaseIO Unit := do
  if off >= bs.size then return ()
  if isQemuVirt then
    let _ ← usbTxBytes arena true bs
    return ()
  if (← stRead arena stConfigured) == 0 then return ()
  if !(← waitBulkInIdle arena 1500) then return ()
  let rem := bs.size - off
  let chunk := if rem <= 512 then rem else 512
  for i in [:chunk] do
    let idx := off + i
    let b := if h : idx < bs.size then bs[idx] else 0
    Hal.wr8 (arena.dmaBase + dmaBulkInBufOff + i.toUInt64) b
  dmaSync arena dmaBulkInBufOff 512
  writeTrb arena dmaBulkInTrbOff dmaBulkInBufOff chunk.toUInt64 trbCtrlNormal
  let rsc ← startEpXfer arena 3 dmaBulkInTrbOff
  stWrite arena stBulkInRscIdx rsc
  if rsc != 0 then
    stWrite arena stBulkInBusy 1
    bulkInArmMsRef.set (← Hal.timeMs)
    let _ ← waitBulkInIdle arena 1500
  usbTxChunkLoop arena isQemuVirt bs (off + chunk)

def usbTxChunked (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) (bs : @& ByteArray) : BaseIO Unit :=
  usbTxChunkLoop arena isQemuVirt bs 0

private partial def usbTxPhysLoop (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (pa len off : UInt64) : BaseIO Unit := do
  if off >= len then return ()
  if isQemuVirt then return ()
  if !(← waitBulkInIdle arena 1500) then return ()
  let rem := len - off
  let chunk : UInt64 := if rem <= 512 then rem else 512
  Hal.memmove (arena.dmaBase + dmaBulkInBufOff) (pa + off) chunk
  dmaSync arena dmaBulkInBufOff 512
  writeTrb arena dmaBulkInTrbOff dmaBulkInBufOff chunk trbCtrlNormal
  let rsc ← startEpXfer arena 3 dmaBulkInTrbOff
  stWrite arena stBulkInRscIdx rsc
  stWrite arena stBulkInBusy 1
  let _ ← waitBulkInIdle arena 1500
  usbTxPhysLoop arena isQemuVirt pa len (off + chunk)

private partial def waitBulkInIdleFast (arena : @& Hal.UsbDmaArena) (deadlineMs : UInt64) : BaseIO Bool := do
  if (← stRead arena stBulkInBusy) == 0 then
    bulkInArmMsRef.set 0
    return true
  for _ in [:256] do
    let _ ← pollEventsLoop arena 256 0
    if (← stRead arena stBulkInBusy) == 0 then
      bulkInArmMsRef.set 0
      return true
  if (← Hal.timeMs) >= deadlineMs then
    abortStuckBulkIn arena false
    return false
  Hal.delayMs 1
  waitBulkInIdleFast arena deadlineMs

def normalizeScreenshotScale (raw : UInt8) : UInt8 :=
  if raw == 1 || raw == 0x31 then 1
  else if raw == 4 || raw == 0x34 then 4
  else 2

def buildScreenshotHeader (w h : UInt16) (scale : UInt8) : ByteArray := Id.run do
  let s := normalizeScreenshotScale scale
  let byteLen : UInt32 := w.toUInt32 * h.toUInt32 * 3
  let mut hdr := ByteArray.emptyWithCapacity 20
  -- "SILOFB01"
  hdr := hdr.push 0x53
  hdr := hdr.push 0x49
  hdr := hdr.push 0x4C
  hdr := hdr.push 0x4F
  hdr := hdr.push 0x46
  hdr := hdr.push 0x42
  hdr := hdr.push 0x30
  hdr := hdr.push 0x31
  -- <HHBBHI: w, h, scale, fmt=1(RGB24), reserved=0, byteLen
  hdr := hdr.push w.toUInt8
  hdr := hdr.push (w >>> 8).toUInt8
  hdr := hdr.push h.toUInt8
  hdr := hdr.push (h >>> 8).toUInt8
  hdr := hdr.push s
  hdr := hdr.push 1
  hdr := hdr.push 0
  hdr := hdr.push 0
  hdr := hdr.push byteLen.toUInt8
  hdr := hdr.push (byteLen >>> 8).toUInt8
  hdr := hdr.push (byteLen >>> 16).toUInt8
  hdr := hdr.push (byteLen >>> 24).toUInt8
  return hdr

private def flushBulkInPkt (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) (pktLen : UInt64) : BaseIO Bool := do
  if pktLen == 0 then return true
  if isQemuVirt then return true
  dmaSync arena dmaBulkInBufOff 512
  writeTrb arena dmaBulkInTrbOff dmaBulkInBufOff pktLen trbCtrlNormal
  let rsc ← startEpXfer arena 3 dmaBulkInTrbOff
  stWrite arena stBulkInRscIdx rsc
  stWrite arena stBulkInBusy 1
  bulkInArmMsRef.set (← Hal.timeMs)
  let deadline := (← Hal.timeMs) + 2500
  waitBulkInIdleFast arena deadline

/-- Streams a framed `SILOFB01` RGB24 screenshot of the live OLED framebuffer over USB Bulk IN
    in 512-byte packets with zero large heap allocations (safe inside the panic loop too). -/
def usbStreamScreenshot (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (fbBase : UInt64) (fbW fbH fbStride : UInt32) (scaleRaw : UInt8) : BaseIO Unit := do
  if !isQemuVirt then
    if (← stRead arena stConfigured) == 0 then return ()
    if !(← waitBulkInIdleFast arena ((← Hal.timeMs) + 2500)) then return ()
  let s := normalizeScreenshotScale scaleRaw
  let s32 := s.toUInt32
  let validFb := fbBase != 0 && fbW > 0 && fbH > 0 && fbStride >= fbW * 4
  let outW : UInt16 := if validFb then (fbW / s32).toUInt16 else 0
  let outH : UInt16 := if validFb then (fbH / s32).toUInt16 else 0
  let hdr := buildScreenshotHeader outW outH s
  let bufBase := arena.dmaBase + dmaBulkInBufOff
  let mut pos : UInt64 := 0
  for hIdx : i in [:hdr.size] do
    Hal.wr8 (bufBase + pos) hdr[i]
    pos := pos + 1
  if !validFb || outW == 0 || outH == 0 then
    let _ ← flushBulkInPkt arena isQemuVirt pos
    return ()
  let s64 := s.toUInt64
  let stride64 := fbStride.toUInt64
  let mut ok := true
  for oy in [:outH.toNat] do
    if !ok then break
    let rowPa := fbBase + (oy.toUInt64 * s64) * stride64
    for ox in [:outW.toNat] do
      let px ← Hal.rd32 (rowPa + (ox.toUInt64 * s64) * 4)
      let r := ((px >>> 16) &&& 0xFF).toUInt8
      let g := ((px >>> 8) &&& 0xFF).toUInt8
      let b := (px &&& 0xFF).toUInt8
      if pos + 3 <= 512 then
        Hal.wr8 (bufBase + pos) r
        Hal.wr8 (bufBase + pos + 1) g
        Hal.wr8 (bufBase + pos + 2) b
        pos := pos + 3
        if pos == 512 then
          if !(← flushBulkInPkt arena isQemuVirt 512) then
            ok := false
            break
          pos := 0
      else
        Hal.wr8 (bufBase + pos) r
        pos := pos + 1
        if pos == 512 then
          if !(← flushBulkInPkt arena isQemuVirt 512) then ok := false; break
          pos := 0
        Hal.wr8 (bufBase + pos) g
        pos := pos + 1
        if pos == 512 then
          if !(← flushBulkInPkt arena isQemuVirt 512) then ok := false; break
          pos := 0
        Hal.wr8 (bufBase + pos) b
        pos := pos + 1
        if pos == 512 then
          if !(← flushBulkInPkt arena isQemuVirt 512) then ok := false; break
          pos := 0
  if ok && pos > 0 then
    let _ ← flushBulkInPkt arena isQemuVirt pos

def uartStreamScreenshot (scratchBase : UInt64)
    (fbBase : UInt64) (fbW fbH fbStride : UInt32) (scaleRaw : UInt8) : BaseIO Unit := do
  let s := normalizeScreenshotScale scaleRaw
  let s32 := s.toUInt32
  let validFb := fbBase != 0 && fbW > 0 && fbH > 0 && fbStride >= fbW * 4
  let outW : UInt16 := if validFb then (fbW / s32).toUInt16 else 0
  let outH : UInt16 := if validFb then (fbH / s32).toUInt16 else 0
  let hdr := buildScreenshotHeader outW outH s
  Console.uartTxBytesRaw scratchBase hdr
  if !validFb || outW == 0 || outH == 0 then return ()
  let s64 := s.toUInt64
  let stride64 := fbStride.toUInt64
  for oy in [:outH.toNat] do
    let rowPa := fbBase + (oy.toUInt64 * s64) * stride64
    for ox in [:outW.toNat] do
      let px ← Hal.rd32 (rowPa + (ox.toUInt64 * s64) * 4)
      let r := ((px >>> 16) &&& 0xFF).toUInt8
      let g := ((px >>> 8) &&& 0xFF).toUInt8
      let b := (px &&& 0xFF).toUInt8
      Console.uartPutByteRaw scratchBase r
      Console.uartPutByteRaw scratchBase g
      Console.uartPutByteRaw scratchBase b

def usbTxPhysMem (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) (pa len : UInt64) : BaseIO Unit :=
  usbTxPhysLoop arena isQemuVirt pa len 0

def handleConsoleCmd (isQemuVirt isStallion : Bool) (faults : UInt64) (cmd : UInt8) : BaseIO String := do
  let board := if isStallion then "stallion" else "komodo"
  if cmd == 0x50 then -- 'P'
    return "PONG board=" ++ board ++ " core=lean-el2-3layer\n"
  else if cmd == 0x3F then -- '?'
    let liveB ← Hal.heapLive
    let peakB ← Hal.heapPeak
    let rep ← replugCountRef.get
    let abt ← txAbortCountRef.get
    let dis ← devEvtDisconnRef.get
    return "HELP cmds=[P,?,V,M,T,u,w,W,S,SM,D,B,BA,b,c,C,x,r,R,k,a,g,L,N,K,p,O,X,GR,GD,GF,GT,GS,GK,GJ,GB,GP,GV,GM,GN,F] board=" ++ board ++
      " faults=" ++ Nat.repr faults.toNat ++
      " usb(replug=" ++ Nat.repr rep.toNat ++ ",disconn=" ++ Nat.repr dis.toNat ++ ",txAbort=" ++ Nat.repr abt.toNat ++ ")" ++
      " heap=" ++ Nat.repr liveB.toNat ++ "/" ++ Nat.repr peakB.toNat ++ "\n"
  else if cmd == 0x56 then -- 'V'
    return "VAULT 3-layer-ct=ON bincheck=STRICT board=" ++ board ++ "\n"
  else if cmd == 0x46 then -- 'F'
    let _ ← rebootToFastboot isQemuVirt
    return "FASTBOOT_REBOOT\n"
  else
    return ""

private partial def usbRxByteTimeout (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (t0 timeoutMs : UInt64) : BaseIO (Option UInt8) := do
  if !isQemuVirt then
    let _ ← pollEventsLoop arena 256 0
    ensureBulkOutArmed arena false
  match ← usbRxByte arena isQemuVirt with
  | some b => return some b
  | none =>
    if (← Hal.timeMs) - t0 >= timeoutMs then return none
    Hal.delayMs 1
    usbRxByteTimeout arena isQemuVirt t0 timeoutMs

def usbRxByteTimeoutPublic (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (t0 timeoutMs : UInt64) : BaseIO (Option UInt8) :=
  usbRxByteTimeout arena isQemuVirt t0 timeoutMs

def pollEventsKeepAlive (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO Unit := do
  if !isQemuVirt then
    let _ ← pollEventsLoop arena 64 0
    ensureBulkOutArmed arena false

def pollEventsAndVbus (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool) : BaseIO Unit := do
  if !isQemuVirt then
    let _ ← pollEventsLoop arena 256 0
    checkVbusHotReplug arena false
    ensureBulkOutArmed arena false
    if (← stRead arena stBulkInBusy) != 0 then
      let armMs ← bulkInArmMsRef.get
      let now ← Hal.timeMs
      if armMs != 0 && now >= armMs + 1500 then
        abortStuckBulkIn arena false

private partial def usbRxExactToMemLoop (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (dstPa rem timeoutMs tLast : UInt64) : BaseIO Bool := do
  if rem == 0 then return true
  if !isQemuVirt then
    let _ ← pollEventsLoop arena 256 0
    ensureBulkOutArmed arena false
  if (← stRead arena stConfigured) != 0 && (← stRead arena stBulkOutReady) != 0 then
    let len ← stRead arena stBulkOutLen
    let pos ← stRead arena stBulkOutPos
    if pos < len then
      let avail := len - pos
      let take := if avail < rem then avail else rem
      Hal.memmove dstPa (arena.dmaBase + dmaBulkOutBufOff + pos) take
      Hal.dcacheCivac dstPa take
      let nextPos := pos + take
      if nextPos >= len then
        if !isQemuVirt then armBulkOut arena
        else stWrite arena stBulkOutReady 0
      else
        stWrite arena stBulkOutPos nextPos
      let now ← Hal.timeMs
      return ← usbRxExactToMemLoop arena isQemuVirt (dstPa + take) (rem - take) timeoutMs now
    else
      if !isQemuVirt then armBulkOut arena
      else stWrite arena stBulkOutReady 0
  let now ← Hal.timeMs
  if now - tLast >= timeoutMs then return false
  usbRxExactToMemLoop arena isQemuVirt dstPa rem timeoutMs tLast

def usbRxExactToMem (arena : @& Hal.UsbDmaArena) (isQemuVirt : Bool)
    (dstPa totalLen timeoutMs : UInt64) : BaseIO Bool := do
  let now ← Hal.timeMs
  usbRxExactToMemLoop arena isQemuVirt dstPa totalLen timeoutMs now

private def receiveEl1Over (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase guestBase : UInt64) : BaseIO (Option (UInt64 × UInt64)) := do
  if guestBase == 0 then return none
  let hdrPa := scratchBase + 0x5800
  if !(← rxExact hdrPa 64 1500) then return none
  let magic ← Hal.rd64LeMem hdrPa
  if magic != 0x46314C454F4C4953 then return none -- "SILOEL1F" LE
  let plen ← Hal.rd64LeMem (hdrPa + 8)
  let ehash ← Hal.rd64LeMem (hdrPa + 16)
  let tag ← Hal.rd64LeMem (hdrPa + 24)
  let maxLen : UInt64 :=
    if tag == 0x3130544C5541564D then 0x00C00000
    else if tag == 0x3130574F4E4E4957 then 0x00C00000
    else 0x00200000
  if plen == 0 || plen > maxLen then return none
  if !(← rxExact guestBase plen 15000) then return none
  let got ← Hal.fnv1a64Mem guestBase plen.toNat
  if got != ehash then return none
  Hal.dcacheCivac guestBase plen
  return some (plen, ehash)

private def receiveWifiJoinOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option (UInt64 × ByteArray × ByteArray)) := do
  let hdrPa := scratchBase + 0x5800
  if !(← rxExact hdrPa 10 1500) then return none
  let devKey ← Hal.rd64LeMem hdrPa
  let ssidLen := (← Hal.rd8 (hdrPa + 8)).toUInt64
  let pskLen  := (← Hal.rd8 (hdrPa + 9)).toUInt64
  if ssidLen == 0 && pskLen == 0 && devKey != 0 then
    Hal.memzero hdrPa 128
    Hal.dmb
    return some (devKey, ByteArray.emptyWithCapacity 0, ByteArray.emptyWithCapacity 0)
  if ssidLen == 0 || ssidLen > 32 || pskLen > 64 then
    Hal.memzero hdrPa 128
    return none
  let bodyPa := hdrPa + 0x10
  if !(← rxExact bodyPa (ssidLen + pskLen) 1500) then
    Hal.memzero hdrPa 128
    return none
  let ssid ← Hal.readBytes bodyPa ssidLen.toUInt32
  let psk ← if pskLen > 0 then Hal.readBytes (bodyPa + ssidLen) pskLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero hdrPa 128
  Hal.dmb
  return some (devKey, ssid, psk)

private def receiveOtaBootBOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (isQemuVirt : Bool) (scratchBase : UInt64) : BaseIO (Option (UInt64 × UInt64 × ByteArray)) := do
  if isQemuVirt then return none
  let hdrPa := scratchBase + 0x5A00
  if !(← rxExact hdrPa 36 2000) then
    Hal.memzero hdrPa 64
    return none
  let imgBytes := (← Hal.rd32LeMem hdrPa).toUInt64
  let expSha ← Hal.readBytes (hdrPa + 4) 32
  Hal.memzero hdrPa 64
  if imgBytes < 8192 || imgBytes > 0x04000000 then return none
  let dstPa : UInt64 := 0xC4000000
  let mut off : UInt64 := 0
  while off < imgBytes do
    let rem := imgBytes - off
    let chunk := if rem > 0x10000 then 0x10000 else rem
    if !(← rxExact (dstPa + off) chunk 15000) then
      return none
    off := off + chunk
  Hal.dcacheClean dstPa imgBytes
  return some (dstPa, imgBytes, expSha)

private def receiveBeeperCfgOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option (UInt32 × UInt16 × ByteArray)) := do
  let hdrPa := scratchBase + 0x5900
  if !(← rxExact hdrPa 8 1500) then return none
  let hostIp ← Hal.rd32LeMem hdrPa
  let port ← Hal.rd16LeMem (hdrPa + 4)
  let tokLen := (← Hal.rd8 (hdrPa + 6)).toUInt64
  if hostIp == 0 || port == 0 || tokLen == 0 || tokLen > 96 then
    Hal.memzero hdrPa 160
    return none
  let bodyPa := hdrPa + 0x10
  if !(← rxExact bodyPa tokLen 1500) then
    Hal.memzero hdrPa 160
    return none
  let tok ← Hal.readBytes bodyPa tokLen.toUInt32
  Hal.memzero hdrPa 160
  Hal.dmb
  return some (hostIp, port, tok)

private def receiveBeeperPubOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option (UInt32 × UInt16 × ByteArray × ByteArray × ByteArray)) := do
  let hdrPa := scratchBase + 0x5900
  if !(← rxExact hdrPa 8 1500) then return none
  let wanIp ← Hal.rd32LeMem hdrPa
  let port ← Hal.rd16LeMem (hdrPa + 4)
  let hostLen := (← Hal.rd8 (hdrPa + 6)).toUInt64
  let tokLen  := (← Hal.rd8 (hdrPa + 7)).toUInt64
  if port == 0 || hostLen == 0 || hostLen > 48 || tokLen == 0 || tokLen > 96 then
    Hal.memzero hdrPa 224
    return none
  let bodyPa := hdrPa + 0x10
  let totalBody := 32 + hostLen + tokLen
  if !(← rxExact bodyPa totalBody 2000) then
    Hal.memzero hdrPa 224
    return none
  let pin ← Hal.readBytes bodyPa 32
  let pubHost ← Hal.readBytes (bodyPa + 32) hostLen.toUInt32
  let tok ← Hal.readBytes (bodyPa + 32 + hostLen) tokLen.toUInt32
  Hal.memzero hdrPa 224
  Hal.dmb
  return some (wanIp, port, pubHost, pin, tok)

private def receiveSipCfgOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option (UInt32 × UInt16)) := do
  let hdrPa := scratchBase + 0x59A0
  if !(← rxExact hdrPa 6 1500) then
    Hal.memzero hdrPa 16
    return none
  let gwIp ← Hal.rd32LeMem hdrPa
  let gwPort ← Hal.rd16LeMem (hdrPa + 4)
  Hal.memzero hdrPa 16
  Hal.dmb
  if gwIp == 0 then return none
  return some (gwIp, gwPort)

structure SipWanCfg where
  mode   : UInt8
  gwIp   : UInt32
  gwPort : UInt16
  host   : ByteArray
  dom    : ByteArray
  user   : ByteArray
  pass   : ByteArray
  pin    : ByteArray

private def receiveSipWanCfgOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option SipWanCfg) := do
  let hdrPa := scratchBase + 0x5A00
  if !(← rxExact hdrPa 12 1500) then
    Hal.memzero hdrPa 384
    return none
  let mode ← Hal.rd8 hdrPa
  let gwIp ← Hal.rd32LeMem (hdrPa + 1)
  let gwPort ← Hal.rd16LeMem (hdrPa + 5)
  let hLen := (← Hal.rd8 (hdrPa + 7)).toUInt64
  let dLen := (← Hal.rd8 (hdrPa + 8)).toUInt64
  let uLen := (← Hal.rd8 (hdrPa + 9)).toUInt64
  let pLen := (← Hal.rd8 (hdrPa + 10)).toUInt64
  let hasPin := (← Hal.rd8 (hdrPa + 11)) != 0
  if hLen > 64 || dLen > 64 || uLen > 64 || pLen > 96 then
    Hal.memzero hdrPa 384
    return none
  let pinBytes : UInt64 := if hasPin then 32 else 0
  let totalBody := pinBytes + hLen + dLen + uLen + pLen
  let bodyPa := hdrPa + 0x10
  if totalBody > 352 || !(← rxExact bodyPa totalBody 2000) then
    Hal.memzero hdrPa 384
    return none
  let pin ← if hasPin then Hal.readBytes bodyPa 32 else pure (ByteArray.emptyWithCapacity 0)
  let host ← if hLen > 0 then Hal.readBytes (bodyPa + pinBytes) hLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  let dom  ← if dLen > 0 then Hal.readBytes (bodyPa + pinBytes + hLen) dLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  let user ← if uLen > 0 then Hal.readBytes (bodyPa + pinBytes + hLen + dLen) uLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  let pass ← if pLen > 0 then Hal.readBytes (bodyPa + pinBytes + hLen + dLen + uLen) pLen.toUInt32 else pure (ByteArray.emptyWithCapacity 0)
  Hal.memzero hdrPa 384
  Hal.dmb
  return some { mode := mode, gwIp := gwIp, gwPort := gwPort, host := host, dom := dom, user := user, pass := pass, pin := pin }

private def receiveMailVaultCfgOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option ByteArray) := do
  let bufPa := scratchBase + 0x5A00
  if !(← rxExact bufPa 2 1500) then
    Hal.memzero bufPa 16
    return none
  let plen := (← Hal.rd16LeMem bufPa).toUInt64
  if plen < 16 || plen > 1500 then
    Hal.memzero bufPa 16
    return none
  if !(← rxExact (bufPa + 16) plen 2500) then
    Hal.memzero bufPa (16 + plen)
    return none
  let blob ← Hal.readBytes (bufPa + 16) plen.toUInt32
  Hal.memzero bufPa (16 + plen)
  Hal.dmb
  return some blob

private def receivePinUnlockOver (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option ByteArray) := do
  let bufPa := scratchBase + 0x5880
  if !(← rxExact bufPa 1 1500) then
    Hal.memzero bufPa 32
    return none
  let plen := (← Hal.rd8 bufPa).toUInt64
  if plen < 4 || plen > 12 then
    Hal.memzero bufPa 32
    return none
  if !(← rxExact (bufPa + 8) plen 1500) then
    Hal.memzero bufPa 32
    return none
  let digits ← Hal.readBytes (bufPa + 8) plen.toUInt32
  Hal.memzero bufPa 32
  Hal.dmb
  return some digits

private def receiveCloudCmdOver (rxTimeout : UInt64 → UInt64 → BaseIO (Option UInt8))
    (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (scratchBase : UInt64) : BaseIO (Option (UInt8 × ByteArray)) := do
  let t0 ← Hal.timeMs
  let some sub ← rxTimeout t0 500 | return none
  if sub == 0x01 || sub == 0x04 then
    return some (sub, ByteArray.emptyWithCapacity 0)
  else if sub == 0x02 then
    let bufPa := scratchBase + 0x5A00
    if !(← rxExact bufPa 2 1500) then
      Hal.memzero bufPa 16
      return none
    let plen := (← Hal.rd16LeMem bufPa).toUInt64
    if plen < 10 || plen > 256 then
      Hal.memzero bufPa 16
      return none
    if !(← rxExact (bufPa + 16) plen 2000) then
      Hal.memzero bufPa (16 + plen)
      return none
    let blob ← Hal.readBytes (bufPa + 16) plen.toUInt32
    Hal.memzero bufPa (16 + plen)
    Hal.dmb
    return some (sub, blob)
  else
    return none

private def dispatchConsoleByte (isQemuVirt isStallion : Bool)
    (scratchBase faults guestBase : UInt64)
    (rxTimeout : UInt64 → UInt64 → BaseIO (Option UInt8))
    (rxExact : UInt64 → UInt64 → UInt64 → BaseIO Bool)
    (txChunked : ByteArray → BaseIO Unit)
    (txScreenshot : UInt64 → UInt32 → UInt32 → UInt32 → UInt8 → BaseIO Unit)
    (txPhysMem : UInt64 → UInt64 → BaseIO Unit)
    (onExtraCmd : UInt8 → BaseIO String)
    (onEl1Loaded : UInt64 → UInt64 → BaseIO String)
    (onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String)
    (onEl1Tap : UInt32 → UInt32 → BaseIO String)
    (onEl1Scroll : UInt64 → BaseIO String)
    (onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String)
    (onSipCfg : UInt32 → UInt16 → BaseIO String)
    (onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String)
    (onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)))
    (onSipWanCfg : SipWanCfg → BaseIO String)
    (onAudioCmd : UInt8 → BaseIO (String × ByteArray))
    (onFatalPanic : BaseIO Unit)
    (onMailVaultCfg : ByteArray → BaseIO String)
    (onEl1Key : UInt64 → UInt64 → BaseIO String)
    (onServiceMaskCmd : String → BaseIO String)
    (onBootSlotInspect : BaseIO String)
    (onOtaBootB : UInt64 → UInt64 → ByteArray → BaseIO (Bool × String))
    (onOtaReboot : BaseIO Unit)
    (onPinUnlock : ByteArray → BaseIO String)
    (onCloudCmd : UInt8 → ByteArray → BaseIO String)
    (sharedBase : UInt64)
    (onQemuHttpBridge : Bool → BaseIO String)
    (onCanaryCmd : UInt8 → ByteArray → BaseIO String)
    (c : UInt8) : BaseIO Unit := do
  if c == 0x50 then -- 'P': stream PONG + full live boot log + <EOF> for silo_ctl.py
    let board := if isStallion then "stallion" else "komodo"
    let hdr := ("PONG board=" ++ board ++ " core=lean-el2-3layer\n").toUTF8
    let logBytes ← Console.readBootLog scratchBase
    let eofTag := "\n<EOF>\n".toUTF8
    txChunked hdr
    txChunked logBytes
    txChunked eofTag
  else if c == 0x47 then -- 'G' ('F' = SILOEL1F, 'T' = tap, 'S' = scroll, 'J' = Wi-Fi join)
    let t0 ← Hal.timeMs
    match ← rxTimeout t0 500 with
    | some 0x46 =>
      match ← receiveEl1Over rxExact scratchBase guestBase with
      | some (plen, ehash) =>
        let msg ← onEl1Loaded plen ehash
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "EL1 FB LOAD: ERR stream/magic/hash\n".toUTF8
    | some 0x54 =>
      let tapBuf := scratchBase + 0x5840
      if ← rxExact tapBuf 4 2000 then
        let x := (← Hal.rd16LeMem tapBuf).toUInt32
        let y := (← Hal.rd16LeMem (tapBuf + 2)).toUInt32
        if (← Oled.isVaultScreenActive) && !isQemuVirt then
          txChunked "VAULT SCREEN: ERR usb_input_locked\n".toUTF8
        else
          let msg ← onEl1Tap x y
          if msg != "" then txChunked msg.toUTF8
      else
        txChunked "EL1 FB TAP: ERR timeout\n".toUTF8
    | some 0x53 =>
      let scrBuf := scratchBase + 0x5848
      if ← rxExact scrBuf 2 2000 then
        let raw := (← Hal.rd16LeMem scrBuf).toUInt64
        if ← Oled.isVaultScreenActive then
          txChunked "VAULT SCREEN: ERR usb_input_locked\n".toUTF8
        else
          let dyU64 : UInt64 := if raw >= 0x8000 then (0 : UInt64) - (65536 - raw) else raw
          let msg ← onEl1Scroll dyU64
          if msg != "" then txChunked msg.toUTF8
      else
        txChunked "EL1 FB SCROLL: ERR timeout\n".toUTF8
    | some 0x4B => -- 'GK': <u16_le len (1..32)><UTF-8/control bytes>
      let hdrBuf := scratchBase + 0x5850
      if ← rxExact hdrBuf 2 2000 then
        let klen := (← Hal.rd16LeMem hdrBuf).toUInt64
        if klen >= 1 && klen <= 32 then
          let keyBuf := scratchBase + 0x5858
          Hal.memzero keyBuf 32
          if ← rxExact keyBuf klen 2000 then
            if ← Oled.isVaultScreenActive then
              Hal.memzero keyBuf 32
              txChunked "VAULT SCREEN: ERR usb_input_locked\n".toUTF8
            else
              let msg ← onEl1Key keyBuf klen
              if msg != "" then txChunked msg.toUTF8
          else
            txChunked "EL1 FB KEY: ERR timeout\n".toUTF8
        else
          txChunked "EL1 FB KEY: ERR len\n".toUTF8
      else
        txChunked "EL1 FB KEY: ERR timeout\n".toUTF8
    | some 0x4A =>
      match ← receiveWifiJoinOver rxExact scratchBase with
      | some (devKey, ssid, psk) =>
        let msg ← onWifiJoin devKey ssid psk
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "WIFI JOIN: ERR stream/args\n".toUTF8
    | some 0x42 =>
      match ← receiveBeeperCfgOver rxExact scratchBase with
      | some (hostIp, port, tok) =>
        let msg ← onBeeperCfg hostIp port tok
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "BEEPER CFG: ERR stream/args\n".toUTF8
    | some 0x50 =>
      match ← receiveBeeperPubOver rxExact scratchBase with
      | some (wanIp, port, pubHost, pin, tok) =>
        let msg ← onBeeperPubCfg wanIp port pubHost pin tok
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "BEEPER PUB: ERR stream/args\n".toUTF8
    | some 0x56 =>
      match ← receiveSipCfgOver rxExact scratchBase with
      | some (gwIp, gwPort) =>
        let msg ← onSipCfg gwIp gwPort
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "SIP CFG: ERR stream/args\n".toUTF8
    | some 0x43 =>
      let t1 ← Hal.timeMs
      let sub := match ← rxTimeout t1 300 with
        | some s => s
        | none => 0
      let (hdr, optMem) ← onCamCap sub
      if hdr != "" then txChunked hdr.toUTF8
      match optMem with
      | some (pa, len) => txPhysMem pa len
      | none => pure ()
    | some 0x57 =>
      match ← receiveSipWanCfgOver rxExact scratchBase with
      | some cfg =>
        let msg ← onSipWanCfg cfg
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "SIP WAN: ERR stream/args\n".toUTF8
    | some 0x41 =>
      match ← rxTimeout t0 500 with
      | some sub =>
        let (hdr, blob) ← onAudioCmd sub
        if hdr != "" then txChunked hdr.toUTF8
        if blob.size > 0 then txChunked blob
      | none =>
        txChunked "AUDIO DUMP: ERR sub timeout\n".toUTF8
    | some 0x52 => -- 'GR' + optional 1-byte scale in {1, 2, 4} (default 2)
      let t1 ← Hal.timeMs
      let rawScale := match ← rxTimeout t1 20 with
        | some s => s
        | none => 2
      if ← Oled.isVaultScreenActive then
        txChunked "VAULT SCREEN: ERR usb_locked\n".toUTF8
      else
        let scale := normalizeScreenshotScale rawScale
        match ← Oled.activeSurfaceRef.get with
        | some surf => txScreenshot surf.fbBase surf.width surf.height surf.stride scale
        | none => txScreenshot 0 0 0 0 scale
    | some 0x4D => -- 'GM': MailVault v3 SMVC provisioning into CapBroker policy + VaultStore
      match ← receiveMailVaultCfgOver rxExact scratchBase with
      | some blob =>
        let msg ← onMailVaultCfg blob
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "MV CFG: ERR stream/len\n".toUTF8
    | some 0x44 => -- 'GD' \x01 = deliberate fatal panic trigger
      let t1 ← Hal.timeMs
      match ← rxTimeout t1 200 with
      | some 0x01 =>
        txChunked "PANIC_TRIGGER: GD\\x01\n".toUTF8
        onFatalPanic
      | _ =>
        txChunked "PANIC_TRIGGER: ERR arg\n".toUTF8
    | some 0x4E => -- 'GN': Modem Canary / AIMS / Native SMS / eUICC (0=status, 1=selftest, 2=drill, 3=send_sms, 4=dial, 5=euicc_probe)
      let t1 ← Hal.timeMs
      let sub : UInt8 := match ← rxTimeout t1 150 with
        | some s => s
        | none => 0
      let mut argBytes := ByteArray.emptyWithCapacity 0
      if sub == (3 : UInt8) || sub == (4 : UInt8) || sub == (7 : UInt8) || sub == (8 : UInt8) then
        let lenPa := scratchBase + 0x2000
        if ← rxExact lenPa 2 1000 then
          let dlen := (← Hal.rd8 lenPa).toUInt16 ||| ((← Hal.rd8 (lenPa + 1)).toUInt16 <<< 8)
          if dlen > 0 && dlen <= 220 then
            if ← rxExact (lenPa + 2) dlen.toUInt64 2000 then
              argBytes ← Hal.readBytes (lenPa + 2) dlen.toUInt32
      let msg ← onCanaryCmd sub argBytes
      if msg != "" then txChunked msg.toUTF8
    | some 0x4F => -- 'GO': USB-C fallback fail-closed boot_b OTA (<u32 len><32B sha256><image>)
      match ← receiveOtaBootBOver rxExact isQemuVirt scratchBase with
      | some (srcPa, imgBytes, expSha) =>
        let (ok, msg) ← onOtaBootB srcPa imgBytes expSha
        if msg != "" then txChunked msg.toUTF8
        if ok then
          Hal.delayMs 200
          onOtaReboot
      | none =>
        txChunked "ERR OTA stream/args\n".toUTF8
    | some 0x55 => -- 'GU': Boot/NV2 PIN unlock or init (<u8 len (4..12)><ASCII digits>)
      match ← receivePinUnlockOver rxExact scratchBase with
      | some digits =>
        let msg ← onPinUnlock digits
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "PIN UNLOCK: ERR stream/len\n".toUTF8
    | some 0x59 => -- 'GY': Cloud backup control (0x01=status/pubkey, 0x02=provision, 0x04=clear; SILO_NV2 stays local-only)
      match ← receiveCloudCmdOver rxTimeout rxExact scratchBase with
      | some (sub, blob) =>
        let msg ← onCloudCmd sub blob
        if msg != "" then txChunked msg.toUTF8
      | none =>
        txChunked "CLOUD: ERR stream/sub\n".toUTF8
    | some 0x48 => -- 'GH': Read-only live EL1 UI Hit-Tree JSON dump from sharedBase + 0x00160000 ("SHT1")
      let mut hdr := ByteArray.emptyWithCapacity 8
      hdr := hdr.push 0x53 |>.push 0x48 |>.push 0x54 |>.push 0x31 -- "SHT1"
      if sharedBase != 0 then
        let htBase := sharedBase + 0x00160000
        Hal.dcacheCivac htBase 64
        let mag ← Hal.rd32LeMem htBase
        let htLen ← Hal.rd32LeMem (htBase + 4)
        if mag == 0x31544853 && htLen > 0 && htLen <= 122880 then
          Hal.dcacheCivac (htBase + 8) htLen.toUInt64
          hdr := hdr.push (htLen &&& 0xFF).toUInt8
            |>.push ((htLen >>> 8) &&& 0xFF).toUInt8
            |>.push ((htLen >>> 16) &&& 0xFF).toUInt8
            |>.push ((htLen >>> 24) &&& 0xFF).toUInt8
          txChunked hdr
          txPhysMem (htBase + 8) htLen.toUInt64
        else
          hdr := hdr.push 0 |>.push 0 |>.push 0 |>.push 0
          txChunked hdr
      else
        hdr := hdr.push 0 |>.push 0 |>.push 0 |>.push 0
        txChunked hdr
    | some 0x51 => -- 'GQ': QEMU-only host HTTP bridge toggle (0x01=ON, 0x00=OFF)
      let t1 ← Hal.timeMs
      match ← rxTimeout t1 200 with
      | some sub =>
        if isQemuVirt then
          let msg ← onQemuHttpBridge (sub == 1)
          if msg != "" then txChunked msg.toUTF8
        else
          txChunked "QHTTP: ERR hw_disabled\n".toUTF8
      | none =>
        txChunked "QHTTP: ERR arg\n".toUTF8
    | _ => pure ()
  else if c == 0x53 then -- 'S' (bare 'S' = Wi-Fi EScan; "SM" / "SM <hex>" = ServiceManager hwServiceMask)
    let t0 ← Hal.timeMs
    match ← rxTimeout t0 80 with
    | some 0x4D => -- 'M' -> read optional hex argument until CR/LF or 60ms idle
      let mut chars : List Char := []
      for _ in [:16] do
        match ← rxTimeout (← Hal.timeMs) 60 with
        | none => break
        | some b =>
          if b == 0x0A || b == 0x0D then break
          chars := Char.ofNat b.toNat :: chars
      let reply ← onServiceMaskCmd (String.ofList chars.reverse)
      if reply != "" then txChunked reply.toUTF8
    | _ =>
      let extra ← onExtraCmd c
      if extra != "" then txChunked extra.toUTF8
  else if c == 0x42 then -- 'B' (bare 'B' = Beeper sync; "BA" = read-only A/B misc BCB inspect)
    let t0 ← Hal.timeMs
    match ← rxTimeout t0 80 with
    | some 0x41 => -- 'A' -> read-only misc BCB inspect (ZERO writes)
      let reply ← onBootSlotInspect
      if reply != "" then txChunked reply.toUTF8
    | _ =>
      let extra ← onExtraCmd c
      if extra != "" then txChunked extra.toUTF8
  else if c == 0x58 then -- 'X': deliberate fatal panic trigger
    txChunked "PANIC_TRIGGER: X\n".toUTF8
    onFatalPanic
  else
    let reply ← handleConsoleCmd isQemuVirt isStallion faults c
    if reply != "" then
      txChunked reply.toUTF8
    else
      let extra ← onExtraCmd c
      if extra != "" then
        txChunked extra.toUTF8

def pollConsoleOnce (arena : @& Hal.UsbDmaArena) (isQemuVirt isStallion : Bool)
    (scratchBase faults : UInt64)
    (guestBase : UInt64 := 0)
    (onExtraCmd : UInt8 → BaseIO String := fun _ => pure "")
    (onEl1Loaded : UInt64 → UInt64 → BaseIO String := fun _ _ => pure "")
    (onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String := fun _ _ _ => pure "")
    (onEl1Tap : UInt32 → UInt32 → BaseIO String := fun _ _ => pure "")
    (onEl1Scroll : UInt64 → BaseIO String := fun _ => pure "")
    (onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String := fun _ _ _ => pure "")
    (onSipCfg : UInt32 → UInt16 → BaseIO String := fun _ _ => pure "")
    (onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String := fun _ _ _ _ _ => pure "")
    (onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)) := fun _ => pure ("", none))
    (onSipWanCfg : SipWanCfg → BaseIO String := fun _ => pure "")
    (onAudioCmd : UInt8 → BaseIO (String × ByteArray) := fun _ => pure ("", ByteArray.emptyWithCapacity 0))
    (onFatalPanic : BaseIO Unit := pure ())
    (onMailVaultCfg : ByteArray → BaseIO String := fun _ => pure "")
    (onEl1Key : UInt64 → UInt64 → BaseIO String := fun _ _ => pure "")
    (onServiceMaskCmd : String → BaseIO String := fun _ => pure "")
    (onBootSlotInspect : BaseIO String := pure "")
    (onOtaBootB : UInt64 → UInt64 → ByteArray → BaseIO (Bool × String) := fun _ _ _ => pure (false, "ERR OTA unsupported\n"))
    (onOtaReboot : BaseIO Unit := pure ())
    (onPinUnlock : ByteArray → BaseIO String := fun _ => pure "PIN UNLOCK: ERR unsupported\n")
    (onCloudCmd : UInt8 → ByteArray → BaseIO String := fun _ _ => pure "CLOUD: ERR unsupported\n")
    (sharedBase : UInt64 := 0)
    (onQemuHttpBridge : Bool → BaseIO String := fun _ => pure "QHTTP: ERR unsupported\n")
    (onCanaryCmd : UInt8 → ByteArray → BaseIO String := fun _ _ => pure "CANARY: ERR unsupported\n") : BaseIO Unit := do
  if !isQemuVirt then
    let _ ← pollEventsLoop arena 256 0
    checkVbusHotReplug arena false
    ensureBulkOutArmed arena false
    if (← stRead arena stBulkInBusy) != 0 then
      let armMs ← bulkInArmMsRef.get
      let now ← Hal.timeMs
      if armMs != 0 && now >= armMs + 1500 then
        abortStuckBulkIn arena false
  match ← usbRxByte arena isQemuVirt with
  | none => return ()
  | some c =>
    dispatchConsoleByte isQemuVirt isStallion scratchBase faults guestBase
      (usbRxByteTimeout arena isQemuVirt)
      (usbRxExactToMem arena isQemuVirt)
      (usbTxChunked arena isQemuVirt)
      (usbStreamScreenshot arena isQemuVirt)
      (usbTxPhysMem arena isQemuVirt)
      onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg
      onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd onFatalPanic onMailVaultCfg onEl1Key onServiceMaskCmd onBootSlotInspect onOtaBootB onOtaReboot onPinUnlock onCloudCmd sharedBase onQemuHttpBridge onCanaryCmd c

def pollUartConsoleOnce (isStallion : Bool)
    (scratchBase faults : UInt64)
    (guestBase : UInt64 := 0)
    (onExtraCmd : UInt8 → BaseIO String := fun _ => pure "")
    (onEl1Loaded : UInt64 → UInt64 → BaseIO String := fun _ _ => pure "")
    (onWifiJoin : UInt64 → ByteArray → ByteArray → BaseIO String := fun _ _ _ => pure "")
    (onEl1Tap : UInt32 → UInt32 → BaseIO String := fun _ _ => pure "")
    (onEl1Scroll : UInt64 → BaseIO String := fun _ => pure "")
    (onBeeperCfg : UInt32 → UInt16 → ByteArray → BaseIO String := fun _ _ _ => pure "")
    (onSipCfg : UInt32 → UInt16 → BaseIO String := fun _ _ => pure "")
    (onBeeperPubCfg : UInt32 → UInt16 → ByteArray → ByteArray → ByteArray → BaseIO String := fun _ _ _ _ _ => pure "")
    (onCamCap : UInt8 → BaseIO (String × Option (UInt64 × UInt64)) := fun _ => pure ("", none))
    (onSipWanCfg : SipWanCfg → BaseIO String := fun _ => pure "")
    (onAudioCmd : UInt8 → BaseIO (String × ByteArray) := fun _ => pure ("", ByteArray.emptyWithCapacity 0))
    (onFatalPanic : BaseIO Unit := pure ())
    (onMailVaultCfg : ByteArray → BaseIO String := fun _ => pure "")
    (onEl1Key : UInt64 → UInt64 → BaseIO String := fun _ _ => pure "")
    (onServiceMaskCmd : String → BaseIO String := fun _ => pure "")
    (onBootSlotInspect : BaseIO String := pure "")
    (onOtaBootB : UInt64 → UInt64 → ByteArray → BaseIO (Bool × String) := fun _ _ _ => pure (false, "ERR OTA unsupported\n"))
    (onOtaReboot : BaseIO Unit := pure ())
    (onPinUnlock : ByteArray → BaseIO String := fun _ => pure "PIN UNLOCK: ERR unsupported\n")
    (onCloudCmd : UInt8 → ByteArray → BaseIO String := fun _ _ => pure "CLOUD: ERR unsupported\n")
    (sharedBase : UInt64 := 0)
    (onQemuHttpBridge : Bool → BaseIO String := fun _ => pure "QHTTP: ERR unsupported\n")
    (onCanaryCmd : UInt8 → ByteArray → BaseIO String := fun _ _ => pure "CANARY: ERR unsupported\n") : BaseIO Unit := do
  match ← Console.uartRxByte? scratchBase with
  | none => return ()
  | some c =>
    dispatchConsoleByte true isStallion scratchBase faults guestBase
      (Console.uartRxByteTimeout? scratchBase)
      (Console.uartRxExactToMem scratchBase)
      (Console.uartTxBytesRaw scratchBase)
      (uartStreamScreenshot scratchBase)
      (fun pa len => do
        for i in [:len.toNat] do
          Console.uartPutByteRaw scratchBase (← Hal.rd8 (pa + i.toUInt64)))
      onExtraCmd onEl1Loaded onWifiJoin onEl1Tap onEl1Scroll onBeeperCfg onSipCfg
      onBeeperPubCfg onCamCap onSipWanCfg onAudioCmd onFatalPanic onMailVaultCfg onEl1Key onServiceMaskCmd onBootSlotInspect onOtaBootB onOtaReboot onPinUnlock onCloudCmd sharedBase onQemuHttpBridge onCanaryCmd c

/-! ## 5. Self-Test (QEMU & Hardware) -/

def selfTestUsb (isQemuVirt isStallion : Bool) (scratchBase : UInt64) : BaseIO Bool := do
  let arena ← if isQemuVirt then pure (Hal.mintQemuUsbDmaArena ()) else Hal.mintHwUsbDmaArena
  let initWord ← usbInit arena true isStallion
  let decOk := isDeviceEvent 0x00000101 && devEventType 0x00000201 == 2 &&
               isEpEvent 0x00002046 && epEventNum 0x00002046 == 3

  -- Inject synthetic Bulk OUT packet "P?VF" into DMA arena and verify command dispatch + TX buffer
  stWrite arena stConfigured 1
  dmaWrite32 arena dmaBulkOutBufOff 0x46563F50 -- 'P', '?', 'V', 'F' LE
  stWrite arena stBulkOutLen 4
  stWrite arena stBulkOutPos 0
  stWrite arena stBulkOutReady 1

  let b0 ← usbRxByte arena true
  let rP ← match b0 with | some c => handleConsoleCmd true isStallion 0 c | none => pure ""
  let _ ← usbTxBytes arena true rP.toUTF8
  let txMagic ← dmaRead32 arena dmaBulkInBufOff

  let b1 ← usbRxByte arena true
  let rHelp ← match b1 with | some c => handleConsoleCmd true isStallion 0 c | none => pure ""
  let b2 ← usbRxByte arena true
  let rVault ← match b2 with | some c => handleConsoleCmd true isStallion 0 c | none => pure ""
  let b3 ← usbRxByte arena true
  let rFast ← match b3 with | some c => handleConsoleCmd true isStallion 0 c | none => pure ""

  -- Verify multi-byte usbRxExactToMem stream copy in synthetic QEMU DMA ring
  dmaWrite32 arena (dmaBulkOutBufOff + 0) 0x46314C45
  dmaWrite32 arena (dmaBulkOutBufOff + 4) 0x11223344
  dmaWrite32 arena (dmaBulkOutBufOff + 8) 0xAABBCCDD
  stWrite arena stBulkOutLen 12
  stWrite arena stBulkOutPos 0
  stWrite arena stBulkOutReady 1
  let dstTest := scratchBase + 0x6000
  let rxExactOk ← usbRxExactToMem arena true dstTest 12 100
  let rxTail ← Hal.rd32 (dstTest + 8)

  stWrite arena stBulkInBusy 1
  abortStuckBulkIn arena true
  let abortOk := (← stRead arena stBulkInBusy) == 0 && (← txAbortCountRef.get) >= 1
  txAbortCountRef.set 0
  let vbusOk :=
    stepVbusHotReplug true false == 1 &&
    stepVbusHotReplug false true == 2 &&
    stepVbusHotReplug true true == 0 &&
    !canSuspendUsbPhy false false &&
    !canSuspendUsbPhy true true &&
    !canSuspendUsbPhy false true &&
    canSuspendUsbPhy true false

  -- Verify GR framebuffer screenshot header + BGRA->RGB24 downsample (16x8 scale=2 -> 8x4 RGB24)
  let grFbPa := scratchBase + 0x6400
  for py in [:8] do
    for px in [:16] do
      let col : UInt32 := if px == 0 && py == 0 then 0xFF22D3EE
                          else if px == 2 && py == 0 then 0xFFEF4444
                          else 0xFF112233
      Hal.wr32 (grFbPa + (py.toUInt64 * 64) + (px.toUInt64 * 4)) col
  usbStreamScreenshot arena true grFbPa 16 8 64 2
  let grMagic0 ← dmaRead32 arena dmaBulkInBufOff
  let grMagic1 ← dmaRead32 arena (dmaBulkInBufOff + 4)
  let grWh ← dmaRead32 arena (dmaBulkInBufOff + 8)
  let grMeta ← dmaRead32 arena (dmaBulkInBufOff + 12)
  let grLen ← dmaRead32 arena (dmaBulkInBufOff + 16)
  let grPx0R ← Hal.rd8 (arena.dmaBase + dmaBulkInBufOff + 20)
  let grPx0G ← Hal.rd8 (arena.dmaBase + dmaBulkInBufOff + 21)
  let grPx0B ← Hal.rd8 (arena.dmaBase + dmaBulkInBufOff + 22)
  let grPx1R ← Hal.rd8 (arena.dmaBase + dmaBulkInBufOff + 23)
  let grPx1G ← Hal.rd8 (arena.dmaBase + dmaBulkInBufOff + 24)
  let grPx1B ← Hal.rd8 (arena.dmaBase + dmaBulkInBufOff + 25)
  let grOk :=
    grMagic0 == 0x4F4C4953 && grMagic1 == 0x31304246 && -- "SILOFB01"
    grWh == 0x00040008 && -- w=8, h=4
    grMeta == 0x00000102 && -- scale=2, fmt=1, reserved=0
    grLen == 96 &&
    grPx0R == 0x22 && grPx0G == 0xD3 && grPx0B == 0xEE &&
    grPx1R == 0xEF && grPx1G == 0x44 && grPx1B == 0x44

  let ok := (initWord >>> 32) == 0x5533330A && decOk &&
            txMagic == 0x474E4F50 && -- "PONG" LE
            rHelp.startsWith "HELP " && rVault.startsWith "VAULT " && rFast == "FASTBOOT_REBOOT\n" &&
            rxExactOk && rxTail == 0xAABBCCDD && abortOk && vbusOk && grOk
  Console.puts scratchBase "QEMU Usb        : "
  if ok then Console.println scratchBase "PASS (DWC3/EP0/P-?-V-F/GR)"
  else Console.println scratchBase "FAIL"
  return ok

end Usb

end SiloEl2
