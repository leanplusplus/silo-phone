import SiloEl2.Hal
import SiloEl2.Console

/-! Pure Lean 4 Pixel 10a (`stallion`) FocalTech `FT3683U` Touch + Exynos ACPM Power-On Driver.

- Owns `Hal.SpiTouchBus` (`@*`) covering SPI20 (`0x111D0000`) and GPIO reset/INT lines.
- Powers on `S2MPG14 LDO4M` (3.3 V) & `LDO25M` (1.8 V) via ACPM mailbox (`0x15110000`) +
  APM SRAM (`0x15700000`) and ungates `CMU_HSI0 USI2_HSI0` clocks on real hardware.
- Includes Kermit CRC-16 + `FT3683U` frame decoding with `by decide` proofs and
  `ln_uk_ui_ring` (`sharedBase + 0x1000`) SPSC event pushing.
-/

namespace SiloEl2

namespace Touch

def spi20Base      : UInt64 := 0x111D0000
def regChCfg       : UInt64 := 0x00
def regModeCfg     : UInt64 := 0x08
def regSlaveSel    : UInt64 := 0x0C
def regIntEn       : UInt64 := 0x10
def regStatus      : UInt64 := 0x14
def regTxData      : UInt64 := 0x18
def regRxData      : UInt64 := 0x1C
def regPacketCnt   : UInt64 := 0x20
def regPendingClr  : UInt64 := 0x24
def regSwapCfg     : UInt64 := 0x28
def regFbClk       : UInt64 := 0x2C
def regUsiCon      : UInt64 := 0xC4

def gpioGpp1Con    : UInt64 := 0x10840020 -- TS1_RESET_L = GPP1[1]
def gpioGpp1Dat    : UInt64 := 0x10840024
def gpioGpn0Con    : UInt64 := 0x15060000 -- TS1_INT_L   = GPN0[0]
def gpioGpn0Dat    : UInt64 := 0x15060004

def stallionWidth  : UInt64 := 1080
def stallionHeight : UInt64 := 2424

def ftsReadCmdCrc    : UInt64 := 0xA0
def ftsReadCmdRaw    : UInt64 := 0x80
def ftsWriteCmdCrc   : UInt64 := 0x20
def ftsWriteCmdRaw   : UInt64 := 0x00
def ftsCmdTouch      : UInt64 := 0x01
def ftsRegChipIdH    : UInt64 := 0xA3
def ftsRegChipIdL    : UInt64 := 0x9F
def ftsRegFwMajor    : UInt64 := 0xA6
def ftsRegPowerMode  : UInt64 := 0xA5
def ftsPowerModeAct  : UInt64 := 0x00
def ftsPowerModeSlp  : UInt64 := 0x03

initialize touchSleepingRef      : IO.Ref Bool   ← IO.mkRef false
initialize touchLastSleepRespRef : IO.Ref UInt64 ← IO.mkRef 0
initialize touchLastWakeRespRef  : IO.Ref UInt64 ← IO.mkRef 0

def uiRingOff      : UInt64 := 0x1000
def uiRingCap      : UInt32 := 32
def uiEvTap        : UInt32 := 1
def uiEvScroll     : UInt32 := 2

def mkStallionTouchBus (_ : Unit := ()) : @* Hal.SpiTouchBus :=
  Hal.mintTensorG4SpiTouchBus ()

/-! ## 1. ACPM Mailbox + S2MPG14 + CMU_HSI0 Constants & Formal Proofs -/

def acpmMboxBase       : UInt64 := 0x15110000
def mboxApIntcr        : UInt64 := 0x0024
def mboxApIntmr        : UInt64 := 0x0028
def mboxApIntsr        : UInt64 := 0x002C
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

def acpmMfdIpcChannel  : UInt64 := 2
def mfdFuncRead        : UInt64 := 0
def mfdFuncUpdate      : UInt64 := 2
def s2mpg14SpeedyCh    : UInt64 := 0
def s2mpg14TypePm      : UInt64 := 0x01
def s2mpg14RegL4mCtrl  : UInt64 := 0x2E
def s2mpg14RegL25mCtrl : UInt64 := 0x43
def s2mpg14VselMask    : UInt64 := 0x3F
def s2mpg14EnableMask  : UInt64 := 0x80
def s2mpg14L4mVsel3v3  : UInt64 := 0x3C
def s2mpg14L25mVsel1v8 : UInt64 := 0x2C

def cmuHsi0MuxUsi2     : UInt64 := 0x1100101C
def cmuHsi0DivUsi2     : UInt64 := 0x1100181C
def cmuHsi0GatRstUsi2  : UInt64 := 0x110020BC
def cmuHsi0GatIpUsi2   : UInt64 := 0x110020FC
def cmuHsi0GatPcUsi2   : UInt64 := 0x11002100
def cmuHsi0GatUsi2     : UInt64 := 0x11002120
def cmuHsi0QchUsi2     : UInt64 := 0x110030CC
def sysregHsi0Usi2     : UInt64 := 0x1102101C
def spi20UsiCon        : UInt64 := 0x111D00C4

private def errTag     : UInt64 := 0xDEAD000000000000

def packMfdCmd0 (seqNum pmicCh slaveType reg : UInt64) : UInt64 :=
  ((seqNum &&& 0x3F) <<< 16) ||| ((pmicCh &&& 0x0F) <<< 12) |||
  ((slaveType &&& 0x0F) <<< 8) ||| (reg &&& 0xFF)

def packMfdUpdateCmd1 (val mask : UInt64) : UInt64 :=
  mfdFuncUpdate ||| ((val &&& 0xFF) <<< 8) ||| ((mask &&& 0xFF) <<< 16)

@[inline] def unpackMfdDest (respCmd1 : UInt64) : UInt64 := (respCmd1 >>> 8) &&& 0xFF
@[inline] def unpackMfdRet (respCmd1 : UInt64) : UInt64 := (respCmd1 >>> 24) &&& 0xFF

theorem packMfdCmd0_ldo4m :
    packMfdCmd0 1 s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL4mCtrl = 0x0001012E := by
  decide

theorem packMfdUpdateCmd1_ldo4m :
    packMfdUpdateCmd1 s2mpg14L4mVsel3v3 s2mpg14VselMask = 0x003F3C02 := by
  decide

/-! ## 2. Pure Kermit CRC-16 & `FT3683U` Touch Frame Decoder + Proofs -/

private def crcKermitStep (c : UInt64) : UInt64 :=
  (if (c &&& 1) != 0 then (c >>> 1) ^^^ 0x8408 else (c >>> 1)) &&& 0xFFFF

def crcKermitByte (crc b : UInt64) : UInt64 :=
  let c0 := (crc ^^^ (b &&& 0xFF)) &&& 0xFFFF
  let c1 := crcKermitStep c0
  let c2 := crcKermitStep c1
  let c3 := crcKermitStep c2
  let c4 := crcKermitStep c3
  let c5 := crcKermitStep c4
  let c6 := crcKermitStep c5
  let c7 := crcKermitStep c6
  crcKermitStep c7

theorem crcKermitByte_test_56 : crcKermitByte 0xFFFF 0x56 = 0x3834 := by decide

private def clampCoord (v lim : UInt64) : UInt64 :=
  if v >= lim then lim - 1 else v

private def mapEventFlag (flag : UInt64) : UInt64 :=
  if flag == 0 || flag == 2 then 1
  else if flag == 1 then 2
  else 0

/-- Unboxed pure-scalar touch event sample (`state`: `1` = contact/down, `2` = lift/up, `3` = empty report). -/
structure TouchSample where
  state : UInt8  := 0
  x     : UInt16 := 0
  y     : UInt16 := 0
  deriving DecidableEq, Inhabited

/-- Decodes primary touch slot from an `FT3683U` `0x01` frame into an unboxed `Option TouchSample`. -/
def decodeFocalFrame (b1 b3 b4 b5 b6 b7 b8 : UInt64) : Option TouchSample :=
  let etype := (b1 >>> 4) &&& 0x0F
  let evNum := b1 &&& 0x0F
  if evNum > 10 then none
  else if evNum == 0 then
    if etype == 2 || etype == 0 then some { state := 3, x := 0, y := 0 } else none
  else if etype == 2 then
    let st := mapEventFlag ((b4 >>> 6) &&& 0x03)
    if st == 0 then none
    else
      let rawX := ((b4 &&& 0x0F) <<< 12) ||| ((b5 &&& 0xFF) <<< 4) ||| ((b8 >>> 4) &&& 0x0F)
      let rawY := ((b6 &&& 0x0F) <<< 12) ||| ((b7 &&& 0xFF) <<< 4) ||| (b8 &&& 0x0F)
      let x := clampCoord (rawX >>> 4) stallionWidth
      let y := clampCoord (rawY >>> 4) stallionHeight
      some { state := st.toUInt8, x := x.toUInt16, y := y.toUInt16 }
  else if etype == 0 then
    let st := mapEventFlag ((b3 >>> 6) &&& 0x03)
    if st == 0 then none
    else
      let x := clampCoord (((b3 &&& 0x0F) <<< 8) ||| (b4 &&& 0xFF)) stallionWidth
      let y := clampCoord (((b5 &&& 0x0F) <<< 8) ||| (b6 &&& 0xFF)) stallionHeight
      some { state := st.toUInt8, x := x.toUInt16, y := y.toUInt16 }
  else none

theorem decodeFocalFrame_v2_down :
    decodeFocalFrame 0x21 0x00 0x02 0x1C 0x04 0xB0 0x57 =
      some { state := 1, x := 540, y := 1200 } := by
  decide

theorem decodeFocalFrame_v2_up :
    decodeFocalFrame 0x21 0x00 0x42 0x1C 0x04 0xB0 0x00 =
      some { state := 2, x := 540, y := 1200 } := by
  decide

theorem decodeFocalFrame_default_contact :
    decodeFocalFrame 0x01 0x81 0x2C 0x03 0xE8 0x00 0x00 =
      some { state := 1, x := 300, y := 1000 } := by
  decide

theorem decodeFocalFrame_empty :
    decodeFocalFrame 0x20 0x00 0x00 0x00 0x00 0x00 0x00 =
      some { state := 3, x := 0, y := 0 } := by
  decide

/-! ## 3. ACPM Power-On & USI2 Clock/Pinmux Bring-Up -/

private partial def mboxSpinDelay (iters : UInt32) : BaseIO Unit := do
  if iters == 0 then return ()
  let _ ← Hal.rd32 (acpmMboxBase + mboxApIntsr)
  mboxSpinDelay (iters - 1)

private def isValidSramAddr (addr : UInt64) : Bool :=
  addr >= acpmSramNsStart && addr <= acpmSramNsEnd && (addr &&& 3) == 0

private partial def addStride (acc elemSize : UInt64) (idx : UInt32) : UInt64 :=
  if idx == 0 then acc else addStride (acc + elemSize) elemSize (idx - 1)

private def ringNext (idx qLen : UInt64) : UInt64 :=
  let nxt := idx + 1
  if nxt < qLen then nxt else 0

private partial def scanChannels (descAddr targetCh : UInt64) (rem : UInt32) : BaseIO UInt64 := do
  if rem == 0 then return 0
  if !(isValidSramAddr descAddr) || !(isValidSramAddr (descAddr + chOffQElemSize)) then return 0
  let id32 ← Hal.rd32 (descAddr + chOffId)
  if id32.toUInt64 == targetCh then return descAddr
  scanChannels (descAddr + ipcChStride) targetCh (rem - 1)

def findIpcChannelDesc (targetCh : UInt64) : BaseIO UInt64 := do
  let initdataAddr := acpmSramBase + acpmInitdataOff
  let chOffProbe ← Hal.probeRd32 (initdataAddr + fwOffIpcChannels)
  let maxProbe   ← Hal.probeRd32 (initdataAddr + fwOffIpcApMax)
  if chOffProbe == 0xDEADFA17 || maxProbe == 0xDEADFA17 then return 0
  let chArrayOff := chOffProbe.toUInt64
  let ipcApMax   := maxProbe.toUInt64
  if ipcApMax == 0 || ipcApMax > 32 then return 0
  let firstDesc := acpmSramBase + chArrayOff
  if !(isValidSramAddr firstDesc) then return 0
  scanChannels firstDesc targetCh ipcApMax.toUInt32

def acpmFindChannelDesc (targetCh : UInt64) : BaseIO UInt64 :=
  findIpcChannelDesc targetCh

private partial def waitTxReady (txFrontAddr txRearAddr rxFrontAddr qLen : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let txf := (← Hal.rd32 txFrontAddr).toUInt64
  let txr := (← Hal.rd32 txRearAddr).toUInt64
  let rxf := (← Hal.rd32 rxFrontAddr).toUInt64
  if txf < qLen && txr < qLen && rxf < qLen then
    let nxt1 := ringNext txf qLen
    let nxt2 := ringNext nxt1 qLen
    if nxt1 != txr && nxt2 != rxf then return 1
  waitTxReady txFrontAddr txRearAddr rxFrontAddr qLen (fuel - 1)

private partial def drainRxMatch
    (chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum : UInt64)
    (curRear rxFront : UInt64) (bound : UInt32) : BaseIO UInt64 := do
  if bound == 0 || curRear == rxFront then return 0
  let slot := addStride rxBaseAddr qElemSize curRear.toUInt32
  if !(isValidSramAddr slot) || !(isValidSramAddr (slot + 0x04)) then return 0
  let r0 := (← Hal.rd32 (slot + 0x00)).toUInt64
  let r1 := (← Hal.rd32 (slot + 0x04)).toUInt64
  let nextRear := ringNext curRear qLen
  Hal.wr32 rxRearAddr nextRear.toUInt32
  Hal.wr32 (acpmMboxBase + mboxApIntcr) chMask.toUInt32
  if ((r0 >>> 16) &&& 0x3F) == seqNum then
    return ((1 : UInt64) <<< 32) ||| r1
  drainRxMatch chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum nextRear rxFront (bound - 1)

private partial def pollRxResponse
    (chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum : UInt64)
    (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let rxFront := (← Hal.rd32 rxFrontAddr).toUInt64
  let rxRear  := (← Hal.rd32 rxRearAddr).toUInt64
  if rxFront < qLen && rxRear < qLen && rxRear != rxFront then
    let res ← drainRxMatch chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum rxRear rxFront qLen.toUInt32
    if (res >>> 32) == 1 then return res
  pollRxResponse chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum (fuel - 1)

def acpmIpcTransact (chId cmd0 cmd1 cmd2 cmd3 : UInt64) : BaseIO UInt64 := do
  if chId >= 16 then return errTag ||| 0x00010000
  if (← Hal.probeRd32 (acpmMboxBase + mboxApIntsr)) == 0xDEADFA17 then
    return errTag ||| 0x00001000
  let desc ← findIpcChannelDesc chId
  if desc == 0 then return errTag ||| 0x00020000
  let txRearAddr  := acpmSramBase + (← Hal.rd32 (desc + chOffTxRear)).toUInt64
  let txFrontAddr := acpmSramBase + (← Hal.rd32 (desc + chOffTxFront)).toUInt64
  let txBaseAddr  := acpmSramBase + (← Hal.rd32 (desc + chOffTxBase)).toUInt64
  let rxRearAddr  := acpmSramBase + (← Hal.rd32 (desc + chOffRxRear)).toUInt64
  let rxFrontAddr := acpmSramBase + (← Hal.rd32 (desc + chOffRxFront)).toUInt64
  let rxBaseAddr  := acpmSramBase + (← Hal.rd32 (desc + chOffRxBase)).toUInt64
  let qLen        := (← Hal.rd32 (desc + chOffQLen)).toUInt64
  let qElemSize   := (← Hal.rd32 (desc + chOffQElemSize)).toUInt64
  if !(isValidSramAddr txRearAddr) || !(isValidSramAddr txFrontAddr) || !(isValidSramAddr txBaseAddr) ||
     !(isValidSramAddr rxRearAddr) || !(isValidSramAddr rxFrontAddr) || !(isValidSramAddr rxBaseAddr) ||
     qLen < 3 || qLen > 64 || qElemSize < 16 || qElemSize > 64 || (qElemSize &&& 3) != 0 then
    return errTag ||| 0x00030000
  let chMask : UInt64 := (1 : UInt64) <<< chId
  let mr ← Hal.rd32 (acpmMboxBase + mboxApIntmr)
  Hal.wr32 (acpmMboxBase + mboxApIntmr) (mr ||| chMask.toUInt32)
  let staleRxFront := (← Hal.rd32 rxFrontAddr).toUInt64
  if staleRxFront < qLen then
    Hal.wr32 rxRearAddr staleRxFront.toUInt32
  Hal.wr32 (acpmMboxBase + mboxApIntcr) chMask.toUInt32
  let txOk ← waitTxReady txFrontAddr txRearAddr rxFrontAddr qLen 100000
  if txOk == 0 then return errTag ||| 0x00040000
  let txFront := (← Hal.rd32 txFrontAddr).toUInt64
  let nextTx  := ringNext txFront qLen
  let txSlot  := addStride txBaseAddr qElemSize txFront.toUInt32
  if !(isValidSramAddr txSlot) || !(isValidSramAddr (txSlot + 0x0C)) then
    return errTag ||| 0x00050000
  let seqNum   : UInt64 := (txFront &&& 0x1F) + 1
  let cmd0Wire : UInt64 := (cmd0 &&& (0xFFC0FFFF : UInt64)) ||| (seqNum <<< 16)
  Hal.wr32 (txSlot + 0x00) cmd0Wire.toUInt32
  Hal.wr32 (txSlot + 0x04) cmd1.toUInt32
  Hal.wr32 (txSlot + 0x08) cmd2.toUInt32
  Hal.wr32 (txSlot + 0x0C) cmd3.toUInt32
  Hal.dmb
  Hal.wr32 txFrontAddr nextTx.toUInt32
  Hal.wr32 (acpmMboxBase + mboxApmIntgr) chMask.toUInt32
  let resp ← pollRxResponse chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum 400000
  if (resp >>> 32) == 1 then return resp
  return errTag ||| 0x00060000 ||| (seqNum &&& 0x3F)

def acpmMfdRead (pmicCh slaveType reg : UInt64) : BaseIO UInt64 := do
  let cmd0 := packMfdCmd0 0 pmicCh slaveType reg
  let resp ← acpmIpcTransact acpmMfdIpcChannel cmd0 mfdFuncRead 0 0
  if (resp >>> 32) != 1 then return resp
  let r1 := resp &&& 0xFFFFFFFF
  let ret := unpackMfdRet r1
  if ret != 0 then return errTag ||| 0x00070000 ||| ret
  return ((1 : UInt64) <<< 32) ||| unpackMfdDest r1

def acpmMfdUpdate (pmicCh slaveType reg val mask : UInt64) : BaseIO UInt64 := do
  let cmd0 := packMfdCmd0 0 pmicCh slaveType reg
  let cmd1 := packMfdUpdateCmd1 val mask
  let resp ← acpmIpcTransact acpmMfdIpcChannel cmd0 cmd1 0 0
  if (resp >>> 32) != 1 then return resp
  let ret := unpackMfdRet (resp &&& 0xFFFFFFFF)
  if ret != 0 then return errTag ||| 0x00090000 ||| ret
  return 0

private partial def waitCmuNotBusy (regAddr : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let v ← Hal.rd32 regAddr
  if (v &&& 0x00010000) == 0 then return ()
  waitCmuNotBusy regAddr (fuel - 1)

private def cmuUngate (regAddr : UInt64) : BaseIO Unit := do
  let v ← Hal.rd32 regAddr
  Hal.wr32 regAddr ((v &&& 0xEFFFFFFF) ||| 0x00200000)

private def enableHsi0Usi2Clks : BaseIO Unit := do
  let mux0 ← Hal.rd32 cmuHsi0MuxUsi2
  Hal.wr32 cmuHsi0MuxUsi2 ((mux0 &&& 0xEFFFFFFE) ||| 0x00000001)
  waitCmuNotBusy cmuHsi0MuxUsi2 10000
  cmuUngate cmuHsi0GatUsi2
  let div0 ← Hal.rd32 cmuHsi0DivUsi2
  Hal.wr32 cmuHsi0DivUsi2 (div0 &&& 0xEFFFFFF0)
  waitCmuNotBusy cmuHsi0DivUsi2 10000
  cmuUngate cmuHsi0GatRstUsi2
  cmuUngate cmuHsi0GatIpUsi2
  cmuUngate cmuHsi0GatPcUsi2
  let qch0 ← Hal.rd32 cmuHsi0QchUsi2
  Hal.wr32 cmuHsi0QchUsi2 ((qch0 &&& 0xFFFFFFFC) ||| 0x00000002)

private def configureUsi2SpiMux : BaseIO Unit := do
  let cur ← Hal.rd32 sysregHsi0Usi2
  let base := cur &&& 0xFFFFFFF8
  Hal.wr32 sysregHsi0Usi2 (base ||| 0x4)
  Hal.wr32 spi20UsiCon 0
  Hal.wr32 sysregHsi0Usi2 (base ||| 0x2)

def acpmPowerOnTouch (isQemuVirt : Bool) (bus : @& Hal.SpiTouchBus) : BaseIO UInt64 := do
  if isQemuVirt then return 0x00AC00BC
  let con ← Hal.rd32 bus.resetConPa
  Hal.wr32 bus.resetConPa ((con &&& 0xFFFFFF0F) ||| 0x00000010)
  let dat0 ← Hal.rd32 bus.resetDatPa
  Hal.wr32 bus.resetDatPa (dat0 &&& 0xFFFFFFFD)

  let e1 ← acpmMfdUpdate s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL4mCtrl s2mpg14L4mVsel3v3 s2mpg14VselMask
  if e1 != 0 then return errTag ||| 0x00110000 ||| (e1 &&& 0xFFFF)
  let e2 ← acpmMfdUpdate s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL4mCtrl s2mpg14EnableMask s2mpg14EnableMask
  if e2 != 0 then return errTag ||| 0x00120000 ||| (e2 &&& 0xFFFF)
  mboxSpinDelay 40000

  let e3 ← acpmMfdUpdate s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL25mCtrl s2mpg14L25mVsel1v8 s2mpg14VselMask
  if e3 != 0 then return errTag ||| 0x00130000 ||| (e3 &&& 0xFFFF)
  let e4 ← acpmMfdUpdate s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL25mCtrl s2mpg14EnableMask s2mpg14EnableMask
  if e4 != 0 then return errTag ||| 0x00140000 ||| (e4 &&& 0xFFFF)
  mboxSpinDelay 40000

  let r4 ← acpmMfdRead s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL4mCtrl
  if (r4 >>> 32) != 1 then return errTag ||| 0x00150000 ||| (r4 &&& 0xFFFF)
  let r25 ← acpmMfdRead s2mpg14SpeedyCh s2mpg14TypePm s2mpg14RegL25mCtrl
  if (r25 >>> 32) != 1 then return errTag ||| 0x00160000 ||| (r25 &&& 0xFFFF)

  enableHsi0Usi2Clks
  configureUsi2SpiMux
  Hal.delayMs 5
  let dat1 ← Hal.rd32 bus.resetDatPa
  Hal.wr32 bus.resetDatPa (dat1 ||| 0x00000002)
  Hal.delayMs 60
  return ((r25 &&& 0xFF) <<< 16) ||| (r4 &&& 0xFF)

/-! ## 4. Polled Exynos SPI20 Master & `FT3683U` Wire Protocol -/

private partial def spinDelay (spiBase : UInt64) (iters : UInt32) : BaseIO Unit := do
  if iters == 0 then return ()
  let _ ← Hal.rd32 (spiBase + regStatus)
  spinDelay spiBase (iters - 1)

private partial def waitTxFifoEmpty (spiBase : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let st ← Hal.rd32 (spiBase + regStatus)
  if ((st.toUInt64 >>> 6) &&& 0x7F) == 0 then return 1
  waitTxFifoEmpty spiBase (fuel - 1)

private partial def drainRxFifo (spiBase : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let st ← Hal.rd32 (spiBase + regStatus)
  if ((st.toUInt64 >>> 15) &&& 0x7F) == 0 then return ()
  let _ ← Hal.rd32 (spiBase + regRxData)
  drainRxFifo spiBase (fuel - 1)

private partial def waitRxFifoAtLeast (spiBase : UInt64) (needed : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let st ← Hal.rd32 (spiBase + regStatus)
  if ((st.toUInt64 >>> 15) &&& 0x7F) >= needed then return 1
  waitRxFifoAtLeast spiBase needed (fuel - 1)

private def spiFlushFifo (spiBase : UInt64) : BaseIO Unit := do
  let ch0 ← Hal.rd32 (spiBase + regChCfg)
  Hal.wr32 (spiBase + regChCfg) (ch0 &&& 0xFFFFFFFC)
  Hal.wr32 (spiBase + regPacketCnt) 0
  let ch1 ← Hal.rd32 (spiBase + regChCfg)
  Hal.wr32 (spiBase + regChCfg) ((ch1 ||| 0x00000020) &&& 0xFFFFFFBF)
  let _ ← waitTxFifoEmpty spiBase 10000
  drainRxFifo spiBase 128
  let ch2 ← Hal.rd32 (spiBase + regChCfg)
  Hal.wr32 (spiBase + regChCfg) (ch2 &&& 0xFFFFFFDF)
  let m0 ← Hal.rd32 (spiBase + regModeCfg)
  Hal.wr32 (spiBase + regModeCfg) (m0 &&& 0xFFFFFFF9)

private def spiInit (bus : @& Hal.SpiTouchBus) : BaseIO Unit := do
  let s := bus.spiBase
  Hal.wr32 (s + regUsiCon) 0
  Hal.wr32 (s + regSlaveSel) 0x00000001
  Hal.wr32 (s + regIntEn) 0
  Hal.wr32 (s + regPacketCnt) 0
  Hal.wr32 (s + regPendingClr) 0x0000001F
  Hal.wr32 (s + regPendingClr) 0
  Hal.wr32 (s + regChCfg) 0x00000000
  Hal.wr32 (s + regSwapCfg) 0x00000000
  Hal.wr32 (s + regFbClk) 0x00000000
  Hal.wr32 (s + regModeCfg) 0x1FF80000
  spiFlushFifo s

private def spiXferByte (spiBase tx : UInt64) : BaseIO UInt64 := do
  Hal.wr32 (spiBase + regChCfg) 0x00000000
  Hal.wr32 (spiBase + regPacketCnt) 0x00000000
  Hal.wr32 (spiBase + regPacketCnt) 0x00000001
  Hal.wr32 (spiBase + regPacketCnt) 0x00010001
  Hal.wr32 (spiBase + regTxData) (tx &&& 0xFF).toUInt32
  Hal.wr32 (spiBase + regChCfg) 0x00000003
  let ok ← waitRxFifoAtLeast spiBase 1 4000
  if ok == 1 then
    let rx ← Hal.rd32 (spiBase + regRxData)
    Hal.wr32 (spiBase + regChCfg) 0x00000000
    Hal.wr32 (spiBase + regPacketCnt) 0x00000000
    return ((1 : UInt64) <<< 8) ||| (rx.toUInt64 &&& 0xFF)
  else
    Hal.wr32 (spiBase + regChCfg) 0x00000000
    Hal.wr32 (spiBase + regPacketCnt) 0x00000000
    spiFlushFifo spiBase
    return 0

private def ftsReadReg1 (spiBase addr useCrc : UInt64) : BaseIO UInt64 := do
  let ctrl := if useCrc != 0 then ftsReadCmdCrc else ftsReadCmdRaw
  Hal.wr32 (spiBase + regSlaveSel) 0
  spinDelay spiBase 64
  let _ ← spiXferByte spiBase addr
  let _ ← spiXferByte spiBase ctrl
  let _ ← spiXferByte spiBase 0x00
  let r3 ← spiXferByte spiBase 0x01
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  let rd0 ← spiXferByte spiBase 0x00
  let d0 := rd0 &&& 0xFF
  let rx3 := r3 &&& 0xFF
  let okCrc : UInt64 ←
    if useCrc != 0 then do
      let rcLo ← spiXferByte spiBase 0x00
      let rcHi ← spiXferByte spiBase 0x00
      let cRead := ((rcHi &&& 0xFF) <<< 8) ||| (rcLo &&& 0xFF)
      if (rcLo >>> 8) == 1 && (rcHi >>> 8) == 1 && cRead == crcKermitByte 0xFFFF d0 then pure 1 else pure 0
    else pure 1
  Hal.wr32 (spiBase + regSlaveSel) 1
  spinDelay spiBase 1500
  let xferOk : UInt64 := if (r3 >>> 8) == 1 && (rd0 >>> 8) == 1 && (rx3 &&& 0xA0) == 0 && okCrc == 1 then 1 else 0
  return (xferOk <<< 32) ||| (rx3 <<< 16) ||| d0

private def tryProbeIds (spiBase useCrc : UInt64) : BaseIO UInt64 := do
  let rh ← ftsReadReg1 spiBase ftsRegChipIdH useCrc
  let rl ← ftsReadReg1 spiBase ftsRegChipIdL useCrc
  let okH := rh >>> 32
  let okL := rl >>> 32
  let rx3 := (rh >>> 16) &&& 0xFF
  let idH := rh &&& 0xFF
  let idL := rl &&& 0xFF
  if okH == 1 && okL == 1 && idH != 0 && idH != 0xFF && idL != 0 && idL != 0xFF then
    let rf ← ftsReadReg1 spiBase ftsRegFwMajor useCrc
    let fwVer := if (rf >>> 32) == 1 then (rf &&& 0xFF) else 0
    let crcMode : UInt64 := if useCrc != 0 then 1 else 2
    return ((1 : UInt64) <<< 48) ||| (crcMode <<< 40) ||| (fwVer <<< 16) ||| (idH <<< 8) ||| idL
  return (rx3 <<< 32) ||| (idH <<< 8) ||| idL

private partial def pollProbeLoop (spiBase : UInt64) (triesLeft : UInt32) : BaseIO UInt64 := do
  if triesLeft == 0 then return 0
  let pCrc ← tryProbeIds spiBase 1
  if (pCrc >>> 48) == 1 then return pCrc
  if ((pCrc >>> 32) &&& 0xA0) == 0 then
    let pRaw ← tryProbeIds spiBase 0
    if (pRaw >>> 48) == 1 then return pRaw
  if triesLeft == 1 then return pCrc
  Hal.delayMs 10
  pollProbeLoop spiBase (triesLeft - 1)

def focalInit (isQemuVirt : Bool) (bus : @& Hal.SpiTouchBus) : BaseIO UInt64 := do
  if isQemuVirt then return ((1 : UInt64) <<< 48) ||| ((1 : UInt64) <<< 40) ||| 0x3683
  let gpnCon ← Hal.rd32 bus.intConPa
  Hal.wr32 bus.intConPa (gpnCon &&& 0xFFFFFFF0)
  spiInit bus
  let r1 ← pollProbeLoop bus.spiBase 15
  if (r1 >>> 48) == 1 then return r1
  let con ← Hal.rd32 bus.resetConPa
  Hal.wr32 bus.resetConPa ((con &&& 0xFFFFFF0F) ||| 0x00000010)
  let dat0 ← Hal.rd32 bus.resetDatPa
  Hal.wr32 bus.resetDatPa (dat0 &&& 0xFFFFFFFD)
  Hal.delayMs 2
  Hal.wr32 bus.resetDatPa (dat0 ||| 0x00000002)
  Hal.delayMs 150
  pollProbeLoop bus.spiBase 15

/-! ## 4B. Synaptics `S3908` (`S3908TG`) TCM v1 SPI20 Driver (`komodo`) -/

def tcmV1Marker         : UInt64 := 0xA5
def tcmStatusIdle       : UInt64 := 0x00
def tcmStatusOk         : UInt64 := 0x01
def tcmStatusContRead   : UInt64 := 0x03
def tcmReportIdentify   : UInt64 := 0x10
def tcmReportTouch      : UInt64 := 0x11
def tcmCmdContinueWrite : UInt64 := 0x01
def tcmCmdIdentify       : UInt64 := 0x02
def tcmCmdEnableReport   : UInt64 := 0x05
def tcmCmdDisableReport  : UInt64 := 0x06
def tcmCmdGetAppInfo     : UInt64 := 0x20
def tcmCmdSetTouchCfg    : UInt64 := 0x26
def tcmCmdEnterDeepSleep : UInt64 := 0x2C
def tcmCmdExitDeepSleep  : UInt64 := 0x2D

@[inline] private def tcmCsAssert (spiBase : UInt64) : BaseIO Unit := do
  Hal.wr32 (spiBase + regSlaveSel) 0
  spinDelay spiBase 64

@[inline] private def tcmCsDeassert (spiBase : UInt64) : BaseIO Unit := do
  Hal.wr32 (spiBase + regSlaveSel) 1
  spinDelay spiBase 32

private partial def tcmReadPackedLoop (spiBase : UInt64) (rem shift acc : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return acc
  let r ← spiXferByte spiBase 0xFF
  let b := r &&& 0xFF
  tcmReadPackedLoop spiBase (rem - 1) (shift + 8) (acc ||| (b <<< shift))

private partial def tcmDrainBytes (spiBase : UInt64) (rem : UInt32) : BaseIO Unit := do
  if rem == 0 then return ()
  let _ ← spiXferByte spiBase 0xFF
  tcmDrainBytes spiBase (rem - 1)

private def tcmReadHdr4 (spiBase : UInt64) : BaseIO UInt64 := do
  tcmCsAssert spiBase
  let hdr ← tcmReadPackedLoop spiBase 4 0 0
  tcmCsDeassert spiBase
  return hdr

private partial def tcmSendZeros (spiBase : UInt64) (rem : UInt32) : BaseIO Unit := do
  if rem == 0 then return ()
  let _ ← spiXferByte spiBase 0x00
  tcmSendZeros spiBase (rem - 1)

private partial def tcmV1ContinueWriteZeros (spiBase : UInt64) (rem : UInt64) : BaseIO Unit := do
  if rem == 0 then return ()
  let chunk : UInt64 := if rem >= 15 then 15 else rem
  spinDelay spiBase 500
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdContinueWrite
  tcmSendZeros spiBase chunk.toUInt32
  tcmCsDeassert spiBase
  tcmV1ContinueWriteZeros spiBase (rem - chunk)

private partial def tcmV1WaitResp (spiBase : UInt64) (tries : UInt32) : BaseIO UInt64 := do
  if tries == 0 then return 0
  Hal.delayMs 2
  let hdr ← tcmReadHdr4 spiBase
  let m    := hdr &&& 0xFF
  let code := (hdr >>> 8) &&& 0xFF
  let b2   := (hdr >>> 16) &&& 0xFF
  let b3   := (hdr >>> 24) &&& 0xFF
  let len  := b2 ||| (b3 <<< 8)
  if m != tcmV1Marker || code == tcmStatusIdle then
    tcmV1WaitResp spiBase (tries - 1)
  else if code >= tcmReportIdentify then
    if len > 0 && len <= 256 then
      spinDelay spiBase 500
      tcmCsAssert spiBase
      tcmDrainBytes spiBase (len + 3).toUInt32
      tcmCsDeassert spiBase
    tcmV1WaitResp spiBase (tries - 1)
  else
    if len > 0 && len <= 256 then
      spinDelay spiBase 500
      tcmCsAssert spiBase
      tcmDrainBytes spiBase (len + 3).toUInt32
      tcmCsDeassert spiBase
    return hdr

private partial def tcmV1WaitAppInfoHdr (spiBase : UInt64) (tries : UInt32) : BaseIO UInt64 := do
  if tries == 0 then return 0
  Hal.delayMs 2
  let hdr ← tcmReadHdr4 spiBase
  let m    := hdr &&& 0xFF
  let code := (hdr >>> 8) &&& 0xFF
  let b2   := (hdr >>> 16) &&& 0xFF
  let b3   := (hdr >>> 24) &&& 0xFF
  let len  := b2 ||| (b3 <<< 8)
  if m != tcmV1Marker || code == tcmStatusIdle then
    tcmV1WaitAppInfoHdr spiBase (tries - 1)
  else if code == tcmStatusOk then
    return hdr
  else
    if len > 0 && len <= 256 then
      spinDelay spiBase 500
      tcmCsAssert spiBase
      tcmDrainBytes spiBase (len + 3).toUInt32
      tcmCsDeassert spiBase
    tcmV1WaitAppInfoHdr spiBase (tries - 1)

private def tcmV1GetAppInfo (spiBase : UInt64) : BaseIO UInt64 := do
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdGetAppInfo
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  tcmCsDeassert spiBase
  let hdr ← tcmV1WaitAppInfoHdr spiBase 25
  let m    := hdr &&& 0xFF
  let code := (hdr >>> 8) &&& 0xFF
  let b2   := (hdr >>> 16) &&& 0xFF
  let b3   := (hdr >>> 24) &&& 0xFF
  let len  := b2 ||| (b3 <<< 8)
  if m == tcmV1Marker && code == tcmStatusOk && len >= 36 && len <= 256 then
    spinDelay spiBase 500
    tcmCsAssert spiBase
    let _  ← spiXferByte spiBase 0xFF
    let _  ← spiXferByte spiBase 0xFF
    let _  ← tcmReadPackedLoop spiBase 8 0 0
    let w1 ← tcmReadPackedLoop spiBase 8 0 0
    let _  ← tcmReadPackedLoop spiBase 8 0 0
    let _  ← tcmReadPackedLoop spiBase 8 0 0
    let w4 ← tcmReadPackedLoop spiBase 4 0 0
    let extra : UInt64 := len - 36 + 1
    tcmDrainBytes spiBase extra.toUInt32
    tcmCsDeassert spiBase
    let sz   : UInt64 := (w1 >>> 32) &&& 0xFFFF
    let cfgS : UInt64 := if sz >= 14 && sz <= 512 then sz else 128
    let maxX : UInt64 := w4 &&& 0xFFFF
    let maxY : UInt64 := (w4 >>> 16) &&& 0xFFFF
    return (cfgS <<< 32) ||| (maxY <<< 16) ||| maxX
  else
    if m == tcmV1Marker && len > 0 && len <= 256 then
      spinDelay spiBase 500
      tcmCsAssert spiBase
      tcmDrainBytes spiBase (len + 3).toUInt32
      tcmCsDeassert spiBase
    return ((128 : UInt64) <<< 32) ||| ((29919 : UInt64) <<< 16) ||| 13439

private def tcmV1SendTouchReportConfig (spiBase totalLen : UInt64) : BaseIO UInt64 := do
  Hal.delayMs 5
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdSetTouchCfg
  let _ ← spiXferByte spiBase (totalLen &&& 0xFF)
  let _ ← spiXferByte spiBase ((totalLen >>> 8) &&& 0xFF)
  let _ ← spiXferByte spiBase 0x18
  let _ ← spiXferByte spiBase 0x08
  let _ ← spiXferByte spiBase 0x01
  let _ ← spiXferByte spiBase 0x06
  let _ ← spiXferByte spiBase 0x08
  let _ ← spiXferByte spiBase 0x07
  let _ ← spiXferByte spiBase 0x08
  let _ ← spiXferByte spiBase 0x08
  let _ ← spiXferByte spiBase 0x10
  let _ ← spiXferByte spiBase 0x09
  let _ ← spiXferByte spiBase 0x10
  let _ ← spiXferByte spiBase 0x03
  let _ ← spiXferByte spiBase 0x00
  tcmCsDeassert spiBase
  let padLen : UInt64 := if totalLen > 13 then totalLen - 13 else 0
  tcmV1ContinueWriteZeros spiBase padLen
  tcmV1WaitResp spiBase 25

private def tcmV1EnableTouchReport (spiBase : UInt64) : BaseIO UInt64 := do
  Hal.delayMs 5
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdExitDeepSleep
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  tcmCsDeassert spiBase
  let _ ← tcmV1WaitResp spiBase 25
  -- Give S3908 MCU & analog frontend 15ms to exit deep sleep cleanly
  Hal.delayMs 15
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdEnableReport
  let _ ← spiXferByte spiBase 0x01
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase tcmReportTouch
  tcmCsDeassert spiBase
  tcmV1WaitResp spiBase 25

def decodeS3908TouchPayload (payloadLo maxX maxY fbW fbH : UInt64) : TouchSample :=
  let numActive := payloadLo &&& 0xFF
  let cls       := (payloadLo >>> 16) &&& 0xFF
  let xRaw      := (payloadLo >>> 24) &&& 0xFFFF
  let yRaw      := (payloadLo >>> 40) &&& 0xFFFF
  if numActive == 0 || cls == 0 then
    { state := 2, x := 0, y := 0 }
  else
    let sx := if maxX > 0 && fbW > 1 then (xRaw * (fbW - 1)) / maxX else xRaw
    let sy := if maxY > 0 && fbH > 1 then (yRaw * (fbH - 1)) / maxY else yRaw
    let px := if fbW > 0 && sx >= fbW then fbW - 1 else sx
    let py := if fbH > 0 && sy >= fbH then fbH - 1 else sy
    { state := 1, x := (px &&& 0xFFFF).toUInt16, y := (py &&& 0xFFFF).toUInt16 }

theorem s3908Decode_spec :
    decodeS3908TouchPayload
      ((1 : UInt64) ||| ((0 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 16) |||
       ((13439 : UInt64) <<< 24) ||| ((29919 : UInt64) <<< 40)) 13439 29919 1344 2992 =
      { state := 1, x := 1343, y := 2991 } ∧
    decodeS3908TouchPayload
      ((1 : UInt64) ||| ((0 : UInt64) <<< 8) ||| ((0 : UInt64) <<< 16) |||
       ((6720 : UInt64) <<< 24) ||| ((14960 : UInt64) <<< 40)) 13439 29919 1344 2992 =
      { state := 2, x := 0, y := 0 } := by
  decide

private def tryS3908Identify (spiBase : UInt64) : BaseIO UInt64 := do
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdIdentify
  tcmCsDeassert spiBase
  spinDelay spiBase 4000
  let hdr ← tcmReadHdr4 spiBase
  let b0 := hdr &&& 0xFF
  let b2 := (hdr >>> 16) &&& 0xFF
  let b3 := (hdr >>> 24) &&& 0xFF
  if b0 == tcmV1Marker then
    let len := b2 ||| (b3 <<< 8)
    if len > 0 && len <= 256 then
      spinDelay spiBase 500
      tcmCsAssert spiBase
      tcmDrainBytes spiBase (len + 3).toUInt32
      tcmCsDeassert spiBase
    let appInfo ← tcmV1GetAppInfo spiBase
    let cfgSz : UInt64 := (appInfo >>> 32) &&& 0xFFFF
    let maxXY : UInt64 := appInfo &&& 0xFFFFFFFF
    let _ ← tcmV1SendTouchReportConfig spiBase cfgSz
    let _ ← tcmV1EnableTouchReport spiBase
    return ((1 : UInt64) <<< 48) ||| maxXY
  return hdr &&& 0xFFFFFFFF

def s3908Init (isQemuVirt : Bool) (bus : @& Hal.SpiTouchBus) : BaseIO UInt64 := do
  if isQemuVirt then return ((1 : UInt64) <<< 48) ||| ((29919 : UInt64) <<< 16) ||| 13439
  let gpnCon ← Hal.rd32 bus.intConPa
  Hal.wr32 bus.intConPa (gpnCon &&& 0xFFFFFFF0)
  spiInit bus
  let r1 ← tryS3908Identify bus.spiBase
  if (r1 >>> 48) == 1 then return r1
  let con ← Hal.rd32 bus.resetConPa
  Hal.wr32 bus.resetConPa ((con &&& 0xFFFFFF0F) ||| 0x00000010)
  let dat0 ← Hal.rd32 bus.resetDatPa
  Hal.wr32 bus.resetDatPa (dat0 &&& 0xFFFFFFFD)
  Hal.delayMs 2
  Hal.wr32 bus.resetDatPa (dat0 ||| 0x00000002)
  Hal.delayMs 60
  tryS3908Identify bus.spiBase

private partial def s3908DrainStaleReports (bus : @& Hal.SpiTouchBus) (rem : UInt32) : BaseIO Unit := do
  if rem == 0 then return ()
  let intDat ← Hal.rd32 bus.intDatPa
  if (intDat &&& 1) != 0 then return ()
  let hdr ← tcmReadHdr4 bus.spiBase
  let marker := hdr &&& 0xFF
  let b2     := (hdr >>> 16) &&& 0xFF
  let b3     := (hdr >>> 24) &&& 0xFF
  let len    := b2 ||| (b3 <<< 8)
  if marker != tcmV1Marker || len == 0 || len == 0xFFFF then return ()
  spinDelay bus.spiBase 500
  tcmCsAssert bus.spiBase
  let drainCap : UInt64 := if len + 3 <= 259 then len + 3 else 259
  tcmDrainBytes bus.spiBase drainCap.toUInt32
  tcmCsDeassert bus.spiBase
  s3908DrainStaleReports bus (rem - 1)

/-- While finger is already down, drains up to `rem` extra queued S3908 FIFO packets when
    `ATTN` remains asserted low, coalescing stale move coordinates to the freshest position
    and returning immediately if a finger-up (`state == 2`) transition arrives. -/
private partial def s3908CoalesceDown (bus : @& Hal.SpiTouchBus)
    (maxX maxY fbW fbH : UInt64) (curEv : TouchSample) (rem : UInt32) : BaseIO TouchSample := do
  if rem == 0 then return curEv
  let intDat ← Hal.rd32 bus.intDatPa
  if (intDat &&& 1) != 0 then return curEv
  let hdr ← tcmReadHdr4 bus.spiBase
  let marker := hdr &&& 0xFF
  let code   := (hdr >>> 8) &&& 0xFF
  let b2     := (hdr >>> 16) &&& 0xFF
  let b3     := (hdr >>> 24) &&& 0xFF
  let len    := b2 ||| (b3 <<< 8)
  if marker != tcmV1Marker || len == 0 || len == 0xFFFF then
    return curEv
  spinDelay bus.spiBase 500
  tcmCsAssert bus.spiBase
  let m2 := (← spiXferByte bus.spiBase 0xFF) &&& 0xFF
  let c2 := (← spiXferByte bus.spiBase 0xFF) &&& 0xFF
  if m2 != tcmV1Marker || c2 != tcmStatusContRead then
    tcmCsDeassert bus.spiBase
    return curEv
  if code == tcmReportTouch && len >= 7 then
    let payloadLo ← tcmReadPackedLoop bus.spiBase 7 0 0
    let extra : UInt64 := len - 7 + 1
    let drainCap : UInt64 := if extra <= 256 then extra else 256
    tcmDrainBytes bus.spiBase drainCap.toUInt32
    tcmCsDeassert bus.spiBase
    let evNext := decodeS3908TouchPayload payloadLo maxX maxY fbW fbH
    if evNext.state == 2 then
      return evNext
    else if evNext.state == 1 then
      s3908CoalesceDown bus maxX maxY fbW fbH evNext (rem - 1)
    else
      return curEv
  else
    let drainCap : UInt64 := if len + 1 <= 256 then len + 1 else 256
    tcmDrainBytes bus.spiBase drainCap.toUInt32
    tcmCsDeassert bus.spiBase
    if code == tcmReportTouch then
      return { state := 2, x := 0, y := 0 }
    else
      s3908CoalesceDown bus maxX maxY fbW fbH curEv (rem - 1)

private partial def s3908PollLoop (bus : @& Hal.SpiTouchBus)
    (maxX maxY fbW fbH : UInt64) (forcePoll alreadyDown : Bool) (rem : UInt32) : BaseIO (Option TouchSample) := do
  if rem == 0 then return none
  if !forcePoll then
    let intDat ← Hal.rd32 bus.intDatPa
    if (intDat &&& 1) != 0 then return none
  let hdr ← tcmReadHdr4 bus.spiBase
  let marker := hdr &&& 0xFF
  let code   := (hdr >>> 8) &&& 0xFF
  let b2     := (hdr >>> 16) &&& 0xFF
  let b3     := (hdr >>> 24) &&& 0xFF
  let len    := b2 ||| (b3 <<< 8)
  if marker != tcmV1Marker || len == 0 || len == 0xFFFF then
    return none
  spinDelay bus.spiBase 500
  tcmCsAssert bus.spiBase
  let m2 := (← spiXferByte bus.spiBase 0xFF) &&& 0xFF
  let c2 := (← spiXferByte bus.spiBase 0xFF) &&& 0xFF
  if m2 != tcmV1Marker || c2 != tcmStatusContRead then
    tcmCsDeassert bus.spiBase
    return none
  if code == tcmReportTouch && len >= 7 then
    let payloadLo ← tcmReadPackedLoop bus.spiBase 7 0 0
    let extra : UInt64 := len - 7 + 1
    let drainCap : UInt64 := if extra <= 256 then extra else 256
    tcmDrainBytes bus.spiBase drainCap.toUInt32
    tcmCsDeassert bus.spiBase
    let ev := decodeS3908TouchPayload payloadLo maxX maxY fbW fbH
    if alreadyDown && ev.state == 1 then
      return some (← s3908CoalesceDown bus maxX maxY fbW fbH ev 3)
    else
      return some ev
  else
    let drainCap : UInt64 := if len + 1 <= 256 then len + 1 else 256
    tcmDrainBytes bus.spiBase drainCap.toUInt32
    tcmCsDeassert bus.spiBase
    if code == tcmReportTouch then
      return some { state := 2, x := 0, y := 0 }
    else
      -- Non-touch report drained; check ATTN immediately so idle cadence adds zero extra lag
      s3908PollLoop bus maxX maxY fbW fbH false alreadyDown (rem - 1)

def s3908Poll (isQemuVirt : Bool) (bus : @& Hal.SpiTouchBus)
    (maxX maxY fbW fbH : UInt64) (forcePoll : Bool := false) (alreadyDown : Bool := false) : BaseIO (Option TouchSample) := do
  if isQemuVirt then return none
  if ← touchSleepingRef.get then return none
  s3908PollLoop bus maxX maxY fbW fbH forcePoll alreadyDown 3

def focalPoll (isQemuVirt : Bool) (bus : @& Hal.SpiTouchBus) (crcMode : UInt64) : BaseIO (Option TouchSample) := do
  if isQemuVirt then return none
  if ← touchSleepingRef.get then return none
  let spiBase := bus.spiBase
  let useCrc : UInt64 := if crcMode == 2 then 0 else 1
  let ctrl := if useCrc != 0 then ftsReadCmdCrc else ftsReadCmdRaw
  Hal.wr32 (spiBase + regSlaveSel) 0
  spinDelay spiBase 64
  let _ ← spiXferByte spiBase ftsCmdTouch
  let _ ← spiXferByte spiBase ctrl
  let _ ← spiXferByte spiBase 0x00
  let r3 ← spiXferByte spiBase 12
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  let b1 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let _ ← spiXferByte spiBase 0x00
  let b3 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let b4 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let b5 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let b6 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let b7 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let b8 := (← spiXferByte spiBase 0x00) &&& 0xFF
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  -- Read trailing CRC bytes if enabled so slave framing completes cleanly
  if useCrc != 0 then
    let _ ← spiXferByte spiBase 0x00
    let _ ← spiXferByte spiBase 0x00
  Hal.wr32 (spiBase + regSlaveSel) 1
  spinDelay spiBase 1500
  let rx3 := r3 &&& 0xFF
  if (r3 >>> 8) == 1 && (rx3 &&& 0xA0) == 0 then
    return decodeFocalFrame b1 b3 b4 b5 b6 b7 b8
  return none

private def ftsWriteReg1 (spiBase addr val useCrc : UInt64) : BaseIO UInt64 := do
  let ctrl := if useCrc != 0 then ftsWriteCmdCrc else ftsWriteCmdRaw
  let d := val &&& 0xFF
  Hal.wr32 (spiBase + regSlaveSel) 0
  spinDelay spiBase 64
  let _ ← spiXferByte spiBase addr
  let _ ← spiXferByte spiBase ctrl
  let _ ← spiXferByte spiBase 0x00
  let r3 ← spiXferByte spiBase 0x01
  let _ ← spiXferByte spiBase d
  if useCrc != 0 then
    let crc := crcKermitByte 0xFFFF d
    let _ ← spiXferByte spiBase (crc &&& 0xFF)
    let _ ← spiXferByte spiBase ((crc >>> 8) &&& 0xFF)
  Hal.wr32 (spiBase + regSlaveSel) 1
  spinDelay spiBase 1500
  let rx3 := r3 &&& 0xFF
  if (r3 >>> 8) == 1 && (rx3 &&& 0xA0) == 0 then return 1 else return 0

private def tcmV1DisableTouchReport (spiBase : UInt64) : BaseIO UInt64 := do
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdDisableReport
  let _ ← spiXferByte spiBase 0x01
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase tcmReportTouch
  tcmCsDeassert spiBase
  tcmV1WaitResp spiBase 15

private def tcmV1EnterDeepSleep (spiBase : UInt64) : BaseIO UInt64 := do
  let _ ← tcmV1DisableTouchReport spiBase
  Hal.delayMs 2
  tcmCsAssert spiBase
  let _ ← spiXferByte spiBase tcmCmdEnterDeepSleep
  let _ ← spiXferByte spiBase 0x00
  let _ ← spiXferByte spiBase 0x00
  tcmCsDeassert spiBase
  tcmV1WaitResp spiBase 20

/-- Returns whether the touch controller is currently tracked as sleeping. -/
def isSleeping : BaseIO Bool :=
  touchSleepingRef.get

/-- Concise read-only touch power status string for USB telemetry. -/
def statusString : BaseIO String := do
  let slp ← touchSleepingRef.get
  let sResp ← touchLastSleepRespRef.get
  let wResp ← touchLastWakeRespRef.get
  return "touch slp=" ++ (if slp then "1" else "0") ++
    " slpResp=" ++ Console.hex64Str sResp ++
    " wkResp=" ++ Console.hex64Str wResp ++ "\n"

/-- Puts FT3683U (`stallion`) or S3908 (`komodo`) touch controller into low-power sleep
    during screen-off. SError-safe, idempotent, and non-fatal if SPI20/controller is offline. -/
def sleepTouch (isQemuVirt isStallion : Bool) (bus : @& Hal.SpiTouchBus) : BaseIO Unit := do
  if ← touchSleepingRef.get then return ()
  if isQemuVirt then
    touchSleepingRef.set true
    return ()
  if (← Hal.probeRd32 (bus.spiBase + regStatus)) == 0xDEADFA17 then return ()
  spiFlushFifo bus.spiBase
  Hal.wr32 (bus.spiBase + regSlaveSel) 1
  if isStallion then
    let okCrc ← ftsWriteReg1 bus.spiBase ftsRegPowerMode ftsPowerModeSlp 1
    let resp ← if okCrc == 0 then ftsWriteReg1 bus.spiBase ftsRegPowerMode ftsPowerModeSlp 0 else pure okCrc
    touchLastSleepRespRef.set resp
    touchSleepingRef.set true
  else
    let resp ← tcmV1EnterDeepSleep bus.spiBase
    touchLastSleepRespRef.set resp
    touchSleepingRef.set true
  Hal.wr32 (bus.spiBase + regSlaveSel) 1

private def reinitStallionTouch (bus : @& Hal.SpiTouchBus) : BaseIO UInt64 := do
  if (← Hal.probeRd32 bus.intConPa) != 0xDEADFA17 then
    let gpnCon ← Hal.rd32 bus.intConPa
    Hal.wr32 bus.intConPa (gpnCon &&& 0xFFFFFFF0)
  if (← Hal.probeRd32 bus.resetConPa) != 0xDEADFA17 &&
     (← Hal.probeRd32 bus.resetDatPa) != 0xDEADFA17 then
    let con ← Hal.rd32 bus.resetConPa
    Hal.wr32 bus.resetConPa ((con &&& 0xFFFFFF0F) ||| 0x00000010)
    let dat0 ← Hal.rd32 bus.resetDatPa
    Hal.wr32 bus.resetDatPa (dat0 &&& 0xFFFFFFFD)
    Hal.delayMs 5
    Hal.wr32 bus.resetDatPa (dat0 ||| 0x00000002)
    Hal.delayMs 160
  spiInit bus
  let r1 ← pollProbeLoop bus.spiBase 20
  if (r1 >>> 48) == 1 then return r1
  if (← Hal.probeRd32 0x1511002C) != 0xDEADFA17 &&
     (← Hal.probeRd32 0x1100101C) != 0xDEADFA17 then
    let _ ← acpmPowerOnTouch false bus
    return ← focalInit false bus
  return r1

/-- Restores clean SPI20 FIFO state, exits controller sleep if previously slept, and drains
    any stale touch report on screen wake. SError-safe if SPI20/controller is offline. -/
def wakeTouch (isQemuVirt isStallion : Bool) (bus : @& Hal.SpiTouchBus) (crcMode : UInt64) : BaseIO Unit := do
  let wasSleeping ← touchSleepingRef.get
  touchSleepingRef.set false
  if isQemuVirt then return ()
  if (← Hal.probeRd32 (bus.spiBase + regStatus)) == 0xDEADFA17 then return ()
  spiFlushFifo bus.spiBase
  Hal.wr32 (bus.spiBase + regSlaveSel) 1
  if isStallion then
    if wasSleeping then
      let w ← reinitStallionTouch bus
      touchLastWakeRespRef.set w
      if (w >>> 48) == 1 then
        let _ ← focalPoll false bus ((w >>> 40) &&& 0xFF)
    else
      let useCrc : UInt64 := if crcMode == 2 then 0 else 1
      let p ← tryProbeIds bus.spiBase useCrc
      if (p >>> 48) == 1 then
        touchLastWakeRespRef.set p
        let _ ← focalPoll false bus crcMode
      else
        let w ← reinitStallionTouch bus
        touchLastWakeRespRef.set w
        if (w >>> 48) == 1 then
          let _ ← focalPoll false bus ((w >>> 40) &&& 0xFF)
  else
    let resp ← tcmV1EnableTouchReport bus.spiBase
    let finalResp ←
      if (resp &&& 0xFF) == tcmV1Marker then pure resp
      else tryS3908Identify bus.spiBase
    touchLastWakeRespRef.set finalResp
    s3908DrainStaleReports bus 4

/-- Forces a full hardware touch reset/re-probe (`'ET'` USB command). -/
def forceWakeTouch (isQemuVirt isStallion : Bool) (bus : @& Hal.SpiTouchBus) (crcMode : UInt64) : BaseIO Unit := do
  touchSleepingRef.set true
  wakeTouch isQemuVirt isStallion bus crcMode

/-! ## 5. `ln_uk_ui_ring` (`sharedBase + 0x1000`) SPSC Push -/

def pushUiRingEvent (sharedBase : UInt64) (evType x y : UInt32) : BaseIO Bool := do
  if sharedBase == 0 then return false
  let ring := sharedBase + uiRingOff
  let h ← Hal.rd32 ring
  Hal.dmb
  let t ← Hal.rd32 (ring + 4)
  if h - t >= uiRingCap then return false
  let slot := h % uiRingCap
  let evPa := ring + 16 + slot.toUInt64 * 16
  Hal.wr32 (evPa + 0) evType
  Hal.wr32 (evPa + 4) x
  Hal.wr32 (evPa + 8) y
  Hal.wr32 (evPa + 12) (h + 1)
  Hal.dmb
  Hal.wr32 ring (h + 1)
  Hal.dmb
  Hal.dcacheCivac ring 1024
  return true

/-! ## 6. Self-Test (QEMU & Hardware) -/

def selfTestTouch (sharedBase scratchBase : UInt64) : BaseIO Bool := do
  let crcOk := crcKermitByte 0xFFFF 0x56 == 0x3834
  let d1 := decodeFocalFrame 0x21 0x00 0x02 0x1C 0x04 0xB0 0x57
  let d2 := decodeFocalFrame 0x21 0x00 0x42 0x1C 0x04 0xB0 0x00
  let d3 := decodeFocalFrame 0x20 0x00 0x00 0x00 0x00 0x00 0x00
  let s1 := decodeS3908TouchPayload
    ((1 : UInt64) ||| ((0 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 16) |||
     ((13439 : UInt64) <<< 24) ||| ((29919 : UInt64) <<< 40)) 13439 29919 1344 2992
  let s2 := decodeS3908TouchPayload
    ((1 : UInt64) ||| ((0 : UInt64) <<< 8) ||| ((0 : UInt64) <<< 16) |||
     ((6720 : UInt64) <<< 24) ||| ((14960 : UInt64) <<< 40)) 13439 29919 1344 2992
  let decOk :=
    d1 == some { state := 1, x := 540, y := 1200 } &&
    d2 == some { state := 2, x := 540, y := 1200 } &&
    d3 == some { state := 3, x := 0, y := 0 } &&
    s1 == { state := 1, x := 1343, y := 2991 } &&
    s2 == { state := 2, x := 0, y := 0 }

  -- Round-trip push into ln_uk_ui_ring (sharedBase + 0x1000) then reset indices cleanly
  let ring := sharedBase + uiRingOff
  Hal.wr32 ring 0
  Hal.wr32 (ring + 4) 0
  let pushed ← pushUiRingEvent sharedBase uiEvTap 540 1200
  let headAfter ← Hal.rd32 ring
  let evTypeRead ← Hal.rd32 (ring + 16)
  let evXRead ← Hal.rd32 (ring + 20)
  let evYRead ← Hal.rd32 (ring + 24)
  Hal.wr32 ring 0
  Hal.wr32 (ring + 4) 0
  let ringOk := pushed && headAfter == 1 && evTypeRead == uiEvTap && evXRead == 540 && evYRead == 1200

  let qBus := mkStallionTouchBus ()
  sleepTouch true false qBus
  let slp1 ← isSleeping
  wakeTouch true false qBus 1
  let slp2 ← isSleeping
  let slpOk := slp1 && (!slp2)

  let ok := crcOk && decOk && ringOk && slpOk
  Console.puts scratchBase "QEMU Touch      : "
  if ok then Console.println scratchBase "PASS (FT3683U/CRC16/ui_ring)"
  else Console.println scratchBase "FAIL"
  return ok

end Touch

end SiloEl2
