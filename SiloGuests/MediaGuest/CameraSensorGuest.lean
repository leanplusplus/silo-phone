import SiloPlatform.Types
import SiloPlatform.StopOnBadIndex

/-! Pure-Lean 4 EL1 MediaGuest Camera Sensor Sequencer (`Sony IMX858` & `Samsung S5KGNK`).

    - Ported from `SiloEl2.CameraSensor` for isolated EL1 execution.
    - Issues ALL sensor I2C ops exclusively through `HVC_I2C_CAM = 0x0205`, strictly
      allowlisting `hsi2c_2/3/4/5` camera sensor addresses.
    - PMIC (`SLG51002`), MCLK (`CMU_TOP`/`GPIO_PERIC0`), `TZPC`, and `S2MPU_ISPFE` stay in EL2. -/

namespace MediaGuest

namespace CameraSensorGuest

/-! ## 1. Freestanding EL1 Guest HAL Externs -/

@[extern "media_guest_rd8"]           opaque rd8         (pa : UInt64) : BaseIO UInt8
@[extern "media_guest_rd32"]          opaque rd32LeMem   (pa : UInt64) : BaseIO UInt32
@[extern "media_guest_rd64"]          opaque rd64LeMem   (pa : UInt64) : BaseIO UInt64
@[extern "media_guest_wr8"]           opaque wr8         (pa : UInt64) (v : UInt8) : BaseIO Unit
@[extern "media_guest_wr32"]          opaque wr32LeMem   (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "media_guest_wr64"]          opaque wr64LeMem   (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "media_guest_memzero"]       opaque memzero     (pa len : UInt64) : BaseIO Unit
@[extern "media_guest_dcache_civac"]  opaque dcacheCivac (pa sz : UInt64) : BaseIO Unit
@[extern "media_guest_delay_ms"]      opaque delayMs     (ms : UInt64) : BaseIO Unit
@[extern "media_guest_yield"]         opaque hvcYield    : BaseIO Unit
@[extern "media_guest_console_puts"]  opaque consolePuts (s : @& String) : BaseIO Unit
@[extern "media_guest_i2c_cam"]       opaque hvcI2cCam   (busId addr7 isRead widthBytes reg16 val : UInt64) : BaseIO UInt64
@[extern "media_guest_fb_flip"]       opaque hvcFbFlip   (a0 a1 : UInt64) : BaseIO UInt64
@[extern "media_guest_neon_debayer"]  opaque neonDebayerRaw10ToFb
  (srcRawPa fbBackPa : UInt64)
  (srcW srcH srcStride fbW fbH fbStridePx trustedTopY dstX dstY bayerOrder gainShift awbGainsQ8 : UInt64) : BaseIO UInt64

/-! ## 2. Allowlisted Camera Sensor Buses & MIPI CCS/SMIA Constants -/

def okBit                : UInt64 := (1 : UInt64) <<< 63
def isSonyBit            : UInt64 := (1 : UInt64) <<< 62

def sensorSelRearGnk     : UInt64 := 0 -- Rear 50 MP Samsung S5KGNK @ hsi2c_5 (0x3D)
def sensorSelFrontImx858 : UInt64 := 1 -- Front 42 MP Sony IMX858 @ hsi2c_3 (0x1A)
def sensorSelRearUw      : UInt64 := 2 -- Rear 48 MP UW Sony IMX858 @ hsi2c_2 (0x1A)

def busHsi2c2            : UInt64 := 2 -- Rear UW IMX858
def busHsi2c3            : UInt64 := 3 -- Front IMX858
def busHsi2c4            : UInt64 := 4 -- Rear Tele / VCM / EEPROM
def busHsi2c5            : UInt64 := 5 -- Rear S5KGNK / S5KGN8

def addrRearGnk          : UInt64 := 0x3D
def addrRearGn8          : UInt64 := 0x56
def addrFrontImx858      : UInt64 := 0x1A
def addrRearUw           : UInt64 := 0x1A
def addrPmicSlg51002     : UInt64 := 0x75 -- Strictly FORBIDDEN in EL1!

def chipIdRearGnk        : UInt64 := 0x08EF
def chipIdFrontImx858    : UInt64 := 0x0858
def chipIdRearUw         : UInt64 := 0x0858

def regS5kModelId        : UInt64 := 0x0000
def regS5kRevNum         : UInt64 := 0x0002
def regFrameCount        : UInt64 := 0x0005
def regSonyModelId       : UInt64 := 0x0016
def regSonyRevNum        : UInt64 := 0x0018
def regModeSelect        : UInt64 := 0x0100
def regSwReset           : UInt64 := 0x0103
def regCsiChannelId      : UInt64 := 0x0110
def regCsiSignalingMode  : UInt64 := 0x0111
def regCsiDataFormat     : UInt64 := 0x0112
def regCsiLaneMode       : UInt64 := 0x0114
def regExckFreq          : UInt64 := 0x0136
def regCoarseIntegTime   : UInt64 := 0x0202
def regAnaGainGlobal     : UInt64 := 0x0204
def regPllMode8          : UInt64 := 0x0310
def regFrameLengthLines  : UInt64 := 0x0340
def regLineLengthPck     : UInt64 := 0x0342
def regXOutputSize       : UInt64 := 0x034C
def regYOutputSize       : UInt64 := 0x034E
def regTestPatternMode   : UInt64 := 0x0600
def regPhyCtrl8          : UInt64 := 0x0808
def regReqLinkBitRateH16 : UInt64 := 0x0820

def exckFreq24576Mhz     : UInt64 := 0x1893
def csiModeDphy          : UInt64 := 0x02
def csiModeCphy          : UInt64 := 0x03
def csiLanes4            : UInt64 := 0x03
def csiTrios3            : UInt64 := 0x02
def csiFormatRaw10       : UInt64 := 0x0A0A
def previewOutW          : UInt64 := 640
def previewOutH          : UInt64 := 480
def previewFrameLines    : UInt64 := 4096
def previewLineLenPck    : UInt64 := 4800

/-! ## 3. EL1 Sensor Bus Allowlist & Pure Register Packing -/

/-- Strict EL1 allowlist: ONLY `hsi2c_2/3/4/5` camera sensor addresses; PMIC/MCLK/TZPC denied. -/
def isAllowedCamI2cOp (busId addr7 : UInt64) : Bool :=
  if busId == busHsi2c2 then addr7 == addrRearUw
  else if busId == busHsi2c3 then addr7 == addrFrontImx858
  else if busId == busHsi2c4 then
    addr7 == 0x1A || addr7 == 0x3D || addr7 == 0x56 || addr7 == 0x0C || addr7 == 0x50
  else if busId == busHsi2c5 then addr7 == addrRearGnk || addr7 == addrRearGn8
  else false

@[inline] def isImx858Sel (sensorSel : UInt64) : Bool :=
  sensorSel == sensorSelFrontImx858 || sensorSel == sensorSelRearUw

def sensorBusIdPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then busHsi2c5
  else if sensorSel == sensorSelRearUw then busHsi2c2
  else busHsi2c3

def sensorI2cAddrPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then addrRearGnk
  else if sensorSel == sensorSelRearUw then addrRearUw
  else addrFrontImx858

def sensorModelRegPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then regS5kModelId else regSonyModelId

def sensorRevRegPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then regS5kRevNum else regSonyRevNum

def isRealFrameTicking (modeSel fcBefore fcAfter : UInt64) : Bool :=
  modeSel == 1 && fcAfter != fcBefore && fcAfter != 0xFF

def packSensorProbeInfo (ok rev frameCnt modeSel modelId xOut : UInt64) : UInt64 :=
  (if ok != 0 then okBit else 0) |||
  ((rev &&& 0xFF) <<< 52) |||
  ((frameCnt &&& 0xFF) <<< 44) |||
  ((modeSel &&& 0xF) <<< 40) |||
  ((modelId &&& 0xFFFF) <<< 16) |||
  (xOut &&& 0xFFFF)

/-! ## 4. `HVC_I2C_CAM = 0x0205` Sensor Register Sequencing -/

def camI2cWrite16Val8 (busId addr7 reg16 val8 : UInt64) : BaseIO UInt64 := do
  if !isAllowedCamI2cOp busId addr7 then return 0
  hvcI2cCam busId addr7 0 1 reg16 (val8 &&& 0xFF)

def camI2cWrite16Val16 (busId addr7 reg16 val16 : UInt64) : BaseIO UInt64 := do
  if !isAllowedCamI2cOp busId addr7 then return 0
  hvcI2cCam busId addr7 0 2 reg16 (val16 &&& 0xFFFF)

def camI2cRead16 (busId addr7 reg16 numBytes : UInt64) : BaseIO UInt64 := do
  if !isAllowedCamI2cOp busId addr7 then return 0
  if numBytes != 1 && numBytes != 2 then return 0
  hvcI2cCam busId addr7 1 numBytes reg16 0

def probeSensorInfo (sensorSel : UInt64) : BaseIO UInt64 := do
  if sensorSel > 2 then return 0
  let busId := sensorBusIdPure sensorSel
  let addr := sensorI2cAddrPure sensorSel
  let rId ← camI2cRead16 busId addr (sensorModelRegPure sensorSel) 2
  if (rId &&& okBit) == 0 then return 0
  let modelId := rId &&& 0xFFFF
  let rRev ← camI2cRead16 busId addr (sensorRevRegPure sensorSel) 1
  let rev := if (rRev &&& okBit) != 0 then rRev &&& 0xFF else 0
  let rFc ← camI2cRead16 busId addr regFrameCount 1
  let fc := if (rFc &&& okBit) != 0 then rFc &&& 0xFF else 0
  let rMode ← camI2cRead16 busId addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  let rX ← camI2cRead16 busId addr regXOutputSize 2
  let xOut := if (rX &&& okBit) != 0 then rX &&& 0xFFFF else 0
  return packSensorProbeInfo 1 rev fc modeSel modelId xOut

private def writeImx858StreamInit (busId addr patMode : UInt64) : BaseIO Bool := do
  if (← camI2cWrite16Val8 busId addr regModeSelect 0x00) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regExckFreq exckFreq24576Mhz) == 0 then return false
  if (← camI2cWrite16Val8 busId addr regCsiChannelId 0x00) == 0 then return false
  if (← camI2cWrite16Val8 busId addr regCsiSignalingMode csiModeDphy) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regCsiDataFormat csiFormatRaw10) == 0 then return false
  if (← camI2cWrite16Val8 busId addr regCsiLaneMode csiLanes4) == 0 then return false
  if (← camI2cWrite16Val8 busId addr regPllMode8 0x01) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regFrameLengthLines previewFrameLines) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regLineLengthPck previewLineLenPck) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regXOutputSize previewOutW) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regYOutputSize previewOutH) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regTestPatternMode patMode) == 0 then return false
  if (← camI2cWrite16Val8 busId addr regModeSelect 0x01) == 0 then return false
  return true

private def writeS5kgnkStreamInit (busId addr patMode : UInt64) : BaseIO Bool := do
  if (← camI2cWrite16Val16 busId addr regModeSelect 0x0000) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regExckFreq exckFreq24576Mhz) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regXOutputSize previewOutW) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regYOutputSize previewOutH) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regTestPatternMode patMode) == 0 then return false
  if (← camI2cWrite16Val16 busId addr regModeSelect 0x0100) == 0 then return false
  return true

def startSensorStream (sensorSel patMode : UInt64) : BaseIO Bool := do
  if sensorSel > 2 then return false
  let busId := sensorBusIdPure sensorSel
  let addr := sensorI2cAddrPure sensorSel
  if isImx858Sel sensorSel then writeImx858StreamInit busId addr patMode
  else writeS5kgnkStreamInit busId addr patMode

def setExposureAndGain (sensorSel expLines anaGain : UInt64) : BaseIO Bool := do
  if sensorSel > 2 then return false
  let busId := sensorBusIdPure sensorSel
  let addr := sensorI2cAddrPure sensorSel
  if isImx858Sel sensorSel then
    let ok1 ← camI2cWrite16Val8 busId addr regCoarseIntegTime ((expLines >>> 8) &&& 0xFF)
    let ok2 ← camI2cWrite16Val8 busId addr (regCoarseIntegTime + 1) (expLines &&& 0xFF)
    let ok3 ← camI2cWrite16Val8 busId addr regAnaGainGlobal ((anaGain >>> 8) &&& 0xFF)
    let ok4 ← camI2cWrite16Val8 busId addr (regAnaGainGlobal + 1) (anaGain &&& 0xFF)
    return ok1 != 0 && ok2 != 0 && ok3 != 0 && ok4 != 0
  else
    let ok1 ← camI2cWrite16Val16 busId addr regCoarseIntegTime expLines
    let ok2 ← camI2cWrite16Val16 busId addr regAnaGainGlobal anaGain
    return ok1 != 0 && ok2 != 0

/-! ## 5. Kernel-Checked `decide` Proof Bundles -/

theorem cam_i2c_allowlist_enforced :
    isAllowedCamI2cOp busHsi2c2 addrRearUw == true &&
    isAllowedCamI2cOp busHsi2c3 addrFrontImx858 == true &&
    isAllowedCamI2cOp busHsi2c5 addrRearGnk == true &&
    isAllowedCamI2cOp busHsi2c5 addrRearGn8 == true &&
    isAllowedCamI2cOp busHsi2c3 addrPmicSlg51002 == false &&
    isAllowedCamI2cOp busHsi2c5 addrPmicSlg51002 == false &&
    isAllowedCamI2cOp 0 addrFrontImx858 == false &&
    isAllowedCamI2cOp 1 addrRearGnk == false &&
    isAllowedCamI2cOp 99 addrRearGnk == false := by
  decide

theorem cam_sensor_ticking_and_packing_verified :
    let pr := packSensorProbeInfo 1 0x02 0x05 1 chipIdFrontImx858 640
    isRealFrameTicking 1 0x00 0x01 == true &&
    isRealFrameTicking 1 0x00 0xFF == false &&
    isRealFrameTicking 0 0x00 0x01 == false &&
    (pr &&& okBit) != 0 &&
    ((pr >>> 16) &&& 0xFFFF) == 0x0858 &&
    (pr &&& 0xFFFF) == 640 := by
  decide

end CameraSensorGuest

end MediaGuest
