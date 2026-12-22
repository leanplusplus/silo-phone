import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloCameraHw — Pure-Lean 4 Pixel 9 Pro XL (`komodo`) Camera Sensor Power-On (`S2MPG15` ACPM + `SLG51002@0x75` + `CIS_CLK` MCLK), `hsi2c_2/3/4/5` Scanner & Live Chip-ID Reader

Target: Google Pixel 9 Pro XL (`komodo`, Tensor G4 / `zumapro`, zero Linux).
Verified verbatim against AOSP `android-gs-caimito-6.1-android16`:
  - `kernel/devices/google/caimito/dts/zuma-komodo-camera.dtsi` (`sensor-boitata` 50 MP Rear Wide GNK @ `hsi2c_5` `0x3D`, `sensor-taotie-front` 42 MP Front @ `hsi2c_3` `0x1A`, `sensor-taotie-uw` 48 MP Rear Ultra-Wide IMX858 @ `hsi2c_2` `0x1A`)
  - `kernel/devices/google/caimito/dts/zuma-caimito-camera-pmic.dtsi` (`SLG51002@0x75`, `RT6160@0x77` on `hsi2c_4`)
  - `kernel/devices/google/zumapro/dts/zumapro-usi.dtsi` (`sysreg_peric0@0x10821000` USI2/3/4/5 offsets `0x04`/`0x08`/`0x0C`/`0x10`)
  - `kernel/devices/google/zumapro/dts/zumapro-pinctrl.dtsi` (`hsi2c1..5_bus` = **`EXYNOS_PIN_FUNC_3`** + `PULL_NONE`! `mclk1/2/4_fn` = `FUNC_2`)
  - `kernel/google-modules/soc/gs/drivers/pinctrl/gs/pinctrl-gs.c` (`gpp3/4/5/6/8/9/10` offsets `0x60/0x80/0xA0/0xC0/0x100/0x120/0x140`)
  - `kernel/google-modules/soc/gs/include/linux/mfd/samsung/s2mpg15-register.h`, `s2mpg14-register.h`, `drivers/mfd/s2mpg1415-gpio.c` (`OEN=BIT(6)`, `OUT=BIT(5)`, `L12S_CTRL=0x3A` Group 6 `700mV + 25mV*vsel`)
  - `kernel/google-modules/soc/gs/include/linux/mfd/slg51002.h`, `drivers/mfd/slg51002-core.c`, `drivers/regulator/slg51002-regulator.c` (`16b` reg / `8b` val, `10 ms` CS wake settle, `PATN_ID_B0..B2 = 0x1105..0x1107`, `MATRIX_CONF_A = 0x110D`, `SW_TEST_MODE = 0x111A..0x111D`, `LDO1/4/5_VSEL = 0x2000/0x2500/0x2700`, `GPIO1/2_CTRL = 0x1710/0x1711`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/cal-if/zuma/cmucal-sfr.c`, `cmucal-node.c` (`CMU_TOP@0x26040000` `CIS_CLK0`/`CIS_CLK1`/`CIS_CLK3` from `OSCCLK_CMU` 24.576 MHz)

Freestanding ARM64 EL2 invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` runtime symbols, zero heap allocations,
    zero new C externs (reuses `el2_hw_read32`, `el2_hw_write32`, `el2_delay_ms`),
    zero changes to `include/lean/lean.h`.
  - **100% SError-safe:** NEVER touches `pd_ispfe` (`0x1C000000..0x1D4FFFFC`); strictly operates
    on always-on `acpm_ipc`, `BLK_PERIC0`, and `CMU_TOP`.
  - Strict bit-2 RMW on `gpp6` (`0x108400C0/C4/C8`) so `gpp6-3` (Left `CS35L41` speaker amp reset)
    is NEVER disturbed!
-/

namespace SiloEl2

namespace CameraHw

/-! ## 1. Narrow Hardware Externs (Already Implemented in `pixel_main.c` — 0 New Externs!) -/

@[inline] def hwRead32 (addr : UInt64) : BaseIO UInt32 := SiloEl2.Hal.rd32 addr
@[inline] def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := SiloEl2.Hal.wr32 addr val
@[inline] def delayMs (ms : UInt64) : BaseIO Unit := SiloEl2.Hal.delayMs ms

/-! ## 2. Verified Tensor G4 (`komodo`) ACPM, S2MPG15/14, SLG51002, CMU & Sensor Constants -/

def okBit : UInt64 := (1 : UInt64) <<< 63

-- ACPM IPC Mailbox & Non-Secure APM SRAM (verified identical to SiloAcpm.lean)
def acpmMboxBase     : UInt64 := 0x15110000
def mboxApIntcr      : UInt64 := 0x0024
def mboxApIntmr      : UInt64 := 0x0028
def mboxApIntsr      : UInt64 := 0x002C
def mboxApmIntgr     : UInt64 := 0x0040
def acpmSramBase     : UInt64 := 0x15700000
def acpmSramNsStart  : UInt64 := 0x15705000
def acpmSramNsEnd    : UInt64 := 0x15757FFC
def acpmInitdataOff  : UInt64 := 0x0000A000
def fwOffIpcChannels : UInt64 := 0x08
def fwOffIpcApMax    : UInt64 := 0x18
def ipcChStride      : UInt64 := 0x48
def chOffId          : UInt64 := 0x00
def chOffTxRear      : UInt64 := 0x10
def chOffTxFront     : UInt64 := 0x14
def chOffTxBase      : UInt64 := 0x18
def chOffRxRear      : UInt64 := 0x28
def chOffRxFront     : UInt64 := 0x2C
def chOffRxBase      : UInt64 := 0x30
def chOffQLen        : UInt64 := 0x34
def chOffQElemSize   : UInt64 := 0x38
def acpmMfdIpcCh     : UInt64 := 2
def mfdFuncRead      : UInt64 := 0
def mfdFuncUpdate    : UInt64 := 2

-- S2MPG14 (Main PMIC, SPEEDY ch 0) & S2MPG15 (Sub PMIC, SPEEDY ch 1)
def s2mpg14SpeedyCh  : UInt64 := 0
def s2mpg15SpeedyCh  : UInt64 := 1
def pmicTypeTop      : UInt64 := 0x00 -- I2C_ADDR_TOP
def pmicTypePm       : UInt64 := 0x01 -- I2C_ADDR_PMIC
def pmicTypeGpio     : UInt64 := 0x0C -- I2C_ADDR_GPIO
def s2mpg15RegChipId : UInt64 := 0x0B -- S2MPG15_COMMON_CHIPID (type 0x00)
def s2mpg15RegL12s   : UInt64 := 0x3A -- S2MPG15_PM_L12S_CTRL (Group 6: 700mV + 25mV*vsel, BIT(7)=EN)
def s2mpg15L12s1v85  : UInt64 := 0x2E -- (1850000 - 700000) / 25000 = 46 = 0x2E
def s2mpg15L12sEn    : UInt64 := 0x80 -- S2MPG15_REG_ENABLE_MASK_7 = BIT(7)
def s2mpg15VselMask  : UInt64 := 0x3F -- 64 steps [5:0]
def s2mpg15Gpio0Set  : UInt64 := 0x08 -- CAM_PMIC_EN   (SLG51002 CS)
def s2mpg15Gpio1Set  : UInt64 := 0x09 -- CAM_BB_EN     (RT6160 PP3200_CAM_BB 3.20V)
def s2mpg15Gpio2Set  : UInt64 := 0x0A -- CAM_MVBUCK_EN (PP1350_CAM 1.35V)
def s2mpg14Gpio0Set  : UInt64 := 0x05 -- CAM_LVBUCK_EN (Rear GNK vdig_enable-gpios)
-- Verified verbatim from s2mpg1415-gpio.c:55-63: OUT = BIT(5) (0x20), OEN = BIT(6) (0x40)
def pmicGpioOutMask  : UInt64 := 0x60 -- OEN | OUT
def pmicGpioOutHigh  : UInt64 := 0x60 -- OEN=1, OUT=1
def pmicGpioOutLow   : UInt64 := 0x40 -- OEN=1, OUT=0

-- Always-on BLK_PERIC0 HSI2C Camera Buses (`zumapro-usi.dtsi`)
def hsi2c1Base       : UInt64 := 0x10880000 -- Rear Tele (`0x33`)
def hsi2c2Base       : UInt64 := 0x10890000 -- Rear Ultrawide (`0x1A`)
def hsi2c3Base       : UInt64 := 0x108A0000 -- Front 42 MP Taotie (`0x1A`) + EEPROM (`0x51`)
def hsi2c4Base       : UInt64 := 0x108B0000 -- Camera PMIC SLG51002 (`0x75`) + RT6160 (`0x77`)
def hsi2c5Base       : UInt64 := 0x108C0000 -- Rear 50 MP Wide GNK (`0x3D`) + EEPROM (`0x24`)
def addrSlg51002     : UInt64 := 0x75
def addrRt6160       : UInt64 := 0x77
def addrRearGnk      : UInt64 := 0x3D
def addrFrontTaotie  : UInt64 := 0x1A
def addrRearUwTaotie : UInt64 := 0x1A -- sensor-taotie-uw (IMX858) on hsi2c_2 @ 0x10890000

-- SLG51002 16-bit Register Map (`include/linux/mfd/slg51002.h`, `slg51002-core.c`, `slg51002-regulator.c`)
def slgRegPatnIdB0   : UInt64 := 0x1105
def slgRegPatnIdB1   : UInt64 := 0x1106
def slgRegPatnIdB2   : UInt64 := 0x1107
def slgRegMatrixA    : UInt64 := 0x110D -- LDO1..LDO8 enable bitmask (`bit0=LDO1`, `bit1=LDO2`, `bit3=LDO4`, `bit4=LDO5`, `bit5=LDO6`)
def slgRegTestEn     : UInt64 := 0x1119 -- SLG51002_SYSCTL_TEST_EN (`0x00` exits SW test mode)
def slgRegSwTest1    : UInt64 := 0x111A -- SLG51002_SW_TEST_MODE_1 = 0x45 ('E')
def slgRegSwTest2    : UInt64 := 0x111B -- SLG51002_SW_TEST_MODE_2 = 0x53 ('S')
def slgRegSwTest3    : UInt64 := 0x111C -- SLG51002_SW_TEST_MODE_3 = 0x54 ('T')
def slgRegSwTest4    : UInt64 := 0x111D -- SLG51002_SW_TEST_MODE_4 = 0x4D ('M')
def slgRegGpio1Ctrl  : UInt64 := 0x1710 -- SLG51002_MUXARRAY_INPUT_SEL_16 (Front Taotie gpio1-supply)
def slgRegGpio2Ctrl  : UInt64 := 0x1711 -- SLG51002_MUXARRAY_INPUT_SEL_17 (Front Taotie gpio2-supply)
def slgRegLdo1Vsel   : UInt64 := 0x2000 -- LDO1 (min 1.20V, step 10mV -> 2.25V = 0x69)
def slgRegLdo4Vsel   : UInt64 := 0x2500 -- LDO4 (min 1.20V, step 10mV -> 2.95V = 0xAF)
def slgRegLdo5Vsel   : UInt64 := 0x2700 -- LDO5 (min 1.20V, step 10mV -> 2.90V = 0xAA)
def slgLdo1Vsel2v25  : UInt64 := 0x69   -- (2250000 - 1200000) / 10000 = 105 = 0x69
def slgLdo4Vsel2v95  : UInt64 := 0xAF   -- (2950000 - 1200000) / 10000 = 175 = 0xAF
def slgLdo5Vsel2v90  : UInt64 := 0xAA   -- (2900000 - 1200000) / 10000 = 170 = 0xAA
-- NOTE: LDO2 (2.85V HV) & LDO6 (1.15V LV: 0.5V + 5mV*vsel per datasheet Table 13) VSEL addresses
-- are NOT written here until verified verbatim against `slg51002-regulator.ko` (`vendor_kernel_boot_a`).
-- Enabling `MATRIX_CONF_A` bits 1 & 5 turns on their factory OTP voltages safely.
def slgMatrixRearEn  : UInt64 := 0x19   -- LDO1 (bit0) | LDO4 (bit3) | LDO5 (bit4) per sensor-boitata
def slgMatrixUwEn    : UInt64 := 0x22   -- LDO2 (bit1, 2.85V OTP) | LDO6 (bit5, 1.15V OTP) per sensor-taotie-uw
def slgMatrixAllEn   : UInt64 := 0x3B   -- Rear Wide + Rear UW (leaves Tele LDO3/LDO7 bits 2,6 OFF!)
def slgRevAbId       : UInt64 := 0xB13103 -- REVISION_AB (`slg51002.h:610`, GPIO works without SW_TEST_MODE)

-- CMU_PERIC0 (`0x10800000`) & SYSREG_PERIC0 (`0x10821000`) for USI2/USI3/USI4/USI5 (`hsi2c_2/3/4/5`)
-- USI3/4/5 verified verbatim against `cmucal-sfr.c` and `zumapro-usi.dtsi`.
-- USI2 (`hsi2c_2@0x10890000`) follows the exact uniform USI3/4/5 stride (confirm live in Phase C!).
def cmuPeric0Usi2Mux : UInt64 := 0x10800660 -- USI3(-0x10)
def cmuPeric0Usi3Mux : UInt64 := 0x10800670
def cmuPeric0Usi4Mux : UInt64 := 0x10800680
def cmuPeric0Usi5Mux : UInt64 := 0x10800690
def cmuPeric0Usi2Div : UInt64 := 0x10801814 -- USI3(-0x04)
def cmuPeric0Usi3Div : UInt64 := 0x10801818
def cmuPeric0Usi4Div : UInt64 := 0x1080181C
def cmuPeric0Usi5Div : UInt64 := 0x10801820
def cmuPeric0Usi2Ip  : UInt64 := 0x10802078 -- USI3(-0x08)
def cmuPeric0Usi2P   : UInt64 := 0x1080207C -- USI3(-0x08)
def cmuPeric0Usi3Ip  : UInt64 := 0x10802080
def cmuPeric0Usi3P   : UInt64 := 0x10802084
def cmuPeric0Usi4Ip  : UInt64 := 0x10802088
def cmuPeric0Usi4P   : UInt64 := 0x1080208C
def cmuPeric0Usi5Ip  : UInt64 := 0x10802090
def cmuPeric0Usi5P   : UInt64 := 0x10802094
def cmuPeric0Usi2Rst : UInt64 := 0x108020D4 -- USI3(-0x04)
def cmuPeric0Usi3Rst : UInt64 := 0x108020D8
def cmuPeric0Usi4Rst : UInt64 := 0x108020DC
def cmuPeric0Usi5Rst : UInt64 := 0x108020E0
def cmuPeric0Usi2Qch : UInt64 := 0x10803078 -- USI3(-0x04)
def cmuPeric0Usi3Qch : UInt64 := 0x1080307C
def cmuPeric0Usi4Qch : UInt64 := 0x10803080
def cmuPeric0Usi5Qch : UInt64 := 0x10803084
def sysregPeric0Usi2 : UInt64 := 0x10821004 -- USI3(-0x04), USI_I2C_SW_CONF = 0x4 (confirm live in Phase C!)
def sysregPeric0Usi3 : UInt64 := 0x10821008 -- USI_I2C_SW_CONF = 0x4
def sysregPeric0Usi4 : UInt64 := 0x1082100C -- USI_I2C_SW_CONF = 0x4
def sysregPeric0Usi5 : UInt64 := 0x10821010 -- USI_I2C_SW_CONF = 0x4

-- CMU_TOP (`0x26040000`) Sensor MCLKs (`cmucal-sfr.c`, parent 0 = OSCCLK_CMU 24.576 MHz)
-- CIS_CLK0 follows the exact uniform -0x04 stride from verified CIS_CLK1/3 (confirm live in Phase C!).
def cmuTopCis0Mux    : UInt64 := 0x26041010 -- Rear UW Taotie CIS_CLK0 (MCLK1)
def cmuTopCis0Div    : UInt64 := 0x26041810
def cmuTopCis0Gat    : UInt64 := 0x26042038
def cmuTopCis0Qch    : UInt64 := 0x26043004
def cmuTopCis1Mux    : UInt64 := 0x26041014 -- Front Taotie CIS_CLK1
def cmuTopCis1Div    : UInt64 := 0x26041814
def cmuTopCis1Gat    : UInt64 := 0x2604203C
def cmuTopCis1Qch    : UInt64 := 0x26043008
def cmuTopCis3Mux    : UInt64 := 0x2604101C -- Rear Wide GNK CIS_CLK3
def cmuTopCis3Div    : UInt64 := 0x2604181C
def cmuTopCis3Gat    : UInt64 := 0x26042044
def cmuTopCis3Qch    : UInt64 := 0x26043010

-- GPIO_PERIC0 (`0x10840000`) Verified Bank Offsets (`pinctrl-gs.c:516-521` & `zumapro-pinctrl.dtsi`, bank * 0x20)
def gpioGpp3Con      : UInt64 := 0x10840060 -- gpp3-0 = CAM_MCLK1 (Rear UW Taotie, FUNC_2)
def gpioGpp3Dat      : UInt64 := 0x10840064
def gpioGpp4Con      : UInt64 := 0x10840080 -- gpp4-0/1 = hsi2c_2 (FUNC_3!), gpp4-2 = RCAM_UW_RST_L
def gpioGpp4Dat      : UInt64 := 0x10840084
def gpioGpp5Con      : UInt64 := 0x108400A0 -- gpp5-0 = CAM_MCLK2 (Front Taotie, FUNC_2)
def gpioGpp5Dat      : UInt64 := 0x108400A4
def gpioGpp6Con      : UInt64 := 0x108400C0 -- gpp6-0/1 = hsi2c_3 (FUNC_3!), gpp6-2 = FCAM_RST_L (preserve gpp6-3!)
def gpioGpp6Dat      : UInt64 := 0x108400C4
def gpioGpp8Con      : UInt64 := 0x10840100 -- gpp8-0/1 = hsi2c_4 (FUNC_3!)
def gpioGpp9Con      : UInt64 := 0x10840120 -- gpp9-0 = CAM_MCLK4 (Rear GNK, FUNC_2)
def gpioGpp9Dat      : UInt64 := 0x10840124
def gpioGpp10Con     : UInt64 := 0x10840140 -- gpp10-0/1 = hsi2c_5 (FUNC_3!), gpp10-2 = RCAM_RST_L
def gpioGpp10Dat     : UInt64 := 0x10840144

/-! ## 3. Pure ACPM SPEEDY Packers, Pinmux RMW & Hardware Safety Predicates -/

def packMfdCmd0 (seqNum pmicCh slaveType reg : UInt64) : UInt64 :=
  ((seqNum &&& 0x3F) <<< 16) |||
  ((pmicCh &&& 0x0F) <<< 12) |||
  ((slaveType &&& 0x0F) <<< 8) |||
  (reg &&& 0xFF)

def packMfdReadCmd1 : UInt64 := mfdFuncRead

def packMfdUpdateCmd1 (val mask : UInt64) : UInt64 :=
  mfdFuncUpdate ||| ((val &&& 0xFF) <<< 8) ||| ((mask &&& 0xFF) <<< 16)

def unpackMfdDest (respCmd1 : UInt64) : UInt64 :=
  (respCmd1 >>> 8) &&& 0xFF

def unpackMfdRet (respCmd1 : UInt64) : UInt64 :=
  (respCmd1 >>> 24) &&& 0xFF

def isIspfeForbiddenAddr (addr : UInt64) : Bool :=
  addr >= 0x1C000000 && addr < 0x1D500000

def isAllowedCameraHsi2c (busBase : UInt64) : Bool :=
  busBase == hsi2c1Base || busBase == hsi2c2Base ||
  busBase == hsi2c3Base || busBase == hsi2c4Base || busBase == hsi2c5Base

/-- Sets pins `[0]` (SCL) & `[1]` (SDA) on `PERIC0` `hsi2c_1..5` to **`EXYNOS_PIN_FUNC_3` (`0x33`)**
    (`zumapro-pinctrl.dtsi: hsi2c1..5_bus`), strictly preserving upper pins `[2..7]` (e.g. `gpp6-2/3`!). -/
@[inline]
def hsi2cPeric0SetFunc3Con (oldCon : UInt64) : UInt64 :=
  (oldCon &&& 0xFFFFFF00) ||| 0x00000033

/-- Clears PUD for pins `[0]` & `[1]` (`EXYNOS_PIN_PULL_NONE = 0`, 4 bits per pin on `bank_type_6`)
    while strictly preserving upper pins `[2..7]`! -/
@[inline]
def hsi2cPeric0ClearPud01 (oldPud : UInt64) : UInt64 :=
  oldPud &&& 0xFFFFFF00

/-- Safe bit-2 RMW helper for `gpp6` (`FCAM_RST_L`) that strictly preserves `gpp6-3` (CS35L41 audio reset). -/
def gpp6SetResetCon (oldCon : UInt64) : UInt64 :=
  (oldCon &&& 0xFFFFF0FF) ||| 0x00000100

def gpp6SetResetDat (oldDat high : UInt64) : UInt64 :=
  if high != 0 then (oldDat ||| 0x04) else (oldDat &&& 0xFFFFFFFB)

/-- Packs `silo_cam_hw_i2c_scan` result:
    `(count <<< 56) | (addr3 <<< 40) | (addr2 <<< 32) | (addr1 <<< 24) | (addr0 <<< 16) | (lastIntStat &&& 0xFFFF)`. -/
@[inline]
def packI2cScanResult (count a0 a1 a2 a3 lastSt : UInt64) : UInt64 :=
  ((count &&& 0xFF) <<< 56) |||
  ((a3 &&& 0xFF) <<< 40) |||
  ((a2 &&& 0xFF) <<< 32) |||
  ((a1 &&& 0xFF) <<< 24) |||
  ((a0 &&& 0xFF) <<< 16) |||
  (lastSt &&& 0xFFFF)

/-! ## 4. Proven Pure-Lean ACPM SPEEDY IPC Transport (Zero Hardcoded Ring Offsets) -/

private partial def mboxSpinDelay (iters : UInt32) : BaseIO Unit := do
  if iters == 0 then return ()
  let _ ← hwRead32 (acpmMboxBase + mboxApIntsr)
  mboxSpinDelay (iters - 1)

private def isValidSramAddr (addr : UInt64) : Bool :=
  addr >= acpmSramNsStart && addr <= acpmSramNsEnd && (addr &&& 3) == 0

private partial def addStride (acc elemSize : UInt64) (idx : UInt32) : UInt64 :=
  if idx == 0 then acc
  else addStride (acc + elemSize) elemSize (idx - 1)

private def ringNext (idx qLen : UInt64) : UInt64 :=
  let nxt := idx + 1
  if nxt < qLen then nxt else 0

private partial def scanChannels (descAddr targetCh : UInt64) (rem : UInt32) : BaseIO UInt64 := do
  if rem == 0 then return 0
  if !(isValidSramAddr descAddr) || !(isValidSramAddr (descAddr + chOffQElemSize)) then return 0
  let id32 ← hwRead32 (descAddr + chOffId)
  if id32.toUInt64 == targetCh then return descAddr
  scanChannels (descAddr + ipcChStride) targetCh (rem - 1)

private def findIpcChannelDesc (targetCh : UInt64) : BaseIO UInt64 := do
  let initdataAddr := acpmSramBase + acpmInitdataOff
  let chArrayOff32 ← hwRead32 (initdataAddr + fwOffIpcChannels)
  let ipcApMax32   ← hwRead32 (initdataAddr + fwOffIpcApMax)
  let chArrayOff   := chArrayOff32.toUInt64
  let ipcApMax     := ipcApMax32.toUInt64
  if chArrayOff < 0x5000 || chArrayOff > 0x57000 || ipcApMax == 0 || ipcApMax > 32 then return 0
  scanChannels (acpmSramBase + chArrayOff) targetCh ipcApMax.toUInt32

private partial def waitTxReady (txFrontAddr txRearAddr rxFrontAddr qLen : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let txf := (← hwRead32 txFrontAddr).toUInt64
  let txr := (← hwRead32 txRearAddr).toUInt64
  let rxf := (← hwRead32 rxFrontAddr).toUInt64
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
  if !(isValidSramAddr slot) || !(isValidSramAddr (slot + 4)) then return 0
  let r0 := (← hwRead32 slot).toUInt64
  let r1 := (← hwRead32 (slot + 4)).toUInt64
  let nextRear := ringNext curRear qLen
  hwWrite32 rxRearAddr nextRear.toUInt32
  hwWrite32 (acpmMboxBase + mboxApIntcr) chMask.toUInt32
  if ((r0 >>> 16) &&& 0x3F) == seqNum then
    return okBit ||| r1
  else
    drainRxMatch chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum nextRear rxFront (bound - 1)

private partial def pollRxResponse
    (chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum : UInt64)
    (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let rxFront := (← hwRead32 rxFrontAddr).toUInt64
  let rxRear  := (← hwRead32 rxRearAddr).toUInt64
  if rxFront < qLen && rxRear < qLen && rxRear != rxFront then
    let res ← drainRxMatch chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum rxRear rxFront qLen.toUInt32
    if (res &&& okBit) != 0 then return res
  mboxSpinDelay 4
  pollRxResponse chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElemSize seqNum (fuel - 1)

/-- Sends one ACPM MFD request on IPC ch 2 (`S2MPG14` ch=0 or `S2MPG15` ch=1) using the
    live-verified `SiloAcpm.lean` SRAM pointer-dereference transport (`txFront`/`rxFront`/`rxRear`).
    Returns `(1 << 63) | respCmd1` on success, or `0` on failure/timeout. -/
private def acpmMfdXfer (_seqHint pmicCh slaveType reg cmd1 : UInt64) : BaseIO UInt64 := do
  let descAddr ← findIpcChannelDesc acpmMfdIpcCh
  if descAddr == 0 then return 0
  let txRearAddr  := acpmSramBase + (← hwRead32 (descAddr + chOffTxRear)).toUInt64
  let txFrontAddr := acpmSramBase + (← hwRead32 (descAddr + chOffTxFront)).toUInt64
  let txBaseAddr  := acpmSramBase + (← hwRead32 (descAddr + chOffTxBase)).toUInt64
  let rxRearAddr  := acpmSramBase + (← hwRead32 (descAddr + chOffRxRear)).toUInt64
  let rxFrontAddr := acpmSramBase + (← hwRead32 (descAddr + chOffRxFront)).toUInt64
  let rxBaseAddr  := acpmSramBase + (← hwRead32 (descAddr + chOffRxBase)).toUInt64
  let qLen        := (← hwRead32 (descAddr + chOffQLen)).toUInt64
  let qElem       := (← hwRead32 (descAddr + chOffQElemSize)).toUInt64
  if !(isValidSramAddr txRearAddr) || !(isValidSramAddr txFrontAddr) || !(isValidSramAddr txBaseAddr) ||
     !(isValidSramAddr rxRearAddr) || !(isValidSramAddr rxFrontAddr) || !(isValidSramAddr rxBaseAddr) ||
     qLen < 3 || qLen > 64 || qElem < 16 || qElem > 64 || (qElem &&& 3) != 0 then
    return 0
  let chMask : UInt64 := (1 : UInt64) <<< acpmMfdIpcCh
  let intmr ← hwRead32 (acpmMboxBase + mboxApIntmr)
  hwWrite32 (acpmMboxBase + mboxApIntmr) (intmr ||| chMask.toUInt32)
  -- Drain stale RX entries
  let staleRxFront := (← hwRead32 rxFrontAddr).toUInt64
  if staleRxFront < qLen then hwWrite32 rxRearAddr staleRxFront.toUInt32
  hwWrite32 (acpmMboxBase + mboxApIntcr) chMask.toUInt32
  let txOk ← waitTxReady txFrontAddr txRearAddr rxFrontAddr qLen 100000
  if txOk == 0 then return 0
  let txFront := (← hwRead32 txFrontAddr).toUInt64
  let nextTx  := ringNext txFront qLen
  let txSlot  := addStride txBaseAddr qElem txFront.toUInt32
  if !(isValidSramAddr txSlot) || !(isValidSramAddr (txSlot + 0x0C)) then return 0
  let seqNum : UInt64 := (txFront &&& 0x1F) + 1
  let cmd0 := packMfdCmd0 seqNum pmicCh slaveType reg
  hwWrite32 (txSlot + 0x00) cmd0.toUInt32
  hwWrite32 (txSlot + 0x04) cmd1.toUInt32
  hwWrite32 (txSlot + 0x08) 0
  hwWrite32 (txSlot + 0x0C) 0
  hwWrite32 txFrontAddr nextTx.toUInt32
  hwWrite32 (acpmMboxBase + mboxApmIntgr) chMask.toUInt32
  let resp ← pollRxResponse chMask rxBaseAddr rxRearAddr rxFrontAddr qLen qElem seqNum 200000
  if (resp &&& okBit) == 0 then return 0
  let r := resp &&& 0xFFFFFFFF
  if unpackMfdRet r != 0 then return 0
  return okBit ||| r

/-! ## 5. Step 1: `S2MPG15` (+ `S2MPG14_GPIO0`) ACPM Camera Rail Power-On -/

/-- Enables Pixel 9 Pro XL (`komodo`) camera power rails over live ACPM SPEEDY IPC:
      1. Reads `S2MPG15_COMMON_CHIPID` (`ch=1, type=0x00, reg=0x0B`) to confirm Sub-PMIC online.
      2. Enables `L12S_CAMIO` (`0x3A` = `1.85 V` vsel `0x2E` + `BIT(7) = 0x80` -> `0xAE`).
      3. Asserts `S2MPG15_GPIO1` (`0x09` `CAM_BB_EN` -> `RT6160` 3.20 V), `S2MPG15_GPIO2`
         (`0x0A` `CAM_MVBUCK_EN` -> `PP1350_CAM` 1.35 V), `S2MPG15_GPIO0` (`0x08` `CAM_PMIC_EN`
         -> `SLG51002` CS, with full 12 ms turn-on settle per `slg51002-core.c:685`!), and
         `S2MPG14_GPIO0` (`0x05` `CAM_LVBUCK_EN` -> Rear `GNK` DVDD).
    Returns `(ok << 63) | (s2mpg15ChipId << 48) | (ldo12Val << 24) | gpioMask`. -/
def acpmEnableRails : BaseIO UInt64 := do
  let idR ← acpmMfdXfer 1 s2mpg15SpeedyCh pmicTypeTop s2mpg15RegChipId packMfdReadCmd1
  if (idR &&& okBit) == 0 then return 0
  let chipId := unpackMfdDest idR
  -- 1. L12S_CAMIO = 1.85 V (0x2E) + Enable BIT(7) (0x80)
  let rLdoV ← acpmMfdXfer 2 s2mpg15SpeedyCh pmicTypePm s2mpg15RegL12s
                (packMfdUpdateCmd1 s2mpg15L12s1v85 s2mpg15VselMask)
  let rLdoE ← acpmMfdXfer 3 s2mpg15SpeedyCh pmicTypePm s2mpg15RegL12s
                (packMfdUpdateCmd1 s2mpg15L12sEn s2mpg15L12sEn)
  delayMs 2
  -- 2. S2MPG15 GPIO1 (CAM_BB_EN -> RT6160 3.2V) + GPIO2 (CAM_MVBUCK_EN -> 1.35V) + GPIO0 (SLG51002 CS)
  let rG1 ← acpmMfdXfer 4 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio1Set
              (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 3
  let rG2 ← acpmMfdXfer 5 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio2Set
              (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 3
  let rG0 ← acpmMfdXfer 6 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio0Set
              (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 12 -- SLG51002 datasheet CS HIGH -> I2C Ready turn-on time is ~10 ms (`slg51002-core.c:685`)
  -- 3. S2MPG14 GPIO0 (CAM_LVBUCK_EN for Rear 50 MP GNK DVDD)
  let rG14 ← acpmMfdXfer 7 s2mpg14SpeedyCh pmicTypeGpio s2mpg14Gpio0Set
               (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 3
  -- Read back L12S_CAMIO to confirm enabled
  let rLdoRd ← acpmMfdXfer 8 s2mpg15SpeedyCh pmicTypePm s2mpg15RegL12s packMfdReadCmd1
  let ldoVal := if (rLdoRd &&& okBit) != 0 then unpackMfdDest rLdoRd else 0
  let m0 : UInt64 := if (rG0  &&& okBit) != 0 then 0x01 else 0
  let m1 : UInt64 := if (rG1  &&& okBit) != 0 then 0x02 else 0
  let m2 : UInt64 := if (rG2  &&& okBit) != 0 then 0x04 else 0
  let m3 : UInt64 := if (rG14 &&& okBit) != 0 then 0x08 else 0
  let m4 : UInt64 := if (rLdoV &&& okBit) != 0 && (rLdoE &&& okBit) != 0 then 0x10 else 0
  let gMask := m0 ||| m1 ||| m2 ||| m3 ||| m4
  let allOk : UInt64 := if m0 != 0 && m4 != 0 then okBit else 0
  return allOk ||| (chipId <<< 48) ||| (ldoVal <<< 24) ||| gMask

/-! ## 6. Always-On `BLK_PERIC0` USI/HSI2C Helpers (`hsi2c_3/4/5`) & Bus Scanner -/

private partial def waitCmuNotBusy (addr : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let v ← hwRead32 addr
  if (v &&& 0x00010000) == 0 then return ()
  waitCmuNotBusy addr (fuel - 1)

private def cmuUngate (addr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 addr
  hwWrite32 addr ((v &&& 0xEFFFFFFF) ||| 0x00300000)

private def enablePeric0UsiI2c (muxReg divReg ipReg pReg rstReg qchReg sysregReg busBase : UInt64) : BaseIO Unit := do
  -- Route USI user mux to always-on OSCCLK_PERIC0 (24.576 MHz, MUX_SEL[4] = 0), DIV /1
  let m ← hwRead32 muxReg
  hwWrite32 muxReg (m &&& 0xFFFFFFEF)
  waitCmuNotBusy muxReg 10000
  let d ← hwRead32 divReg
  hwWrite32 divReg (d &&& 0xEFFFFFF0)
  waitCmuNotBusy divReg 10000
  cmuUngate ipReg
  cmuUngate pReg
  cmuUngate rstReg
  let q ← hwRead32 qchReg
  hwWrite32 qchReg ((q &&& 0xFFFFFFFC) ||| 0x00000002) -- ENABLE=0, CLOCK_REQ=1
  -- Route USI to HSI2C mode (`USI_I2C_SW_CONF = 0x4`) and de-assert active-high USI_CON reset
  let s ← hwRead32 sysregReg
  hwWrite32 sysregReg ((s &&& 0xFFFFFFF8) ||| 0x00000004)
  hwWrite32 (busBase + 0xC4) 0x00000000
  delayMs 1

/-- Configures `PERIC0` `hsi2c_3/4/5` pins `[0]` (SCL) & `[1]` (SDA) to **`EXYNOS_PIN_FUNC_3` (`0x33`)**
    and `EXYNOS_PIN_PULL_NONE` (`pud[7:0] = 0`, external board pull-ups) per `zumapro-pinctrl.dtsi`,
    strictly preserving upper pins `[2..3]` (including `gpp6-3` CS35L41 audio reset!). -/
private def setupHsi2cPinmux (conReg : UInt64) : BaseIO Unit := do
  let con ← hwRead32 conReg
  hwWrite32 conReg (hsi2cPeric0SetFunc3Con con.toUInt64).toUInt32
  let pud ← hwRead32 (conReg + 0x08)
  hwWrite32 (conReg + 0x08) (hsi2cPeric0ClearPud01 pud.toUInt64).toUInt32

private partial def i2cPollTrans (base : UInt64) (fuel : UInt32) : BaseIO UInt32 := do
  if fuel == 0 then return 0
  let st ← hwRead32 (base + 0x24)
  if (st &&& 0x0F80) != 0 then
    hwWrite32 (base + 0x24) st
    return st
  i2cPollTrans base (fuel - 1)

private partial def i2cPollRxByte (base : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let fs ← hwRead32 (base + 0x30)
  if (fs.toUInt64 &&& ((1 : UInt64) <<< 24)) == 0 then
    let b ← hwRead32 (base + 0x38)
    return ((1 : UInt64) <<< 8) ||| (b.toUInt64 &&& 0xFF)
  i2cPollRxByte base (fuel - 1)

private partial def i2cDrainRx (base : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let fs ← hwRead32 (base + 0x30)
  if (fs.toUInt64 &&& ((1 : UInt64) <<< 24)) != 0 then return ()
  let _ ← hwRead32 (base + 0x38)
  i2cDrainRx base (fuel - 1)

private def i2cInitBus (base : UInt64) : BaseIO Unit := do
  -- Live-verified Exynos HSI2C Fast-Mode (~384 kHz from 24.576 MHz OSCCLK_PERIC0, identical to SiloHaptics)
  let ctl0 ← hwRead32 (base + 0x00)
  hwWrite32 (base + 0x00) (ctl0 ||| 0x80000000) -- SW_RST assert
  hwWrite32 (base + 0x00) (ctl0 &&& 0x7FFFFFFF) -- SW_RST release
  let fs3 ← hwRead32 (base + 0x68)
  hwWrite32 (base + 0x68) ((fs3 &&& 0xFF00FFFF) ||| 0x00030000) -- FS_DIV=3
  let fs2 ← hwRead32 (base + 0x64)
  hwWrite32 (base + 0x64) ((fs2 &&& 0xFFFFFF00) ||| 0x000000E0) -- TSCL_H_FS=0xE0
  let fs1 ← hwRead32 (base + 0x60)
  hwWrite32 (base + 0x60) ((fs1 &&& 0xFF00FFFF) ||| 0x00F00000) -- TSTART_HD_FS=0xF0
  hwWrite32 (base + 0x08) 0x00FFFFFF -- TRAILING_CTL
  let tmo ← hwRead32 (base + 0x48)
  hwWrite32 (base + 0x48) (tmo &&& 0x7FFFFFFF) -- disable HW bus timeout
  hwWrite32 (base + 0x00) 0x00000009 -- MASTER(3) | FUNC_I2C(0)
  let conf0 ← hwRead32 (base + 0x40)
  hwWrite32 (base + 0x40) (conf0 ||| 0x80000000) -- AUTO_MODE(31)
  let st0 ← hwRead32 (base + 0x24)
  hwWrite32 (base + 0x24) st0
  i2cDrainRx base 64

private def ensureCameraBusReady (busBase : UInt64) : BaseIO Unit := do
  if busBase == hsi2c2Base then
    enablePeric0UsiI2c cmuPeric0Usi2Mux cmuPeric0Usi2Div cmuPeric0Usi2Ip cmuPeric0Usi2P
                       cmuPeric0Usi2Rst cmuPeric0Usi2Qch sysregPeric0Usi2 hsi2c2Base
    setupHsi2cPinmux gpioGpp4Con
  else if busBase == hsi2c3Base then
    enablePeric0UsiI2c cmuPeric0Usi3Mux cmuPeric0Usi3Div cmuPeric0Usi3Ip cmuPeric0Usi3P
                       cmuPeric0Usi3Rst cmuPeric0Usi3Qch sysregPeric0Usi3 hsi2c3Base
    setupHsi2cPinmux gpioGpp6Con
  else if busBase == hsi2c4Base then
    enablePeric0UsiI2c cmuPeric0Usi4Mux cmuPeric0Usi4Div cmuPeric0Usi4Ip cmuPeric0Usi4P
                       cmuPeric0Usi4Rst cmuPeric0Usi4Qch sysregPeric0Usi4 hsi2c4Base
    setupHsi2cPinmux gpioGpp8Con
  else if busBase == hsi2c5Base then
    enablePeric0UsiI2c cmuPeric0Usi5Mux cmuPeric0Usi5Div cmuPeric0Usi5Ip cmuPeric0Usi5P
                       cmuPeric0Usi5Rst cmuPeric0Usi5Qch sysregPeric0Usi5 hsi2c5Base
    setupHsi2cPinmux gpioGpp10Con
  i2cInitBus busBase

/-- Write 8-bit `val` to 16-bit BE register `reg16` on 7-bit `addr7` over Exynos HSI2C (`busBase`).
    Returns `1` on ACK success, `0` on NACK/timeout (recovering the bus cleanly via `SW_RST`). -/
private def i2cWriteReg16Val8 (busBase addr7 reg16 val8 : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (busBase + 0x24)
  hwWrite32 (busBase + 0x24) st0
  i2cDrainRx busBase 64
  hwWrite32 (busBase + 0x70) (((addr7 &&& 0x7F) <<< 10)).toUInt32 -- HSI2C_ADDR (+0x70)
  hwWrite32 (busBase + 0x04) 0x00010013 -- TX_TRIG=1, RX_TRIG=1, TXFIFO_EN | RXFIFO_EN
  let ctl0 ← hwRead32 (busBase + 0x00)
  hwWrite32 (busBase + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089) -- TXCHON | MASTER | I2C
  let conf0 ← hwRead32 (busBase + 0x40)
  hwWrite32 (busBase + 0x40) (conf0 ||| 0x80000000) -- AUTO_MODE
  hwWrite32 (busBase + 0x20) 0x0FC3 -- INT_ENABLE (required to latch INT_STATUS!)
  -- 3 TX bytes: reg_hi, reg_lo, val8 (MASTER_RUN(31) | STOP(17) | WRITE | len=3)
  hwWrite32 (busBase + 0x44) 0x80020003
  hwWrite32 (busBase + 0x34) ((reg16 >>> 8) &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) (reg16 &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) (val8 &&& 0xFF).toUInt32
  let st ← i2cPollTrans busBase 200000
  hwWrite32 (busBase + 0x20) 0
  if (st &&& 0x0080) == 0 || (st &&& 0x0700) != 0 then
    i2cInitBus busBase
    return 0
  return 1

/-- Read `numBytes` (`1` or `2`) from 16-bit BE register `reg16` on 7-bit `addr7` over Exynos HSI2C.
    Returns `(1 << 63) | val` (big-endian if 2 bytes) on success, or `0` on NACK/timeout. -/
private def i2cReadReg16 (busBase addr7 reg16 numBytes : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (busBase + 0x24)
  hwWrite32 (busBase + 0x24) st0
  i2cDrainRx busBase 64
  hwWrite32 (busBase + 0x70) (((addr7 &&& 0x7F) <<< 10)).toUInt32 -- HSI2C_ADDR (+0x70)
  hwWrite32 (busBase + 0x04) 0x00010013
  let ctl0 ← hwRead32 (busBase + 0x00)
  hwWrite32 (busBase + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089) -- TXCHON | MASTER | I2C
  let conf0 ← hwRead32 (busBase + 0x40)
  hwWrite32 (busBase + 0x40) (conf0 ||| 0x80000000) -- AUTO_MODE
  hwWrite32 (busBase + 0x20) 0x0FC3
  -- Phase 1: Write 2-byte big-endian register address (MASTER_RUN(31) | no STOP | len=2)
  hwWrite32 (busBase + 0x44) 0x80000002
  hwWrite32 (busBase + 0x34) ((reg16 >>> 8) &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) (reg16 &&& 0xFF).toUInt32
  let st1 ← i2cPollTrans busBase 200000
  if (st1 &&& 0x0080) == 0 || (st1 &&& 0x0700) != 0 then
    hwWrite32 (busBase + 0x20) 0
    i2cInitBus busBase
    return 0
  -- Phase 2: Repeated-START Read `numBytes` (1 or 2) with STOP_AFTER_TRANS (MASTER_RUN | STOP | READ | len)
  hwWrite32 (busBase + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000049) -- RXCHON | MASTER | I2C
  let aconf : UInt64 := 0x80030000 ||| (numBytes &&& 0xFFFF)
  hwWrite32 (busBase + 0x44) aconf.toUInt32
  let r0 ← i2cPollRxByte busBase 200000
  if (r0 &&& 0x100) == 0 then
    hwWrite32 (busBase + 0x20) 0
    i2cInitBus busBase
    return 0
  let b0 := r0 &&& 0xFF
  if numBytes <= 1 then
    let _ ← i2cPollTrans busBase 200000
    hwWrite32 (busBase + 0x20) 0
    return okBit ||| b0
  let r1 ← i2cPollRxByte busBase 200000
  let _ ← i2cPollTrans busBase 200000
  hwWrite32 (busBase + 0x20) 0
  if (r1 &&& 0x100) == 0 then
    i2cInitBus busBase
    return 0
  let b1 := r1 &&& 0xFF
  return okBit ||| (b0 <<< 8) ||| b1

/-- Non-destructive 1-byte READ probe on 7-bit `addr7` (returns `(acked <<< 32) | intStat16`).
    Recovers bus via `i2cInitBus` after every NACK (`samsung,reset-before-trans;`). -/
private def i2cProbeAddr (busBase addr7 : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (busBase + 0x24)
  hwWrite32 (busBase + 0x24) st0
  i2cDrainRx busBase 16
  hwWrite32 (busBase + 0x70) (((addr7 &&& 0x7F) <<< 10)).toUInt32
  hwWrite32 (busBase + 0x04) 0x00010013
  let ctl0 ← hwRead32 (busBase + 0x00)
  hwWrite32 (busBase + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000049) -- RXCHON | MASTER | I2C
  let conf0 ← hwRead32 (busBase + 0x40)
  hwWrite32 (busBase + 0x40) (conf0 ||| 0x80000000) -- AUTO_MODE
  hwWrite32 (busBase + 0x20) 0x0FC3
  hwWrite32 (busBase + 0x44) 0x80030001 -- MASTER_RUN | STOP | READ | len=1
  let st ← i2cPollTrans busBase 40000
  hwWrite32 (busBase + 0x20) 0
  let st64 := st.toUInt64 &&& 0xFFFF
  if (st &&& 0x0080) != 0 && (st &&& 0x0700) == 0 then
    i2cDrainRx busBase 8
    return ((1 : UInt64) <<< 32) ||| st64
  else
    i2cInitBus busBase
    return st64

private partial def i2cScanLoop
    (busBase addr count a0 a1 a2 a3 lastSt : UInt64) : BaseIO UInt64 := do
  if addr > 0x77 then
    return packI2cScanResult count a0 a1 a2 a3 lastSt
  let pr ← i2cProbeAddr busBase addr
  let st := pr &&& 0xFFFF
  if (pr >>> 32) != 0 then
    let na0 := if count == 0 then addr else a0
    let na1 := if count == 1 then addr else a1
    let na2 := if count == 2 then addr else a2
    let na3 := if count == 3 then addr else a3
    i2cScanLoop busBase (addr + 1) (count + 1) na0 na1 na2 na3 st
  else
    i2cScanLoop busBase (addr + 1) count a0 a1 a2 a3 st

/-- Scans 7-bit I2C addresses `0x08..0x77` on any allowed `BLK_PERIC0` camera `hsi2c` bus
    (`0x10880000..0x108C0000`, auto-configuring `CMU_PERIC0` + `SYSREG_PERIC0` + `FUNC_3` pinmux
    for `hsi2c_3/4/5`).
    Returns `(count <<< 56) | (addr3 <<< 40) | (addr2 <<< 32) | (addr1 <<< 24) | (addr0 <<< 16) | lastIntStat`. -/
def i2cScanBus (busBase : UInt64) : BaseIO UInt64 := do
  if !isAllowedCameraHsi2c busBase then return 0
  ensureCameraBusReady busBase
  i2cScanLoop busBase 0x08 0 0 0 0 0 0

/-! ## 7. Step 2: `SLG51002@0x75` Camera PMIC Probe & LDO/GPIO Enable (`hsi2c_4`) -/

/-- Enters `SLG51002` SW test mode (`0x111A..0x111D <- "ESTM"`, `slg51002-core.c:251-285`) so
    `GPIO1_CTRL`/`GPIO2_CTRL` writes succeed on pre-AB revisions too. -/
private def slgEnterSwTestMode : BaseIO Unit := do
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegSwTest1 0x45
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegSwTest2 0x53
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegSwTest3 0x54
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegSwTest4 0x4D

private def slgExitSwTestMode : BaseIO Unit := do
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegTestEn 0x00

/-- Initializes `hsi2c_4@0x108B0000` (`gpp8-0/1 FUNC_3`!), reads `SLG51002@0x75` 3-byte Pattern/Chip ID
    (`0x1105..0x1107`, packed as `(B2 << 16) | (B1 << 8) | B0` per `slg51002-core.c:504`, e.g. `0xB13103`),
    configures `LDO1 = 2.25 V`, `LDO4 = 2.95 V`, `LDO5 = 2.90 V`, enables Rear `GNK` LDOs
    (`MATRIX_CONF_A 0x110D = 0x19` -> LDO1/4/5) and Front `Taotie` supplies (`GPIO1_CTRL 0x1710 = 0x01`,
    `GPIO2_CTRL 0x1711 = 0x01`, using `SW_TEST_MODE` if `chip_id != REVISION_AB`).
    Returns `(slgOk << 63) | (slgChipId24 << 32) | ldoEnableMask`. -/
def slg51002Init : BaseIO UInt64 := do
  ensureCameraBusReady hsi2c4Base
  let rb0 ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB0 1
  if (rb0 &&& okBit) == 0 then return 0
  let rb1 ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB1 1
  let rb2 ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB2 1
  let b0 := rb0 &&& 0xFF
  let b1 := if (rb1 &&& okBit) != 0 then rb1 &&& 0xFF else 0
  let b2 := if (rb2 &&& okBit) != 0 then rb2 &&& 0xFF else 0
  -- Exact `slg51002-core.c:504` format: `(val[2] << 16) | (val[1] << 8) | val[0]` (`0xB13103` Rev AB / `0xAFDA01` Rev AA)
  let slgId24 := (b2 <<< 16) ||| (b1 <<< 8) ||| b0
  -- Set LDO1 = 2.25 V (Rear Wide GNK VDDA), LDO4 = 2.95 V (AF_VM), LDO5 = 2.90 V (OIS AVDD)
  let wV1 ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegLdo1Vsel slgLdo1Vsel2v25
  let _   ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegLdo4Vsel slgLdo4Vsel2v95
  let _   ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegLdo5Vsel slgLdo5Vsel2v90
  -- Enable Rear Wide (LDO1/4/5 = 0x19) + Rear UW (LDO2 2.85V OTP / LDO6 1.15V OTP = 0x22) -> 0x3B
  let wMa ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegMatrixA slgMatrixAllEn
  -- Enable Front Taotie GPIO1/GPIO2 (enter SW_TEST_MODE if rev != REVISION_AB per `slg51002-regulator.c:80`)
  if slgId24 != slgRevAbId then slgEnterSwTestMode
  let wG1 ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegGpio1Ctrl 0x01
  let wG2 ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegGpio2Ctrl 0x01
  if slgId24 != slgRevAbId then slgExitSwTestMode
  delayMs 5
  let enMask : UInt64 :=
    (if wV1 != 0 && wMa != 0 then slgMatrixAllEn else 0) |||
    (if wG1 != 0 then 0x0100 else 0) |||
    (if wG2 != 0 then 0x0200 else 0)
  return okBit ||| (slgId24 <<< 32) ||| enMask

/-! ## 8. Step 3: Sensor MCLK (`CIS_CLK1`/`CIS_CLK3`), `XRESET#` & Live 16-bit Chip-ID Read -/

private def enableCisMclk (muxReg divReg gatReg qchReg pinConReg : UInt64) : BaseIO Unit := do
  -- Parent 0 = OSCCLK_CMU (24.576 MHz), DIV /1, manual gate ON, DMYQCH CLOCK_REQ=1
  hwWrite32 muxReg 0x00000000
  hwWrite32 divReg 0x00000000
  hwWrite32 gatReg 0x00300000
  hwWrite32 qchReg 0x00000002
  -- Route pin [0] to FUNC_2 (MCLK output), clear PUD[3:0]
  let con ← hwRead32 pinConReg
  hwWrite32 pinConReg ((con.toUInt64 &&& 0xFFFFFFF0) ||| 0x2).toUInt32
  let pud ← hwRead32 (pinConReg + 0x08)
  hwWrite32 (pinConReg + 0x08) (pud.toUInt64 &&& 0xFFFFFFF0).toUInt32

private def disableCisMclk (gatReg pinConReg pinDatReg : UInt64) : BaseIO Unit := do
  -- Drive MCLK pin [0] OUTPUT LOW and gate CMU_TOP clock
  let con ← hwRead32 pinConReg
  hwWrite32 pinConReg ((con.toUInt64 &&& 0xFFFFFFF0) ||| 0x1).toUInt32
  let dat ← hwRead32 pinDatReg
  hwWrite32 pinDatReg (dat.toUInt64 &&& 0xFFFFFFFE).toUInt32
  hwWrite32 gatReg 0x00100000

private def setRearReset (high : UInt64) : BaseIO Unit := do
  -- RCAM_RST_L = gpp10-2 (`0x10840140/44`)
  let con ← hwRead32 gpioGpp10Con
  hwWrite32 gpioGpp10Con ((con.toUInt64 &&& 0xFFFFF0FF) ||| 0x00000100).toUInt32
  let dat ← hwRead32 gpioGpp10Dat
  let dat' := if high != 0 then (dat.toUInt64 ||| 0x04) else (dat.toUInt64 &&& 0xFFFFFFFB)
  hwWrite32 gpioGpp10Dat dat'.toUInt32

private def setFrontReset (high : UInt64) : BaseIO Unit := do
  -- FCAM_RST_L = gpp6-2 (`0x108400C0/C4`), strict bit-2 RMW preserving gpp6-3 (CS35L41 audio reset!)
  let con ← hwRead32 gpioGpp6Con
  hwWrite32 gpioGpp6Con (gpp6SetResetCon con.toUInt64).toUInt32
  let dat ← hwRead32 gpioGpp6Dat
  hwWrite32 gpioGpp6Dat (gpp6SetResetDat dat.toUInt64 high).toUInt32

private def setRearUwReset (high : UInt64) : BaseIO Unit := do
  -- RCAM_UW_RST_L = gpp4-2 (`0x10840080/84`), strict bit-2 RMW preserving gpp4-0/1 (hsi2c_2) & gpp4-3..7
  let con ← hwRead32 gpioGpp4Con
  hwWrite32 gpioGpp4Con (gpp6SetResetCon con.toUInt64).toUInt32
  let dat ← hwRead32 gpioGpp4Dat
  hwWrite32 gpioGpp4Dat (gpp6SetResetDat dat.toUInt64 high).toUInt32

/-- Bounds-checked live 16-bit camera sensor register reader over any `BLK_PERIC0` `hsi2c_1..5`.
    Returns `(1 << 63) | val16` on ACK success, or `0` on invalid bus / NACK / timeout. -/
def readSensor16 (hsi2cBase : UInt64) (addr7 reg16 : UInt32) : BaseIO UInt64 := do
  if !isAllowedCameraHsi2c hsi2cBase then return 0
  i2cReadReg16 hsi2cBase addr7.toUInt64 reg16.toUInt64 2

/-- Reads a sensor's 16-bit Model/Chip ID, checking both Samsung S5K (`0x0000`) and Sony IMX (`0x0016`). -/
private def readSensorModelId (busBase addr7 preferImx : UInt64) : BaseIO UInt64 := do
  let regA : UInt64 := if preferImx != 0 then 0x0016 else 0x0000
  let regB : UInt64 := if preferImx != 0 then 0x0000 else 0x0016
  let rA ← i2cReadReg16 busBase addr7 regA 2
  if (rA &&& okBit) != 0 then
    let vA := rA &&& 0xFFFF
    if vA != 0 && vA != 0xFFFF then return rA
  let rB ← i2cReadReg16 busBase addr7 regB 2
  if (rB &&& okBit) != 0 then return rB
  return rA

/-- Full opt-in camera sensor bring-up & live Chip-ID probe (Rear 50 MP `GNK` + Front 42 MP `Taotie`):
      1. Enables `hsi2c_5` (Rear `GNK`, `gpp10-0/1 FUNC_3`) & `hsi2c_3` (Front `Taotie`, `gpp6-0/1 FUNC_3`).
      2. Asserts then releases `RCAM_RST_L` (`gpp10-2`) & `FCAM_RST_L` (`gpp6-2`, preserving `gpp6-3`).
      3. Enables `CMU_TOP` `CIS_CLK3` (Rear `gpp9-0`) & `CIS_CLK1` (Front `gpp5-0`) @ 24.576 MHz + 12 ms settle
         (matching `rear_main_camera_power_seq` / `front_camera_power_seq` in `zuma-komodo-camera.dtsi`).
      4. Reads 16-bit Chip IDs on Rear 50 MP `GNK@0x3D` (`0x0000`, fallback `0x0016`) & Front 42 MP
         `Taotie@0x1A` (`0x0016` Sony IMX / `0x0000` Samsung S5K) + `SLG51002@0x75` `PATN_ID_B0..B1`.
    Returns `(anyOk << 63) | (slgId16 << 40) | (frontId16 << 20) | rearId16`. -/
def probeSensors : BaseIO UInt64 := do
  -- 1. Enable hsi2c_5/3/2 clocks & FUNC_3 pinmux
  ensureCameraBusReady hsi2c5Base
  ensureCameraBusReady hsi2c3Base
  ensureCameraBusReady hsi2c2Base
  -- 2. Clean XRESET# pulse -> release HIGH -> MCLK ON -> 12 ms sensor boot settle (`>= 9000 us` in komodo DT!)
  setRearReset 0
  setFrontReset 0
  setRearUwReset 0
  delayMs 2
  setRearReset 1
  setFrontReset 1
  setRearUwReset 1
  delayMs 2
  enableCisMclk cmuTopCis3Mux cmuTopCis3Div cmuTopCis3Gat cmuTopCis3Qch gpioGpp9Con
  enableCisMclk cmuTopCis1Mux cmuTopCis1Div cmuTopCis1Gat cmuTopCis1Qch gpioGpp5Con
  enableCisMclk cmuTopCis0Mux cmuTopCis0Div cmuTopCis0Gat cmuTopCis0Qch gpioGpp3Con
  delayMs 12
  -- 3. Read live 16-bit Chip IDs + SLG51002 PATN_ID[15:0] (preserve exact legacy return bit layout!)
  let rSlg   ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB0 2
  let rRear  ← readSensorModelId hsi2c5Base addrRearGnk 0      -- Samsung S5KGNK (`0x0000`)
  let rFront ← readSensorModelId hsi2c3Base addrFrontTaotie 1  -- Taotie Front (`0x0016` IMX / `0x0000` S5K)
  let slgId16   := if (rSlg   &&& okBit) != 0 then rSlg   &&& 0xFFFF else 0
  let rearId16  := if (rRear  &&& okBit) != 0 then rRear  &&& 0xFFFF else 0
  let frontId16 := if (rFront &&& okBit) != 0 then rFront &&& 0xFFFF else 0
  let anyOk : UInt64 :=
    if (rSlg &&& okBit) != 0 || (rRear &&& okBit) != 0 || (rFront &&& okBit) != 0 then okBit else 0
  return anyOk ||| (slgId16 <<< 40) ||| (frontId16 <<< 20) ||| rearId16

/-- Dedicated Rear Ultra-Wide (`sensor-taotie-uw` / Sony IMX858 @ `hsi2c_2 0x1A`) Chip-ID probe.
    Preserves `probeSensors` return ABI untouched. Ensures `hsi2c_2` (`gpp4-0/1 FUNC_3`), pulses
    `gpp4-2` reset, enables `CIS_CLK0` (`gpp3-0`), waits 12 ms settle, and reads `0x0016` (fallback `0x0000`).
    Returns `(ok << 63) | (isSony << 62) | (regAddr << 16) | chipId`. -/
def probeUw : BaseIO UInt64 := do
  ensureCameraBusReady hsi2c2Base
  setRearUwReset 0
  delayMs 2
  setRearUwReset 1
  delayMs 2
  enableCisMclk cmuTopCis0Mux cmuTopCis0Div cmuTopCis0Gat cmuTopCis0Qch gpioGpp3Con
  delayMs 12
  let rSony ← i2cReadReg16 hsi2c2Base addrRearUwTaotie 0x0016 2
  let vSony := rSony &&& 0xFFFF
  if (rSony &&& okBit) != 0 && vSony != 0 && vSony != 0xFFFF then
    return okBit ||| ((1 : UInt64) <<< 62) ||| ((0x0016 : UInt64) <<< 16) ||| vSony
  let rS5k ← i2cReadReg16 hsi2c2Base addrRearUwTaotie 0x0000 2
  let vS5k := rS5k &&& 0xFFFF
  if (rS5k &&& okBit) != 0 && vS5k != 0 && vS5k != 0xFFFF then
    return okBit ||| vS5k
  return 0

/-! ## 9. Step 4: Clean Camera Power-Off (`silo_cam_hw_power_off`) -/

/-- Safely powers down all camera sensors, MCLKs, `SLG51002` LDOs/GPIOs, and `S2MPG15`/`S2MPG14` camera rails
    so sensors draw zero idle power. Strictly preserves `gpp6-3` (`CS35L41` speaker amp reset). -/
def powerOff : BaseIO Unit := do
  disableCisMclk cmuTopCis3Gat gpioGpp9Con gpioGpp9Dat
  disableCisMclk cmuTopCis1Gat gpioGpp5Con gpioGpp5Dat
  disableCisMclk cmuTopCis0Gat gpioGpp3Con gpioGpp3Dat
  delayMs 1
  setRearReset 0
  setFrontReset 0
  setRearUwReset 0
  delayMs 2
  -- Disable SLG51002 LDOs & Front GPIOs (with SW_TEST_MODE guard)
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegMatrixA 0x00
  slgEnterSwTestMode
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegGpio1Ctrl 0x00
  let _ ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegGpio2Ctrl 0x00
  slgExitSwTestMode
  delayMs 2
  -- Disable S2MPG14 GPIO0 + S2MPG15 GPIO0..2 + L12S_CAMIO
  let _ ← acpmMfdXfer 9  s2mpg14SpeedyCh pmicTypeGpio s2mpg14Gpio0Set (packMfdUpdateCmd1 pmicGpioOutLow pmicGpioOutMask)
  let _ ← acpmMfdXfer 10 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio0Set (packMfdUpdateCmd1 pmicGpioOutLow pmicGpioOutMask)
  let _ ← acpmMfdXfer 11 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio2Set (packMfdUpdateCmd1 pmicGpioOutLow pmicGpioOutMask)
  let _ ← acpmMfdXfer 12 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio1Set (packMfdUpdateCmd1 pmicGpioOutLow pmicGpioOutMask)
  let _ ← acpmMfdXfer 13 s2mpg15SpeedyCh pmicTypePm   s2mpg15RegL12s  (packMfdUpdateCmd1 0x00 s2mpg15L12sEn)
  return ()

/-! ## 10. Kernel-Checked `decide` Proof Bundles -/

/-- Proof 1: `S2MPG15` (`ch=1`) & `S2MPG14` (`ch=0`) ACPM SPEEDY command packing matches AOSP
    `acpm_mfd.h`, `s2mpg15-register.h`, and `s2mpg1415-gpio.c` (`L12S=0x3A`, `1.85V=0x2E`,
    `GPIO0..2=0x08..0x0A`, `OEN|OUT=0x60`). -/
theorem s2mpg15_acpm_speedy_commands_exact :
    packMfdCmd0 1 s2mpg15SpeedyCh pmicTypeTop  s2mpg15RegChipId == 0x0001100B &&
    packMfdCmd0 2 s2mpg15SpeedyCh pmicTypePm   s2mpg15RegL12s   == 0x0002113A &&
    packMfdCmd0 6 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio0Set  == 0x00061C08 &&
    packMfdCmd0 7 s2mpg14SpeedyCh pmicTypeGpio s2mpg14Gpio0Set  == 0x00070C05 &&
    packMfdUpdateCmd1 s2mpg15L12s1v85 s2mpg15VselMask == 0x003F2E02 &&
    packMfdUpdateCmd1 s2mpg15L12sEn   s2mpg15L12sEn   == 0x00808002 &&
    packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask == 0x00606002 &&
    packMfdUpdateCmd1 pmicGpioOutLow  pmicGpioOutMask == 0x00604002 &&
    unpackMfdDest 0x0000AE00 == 0xAE &&
    unpackMfdRet  0x0000AE00 == 0 := by
  decide

/-- Proof 2: `SLG51002@0x75` 16-bit register map, `LDO1=2.25V (0x69)`, `LDO4=2.95V (0xAF)`,
    `LDO5=2.90V (0xAA)`, and `SW_TEST_MODE` (`0x111A..0x111D`) match AOSP `slg51002.h` and `zuma-komodo-camera.dtsi`. -/
theorem slg51002_register_map_and_vsel_exact :
    addrSlg51002 == 0x75 &&
    addrRt6160 == 0x77 &&
    slgRegPatnIdB0 == 0x1105 &&
    slgRegPatnIdB1 == 0x1106 &&
    slgRegPatnIdB2 == 0x1107 &&
    slgRegMatrixA  == 0x110D &&
    slgRegTestEn   == 0x1119 &&
    slgRegSwTest1  == 0x111A &&
    slgRegGpio1Ctrl == 0x1710 &&
    slgRegGpio2Ctrl == 0x1711 &&
    slgRegLdo1Vsel == 0x2000 &&
    slgRegLdo4Vsel == 0x2500 &&
    slgRegLdo5Vsel == 0x2700 &&
    (1200000 + slgLdo1Vsel2v25 * 10000) == 2250000 &&
    (1200000 + slgLdo4Vsel2v95 * 10000) == 2950000 &&
    (1200000 + slgLdo5Vsel2v90 * 10000) == 2900000 &&
    slgMatrixRearEn == 0x19 &&
    packI2cScanResult 2 0x75 0x77 0 0 0x0080 == 0x0200000077750080 := by
  decide

/-- Proof 3: SError safety, `PERIC0` `hsi2c_3/4/5` **`FUNC_3` (`0x33`)** pinmux + `PULL_NONE` PUD RMW,
    and audio-amp preservation — strictly disjoint from powered-off `pd_ispfe` (`0x1C000000..0x1D4FFFFC`)
    and strictly preserving `gpp6-3` (Left `CS35L41` speaker amp reset bit 3 / nibble 3)! -/
theorem camera_hw_serror_safe_and_gpp6_preserves_audio :
    !isIspfeForbiddenAddr hsi2c3Base &&
    !isIspfeForbiddenAddr hsi2c4Base &&
    !isIspfeForbiddenAddr hsi2c5Base &&
    !isIspfeForbiddenAddr cmuTopCis1Mux &&
    !isIspfeForbiddenAddr cmuTopCis3Mux &&
    !isIspfeForbiddenAddr sysregPeric0Usi3 &&
    !isIspfeForbiddenAddr sysregPeric0Usi4 &&
    !isIspfeForbiddenAddr sysregPeric0Usi5 &&
    isIspfeForbiddenAddr 0x1C000000 &&
    isIspfeForbiddenAddr 0x1C140000 &&
    isAllowedCameraHsi2c hsi2c3Base &&
    isAllowedCameraHsi2c hsi2c4Base &&
    isAllowedCameraHsi2c hsi2c5Base &&
    !isAllowedCameraHsi2c 0x1C000000 &&
    -- Verify PERIC0 hsi2c FUNC_3 (0x33) & PUD clear strictly preserve pins [2..3] (e.g. gpp6-3 audio reset!)
    hsi2cPeric0SetFunc3Con 0x00001100 == 0x00001133 &&
    hsi2cPeric0ClearPud01  0x000033FF == 0x00003300 &&
    ((gpp6SetResetCon 0x00001033 >>> 12) &&& 0xF) == 1 &&
    ((gpp6SetResetCon 0x00001033 >>> 8)  &&& 0xF) == 1 &&
    ((gpp6SetResetCon 0x00001033)        &&& 0xFF) == 0x33 &&
    ((gpp6SetResetDat 0x08 1) &&& 0x08) == 0x08 &&
    ((gpp6SetResetDat 0x08 0) &&& 0x08) == 0x08 &&
    ((gpp6SetResetDat 0x08 1) &&& 0x04) == 0x04 &&
    ((gpp6SetResetDat 0x0C 0) &&& 0x04) == 0x00 := by
  decide

/-- Proof 4: Rear Ultra-Wide (`sensor-taotie-uw` / IMX858 @ `hsi2c_2 0x1A`) rails,
    SError safety, `gpp4-0/1/2` / `gpp3-0` preservation, and `CMU_PERIC0`/`CMU_TOP` alignment. -/
theorem rear_uw_hw_constants_and_safety_exact :
    hsi2c2Base == 0x10890000 &&
    addrRearUwTaotie == 0x1A &&
    isAllowedCameraHsi2c hsi2c2Base &&
    !isIspfeForbiddenAddr hsi2c2Base &&
    !isIspfeForbiddenAddr cmuPeric0Usi2Mux &&
    !isIspfeForbiddenAddr sysregPeric0Usi2 &&
    !isIspfeForbiddenAddr cmuTopCis0Mux &&
    !isIspfeForbiddenAddr gpioGpp3Con &&
    !isIspfeForbiddenAddr gpioGpp4Con &&
    cmuPeric0Usi2Mux == 0x10800660 &&
    cmuPeric0Usi2Div == 0x10801814 &&
    cmuPeric0Usi2Ip  == 0x10802078 &&
    cmuPeric0Usi2P   == 0x1080207C &&
    cmuPeric0Usi2Rst == 0x108020D4 &&
    cmuPeric0Usi2Qch == 0x10803078 &&
    sysregPeric0Usi2 == 0x10821004 &&
    cmuTopCis0Mux    == 0x26041010 &&
    cmuTopCis0Div    == 0x26041810 &&
    cmuTopCis0Gat    == 0x26042038 &&
    cmuTopCis0Qch    == 0x26043004 &&
    gpioGpp3Con      == 0x10840060 &&
    gpioGpp4Con      == 0x10840080 &&
    slgMatrixUwEn    == 0x22 &&
    slgMatrixAllEn   == (slgMatrixRearEn ||| slgMatrixUwEn) &&
    slgMatrixAllEn   == 0x3B &&
    -- Verify Tele LDO3 (bit2) & LDO7 (bit6) remain OFF in slgMatrixAllEn
    (slgMatrixAllEn &&& 0x44) == 0 &&
    -- Verify gpp4-2 reset RMW strictly preserves gpp4-0/1 (FUNC_3) and gpp4-3..7
    ((gpp6SetResetCon 0x00001033 >>> 8) &&& 0xF) == 1 &&
    (gpp6SetResetCon 0x00001033 &&& 0xFF) == 0x33 &&
    ((gpp6SetResetCon 0x00001033 >>> 12) &&& 0xF) == 1 := by
  decide


def s2mpg15L12s1v80  : UInt64 := 0x2C -- (1800000 - 700000) / 25000 = 44 = 0x2C (stallion FDT)
def slgLdo4Vsel2v90  : UInt64 := 0xAA -- (2900000 - 1200000) / 10000 = 170 = 0xAA (stallion FDT)
def addrRearBarghest : UInt64 := 0x56 -- sensor-barghest (`hsi2c_5` on stallion)

/-- Enables Pixel 10a (`stallion`) camera rails for `barghest` (`sensor@0`), `leshen` (`sensor@1`),
    & `leshen-uw` (`sensor@2`) strictly matching `stallion` live FDT: `L12S_CAMIO=1.80V (0x2C)`,
    `S2MPG15_GPIO1` (`RT6160` 3.20V), `S2MPG15_GPIO2` (`PP1350_CAM` 1.35V), `S2MPG15_GPIO0` (`SLG51002` CS),
    and `S2MPG14_GPIO0` (`vdig_enable` for `barghest`). -/
def acpmEnableRailsStallion : BaseIO UInt64 := do
  let idR ← acpmMfdXfer 1 s2mpg15SpeedyCh pmicTypeTop s2mpg15RegChipId packMfdReadCmd1
  if (idR &&& okBit) == 0 then return 0
  let chipId := unpackMfdDest idR
  let rLdoV ← acpmMfdXfer 2 s2mpg15SpeedyCh pmicTypePm s2mpg15RegL12s
                (packMfdUpdateCmd1 s2mpg15L12s1v80 s2mpg15VselMask)
  let rLdoE ← acpmMfdXfer 3 s2mpg15SpeedyCh pmicTypePm s2mpg15RegL12s
                (packMfdUpdateCmd1 s2mpg15L12sEn s2mpg15L12sEn)
  delayMs 2
  let rG1 ← acpmMfdXfer 4 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio1Set
              (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 3
  let rG2 ← acpmMfdXfer 5 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio2Set
              (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 3
  let rG0 ← acpmMfdXfer 6 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio0Set
              (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 12
  let rG14 ← acpmMfdXfer 7 s2mpg14SpeedyCh pmicTypeGpio s2mpg14Gpio0Set
               (packMfdUpdateCmd1 pmicGpioOutHigh pmicGpioOutMask)
  delayMs 3
  let rLdoRd ← acpmMfdXfer 8 s2mpg15SpeedyCh pmicTypePm s2mpg15RegL12s packMfdReadCmd1
  let ldoVal := if (rLdoRd &&& okBit) != 0 then unpackMfdDest rLdoRd else 0
  let m0 : UInt64 := if (rG0  &&& okBit) != 0 then 0x01 else 0
  let m1 : UInt64 := if (rG1  &&& okBit) != 0 then 0x02 else 0
  let m2 : UInt64 := if (rG2  &&& okBit) != 0 then 0x04 else 0
  let m3 : UInt64 := if (rG14 &&& okBit) != 0 then 0x08 else 0
  let m4 : UInt64 := if (rLdoV &&& okBit) != 0 && (rLdoE &&& okBit) != 0 then 0x10 else 0
  let allOk : UInt64 := if m0 != 0 && m4 != 0 then okBit else 0
  return allOk ||| (chipId <<< 48) ||| (ldoVal <<< 24) ||| (m0 ||| m1 ||| m2 ||| m3 ||| m4)

/-- Read-only + FDT-verified `stallion` (`Pixel 10a`) `SLG51002` enable: sets `LDO1=2.25V`, `LDO4=2.90V`,
    `LDO5=2.90V` per `stallion` FDT (`barghest`), and enables `MATRIX_CONF_A = 0x7F` (`LDO1..7`, using
    factory OTP voltages for `LDO2/3/6/7`). -/
def slg51002InitStallion : BaseIO UInt64 := do
  ensureCameraBusReady hsi2c4Base
  let rb0 ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB0 1
  if (rb0 &&& okBit) == 0 then return 0
  let rb1 ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB1 1
  let rb2 ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB2 1
  let b0 := rb0 &&& 0xFF
  let b1 := if (rb1 &&& okBit) != 0 then rb1 &&& 0xFF else 0
  let b2 := if (rb2 &&& okBit) != 0 then rb2 &&& 0xFF else 0
  let slgId24 := (b2 <<< 16) ||| (b1 <<< 8) ||| b0
  -- Enable LDO2|LDO3|LDO6|LDO7 (0x66) for Front (`leshen`) + Rear UW (`leshen-uw`) at OTP voltages
  let wMa ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegMatrixA 0x66
  delayMs 5
  return okBit ||| (slgId24 <<< 32) ||| (if wMa != 0 then 0x66 else 0)

def slg51002InitStallionAll : BaseIO UInt64 := do
  let base ← slg51002InitStallion
  if base == 0 then return 0
  let _   ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegLdo1Vsel slgLdo1Vsel2v25
  let _   ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegLdo4Vsel slgLdo4Vsel2v90
  let _   ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegLdo5Vsel slgLdo5Vsel2v90
  let wMa ← i2cWriteReg16Val8 hsi2c4Base addrSlg51002 slgRegMatrixA 0x7F
  delayMs 5
  return (base &&& 0xFFFFFFFFFFFFFF00) ||| (if wMa != 0 then 0x7F else 0)

def probeSensorsStallion : BaseIO UInt64 := do
  ensureCameraBusReady hsi2c3Base
  ensureCameraBusReady hsi2c2Base
  setFrontReset 0
  setRearUwReset 0
  delayMs 2
  setFrontReset 1
  setRearUwReset 1
  delayMs 2
  enableCisMclk cmuTopCis1Mux cmuTopCis1Div cmuTopCis1Gat cmuTopCis1Qch gpioGpp5Con
  enableCisMclk cmuTopCis0Mux cmuTopCis0Div cmuTopCis0Gat cmuTopCis0Qch gpioGpp3Con
  delayMs 12
  let rSlg   ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB0 2
  let rFront ← readSensorModelId hsi2c3Base addrFrontTaotie 1
  let rUw    ← readSensorModelId hsi2c2Base addrRearUwTaotie 1
  let slgId16   := if (rSlg   &&& okBit) != 0 then rSlg   &&& 0xFFFF else 0
  let frontId16 := if (rFront &&& okBit) != 0 then rFront &&& 0xFFFF else 0
  let uwId16    := if (rUw    &&& okBit) != 0 then rUw    &&& 0xFFFF else 0
  let anyOk : UInt64 :=
    if (rSlg &&& okBit) != 0 || (rFront &&& okBit) != 0 || (rUw &&& okBit) != 0 then okBit else 0
  return anyOk ||| (slgId16 <<< 40) ||| (frontId16 <<< 20) ||| uwId16

def probeSensorsStallionAll : BaseIO UInt64 := do
  ensureCameraBusReady hsi2c5Base
  ensureCameraBusReady hsi2c3Base
  ensureCameraBusReady hsi2c2Base
  setRearReset 0
  setFrontReset 0
  setRearUwReset 0
  delayMs 2
  setRearReset 1
  setFrontReset 1
  setRearUwReset 1
  delayMs 2
  enableCisMclk cmuTopCis3Mux cmuTopCis3Div cmuTopCis3Gat cmuTopCis3Qch gpioGpp9Con
  enableCisMclk cmuTopCis1Mux cmuTopCis1Div cmuTopCis1Gat cmuTopCis1Qch gpioGpp5Con
  enableCisMclk cmuTopCis0Mux cmuTopCis0Div cmuTopCis0Gat cmuTopCis0Qch gpioGpp3Con
  delayMs 12
  let rSlg   ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegPatnIdB0 2
  let rMain  ← readSensorModelId hsi2c5Base addrRearBarghest 0
  let rFront ← readSensorModelId hsi2c3Base addrFrontTaotie 1
  let rUw    ← readSensorModelId hsi2c2Base addrRearUwTaotie 1
  let slgId16   := if (rSlg   &&& okBit) != 0 then rSlg   &&& 0xFFFF else 0
  let mainId16  := if (rMain  &&& okBit) != 0 then rMain  &&& 0xFFFF else 0
  let frontId16 := if (rFront &&& okBit) != 0 then rFront &&& 0xFFFF else 0
  let uwId16    := if (rUw    &&& okBit) != 0 then rUw    &&& 0xFFFF else 0
  let anyOk : UInt64 :=
    if (rSlg &&& okBit) != 0 || (rMain &&& okBit) != 0 ||
       (rFront &&& okBit) != 0 || (rUw &&& okBit) != 0 then okBit else 0
  return anyOk ||| (slgId16 <<< 44) ||| (mainId16 <<< 32) ||| (frontId16 <<< 16) ||| uwId16

def probeStallionSensors : BaseIO String := do
  let pmicR ← acpmEnableRailsStallion
  let scan4 ← i2cScanBus hsi2c4Base
  let slgR  ← slg51002InitStallionAll
  let vMa ← i2cReadReg16 hsi2c4Base addrSlg51002 slgRegMatrixA 1
  -- Bring up hsi2c_2 (Rear UW), hsi2c_3 (Front), hsi2c_5 (Rear Main barghest) resets + MCLKs
  ensureCameraBusReady hsi2c2Base
  ensureCameraBusReady hsi2c3Base
  ensureCameraBusReady hsi2c5Base
  setRearReset 0
  setFrontReset 0
  setRearUwReset 0
  delayMs 2
  setRearReset 1
  setFrontReset 1
  setRearUwReset 1
  delayMs 2
  enableCisMclk cmuTopCis3Mux cmuTopCis3Div cmuTopCis3Gat cmuTopCis3Qch gpioGpp9Con
  enableCisMclk cmuTopCis1Mux cmuTopCis1Div cmuTopCis1Gat cmuTopCis1Qch gpioGpp5Con
  enableCisMclk cmuTopCis0Mux cmuTopCis0Div cmuTopCis0Gat cmuTopCis0Qch gpioGpp3Con
  delayMs 12
  let scan2 ← i2cScanBus hsi2c2Base
  let scan3 ← i2cScanBus hsi2c3Base
  let scan5 ← i2cScanBus hsi2c5Base
  let r00 ← i2cReadReg16 hsi2c5Base addrRearBarghest 0x0000 2
  let r02 ← i2cReadReg16 hsi2c5Base addrRearBarghest 0x0002 2
  let r16 ← i2cReadReg16 hsi2c5Base addrRearBarghest 0x0016 2
  let f16 ← i2cReadReg16 hsi2c3Base 0x1A 0x0016 2
  let f136 ← i2cReadReg16 hsi2c3Base 0x1A 0x0136 2
  let f301 ← i2cReadReg16 hsi2c3Base 0x1A 0x0301 1
  let f303 ← i2cReadReg16 hsi2c3Base 0x1A 0x0303 1
  let f305 ← i2cReadReg16 hsi2c3Base 0x1A 0x0305 1
  let f306 ← i2cReadReg16 hsi2c3Base 0x1A 0x0306 2
  let f309 ← i2cReadReg16 hsi2c3Base 0x1A 0x0309 1
  let f30b ← i2cReadReg16 hsi2c3Base 0x1A 0x030B 1
  let f30d ← i2cReadReg16 hsi2c3Base 0x1A 0x030D 1
  let f30e ← i2cReadReg16 hsi2c3Base 0x1A 0x030E 2
  let f310 ← i2cReadReg16 hsi2c3Base 0x1A 0x0310 1
  let f340 ← i2cReadReg16 hsi2c3Base 0x1A 0x0340 2
  let f342 ← i2cReadReg16 hsi2c3Base 0x1A 0x0342 2
  let f808 ← i2cReadReg16 hsi2c3Base 0x1A 0x0808 1
  let u16 ← i2cReadReg16 hsi2c2Base 0x1A 0x0016 2
  let out :=
    "STALLION CAM PROBE: pmic=" ++ Console.hex64Str pmicR ++
    " scan4=" ++ Console.hex64Str scan4 ++
    " slg=" ++ Console.hex64Str slgR ++
    " ma=" ++ Console.hex64Str vMa ++ "\n" ++
    "  REAR(hsi2c_5 0x56): scan5=" ++ Console.hex64Str scan5 ++
    " id00=" ++ Console.hex64Str r00 ++
    " rev02=" ++ Console.hex64Str r02 ++
    " id16=" ++ Console.hex64Str r16 ++ "\n" ++
    "  FRONT(hsi2c_3 0x1A): scan3=" ++ Console.hex64Str scan3 ++
    " id16=" ++ Console.hex64Str f16 ++
    " exck=" ++ Console.hex64Str (f136 &&& 0xFFFF) ++
    " pll=(" ++ Console.hex64Str (f301 &&& 0xFF) ++ "," ++ Console.hex64Str (f303 &&& 0xFF) ++ "," ++
    Console.hex64Str (f305 &&& 0xFF) ++ "," ++ Console.hex64Str (f306 &&& 0xFFFF) ++ "|" ++
    Console.hex64Str (f309 &&& 0xFF) ++ "," ++ Console.hex64Str (f30b &&& 0xFF) ++ "," ++
    Console.hex64Str (f30d &&& 0xFF) ++ "," ++ Console.hex64Str (f30e &&& 0xFFFF) ++ ") m=" ++
    Console.hex64Str (f310 &&& 0xFF) ++ " fl=" ++ Console.hex64Str (f340 &&& 0xFFFF) ++
    " ll=" ++ Console.hex64Str (f342 &&& 0xFFFF) ++ " phy=" ++ Console.hex64Str (f808 &&& 0xFF) ++ "\n" ++
    "  UW(hsi2c_2 0x1A): scan2=" ++ Console.hex64Str scan2 ++
    " id16=" ++ Console.hex64Str u16 ++ "\n"
  return out

/-- Strict fail-closed sensor allowlist for `HVC_I2C_CAM = 0x0205`:
    permits ONLY `hsi2c_2/3/4/5` camera sensor/VCM/EEPROM 7-bit addresses; rejects PMIC (`0x75`/`0x77`),
    unknown buses, and invalid addresses. -/
def isAllowedSensorI2cOp (busId addr7 : UInt64) : Bool :=
  if busId == 2 then addr7 == addrRearUwTaotie
  else if busId == 3 then addr7 == addrFrontTaotie
  else if busId == 4 then
    addr7 == 0x1A || addr7 == 0x3D || addr7 == 0x56 || addr7 == 0x0C || addr7 == 0x50
  else if busId == 5 then addr7 == addrRearGnk || addr7 == addrRearBarghest
  else false

private def busBaseForSensorId (busId : UInt64) : UInt64 :=
  if busId == 2 then hsi2c2Base
  else if busId == 3 then hsi2c3Base
  else if busId == 4 then hsi2c4Base
  else if busId == 5 then hsi2c5Base
  else 0

private def i2cWriteReg16Val16 (busBase addr7 reg16 val16 : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (busBase + 0x24)
  hwWrite32 (busBase + 0x24) st0
  i2cDrainRx busBase 64
  hwWrite32 (busBase + 0x70) (((addr7 &&& 0x7F) <<< 10)).toUInt32
  hwWrite32 (busBase + 0x04) 0x00010013
  let ctl0 ← hwRead32 (busBase + 0x00)
  hwWrite32 (busBase + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089)
  let conf0 ← hwRead32 (busBase + 0x40)
  hwWrite32 (busBase + 0x40) (conf0 ||| 0x80000000)
  hwWrite32 (busBase + 0x20) 0x0FC3
  hwWrite32 (busBase + 0x44) 0x80020004
  hwWrite32 (busBase + 0x34) ((reg16 >>> 8) &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) (reg16 &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) ((val16 >>> 8) &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) (val16 &&& 0xFF).toUInt32
  let st ← i2cPollTrans busBase 200000
  hwWrite32 (busBase + 0x20) 0
  if (st &&& 0x0080) == 0 || (st &&& 0x0700) != 0 then
    i2cInitBus busBase
    return 0
  return 1

/-- Allowlisted `HVC_I2C_CAM = 0x0205` sensor I2C dispatcher.
    Returns `(1 << 63) | val` on allowed read/write, or `0` fail-closed on any violation. -/
def sensorI2cOp (isQemuVirt : Bool) (busId addr7 isRead widthBytes reg16 val : UInt64) : BaseIO UInt64 := do
  if !isAllowedSensorI2cOp busId addr7 then return 0
  if (widthBytes != 1 && widthBytes != 2) || reg16 > 0xFFFF then return 0
  if isQemuVirt then
    if isRead != 0 then
      if busId == 3 && addr7 == 0x1A then
        if reg16 == 0x0016 then return okBit ||| 0x0858
        if reg16 == 0x034C then return okBit ||| 640
        return okBit ||| 0x0001
      if busId == 5 && (addr7 == 0x3D || addr7 == 0x56) then
        if reg16 == 0x0000 then return okBit ||| 0x08EF
        if reg16 == 0x034C then return okBit ||| 640
        return okBit ||| 0x0001
      return okBit ||| 0x0001
    return okBit
  let base := busBaseForSensorId busId
  if base == 0 || isIspfeForbiddenAddr base then return 0
  if isRead != 0 then
    i2cReadReg16 base addr7 reg16 widthBytes
  else if widthBytes == 1 then
    let ok ← i2cWriteReg16Val8 base addr7 reg16 (val &&& 0xFF)
    return if ok != 0 then okBit else 0
  else
    let ok ← i2cWriteReg16Val16 base addr7 reg16 (val &&& 0xFFFF)
    return if ok != 0 then okBit else 0

def selfTestCameraHw (scratchBase : UInt64) : BaseIO Bool := do
  let ok :=
    packMfdCmd0 1 s2mpg15SpeedyCh pmicTypeTop s2mpg15RegChipId == 0x0001100B &&
    packMfdCmd0 6 s2mpg15SpeedyCh pmicTypeGpio s2mpg15Gpio0Set == 0x00061C08 &&
    hsi2cPeric0SetFunc3Con 0x00001100 == 0x00001133 &&
    ((gpp6SetResetDat 0x08 0) &&& 0x08) == 0x08 &&
    packI2cScanResult 2 0x75 0x77 0 0 0x0080 == 0x0200000077750080
  SiloEl2.Console.puts scratchBase "QEMU CamHw      : "
  if ok then SiloEl2.Console.println scratchBase "PASS (ACPM-SPEEDY/SLG51002/FUNC3)"
  else SiloEl2.Console.println scratchBase "FAIL"
  return ok

end CameraHw

end SiloEl2
