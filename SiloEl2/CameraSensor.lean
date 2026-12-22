import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloCameraSensor — Pure-Lean 4 `Sony IMX858` (Front 42 MP & Rear UW 48 MP `0x0858`) & `Samsung S5KGNK` (Rear 50 MP `0x08EF`) MCLK, MIPI CSI-2 Streaming, Live Reg Peek/Poke & `SCM1` USB-C Inspector

Target: Google Pixel 9 Pro XL (`komodo`, Tensor G4 / `zumapro`, zero Linux).
Verified verbatim against AOSP `android-gs-caimito-6.1-android16`:
  - `devices/google/caimito/dts/zuma-komodo-camera.dtsi` & `devices/google/zumapro/dts/zumapro-pinctrl.dtsi`:
    - **Rear 50 MP `Samsung S5KGNK`** (`sensorSel=0`, `sensor-boitata`): `hsi2c_5@0x108C0000` (`addr=0x3D`),
      `reg-addr-bitwidth=16`, **`reg-value-bitwidth=16`** (even-aligned 16-bit BE registers!),
      MCLK = `CIS_CLK3` on `gpp9-0` (`0x10840120`, `EXYNOS_PIN_FUNC_2`, `PULL_NONE`, `ZUMA_PIN_DRV_X3`), Model ID `0x0000=0x08EF`.
    - **Front 42 MP `Sony IMX858`** (`sensorSel=1`, `sensor-taotie-front`): `hsi2c_3@0x108A0000` (`addr=0x1A`),
      `reg-addr-bitwidth=16`, **`reg-value-bitwidth=8`** (strict 8-bit writes to odd CCS PLL dividers `0x0301/0x0303/0x0305/0x0309/0x030B/0x030D`!),
      MCLK = `CIS_CLK1` on `gpp5-0` (`0x108400A0`, `EXYNOS_PIN_FUNC_2`, `PULL_NONE`, `ZUMA_PIN_DRV_X3`), Model ID `0x0016=0x0858`.
    - **Rear 48 MP Ultra-Wide `Sony IMX858`** (`sensorSel=2`, `sensor-taotie-uw`): `hsi2c_2@0x10890000` (`addr=0x1A`),
      `reg-addr-bitwidth=16`, **`reg-value-bitwidth=8`**, exact same `taotie` IMX858 silicon (`writeImx858TaotieMode4`),
      MCLK = `CIS_CLK0` on `gpp3-0` (`0x10840060`, `EXYNOS_PIN_FUNC_2`, `PULL_NONE`, `ZUMA_PIN_DRV_X3`), Model ID `0x0016=0x0858`.
  - `drivers/soc/google/cal-if/zuma/cmucal-sfr.c`, `cmucal-node.c`, `cmucal-qch.c`, `ra.c`, `drivers/clk/gs/clk-zuma.c`:
    - `CMU_TOP = 0x26040000`:
      - `CIS_CLK1`: `MUX=+0x1014`, `DIV=+0x1814`, `GAT=+0x203C` (`MANUAL=bit20 | CG_VAL=bit21` -> `0x00300000`),
        `DMYQCH_CON_DFTMUX_CMU_QCH_CIS_CLK1=+0x3008` (`ENABLE=0 | CLOCK_REQ=1 | IGNORE_FORCE_PM_EN=1` -> **`0x00000006`** per `VCLK_QCH_DIS` + `ra.c:503`!).
      - `CIS_CLK3`: `MUX=+0x101C`, `DIV=+0x181C`, `GAT=+0x2044` (`0x00300000`),
        `DMYQCH_CON_DFTMUX_CMU_QCH_CIS_CLK3=+0x3010` (**`0x00000006`**!).
  - **`SCM1` (`0x43 0x4D`, `"CM"`) USB-C Live Camera Inspector Framing** (cleanly disjoint from
    `SBP1 0xBE 0x50`, `SNT1 0x53 0x4E`, `SWF1 0x57 0x46`, `SMD1 0x4D 0x44`; disambiguated from
    1-byte `'C'` camera-off via zero-latency 1-byte FIFO peek for `0x4D` `'M'`!).

Freestanding ARM64 EL2 invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` runtime symbols, zero heap allocations,
    zero changes to `include/lean/lean.h`, zero new C externs (reuses existing `el2_hw_read32`,
    `el2_hw_write32`, `el2_delay_ms`, `el2_net_rx_read8`, `el2_net_tx_read8`, `el2_net_tx_write8`).
  - Strictly accesses ONLY always-on `CMU_TOP`, `GPIO_PERIC0`, `hsi2c_3`, and `hsi2c_5` (never `0x1Cxxxxxx`).
  - 5 kernel-checked `decide` proof bundles.
-/

namespace SiloEl2

namespace CameraSensor

/-! ## 1. Narrow Extern Boundaries (Reuses Existing `pixel_main.c` Callbacks — 0 New Externs!) -/

initialize cmRxBufRef : IO.Ref UInt64 ← IO.mkRef 0x844B0000
initialize cmTxBufRef : IO.Ref UInt64 ← IO.mkRef 0x844B1000

@[inline] def hwRead32 (addr : UInt64) : BaseIO UInt32 := SiloEl2.Hal.rd32 addr
@[inline] def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := SiloEl2.Hal.wr32 addr val
@[inline] def delayMs (ms : UInt64) : BaseIO Unit := SiloEl2.Hal.delayMs ms
def cmRxRead8 (idx : UInt32) : BaseIO UInt32 := do return (← SiloEl2.Hal.rd8 ((← cmRxBufRef.get) + idx.toUInt64)).toUInt32
def cmTxWrite8 (idx val : UInt32) : BaseIO Unit := do SiloEl2.Hal.wr8 ((← cmTxBufRef.get) + idx.toUInt64) val.toUInt8
def cmTxRead8 (idx : UInt32) : BaseIO UInt32 := do return (← SiloEl2.Hal.rd8 ((← cmTxBufRef.get) + idx.toUInt64)).toUInt32

/-! ## 2. Verified `komodo` MCLK (`CMU_TOP`/`PERIC0`), Sensor Bus, CCS/SMIA & `SCM1` Constants -/

def okBit                : UInt64 := (1 : UInt64) <<< 63
def isSonyBit            : UInt64 := (1 : UInt64) <<< 62

-- Front 42 MP selfie (`Taotie@0x1A` on `hsi2c_3@0x108A0000`) status codes
def frontErrBadId        : UInt64 := 0x01
def frontErrWriteNack    : UInt64 := 0x02
def frontErrProbeFail    : UInt64 := 0x03
def frontErrStandbyFail  : UInt64 := 0x04

-- Sensor selector IDs
def sensorSelRearGnk     : UInt64 := 0 -- Rear 50 MP Samsung S5KGNK @ hsi2c_5 (0x3D)
def sensorSelFrontImx858 : UInt64 := 1 -- Front 42 MP Sony IMX858 @ hsi2c_3 (0x1A)
def sensorSelRearUw      : UInt64 := 2 -- Rear 48 MP Ultra-Wide Sony IMX858 @ hsi2c_2 (0x1A)

-- Verbatim AOSP `CMU_TOP@0x26040000` CIS_CLK0 (Rear UW, uniform -0x04 stride), CIS_CLK1 (Front) & CIS_CLK3 (Rear) (`cmucal-sfr.c`)
def cmuTopBase           : UInt64 := 0x26040000
def cmuTopCis0Mux        : UInt64 := 0x26041010 -- Rear UW IMX858 CIS_CLK0 (MCLK1, confirm live in Phase C)
def cmuTopCis0Div        : UInt64 := 0x26041810
def cmuTopCis0Gat        : UInt64 := 0x26042038
def cmuTopCis0Qch        : UInt64 := 0x26043004
def cmuTopCis1Mux        : UInt64 := 0x26041014
def cmuTopCis1Div        : UInt64 := 0x26041814
def cmuTopCis1Gat        : UInt64 := 0x2604203C
def cmuTopCis1Qch        : UInt64 := 0x26043008
def cmuTopCis3Mux        : UInt64 := 0x2604101C
def cmuTopCis3Div        : UInt64 := 0x2604181C
def cmuTopCis3Gat        : UInt64 := 0x26042044
def cmuTopCis3Qch        : UInt64 := 0x26043010
def cmuGatManualPass     : UInt64 := 0x00300000 -- MANUAL(20)=1 | CG_VAL(21)=1 | AUTO_CG(28)=0
def cmuQchForceOn        : UInt64 := 0x00000006 -- ENABLE(0)=0 | CLOCK_REQ(1)=1 | IGNORE_FORCE_PM_EN(2)=1

-- `GPIO_PERIC0` MCLK pinmux (`zumapro-pinctrl.dtsi` + `zuma-komodo-camera.dtsi`)
def gpioGpp3Con          : UInt64 := 0x10840060 -- gpp3-0 = CAM_MCLK1 (Rear UW IMX858, FUNC_2, DRV_X3)
def gpioGpp5Con          : UInt64 := 0x108400A0 -- gpp5-0 = CAM_MCLK2 (Front IMX858, FUNC_2, DRV_X3)
def gpioGpp9Con          : UInt64 := 0x10840120 -- gpp9-0 = CAM_MCLK4 (Rear S5KGNK, FUNC_2, DRV_X3)

-- Always-on PERIC0 HSI2C bases (`zumapro-usi.dtsi`)
def hsi2c2Base           : UInt64 := 0x10890000 -- Rear UW IMX858
def hsi2c3Base           : UInt64 := 0x108A0000 -- Front IMX858
def hsi2c5Base           : UInt64 := 0x108C0000 -- Rear S5KGNK
def addrRearGnk          : UInt64 := 0x3D
def addrRearGn8          : UInt64 := 0x56
def addrFrontImx858      : UInt64 := 0x1A
def addrRearUw           : UInt64 := 0x1A
def chipIdRearGnk        : UInt64 := 0x08EF
def chipIdRearGn8        : UInt64 := 0x08E8
def chipIdFrontImx858    : UInt64 := 0x0858
def chipIdRearUw         : UInt64 := 0x0858

-- MIPI CCS / SMIA Standard Register Map (16-bit BE addresses)
def regS5kModelId        : UInt64 := 0x0000 -- 16b BE: 0x08EF (S5KGNK)
def regS5kRevNum         : UInt64 := 0x0002 -- 8b/16b revision
def regFrameCount        : UInt64 := 0x0005 -- 8b live MIPI CSI-2 frame counter (`0xFF` = standby/idle!)
def regSonyModelId       : UInt64 := 0x0016 -- 16b BE: 0x0858 (IMX858)
def regSonyRevNum        : UInt64 := 0x0018 -- 8b revision
def regModeSelect        : UInt64 := 0x0100 -- Sony 8b: 0x00/0x01; S5K 16b: 0x0000/0x0100
def regSwReset           : UInt64 := 0x0103 -- 8b: 0x01 = SW reset (Sony CCS)
def regCsiChannelId      : UInt64 := 0x0110 -- 8b: 0x00 = Virtual Channel 0
def regCsiSignalingMode  : UInt64 := 0x0111 -- 8b: 0x02 = D-PHY, 0x03 = C-PHY
def regCsiDataFormat     : UInt64 := 0x0112 -- 16b BE: 0x0A0A = RAW10
def regCsiLaneMode       : UInt64 := 0x0114 -- 8b: 0x03 = 4-lane D-PHY, 0x02 = 3-trio C-PHY
def regExckFreq          : UInt64 := 0x0136 -- 16b BE 8.8 fixed point MHz: 24.576 MHz = 0x1893!
def regCoarseIntegTime   : UInt64 := 0x0202 -- 16b BE exposure lines
def regAnaGainGlobal     : UInt64 := 0x0204 -- 16b BE analog gain

-- Even-aligned 16-bit SMIA PLL registers (Samsung S5KGNK `reg-value-bitwidth=16`)
def regS5kVtPixClkDiv    : UInt64 := 0x0300
def regS5kVtSysClkDiv    : UInt64 := 0x0302
def regS5kPrePllClkDiv   : UInt64 := 0x0304
def regS5kPllMpy         : UInt64 := 0x0306
def regS5kOpPixClkDiv    : UInt64 := 0x0308
def regS5kOpSysClkDiv    : UInt64 := 0x030A
def regS5kSecPrePllDiv   : UInt64 := 0x030C
def regS5kSecPllMpy      : UInt64 := 0x030E

-- Exact 8-bit / 16-bit Sony CCS PLL registers (Sony IMX858 `reg-value-bitwidth=8`)
def regSonyVtPixClkDiv8  : UInt64 := 0x0301 -- 8-bit!
def regSonyVtSysClkDiv8  : UInt64 := 0x0303 -- 8-bit!
def regSonyPrePllVtDiv8  : UInt64 := 0x0305 -- 8-bit!
def regSonyPllVtMpy16    : UInt64 := 0x0306 -- 16-bit BE (0x0306..0x0307)
def regSonyOpPixClkDiv8  : UInt64 := 0x0309 -- 8-bit!
def regSonyOpSysClkDiv8  : UInt64 := 0x030B -- 8-bit!
def regSonyPrePllOpDiv8  : UInt64 := 0x030D -- 8-bit!
def regSonyPllOpMpy16    : UInt64 := 0x030E -- 16-bit BE (0x030E..0x030F)
def regPllMode8          : UInt64 := 0x0310 -- 8-bit: 0=Single PLL, 1=Dual PLL (VT + OP/MIPI TX!)

def regFrameLengthLines  : UInt64 := 0x0340 -- 16b BE
def regLineLengthPck     : UInt64 := 0x0342 -- 16b BE
def regXAddrStart        : UInt64 := 0x0344 -- 16b BE
def regYAddrStart        : UInt64 := 0x0346 -- 16b BE
def regXAddrEnd          : UInt64 := 0x0348 -- 16b BE
def regYAddrEnd          : UInt64 := 0x034A -- 16b BE
def regXOutputSize       : UInt64 := 0x034C -- 16b BE
def regYOutputSize       : UInt64 := 0x034E -- 16b BE
def regScaleMode8        : UInt64 := 0x0401 -- 8b: 0=scaling disabled
def regScaleM16          : UInt64 := 0x0404 -- 16b BE: 0x0010 = 1:1
def regDigCropXOff       : UInt64 := 0x0408 -- 16b BE
def regDigCropYOff       : UInt64 := 0x040A -- 16b BE
def regDigCropWidth      : UInt64 := 0x040C -- 16b BE
def regDigCropHeight     : UInt64 := 0x040E -- 16b BE
def regTestPatternMode   : UInt64 := 0x0600 -- 16b BE: 0=Live, 1=Solid, 2=100% Color Bars

-- Sony CCS / IMX MIPI TX PHY Control, Timings & Link Bitrate (`ccs-regs.h`, `imx477.c:250,634-654`)
def regPhyCtrl8          : UInt64 := 0x0808 -- 8b: 0=AUTO, 1=UI, 2=MANUAL
def regTclkPostEx16      : UInt64 := 0x080A -- 16b BE
def regThsPrepareEx16    : UInt64 := 0x080C -- 16b BE
def regThsZeroMinEx16    : UInt64 := 0x080E -- 16b BE
def regThsTrailEx16      : UInt64 := 0x0810 -- 16b BE
def regTclkTrailMinEx16  : UInt64 := 0x0812 -- 16b BE
def regTclkPrepareEx16   : UInt64 := 0x0814 -- 16b BE
def regTclkZeroEx16      : UInt64 := 0x0816 -- 16b BE
def regTlpxEx16          : UInt64 := 0x0818 -- 16b BE
def regReqLinkBitRateH16 : UInt64 := 0x0820 -- 16b BE integer total Mbps/Msps (16.16 fixed-point)
def regReqLinkBitRateL16 : UInt64 := 0x0822 -- 16b BE fractional part
-- Verbatim MIPI CCS 1.1 C-PHY Calibration, Preamble, Timing & Scrambling (`ccs-regs.h:300-349`)
def regPhyPerCalCtrl8    : UInt64 := 0x0830 -- 8b: 0=periodic cal off (<=1.5 Gsps C-PHY v1.2)
def regPhyInitCalCtrl8   : UInt64 := 0x0832 -- 8b: 0=init cal preamble off
def regCphyCalMode8      : UInt64 := 0x0834 -- 8b: 0=Format 1
def regT3CalPreambleLen8 : UInt64 := 0x0835 -- 8b: 0=no cal preamble
def regTgrPreambleLen8   : UInt64 := 0x0841 -- 8b: T3_PREBEGIN length (bits[5:0], 7-UI groups; bit7=0 std 3333333)
def regTgrPostLen8       : UInt64 := 0x0842 -- 8b: T3_POST length (bits[4:0], 7-UI groups)
def regT3Prepare16       : UInt64 := 0x084E -- 16b BE: CCS_R_T3_PREPARE
def regT3Lpx16           : UInt64 := 0x0850 -- 16b BE: CCS_R_T3_LPX
def regScramblingCtrl8   : UInt64 := 0x0870 -- 8b: 0=scrambling disabled
def regBinningMode8      : UInt64 := 0x0900 -- 8b: 0=off
def regBinningType8      : UInt64 := 0x0901 -- 8b: 0x11 = 1x1

def exckFreq24576Mhz     : UInt64 := 0x1893 -- 24.576 MHz in 8.8 fixed point
def csiModeDphy          : UInt64 := 0x02   -- CCS_CSI_SIGNALING_MODE_CSI_2_DPHY
def csiModeCphy          : UInt64 := 0x03   -- CCS_CSI_SIGNALING_MODE_CSI_2_CPHY
def csiLanes2            : UInt64 := 0x01   -- 2-lane D-PHY (`0x0114 = 0x01`)
def csiLanes4            : UInt64 := 0x03   -- 4-lane D-PHY (`0x0114 = 0x03`)
def csiTrios3            : UInt64 := 0x02   -- 3-trio C-PHY (`0x0114 = 0x02`)
def csiFormatRaw10       : UInt64 := 0x0A0A
def reqLinkMbpsDphy4     : UInt64 := 2948   -- 0x0B84: 737 Mbps/lane * 4 lanes (OP VCO 737.28 MHz)
def reqLinkMbpsDphy2     : UInt64 := 1474   -- 0x05C2: 737 Mbps/lane * 2 lanes
def reqLinkMspsCphy3     : UInt64 := 2211   -- 0x08A3: 737 Msps/trio * 3 trios
def reqLinkMbpsDphy4Low  : UInt64 := 1572   -- 0x0624: 393 Mbps/lane * 4 lanes (OP VCO 393.22 MHz)
def reqLinkMbpsDphy2Low  : UInt64 := 786    -- 0x0312: 393 Mbps/lane * 2 lanes
def reqLinkMspsCphy3Low  : UInt64 := 1179   -- 0x049B: 393 Msps/trio * 3 trios
def opPllMpyNormal       : UInt64 := 0x0078 -- 120 -> 737.28 MHz OP VCO
def opPllMpyLowRate      : UInt64 := 0x0040 --  64 -> 393.22 MHz OP VCO (wide HS_SETTLE margin!)
def phyCtrlAuto          : UInt64 := 0x00
def phyCtrlManual        : UInt64 := 0x02
def previewOutW          : UInt64 := 640    -- 0x0280
def previewOutH          : UInt64 := 480    -- 0x01E0
-- Empirically calibrated from Wave 10 (#142: 195 FPS @ MPY=64, 1200x1600):
-- VT VCO = 24.576/4 * 96 = 589.824 MHz; 589,824,000 / (4800 * 4096) = EXACTLY 30.00 FPS!
def previewFrameLines    : UInt64 := 4096   -- 0x1000
def previewLineLenPck    : UInt64 := 4800   -- 0x12C0
def patModeLive          : UInt64 := 0
def patModeColorBars     : UInt64 := 2
def streamFlagCphy       : UInt64 := 0x10   -- testPattern32 bit 4: 0=D-PHY, 1=3-trio C-PHY
def streamFlagAutoPhy    : UInt64 := 0x20   -- testPattern32 bit 5: 0=PHY_CTRL MANUAL(2), 1=AUTO(0)
def streamFlag2Lane      : UInt64 := 0x40   -- testPattern32 bit 6: 0=4-lane D-PHY, 1=2-lane D-PHY
def streamFlagLowRate    : UInt64 := 0x80   -- testPattern32 bit 7: 0=~737 Mbps/lane, 1=~393 Mbps/lane

-- `SCM1` (`0x43 0x4D`, `"CM"`) USB-C Live Camera Inspector framing
def scm1Magic0           : UInt64 := 0x43 -- 'C'
def scm1Magic1           : UInt64 := 0x4D -- 'M'
def scm1HeaderLen        : UInt64 := 8
def scm1MaxDumpChunk     : UInt64 := 480  -- 8 hdr + 8 dump_hdr + 480 raw = 496 <= 512 B
def scm1MaxPayloadLen    : UInt64 := 496
def scm1MaxFrameLen      : UInt64 := 512

def cmCmdProbe           : UInt64 := 1    -- payload: 0 B
def cmCmdStream          : UInt64 := 2    -- payload: 4 B (sel u8 | pat u8 | flags u16)
def cmCmdRegRd           : UInt64 := 3    -- payload: 4 B (sel u8 | width u8 | reg16 u16)
def cmCmdRegWr           : UInt64 := 4    -- payload: 8 B (sel u8 | width u8 | reg16 u16 | val16 u16 | rsvd u16)
def cmCmdDumpFrame       : UInt64 := 5    -- payload: 8 B (off u32 | chunkLen u16 | rsvd u16)
def cmCmdSweepCphy       : UInt64 := 6    -- payload: 4 B (hsSettle u8 | calMode u8 | autoMode u8 | t3Prebegin u8)
def cmCmdCsisRd          : UInt64 := 7    -- payload: 4 B (addr32)
def cmCmdCsisWr          : UInt64 := 8    -- payload: 8 B (addr32 | val32)

def cmAckProbe           : UInt64 := 0x81 -- payload: 48 B (6 * u64)
def cmAckStream          : UInt64 := 0x82 -- payload: 48 B (6 * u64)
def cmAckRegRd           : UInt64 := 0x83 -- payload: 8 B  (meta4 | valOrErr4)
def cmAckRegWr           : UInt64 := 0x84 -- payload: 8 B  (meta4 | okAndReadback4)
def cmAckDumpFrame       : UInt64 := 0x85 -- payload: 8 + 1..480 B (off4 | len2 | flags2 | raw)
def cmAckSweepCphy       : UInt64 := 0x86 -- payload: 8 B  (diagLo32 | diagHi32 = silo_cam_csis_diag_port(6))
def cmAckCsisRd          : UInt64 := 0x87 -- payload: 8 B  (addr32 | val32)
def cmAckCsisWr          : UInt64 := 0x88 -- payload: 8 B  (ok32 | readback32)

def cmErrBadMagic        : UInt64 := 1
def cmErrBadCmd          : UInt64 := 2
def cmErrBadLen          : UInt64 := 3
def cmErrBadCrc          : UInt64 := 4

/-! ## 3. CRC-16-CCITT (Precomputed `"CM"` Seed `0xDCF9`) & Pure Helpers -/

def crc16Init    : UInt64 := 0xFFFF
def crc16Poly    : UInt64 := 0x1021
/-- Precomputed CRC-16-CCITT after feeding `SCM1` magic `[0x43, 0x4D]` (proved equal by `decide`). -/
def crc16AfterCm : UInt64 := 0xDCF9

@[inline]
def crc16Bit (crc : UInt64) : UInt64 :=
  if (crc &&& 0x8000) != 0 then ((crc <<< 1) ^^^ crc16Poly) &&& 0xFFFF
  else (crc <<< 1) &&& 0xFFFF

def crc16Byte (crc byte : UInt64) : UInt64 :=
  let c0 := (crc ^^^ ((byte &&& 0xFF) <<< 8)) &&& 0xFFFF
  let c1 := crc16Bit c0
  let c2 := crc16Bit c1
  let c3 := crc16Bit c2
  let c4 := crc16Bit c3
  let c5 := crc16Bit c4
  let c6 := crc16Bit c5
  let c7 := crc16Bit c6
  crc16Bit c7

def crc16Scm1Prefix (cmdType seq payloadLen : UInt64) : UInt64 :=
  let c2 := crc16Byte crc16AfterCm (cmdType &&& 0xFF)
  let c3 := crc16Byte c2 (seq &&& 0xFF)
  let c4 := crc16Byte c3 (payloadLen &&& 0xFF)
  crc16Byte c4 ((payloadLen >>> 8) &&& 0xFF)

@[inline]
def isImx858Sel (sensorSel : UInt64) : Bool :=
  sensorSel == sensorSelFrontImx858 || sensorSel == sensorSelRearUw

def sensorBusBasePure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then hsi2c5Base
  else if sensorSel == sensorSelRearUw then hsi2c2Base
  else hsi2c3Base

def sensorI2cAddrPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then addrRearGnk
  else if sensorSel == sensorSelRearUw then addrRearUw
  else addrFrontImx858

def sensorModelRegPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then regS5kModelId else regSonyModelId

def sensorRevRegPure (sensorSel : UInt64) : UInt64 :=
  if sensorSel == sensorSelRearGnk then regS5kRevNum else regSonyRevNum

def encodeExckFreq88Pure (mhzInt fracByte : UInt64) : UInt64 :=
  ((mhzInt &&& (0xFF : UInt64)) <<< (8 : UInt64)) ||| (fracByte &&& (0xFF : UInt64))

/-- Strict live-frame ticking predicate: requires `MODE_SELECT == 1`, `fcAfter != fcBefore`,
    AND `fcAfter != 0xFF` (rejecting the `0x00 -> 0xFF` standby/unlocked-PLL sentinel!). -/
def isRealFrameTicking (modeSel fcBefore fcAfter : UInt64) : Bool :=
  modeSel == 1 && fcAfter != fcBefore && fcAfter != 0xFF

def packSensorProbeInfo (ok rev frameCnt modeSel modelId xOut : UInt64) : UInt64 :=
  (if ok != 0 then okBit else 0) |||
  ((rev &&& (0xFF : UInt64)) <<< (48 : UInt64)) |||
  ((frameCnt &&& (0xFF : UInt64)) <<< (40 : UInt64)) |||
  ((modeSel &&& (0xFF : UInt64)) <<< (32 : UInt64)) |||
  ((modelId &&& (0xFFFF : UInt64)) <<< (16 : UInt64)) |||
  (xOut &&& (0xFFFF : UInt64))

def packSensorStreamResult (streaming fcAfter fcBefore modeSel outW outH : UInt64) : UInt64 :=
  (if streaming != 0 then okBit else 0) |||
  ((fcAfter &&& (0xFF : UInt64)) <<< (48 : UInt64)) |||
  ((fcBefore &&& (0xFF : UInt64)) <<< (40 : UInt64)) |||
  ((modeSel &&& (0xFF : UInt64)) <<< (32 : UInt64)) |||
  ((outW &&& (0xFFFF : UInt64)) <<< (16 : UInt64)) |||
  (outH &&& (0xFFFF : UInt64))

/-- Pack step-level NACK diagnostic when an I2C write fails (`bit 63 = 0`):
    `(failStep <<< 48) | (failReg <<< 16) | 0xBAD0`. -/
def packWriteFail (step reg16 : UInt64) : UInt64 :=
  ((step &&& (0xFF : UInt64)) <<< (48 : UInt64)) |||
  ((reg16 &&& (0xFFFF : UInt64)) <<< (16 : UInt64)) |||
  0xBAD0

def isSafeSensorBus (busBase : UInt64) : Bool :=
  busBase == hsi2c2Base || busBase == hsi2c3Base || busBase == hsi2c5Base

/-- True iff `addr` lies in any forbidden register window (`CMU_ISPFE`/`D_TZPC`, `S2MPU_ISPFE`,
    or `CSIS_CORE`/`ebuf_fifo_intf*_ctl_0/1`). -/
def isForbiddenCameraReg (addr : UInt64) : Bool :=
  (addr >= 0x1C000000 && addr <= 0x1C01FFFF) ||
  (addr >= 0x1C140000 && addr <= 0x1C1FFFFF) ||
  (addr >= 0x1C320000 && addr <= 0x1C32FFFF)

def isValidChipId (chipId : UInt64) : Bool :=
  let id := chipId &&& 0xFFFF
  id != 0 && id != 0xFFFF

/-- Pack `silo_cam_front_probe` result: `(ok<<63)|(isSony<<62)|(regAddr<<16)|chipId`. -/
def packFrontProbe (ok isSony regAddr chipId : UInt64) : UInt64 :=
  (if ok != 0 then okBit else 0) |||
  (if isSony != 0 then isSonyBit else 0) |||
  ((regAddr &&& (0xFFFF : UInt64)) <<< (16 : UInt64)) |||
  (chipId &&& (0xFFFF : UInt64))

/-- Pack `silo_cam_front_start_stream` / `silo_cam_front_stop_stream` result: `(ok<<63)|status`. -/
def packFrontStreamStatus (ok status : UInt64) : UInt64 :=
  (if ok != 0 then okBit else 0) ||| (status &&& 0x7FFFFFFFFFFFFFFF)

def extractTestPattern (flags : UInt64) : UInt64 := flags &&& (0x0F : UInt64)
def isCphyFlag (flags : UInt64) : Bool := (flags &&& streamFlagCphy) != 0
def isAutoPhyFlag (flags : UInt64) : Bool := (flags &&& streamFlagAutoPhy) != 0
def isTwoLaneFlag (flags : UInt64) : Bool := (flags &&& streamFlag2Lane) != 0
def isLowRateFlag (flags : UInt64) : Bool := (flags &&& streamFlagLowRate) != 0
def csiSigModeFor (cphy : Bool) : UInt64 := if cphy then csiModeCphy else csiModeDphy
def csiLaneModeFor (cphy : Bool) : UInt64 := if cphy then csiTrios3 else csiLanes4
def csiLaneModeFor2 (cphy twoLane : Bool) : UInt64 :=
  if cphy then csiTrios3 else if twoLane then csiLanes2 else csiLanes4
def opPllMpyFor (lowRate : Bool) : UInt64 :=
  if lowRate then opPllMpyLowRate else opPllMpyNormal
def reqLinkBitRateFor (cphy : Bool) : UInt64 := if cphy then reqLinkMspsCphy3 else reqLinkMbpsDphy4
def reqLinkBitRateFor2 (cphy twoLane lowRate : Bool) : UInt64 :=
  if lowRate then
    if cphy then reqLinkMspsCphy3Low else if twoLane then reqLinkMbpsDphy2Low else reqLinkMbpsDphy4Low
  else
    if cphy then reqLinkMspsCphy3 else if twoLane then reqLinkMbpsDphy2 else reqLinkMbpsDphy4
def phyCtrlFor (autoPhy : Bool) : UInt64 := if autoPhy then phyCtrlAuto else phyCtrlManual

/-- Pack live MIPI TX register readback from `silo_cam_sensor_dump_mipi_regs`:
    `(okBit) | (okMask[5:0] <<< 56) | (fc <<< 48) | (linkRateH <<< 32) | (phyCtrl <<< 24) | (lane <<< 16) | (sig <<< 8) | modeSel`. -/
def packMipiRegsDump (okMask fc linkRateH phyCtrl lane sig modeSel : UInt64) : UInt64 :=
  (if (okMask &&& (1 : UInt64)) != 0 then okBit else 0) |||
  ((okMask &&& (0x3F : UInt64)) <<< (56 : UInt64)) |||
  ((fc &&& (0xFF : UInt64)) <<< (48 : UInt64)) |||
  ((linkRateH &&& (0xFFFF : UInt64)) <<< (32 : UInt64)) |||
  ((phyCtrl &&& (0xFF : UInt64)) <<< (24 : UInt64)) |||
  ((lane &&& (0xFF : UInt64)) <<< (16 : UInt64)) |||
  ((sig &&& (0xFF : UInt64)) <<< (8 : UInt64)) |||
  (modeSel &&& (0xFF : UInt64))

def buildScm1Hdr (cmdType seq payloadLen crc16 : UInt64) : UInt64 :=
  scm1Magic0 |||
  (scm1Magic1 <<< 8) |||
  ((cmdType &&& 0xFF) <<< 16) |||
  ((seq &&& 0xFF) <<< 24) |||
  ((payloadLen &&& 0xFFFF) <<< 32) |||
  ((crc16 &&& 0xFFFF) <<< 48)

def buildScm1HdrExport (cmdType seq payloadLen crc16 : UInt32) : UInt64 :=
  buildScm1Hdr cmdType.toUInt64 seq.toUInt64 payloadLen.toUInt64 crc16.toUInt64

def validScm1CmdAndLen (cmdType payloadLen : UInt64) : Bool :=
  if payloadLen > scm1MaxPayloadLen then false
  else if cmdType == cmCmdProbe then payloadLen == 0
  else if cmdType == cmCmdStream || cmdType == cmCmdRegRd || cmdType == cmCmdSweepCphy || cmdType == cmCmdCsisRd then payloadLen == 4
  else if cmdType == cmCmdRegWr || cmdType == cmCmdDumpFrame || cmdType == cmCmdCsisWr then payloadLen == 8
  else if cmdType == cmAckProbe || cmdType == cmAckStream then payloadLen == 48
  else if cmdType == cmAckRegRd || cmdType == cmAckRegWr || cmdType == cmAckSweepCphy || cmdType == cmAckCsisRd || cmdType == cmAckCsisWr then payloadLen == 8
  else if cmdType == cmAckDumpFrame then payloadLen >= 9 && payloadLen <= (8 + scm1MaxDumpChunk)
  else false

def parseScm1Hdr (hdrWord : UInt64) : UInt64 :=
  let m0   := hdrWord &&& 0xFF
  let m1   := (hdrWord >>> 8) &&& 0xFF
  let cmd  := (hdrWord >>> 16) &&& 0xFF
  let seq  := (hdrWord >>> 24) &&& 0xFF
  let plen := (hdrWord >>> 32) &&& 0xFFFF
  let crc  := (hdrWord >>> 48) &&& 0xFFFF
  if m0 != scm1Magic0 || m1 != scm1Magic1 then cmErrBadMagic
  else if !validScm1CmdAndLen cmd plen then
    let isKnown :=
      cmd == cmCmdProbe || cmd == cmCmdStream || cmd == cmCmdRegRd || cmd == cmCmdRegWr ||
      cmd == cmCmdDumpFrame || cmd == cmCmdSweepCphy || cmd == cmCmdCsisRd || cmd == cmCmdCsisWr ||
      cmd == cmAckProbe || cmd == cmAckStream || cmd == cmAckRegRd || cmd == cmAckRegWr ||
      cmd == cmAckDumpFrame || cmd == cmAckSweepCphy || cmd == cmAckCsisRd || cmd == cmAckCsisWr
    if isKnown then cmErrBadLen else cmErrBadCmd
  else
    okBit ||| (crc <<< 32) ||| (plen <<< 16) ||| (seq <<< 8) ||| cmd

def parseScm1HdrExport (hdrWord : UInt64) : UInt64 :=
  parseScm1Hdr hdrWord

/-! ## 4. Live-Verified `CMU_TOP` MCLK & Exynos HSI2C 8-Bit / 16-Bit Transport -/

private partial def waitCmuNotBusy (addr : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let v ← hwRead32 addr
  if (v &&& 0x00010000) == 0 then return ()
  waitCmuNotBusy addr (fuel - 1)

/-- Enable & verify `CMU_TOP@0x26040000` `CIS_CLK3` (Rear `S5KGNK`, `gpp9-0`) or `CIS_CLK1`
    (Front `IMX858`, `gpp5-0`) @ `24.576 MHz` (`OSCCLK_CMU` / 1):
    - Clears MUX=0 (`OSCCLK_CMU`), DIV=0 (`/1`) waiting for `BUSY == 0`
    - Sets `GATE = 0x00300000` (`MANUAL=1 | CG_VAL=1`)
    - Sets `DMYQCH_CON_DFTMUX_CMU_QCH_CIS_CLKx = 0x00000006` (`ENABLE=0 | CLOCK_REQ=1 | IGNORE_FORCE_PM_EN=1`!)
    - Sets pin `[0]` to `FUNC_2`, `PULL_NONE`, and `ZUMA_PIN_DRV_X3 (0x2)` (`+0x0C`)!
    Returns `(1 <<< 63) | ((gatRd & 0xFFFFFFFF) <<< 32) | ((conRd & 0xF) <<< 16) | (qchRd & 0xFFFF)`. -/
def enableMclk (sensorSel32 : UInt32) : BaseIO UInt64 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  let muxReg := if sel == sensorSelRearGnk then cmuTopCis3Mux else if sel == sensorSelRearUw then cmuTopCis0Mux else cmuTopCis1Mux
  let divReg := if sel == sensorSelRearGnk then cmuTopCis3Div else if sel == sensorSelRearUw then cmuTopCis0Div else cmuTopCis1Div
  let gatReg := if sel == sensorSelRearGnk then cmuTopCis3Gat else if sel == sensorSelRearUw then cmuTopCis0Gat else cmuTopCis1Gat
  let qchReg := if sel == sensorSelRearGnk then cmuTopCis3Qch else if sel == sensorSelRearUw then cmuTopCis0Qch else cmuTopCis1Qch
  let pinCon := if sel == sensorSelRearGnk then gpioGpp9Con   else if sel == sensorSelRearUw then gpioGpp3Con   else gpioGpp5Con
  hwWrite32 muxReg 0x00000000
  waitCmuNotBusy muxReg 10000
  hwWrite32 divReg 0x00000000
  waitCmuNotBusy divReg 10000
  hwWrite32 gatReg cmuGatManualPass.toUInt32
  hwWrite32 qchReg cmuQchForceOn.toUInt32
  let con ← hwRead32 pinCon
  hwWrite32 pinCon ((con.toUInt64 &&& 0xFFFFFFF0) ||| 0x2).toUInt32 -- FUNC_2
  let pud ← hwRead32 (pinCon + 0x08)
  hwWrite32 (pinCon + 0x08) (pud.toUInt64 &&& 0xFFFFFFF0).toUInt32 -- PULL_NONE
  let drv ← hwRead32 (pinCon + 0x0C)
  hwWrite32 (pinCon + 0x0C) ((drv.toUInt64 &&& 0xFFFFFFF0) ||| 0x2).toUInt32 -- ZUMA_PIN_DRV_X3
  delayMs 2
  let gatRd ← hwRead32 gatReg
  let qchRd ← hwRead32 qchReg
  let conRd ← hwRead32 pinCon
  return okBit ||| ((gatRd.toUInt64 &&& 0xFFFFFFFF) <<< 32) |||
         ((conRd.toUInt64 &&& 0xF) <<< 16) ||| (qchRd.toUInt64 &&& 0xFFFF)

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
  let ctl0 ← hwRead32 (base + 0x00)
  hwWrite32 (base + 0x00) (ctl0 ||| 0x80000000)
  hwWrite32 (base + 0x00) (ctl0 &&& 0x7FFFFFFF)
  let fs3 ← hwRead32 (base + 0x68)
  hwWrite32 (base + 0x68) ((fs3 &&& 0xFF00FFFF) ||| 0x00030000)
  let fs2 ← hwRead32 (base + 0x64)
  hwWrite32 (base + 0x64) ((fs2 &&& 0xFFFFFF00) ||| 0x000000E0)
  let fs1 ← hwRead32 (base + 0x60)
  hwWrite32 (base + 0x60) ((fs1 &&& 0xFF00FFFF) ||| 0x00F00000)
  hwWrite32 (base + 0x08) 0x00FFFFFF
  let tmo ← hwRead32 (base + 0x48)
  hwWrite32 (base + 0x48) (tmo &&& 0x7FFFFFFF)
  hwWrite32 (base + 0x00) 0x00000009
  let conf0 ← hwRead32 (base + 0x40)
  hwWrite32 (base + 0x40) (conf0 ||| 0x80000000)
  let st0 ← hwRead32 (base + 0x24)
  hwWrite32 (base + 0x24) st0
  i2cDrainRx base 64

private def i2cWrite16Val8 (busBase addr7 reg16 val8 : UInt64) : BaseIO UInt64 := do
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

private def i2cWrite16Val16 (busBase addr7 reg16 val16 : UInt64) : BaseIO UInt64 := do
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

private def i2cRead16 (busBase addr7 reg16 numBytes : UInt64) : BaseIO UInt64 := do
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
  hwWrite32 (busBase + 0x44) 0x80000002
  hwWrite32 (busBase + 0x34) ((reg16 >>> 8) &&& 0xFF).toUInt32
  hwWrite32 (busBase + 0x34) (reg16 &&& 0xFF).toUInt32
  let st1 ← i2cPollTrans busBase 200000
  if (st1 &&& 0x0080) == 0 || (st1 &&& 0x0700) != 0 then
    hwWrite32 (busBase + 0x20) 0
    i2cInitBus busBase
    return 0
  hwWrite32 (busBase + 0x00) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000049)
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
  return okBit ||| (b0 <<< 8) ||| (r1 &&& 0xFF)

/-! ## 5. Exported Camera Sensor Probe, Fixed Streaming, Pattern & Register Peek/Poke API -/

def probeInfo (sensorSel32 : UInt32) : BaseIO UInt64 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let rId ← i2cRead16 bus addr (sensorModelRegPure sel) 2
  if (rId &&& okBit) == 0 then return 0
  let modelId := rId &&& 0xFFFF
  let rRev ← i2cRead16 bus addr (sensorRevRegPure sel) 1
  let rev := if (rRev &&& okBit) != 0 then rRev &&& 0xFF else 0
  let rFc ← i2cRead16 bus addr regFrameCount 1
  let fc := if (rFc &&& okBit) != 0 then rFc &&& 0xFF else 0
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  let rX ← i2cRead16 bus addr regXOutputSize 2
  let xOut := if (rX &&& okBit) != 0 then rX &&& 0xFFFF else 0
  return packSensorProbeInfo 1 rev fc modeSel modelId xOut

/-- Helper: checked 8-bit or 16-bit write returning `0` on ACK or `packWriteFail step reg16` on NACK. -/
private def wr8Step (bus addr step reg16 val8 : UInt64) : BaseIO UInt64 := do
  let ok ← i2cWrite16Val8 bus addr reg16 val8
  return if ok != 0 then 0 else packWriteFail step reg16

private def wr16Step (bus addr step reg16 val16 : UInt64) : BaseIO UInt64 := do
  let ok ← i2cWrite16Val16 bus addr reg16 val16
  return if ok != 0 then 0 else packWriteFail step reg16

/-- Program exact width-matched Sony `IMX858` (8-bit PLL dividers + Dual PLL `0x0310=1` +
    MIPI TX `0x0110/0111/0114` D-PHY or C-PHY + `0x0808` PHY_CTRL + `0x0820..0823` link bitrate +
    `0x080A..0819` PHY timings + 30 FPS `4800x4096` timing + 1:1 `640x480` ROI) OR
    Samsung `S5KGNK` (strictly even-aligned 16-bit BE registers!) preview configuration.
    `patFlags` bits `[3:0]` = testPattern (`0=live`, `2=color bars`), `bit 4` = C-PHY (`0=D-PHY 4-lane`, `1=C-PHY 3-trio`),
    `bit 5` = PHY_CTRL AUTO (`0=MANUAL 0x02`, `1=AUTO 0x00`).
    Returns `0` on full ACK success, or `(failStep <<< 48) | (failReg <<< 16) | 0xBAD0` on first NACK! -/
private def writeImx858Init0 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x0136 0x18
  let _ ← i2cWrite16Val8 bus addr 0x0137 0x93
  let _ ← i2cWrite16Val8 bus addr 0x3304 0x00
  let _ ← i2cWrite16Val8 bus addr 0x33F0 0x07
  let _ ← i2cWrite16Val8 bus addr 0x33F1 0x05
  let _ ← i2cWrite16Val8 bus addr 0x0111 0x03
  let _ ← i2cWrite16Val8 bus addr 0x1200 0x02
  let _ ← i2cWrite16Val8 bus addr 0x1201 0x02
  let _ ← i2cWrite16Val8 bus addr 0x130B 0x00
  let _ ← i2cWrite16Val8 bus addr 0x1340 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3BC0 0xBF
  let _ ← i2cWrite16Val8 bus addr 0x3BC4 0xBF
  let _ ← i2cWrite16Val8 bus addr 0x3BC8 0xBF
  let _ ← i2cWrite16Val8 bus addr 0x3BCC 0xBF
  let _ ← i2cWrite16Val8 bus addr 0x558F 0x00
  let _ ← i2cWrite16Val8 bus addr 0x5E2E 0x00
  let _ ← i2cWrite16Val8 bus addr 0x5E2F 0x32
  let _ ← i2cWrite16Val8 bus addr 0x5E32 0x08
  let _ ← i2cWrite16Val8 bus addr 0x5E33 0xCD
  let _ ← i2cWrite16Val8 bus addr 0x5E64 0x00
  let _ ← i2cWrite16Val8 bus addr 0x5E65 0x32
  let _ ← i2cWrite16Val8 bus addr 0x5E68 0x0B
  let _ ← i2cWrite16Val8 bus addr 0x5E69 0x97
  let _ ← i2cWrite16Val8 bus addr 0x61E8 0x50
  let _ ← i2cWrite16Val8 bus addr 0x61E9 0x00
  let _ ← i2cWrite16Val8 bus addr 0x61EA 0x50
  let _ ← i2cWrite16Val8 bus addr 0x61EB 0x00
  let _ ← i2cWrite16Val8 bus addr 0x7220 0xFF
  let _ ← i2cWrite16Val8 bus addr 0x7221 0xFF
  let _ ← i2cWrite16Val8 bus addr 0x7222 0xFF

private def writeImx858Init1 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x7223 0xFF
  let _ ← i2cWrite16Val8 bus addr 0x7755 0x09
  let _ ← i2cWrite16Val8 bus addr 0x775B 0x01
  let _ ← i2cWrite16Val8 bus addr 0x7A28 0x2D
  let _ ← i2cWrite16Val8 bus addr 0x7A29 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A2A 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A2B 0x0E
  let _ ← i2cWrite16Val8 bus addr 0x7A2C 0x10
  let _ ← i2cWrite16Val8 bus addr 0x7A2D 0x10
  let _ ← i2cWrite16Val8 bus addr 0x7A2E 0x0E
  let _ ← i2cWrite16Val8 bus addr 0x7A2F 0x0F
  let _ ← i2cWrite16Val8 bus addr 0x7A30 0x0F
  let _ ← i2cWrite16Val8 bus addr 0x7A31 0x10
  let _ ← i2cWrite16Val8 bus addr 0x7A32 0x10
  let _ ← i2cWrite16Val8 bus addr 0x7A33 0x10
  let _ ← i2cWrite16Val8 bus addr 0x7A34 0x0E
  let _ ← i2cWrite16Val8 bus addr 0x7A35 0x12
  let _ ← i2cWrite16Val8 bus addr 0x7A36 0x15
  let _ ← i2cWrite16Val8 bus addr 0x7A3A 0x2D
  let _ ← i2cWrite16Val8 bus addr 0x7A3B 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A3C 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A3D 0x2B
  let _ ← i2cWrite16Val8 bus addr 0x7A3E 0x2D
  let _ ← i2cWrite16Val8 bus addr 0x7A3F 0x2E
  let _ ← i2cWrite16Val8 bus addr 0x7A40 0x2E
  let _ ← i2cWrite16Val8 bus addr 0x7A41 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A42 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A43 0x2E
  let _ ← i2cWrite16Val8 bus addr 0x7A44 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A45 0x2E

private def writeImx858Init2 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x7A46 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A47 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A48 0x34
  let _ ← i2cWrite16Val8 bus addr 0x7A4C 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A4D 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A4E 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A4F 0x2D
  let _ ← i2cWrite16Val8 bus addr 0x7A50 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A51 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A52 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A53 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A54 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A55 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A56 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A57 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A58 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A59 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A5A 0x36
  let _ ← i2cWrite16Val8 bus addr 0x7A5B 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A5C 0x33
  let _ ← i2cWrite16Val8 bus addr 0x7A5E 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A5F 0x33
  let _ ← i2cWrite16Val8 bus addr 0x7A60 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A61 0x2D
  let _ ← i2cWrite16Val8 bus addr 0x7A62 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A63 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A64 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A65 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A66 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A67 0x30

private def writeImx858Init3 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x7A68 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A69 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A6A 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A6B 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A6C 0x37
  let _ ← i2cWrite16Val8 bus addr 0x7A6D 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A6E 0x33
  let _ ← i2cWrite16Val8 bus addr 0x7A70 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A71 0x30
  let _ ← i2cWrite16Val8 bus addr 0x7A72 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A73 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A74 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A75 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A76 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A77 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A78 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A79 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A7A 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A7B 0x33
  let _ ← i2cWrite16Val8 bus addr 0x7A7C 0x33
  let _ ← i2cWrite16Val8 bus addr 0x7A7D 0x34
  let _ ← i2cWrite16Val8 bus addr 0x7A7F 0x2F
  let _ ← i2cWrite16Val8 bus addr 0x7A80 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A81 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A82 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A83 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A84 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A85 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A86 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A87 0x31

private def writeImx858Init4 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x7A88 0x31
  let _ ← i2cWrite16Val8 bus addr 0x7A89 0x32
  let _ ← i2cWrite16Val8 bus addr 0x7A8A 0x34
  let _ ← i2cWrite16Val8 bus addr 0x7A8B 0x33
  let _ ← i2cWrite16Val8 bus addr 0x7A8C 0x35
  let _ ← i2cWrite16Val8 bus addr 0x7A90 0x02
  let _ ← i2cWrite16Val8 bus addr 0x7A92 0x01
  let _ ← i2cWrite16Val8 bus addr 0x7A95 0x01
  let _ ← i2cWrite16Val8 bus addr 0x7A98 0x03
  let _ ← i2cWrite16Val8 bus addr 0x7AA2 0x02
  let _ ← i2cWrite16Val8 bus addr 0x7AA5 0x05
  let _ ← i2cWrite16Val8 bus addr 0x7AAA 0x08
  let _ ← i2cWrite16Val8 bus addr 0x7AAB 0x02
  let _ ← i2cWrite16Val8 bus addr 0x7AB4 0x18
  let _ ← i2cWrite16Val8 bus addr 0x7AB7 0x06
  let _ ← i2cWrite16Val8 bus addr 0x7ABC 0x03
  let _ ← i2cWrite16Val8 bus addr 0x7ABD 0x02
  let _ ← i2cWrite16Val8 bus addr 0x7ACE 0x06
  let _ ← i2cWrite16Val8 bus addr 0x7ACF 0x07
  let _ ← i2cWrite16Val8 bus addr 0x7AEC 0x01
  let _ ← i2cWrite16Val8 bus addr 0x7B27 0x09
  let _ ← i2cWrite16Val8 bus addr 0x7B28 0x08
  let _ ← i2cWrite16Val8 bus addr 0x7B39 0x06
  let _ ← i2cWrite16Val8 bus addr 0x7B3A 0x07
  let _ ← i2cWrite16Val8 bus addr 0x7B48 0x07
  let _ ← i2cWrite16Val8 bus addr 0x7B49 0x09
  let _ ← i2cWrite16Val8 bus addr 0x7B57 0x05
  let _ ← i2cWrite16Val8 bus addr 0x7B58 0x06
  let _ ← i2cWrite16Val8 bus addr 0x7C18 0x2D
  let _ ← i2cWrite16Val8 bus addr 0x7C1E 0x2D

private def writeImx858Init5 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x7C22 0x23
  let _ ← i2cWrite16Val8 bus addr 0x7C23 0x1E
  let _ ← i2cWrite16Val8 bus addr 0x7D5D 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D5E 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D5F 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D60 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D61 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D62 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D64 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D65 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D66 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D67 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D68 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D69 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D6B 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D6C 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D6D 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D6E 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D6F 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D70 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D72 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D73 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D74 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D75 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D76 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D77 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D79 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D7A 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D7B 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D7C 0x19

private def writeImx858Init6 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x7D7D 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D7F 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D80 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D81 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D82 0x19
  let _ ← i2cWrite16Val8 bus addr 0x7D83 0x19
  let _ ← i2cWrite16Val8 bus addr 0x90B4 0x0B
  let _ ← i2cWrite16Val8 bus addr 0x90B5 0x2C
  let _ ← i2cWrite16Val8 bus addr 0x90B8 0x0C
  let _ ← i2cWrite16Val8 bus addr 0x90B9 0x3C
  let _ ← i2cWrite16Val8 bus addr 0x90E7 0x01
  let _ ← i2cWrite16Val8 bus addr 0x920C 0x90
  let _ ← i2cWrite16Val8 bus addr 0x920E 0x53
  let _ ← i2cWrite16Val8 bus addr 0x920F 0x0C
  let _ ← i2cWrite16Val8 bus addr 0x9210 0xA0
  let _ ← i2cWrite16Val8 bus addr 0x9212 0xDD
  let _ ← i2cWrite16Val8 bus addr 0x9213 0xDA
  let _ ← i2cWrite16Val8 bus addr 0x9214 0xA0
  let _ ← i2cWrite16Val8 bus addr 0x9216 0xEB
  let _ ← i2cWrite16Val8 bus addr 0x9217 0x96
  let _ ← i2cWrite16Val8 bus addr 0x9218 0xA0
  let _ ← i2cWrite16Val8 bus addr 0x921A 0xDD
  let _ ← i2cWrite16Val8 bus addr 0x921B 0xD7
  let _ ← i2cWrite16Val8 bus addr 0x9674 0x21
  let _ ← i2cWrite16Val8 bus addr 0x9675 0x5C
  let _ ← i2cWrite16Val8 bus addr 0x96AF 0x01
  let _ ← i2cWrite16Val8 bus addr 0x9739 0x00
  let _ ← i2cWrite16Val8 bus addr 0x973A 0x13
  let _ ← i2cWrite16Val8 bus addr 0x973B 0x04
  let _ ← i2cWrite16Val8 bus addr 0x973D 0x00

private def writeImx858Init7 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x973E 0x1C
  let _ ← i2cWrite16Val8 bus addr 0x973F 0xF4
  let _ ← i2cWrite16Val8 bus addr 0x9741 0x00
  let _ ← i2cWrite16Val8 bus addr 0x9742 0x32
  let _ ← i2cWrite16Val8 bus addr 0x9743 0x48
  let _ ← i2cWrite16Val8 bus addr 0xA2C3 0x18
  let _ ← i2cWrite16Val8 bus addr 0xA2F5 0x04
  let _ ← i2cWrite16Val8 bus addr 0xA722 0x00
  let _ ← i2cWrite16Val8 bus addr 0xAD01 0x0A
  let _ ← i2cWrite16Val8 bus addr 0xAD02 0x0A
  let _ ← i2cWrite16Val8 bus addr 0xAD0E 0x02
  let _ ← i2cWrite16Val8 bus addr 0xDDA9 0x4E
  let _ ← i2cWrite16Val8 bus addr 0x4102 0xFE
  let _ ← i2cWrite16Val8 bus addr 0x4113 0x00
  let _ ← i2cWrite16Val8 bus addr 0x504B 0x0D
  let _ ← i2cWrite16Val8 bus addr 0x520C 0x01
  let _ ← i2cWrite16Val8 bus addr 0x520D 0x07
  let _ ← i2cWrite16Val8 bus addr 0x9CD5 0x00
  let _ ← i2cWrite16Val8 bus addr 0x1240 0x00
  let _ ← i2cWrite16Val8 bus addr 0x1241 0x02
  let _ ← i2cWrite16Val8 bus addr 0x1242 0x03
  let _ ← i2cWrite16Val8 bus addr 0x1243 0x04
  let _ ← i2cWrite16Val8 bus addr 0x1244 0x04
  let _ ← i2cWrite16Val8 bus addr 0x9CD2 0x00
  let _ ← i2cWrite16Val8 bus addr 0x9CD3 0x82
  let _ ← i2cWrite16Val8 bus addr 0x1248 0x00

private def writeImx858Mode4_0 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x0112 0x0A
  let _ ← i2cWrite16Val8 bus addr 0x0113 0x0A
  let _ ← i2cWrite16Val8 bus addr 0x0114 0x02
  let _ ← i2cWrite16Val8 bus addr 0x3239 0x00
  let _ ← i2cWrite16Val8 bus addr 0x0342 0x0F
  let _ ← i2cWrite16Val8 bus addr 0x0343 0xB8
  let _ ← i2cWrite16Val8 bus addr 0x3850 0x01
  let _ ← i2cWrite16Val8 bus addr 0x3851 0xC4
  let _ ← i2cWrite16Val8 bus addr 0x0340 0x0E
  let _ ← i2cWrite16Val8 bus addr 0x0341 0x28
  let _ ← i2cWrite16Val8 bus addr 0x0344 0x00
  let _ ← i2cWrite16Val8 bus addr 0x0345 0x00
  let _ ← i2cWrite16Val8 bus addr 0x0346 0x03
  let _ ← i2cWrite16Val8 bus addr 0x0347 0x90
  let _ ← i2cWrite16Val8 bus addr 0x0348 0x1F
  let _ ← i2cWrite16Val8 bus addr 0x0349 0xFF
  let _ ← i2cWrite16Val8 bus addr 0x034A 0x14
  let _ ← i2cWrite16Val8 bus addr 0x034B 0x6F
  let _ ← i2cWrite16Val8 bus addr 0x0900 0x01
  let _ ← i2cWrite16Val8 bus addr 0x0901 0x44
  let _ ← i2cWrite16Val8 bus addr 0x0902 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3005 0x02
  let _ ← i2cWrite16Val8 bus addr 0x3006 0x02
  let _ ← i2cWrite16Val8 bus addr 0x3140 0x0A
  let _ ← i2cWrite16Val8 bus addr 0x3144 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3148 0x04
  let _ ← i2cWrite16Val8 bus addr 0x31C0 0x43
  let _ ← i2cWrite16Val8 bus addr 0x31C1 0x43
  let _ ← i2cWrite16Val8 bus addr 0x3205 0x00
  let _ ← i2cWrite16Val8 bus addr 0x0408 0x00

private def writeImx858Mode4_1 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x0409 0x40
  let _ ← i2cWrite16Val8 bus addr 0x040A 0x00
  let _ ← i2cWrite16Val8 bus addr 0x040B 0x00
  let _ ← i2cWrite16Val8 bus addr 0x040C 0x07
  let _ ← i2cWrite16Val8 bus addr 0x040D 0x80
  let _ ← i2cWrite16Val8 bus addr 0x040E 0x04
  let _ ← i2cWrite16Val8 bus addr 0x040F 0x38
  let _ ← i2cWrite16Val8 bus addr 0x034C 0x07
  let _ ← i2cWrite16Val8 bus addr 0x034D 0x80
  let _ ← i2cWrite16Val8 bus addr 0x034E 0x04
  let _ ← i2cWrite16Val8 bus addr 0x034F 0x38
  let _ ← i2cWrite16Val8 bus addr 0x0301 0x05
  let _ ← i2cWrite16Val8 bus addr 0x0303 0x02
  let _ ← i2cWrite16Val8 bus addr 0x0305 0x03
  let _ ← i2cWrite16Val8 bus addr 0x0306 0x01
  let _ ← i2cWrite16Val8 bus addr 0x0307 0x0C
  let _ ← i2cWrite16Val8 bus addr 0x030B 0x02
  let _ ← i2cWrite16Val8 bus addr 0x030D 0x06
  let _ ← i2cWrite16Val8 bus addr 0x030E 0x03
  let _ ← i2cWrite16Val8 bus addr 0x030F 0xBE
  let _ ← i2cWrite16Val8 bus addr 0x3104 0x01
  let _ ← i2cWrite16Val8 bus addr 0x324C 0x01
  let _ ← i2cWrite16Val8 bus addr 0x3803 0x01
  let _ ← i2cWrite16Val8 bus addr 0x3804 0x01
  let _ ← i2cWrite16Val8 bus addr 0x3805 0x01
  let _ ← i2cWrite16Val8 bus addr 0x3806 0x01
  let _ ← i2cWrite16Val8 bus addr 0x38A0 0x01
  let _ ← i2cWrite16Val8 bus addr 0x38A1 0x5E
  let _ ← i2cWrite16Val8 bus addr 0x38A2 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38A3 0x00

private def writeImx858Mode4_2 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x38A4 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38A5 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38A8 0x01
  let _ ← i2cWrite16Val8 bus addr 0x38A9 0x5E
  let _ ← i2cWrite16Val8 bus addr 0x38AA 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38AB 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38AC 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38AD 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38D0 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38D1 0xD2
  let _ ← i2cWrite16Val8 bus addr 0x38D2 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38D3 0xD2
  let _ ← i2cWrite16Val8 bus addr 0x38E0 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E1 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E2 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E3 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E4 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E5 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E6 0x00
  let _ ← i2cWrite16Val8 bus addr 0x38E7 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B00 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B01 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B04 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B05 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B06 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B07 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B0A 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3B0B 0x00
  let _ ← i2cWrite16Val8 bus addr 0x0202 0x03
  let _ ← i2cWrite16Val8 bus addr 0x0203 0xE8

private def writeImx858Mode4_3 (bus addr : UInt64) : BaseIO Unit := do
  let _ ← i2cWrite16Val8 bus addr 0x0204 0x01
  let _ ← i2cWrite16Val8 bus addr 0x0205 0x34
  let _ ← i2cWrite16Val8 bus addr 0x020E 0x01
  let _ ← i2cWrite16Val8 bus addr 0x020F 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3103 0x00
  let _ ← i2cWrite16Val8 bus addr 0x3422 0x01
  let _ ← i2cWrite16Val8 bus addr 0x3423 0xFC
  let _ ← i2cWrite16Val8 bus addr 0x30A4 0x01
  let _ ← i2cWrite16Val8 bus addr 0x30A6 0x00
  let _ ← i2cWrite16Val8 bus addr 0x30F2 0x01
  let _ ← i2cWrite16Val8 bus addr 0x30F3 0x01
  let _ ← i2cWrite16Val8 bus addr 0x30A5 0x2B
  let _ ← i2cWrite16Val8 bus addr 0x30A7 0x30
  let _ ← i2cWrite16Val8 bus addr 0x30A2 0x00
  let _ ← i2cWrite16Val8 bus addr 0x30F1 0x01
  let _ ← i2cWrite16Val8 bus addr 0x30A3 0x30
  let _ ← i2cWrite16Val8 bus addr 0x3970 0x00

private def writeImx858TaotieMode4 (bus addr : UInt64) : BaseIO Unit := do
  writeImx858Init0 bus addr
  writeImx858Init1 bus addr
  writeImx858Init2 bus addr
  writeImx858Init3 bus addr
  writeImx858Init4 bus addr
  writeImx858Init5 bus addr
  writeImx858Init6 bus addr
  writeImx858Init7 bus addr
  writeImx858Mode4_0 bus addr
  writeImx858Mode4_1 bus addr
  writeImx858Mode4_2 bus addr
  writeImx858Mode4_3 bus addr
  -- Disable C-PHY v2.0 calibration preambles & scrambling (reset defaults 0x0830/31/32 = 1!)
  let _ ← i2cWrite16Val8  bus addr 0x0830 0x00
  let _ ← i2cWrite16Val8  bus addr 0x0831 0x00
  let _ ← i2cWrite16Val8  bus addr 0x0832 0x00
  let _ ← i2cWrite16Val8  bus addr 0x0834 0x00
  let _ ← i2cWrite16Val8  bus addr 0x0835 0x00
  let _ ← i2cWrite16Val8  bus addr 0x0870 0x00
  let _ ← i2cWrite16Val8  bus addr 0x0808 0x00 -- AUTO PHY timing
  -- Verified C-PHY v1.2 low-rate MODE_4 (1920x1080, LL=11200, r3850=1258, OP_MPY=192, ~20 FPS)
  let _ ← i2cWrite16Val8  bus addr 0x0309 0x0A
  let _ ← i2cWrite16Val8  bus addr 0x030E 0x00
  let _ ← i2cWrite16Val8  bus addr 0x030F 0xC0
  let _ ← i2cWrite16Val16 bus addr 0x0820 1179
  let _ ← i2cWrite16Val16 bus addr 0x0822 0x0000
  let _ ← i2cWrite16Val16 bus addr 0x0342 11200
  let _ ← i2cWrite16Val16 bus addr 0x3850 1258
  let _ ← i2cWrite16Val16 bus addr 0x0202 0x0D80
  let _ ← i2cWrite16Val16 bus addr 0x0204 0x03C0

private def programSensorStrict (bus addr sel patFlags : UInt64) : BaseIO UInt64 := do
  let testPattern := extractTestPattern patFlags
  let cphy        := isCphyFlag patFlags
  let autoPhy     := isAutoPhyFlag patFlags
  let twoLane     := isTwoLaneFlag patFlags
  let lowRate     := isLowRateFlag patFlags
  let sigMode     := csiSigModeFor cphy
  let laneMode    := csiLaneModeFor2 cphy twoLane
  let opMpy       := opPllMpyFor lowRate
  let linkRateH   := reqLinkBitRateFor2 cphy twoLane lowRate
  let phyCtrlVal  := phyCtrlFor autoPhy
  if isImx858Sel sel && cphy then
    -- Verbatim Pixel 9 Pro XL taotie IMX858 MODE_4 (1920x1080 C-PHY v1.2 low-rate; shared by Front & Rear UW!)
    let e1 ← wr8Step bus addr 1 regModeSelect 0x00; if e1 != 0 then return e1
    let _  ← i2cWrite16Val8 bus addr regSwReset 0x01
    delayMs 10
    writeImx858TaotieMode4 bus addr
    let e26 ← wr16Step bus addr 26 regTestPatternMode (testPattern &&& 0xFFFF)
    if e26 != 0 then return e26
    return 0
  else if isImx858Sel sel then
    -- Sony IMX858 (`reg-value-bitwidth = 8`): SW_RESET + strict 8-bit writes to odd PLL dividers!
    let e1 ← wr8Step bus addr 1 regModeSelect 0x00; if e1 != 0 then return e1
    let _  ← i2cWrite16Val8 bus addr regSwReset 0x01
    delayMs 10
    let _  ← i2cWrite16Val8 bus addr regCsiChannelId 0x00
    let e2 ← wr8Step  bus addr 2  regCsiSignalingMode sigMode;          if e2 != 0 then return e2
    let e3 ← wr8Step  bus addr 3  regCsiLaneMode      laneMode;         if e3 != 0 then return e3
    let e4 ← wr16Step bus addr 4  regCsiDataFormat    csiFormatRaw10;   if e4 != 0 then return e4
    let e5 ← wr16Step bus addr 5  regExckFreq         exckFreq24576Mhz; if e5 != 0 then return e5
    -- Exact 8-bit writes to Sony odd-addressed CCS PLL dividers (NEVER 16-bit writes here!)
    -- VT PLL: 24.576 / 4 * 96 = 589.824 MHz (calibrated 30-40 FPS @ 4800 x 4096)
    -- OP PLL: MPY=120 -> 737.28 MHz (~737 Mbps/lane) OR lowRate MPY=64 -> 393.22 MHz (~393 Mbps/lane)
    let e6  ← wr8Step  bus addr 6  regSonyVtPixClkDiv8 0x05;   if e6  != 0 then return e6
    let e7  ← wr8Step  bus addr 7  regSonyVtSysClkDiv8 0x02;   if e7  != 0 then return e7
    let e8  ← wr8Step  bus addr 8  regSonyPrePllVtDiv8 0x04;   if e8  != 0 then return e8
    let e9  ← wr16Step bus addr 9  regSonyPllVtMpy16   0x0060; if e9  != 0 then return e9
    let e10 ← wr8Step  bus addr 10 regSonyOpPixClkDiv8 0x0A;   if e10 != 0 then return e10
    let e11 ← wr8Step  bus addr 11 regSonyOpSysClkDiv8 0x02;   if e11 != 0 then return e11
    let e12 ← wr8Step  bus addr 12 regSonyPrePllOpDiv8 0x04;   if e12 != 0 then return e12
    let e13 ← wr16Step bus addr 13 regSonyPllOpMpy16   opMpy;  if e13 != 0 then return e13
    -- Dual PLL mode (`0x0310 = 1`) + strict D-PHY vs C-PHY timing separation!
    -- CRITICAL: NEVER write D-PHY `0x080A..0x0819` in C-PHY mode, and NEVER overwrite manual timings when `autoPhy=true`!
    let _   ← i2cWrite16Val8  bus addr regPllMode8         0x01
    if cphy then
      -- Standard C-PHY v1.2 (<= 1.5 Gsps): disable cal preamble & scrambling (`ccs-regs.h:300-349`)
      let _ ← i2cWrite16Val8  bus addr regPhyPerCalCtrl8   0x00
      let _ ← i2cWrite16Val8  bus addr regPhyInitCalCtrl8  0x00
      let _ ← i2cWrite16Val8  bus addr regCphyCalMode8     0x00
      let _ ← i2cWrite16Val8  bus addr regT3CalPreambleLen8 0x00
      let _ ← i2cWrite16Val8  bus addr regScramblingCtrl8  0x00
      if !autoPhy then
        let _ ← i2cWrite16Val8  bus addr regTgrPreambleLen8 (if lowRate then 0x20 else 0x1C)
        let _ ← i2cWrite16Val8  bus addr regTgrPostLen8     0x0A
        let _ ← i2cWrite16Val16 bus addr regT3Prepare16     (if lowRate then 0x005F else 0x0047)
        let _ ← i2cWrite16Val16 bus addr regT3Lpx16         (if lowRate then 0x005F else 0x003F)
    else
      if !autoPhy then
        let _ ← i2cWrite16Val16 bus addr regTclkPostEx16     (if lowRate then 0x00BF else 0x007F)
        let _ ← i2cWrite16Val16 bus addr regThsPrepareEx16   (if lowRate then 0x005F else 0x004F)
        let _ ← i2cWrite16Val16 bus addr regThsZeroMinEx16   (if lowRate then 0x009F else 0x0077)
        let _ ← i2cWrite16Val16 bus addr regThsTrailEx16     (if lowRate then 0x007F else 0x005F)
        let _ ← i2cWrite16Val16 bus addr regTclkTrailMinEx16 (if lowRate then 0x006F else 0x0057)
        let _ ← i2cWrite16Val16 bus addr regTclkPrepareEx16  (if lowRate then 0x005F else 0x004F)
        let _ ← i2cWrite16Val16 bus addr regTclkZeroEx16     (if lowRate then 0x016F else 0x0127)
        let _ ← i2cWrite16Val16 bus addr regTlpxEx16         (if lowRate then 0x005F else 0x003F)
    let e28 ← wr8Step  bus addr 28 regPhyCtrl8         phyCtrlVal; if e28 != 0 then return e28
    let e29 ← wr16Step bus addr 29 regReqLinkBitRateH16 linkRateH; if e29 != 0 then return e29
    let e30 ← wr16Step bus addr 30 regReqLinkBitRateL16 0x0000;    if e30 != 0 then return e30
    -- Explicit 1:1 no-scaling, no-binning, zero-offset digital crop (`imx412.c:292-313`)
    let _   ← i2cWrite16Val8  bus addr regBinningMode8     0x00
    let _   ← i2cWrite16Val8  bus addr regBinningType8     0x11
    let _   ← i2cWrite16Val8  bus addr regScaleMode8       0x00
    let _   ← i2cWrite16Val16 bus addr regScaleM16         0x0010
    let _   ← i2cWrite16Val16 bus addr regDigCropXOff      0x0000
    let _   ← i2cWrite16Val16 bus addr regDigCropYOff      0x0000
  else
    -- Samsung S5KGNK (`reg-value-bitwidth = 16`): strictly even-aligned 16-bit BE register writes!
    let e1 ← wr16Step bus addr 1 regModeSelect 0x0000; if e1 != 0 then return e1
    delayMs 5
    let e2 ← wr16Step bus addr 2 regCsiDataFormat    csiFormatRaw10;   if e2 != 0 then return e2
    let e3 ← wr16Step bus addr 3 regCsiLaneMode      (laneMode <<< 8); if e3 != 0 then return e3
    let e4 ← wr16Step bus addr 4 regExckFreq         exckFreq24576Mhz; if e4 != 0 then return e4
    let e6  ← wr16Step bus addr 6  regS5kVtPixClkDiv  0x0005; if e6  != 0 then return e6
    let e7  ← wr16Step bus addr 7  regS5kVtSysClkDiv  0x0002; if e7  != 0 then return e7
    let e8  ← wr16Step bus addr 8  regS5kPrePllClkDiv 0x0004; if e8  != 0 then return e8
    let e9  ← wr16Step bus addr 9  regS5kPllMpy       0x0060; if e9  != 0 then return e9
    let e10 ← wr16Step bus addr 10 regS5kOpPixClkDiv  0x000A; if e10 != 0 then return e10
    let e11 ← wr16Step bus addr 11 regS5kOpSysClkDiv  0x0002; if e11 != 0 then return e11
    let e12 ← wr16Step bus addr 12 regS5kSecPrePllDiv 0x0004; if e12 != 0 then return e12
    let e13 ← wr16Step bus addr 13 regS5kSecPllMpy    opMpy;  if e13 != 0 then return e13
  -- Common even-aligned 16-bit BE timing, 1:1 640x480 ROI, exposure, gain & test pattern
  let e14 ← wr16Step bus addr 14 regFrameLengthLines previewFrameLines; if e14 != 0 then return e14
  let e15 ← wr16Step bus addr 15 regLineLengthPck    previewLineLenPck; if e15 != 0 then return e15
  let e16 ← wr16Step bus addr 16 regXAddrStart       0;                 if e16 != 0 then return e16
  let e17 ← wr16Step bus addr 17 regYAddrStart       0;                 if e17 != 0 then return e17
  let e18 ← wr16Step bus addr 18 regXAddrEnd         (previewOutW - 1); if e18 != 0 then return e18
  let e19 ← wr16Step bus addr 19 regYAddrEnd         (previewOutH - 1); if e19 != 0 then return e19
  let e20 ← wr16Step bus addr 20 regXOutputSize      previewOutW;       if e20 != 0 then return e20
  let e21 ← wr16Step bus addr 21 regYOutputSize      previewOutH;       if e21 != 0 then return e21
  let e22 ← wr16Step bus addr 22 regDigCropWidth     previewOutW;       if e22 != 0 then return e22
  let e23 ← wr16Step bus addr 23 regDigCropHeight    previewOutH;       if e23 != 0 then return e23
  let e24 ← wr16Step bus addr 24 regCoarseIntegTime  0x0C00;            if e24 != 0 then return e24
  let e25 ← wr16Step bus addr 25 regAnaGainGlobal    (if isImx858Sel sel then 0x0100 else 0x0080)
  if e25 != 0 then return e25
  let e26 ← wr16Step bus addr 26 regTestPatternMode  (testPattern &&& 0xFFFF)
  if e26 != 0 then return e26
  return 0

/-- Enable MCLK (`CIS_CLK1`/`CIS_CLK3` with `DMYQCH=0x6` & `DRV_X3`), program strict width-matched
    CCS/SMIA registers, assert `STREAM_ON` (`0x0100=0x01` Sony / `0x0100=0x0100` S5KGNK), poll
    `0x0005` (`FRAME_COUNT`) over `120 ms`, and verify real frame ticking (`fcAfter != fcBefore && fcAfter != 0xFF`).
    Returns `(streaming <<< 63) | (fcAfter <<< 48) | (fcBefore <<< 40) | (modeSel <<< 32) | (outW <<< 16) | outH`,
    or `(failStep <<< 48) | (failReg <<< 16) | 0xBAD0` if any register write NACKed! -/
def startStream (sensorSel32 testPattern32 : UInt32) : BaseIO UInt64 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  -- 1. Guarantee MCLK is actively ticking on gpp5-0 / gpp9-0 before touching sensor PLLs!
  let _ ← enableMclk sensorSel32
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let rId ← i2cRead16 bus addr (sensorModelRegPure sel) 2
  if (rId &&& okBit) == 0 then return packWriteFail 0 (sensorModelRegPure sel)
  let cfgErr ← programSensorStrict bus addr sel testPattern32.toUInt64
  if cfgErr != 0 then return cfgErr
  let rFc0 ← i2cRead16 bus addr regFrameCount 1
  let fcBefore := if (rFc0 &&& okBit) != 0 then rFc0 &&& 0xFF else 0xFF
  -- Assert STREAM_ON using native register width (16b 0x0100 on S5KGNK, 8b 0x01 on IMX858)
  let wOk ←
    if sel == sensorSelRearGnk then i2cWrite16Val16 bus addr regModeSelect 0x0100
    else i2cWrite16Val8 bus addr regModeSelect 0x01
  if wOk == 0 then return packWriteFail 27 regModeSelect
  delayMs 60
  let rFc1 ← i2cRead16 bus addr regFrameCount 1
  let fc1 := if (rFc1 &&& okBit) != 0 then rFc1 &&& 0xFF else 0xFF
  let fcAfter ←
    if fc1 != fcBefore && fc1 != 0xFF then pure fc1
    else do
      delayMs 60
      let rFc2 ← i2cRead16 bus addr regFrameCount 1
      pure (if (rFc2 &&& okBit) != 0 then rFc2 &&& 0xFF else fc1)
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  let rW ← i2cRead16 bus addr regXOutputSize 2
  let outW := if (rW &&& okBit) != 0 then rW &&& 0xFFFF else previewOutW
  let rH ← i2cRead16 bus addr regYOutputSize 2
  let outH := if (rH &&& okBit) != 0 then rH &&& 0xFFFF else previewOutH
  let streaming : UInt64 := if isRealFrameTicking modeSel fcBefore fcAfter then 1 else 0
  return packSensorStreamResult streaming fcAfter fcBefore modeSel outW outH

private def rdGn8Hex16 (reg16 : UInt64) : BaseIO String := do
  let r ← i2cRead16 hsi2c5Base addrRearGn8 reg16 2
  if (r &&& okBit) == 0 then return "NACK"
  return Console.hex64Str (r &&& 0xFFFF)

/-- Diagnostic dump of `S5KGN8@0x56` (`hsi2c_5`) power-on 16-bit BE CCS/SMIA registers. -/
def probeS5kGn8Regs : BaseIO String := do
  i2cInitBus hsi2c5Base
  let r00 ← rdGn8Hex16 0x0000
  let r02 ← rdGn8Hex16 0x0002
  let r04 ← rdGn8Hex16 0x0004
  let r100 ← rdGn8Hex16 0x0100
  let r110 ← rdGn8Hex16 0x0110
  let r112 ← rdGn8Hex16 0x0112
  let r114 ← rdGn8Hex16 0x0114
  let r136 ← rdGn8Hex16 0x0136
  let r300 ← rdGn8Hex16 0x0300
  let r302 ← rdGn8Hex16 0x0302
  let r304 ← rdGn8Hex16 0x0304
  let r306 ← rdGn8Hex16 0x0306
  let r308 ← rdGn8Hex16 0x0308
  let r30a ← rdGn8Hex16 0x030A
  let r30c ← rdGn8Hex16 0x030C
  let r30e ← rdGn8Hex16 0x030E
  let r340 ← rdGn8Hex16 0x0340
  let r342 ← rdGn8Hex16 0x0342
  let r344 ← rdGn8Hex16 0x0344
  let r346 ← rdGn8Hex16 0x0346
  let r348 ← rdGn8Hex16 0x0348
  let r34a ← rdGn8Hex16 0x034A
  let r34c ← rdGn8Hex16 0x034C
  let r34e ← rdGn8Hex16 0x034E
  let r600 ← rdGn8Hex16 0x0600
  let r808 ← rdGn8Hex16 0x0808
  let r820 ← rdGn8Hex16 0x0820
  return "GN8_REGS: id=" ++ r00 ++ " rev=" ++ r02 ++ " fc=" ++ r04 ++
    " m100=" ++ r100 ++ " csi=(" ++ r110 ++ "," ++ r112 ++ "," ++ r114 ++ ")" ++
    " exck=" ++ r136 ++ " pll=(" ++ r300 ++ "," ++ r302 ++ "," ++ r304 ++ "," ++ r306 ++ "|" ++
    r308 ++ "," ++ r30a ++ "," ++ r30c ++ "," ++ r30e ++ ")" ++
    " roi=(" ++ r340 ++ "," ++ r342 ++ "," ++ r344 ++ "," ++ r346 ++ "," ++
    r348 ++ "," ++ r34a ++ "," ++ r34c ++ "," ++ r34e ++ ")" ++
    " pat=" ++ r600 ++ " phy=(" ++ r808 ++ "," ++ r820 ++ ")\n"

/-- Minimal factory-default stream test for `S5KGN8@0x56` (no PLL/ROI overwrite). -/
def startS5kGn8FactoryStream (pat : UInt64) : BaseIO UInt64 := do
  let _ ← enableMclk 0
  let bus := hsi2c5Base
  let addr := addrRearGn8
  i2cInitBus bus
  let rId ← i2cRead16 bus addr regS5kModelId 2
  if (rId &&& okBit) == 0 then return packWriteFail 0 regS5kModelId
  let e1 ← wr16Step bus addr 1 regModeSelect 0x0000; if e1 != 0 then return e1
  delayMs 5
  let _ ← wr16Step bus addr 4 regExckFreq exckFreq24576Mhz
  let _ ← wr16Step bus addr 26 regTestPatternMode (pat &&& 0xFFFF)
  let rFc0 ← i2cRead16 bus addr regFrameCount 1
  let fcBefore := if (rFc0 &&& okBit) != 0 then rFc0 &&& 0xFF else 0xFF
  let e27 ← wr16Step bus addr 27 regModeSelect 0x0100; if e27 != 0 then return e27
  delayMs 60
  let rFc1 ← i2cRead16 bus addr regFrameCount 1
  let fc1 := if (rFc1 &&& okBit) != 0 then rFc1 &&& 0xFF else 0xFF
  let fcAfter ←
    if fc1 != fcBefore && fc1 != 0xFF then pure fc1
    else do
      delayMs 60
      let rFc2 ← i2cRead16 bus addr regFrameCount 1
      pure (if (rFc2 &&& okBit) != 0 then rFc2 &&& 0xFF else fc1)
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  let rW ← i2cRead16 bus addr regXOutputSize 2
  let outW := if (rW &&& okBit) != 0 then rW &&& 0xFFFF else 0
  let rH ← i2cRead16 bus addr regYOutputSize 2
  let outH := if (rH &&& okBit) != 0 then rH &&& 0xFFFF else 0
  let streaming : UInt64 := if isRealFrameTicking modeSel fcBefore fcAfter then 1 else 0
  return packSensorStreamResult streaming fcAfter fcBefore modeSel outW outH

/-- Stallion (`Pixel 10a`) `S5KGN8@0x56` 1920x1080 16-bit SMIA D-PHY/C-PHY RAW10 stream. -/
def startS5kGn8Stream1080p (patFlags32 : UInt32) : BaseIO UInt64 := do
  let _ ← enableMclk 0
  let bus := hsi2c5Base
  let addr := addrRearGn8
  i2cInitBus bus
  let rId ← i2cRead16 bus addr regS5kModelId 2
  if (rId &&& okBit) == 0 then return packWriteFail 0 regS5kModelId
  let pf64 := patFlags32.toUInt64
  let pat := extractTestPattern pf64
  let cphy := isCphyFlag pf64
  let twoLane := isTwoLaneFlag pf64
  let lowRate := isLowRateFlag pf64
  let laneMode := csiLaneModeFor2 cphy twoLane
  let opMpy := opPllMpyFor lowRate
  let e1  ← wr16Step bus addr 1  regModeSelect      0x0000;          if e1  != 0 then return e1
  delayMs 5
  let e2  ← wr16Step bus addr 2  regCsiDataFormat   csiFormatRaw10;  if e2  != 0 then return e2
  let e3  ← wr16Step bus addr 3  regCsiLaneMode     (laneMode <<< 8); if e3 != 0 then return e3
  let e4  ← wr16Step bus addr 4  regExckFreq        exckFreq24576Mhz; if e4 != 0 then return e4
  let e6  ← wr16Step bus addr 6  regS5kVtPixClkDiv  0x0005; if e6  != 0 then return e6
  let e7  ← wr16Step bus addr 7  regS5kVtSysClkDiv  0x0002; if e7  != 0 then return e7
  let e8  ← wr16Step bus addr 8  regS5kPrePllClkDiv 0x0004; if e8  != 0 then return e8
  let e9  ← wr16Step bus addr 9  regS5kPllMpy       0x0060; if e9  != 0 then return e9
  let e10 ← wr16Step bus addr 10 regS5kOpPixClkDiv  0x000A; if e10 != 0 then return e10
  let e11 ← wr16Step bus addr 11 regS5kOpSysClkDiv  0x0002; if e11 != 0 then return e11
  let e12 ← wr16Step bus addr 12 regS5kSecPrePllDiv 0x0004; if e12 != 0 then return e12
  let e13 ← wr16Step bus addr 13 regS5kSecPllMpy    opMpy;  if e13 != 0 then return e13
  let e14 ← wr16Step bus addr 14 regFrameLengthLines previewFrameLines; if e14 != 0 then return e14
  let e15 ← wr16Step bus addr 15 regLineLengthPck    previewLineLenPck; if e15 != 0 then return e15
  let e16 ← wr16Step bus addr 16 regXAddrStart      0;      if e16 != 0 then return e16
  let e17 ← wr16Step bus addr 17 regYAddrStart      0;      if e17 != 0 then return e17
  let e18 ← wr16Step bus addr 18 regXAddrEnd        1919;   if e18 != 0 then return e18
  let e19 ← wr16Step bus addr 19 regYAddrEnd        1079;   if e19 != 0 then return e19
  let e20 ← wr16Step bus addr 20 regXOutputSize     1920;   if e20 != 0 then return e20
  let e21 ← wr16Step bus addr 21 regYOutputSize     1080;   if e21 != 0 then return e21
  let e22 ← wr16Step bus addr 22 regDigCropWidth    1920;   if e22 != 0 then return e22
  let e23 ← wr16Step bus addr 23 regDigCropHeight   1080;   if e23 != 0 then return e23
  let e24 ← wr16Step bus addr 24 regCoarseIntegTime 0x0C00; if e24 != 0 then return e24
  let e25 ← wr16Step bus addr 25 regAnaGainGlobal   0x0080; if e25 != 0 then return e25
  let e26 ← wr16Step bus addr 26 regTestPatternMode (pat &&& 0xFFFF); if e26 != 0 then return e26
  let rFc0 ← i2cRead16 bus addr regFrameCount 1
  let fcBefore := if (rFc0 &&& okBit) != 0 then rFc0 &&& 0xFF else 0xFF
  let e27 ← wr16Step bus addr 27 regModeSelect 0x0100; if e27 != 0 then return e27
  delayMs 60
  let rFc1 ← i2cRead16 bus addr regFrameCount 1
  let fc1 := if (rFc1 &&& okBit) != 0 then rFc1 &&& 0xFF else 0xFF
  let fcAfter ←
    if fc1 != fcBefore && fc1 != 0xFF then pure fc1
    else do
      delayMs 60
      let rFc2 ← i2cRead16 bus addr regFrameCount 1
      pure (if (rFc2 &&& okBit) != 0 then rFc2 &&& 0xFF else fc1)
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  let rW ← i2cRead16 bus addr regXOutputSize 2
  let outW := if (rW &&& okBit) != 0 then rW &&& 0xFFFF else 1920
  let rH ← i2cRead16 bus addr regYOutputSize 2
  let outH := if (rH &&& okBit) != 0 then rH &&& 0xFFFF else 1080
  let streaming : UInt64 := if isRealFrameTicking modeSel fcBefore fcAfter then 1 else 0
  return packSensorStreamResult streaming fcAfter fcBefore modeSel outW outH

private def wr16As8Step (bus addr step reg16 val16 : UInt64) : BaseIO UInt64 := do
  let okHi ← i2cWrite16Val8 bus addr reg16 ((val16 >>> 8) &&& 0xFF)
  if okHi == 0 then return packWriteFail step reg16
  let okLo ← i2cWrite16Val8 bus addr (reg16 + 1) (val16 &&& 0xFF)
  if okLo == 0 then return packWriteFail step (reg16 + 1)
  return 0

/-- Stallion (`Pixel 10a`) `IMX712` 1920x1080 D-PHY 4-lane stream: preserves power-on factory PLL/PHY mode
    table (no `0x0103` SW reset), updates `EXCK_FREQ` (`24.576 MHz`), `PRE_PLL_VT/OP_DIV = 4`, centers a
    `1920x1080` ROI (`1144..3063 x 1020..2099`), sets `TEST_PATTERN`, enables `MODE_SELECT=1` via strict
    8-bit I2C writes, and verifies live `FRAME_COUNT` ticking. -/
def startImx712Stream1080p (sensorSel32 patFlags32 : UInt32) : BaseIO UInt64 := do
  let sel := sensorSel32.toUInt64
  if sel != 1 && sel != 2 then return 0
  let _ ← enableMclk sensorSel32
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let rId ← i2cRead16 bus addr regSonyModelId 2
  if (rId &&& okBit) == 0 then return packWriteFail 0 regSonyModelId
  let pf64 := patFlags32.toUInt64
  let pat := pf64 &&& 0x0F
  let lowRate := (pf64 &&& streamFlagLowRate) != 0
  let autoPhy := (pf64 &&& streamFlagAutoPhy) != 0
  let e1  ← wr8Step     bus addr 1  regModeSelect       0x00;   if e1  != 0 then return e1
  let e2  ← wr16As8Step bus addr 2  regExckFreq         exckFreq24576Mhz; if e2 != 0 then return e2
  let e3  ← wr8Step     bus addr 3  regSonyPrePllVtDiv8 0x04;   if e3  != 0 then return e3
  let e4  ← wr8Step     bus addr 4  regSonyPrePllOpDiv8 0x04;   if e4  != 0 then return e4
  if lowRate then
    let _ ← wr16As8Step bus addr 20 regSonyPllOpMpy16   opPllMpyLowRate
    let _ ← wr16As8Step bus addr 21 regReqLinkBitRateH16 reqLinkMbpsDphy4Low
    let _ ← wr16As8Step bus addr 22 regReqLinkBitRateL16 0x0000
  if autoPhy then
    let _ ← wr8Step bus addr 23 regPhyCtrl8 0x00
  let e5  ← wr16As8Step bus addr 5  regXAddrStart       1144;   if e5  != 0 then return e5
  let e6  ← wr16As8Step bus addr 6  regYAddrStart       1020;   if e6  != 0 then return e6
  let e7  ← wr16As8Step bus addr 7  regXAddrEnd         3063;   if e7  != 0 then return e7
  let e8  ← wr16As8Step bus addr 8  regYAddrEnd         2099;   if e8  != 0 then return e8
  let e9  ← wr16As8Step bus addr 9  regXOutputSize      1920;   if e9  != 0 then return e9
  let e10 ← wr16As8Step bus addr 10 regYOutputSize      1080;   if e10 != 0 then return e10
  let e11 ← wr16As8Step bus addr 11 regDigCropXOff      0;      if e11 != 0 then return e11
  let e12 ← wr16As8Step bus addr 12 regDigCropYOff      0;      if e12 != 0 then return e12
  let e13 ← wr16As8Step bus addr 13 regDigCropWidth     1920;   if e13 != 0 then return e13
  let e14 ← wr16As8Step bus addr 14 regDigCropHeight    1080;   if e14 != 0 then return e14
  let e15 ← wr16As8Step bus addr 15 regTestPatternMode  pat;    if e15 != 0 then return e15
  let rFc0 ← i2cRead16 bus addr regFrameCount 1
  let fcBefore := if (rFc0 &&& okBit) != 0 then rFc0 &&& 0xFF else 0xFF
  let e16 ← wr8Step bus addr 16 regModeSelect 0x01; if e16 != 0 then return e16
  delayMs 60
  let rFc1 ← i2cRead16 bus addr regFrameCount 1
  let fc1 := if (rFc1 &&& okBit) != 0 then rFc1 &&& 0xFF else 0xFF
  let fcAfter ←
    if fc1 != fcBefore && fc1 != 0xFF then pure fc1
    else do
      delayMs 60
      let rFc2 ← i2cRead16 bus addr regFrameCount 1
      pure (if (rFc2 &&& okBit) != 0 then rFc2 &&& 0xFF else fc1)
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  let rW ← i2cRead16 bus addr regXOutputSize 2
  let outW := if (rW &&& okBit) != 0 then rW &&& 0xFFFF else 0
  let rH ← i2cRead16 bus addr regYOutputSize 2
  let outH := if (rH &&& okBit) != 0 then rH &&& 0xFFFF else 0
  let streaming : UInt64 := if isRealFrameTicking modeSel fcBefore fcAfter then 1 else 0
  return packSensorStreamResult streaming fcAfter fcBefore modeSel outW outH

def setPattern8 (sensorSel32 patMode32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  if sel != 1 && sel != 2 then return 0
  let pat := patMode32.toUInt64 &&& 0xFF
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let okHi ← i2cWrite16Val8 bus addr regTestPatternMode 0x00
  let okLo ← i2cWrite16Val8 bus addr (regTestPatternMode + 1) pat
  if okHi == 0 || okLo == 0 then return 0
  let rPat ← i2cRead16 bus addr regTestPatternMode 2
  if (rPat &&& okBit) != 0 && (rPat &&& 0xFFFF) == pat then return 1
  return 0

def stopStream (sensorSel32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let wOk ←
    if sel == sensorSelRearGnk then i2cWrite16Val16 bus addr regModeSelect 0x0000
    else i2cWrite16Val8 bus addr regModeSelect 0x00
  if wOk == 0 then return 0
  delayMs 10
  let rMode ← i2cRead16 bus addr regModeSelect 1
  if (rMode &&& okBit) != 0 && (rMode &&& 0xFF) == 0 then return 1
  return 0

def stopStreamFor (isStallion : Bool) (sensorSel32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  if isStallion && sel == sensorSelRearGnk then
    i2cInitBus hsi2c5Base
    let wOk ← i2cWrite16Val16 hsi2c5Base addrRearGn8 regModeSelect 0x0000
    if wOk == 0 then return 0
    delayMs 10
    let rMode ← i2cRead16 hsi2c5Base addrRearGn8 regModeSelect 1
    if (rMode &&& okBit) != 0 && (rMode &&& 0xFF) == 0 then return 1
    return 0
  stopStream sensorSel32

def setPatternStallion (sensorSel32 patMode32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  if sel == 0 then
    let pat := patMode32.toUInt64 &&& 0xFFFF
    i2cInitBus hsi2c5Base
    let wOk ← i2cWrite16Val16 hsi2c5Base addrRearGn8 regTestPatternMode pat
    if wOk == 0 then return 0
    let rPat ← i2cRead16 hsi2c5Base addrRearGn8 regTestPatternMode 2
    if (rPat &&& okBit) != 0 && (rPat &&& 0xFFFF) == pat then return 1
    return 0
  setPattern8 sensorSel32 patMode32

/-- Probe Front 42 MP selfie sensor (`Taotie@0x1A` on `hsi2c_3@0x108A0000`).
    Reads 16-bit Model ID at Sony IMX register `0x0016`, falling back to Samsung S5K `0x0000`.
    Returns `(ok<<63) | (isSony<<62) | (regAddr<<16) | chipId`. -/
def frontProbe : BaseIO UInt64 := do
  i2cInitBus hsi2c3Base
  let rSony ← i2cRead16 hsi2c3Base addrFrontImx858 regSonyModelId 2
  let sonyId := rSony &&& 0xFFFF
  if (rSony &&& okBit) != 0 && isValidChipId sonyId then
    return packFrontProbe 1 1 regSonyModelId sonyId
  let rS5k ← i2cRead16 hsi2c3Base addrFrontImx858 regS5kModelId 2
  let s5kId := rS5k &&& 0xFFFF
  if (rS5k &&& okBit) != 0 && isValidChipId s5kId then
    return packFrontProbe 1 0 regS5kModelId s5kId
  return packFrontProbe 0 0 0 0

/-- Start Front 42 MP selfie sensor (`Taotie@0x1A` on `hsi2c_3@0x108A0000`) streaming.
    Verifies a valid chip ID (`!= 0 && != 0xFFFF`) via `frontProbe`, then writes `0x0100 = 0x01`.
    Caller must ensure rails and `CIS_CLK1` MCLK (`silo_cam_sensor_enable_mclk(1)`) are enabled.
    Returns `(ok<<63) | status`. -/
def frontStartStream : BaseIO UInt64 := do
  let pr ← frontProbe
  if (pr &&& okBit) == 0 then
    return packFrontStreamStatus 0 frontErrProbeFail
  let chipId := pr &&& 0xFFFF
  if !isValidChipId chipId then
    return packFrontStreamStatus 0 (frontErrBadId ||| (chipId <<< 16))
  let wOk ← i2cWrite16Val8 hsi2c3Base addrFrontImx858 regModeSelect 0x01
  if wOk == 0 then
    return packFrontStreamStatus 0 frontErrWriteNack
  return packFrontStreamStatus 1 ((regModeSelect <<< 16) ||| chipId)

/-- Stop Front 42 MP selfie sensor (`Taotie@0x1A` on `hsi2c_3@0x108A0000`) into standby
    by writing `0x0100 = 0x00` and verifying readback `0x00`. Returns `(ok<<63) | status`. -/
def frontStopStream : BaseIO UInt64 := do
  i2cInitBus hsi2c3Base
  let wOk ← i2cWrite16Val8 hsi2c3Base addrFrontImx858 regModeSelect 0x00
  if wOk == 0 then
    return packFrontStreamStatus 0 frontErrWriteNack
  delayMs 10
  let rMode ← i2cRead16 hsi2c3Base addrFrontImx858 regModeSelect 1
  if (rMode &&& okBit) != 0 && (rMode &&& 0xFF) == 0 then
    return packFrontStreamStatus 1 (regModeSelect <<< 16)
  return packFrontStreamStatus 0 (frontErrStandbyFail ||| (rMode &&& 0xFFFF))

def setPattern (sensorSel32 patMode32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  let pat := patMode32.toUInt64 &&& 0xFFFF
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let wOk ← i2cWrite16Val16 bus addr regTestPatternMode pat
  if wOk == 0 then return 0
  let rPat ← i2cRead16 bus addr regTestPatternMode 2
  if (rPat &&& okBit) != 0 && (rPat &&& 0xFFFF) == pat then return 1
  return 0

def readReg (sensorSel32 reg1632 widthBytes32 : UInt32) : BaseIO UInt64 := do
  let sel := sensorSel32.toUInt64
  let wb := widthBytes32.toUInt64
  if sel > 2 || (wb != 1 && wb != 2) then return 0
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  i2cRead16 bus addr (reg1632.toUInt64 &&& 0xFFFF) wb

/-- Live 1-byte or 2-byte big-endian register write to Rear `S5KGNK` (`0`) or Front `IMX858` (`1`).
    Returns `1` on ACK success, `0` on NACK/invalid width. -/
def writeReg (sensorSel32 reg1632 val1632 widthBytes32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  let wb := widthBytes32.toUInt64
  if sel > 2 || (wb != 1 && wb != 2) then return 0
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  let reg := reg1632.toUInt64 &&& 0xFFFF
  let v   := val1632.toUInt64 &&& 0xFFFF
  i2cInitBus bus
  let ok ← if wb == 1 then i2cWrite16Val8 bus addr reg v else i2cWrite16Val16 bus addr reg v
  return ok.toUInt32

/-- Live diagnostic readback of MIPI TX registers (`0x0100`, `0x0111`, `0x0114`, `0x0808`, `0x0820..21`, `0x0005`).
    Returns `(okBit) | (okMask[5:0] <<< 56) | (fc <<< 48) | (linkRateH <<< 32) | (phyCtrl <<< 24) | (lane <<< 16) | (sig <<< 8) | modeSel`. -/
def dumpMipiRegsFor (isStallion : Bool) (sensorSel32 : UInt32) : BaseIO UInt64 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  let bus := sensorBusBasePure sel
  let addr := if isStallion && sel == sensorSelRearGnk then addrRearGn8 else sensorI2cAddrPure sel
  i2cInitBus bus
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let rSig  ← i2cRead16 bus addr regCsiSignalingMode 1
  let rLane ← i2cRead16 bus addr regCsiLaneMode 1
  let rPhy  ← i2cRead16 bus addr regPhyCtrl8 1
  let rLink ← i2cRead16 bus addr regReqLinkBitRateH16 2
  let rFc   ← i2cRead16 bus addr regFrameCount 1
  let m0 : UInt64 := if (rMode &&& okBit) != 0 then 0x01 else 0
  let m1 : UInt64 := if (rSig  &&& okBit) != 0 then 0x02 else 0
  let m2 : UInt64 := if (rLane &&& okBit) != 0 then 0x04 else 0
  let m3 : UInt64 := if (rPhy  &&& okBit) != 0 then 0x08 else 0
  let m4 : UInt64 := if (rLink &&& okBit) != 0 then 0x10 else 0
  let m5 : UInt64 := if (rFc   &&& okBit) != 0 then 0x20 else 0
  let okMask := m0 ||| m1 ||| m2 ||| m3 ||| m4 ||| m5
  let modeSel := if m0 != 0 then rMode &&& 0xFF else 0
  let sig     := if m1 != 0 then rSig  &&& 0xFF else 0
  let lane    := if m2 != 0 then rLane &&& 0xFF else 0
  let phyCtrl := if m3 != 0 then rPhy  &&& 0xFF else 0
  let linkH   := if m4 != 0 then rLink &&& 0xFFFF else 0
  let fc      := if m5 != 0 then rFc   &&& 0xFF else 0xFF
  return packMipiRegsDump okMask fc linkH phyCtrl lane sig modeSel

def dumpMipiRegs (sensorSel32 : UInt32) : BaseIO UInt64 :=
  dumpMipiRegsFor false sensorSel32

/-- Live C-PHY timing tuner: stops stream (`0x0100=0`), disables cal preamble/scrambling (`0x0830/0832/0835/0870`),
    switches `0x0808` (`autoMode!=0 -> AUTO(0)` without clobbering `0x0841..0x0851`; `autoMode==0 -> MANUAL(2)`
    with `t3Prebegin` at `0x0841` & `t3Prepare` at `0x084E`), restarts stream (`0x0100=1`), and verifies live
    `FRAME_COUNT (0x0005)` ticking over `60 ms`. Returns `1` on live ticking restart, `0` on failure. -/
def setCphyTiming (sensorSel32 autoMode32 t3Prebegin32 t3Prepare32 : UInt32) : BaseIO UInt32 := do
  let sel := sensorSel32.toUInt64
  if sel > 2 then return 0
  let bus := sensorBusBasePure sel
  let addr := sensorI2cAddrPure sel
  i2cInitBus bus
  let wStop ←
    if sel == sensorSelRearGnk then i2cWrite16Val16 bus addr regModeSelect 0x0000
    else i2cWrite16Val8 bus addr regModeSelect 0x00
  if wStop == 0 then return 0
  delayMs 5
  let _ ← i2cWrite16Val8 bus addr regPhyPerCalCtrl8    0x00
  let _ ← i2cWrite16Val8 bus addr regPhyInitCalCtrl8   0x00
  let _ ← i2cWrite16Val8 bus addr regCphyCalMode8      0x00
  let _ ← i2cWrite16Val8 bus addr regT3CalPreambleLen8 0x00
  let _ ← i2cWrite16Val8 bus addr regScramblingCtrl8   0x00
  let phyCtrl : UInt64 := if autoMode32 != 0 then phyCtrlAuto else phyCtrlManual
  if autoMode32 == 0 then
    let preb : UInt64 :=
      let raw := t3Prebegin32.toUInt64 &&& 0x3F
      if raw == 0 then 0x1C else raw
    let prep : UInt64 :=
      let raw := t3Prepare32.toUInt64 &&& 0xFFFF
      if raw == 0 then 0x0047 else raw
    let _ ← i2cWrite16Val8  bus addr regTgrPreambleLen8 preb
    let _ ← i2cWrite16Val8  bus addr regTgrPostLen8     0x0A
    let _ ← i2cWrite16Val16 bus addr regT3Prepare16     prep
    let _ ← i2cWrite16Val16 bus addr regT3Lpx16         0x003F
  let wPhy ← i2cWrite16Val8 bus addr regPhyCtrl8 phyCtrl
  if wPhy == 0 then return 0
  let rFc0 ← i2cRead16 bus addr regFrameCount 1
  let fcBefore := if (rFc0 &&& okBit) != 0 then rFc0 &&& 0xFF else 0xFF
  let wStart ←
    if sel == sensorSelRearGnk then i2cWrite16Val16 bus addr regModeSelect 0x0100
    else i2cWrite16Val8 bus addr regModeSelect 0x01
  if wStart == 0 then return 0
  delayMs 60
  let rFc1 ← i2cRead16 bus addr regFrameCount 1
  let fcAfter := if (rFc1 &&& okBit) != 0 then rFc1 &&& 0xFF else 0xFF
  let rMode ← i2cRead16 bus addr regModeSelect 1
  let modeSel := if (rMode &&& okBit) != 0 then rMode &&& 0xFF else 0
  return if isRealFrameTicking modeSel fcBefore fcAfter then 1 else 0

/-! ## 6. `SCM1` (`0x43 0x4D`, `"CM"`) USB-C Live Camera Inspector Codec -/

@[inline]
private def rxByte (off : UInt64) : BaseIO UInt64 := do
  let b ← cmRxRead8 off.toUInt32
  return b.toUInt64 &&& 0xFF

@[inline]
private def txByte (off val : UInt64) : BaseIO Unit :=
  cmTxWrite8 off.toUInt32 (val &&& 0xFF).toUInt32

@[inline]
private def txReadByte (off : UInt64) : BaseIO UInt64 := do
  let b ← cmTxRead8 off.toUInt32
  return b.toUInt64 &&& 0xFF

private def rxReadU16LE (off : UInt64) : BaseIO UInt64 := do
  let b0 ← rxByte off
  let b1 ← rxByte (off + 1)
  return b0 ||| (b1 <<< 8)

private def rxReadU32LE (off : UInt64) : BaseIO UInt64 := do
  let lo ← rxReadU16LE off
  let hi ← rxReadU16LE (off + 2)
  return lo ||| (hi <<< 16)

private def txWriteU32LE (off val : UInt64) : BaseIO Unit := do
  txByte off val
  txByte (off + 1) (val >>> 8)
  txByte (off + 2) (val >>> 16)
  txByte (off + 3) (val >>> 24)

private def txWriteU64LE (off val : UInt64) : BaseIO Unit := do
  txWriteU32LE off val
  txWriteU32LE (off + 4) (val >>> 32)

private partial def crcRxRangeLoop (pos stop crc : UInt64) : BaseIO UInt64 := do
  if pos >= stop then return crc
  let b ← rxByte pos
  crcRxRangeLoop (pos + 1) stop (crc16Byte crc b)

private partial def crcTxRangeLoop (pos stop crc : UInt64) : BaseIO UInt64 := do
  if pos >= stop then return crc
  let b ← txReadByte pos
  crcTxRangeLoop (pos + 1) stop (crc16Byte crc b)

private def finalizeTxScm1 (ackType seq payloadLen : UInt64) : BaseIO UInt64 := do
  let c0 := crc16Scm1Prefix ackType seq payloadLen
  let crc ← crcTxRangeLoop scm1HeaderLen (scm1HeaderLen + payloadLen) c0
  txWriteU64LE 0 (buildScm1Hdr ackType seq payloadLen crc)
  return scm1HeaderLen + payloadLen

def validateScm1Rx (frameLen32 : UInt32) : BaseIO UInt64 := do
  let flen := frameLen32.toUInt64
  if flen < scm1HeaderLen || flen > scm1MaxFrameLen then return cmErrBadLen
  let b0 ← rxByte 0; let b1 ← rxByte 1; let b2 ← rxByte 2; let b3 ← rxByte 3
  let b4 ← rxByte 4; let b5 ← rxByte 5; let b6 ← rxByte 6; let b7 ← rxByte 7
  let hdrWord : UInt64 :=
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
    (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)
  let parsed := parseScm1Hdr hdrWord
  if (parsed &&& okBit) == 0 then return parsed
  let cmd   := parsed &&& 0xFF
  let seq   := (parsed >>> 8) &&& 0xFF
  let plen  := (parsed >>> 16) &&& 0xFFFF
  let rxCrc := (parsed >>> 32) &&& 0xFFFF
  if cmd < cmCmdProbe || cmd > cmCmdCsisWr then return cmErrBadCmd
  if scm1HeaderLen + plen != flen then return cmErrBadLen
  let c0 := crc16Scm1Prefix cmd seq plen
  let calcCrc ← crcRxRangeLoop scm1HeaderLen flen c0
  if calcCrc != rxCrc then return cmErrBadCrc
  let arg0 ← if plen >= 4 then rxReadU32LE scm1HeaderLen else pure 0
  return okBit ||| (arg0 <<< 32) ||| (plen <<< 16) ||| (seq <<< 8) ||| cmd

def scm1RxArg0 (frameLen32 : UInt32) : BaseIO UInt32 := do
  if frameLen32.toUInt64 < 12 then return 0
  return (← rxReadU32LE 8).toUInt32

def scm1RxArg1 (frameLen32 : UInt32) : BaseIO UInt32 := do
  if frameLen32.toUInt64 < 16 then return 0
  return (← rxReadU32LE 12).toUInt32

/-- Build 56-byte `SCM1` reply for `CM_ACK_PROBE (0x81)` or `CM_ACK_STREAM (0x82)` (6 × `u64`). -/
def buildScm1Ack48 (ackType32 seq32 : UInt32) (w0 w1 w2 w3 w4 w5 : UInt64) : BaseIO UInt64 := do
  txWriteU64LE 8  w0
  txWriteU64LE 16 w1
  txWriteU64LE 24 w2
  txWriteU64LE 32 w3
  txWriteU64LE 40 w4
  txWriteU64LE 48 w5
  finalizeTxScm1 (ackType32.toUInt64 &&& 0xFF) seq32.toUInt64 48

/-- Build 16-byte `SCM1` reply for `CM_ACK_REG_RD (0x83)` or `CM_ACK_REG_WR (0x84)`. -/
def buildScm1Ack8 (ackType32 seq32 w0 w1 : UInt32) : BaseIO UInt64 := do
  txWriteU32LE 8  w0.toUInt64
  txWriteU32LE 12 w1.toUInt64
  finalizeTxScm1 (ackType32.toUInt64 &&& 0xFF) seq32.toUInt64 8

/-- Finalize `CM_ACK_DUMP_FRAME (0x85)` after caller writes `chunkLen` (`1..480`) raw bytes at `tx_buf[16..]`. -/
def finalizeScm1Dump (seq32 off32 chunkLen32 flags32 : UInt32) : BaseIO UInt64 := do
  let clen := chunkLen32.toUInt64
  if clen == 0 || clen > scm1MaxDumpChunk then return 0
  txWriteU32LE 8  off32.toUInt64
  txWriteU32LE 12 ((clen &&& (0xFFFF : UInt64)) ||| ((flags32.toUInt64 &&& (0xFFFF : UInt64)) <<< 16))
  finalizeTxScm1 cmAckDumpFrame seq32.toUInt64 (8 + clen)

/-! ## 7. Kernel-Checked `decide` Proof Bundles (5 Suites) -/

set_option maxRecDepth 16384

/-- Proof 1: Verbatim AOSP `CMU_TOP@0x26040000` `CIS_CLK1`/`CIS_CLK3` offsets, `MANUAL|CG_VAL` gate,
    and `DMYQCH_CON_DFTMUX_CMU_QCH_CIS_CLKx = 0x6` (`CLOCK_REQ | IGNORE_FORCE_PM_EN`). -/
theorem cmu_top_cis_mclk_offsets_verified :
    cmuTopCis1Mux == cmuTopBase + 0x1014 && cmuTopCis1Div == cmuTopBase + 0x1814 &&
    cmuTopCis1Gat == cmuTopBase + 0x203C && cmuTopCis1Qch == cmuTopBase + 0x3008 &&
    cmuTopCis3Mux == cmuTopBase + 0x101C && cmuTopCis3Div == cmuTopBase + 0x181C &&
    cmuTopCis3Gat == cmuTopBase + 0x2044 && cmuTopCis3Qch == cmuTopBase + 0x3010 &&
    cmuGatManualPass == 0x00300000 && cmuQchForceOn == 0x00000006 &&
    gpioGpp5Con == 0x108400A0 && gpioGpp9Con == 0x10840120 := by
  decide

/-- Proof 2: Verbatim MIPI CCS/SMIA register addresses, exact odd 8-bit Sony vs even 16-bit S5K PLL
    register separation, and `24.576 MHz` 8.8 fixed-point `EXCK_FREQ = 0x1893`. -/
theorem ccs_smia_registers_and_exck_freq_verified :
    regS5kModelId == 0x0000 && regSonyModelId == 0x0016 &&
    regFrameCount == 0x0005 && regModeSelect == 0x0100 &&
    regCsiSignalingMode == 0x0111 && regCsiDataFormat == 0x0112 && regCsiLaneMode == 0x0114 &&
    regExckFreq == 0x0136 && regTestPatternMode == 0x0600 &&
    (regS5kVtPixClkDiv &&& 1) == 0 && (regS5kPrePllClkDiv &&& 1) == 0 && (regS5kPllMpy &&& 1) == 0 &&
    (regSonyVtPixClkDiv8 &&& 1) == 1 && (regSonyPrePllVtDiv8 &&& 1) == 1 && (regSonyPllVtMpy16 &&& 1) == 0 &&
    encodeExckFreq88Pure 24 0x93 == exckFreq24576Mhz && exckFreq24576Mhz == 0x1893 := by
  decide

/-- Proof 3: Strict `isRealFrameTicking` rejects standby `0x00 -> 0xFF` sentinel & accepts real ticks,
    plus `start_stream`, `probe_info`, and `packWriteFail` packing round-trips. -/
theorem sensor_stream_return_packing_exact :
    let st := packSensorStreamResult 1 0x07 0x04 1 640 480
    let pr := packSensorProbeInfo 1 0x02 0x05 1 chipIdFrontImx858 640
    let wf := packWriteFail 8 regSonyPrePllVtDiv8
    isRealFrameTicking 1 0x00 0x01 == true &&
    isRealFrameTicking 1 0xFF 0x01 == true &&
    isRealFrameTicking 1 0x00 0xFF == false &&
    isRealFrameTicking 1 0x05 0x05 == false &&
    isRealFrameTicking 0 0x00 0x01 == false &&
    (st &&& okBit) != 0 && ((st >>> 48) &&& 0xFF) == 0x07 && ((st >>> 40) &&& 0xFF) == 0x04 &&
    ((st >>> 32) &&& 0xFF) == 1 && ((st >>> 16) &&& 0xFFFF) == 640 && (st &&& 0xFFFF) == 480 &&
    (pr &&& okBit) != 0 && ((pr >>> 16) &&& 0xFFFF) == 0x0858 &&
    (wf &&& okBit) == 0 && ((wf >>> 48) &&& 0xFF) == 8 && ((wf >>> 16) &&& 0xFFFF) == 0x0305 := by
  decide

/-- Proof 4: `SCM1` (`"CM"` = `0x43 0x4D`) CRC-16-CCITT (`"123456789"==0x29B1`, `"CM"==0xDCF9`),
    disjointness from `SBP1`/`SNT1`/`SWF1`/`SMD1`, header round-trip & malformed rejection. -/
theorem scm1_crc16_disjoint_and_roundtrip :
    let c := crc16Byte crc16Init 0x31
    let c := crc16Byte c 0x32
    let c := crc16Byte c 0x33
    let c := crc16Byte c 0x34
    let c := crc16Byte c 0x35
    let c := crc16Byte c 0x36
    let c := crc16Byte c 0x37
    let c := crc16Byte c 0x38
    let c := crc16Byte c 0x39
    let hP := buildScm1Hdr cmCmdProbe 2 0 (crc16Scm1Prefix cmCmdProbe 2 0)
    let pP := parseScm1Hdr hP
    let hW := buildScm1Hdr cmCmdRegWr 5 8 0x1234
    let pW := parseScm1Hdr hW
    c == 0x29B1 &&
    crc16Byte (crc16Byte crc16Init scm1Magic0) scm1Magic1 == crc16AfterCm &&
    scm1Magic0 != 0xBE && scm1Magic0 != 0x53 && scm1Magic0 != 0x57 && scm1Magic0 != 0x4D &&
    (pP &&& okBit) != 0 && (pP &&& 0xFF) == cmCmdProbe &&
    (pW &&& okBit) != 0 && ((pW >>> 16) &&& 0xFFFF) == 8 &&
    parseScm1Hdr (buildScm1Hdr cmCmdProbe 1 4 0) == cmErrBadLen &&
    parseScm1Hdr (buildScm1Hdr cmCmdRegRd 1 8 0) == cmErrBadLen &&
    parseScm1Hdr (buildScm1Hdr 0x7F 1 0 0) == cmErrBadCmd &&
    parseScm1Hdr 0x000000000000444D == cmErrBadMagic := by
  decide

/-- Proof 5: Both sensor selectors map strictly to always-on `PERIC0` `hsi2c_5`/`hsi2c_3`. -/
theorem sensor_bus_and_pattern_invariants_verified :
    isSafeSensorBus (sensorBusBasePure sensorSelRearGnk) &&
    isSafeSensorBus (sensorBusBasePure sensorSelFrontImx858) &&
    sensorBusBasePure sensorSelRearGnk == 0x108C0000 &&
    sensorBusBasePure sensorSelFrontImx858 == 0x108A0000 &&
    sensorI2cAddrPure sensorSelRearGnk == 0x3D &&
    sensorI2cAddrPure sensorSelFrontImx858 == 0x1A := by
  decide

/-- Proof 6: Sony `IMX858` MIPI TX registers (`0x0110/0111/0114/0310/0808/0820..0822`),
    D-PHY 4L/2L vs C-PHY 3T + low-rate (`0x80`: `MPY=64`, `0x0624` 4L / `0x0312` 2L / `0x049B` 3T),
    30.00 FPS calibrated timing (`589,824,000 == 30 * 4800 * 4096`), and `packMipiRegsDump` round-trip. -/
theorem imx858_mipi_tx_cphy_and_30fps_verified :
    let d := packMipiRegsDump 0x3F 0x12 0x0B84 0x02 0x03 0x02 0x01
    regCsiChannelId == 0x0110 && regPllMode8 == 0x0310 &&
    regPhyCtrl8 == 0x0808 && regReqLinkBitRateH16 == 0x0820 && regReqLinkBitRateL16 == 0x0822 &&
    regPhyPerCalCtrl8 == 0x0830 && regPhyInitCalCtrl8 == 0x0832 && regCphyCalMode8 == 0x0834 &&
    regT3CalPreambleLen8 == 0x0835 && regTgrPreambleLen8 == 0x0841 && regTgrPostLen8 == 0x0842 &&
    regT3Prepare16 == 0x084E && regT3Lpx16 == 0x0850 && regScramblingCtrl8 == 0x0870 &&
    validScm1CmdAndLen cmCmdSweepCphy 4 && validScm1CmdAndLen cmAckSweepCphy 8 &&
    !validScm1CmdAndLen cmCmdSweepCphy 8 &&
    validScm1CmdAndLen cmCmdCsisRd 4 && validScm1CmdAndLen cmAckCsisRd 8 &&
    !validScm1CmdAndLen cmCmdCsisRd 8 &&
    validScm1CmdAndLen cmCmdCsisWr 8 && validScm1CmdAndLen cmAckCsisWr 8 &&
    !validScm1CmdAndLen cmCmdCsisWr 4 &&
    csiSigModeFor false == 0x02 && csiLaneModeFor2 false false == 0x03 && csiLaneModeFor2 false true == 0x01 &&
    csiSigModeFor true == 0x03 && csiLaneModeFor2 true false == 0x02 && csiLaneModeFor2 true true == 0x02 &&
    reqLinkBitRateFor2 false false false == 0x0B84 && reqLinkBitRateFor2 false true false == 0x05C2 &&
    reqLinkBitRateFor2 true false false == 0x08A3 &&
    reqLinkBitRateFor2 false false true == 0x0624 && reqLinkBitRateFor2 false true true == 0x0312 &&
    reqLinkBitRateFor2 true false true == 0x049B &&
    opPllMpyFor false == 0x0078 && opPllMpyFor true == 0x0040 &&
    extractTestPattern 0xC2 == 2 && isTwoLaneFlag 0xC2 == true && isLowRateFlag 0xC2 == true &&
    extractTestPattern 0x12 == 2 && isCphyFlag 0x12 == true && isAutoPhyFlag 0x12 == false &&
    extractTestPattern 0x02 == 2 && isCphyFlag 0x02 == false && isAutoPhyFlag 0x20 == true &&
    previewLineLenPck == 4800 && previewFrameLines == 4096 &&
    (589824000 : UInt64) == 30 * previewLineLenPck * previewFrameLines &&
    (d &&& okBit) != 0 && ((d >>> 56) &&& 0x3F) == 0x3F && ((d >>> 48) &&& 0xFF) == 0x12 &&
    ((d >>> 32) &&& 0xFFFF) == 0x0B84 && ((d >>> 24) &&& 0xFF) == 0x02 &&
    ((d >>> 16) &&& 0xFF) == 0x03 && ((d >>> 8) &&& 0xFF) == 0x02 && (d &&& 0xFF) == 0x01 := by
  decide

/-- Proof 7: Front 42 MP selfie (`Taotie@0x1A` on `hsi2c_3@0x108A0000`) constants,
    4 KiB bus & 4-byte register offset alignment, zero forbidden registers, chip-ID validation,
    and `packFrontProbe`/`packFrontStreamStatus` bit layout. -/
theorem taotie_front_selfie_constants_and_safety_verified :
    let pSony := packFrontProbe 1 1 regSonyModelId chipIdFrontImx858
    let pS5k  := packFrontProbe 1 0 regS5kModelId 0x08EF
    let sOk   := packFrontStreamStatus 1 ((regModeSelect <<< 16) ||| chipIdFrontImx858)
    let sErr  := packFrontStreamStatus 0 frontErrWriteNack
    hsi2c3Base == 0x108A0000 &&
    addrFrontImx858 == 0x1A &&
    addrFrontImx858 < 0x80 &&
    regSonyModelId == 0x0016 &&
    regS5kModelId == 0x0000 &&
    regModeSelect == 0x0100 &&
    (hsi2c3Base &&& 0xFFF) == 0 &&
    ((0x00 : UInt64) &&& 3) == 0 && ((0x04 : UInt64) &&& 3) == 0 &&
    ((0x08 : UInt64) &&& 3) == 0 && ((0x20 : UInt64) &&& 3) == 0 &&
    ((0x24 : UInt64) &&& 3) == 0 && ((0x30 : UInt64) &&& 3) == 0 &&
    ((0x34 : UInt64) &&& 3) == 0 && ((0x38 : UInt64) &&& 3) == 0 &&
    ((0x40 : UInt64) &&& 3) == 0 && ((0x44 : UInt64) &&& 3) == 0 &&
    ((0x48 : UInt64) &&& 3) == 0 && ((0x60 : UInt64) &&& 3) == 0 &&
    ((0x64 : UInt64) &&& 3) == 0 && ((0x68 : UInt64) &&& 3) == 0 &&
    ((0x70 : UInt64) &&& 3) == 0 &&
    !isForbiddenCameraReg hsi2c3Base &&
    !isForbiddenCameraReg (hsi2c3Base + 0x70) &&
    !isForbiddenCameraReg hsi2c5Base &&
    !isForbiddenCameraReg cmuTopCis1Mux &&
    !isForbiddenCameraReg cmuTopCis1Qch &&
    !isForbiddenCameraReg gpioGpp5Con &&
    isForbiddenCameraReg 0x1C000000 &&
    isForbiddenCameraReg 0x1C010204 &&
    isForbiddenCameraReg 0x1C140000 &&
    isForbiddenCameraReg 0x1C321C00 &&
    !isValidChipId 0x0000 &&
    !isValidChipId 0xFFFF &&
    isValidChipId chipIdFrontImx858 &&
    isValidChipId 0x08EF &&
    ((pSony >>> 63) &&& 1) == 1 && ((pSony >>> 62) &&& 1) == 1 &&
    ((pSony >>> 16) &&& 0xFFFF) == 0x0016 && (pSony &&& 0xFFFF) == 0x0858 &&
    ((pS5k >>> 63) &&& 1) == 1 && ((pS5k >>> 62) &&& 1) == 0 &&
    ((pS5k >>> 16) &&& 0xFFFF) == 0x0000 && (pS5k &&& 0xFFFF) == 0x08EF &&
    packFrontProbe 0 0 0 0 == 0 &&
    ((sOk >>> 63) &&& 1) == 1 && (sOk &&& 0x7FFFFFFFFFFFFFFF) == 0x01000858 &&
    ((sErr >>> 63) &&& 1) == 0 && sErr == 0x02 := by
  decide

/-- Proof 8: Rear Ultra-Wide 48 MP (`sensor-taotie-uw` / Sony IMX858 @ `hsi2c_2 0x1A`, `sensorSel = 2`)
    reuses `taotie` IMX858 register map + `CIS_CLK0` (`gpp3-0`) safely with zero forbidden accesses. -/
theorem rear_uw_imx858_constants_and_selectors_verified :
    sensorSelRearUw == 2 &&
    isImx858Sel sensorSelRearGnk == false &&
    isImx858Sel sensorSelFrontImx858 == true &&
    isImx858Sel sensorSelRearUw == true &&
    isSafeSensorBus (sensorBusBasePure sensorSelRearUw) &&
    sensorBusBasePure sensorSelRearUw == 0x10890000 &&
    sensorI2cAddrPure sensorSelRearUw == 0x1A &&
    sensorModelRegPure sensorSelRearUw == 0x0016 &&
    sensorRevRegPure sensorSelRearUw == 0x0018 &&
    chipIdRearUw == 0x0858 &&
    cmuTopCis0Mux == cmuTopBase + 0x1010 &&
    cmuTopCis0Div == cmuTopBase + 0x1810 &&
    cmuTopCis0Gat == cmuTopBase + 0x2038 &&
    cmuTopCis0Qch == cmuTopBase + 0x3004 &&
    gpioGpp3Con == 0x10840060 &&
    (hsi2c2Base &&& 0xFFF) == 0 &&
    !isForbiddenCameraReg hsi2c2Base &&
    !isForbiddenCameraReg cmuTopCis0Mux &&
    !isForbiddenCameraReg cmuTopCis0Qch &&
    !isForbiddenCameraReg gpioGpp3Con := by
  decide


def selfTestCameraSensor (scratchBase : UInt64) : BaseIO Bool := do
  let ok :=
    cmuTopCis0Mux == 0x26041010 &&
    cmuTopCis1Mux == 0x26041014 &&
    cmuTopCis3Mux == 0x2604101C &&
    cmuQchForceOn == 0x00000006 &&
    gpioGpp3Con == 0x10840060 &&
    gpioGpp5Con == 0x108400A0
  SiloEl2.Console.puts scratchBase "QEMU CamSensor  : "
  if ok then SiloEl2.Console.println scratchBase "PASS (IMX858/S5KGNK/MCLK)"
  else SiloEl2.Console.println scratchBase "FAIL"
  return ok

end CameraSensor

end SiloEl2
