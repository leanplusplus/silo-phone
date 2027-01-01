import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloAudio — Pure Lean 4 Dual CS35L41 Smart Speaker Amps + Acoustic DTMF/Ringtone Driver

Target: Google Pixel 9 Pro XL (`komodo`, Tensor G4 / `zumapro`)
Bus:    `spi_19: spi@111C0000` (`BLK_HSI0 USI1_HSI0`, 4 KiB window, 64-byte FIFO)
Sysreg: `SYSREG_HSI0` (`0x11020000`) + `0x1018` = `0x11021018` (`USI_SPI_SW_CONF = 0x2`)
Clocks: `CMU_HSI0` (`0x11000000`): `MUX_CLK_HSI0_USI1` (`+0x1018`, `SELECT=1` -> 24.576 MHz `OSCCLK_HSI0`),
        `DIV_CLK_HSI0_USI1` (`+0x1818`), gates (`+0x20B0`, `+0x20F4`, `+0x20F8`, `+0x211C`), `QCH` (`+0x30C8`)
Amps:
  - Left  (`cs35l41_1`, `reg = <0>`): HW CS0 (`spi_19 + 0x0C`), Reset `gpp6-3` (`GPIO_PERIC0 0x108400C0..C4`, ACTIVE_HIGH)
  - Right (`cs35l41_2`, `reg = <1>`): GPIO CS1 `gpn1-0` (`GPIO_CUSTOM_ALIVE 0x15060020..24`, ACTIVE_LOW),
                                      Reset `gph2-1` (`GPIO_HSI1 0x12040040..44`, ACTIVE_HIGH; RMW-safe vs `gph2-3` haptics!)
Rails:  `VA = s_bucka_reg` (`S2MPG15_BUCKA`, `regulator-always-on`), `VP = V_SYS` (always-on) — zero ACPM steps needed!
Acoustic Cue Path (Zero-AoC):
  - CS35L41's DAC mux (`DAC_PCM1_SRC`, `0x4C00`) accepts only `ZERO`, `ASPRX1/2` (AoC TDM), sensor/error paths,
    or `DSP1_TX` (loaded `.wmfw`), with NO hardware standalone sine/tone generator. Bare-metal EL2 can probe,
    configure verified `komodo` boost (`1.0 uH`, `4 uF`, `3.5 A`), apply safe mute (`AMP_DIG_VOL_CTRL = 0xA678`,
    `AMP_OUT_MUTE = 0x10`, `PWR_CTRL1 = 0`), pre-route `ASPRX1/2`, and verify OTP/silicon health without AoC!
  - `silo_audio_dtmf_tone` and `silo_audio_ringtone` do NOT drive the `CS35L41` stereo speakers — they drive
    Pixel 9 Pro XL's live `CS40L26A@0x43` (`hsi2c_9@10C90000`) LRA haptics motor via Halo ROM waves
    (`DSP_VIRTUAL1_MBOX_1 = 0x00013020`). `dtmfFreqs` computes ITU-T Q.23 frequencies for return/display only.

Verified verbatim against AOSP `android-gs-caimito-6.1-android16`:
  - `kernel/devices/google/caimito/dts/zuma-caimito-audio.dtsi`
  - `kernel/devices/google/caimito/dts/zuma-komodo-audio.dtsi`
  - `kernel/devices/google/caimito/dts/zuma-caimito-pmic.dtsi` (`s_bucka_reg` always-on)
  - `kernel/devices/google/zumapro/dts/zumapro.dtsi`, `zumapro-usi.dtsi`
  - `kernel/google-modules/soc/gs/drivers/pinctrl/gs/pinctrl-gs.c` (`gpp6`, `gph2`, `gpn1`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/cal-if/zuma/cmucal-sfr.c` (`USI1_HSI0`)
  - `kernel/google-modules/amplifiers/cs35l41/cs35l41.h`, `cs35l41.c`, `cs35l41-spi.c`

Freestanding ARM64 EL2 invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` / heap allocations (`UInt32` / `UInt64` / `Bool` only).
  - Manifest-checked MMIO boundary (`el2_hw_read32` / `el2_hw_write32` / `el2_delay_ms`), zero raw pointers.
-/

namespace SiloEl2

namespace Audio

/-! ## 1. Narrow Hardware Boundary (shared with `pixel_main.c`) -/

@[inline] def hwRead32 (addr : UInt64) : BaseIO UInt32 := SiloEl2.Hal.rd32 addr

@[inline] def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := SiloEl2.Hal.wr32 addr val

@[inline] def delayMs (ms : UInt64) : BaseIO Unit := SiloEl2.Hal.delayMs ms
/-! ## 2. Verified Tensor G4 (`zumapro` / `komodo`) Physical Addresses & Offsets -/

/-- `CMU_HSI0` (`0x11000000`) clocks for `USI1_HSI0` (`spi_19`, `cal-if/zuma/cmucal-sfr.c`). -/
def cmuHsi0MuxUsi1      : UInt64 := 0x11001018 -- CLK_CON_MUX_MUX_CLK_HSI0_USI1 (SELECT[0]=1 -> 24.576 MHz OSCCLK)
def cmuHsi0DivUsi1      : UInt64 := 0x11001818 -- CLK_CON_DIV_DIV_CLK_HSI0_USI1 (DIVRATIO[3:0]=0 -> /1 -> 6.144 MHz SCLK)
def cmuHsi0GatRstUsi1   : UInt64 := 0x110020B0 -- CLK_CON_GAT_CLK_BLK_HSI0_UID_RSTNSYNC_CLK_HSI0_USI1_IPCLKPORT_CLK
def cmuHsi0GatIpclkUsi1 : UInt64 := 0x110020F4 -- CLK_CON_GAT_CLK_BLK_HSI0_UID_USI1_HSI0_IPCLKPORT_IPCLK
def cmuHsi0GatPclkUsi1  : UInt64 := 0x110020F8 -- CLK_CON_GAT_CLK_BLK_HSI0_UID_USI1_HSI0_IPCLKPORT_PCLK
def cmuHsi0GatUsi1      : UInt64 := 0x1100211C -- CLK_CON_GAT_GATE_CLK_HSI0_USI1
def cmuHsi0QchUsi1      : UInt64 := 0x110030C8 -- QCH_CON_USI1_HSI0_QCH (ENABLE[0]=0, CLOCK_REQ[1]=1)

/-- `SYSREG_HSI0` (`0x11020000`) + `0x1018`: `USI1_HSI0` `USI_SW_CONF` (`0x2` = SPI). -/
def sysregHsi0Usi1      : UInt64 := 0x11021018

/-- `spi_19: spi@111C0000` (`BLK_HSI0 USI1_HSI0`, 4 KiB window, 64-byte FIFO). -/
def spi19Base           : UInt64 := 0x111C0000

/-- Exynos S3C64xx / USI-SPI register offsets (`drivers/spi/spi-s3c64xx.c`, matches `SiloTouch.lean`). -/
def regChCfg            : UInt64 := 0x00 -- CH_CFG: HS_EN(6) SW_RST(5) SLAVE(4) CPOL_L(3) CPHA_B(2) RXCH_ON(1) TXCH_ON(0)
def regModeCfg          : UInt64 := 0x08 -- MODE_CFG: CH_TSZ(30:29) TRAILCNT(28:19) BUS_TSZ(18:17) DMA(2:1)
def regSlaveSel         : UInt64 := 0x0C -- SLAVE_SEL: NSC_CNT(9:4) AUTO(1) SIG_INACT(0)
def regIntEn            : UInt64 := 0x10 -- INT_EN
def regStatus           : UInt64 := 0x14 -- STATUS: TX_DONE(25) RX_FIFO_LVL(21:15) TX_FIFO_LVL(12:6)
def regTxData           : UInt64 := 0x18 -- TX_DATA
def regRxData           : UInt64 := 0x1C -- RX_DATA
def regPacketCnt        : UInt64 := 0x20 -- PACKET_CNT: PACKET_CNT_EN(16) | COUNT(15:0)
def regPendingClr       : UInt64 := 0x24 -- PENDING_CLR
def regSwapCfg          : UInt64 := 0x28 -- SWAP_CFG
def regFbClk            : UInt64 := 0x2C -- FB_CLK (`samsung,spi-feedback-delay = <1>`)
def regUsiCon           : UInt64 := 0xC4 -- USI_CON: bit 0 = active-high USI_RESET
def regUsiOption        : UInt64 := 0xC8 -- USI_OPTION

/-- Exact `S3C64XX_SPI_SLAVE_SEL` (`0x0C`) modes (`spi-s3c64xx.c:79-82,664-676,767-772`):
    - `cs35l41_1@0` (`MANUAL_CS_MODE = 0`): active=`0x00`, idle=`0x01`
    - `cs35l41_2@1` (`AUTO_CS_MODE_FORCE_QUIESCE = 2` + GPIO CS1 `gpn1-0` LOW):
      active=`NSC_CNT_2 (0x20) | AUTO (0x02) | SIG_INACT (0x01) = 0x23`, idle=`0x01`. -/
def slaveSelManualActive     : UInt64 := 0x00000000
def slaveSelQuiesce          : UInt64 := 0x00000001
def slaveSelAutoForceQuiesce : UInt64 := 0x00000023

/-- CS35L41 GPIOs (`zuma-caimito-audio.dtsi` + `pinctrl-gs.c` + `dt-bindings/pinctrl/zuma.h`):
    - `cs35l41_1_rst` = `gpp6-3` (`pinctrl_11@10840000` `GPIO_PERIC0` + `0xC0`, ACTIVE_HIGH, PULL_NONE)
    - `cs35l41_2_rst` = `gph2-1` (`pinctrl_8@12040000` `GPIO_HSI1` + `0x40`, ACTIVE_HIGH, PULL_NONE; bit 3 is CS40L26A!)
    - `cs35l41_cs2`   = `gpn1-0` (`pinctrl_1@15060000` `GPIO_CUSTOM_ALIVE` + `0x20`, ACTIVE_LOW, PULL_NONE, DRV_X2=1) -/
def gpioGpp6Con         : UInt64 := 0x108400C0
def gpioGpp6Dat         : UInt64 := 0x108400C4
def gpioGpp6Pud         : UInt64 := 0x108400C8
def gpioGph2Con         : UInt64 := 0x12040040
def gpioGph2Dat         : UInt64 := 0x12040044
def gpioGph2Pud         : UInt64 := 0x12040048
def gpioGpn1Con         : UInt64 := 0x15060020
def gpioGpn1Dat         : UInt64 := 0x15060024
def gpioGpn1Pud         : UInt64 := 0x15060028
def gpioGpn1Drv         : UInt64 := 0x1506002C
def zumaPinDrvX2        : UInt64 := 0x00000001

/-- `hsi2c_9@10C90000` (`CS40L26A@0x43`) for safe LRA haptics & zero-AoC tactile/ringtone cues. -/
def cmuPeric1MuxUsi9     : UInt64 := 0x10C00690 -- PLL_CON0_MUX_CLKCMU_PERIC1_USI9_USI_USER (bit4=0 -> OSCCLK 24.576M)
def cmuPeric1DivUsi9     : UInt64 := 0x10C01824 -- CLK_CON_DIV_DIV_CLK_PERIC1_USI9_USI
def cmuPeric1GatIpclk    : UInt64 := 0x10C02070 -- USI9_USI IPCLK
def cmuPeric1GatPclk     : UInt64 := 0x10C02074 -- USI9_USI PCLK
def cmuPeric1GatRst      : UInt64 := 0x10C020A0 -- RSTNSYNC_CLK_PERIC1_USI9_USI
def cmuPeric1QchUsi9     : UInt64 := 0x10C03054 -- QCH_CON_USI9_USI_QCH
def sysregPeric1Usi9     : UInt64 := 0x10C21004 -- USI9_USI SW_CONF (0x4 = I2C)
def gpioGpp19Con         : UInt64 := 0x10C40000 -- hsi2c9_bus: gpp19-4 (SCL), gpp19-5 (SDA)
def gpioGpp19Pud         : UInt64 := 0x10C40008

def hsi2c9Base           : UInt64 := 0x10C90000
def regI2cCtl            : UInt64 := 0x00
def regI2cFifoCtl        : UInt64 := 0x04
def regI2cTrailingCtl    : UInt64 := 0x08
def regI2cIntEn          : UInt64 := 0x20
def regI2cIntStat        : UInt64 := 0x24
def regI2cFifoStat       : UInt64 := 0x30
def regI2cTxData         : UInt64 := 0x34
def regI2cRxData         : UInt64 := 0x38
def regI2cConf           : UInt64 := 0x40
def regI2cAutoConf       : UInt64 := 0x44
def regI2cTimeout        : UInt64 := 0x48
def regI2cTransStat      : UInt64 := 0x50
def regI2cTimingFs1      : UInt64 := 0x60
def regI2cTimingFs2      : UInt64 := 0x64
def regI2cTimingFs3      : UInt64 := 0x68
def regI2cAddr           : UInt64 := 0x70

def cs40l26I2cAddr       : UInt64 := 0x43
def cs40l26RegDevid      : UInt64 := 0x00000000
def cs40l26RegRevid      : UInt64 := 0x00000004
def cs40l26RegRefclkIn   : UInt64 := 0x00002C04 -- BIT(11) = PLL_REFCLK_LOOP (open-loop)
def cs40l26RegVbstCtl1   : UInt64 := 0x00003800
def cs40l26RegVbstCtl2   : UInt64 := 0x00003804
def cs40l26RegBstIpkCtl  : UInt64 := 0x00003808
def cs40l26RegBstDcmCtl  : UInt64 := 0x0000381C
def cs40l26RegTstDacMsm  : UInt64 := 0x00007404 -- BIT(28) = SPK_DEFAULT_HIZ
def cs40l26Mbox1         : UInt64 := 0x00013020
def cs40l26RomHaloA1B1   : UInt64 := 0x02800FA8
def cs40l26RomHaloB2     : UInt64 := 0x02806AF8
def cs40l26MboxPreventHib : UInt64 := 0x02000003
def cs40l26MboxStop      : UInt64 := 0x05000000
def cs40l26RomBase       : UInt64 := 0x01800000
def cs40l26BuzzgenOtp    : UInt64 := 0x01800080
def cs40l26VbstVpBypass  : UInt64 := 0x00
def cs40l26VbstSoft5v    : UInt64 := 0x32
def cs40l26Ipk1200mA     : UInt64 := 0x08
def cs40l26Ipk1600mA     : UInt64 := 0x10

initialize hapticsReadyRef : IO.Ref Bool ← IO.mkRef false

/-! ## 3. Verified Cirrus Logic CS35L41 Register Map (`cs35l41.h` / `cs35l41.c`) -/

def cs35RegDevid         : UInt64 := 0x00000000 -- Expected: 0x00035A40 (CS35L41) or 0x00035B40 (CS35L41R)
def cs35RegRevid         : UInt64 := 0x00000004 -- Revision ID (A0=0xA0, B0=0xB0, B2=0xB2)
def cs35RegFabid         : UInt64 := 0x00000008
def cs35RegRelid         : UInt64 := 0x0000000C
def cs35RegSftReset      : UInt64 := 0x00000020 -- Write 0x5A000000 for soft reset
def cs35RegPwrCtrl1      : UInt64 := 0x00002014 -- bit 0 = GLOBAL_EN
def cs35RegPwrCtrl2      : UInt64 := 0x00002018 -- bit 0 = AMP_EN, [5:4] = BST_EN (0x2=active)
def cs35RegPwrCtrl3      : UInt64 := 0x0000201C -- WKFET_AMP_EN / CLASSH_EN / SYNC_EN
def cs35RegAmpOutMute    : UInt64 := 0x00002024 -- bit 4 = AMP_OUT_MUTE
def cs35RegPllClkCtrl    : UInt64 := 0x00002C04 -- PLL_CLK_CTRL (e.g. 0x00000430 = 3.072 MHz BCLK, PLL_REFCLK_EN=1)
def cs35RegDspClkCtrl    : UInt64 := 0x00002C08
def cs35RegGlobalClkCtrl : UInt64 := 0x00002C0C -- [4:0]=GLOBAL_FS (0x03=48 kHz)
def cs35RegBstVctrl1     : UInt64 := 0x00003800 -- Boost target voltage
def cs35RegBstVctrl2     : UInt64 := 0x00003804 -- Boost Class-H / MDSYNC control
def cs35RegBstPeakCur    : UInt64 := 0x00003808 -- [6:0]=BST_IPK (`komodo` 3500 mA -> 0x36)
def cs35RegBstCoeff      : UInt64 := 0x00003810 -- [15:8]=K2, [7:0]=K1 (`komodo` 1.0uH/4uF -> 0x2424)
def cs35RegBstSlopeLbst  : UInt64 := 0x00003814 -- [15:8]=SLOPE (0x75), [1:0]=LBST (0=1.0uH) -> 0x7500
def cs35RegSpEnables     : UInt64 := 0x00004800 -- ASP_ENABLES1: RX1=bit16, RX2=bit17, TX1=bit0
def cs35RegSpRateCtrl    : UInt64 := 0x00004804 -- SP_RATE_CTRL: ASP_BCLK_FREQ[5:0] (pllCfg: 0x28=6.144M, 0x21=3.072M)
def cs35RegAspControl2   : UInt64 := 0x00004808 -- TX_WIDTH[31:24], RX_WIDTH[23:16], FMT[10:8], BCLK/FS_MSTR[4,0]
def cs35RegAspFrameCtrl5 : UInt64 := 0x00004820 -- RX2_SLOT[13:8], RX1_SLOT[5:0]
def cs35RegAspDataCtrl5  : UInt64 := 0x00004830 -- RX_WL[5:0]
def cs35RegAspDataCtrl1  : UInt64 := 0x00004840 -- TX_WL[5:0]
def cs35RegDacPcm1Src    : UInt64 := 0x00004C00 -- 0x08=ASPRX1, 0x09=ASPRX2, 0x32=DSP1_TX1
def cs35RegAmpDigVol     : UInt64 := 0x00006000 -- AMP_HPF_PCM_EN[15] | AMP_VOL_PCM (0xA678 = HPF + MUTE; 0x0000 = 0 dB)
def cs35RegAmpGainCtrl   : UInt64 := 0x00006C04
def cs35RegIrq1Status1   : UInt64 := 0x00010010
def cs35RegIrq1Status3   : UInt64 := 0x00010018 -- bit 31 = OTP_BOOT_ERR
def cs35RegIrq1Status4   : UInt64 := 0x0001001C -- bit 1 (0x02) = OTP_BOOT_DONE

def cs35ChipIdStd        : UInt64 := 0x00035A40 -- CS35L41_CHIP_ID
def cs35ChipIdR          : UInt64 := 0x00035B40 -- CS35L41R_CHIP_ID
def cs35OtpBootDoneBit   : UInt64 := 0x00000002
def cs35OtpBootErrBit    : UInt64 := 0x80000000

-- Verified `komodo` boost constants (`zuma-caimito-audio.dtsi` + `cs35l41.c:189-205,2925-3005`):
-- boost-ind-nanohenry = 1000 (idx 0), boost-cap-microfarad = 4 (idx 0), boost-peak-milliamp = 3500
def komodoBstCoeff       : UInt64 := 0x00002424 -- K2=0x24 << 8 | K1=0x24
def komodoBstSlopeLbst   : UInt64 := 0x00007500 -- SLOPE=0x75 << 8 | LBST=0 (1.0 uH)
def komodoBstIpk3500mA   : UInt64 := 0x00000036 -- ((3500 - 1600) / 50) + 0x10 = 54 = 0x36

-- Verified verbatim from Pixel 9 Pro XL `vendor_dlkm_a:/lib/modules/snd-soc-cs35l41.ko`:
-- `cs35l41_set_vol` (`0x5cf4`): reg 0x6000, mask 0x3FF8, 0 dB = 0x000, mute = 0x4CF (-102.125 dB).
def cs35AmpDigVolMute    : UInt64 := 0x0000A678 -- HPF_EN (0x8000) | (0x4CF << 3) (boot default!)
def cs35AmpDigVolNeg24dB : UInt64 := 0x0000BA00 -- HPF_EN (0x8000) | (0x740 << 3)
def cs35AmpDigVolEarpiece : UInt64 := cs35AmpDigVolNeg24dB -- safe single-amp earpiece receiver level (-24 dB)
def cs35AmpDigVolNeg12dB : UInt64 := 0x0000BD00 -- HPF_EN (0x8000) | (0x7A0 << 3)
def cs35AmpDigVolNeg6dB  : UInt64 := 0x0000BE80 -- HPF_EN (0x8000) | (0x7D0 << 3)
def cs35AmpDigVol0dB     : UInt64 := 0x00008000 -- HPF_EN (0x8000) | (0x000 << 3)
-- `cs35l41_component_set_sysclk` (`0x38d0..0x397c`) + `.rodata+0x81e8` / `.rodata+0x86d4` / `.rodata+0x931c`:
-- `PLL_CLK_CTRL` (`0x2C04`): BIT(11)=0x800 PLL_OPENLOOP, [10:5]=cfg<<5, BIT(4)=0x10 PLL_REFCLK_EN, [2:0]=clk_sel (0=BCLK).
def cs35PllOpenLoopBit   : UInt64 := 0x00000800
def cs35PllRefclkEnBit   : UInt64 := 0x00000010
def cs35PllBclk1536k     : UInt64 := 0x00000370 -- cfg=0x1B << 5 | REFCLK_EN
def cs35PllBclk3072k     : UInt64 := 0x00000430 -- cfg=0x21 << 5 | REFCLK_EN
def cs35PllBclk6144k     : UInt64 := 0x00000510 -- cfg=0x28 << 5 | REFCLK_EN
def cs35PllBclk12288k    : UInt64 := 0x00000670 -- cfg=0x33 << 5 | REFCLK_EN
def cs35GlobalFs8k       : UInt64 := 0x00000011
def cs35GlobalFs16k      : UInt64 := 0x00000012
def cs35GlobalFs48k      : UInt64 := 0x00000003
def cs35AspRx1EnBit      : UInt64 := 0x00010000
def cs35AspRx2EnBit      : UInt64 := 0x00020000
def cs35PwrCtrl1GlobalEn    : UInt64 := 0x00000001
def cs35PwrCtrl2AmpEnBit    : UInt64 := 0x00000001
def cs35PwrCtrl2BstEnActive : UInt64 := 0x00000020
def cs35PwrCtrl2Mask        : UInt64 := 0x00000031 -- BST_EN[5:4] | AMP_EN[0]
def cs35AmpOutMuteBit       : UInt64 := 0x00000010

/-! ## 4. Pure SPI Command Framing, Validators, DTMF Table & Kernel `decide` Proofs -/

/-- Encodes a 32-bit CS35L41 SPI address header word:
    `isRead = true` sets bit 31 (`read_flag_mask = 0x80` on MSB byte 0 per `regmap-spi`). -/
def cs35SpiAddrWord (reg : UInt64) (isRead : Bool) : UInt64 :=
  let masked := reg &&& 0x7FFFFFFF
  if isRead then masked ||| 0x80000000 else masked

/-- Extracts byte `idx ∈ 0..3` of a 32-bit word in big-endian (MSB-first) wire order. -/
def beByte32 (word idx : UInt64) : UInt64 :=
  if idx == 0 then (word >>> 24) &&& 0xFF
  else if idx == 1 then (word >>> 16) &&& 0xFF
  else if idx == 2 then (word >>> 8) &&& 0xFF
  else word &&& 0xFF

/-- Packs 4 big-endian SPI/I2C wire bytes `(b0, b1, b2, b3)` into a 32-bit host word. -/
def packBe32 (b0 b1 b2 b3 : UInt64) : UInt64 :=
  ((b0 &&& 0xFF) <<< 24) |||
  ((b1 &&& 0xFF) <<< 16) |||
  ((b2 &&& 0xFF) <<< 8)  |||
  (b3 &&& 0xFF)

/-- True iff `devid` matches Cirrus Logic `CS35L41` (`0x35A40`) or `CS35L41R` (`0x35B40`). -/
def isValidCs35l41DevId (devid : UInt64) : Bool :=
  let d := devid &&& 0x00FFFFFF
  d == cs35ChipIdStd || d == cs35ChipIdR

/-- True iff `off` is a 4-byte-aligned register offset inside `spi_19@111C0000` (`< 0x100`). -/
def isValidSpi19Offset (off : UInt64) : Bool :=
  (off &&& 3) == 0 && off < 0x100

/-- True iff `reg` is a 4-byte-aligned CS35L41 register (`reg_stride = 4`, `<= CS35L41_LASTREG`). -/
def isValidCs35Reg (reg : UInt64) : Bool :=
  (reg &&& 3) == 0 && reg <= 0x03804FE8

/-- Computes `BSTCVRT_PEAK_CUR` register code from peak current in 50 mA steps above 1600 mA
    (`stepCount = (mA - 1600) / 50`, clamped to `0..58` -> `0x10..0x4A`). -/
def bstIpkCodeFromSteps50mA (stepsAbove1600 : UInt64) : UInt64 :=
  let clamped := if stepsAbove1600 <= 58 then stepsAbove1600 else 58
  0x10 + clamped

/-- ITU-T Q.23 DTMF dual-frequency lookup for dialer key `0..11` (`0..9`, `10='*'`, `11='#'`).
    Returns `(highFreqHz <<< 16) | lowFreqHz`, or `0` for non-DTMF keys. -/
def dtmfFreqs (key : UInt64) : UInt64 :=
  let lowHz : UInt64 :=
    if key == 1 || key == 2 || key == 3 then 697
    else if key == 4 || key == 5 || key == 6 then 770
    else if key == 7 || key == 8 || key == 9 then 852
    else if key == 10 || key == 0 || key == 11 then 941
    else 0
  let highHz : UInt64 :=
    if key == 1 || key == 4 || key == 7 || key == 10 then 1209
    else if key == 2 || key == 5 || key == 8 || key == 0 then 1336
    else if key == 3 || key == 6 || key == 9 || key == 11 then 1477
    else 0
  if lowHz == 0 || highHz == 0 then 0
  else (highHz <<< 16) ||| lowHz

/-- Maps each dialer key `0..11` to a distinct CS40L26A ROM wavetable cue (`0..15`). -/
def romCueForDtmfKey (key : UInt64) : UInt64 :=
  if key == 1 then 0
  else if key == 2 then 1
  else if key == 3 then 2
  else if key == 4 then 3
  else if key == 5 then 5
  else if key == 6 then 6
  else if key == 7 then 7
  else if key == 8 then 8
  else if key == 9 then 9
  else if key == 0 then 10
  else if key == 10 then 11 -- '*'
  else if key == 11 then 12 -- '#'
  else 0

/-! ### Kernel-Verified Protocol & Register Proofs (`decide`) -/

theorem cs35_spi_read_write_framing :
    cs35SpiAddrWord cs35RegDevid true = 0x80000000 ∧
    cs35SpiAddrWord cs35RegDevid false = 0x00000000 ∧
    cs35SpiAddrWord cs35RegIrq1Status4 true = 0x8001001C ∧
    beByte32 (cs35SpiAddrWord cs35RegIrq1Status4 true) 0 = 0x80 ∧
    beByte32 (cs35SpiAddrWord cs35RegIrq1Status4 true) 1 = 0x01 ∧
    beByte32 (cs35SpiAddrWord cs35RegIrq1Status4 true) 2 = 0x00 ∧
    beByte32 (cs35SpiAddrWord cs35RegIrq1Status4 true) 3 = 0x1C ∧
    packBe32 0x00 0x03 0x5A 0x40 = cs35ChipIdStd ∧
    packBe32 0x00 0x03 0x5B 0x40 = cs35ChipIdR := by
  decide

theorem cs35_devid_and_komodo_boost_exact :
    isValidCs35l41DevId 0x00035A40 = true ∧
    isValidCs35l41DevId 0x00035B40 = true ∧
    isValidCs35l41DevId 0x00000000 = false ∧
    isValidCs35l41DevId 0xFFFFFFFF = false ∧
    bstIpkCodeFromSteps50mA 38 = komodoBstIpk3500mA ∧
    bstIpkCodeFromSteps50mA 99 = 0x4A := by
  decide

theorem all_spi19_offsets_aligned :
    isValidSpi19Offset regChCfg = true ∧
    isValidSpi19Offset regModeCfg = true ∧
    isValidSpi19Offset regSlaveSel = true ∧
    isValidSpi19Offset regIntEn = true ∧
    isValidSpi19Offset regStatus = true ∧
    isValidSpi19Offset regTxData = true ∧
    isValidSpi19Offset regRxData = true ∧
    isValidSpi19Offset regPacketCnt = true ∧
    isValidSpi19Offset regPendingClr = true ∧
    isValidSpi19Offset regSwapCfg = true ∧
    isValidSpi19Offset regFbClk = true ∧
    isValidSpi19Offset regUsiCon = true ∧
    isValidSpi19Offset regUsiOption = true := by
  decide

theorem all_cs35l41_regs_aligned :
    isValidCs35Reg cs35RegDevid = true ∧
    isValidCs35Reg cs35RegRevid = true ∧
    isValidCs35Reg cs35RegPwrCtrl1 = true ∧
    isValidCs35Reg cs35RegPwrCtrl2 = true ∧
    isValidCs35Reg cs35RegPwrCtrl3 = true ∧
    isValidCs35Reg cs35RegAmpOutMute = true ∧
    isValidCs35Reg cs35RegPllClkCtrl = true ∧
    isValidCs35Reg cs35RegGlobalClkCtrl = true ∧
    isValidCs35Reg cs35RegBstVctrl1 = true ∧
    isValidCs35Reg cs35RegBstPeakCur = true ∧
    isValidCs35Reg cs35RegBstCoeff = true ∧
    isValidCs35Reg cs35RegBstSlopeLbst = true ∧
    isValidCs35Reg cs35RegSpRateCtrl = true ∧
    isValidCs35Reg cs35RegDacPcm1Src = true ∧
    isValidCs35Reg cs35RegAmpDigVol = true ∧
    isValidCs35Reg cs35RegIrq1Status3 = true ∧
    isValidCs35Reg cs35RegIrq1Status4 = true := by
  decide

/-- Every ITU-T Q.23 dialer key `0..11` produces a distinct, non-zero `(highHz, lowHz)` pair. -/
theorem dtmf_all_12_keys_valid_and_distinct :
    ∀ i j : Fin 12,
      dtmfFreqs (UInt64.ofNat i.val) ≠ 0 ∧
      (i ≠ j → dtmfFreqs (UInt64.ofNat i.val) ≠ dtmfFreqs (UInt64.ofNat j.val)) := by
  decide

/-- DAC PCM1 source selector: `0x08` (`ASPRX1`) for Left (`ampIdx = 0`), `0x09` (`ASPRX2`) for Right (`ampIdx = 1`). -/
def dacPcm1SrcForAmp (ampIdx : UInt64) : UInt64 :=
  if ampIdx == 0 then 0x00000008 else 0x00000009

def cs35GlobalFsForRate (sampleRateHz : UInt64) : UInt64 :=
  if sampleRateHz == 8000 then cs35GlobalFs8k
  else if sampleRateHz == 16000 then cs35GlobalFs16k
  else if sampleRateHz == 48000 then cs35GlobalFs48k
  else 0

def cs35PllCfgForBclk (bclkHz : UInt64) : UInt64 :=
  if bclkHz == 1536000 then 0x1B
  else if bclkHz == 3072000 then 0x21
  else if bclkHz == 6144000 then 0x28
  else if bclkHz == 12288000 then 0x33
  else 0

def cs35AspEnForAmp (ampIdx : UInt64) : UInt64 :=
  if ampIdx == 0 then cs35AspRx1EnBit else cs35AspRx2EnBit

/-- True iff `volRegCode` keeps `AMP_HPF_PCM_EN = 1` (DC protection), aligned `[2:0] == 0`,
    and attenuation `<= 0 dB` (`pcm == 0x000` or `0x4CF <= pcm <= 0x7FF`; rejects positive gain!). -/
def isSafeCs35VolCode (volRegCode : UInt64) : Bool :=
  if (volRegCode &&& (0xFFFFFFFFFFFF4007 : UInt64)) != 0 then false
  else if (volRegCode &&& (0x8000 : UInt64)) == 0 then false
  else
    let pcm := (volRegCode >>> 3) &&& 0x7FF
    pcm == 0x000 || (pcm >= 0x4CF && pcm <= 0x7FF)

def isValidCs35SlotWidth (bits : UInt64) : Bool :=
  bits == 16 || bits == 24 || bits == 32

/-- Strict chime volume guard: `HPF_EN=1`, aligned `[2:0]==0`, and attenuated to **<= -24 dB**
    (`0x4CF <= pcm <= 0x740`, i.e. `0xA678` mute through `0xBA00` `-24 dB`). Rejects `-12 dB`,
    `-6 dB`, `0 dB`, and all positive gains! -/
def isSafeChimeVolCode (volRegCode : UInt64) : Bool :=
  if !isSafeCs35VolCode volRegCode then false
  else
    let pcm := (volRegCode >>> 3) &&& 0x7FF
    pcm >= 0x4CF && pcm <= 0x740

/-- Packs `(leftId32 <<< 32) | rightId32` for `silo_audio_probe_stereo_diag`. -/
def stereoDiagPack (leftWord rightWord : UInt64) : UInt64 :=
  ((leftWord &&& 0xFFFFFFFF) <<< 32) ||| (rightWord &&& 0xFFFFFFFF)

/-- Pure RMW helpers for `gph2-1` (`cs35l41_2_rst` / `tas2572_2_rst`) proving `gph2-3` (`CS40L26A` haptics reset) is never touched. -/
def rmwGph2Pin1Con (con : UInt64) : UInt64 := (con &&& 0xFFFFFF0F) ||| 0x00000010
def rmwGph2Pin1Pud (pud : UInt64) : UInt64 := pud &&& 0xFFFFFF0F
def rmwGph2Pin1Dat (dat high : UInt64) : UInt64 :=
  if high != 0 then dat ||| 0x00000002 else dat &&& 0xFFFFFFFD

/-- Pure RMW helpers for `gph2-3` (`hapt_amp1_rst`) proving `gph2-1` (`cs35l41_2_rst` / `tas2572_2_rst`) is never touched. -/
def rmwGph2Pin3Con (con : UInt64) : UInt64 := (con &&& 0xFFFF0FFF) ||| 0x00001000
def rmwGph2Pin3Dat (dat high : UInt64) : UInt64 :=
  if high != 0 then dat ||| 0x00000008 else dat &&& 0xFFFFFFF7

def isValidCs40l26DevId (devid : UInt64) : Bool :=
  let d := devid &&& 0x00FFFFFF
  d == 0x0040A260 || d == 0x0040A26B || d == 0x0040A270 || d == 0x0040A27B

def cs40l26HaloRegForRev (revid : UInt64) : UInt64 :=
  if (revid &&& 0xFF) == 0xB2 then cs40l26RomHaloB2 else cs40l26RomHaloA1B1

theorem cs40l26_rmw_and_id_verified :
    isValidCs40l26DevId 0x0040A260 = true ∧
    isValidCs40l26DevId 0x0040A26B = true ∧
    isValidCs40l26DevId 0x00000000 = false ∧
    cs40l26HaloRegForRev 0xB0 = 0x02800FA8 ∧
    cs40l26HaloRegForRev 0xB2 = 0x02806AF8 ∧
    ((rmwGph2Pin3Con 0x00000010 >>> 4) &&& 0xF) = 1 ∧
    ((rmwGph2Pin3Con 0x00000010 >>> 12) &&& 0xF) = 1 ∧
    ((rmwGph2Pin3Dat 0x00000002 0 >>> 1) &&& 1) = 1 ∧
    ((rmwGph2Pin3Dat 0x00000002 0 >>> 3) &&& 1) = 0 ∧
    ((rmwGph2Pin3Dat 0x00000002 1 >>> 1) &&& 1) = 1 ∧
    ((rmwGph2Pin3Dat 0x00000002 1 >>> 3) &&& 1) = 1 := by
  decide

theorem dtmf_standard_reference_pairs :
    dtmfFreqs 1 = ((1209 : UInt64) <<< 16) ||| 697 ∧
    dtmfFreqs 5 = ((1336 : UInt64) <<< 16) ||| 770 ∧
    dtmfFreqs 9 = ((1477 : UInt64) <<< 16) ||| 852 ∧
    dtmfFreqs 0 = ((1336 : UInt64) <<< 16) ||| 941 ∧
    dtmfFreqs 10 = ((1209 : UInt64) <<< 16) ||| 941 ∧
    dtmfFreqs 11 = ((1477 : UInt64) <<< 16) ||| 941 ∧
    dtmfFreqs 12 = 0 := by
  decide

theorem cs35_stereo_cs_modes_and_rmw_safe :
    slaveSelManualActive = 0x00 ∧
    slaveSelQuiesce = 0x01 ∧
    slaveSelAutoForceQuiesce = 0x23 ∧
    ((slaveSelAutoForceQuiesce &&& 0x02) != 0) = true ∧
    ((slaveSelAutoForceQuiesce &&& 0x20) != 0) = true ∧
    ((slaveSelQuiesce &&& 0x02) == 0) = true ∧
    cs35AmpDigVolMute = 0x0000A678 ∧
    cs35AmpDigVolMute ≠ 0x00000200 ∧
    cs35PllBclk3072k = 0x00000430 ∧
    dacPcm1SrcForAmp 0 = 0x08 ∧
    dacPcm1SrcForAmp 1 = 0x09 ∧
    stereoDiagPack 0x00000001035A40B2 0x00000001035A40B2 = 0x035A40B2035A40B2 ∧
    -- Strictly verify gph2-1 RMW preserves gph2-3 (bits [15:12] in CON/PUD, bit 3 in DAT)
    ((rmwGph2Pin1Con 0x00001000 >>> 12) &&& 0xF) = 1 ∧
    ((rmwGph2Pin1Con 0x00001000 >>> 4) &&& 0xF) = 1 ∧
    ((rmwGph2Pin1Pud 0x00003030 >>> 12) &&& 0xF) = 3 ∧
    ((rmwGph2Pin1Pud 0x00003030 >>> 4) &&& 0xF) = 0 ∧
    ((rmwGph2Pin1Dat 0x00000008 0 >>> 3) &&& 1) = 1 ∧
    ((rmwGph2Pin1Dat 0x00000008 0 >>> 1) &&& 1) = 0 ∧
    ((rmwGph2Pin1Dat 0x00000008 1 >>> 3) &&& 1) = 1 ∧
    ((rmwGph2Pin1Dat 0x00000008 1 >>> 1) &&& 1) = 1 := by
  decide

theorem cs35_tdm_pll_vol_safety_verified :
    cs35GlobalFsForRate 8000 = 0x11 ∧
    cs35GlobalFsForRate 16000 = 0x12 ∧
    cs35GlobalFsForRate 48000 = 0x03 ∧
    cs35GlobalFsForRate 44100 = 0 ∧
    ((cs35PllCfgForBclk 1536000 <<< 5) ||| cs35PllRefclkEnBit) = cs35PllBclk1536k ∧
    ((cs35PllCfgForBclk 3072000 <<< 5) ||| cs35PllRefclkEnBit) = cs35PllBclk3072k ∧
    ((cs35PllCfgForBclk 6144000 <<< 5) ||| cs35PllRefclkEnBit) = cs35PllBclk6144k ∧
    ((cs35PllCfgForBclk 12288000 <<< 5) ||| cs35PllRefclkEnBit) = cs35PllBclk12288k ∧
    cs35PllCfgForBclk 123456 = 0 ∧
    cs35AspEnForAmp 0 = 0x00010000 ∧
    cs35AspEnForAmp 1 = 0x00020000 ∧
    isSafeCs35VolCode cs35AmpDigVolMute = true ∧
    isSafeCs35VolCode cs35AmpDigVolNeg24dB = true ∧
    isSafeCs35VolCode cs35AmpDigVolNeg12dB = true ∧
    isSafeCs35VolCode cs35AmpDigVolNeg6dB = true ∧
    isSafeCs35VolCode cs35AmpDigVol0dB = true ∧
    isSafeCs35VolCode 0x00008008 = false ∧ -- rejects +0.125 dB
    isSafeCs35VolCode 0x00000200 = false ∧ -- rejects HPF=0 +8 dB
    isSafeCs35VolCode 0x0000A679 = false ∧ -- rejects unaligned
    isSafeCs35VolCode 0x0001A678 = false ∧ -- rejects high bits
    isSafeChimeVolCode cs35AmpDigVolMute = true ∧
    isSafeChimeVolCode cs35AmpDigVolNeg24dB = true ∧
    isSafeChimeVolCode cs35AmpDigVolNeg12dB = false ∧ -- rejects louder than -24 dB
    isSafeChimeVolCode cs35AmpDigVolNeg6dB = false ∧
    isSafeChimeVolCode cs35AmpDigVol0dB = false ∧
    isSafeChimeVolCode 0x00008008 = false ∧
    isSafeChimeVolCode 0x00000200 = false ∧
    isValidCs35SlotWidth 16 = true ∧
    isValidCs35SlotWidth 24 = true ∧
    isValidCs35SlotWidth 32 = true ∧
    isValidCs35SlotWidth 20 = false ∧
    isValidCs35Reg cs35RegAspControl2 = true ∧
    isValidCs35Reg cs35RegAspFrameCtrl5 = true ∧
    isValidCs35Reg cs35RegAspDataCtrl5 = true ∧
    isValidCs35Reg cs35RegAspDataCtrl1 = true := by
  decide

/-! ## 4b. Pixel 10a (`stallion`) Dual TI `TAS2572` Constants & Safety Specs -/

def hsi2c19Base          : UInt64 := 0x111F0000 -- USI4_HSI0
def cmuHsi0MuxUsi4       : UInt64 := 0x11001024
def cmuHsi0DivUsi4       : UInt64 := 0x11001824
def cmuHsi0GatIpUsi4     : UInt64 := 0x1100210C
def cmuHsi0GatPcUsi4     : UInt64 := 0x11002110
def cmuHsi0GatUsi4       : UInt64 := 0x11002128
def cmuHsi0QchUsi4       : UInt64 := 0x110030D4
def sysregHsi0Usi4       : UInt64 := 0x11021024

def tas25xxCh0Addr       : UInt64 := 0x48
def tas25xxCh1Addr       : UInt64 := 0x49
def tas25xxRegPageSel    : UInt64 := 0x00
def tas25xxRegSwRst      : UInt64 := 0x01
def tas25xxRegPwrCtl     : UInt64 := 0x02 -- [1:0]=0 active, 2=shutdown/mute
def tas25xxRegAmpGain    : UInt64 := 0x07 -- [5:0]=amp gain (voice=0x1E, music=0x08)
def tas25xxRegTdmCfg0    : UInt64 := 0x08
def tas25xxRegTdmCfg1    : UInt64 := 0x09
def tas25xxRegRxSlot0    : UInt64 := 0x0A
def tas25xxRegTdmCfg4    : UInt64 := 0x0C
def tas25xxRegRevId      : UInt64 := 0x7D
def tas25xxRegBookSel    : UInt64 := 0x7F
def tas25xxRegDigMute    : UInt64 := 0x010C -- B00:P02:R0C bit6=1 mute
def tas25xxRegDspVol     : UInt64 := 0x0218 -- B00:P04:R18 (4B DSP volume)
def tas25xxDigVolMute    : UInt64 := 0x00000000
def tas25xxDigVolEarpiece : UInt64 := 0x01000000 -- reduced single-amp earpiece volume
def tas25xxDigVolCall    : UInt64 := 0x02000000 -- -12 dB safe call volume
def tas25xxDigVolMax     : UInt64 := 0x087C5300 -- music_17dB_stereo cap

initialize hacAmpEnRef : IO.Ref Bool ← IO.mkRef false

initialize tas25xxOnlineMaskRef : IO.Ref UInt64 ← IO.mkRef 0

def tas25xxAddrForCh (ch : UInt64) : UInt64 :=
  if ch == 0 then tas25xxCh0Addr else if ch == 1 then tas25xxCh1Addr else 0

def tas25xxBookOf (reg32 : UInt64) : UInt64 := (reg32 >>> 15) &&& 0xFF
def tas25xxPageOf (reg32 : UInt64) : UInt64 := (reg32 >>> 7) &&& 0xFF
def tas25xxOffOf  (reg32 : UInt64) : UInt64 := reg32 &&& 0x7F

def isSafeTas25xxGain (ampGain digVol : UInt64) : Bool :=
  ampGain <= 0x28 && digVol <= tas25xxDigVolMax

/-- RMW-safe `gpp6-3` reset pin helper: preserves `gpp6-0/1` (`hsi2c3` camera I2C!). -/
def rmwGpp6Pin3Con (cur : UInt64) : UInt64 :=
  (cur &&& 0xFFFF0FFF) ||| 0x00001000

def rmwGpp6Pin3Dat (cur bit : UInt64) : UInt64 :=
  (cur &&& (0xFFFFFFF7 : UInt64)) ||| ((bit &&& (1 : UInt64)) <<< (3 : UInt64))

theorem tas25xx_safety_verified :
    tas25xxAddrForCh 0 = 0x48 ∧
    tas25xxAddrForCh 1 = 0x49 ∧
    tas25xxAddrForCh 2 = 0 ∧
    tas25xxBookOf 0x0218 = 0 ∧
    tas25xxPageOf 0x0218 = 4 ∧
    tas25xxOffOf  0x0218 = 0x18 ∧
    tas25xxPageOf 0x010C = 2 ∧
    tas25xxOffOf  0x010C = 0x0C ∧
    isSafeTas25xxGain 0x12 tas25xxDigVolMute = true ∧
    isSafeTas25xxGain 0x12 tas25xxDigVolCall = true ∧
    isSafeTas25xxGain 0x08 tas25xxDigVolMax = true ∧
    isSafeTas25xxGain 0x08 (tas25xxDigVolMax + 1) = false ∧
    isSafeTas25xxGain 0x29 tas25xxDigVolCall = false ∧
    (rmwGpp6Pin3Con 0x00000033 &&& 0x000000FF) = 0x33 ∧
    ((rmwGpp6Pin3Con 0x00000033 >>> 12) &&& 0xF) = 1 ∧
    ((rmwGpp6Pin3Dat 0x00000005 1) &&& 0xF) = 0xD ∧
    ((rmwGpp6Pin3Dat 0x0000000D 0) &&& 0xF) = 0x5 := by
  decide

/-! ## 5. `CMU_HSI0 USI1`, `SYSREG_HSI0`, GPIOs & Polled `spi_19@111C0000` Master -/

private partial def waitCmuNotBusy (regAddr : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let v ← hwRead32 regAddr
  if (v &&& 0x00010000) == 0 then return ()
  else waitCmuNotBusy regAddr (fuel - 1)

private def cmuUngate (regAddr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 regAddr
  hwWrite32 regAddr ((v &&& 0xEFFFFFFF) ||| 0x00200000)

/-- Ungates `CMU_HSI0` `USI1_HSI0` clocks (`OSCCLK_HSI0` 24.576 MHz -> 6.144 MHz SCLK) and
    routes `SYSREG_HSI0 + 0x1018` (`0x11021018`) to `USI_SPI_SW_CONF (0x2)`. -/
private def enableSpi19ClocksAndMux : BaseIO Unit := do
  let mux0 ← hwRead32 cmuHsi0MuxUsi1
  hwWrite32 cmuHsi0MuxUsi1 ((mux0 &&& 0xEFFFFFFE) ||| 0x00000001)
  waitCmuNotBusy cmuHsi0MuxUsi1 10000
  cmuUngate cmuHsi0GatUsi1
  let div0 ← hwRead32 cmuHsi0DivUsi1
  hwWrite32 cmuHsi0DivUsi1 (div0 &&& 0xEFFFFFF0)
  waitCmuNotBusy cmuHsi0DivUsi1 10000
  cmuUngate cmuHsi0GatRstUsi1
  cmuUngate cmuHsi0GatIpclkUsi1
  cmuUngate cmuHsi0GatPclkUsi1
  let qch0 ← hwRead32 cmuHsi0QchUsi1
  hwWrite32 cmuHsi0QchUsi1 ((qch0 &&& 0xFFFFFFFC) ||| 0x00000002)
  -- Glitch-free USI1 SPI mux switch (`spi-s3c64xx.c:1970-1976`)
  let cur ← hwRead32 sysregHsi0Usi1
  let base := cur &&& 0xFFFFFFF8
  hwWrite32 sysregHsi0Usi1 (base ||| 0x4)
  hwWrite32 (spi19Base + regUsiCon) 0
  hwWrite32 sysregHsi0Usi1 (base ||| 0x2)

/-- Configures `gpn1-0` (`cs35l41_2` CS1, ACTIVE_LOW) glitch-free as output HIGH (deasserted),
    `PULL_NONE`, `ZUMA_PIN_DRV_X2` (`zuma-caimito-audio.dtsi:135-140`, `zuma.h`). -/
private def initCs1GpioHigh : BaseIO Unit := do
  -- Pre-load DAT=1 before switching CON to OUTPUT so CS1 never glitches LOW during init
  let dat ← hwRead32 gpioGpn1Dat
  hwWrite32 gpioGpn1Dat (dat ||| 0x00000001)
  let pud ← hwRead32 gpioGpn1Pud
  hwWrite32 gpioGpn1Pud (pud &&& 0xFFFFFFF0)
  let drv ← hwRead32 gpioGpn1Drv
  hwWrite32 gpioGpn1Drv ((drv &&& 0xFFFFFFF0) ||| zumaPinDrvX2.toUInt32)
  let con ← hwRead32 gpioGpn1Con
  hwWrite32 gpioGpn1Con ((con &&& 0xFFFFFFF0) ||| 0x00000001)

private def cs1GpioAssertLow : BaseIO Unit := do
  let dat ← hwRead32 gpioGpn1Dat
  hwWrite32 gpioGpn1Dat (dat &&& 0xFFFFFFFE)

private def cs1GpioDeassertHigh : BaseIO Unit := do
  let dat ← hwRead32 gpioGpn1Dat
  hwWrite32 gpioGpn1Dat (dat ||| 0x00000001)

/-- Drives Left (`ampIdx=0`, `gpp6-3`) or Right (`ampIdx=1`, `gph2-1`, RMW-safe!) reset GPIO
    with `EXYNOS_PIN_PULL_NONE` (`zuma-caimito-audio.dtsi:113-131`). -/
private def setAmpResetLevel (ampIdx high : UInt64) : BaseIO Unit := do
  if ampIdx == 0 then
    let pud ← hwRead32 gpioGpp6Pud
    hwWrite32 gpioGpp6Pud (pud &&& 0xFFFF0FFF)
    let con ← hwRead32 gpioGpp6Con
    -- gpp6-3 is bits [15:12] in CON, bit 3 (0x08) in DAT
    hwWrite32 gpioGpp6Con ((con &&& 0xFFFF0FFF) ||| 0x00001000)
    let dat ← hwRead32 gpioGpp6Dat
    if high != 0 then hwWrite32 gpioGpp6Dat (dat ||| 0x00000008)
    else hwWrite32 gpioGpp6Dat (dat &&& 0xFFFFFFF7)
  else
    let pud ← hwRead32 gpioGph2Pud
    hwWrite32 gpioGph2Pud (rmwGph2Pin1Pud pud.toUInt64).toUInt32
    let con ← hwRead32 gpioGph2Con
    -- gph2-1 is bits [7:4] in CON, bit 1 (0x02) in DAT (strictly preserves gph2-3 haptics reset!)
    hwWrite32 gpioGph2Con (rmwGph2Pin1Con con.toUInt64).toUInt32
    let dat ← hwRead32 gpioGph2Dat
    hwWrite32 gpioGph2Dat (rmwGph2Pin1Dat dat.toUInt64 high).toUInt32

private partial def spinDelay (iters : UInt32) : BaseIO Unit := do
  if iters == 0 then return ()
  let _ ← hwRead32 (spi19Base + regStatus)
  spinDelay (iters - 1)

private partial def waitTxFifoEmpty (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let st ← hwRead32 (spi19Base + regStatus)
  if ((st.toUInt64 >>> 6) &&& 0x7F) == 0 then return 1
  else waitTxFifoEmpty (fuel - 1)

private partial def drainRxFifo (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let st ← hwRead32 (spi19Base + regStatus)
  if ((st.toUInt64 >>> 15) &&& 0x7F) == 0 then return ()
  else
    let _ ← hwRead32 (spi19Base + regRxData)
    drainRxFifo (fuel - 1)

private partial def waitRxFifoAtLeast (needed : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let st ← hwRead32 (spi19Base + regStatus)
  if ((st.toUInt64 >>> 15) &&& 0x7F) >= needed then return 1
  else waitRxFifoAtLeast needed (fuel - 1)

private def spi19FlushFifo : BaseIO Unit := do
  let ch0 ← hwRead32 (spi19Base + regChCfg)
  hwWrite32 (spi19Base + regChCfg) (ch0 &&& 0xFFFFFFFC)
  hwWrite32 (spi19Base + regPacketCnt) 0
  let ch1 ← hwRead32 (spi19Base + regChCfg)
  hwWrite32 (spi19Base + regChCfg) ((ch1 ||| 0x00000020) &&& 0xFFFFFFBF)
  let _ ← waitTxFifoEmpty 10000
  drainRxFifo 128
  let ch2 ← hwRead32 (spi19Base + regChCfg)
  hwWrite32 (spi19Base + regChCfg) (ch2 &&& 0xFFFFFFDF)
  let m0 ← hwRead32 (spi19Base + regModeCfg)
  hwWrite32 (spi19Base + regModeCfg) (m0 &&& 0xFFFFFFF9)

/-- Initializes `spi_19@111C0000` in polled 8-bit SPI Mode 0 with manual CS0 + GPIO CS1. -/
private def spi19Init : BaseIO Unit := do
  enableSpi19ClocksAndMux
  initCs1GpioHigh
  hwWrite32 (spi19Base + regUsiCon) 0
  hwWrite32 (spi19Base + regSlaveSel) 0x00000001 -- CS0 deasserted HIGH
  hwWrite32 (spi19Base + regIntEn) 0
  hwWrite32 (spi19Base + regPacketCnt) 0
  hwWrite32 (spi19Base + regPendingClr) 0x0000001F
  hwWrite32 (spi19Base + regPendingClr) 0
  hwWrite32 (spi19Base + regChCfg) 0x00000000
  hwWrite32 (spi19Base + regSwapCfg) 0x00000000
  hwWrite32 (spi19Base + regFbClk) 0x00000001 -- `samsung,spi-feedback-delay = <1>`
  hwWrite32 (spi19Base + regModeCfg) 0x1FF80000
  spi19FlushFifo

/-- Asserts CS for `ampIdx = 0` (`MANUAL_CS_MODE`: `SLAVE_SEL = 0x00`, `gpn1-0 = HIGH`) or
    `ampIdx = 1` (`AUTO_CS_MODE_FORCE_QUIESCE`: `gpn1-0 = LOW`, `SLAVE_SEL = 0x23 = NSC_CNT_2 | AUTO | SIG_INACT`
    per `zuma-caimito-audio.dtsi:191,233` + `spi-s3c64xx.c:658-676`).
    Un-quiesces Exynos SPI SCLK for `ampIdx = 1` while 1-byte FIFO bursts ensure Left `@0` never completes a
    10-byte CS35L41 frame or drives MISO. -/
private def spi19CsAssert (ampIdx : UInt64) : BaseIO Unit := do
  if ampIdx == 0 then
    cs1GpioDeassertHigh
    hwWrite32 (spi19Base + regSlaveSel) slaveSelManualActive.toUInt32
  else
    hwWrite32 (spi19Base + regSlaveSel) slaveSelQuiesce.toUInt32
    cs1GpioAssertLow
    spinDelay 16
    hwWrite32 (spi19Base + regSlaveSel) slaveSelAutoForceQuiesce.toUInt32
  spinDelay 32

/-- Deasserts CS and forces `SLAVE_SEL = 0x01` (`SIG_INACT`, clearing `AUTO` per `AUTO_CS_MODE_FORCE_QUIESCE`
    `spi-s3c64xx.c:764-772`) so the next transfer on either channel begins cleanly quiesced. -/
private def spi19CsDeassert (ampIdx : UInt64) : BaseIO Unit := do
  if ampIdx == 0 then
    hwWrite32 (spi19Base + regSlaveSel) slaveSelQuiesce.toUInt32
  else
    cs1GpioDeassertHigh
    hwWrite32 (spi19Base + regSlaveSel) slaveSelQuiesce.toUInt32
  spinDelay 32

private def spi19XferByte (tx : UInt64) : BaseIO UInt64 := do
  hwWrite32 (spi19Base + regChCfg) 0x00000000
  hwWrite32 (spi19Base + regPacketCnt) 0x00000000
  hwWrite32 (spi19Base + regPacketCnt) 0x00000001
  hwWrite32 (spi19Base + regPacketCnt) 0x00010001
  hwWrite32 (spi19Base + regTxData) (tx &&& 0xFF).toUInt32
  hwWrite32 (spi19Base + regChCfg) 0x00000003
  let ok ← waitRxFifoAtLeast 1 4000
  if ok == 1 then
    let rx ← hwRead32 (spi19Base + regRxData)
    hwWrite32 (spi19Base + regChCfg) 0x00000000
    hwWrite32 (spi19Base + regPacketCnt) 0x00000000
    return ((1 : UInt64) <<< 8) ||| (rx.toUInt64 &&& 0xFF)
  else
    hwWrite32 (spi19Base + regChCfg) 0x00000000
    hwWrite32 (spi19Base + regPacketCnt) 0x00000000
    spi19FlushFifo
    return 0

/-! ## 6. CS35L41 10-Byte SPI Register Read / Write (`32b addr + 16b pad + 32b val`) -/

/-- Reads a 32-bit big-endian register from CS35L41 amp `ampIdx` (`0`=Left, `1`=Right).
    Returns `((1 : UInt64) <<< 32) | val32` on success, or `0x10000000 | step` on SPI timeout. -/
def cs35Read32 (ampIdx reg : UInt64) : BaseIO UInt64 := do
  let addrW := cs35SpiAddrWord reg true
  spi19CsAssert ampIdx
  let a0 ← spi19XferByte (beByte32 addrW 0)
  let a1 ← spi19XferByte (beByte32 addrW 1)
  let a2 ← spi19XferByte (beByte32 addrW 2)
  let a3 ← spi19XferByte (beByte32 addrW 3)
  let p0 ← spi19XferByte 0x00
  let p1 ← spi19XferByte 0x00
  let d0 ← spi19XferByte 0x00
  let d1 ← spi19XferByte 0x00
  let d2 ← spi19XferByte 0x00
  let d3 ← spi19XferByte 0x00
  spi19CsDeassert ampIdx
  if (a0 >>> 8) == 0 || (a1 >>> 8) == 0 || (a2 >>> 8) == 0 || (a3 >>> 8) == 0 ||
     (p0 >>> 8) == 0 || (p1 >>> 8) == 0 then
    return 0x10000001
  if (d0 >>> 8) == 0 || (d1 >>> 8) == 0 || (d2 >>> 8) == 0 || (d3 >>> 8) == 0 then
    return 0x10000002
  let val := packBe32 (d0 &&& 0xFF) (d1 &&& 0xFF) (d2 &&& 0xFF) (d3 &&& 0xFF)
  return ((1 : UInt64) <<< 32) ||| val

/-- Writes a 32-bit big-endian register to CS35L41 amp `ampIdx` (`0`=Left, `1`=Right).
    Returns `1` on success, or `0` on SPI timeout. -/
def cs35Write32 (ampIdx reg val : UInt64) : BaseIO UInt64 := do
  let addrW := cs35SpiAddrWord reg false
  spi19CsAssert ampIdx
  let a0 ← spi19XferByte (beByte32 addrW 0)
  let a1 ← spi19XferByte (beByte32 addrW 1)
  let a2 ← spi19XferByte (beByte32 addrW 2)
  let a3 ← spi19XferByte (beByte32 addrW 3)
  let p0 ← spi19XferByte 0x00
  let p1 ← spi19XferByte 0x00
  let d0 ← spi19XferByte (beByte32 val 0)
  let d1 ← spi19XferByte (beByte32 val 1)
  let d2 ← spi19XferByte (beByte32 val 2)
  let d3 ← spi19XferByte (beByte32 val 3)
  spi19CsDeassert ampIdx
  if (a0 >>> 8) == 0 || (a1 >>> 8) == 0 || (a2 >>> 8) == 0 || (a3 >>> 8) == 0 ||
     (p0 >>> 8) == 0 || (p1 >>> 8) == 0 ||
     (d0 >>> 8) == 0 || (d1 >>> 8) == 0 || (d2 >>> 8) == 0 || (d3 >>> 8) == 0 then
    return 0
  return 1

private partial def waitOtpBootDone (ampIdx : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let r ← cs35Read32 ampIdx cs35RegIrq1Status4
  if (r >>> 32) == 1 && ((r &&& cs35OtpBootDoneBit) != 0) then
    return 1
  delayMs 1
  waitOtpBootDone ampIdx (fuel - 1)

/-- Probes a single CS35L41 amp (`ampIdx = 0` Left, `1` Right).
    First attempts a non-destructive read; if reset was held low by ABL, releases reset cleanly
    and waits for `OTP_BOOT_DONE`.
    Returns `(1 <<< 32) | ((devId24 <<< 8) | revId8)` on success, or error code (`top32 = 0`). -/
def probeAmp (ampIdx : UInt64) : BaseIO UInt64 := do
  -- 1. Try non-destructive read first (in case reset pin is already high)
  let r0 ← cs35Read32 ampIdx cs35RegDevid
  let d0 := r0 &&& 0x00FFFFFF
  if (r0 >>> 32) == 1 && isValidCs35l41DevId d0 then
    let rv ← cs35Read32 ampIdx cs35RegRevid
    let rev8 := if (rv >>> 32) == 1 then rv &&& 0xFF else 0
    return ((1 : UInt64) <<< 32) ||| (d0 <<< 8) ||| rev8

  -- 2. Release reset cleanly (2 ms LOW -> 5 ms HIGH per cs35l41.c:4210-4228)
  setAmpResetLevel ampIdx 0
  delayMs 2
  setAmpResetLevel ampIdx 1
  delayMs 5
  let _ ← waitOtpBootDone ampIdx 25

  let r1 ← cs35Read32 ampIdx cs35RegDevid
  if (r1 >>> 32) == 0 then
    return (0x20000000 : UInt64) ||| (ampIdx <<< 24) ||| (r1 &&& 0xFFFFFF)
  let d1 := r1 &&& 0x00FFFFFF
  if !isValidCs35l41DevId d1 then
    return (0x50000000 : UInt64) ||| (ampIdx <<< 24) ||| d1
  let rv1 ← cs35Read32 ampIdx cs35RegRevid
  let rev8 := if (rv1 >>> 32) == 1 then rv1 &&& 0xFF else 0
  return ((1 : UInt64) <<< 32) ||| (d1 <<< 8) ||| rev8

/-- Initializes `CMU_HSI0 USI1` + `spi_19@111C0000` and probes both Pixel 9 Pro XL CS35L41 amps
    (Left `@0` + Right `@1`).
    Returns:
      - On success (at least one amp online):
        `(onlineMask <<< 32) | ((devId24 <<< 8) | revId8)` where `onlineMask` bit 0 = Left, bit 1 = Right
        (e.g. `0x3_35A40B2` when both Left & Right CS35L41 Rev B2 are online!).
      - On failure: `0x00000000_xxxxxxxx` diagnostic error word (never faults). -/
def audioProbe : BaseIO UInt64 := do
  spi19Init
  let pL ← probeAmp 0
  let pR ← probeAmp 1
  let lOk : UInt64 := if (pL >>> 32) != 0 then 1 else 0
  let rOk : UInt64 := if (pR >>> 32) != 0 then 2 else 0
  let mask := lOk ||| rOk
  if mask == 0 then
    return pL &&& 0xFFFFFFFF
  let idWord := if lOk != 0 then pL &&& 0xFFFFFFFF else pR &&& 0xFFFFFFFF
  return (mask <<< 32) ||| idWord

/-- Diagnostic stereo probe returning `(leftId32 <<< 32) | rightId32` directly:
    - Each 32-bit lane is `(devId24 <<< 8) | revId8` (e.g. `0x035A40B2`) on success,
      or the exact per-channel error code (`0x20xxxxxx`/`0x21xxxxxx` SPI timeout,
      `0x50xxxxxx`/`0x51xxxxxx` observed raw DEVID) on failure!
    - Dual Rev B2 online -> `0x035A40B2035A40B2`. -/
def audioProbeStereoDiag : BaseIO UInt64 := do
  spi19Init
  let pL ← probeAmp 0
  let pR ← probeAmp 1
  return stereoDiagPack pL pR

private def cs35UpdateBits (ampIdx reg mask val : UInt64) : BaseIO UInt64 := do
  let r ← cs35Read32 ampIdx reg
  if (r >>> 32) != 1 then return 0
  let cur := r &&& 0xFFFFFFFF
  let nxt := (cur &&& (mask ^^^ 0xFFFFFFFF)) ||| (val &&& mask)
  cs35Write32 ampIdx reg nxt

/-- Configures one CS35L41 amp with verified `komodo` boost parameters (`1.0 uH`, `4 uF`, `3.5 A`),
    48 kHz global sample rate (`GLOBAL_CLK_CTRL = 0x03`), per-channel ASP RX routing
    (`ASPRX1` Left / `ASPRX2` Right), and safe standby mute (`GLOBAL_EN = 0`, `AMP_DIG_VOL_CTRL = 0xA678`,
    `AMP_OUT_MUTE = 0x10`). Leaves `PLL_CLK_CTRL` untouched until AoC supplies live BCLK/FSYNC.
    Fails closed (`return 0`) if `IRQ1_STATUS3` read fails, `OTP_BOOT_ERR` is set, or any SPI write fails. -/
private def initOneAmp (ampIdx : UInt64) : BaseIO UInt64 := do
  let p ← probeAmp ampIdx
  if (p >>> 32) == 0 then return 0
  -- Fail closed on SPI read error or OTP_BOOT_ERR in IRQ1_STATUS3
  let s3 ← cs35Read32 ampIdx cs35RegIrq1Status3
  if (s3 >>> 32) != 1 || ((s3 &&& cs35OtpBootErrBit) != 0) then
    return 0
  let p1 ← cs35Read32 ampIdx cs35RegPwrCtrl1
  if (p1 >>> 32) != 1 then
    return 0
  -- Keep amplifier in safe muted standby (GLOBAL_EN = 0) while configuring boost & ASP routing
  let w0 ← cs35Write32 ampIdx cs35RegPwrCtrl1 0x00000000
  let w1 ← cs35Write32 ampIdx cs35RegAmpDigVol cs35AmpDigVolMute
  let w2 ← cs35Write32 ampIdx cs35RegAmpOutMute 0x00000010
  -- Exact `komodo` boost parameters (`zuma-caimito-audio.dtsi` + `cs35l41-lib.c`)
  let w3 ← cs35Write32 ampIdx cs35RegBstCoeff komodoBstCoeff
  let w4 ← cs35Write32 ampIdx cs35RegBstSlopeLbst komodoBstSlopeLbst
  let w5 ← cs35Write32 ampIdx cs35RegBstPeakCur komodoBstIpk3500mA
  -- 48 kHz global FS (`cs35l41-lib.c`); read PLL_CLK_CTRL without writing unverified open-loop bits
  let w6 ← cs35Write32 ampIdx cs35RegGlobalClkCtrl 0x00000003
  let pllR ← cs35Read32 ampIdx cs35RegPllClkCtrl
  -- Route DAC PCM1 to ASPRX1 (Left) or ASPRX2 (Right) ready for AoC TDM handoff
  let w7 ← cs35Write32 ampIdx cs35RegDacPcm1Src (dacPcm1SrcForAmp ampIdx)
  if w0 != 1 || w1 != 1 || w2 != 1 || w3 != 1 || w4 != 1 || w5 != 1 ||
     w6 != 1 || (pllR >>> 32) != 1 || w7 != 1 then
    return 0
  return p

/-- Probes & safely initializes both Pixel 9 Pro XL CS35L41 speaker amplifiers (`komodo` boost +
    48 kHz `GLOBAL_CLK_CTRL`, safely muted until AoC TDM BCLK/FSYNC or Halo DSP `.wmfw` supplies PCM).
    Returns `(onlineMask <<< 32) | ((devId24 <<< 8) | revId8)` on success, or diagnostic error. -/
def audioInit : BaseIO UInt64 := do
  spi19Init
  let iL ← initOneAmp 0
  let iR ← initOneAmp 1
  let lOk : UInt64 := if (iL >>> 32) != 0 then 1 else 0
  let rOk : UInt64 := if (iR >>> 32) != 0 then 2 else 0
  let mask := lOk ||| rOk
  if mask == 0 then
    return 0x60000000
  let idWord := if lOk != 0 then iL &&& 0xFFFFFFFF else iR &&& 0xFFFFFFFF
  return (mask <<< 32) ||| idWord

/-- Configures CS35L41 TDM/ASP slave framing & PLL refclk using the exact 6-step sequence
    from Pixel 9 Pro XL `snd-soc-cs35l41.ko` (`cs35l41_component_set_sysclk` + `pcm_hw_params`).
    Leaves the amp safely MUTED (`AMP_OUT_MUTE=0x10`, `AMP_DIG_VOL_CTRL=0xA678`, `GLOBAL_EN=0`).
    Returns `(1 <<< 32) | pllWord` on success, `0` on invalid arg or SPI error. -/
def audioSetTdmConfig
    (ampIdx sampleRateHz bclkHz slotWidthBits rxSlot : UInt64) : BaseIO UInt64 := do
  if ampIdx > 1 || rxSlot > 7 || !isValidCs35SlotWidth slotWidthBits then return 0
  let gfs := cs35GlobalFsForRate sampleRateHz
  let pllCfg := cs35PllCfgForBclk bclkHz
  if gfs == 0 || pllCfg == 0 then return 0
  -- Fail closed on missing amp or OTP_BOOT_ERR
  let s3 ← cs35Read32 ampIdx cs35RegIrq1Status3
  if (s3 >>> 32) != 1 || ((s3 &&& cs35OtpBootErrBit) != 0) then return 0
  -- Ensure safe muted standby before touching PLL/ASP
  let m0 ← cs35Write32 ampIdx cs35RegPwrCtrl1 0
  let m1 ← cs35Write32 ampIdx cs35RegAmpOutMute cs35AmpOutMuteBit
  let m2 ← cs35Write32 ampIdx cs35RegAmpDigVol cs35AmpDigVolMute
  if m0 != 1 || m1 != 1 || m2 != 1 then return 0
  -- Exact 6-step `cs35l41_component_set_sysclk` (`0x2C04`) sequence (clk_sel = 0 = BCLK)
  let p0 ← cs35UpdateBits ampIdx cs35RegPllClkCtrl cs35PllOpenLoopBit cs35PllOpenLoopBit
  let p1 ← cs35UpdateBits ampIdx cs35RegPllClkCtrl 0x07E0 (pllCfg <<< 5)
  let p2 ← cs35UpdateBits ampIdx cs35RegPllClkCtrl cs35PllRefclkEnBit 0
  let p3 ← cs35UpdateBits ampIdx cs35RegPllClkCtrl 0x0007 0
  let p4 ← cs35UpdateBits ampIdx cs35RegPllClkCtrl cs35PllOpenLoopBit 0
  let p5 ← cs35UpdateBits ampIdx cs35RegPllClkCtrl cs35PllRefclkEnBit cs35PllRefclkEnBit
  if p0 != 1 || p1 != 1 || p2 != 1 || p3 != 1 || p4 != 1 || p5 != 1 then return 0
  let wFs ← cs35UpdateBits ampIdx cs35RegGlobalClkCtrl 0x001F gfs
  -- Verbatim `snd-soc-cs35l41.ko:cs35l41_restore:0x2cc0..0x2cd8`: SP_RATE_CTRL (0x4804[5:0]) = pllCfg when clk_sel==BCLK
  let wRc ← cs35UpdateBits ampIdx cs35RegSpRateCtrl 0x003F pllCfg
  -- Slave DSP_A/TDM (`FMT=0`, `BCLK_MSTR=0`, `FSYNC_MSTR=0`), RX/TX slot width
  let asp2 := (slotWidthBits <<< 24) ||| (slotWidthBits <<< 16)
  let wl := if slotWidthBits > 24 then 24 else slotWidthBits
  let wA2 ← cs35Write32 ampIdx cs35RegAspControl2 asp2
  let wD5 ← cs35UpdateBits ampIdx cs35RegAspDataCtrl5 0x003F wl
  let wD1 ← cs35UpdateBits ampIdx cs35RegAspDataCtrl1 0x003F wl
  let slotMask : UInt64 := if ampIdx == 0 then 0x003F else 0x3F00
  let slotVal  : UInt64 := if ampIdx == 0 then rxSlot else rxSlot <<< 8
  let wF5 ← cs35UpdateBits ampIdx cs35RegAspFrameCtrl5 slotMask slotVal
  let wSr ← cs35Write32 ampIdx cs35RegDacPcm1Src (dacPcm1SrcForAmp ampIdx)
  if wFs != 1 || wRc != 1 || wA2 != 1 || wD5 != 1 || wD1 != 1 || wF5 != 1 || wSr != 1 then return 0
  let pllRb ← cs35Read32 ampIdx cs35RegPllClkCtrl
  if (pllRb >>> 32) != 1 then return 0
  return ((1 : UInt64) <<< 32) ||| (pllRb &&& 0xFFFFFFFF)

/-- Sets CS35L41 digital PCM volume (`0x6000`). Strictly rejects positive gain (`> 0 dB`),
    `HPF_EN = 0`, or misaligned codes (protects speaker voice coils). Returns `1` on OK, `0` on reject/err. -/
def audioSetVolume (ampIdx volRegCode : UInt64) : BaseIO UInt64 := do
  if ampIdx > 1 || !isSafeCs35VolCode volRegCode then return 0
  cs35Write32 ampIdx cs35RegAmpDigVol volRegCode

/-- Safe **opt-in** CS35L41 TDM playback enable/mute (boot default remains strictly muted!).
    - `enable == 0`: mutes `AMP_OUT_MUTE=0x10`, `AMP_DIG_VOL_CTRL=0xA678`, disables `ASP_ENABLES1=0`, `GLOBAL_EN=0`.
    - `enable != 0`: requires healthy amp (no `OTP_BOOT_ERR`), safe `volRegCode <= 0 dB`, and
      `PLL_CLK_CTRL` already locked to live AoC BCLK (`PLL_REFCLK_EN=1`, `PLL_OPENLOOP=0`).
    Returns `(1 <<< 32) | (ampIdx <<< 16) | volRegCode` on success, `0` on fail-closed reject/SPI error. -/
def audioSetPlaybackEnable (ampIdx enable volRegCode : UInt64) : BaseIO UInt64 := do
  if ampIdx > 1 then return 0
  if enable == 0 then
    let w0 ← cs35Write32 ampIdx cs35RegAmpOutMute cs35AmpOutMuteBit
    let w1 ← cs35Write32 ampIdx cs35RegAmpDigVol cs35AmpDigVolMute
    let w2 ← cs35Write32 ampIdx cs35RegSpEnables 0
    let w3 ← cs35Write32 ampIdx cs35RegPwrCtrl1 0
    if w0 != 1 || w1 != 1 || w2 != 1 || w3 != 1 then return 0
    return ((1 : UInt64) <<< 32) ||| (ampIdx <<< 16) ||| cs35AmpDigVolMute
  if !isSafeCs35VolCode volRegCode then return 0
  let devR ← cs35Read32 ampIdx cs35RegDevid
  if (devR >>> 32) != 1 || !isValidCs35l41DevId (devR &&& 0x00FFFFFF) then return 0
  let s3 ← cs35Read32 ampIdx cs35RegIrq1Status3
  if (s3 >>> 32) != 1 || ((s3 &&& cs35OtpBootErrBit) != 0) then return 0
  let pllR ← cs35Read32 ampIdx cs35RegPllClkCtrl
  if (pllR >>> 32) != 1 then return 0
  let pll := pllR &&& 0xFFFFFFFF
  if (pll &&& cs35PllRefclkEnBit) == 0 || (pll &&& cs35PllOpenLoopBit) != 0 then return 0
  -- Verbatim `snd-soc-cs35l41.ko:cs35l41_main_amp_event`: GLOBAL_EN=1 (0x2014) sequences boost/amp; PWR_CTRL2 is fault-recovery only.
  let wSrc ← cs35Write32 ampIdx cs35RegDacPcm1Src (dacPcm1SrcForAmp ampIdx)
  let wSp ← cs35Write32 ampIdx cs35RegSpEnables (cs35AspEnForAmp ampIdx)
  let wP1 ← cs35Write32 ampIdx cs35RegPwrCtrl1 cs35PwrCtrl1GlobalEn
  if wSrc != 1 || wSp != 1 || wP1 != 1 then return 0
  delayMs 2
  let wV ← cs35Write32 ampIdx cs35RegAmpDigVol volRegCode
  let wM ← cs35Write32 ampIdx cs35RegAmpOutMute 0
  if wV != 1 || wM != 1 then return 0
  return ((1 : UInt64) <<< 32) ||| (ampIdx <<< 16) ||| (volRegCode &&& 0xFFFF)

/-- Read-only diagnostic readout of `IRQ1_STATUS1 (0x10010)` and `PWR_CTRL2 (0x2018)`.
    Returns `(irq1Status1_32 <<< 32) | pwrCtrl2_32` on success, or `0xFFFFFFFFFFFFFFFF` on error. -/
def audioDiagRegs (ampIdx : UInt64) : BaseIO UInt64 := do
  if ampIdx > 1 then return 0xFFFFFFFFFFFFFFFF
  let p2 ← cs35Read32 ampIdx cs35RegPwrCtrl2
  let i1 ← cs35Read32 ampIdx cs35RegIrq1Status1
  if (p2 >>> 32) != 1 || (i1 >>> 32) != 1 then return 0xFFFFFFFFFFFFFFFF
  return ((i1 &&& 0xFFFFFFFF) <<< 32) ||| (p2 &&& 0xFFFFFFFF)

/-- Exact `snd-soc-cs35l41.ko:cs35l41_irq` fault mask (`AMP_SHORT_ERR` + boost faults).
    Normal status bits (e.g. `PUP_DONE`/`PDN_DONE`) are NOT faults. -/
def cs35DiagHasFault (diag : UInt64) : Bool :=
  diag == 0xFFFFFFFFFFFFFFFF || (((diag >>> 32) &&& 0x800281C0) != 0)

/-- Safety-locked opt-in speaker chime window (boot default remains strictly MUTED `0xA678`):
    - Hard-caps `durationMs ∈ [1, 500]` and `volRegCode <= -24 dB` (`0xBA00`).
    - Requires CS35L41 PLL locked to live AoC BCLK (`0x0510` for 6.144 MHz / `0x0430` for 3.072 MHz).
    - **Unconditionally auto-mutes** back to `0xA678` / `AMP_OUT_MUTE=0x10` / `ASP_ENABLES1=0` /
      `GLOBAL_EN=0` before returning (even on mid-window error!) and verifies readback.
    Returns `(1 <<< 32) | (durationMs <<< 16) | (volRegCode & 0xFFFF)` on clean play+re-mute, else `0`. -/
def audioPlayChimeWindow (ampIdx durationMs volRegCode : UInt64) : BaseIO UInt64 := do
  if ampIdx > 1 || durationMs == 0 || durationMs > 500 then return 0
  let v := if volRegCode == 0 then cs35AmpDigVolNeg24dB else volRegCode
  if !isSafeChimeVolCode v then return 0
  let en ← audioSetPlaybackEnable ampIdx 1 v
  if (en >>> 32) == 1 then
    delayMs durationMs
  let mutOk ← audioSetPlaybackEnable ampIdx 0 0
  if (en >>> 32) != 1 || (mutOk >>> 32) != 1 then return 0
  let rbV ← cs35Read32 ampIdx cs35RegAmpDigVol
  let rbM ← cs35Read32 ampIdx cs35RegAmpOutMute
  if (rbV >>> 32) != 1 || (rbV &&& 0xFFFF) != cs35AmpDigVolMute ||
     (rbM >>> 32) != 1 || (rbM &&& cs35AmpOutMuteBit) == 0 then
    return 0
  return ((1 : UInt64) <<< 32) ||| (durationMs <<< 16) ||| (v &&& 0xFFFF)

/-! ## 7. Zero-AoC Safe Haptics & Acoustic DTMF / Ringtone Engine (CS40L26A over `hsi2c_9@10C90000`) -/

private def enablePeric1Usi9Clks : BaseIO Unit := do
  let mux0 ← hwRead32 cmuPeric1MuxUsi9
  hwWrite32 cmuPeric1MuxUsi9 (mux0 &&& 0xFFFFFFEF)
  waitCmuNotBusy cmuPeric1MuxUsi9 10000
  let div0 ← hwRead32 cmuPeric1DivUsi9
  hwWrite32 cmuPeric1DivUsi9 (div0 &&& 0xEFFFFFF0)
  waitCmuNotBusy cmuPeric1DivUsi9 10000
  cmuUngate cmuPeric1GatIpclk
  cmuUngate cmuPeric1GatPclk
  cmuUngate cmuPeric1GatRst
  let qch0 ← hwRead32 cmuPeric1QchUsi9
  hwWrite32 cmuPeric1QchUsi9 ((qch0 &&& 0xFFFFFFFC) ||| 0x00000002)

private def setupHsi2c9Bus : BaseIO Unit := do
  enablePeric1Usi9Clks
  let con0 ← hwRead32 gpioGpp19Con
  hwWrite32 gpioGpp19Con ((con0 &&& 0xFF00FFFF) ||| 0x00220000)
  let pud0 ← hwRead32 gpioGpp19Pud
  hwWrite32 gpioGpp19Pud (pud0 &&& 0xFFFFF0FF)
  let sys0 ← hwRead32 sysregPeric1Usi9
  hwWrite32 sysregPeric1Usi9 ((sys0 &&& 0xFFFFFFF8) ||| 0x00000004)
  hwWrite32 (hsi2c9Base + regUsiCon) 0
  let ctl0 ← hwRead32 (hsi2c9Base + regI2cCtl)
  hwWrite32 (hsi2c9Base + regI2cCtl) (ctl0 ||| 0x80000000)
  hwWrite32 (hsi2c9Base + regI2cCtl) (ctl0 &&& 0x7FFFFFFF)
  let fs3 ← hwRead32 (hsi2c9Base + regI2cTimingFs3)
  hwWrite32 (hsi2c9Base + regI2cTimingFs3) ((fs3 &&& 0xFF00FFFF) ||| 0x00030000)
  let fs2 ← hwRead32 (hsi2c9Base + regI2cTimingFs2)
  hwWrite32 (hsi2c9Base + regI2cTimingFs2) ((fs2 &&& 0xFFFFFF00) ||| 0x000000E0)
  let fs1 ← hwRead32 (hsi2c9Base + regI2cTimingFs1)
  hwWrite32 (hsi2c9Base + regI2cTimingFs1) ((fs1 &&& 0xFF00FFFF) ||| 0x00F00000)
  hwWrite32 (hsi2c9Base + regI2cTrailingCtl) 0x00FFFFFF
  let tmo ← hwRead32 (hsi2c9Base + regI2cTimeout)
  hwWrite32 (hsi2c9Base + regI2cTimeout) (tmo &&& 0x7FFFFFFF)
  hwWrite32 (hsi2c9Base + regI2cCtl) 0x00000009
  let conf0 ← hwRead32 (hsi2c9Base + regI2cConf)
  hwWrite32 (hsi2c9Base + regI2cConf) (conf0 ||| 0x80000000)

private def haptResetPulse : BaseIO Unit := do
  let con ← hwRead32 gpioGph2Con
  hwWrite32 gpioGph2Con (rmwGph2Pin3Con con.toUInt64).toUInt32
  let dat0 ← hwRead32 gpioGph2Dat
  hwWrite32 gpioGph2Dat (rmwGph2Pin3Dat dat0.toUInt64 0).toUInt32
  delayMs 2
  let dat1 ← hwRead32 gpioGph2Dat
  hwWrite32 gpioGph2Dat (rmwGph2Pin3Dat dat1.toUInt64 1).toUInt32
  delayMs 8

private partial def pollI2cTransDoneOn (base : UInt64) (fuel : UInt32) : BaseIO UInt32 := do
  if fuel == 0 then return 0
  let st ← hwRead32 (base + regI2cIntStat)
  if (st &&& 0x0F80) != 0 then
    hwWrite32 (base + regI2cIntStat) st
    return st
  else
    pollI2cTransDoneOn base (fuel - 1)

private partial def pollI2cRxByteOn (base : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let fs ← hwRead32 (base + regI2cFifoStat)
  if (fs &&& ((1 : UInt32) <<< 24)) == 0 then
    let b ← hwRead32 (base + regI2cRxData)
    return ((1 : UInt64) <<< 8) ||| (b &&& 0xFF).toUInt64
  else
    pollI2cRxByteOn base (fuel - 1)

private partial def drainI2cRxFifoOn (base : UInt64) (fuel : UInt32) : BaseIO Unit := do
  if fuel == 0 then return ()
  let fs ← hwRead32 (base + regI2cFifoStat)
  if (fs &&& ((1 : UInt32) <<< 24)) == 0 then
    let _ ← hwRead32 (base + regI2cRxData)
    drainI2cRxFifoOn base (fuel - 1)

private def pollI2cTransDone (fuel : UInt32) : BaseIO UInt32 := pollI2cTransDoneOn hsi2c9Base fuel
private def pollI2cRxByte (fuel : UInt32) : BaseIO UInt64 := pollI2cRxByteOn hsi2c9Base fuel
private def drainI2cRxFifo (fuel : UInt32) : BaseIO Unit := drainI2cRxFifoOn hsi2c9Base fuel

private def hsi2cResetCtrlOn (base : UInt64) : BaseIO Unit := do
  hwWrite32 (base + regUsiCon) 0
  let ctl0 ← hwRead32 (base + regI2cCtl)
  hwWrite32 (base + regI2cCtl) (ctl0 ||| 0x80000000)
  hwWrite32 (base + regI2cCtl) (ctl0 &&& 0x7FFFFFFF)
  let fs3 ← hwRead32 (base + regI2cTimingFs3)
  hwWrite32 (base + regI2cTimingFs3) ((fs3 &&& 0xFF00FFFF) ||| 0x00030000)
  let fs2 ← hwRead32 (base + regI2cTimingFs2)
  hwWrite32 (base + regI2cTimingFs2) ((fs2 &&& 0xFFFFFF00) ||| 0x000000E0)
  let fs1 ← hwRead32 (base + regI2cTimingFs1)
  hwWrite32 (base + regI2cTimingFs1) ((fs1 &&& 0xFF00FFFF) ||| 0x00F00000)
  hwWrite32 (base + regI2cTrailingCtl) 0x00FFFFFF
  let tmo ← hwRead32 (base + regI2cTimeout)
  hwWrite32 (base + regI2cTimeout) (tmo &&& 0x7FFFFFFF)
  hwWrite32 (base + regI2cCtl) 0x00000009
  let conf0 ← hwRead32 (base + regI2cConf)
  hwWrite32 (base + regI2cConf) (conf0 ||| 0x80000000)

private def hsi2cWriteBytesOn (base addr : UInt64) (bs : @& ByteArray) : BaseIO UInt64 := do
  if bs.size == 0 || bs.size > 16 then return 0
  let st0 ← hwRead32 (base + regI2cIntStat)
  hwWrite32 (base + regI2cIntStat) st0
  drainI2cRxFifoOn base 64
  hwWrite32 (base + regI2cAddr) ((addr &&& 0x7F) <<< 10).toUInt32
  hwWrite32 (base + regI2cFifoCtl) 0x00010013
  let ctl0 ← hwRead32 (base + regI2cCtl)
  hwWrite32 (base + regI2cCtl) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089)
  let conf0 ← hwRead32 (base + regI2cConf)
  hwWrite32 (base + regI2cConf) (conf0 ||| 0x80000000)
  hwWrite32 (base + regI2cIntEn) 0x0FC3
  hwWrite32 (base + regI2cAutoConf) (0x80020000 ||| bs.size.toUInt32)
  for h : i in [:bs.size] do
    hwWrite32 (base + regI2cTxData) bs[i].toUInt32
  let stTx ← pollI2cTransDoneOn base 250000
  hwWrite32 (base + regI2cIntEn) 0
  if (stTx &&& 0x0080) != 0 then
    return ((1 : UInt64) <<< 32) ||| 1
  let ts ← hwRead32 (base + regI2cTransStat)
  return (0x30000000 : UInt64) ||| ((ts.toUInt64 &&& 0x0FFF) <<< 16) ||| (stTx.toUInt64 &&& 0xFFFF)

private def hsi2cWriteReadByteOn (base addr reg8 : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (base + regI2cIntStat)
  hwWrite32 (base + regI2cIntStat) st0
  drainI2cRxFifoOn base 64
  hwWrite32 (base + regI2cAddr) ((addr &&& 0x7F) <<< 10).toUInt32
  hwWrite32 (base + regI2cFifoCtl) 0x00010013
  let ctl0 ← hwRead32 (base + regI2cCtl)
  hwWrite32 (base + regI2cCtl) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089)
  let conf0 ← hwRead32 (base + regI2cConf)
  hwWrite32 (base + regI2cConf) (conf0 ||| 0x80000000)
  hwWrite32 (base + regI2cIntEn) 0x0FC3
  hwWrite32 (base + regI2cAutoConf) (0x80000000 ||| 1)
  hwWrite32 (base + regI2cTxData) (reg8 &&& 0xFF).toUInt32
  let stTx ← pollI2cTransDoneOn base 250000
  if (stTx &&& 0x0080) == 0 then
    let ts ← hwRead32 (base + regI2cTransStat)
    hwWrite32 (base + regI2cIntEn) 0
    return (0x10000000 : UInt64) ||| ((ts.toUInt64 &&& 0x0FFF) <<< 16) ||| (stTx.toUInt64 &&& 0xFFFF)
  hwWrite32 (base + regI2cCtl) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000049)
  hwWrite32 (base + regI2cAutoConf) (0x80030000 ||| 1)
  let r0 ← pollI2cRxByteOn base 250000
  let _ ← pollI2cTransDoneOn base 250000
  hwWrite32 (base + regI2cIntEn) 0
  if (r0 >>> 8) == 1 then
    return ((1 : UInt64) <<< 32) ||| (r0 &&& 0xFF)
  let ts ← hwRead32 (base + regI2cTransStat)
  return (0x20000000 : UInt64) ||| (ts.toUInt64 &&& 0xFFFF)

def cs40l26Read32 (reg : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (hsi2c9Base + regI2cIntStat)
  hwWrite32 (hsi2c9Base + regI2cIntStat) st0
  drainI2cRxFifo 64
  hwWrite32 (hsi2c9Base + regI2cAddr) ((cs40l26I2cAddr &&& 0x7F) <<< 10).toUInt32
  hwWrite32 (hsi2c9Base + regI2cFifoCtl) 0x00010013
  let ctl0 ← hwRead32 (hsi2c9Base + regI2cCtl)
  hwWrite32 (hsi2c9Base + regI2cCtl) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089)
  let conf0 ← hwRead32 (hsi2c9Base + regI2cConf)
  hwWrite32 (hsi2c9Base + regI2cConf) (conf0 ||| 0x80000000)
  hwWrite32 (hsi2c9Base + regI2cIntEn) 0x0FC3
  hwWrite32 (hsi2c9Base + regI2cAutoConf) (0x80000000 ||| 4)
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 0).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 1).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 2).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 3).toUInt32
  let stTx ← pollI2cTransDone 250000
  if (stTx &&& 0x0080) == 0 then
    let ts ← hwRead32 (hsi2c9Base + regI2cTransStat)
    hwWrite32 (hsi2c9Base + regI2cIntEn) 0
    return (0x10000000 : UInt64) ||| ((ts.toUInt64 &&& 0x0FFF) <<< 16) ||| (stTx.toUInt64 &&& 0xFFFF)
  hwWrite32 (hsi2c9Base + regI2cCtl) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000049)
  hwWrite32 (hsi2c9Base + regI2cAutoConf) (0x80030000 ||| 4)
  let r0 ← pollI2cRxByte 250000
  let r1 ← pollI2cRxByte 250000
  let r2 ← pollI2cRxByte 250000
  let r3 ← pollI2cRxByte 250000
  let _ ← pollI2cTransDone 250000
  hwWrite32 (hsi2c9Base + regI2cIntEn) 0
  if (r0 >>> 8) == 1 && (r1 >>> 8) == 1 && (r2 >>> 8) == 1 && (r3 >>> 8) == 1 then
    let val32 := packBe32 (r0 &&& 0xFF) (r1 &&& 0xFF) (r2 &&& 0xFF) (r3 &&& 0xFF)
    return ((1 : UInt64) <<< 32) ||| val32
  else
    let ts ← hwRead32 (hsi2c9Base + regI2cTransStat)
    return (0x20000000 : UInt64) ||| (ts.toUInt64 &&& 0xFFFF)

def cs40l26Write32 (reg val : UInt64) : BaseIO UInt64 := do
  let st0 ← hwRead32 (hsi2c9Base + regI2cIntStat)
  hwWrite32 (hsi2c9Base + regI2cIntStat) st0
  drainI2cRxFifo 64
  hwWrite32 (hsi2c9Base + regI2cAddr) ((cs40l26I2cAddr &&& 0x7F) <<< 10).toUInt32
  hwWrite32 (hsi2c9Base + regI2cFifoCtl) 0x00010013
  let ctl0 ← hwRead32 (hsi2c9Base + regI2cCtl)
  hwWrite32 (hsi2c9Base + regI2cCtl) ((ctl0 &&& 0xFFFFFF3F) ||| 0x00000089)
  let conf0 ← hwRead32 (hsi2c9Base + regI2cConf)
  hwWrite32 (hsi2c9Base + regI2cConf) (conf0 ||| 0x80000000)
  hwWrite32 (hsi2c9Base + regI2cIntEn) 0x0FC3
  hwWrite32 (hsi2c9Base + regI2cAutoConf) (0x80020000 ||| 8)
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 0).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 1).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 2).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 reg 3).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 val 0).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 val 1).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 val 2).toUInt32
  hwWrite32 (hsi2c9Base + regI2cTxData) (beByte32 val 3).toUInt32
  let stTx ← pollI2cTransDone 250000
  hwWrite32 (hsi2c9Base + regI2cIntEn) 0
  if (stTx &&& 0x0080) != 0 then
    return ((1 : UInt64) <<< 32) ||| 1
  else
    let ts ← hwRead32 (hsi2c9Base + regI2cTransStat)
    return (0x30000000 : UInt64) ||| ((ts.toUInt64 &&& 0x0FFF) <<< 16) ||| (stTx.toUInt64 &&& 0xFFFF)

private partial def cs40l26DspRead (reg : UInt64) (attempts : UInt32) : BaseIO UInt64 := do
  let r ← cs40l26Read32 reg
  if (r >>> 32) == 1 || attempts <= 1 then return r
  delayMs 1
  cs40l26DspRead reg (attempts - 1)

private partial def cs40l26DspWrite (reg val : UInt64) (attempts : UInt32) : BaseIO UInt64 := do
  let r ← cs40l26Write32 reg val
  if (r >>> 32) == 1 || attempts <= 1 then return r
  delayMs 1
  cs40l26DspWrite reg val (attempts - 1)

private partial def pollCs40l26MboxAck (attempts : UInt32) : BaseIO UInt64 := do
  let r ← cs40l26DspRead cs40l26Mbox1 3
  if (r >>> 32) == 0 then return r
  if (r &&& 0xFFFFFFFF) == 0 then return ((1 : UInt64) <<< 32) ||| 1
  if attempts <= 1 then return (0x40000000 : UInt64) ||| (r &&& 0x0FFFFFFF)
  delayMs 1
  pollCs40l26MboxAck (attempts - 1)

private def cs40l26MailboxWrite (cmd : UInt64) : BaseIO UInt64 := do
  let w ← cs40l26DspWrite cs40l26Mbox1 cmd 5
  if (w >>> 32) == 0 then return w
  pollCs40l26MboxAck 40

/-- Safely initializes `CS40L26A@0x43` (`hsi2c_9@10C90000`) in ROM-DSP mode on both `stallion` & `komodo`:
    resets `gph2-3` (preserving `gph2-1`), configures open-loop PLL, checks `DEVID`/`REVID`,
    sets `SPK_DEFAULT_HIZ=1` (no idle LRA twitch!), wakes ROM DSP via `PREVENT_HIBER`, verifies
    `HALO_STATE==2`, applies soft `VP` boost + `1.2 A` peak, and sends `STOP_PLAYBACK`. -/
def hapticsInit : BaseIO UInt64 := do
  hapticsReadyRef.set false
  setupHsi2c9Bus
  haptResetPulse
  let rRef ← cs40l26DspRead cs40l26RegRefclkIn 5
  if (rRef >>> 32) == 0 then return rRef
  let wRef ← cs40l26DspWrite cs40l26RegRefclkIn ((rRef &&& 0xFFFFFFFF) ||| 0x00000800) 5
  if (wRef >>> 32) == 0 then return wRef
  let rDev ← cs40l26DspRead cs40l26RegDevid 5
  if (rDev >>> 32) == 0 then return rDev
  let devid := rDev &&& 0x00FFFFFF
  if !isValidCs40l26DevId devid then
    return (0x50000000 : UInt64) ||| devid
  let rRev ← cs40l26DspRead cs40l26RegRevid 5
  if (rRev >>> 32) == 0 then return rRev
  let revid := rRev &&& 0xFF
  let rHiz ← cs40l26DspRead cs40l26RegTstDacMsm 5
  if (rHiz >>> 32) == 1 then
    let _ ← cs40l26DspWrite cs40l26RegTstDacMsm ((rHiz &&& 0xFFFFFFFF) ||| 0x10000000) 3
  let rWake ← cs40l26MailboxWrite cs40l26MboxPreventHib
  if (rWake >>> 32) == 0 then return rWake
  let rHalo ← cs40l26DspRead (cs40l26HaloRegForRev revid) 5
  if (rHalo >>> 32) == 0 then return rHalo
  if (rHalo &&& 0xFFFFFFFF) != 2 then
    return (0x60000000 : UInt64) ||| (rHalo &&& 0x0FFFFFFF)
  let rDcm ← cs40l26DspRead cs40l26RegBstDcmCtl 3
  if (rDcm >>> 32) == 1 then
    let _ ← cs40l26DspWrite cs40l26RegBstDcmCtl ((rDcm &&& 0xFFFFFFFF) &&& 0xFFFFFFFE) 3
  let _ ← cs40l26DspWrite cs40l26RegBstIpkCtl cs40l26Ipk1200mA 3
  let _ ← cs40l26DspWrite cs40l26RegVbstCtl1 cs40l26VbstVpBypass 3
  let rVbst2 ← cs40l26DspRead cs40l26RegVbstCtl2 3
  if (rVbst2 >>> 32) == 1 then
    let _ ← cs40l26DspWrite cs40l26RegVbstCtl2 ((rVbst2 &&& 0xFFFFFFFF) ||| 0x00000004) 3
  let _ ← cs40l26MailboxWrite cs40l26MboxStop
  hapticsReadyRef.set true
  return ((1 : UInt64) <<< 32) ||| (devid <<< 8) ||| revid

/-- Sends a mailbox command to `CS40L26A@0x43` only if `hapticsInit` has succeeded. -/
private def cs40l26MboxTrigger (cmd : UInt64) : BaseIO UInt64 := do
  if !(← hapticsReadyRef.get) then return 0
  let r ← cs40l26MailboxWrite cmd
  if (r >>> 32) == 1 then return 1 else return 0

/-- Plays tactile/LRA-buzz DTMF keypad feedback for dialer key `0..11` (`0..9`, `*`, `#`)
    via `CS40L26A` haptics (`hsi2c_9@10C90000`) — NOT the speaker amps.
    Returns `(1 <<< 32) | ((highHz <<< 16) | lowHz)` on I2C ACK, or `0` if uninitialized/NACK. -/
def audioDtmfTone (key : UInt64) : BaseIO UInt64 := do
  if !(← hapticsReadyRef.get) then return 0
  let freqs := dtmfFreqs key
  if freqs == 0 then return 0
  let romIdx := romCueForDtmfKey key
  let ok ← cs40l26MboxTrigger (cs40l26RomBase ||| romIdx)
  if ok == 1 then
    delayMs 12
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    return ((1 : UInt64) <<< 32) ||| freqs
  else
    return 0

/-- Plays a gentle tactile/LRA-buzz ringtone cadence via `CS40L26A` haptics:
    - `pattern == 0` : Incoming Call Ring (brief ROM pulse pairs with active brake)
    - `pattern == 1` : Beeper / SMS Chime (crisp gentle double-tick)
    - `pattern == 2` : Urgent Alarm (3 short ROM pulses) -/
def audioRingtone (pattern : UInt64) : BaseIO UInt64 := do
  if !(← hapticsReadyRef.get) then return 0
  if pattern == 1 then
    let ok0 ← cs40l26MboxTrigger (cs40l26RomBase ||| 1)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    delayMs 60
    let ok1 ← cs40l26MboxTrigger (cs40l26RomBase ||| 2)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    if ok0 == 1 || ok1 == 1 then return ((1 : UInt64) <<< 32) ||| 1 else return 0
  else if pattern == 2 then
    let ok0 ← cs40l26MboxTrigger (cs40l26RomBase ||| 2)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    delayMs 110
    let _ ← cs40l26MboxTrigger (cs40l26RomBase ||| 2)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    delayMs 110
    let ok1 ← cs40l26MboxTrigger (cs40l26RomBase ||| 2)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    if ok0 == 1 || ok1 == 1 then return ((1 : UInt64) <<< 32) ||| 2 else return 0
  else
    let ok0 ← cs40l26MboxTrigger (cs40l26RomBase ||| 1)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    delayMs 110
    let _ ← cs40l26MboxTrigger (cs40l26RomBase ||| 2)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    delayMs 160
    let ok1 ← cs40l26MboxTrigger (cs40l26RomBase ||| 1)
    delayMs 20
    let _ ← cs40l26MboxTrigger cs40l26MboxStop
    if ok0 == 1 || ok1 == 1 then return ((1 : UInt64) <<< 32) else return 0


/-! ## 8. Pixel 10a (`stallion`) Dual TI `TAS2572` Smart PA Driver (`hsi2c_19@111F0000`, `0x48` & `0x49`) -/

private def enableHsi2c19Bus : BaseIO Unit := do
  let mux0 ← hwRead32 cmuHsi0MuxUsi4
  hwWrite32 cmuHsi0MuxUsi4 ((mux0 &&& 0xEFFFFFFE) ||| 0x00000001)
  waitCmuNotBusy cmuHsi0MuxUsi4 10000
  cmuUngate cmuHsi0GatUsi4
  let div0 ← hwRead32 cmuHsi0DivUsi4
  hwWrite32 cmuHsi0DivUsi4 (div0 &&& 0xEFFFFFF0)
  waitCmuNotBusy cmuHsi0DivUsi4 10000
  cmuUngate cmuHsi0GatIpUsi4
  cmuUngate cmuHsi0GatPcUsi4
  let qch0 ← hwRead32 cmuHsi0QchUsi4
  hwWrite32 cmuHsi0QchUsi4 ((qch0 &&& 0xFFFFFFFC) ||| 0x00000002)
  let sys0 ← hwRead32 sysregHsi0Usi4
  hwWrite32 sysregHsi0Usi4 ((sys0 &&& 0xFFFFFFF8) ||| 0x00000004)
  hsi2cResetCtrlOn hsi2c19Base

private def tas25xxHwReset : BaseIO Unit := do
  let p6c ← hwRead32 gpioGpp6Con
  hwWrite32 gpioGpp6Con (rmwGpp6Pin3Con p6c.toUInt64).toUInt32
  let h2c ← hwRead32 gpioGph2Con
  hwWrite32 gpioGph2Con (rmwGph2Pin1Con h2c.toUInt64).toUInt32
  let p6d0 ← hwRead32 gpioGpp6Dat
  hwWrite32 gpioGpp6Dat (rmwGpp6Pin3Dat p6d0.toUInt64 0).toUInt32
  let h2d0 ← hwRead32 gpioGph2Dat
  hwWrite32 gpioGph2Dat (rmwGph2Pin1Dat h2d0.toUInt64 0).toUInt32
  delayMs 20
  let p6d1 ← hwRead32 gpioGpp6Dat
  hwWrite32 gpioGpp6Dat (rmwGpp6Pin3Dat p6d1.toUInt64 1).toUInt32
  let h2d1 ← hwRead32 gpioGph2Dat
  hwWrite32 gpioGph2Dat (rmwGph2Pin1Dat h2d1.toUInt64 1).toUInt32
  delayMs 20

private def tas25xxWriteRawPair (addr reg val : UInt64) : BaseIO UInt64 :=
  let bs := ((ByteArray.emptyWithCapacity 2).push (reg &&& 0xFF).toUInt8).push (val &&& 0xFF).toUInt8
  hsi2cWriteBytesOn hsi2c19Base addr bs

private def tas25xxSelectBookPage (addr book page : UInt64) : BaseIO UInt64 := do
  if book != 0 then
    let r0 ← tas25xxWriteRawPair addr tas25xxRegPageSel 0
    if (r0 >>> 32) != 1 then return r0
    let r1 ← tas25xxWriteRawPair addr tas25xxRegBookSel book
    if (r1 >>> 32) != 1 then return r1
  tas25xxWriteRawPair addr tas25xxRegPageSel page

private def tas25xxRestoreBook0 (addr book : UInt64) : BaseIO Unit := do
  if book != 0 then
    let _ ← tas25xxWriteRawPair addr tas25xxRegPageSel 0
    let _ ← tas25xxWriteRawPair addr tas25xxRegBookSel 0

def tas25xxReadByte (ch reg32 : UInt64) : BaseIO UInt64 := do
  let addr := tas25xxAddrForCh ch
  if addr == 0 then return 0
  let book := tas25xxBookOf reg32
  let page := tas25xxPageOf reg32
  let off  := tas25xxOffOf reg32
  let s ← tas25xxSelectBookPage addr book page
  if (s >>> 32) != 1 then return s
  let r ← hsi2cWriteReadByteOn hsi2c19Base addr off
  tas25xxRestoreBook0 addr book
  return r

def tas25xxWriteByte (ch reg32 val8 : UInt64) : BaseIO UInt64 := do
  let addr := tas25xxAddrForCh ch
  if addr == 0 then return 0
  let book := tas25xxBookOf reg32
  let page := tas25xxPageOf reg32
  let off  := tas25xxOffOf reg32
  let s ← tas25xxSelectBookPage addr book page
  if (s >>> 32) != 1 then return s
  let r ← tas25xxWriteRawPair addr off val8
  tas25xxRestoreBook0 addr book
  return r

def tas25xxRmwByte (ch reg32 mask8 val8 : UInt64) : BaseIO UInt64 := do
  let curR ← tas25xxReadByte ch reg32
  if (curR >>> 32) != 1 then return curR
  let cur := curR &&& 0xFF
  let nxt := (cur &&& (0xFF ^^^ (mask8 &&& 0xFF))) ||| (val8 &&& mask8 &&& 0xFF)
  tas25xxWriteByte ch reg32 nxt

def tas25xxWriteBlk4 (ch reg32 w32 : UInt64) : BaseIO UInt64 := do
  let addr := tas25xxAddrForCh ch
  if addr == 0 then return 0
  let book := tas25xxBookOf reg32
  let page := tas25xxPageOf reg32
  let off  := tas25xxOffOf reg32
  let s ← tas25xxSelectBookPage addr book page
  if (s >>> 32) != 1 then return s
  let bs :=
    (((((ByteArray.emptyWithCapacity 5).push off.toUInt8).push ((w32 >>> 24) &&& 0xFF).toUInt8).push
      ((w32 >>> 16) &&& 0xFF).toUInt8).push ((w32 >>> 8) &&& 0xFF).toUInt8).push (w32 &&& 0xFF).toUInt8
  let r ← hsi2cWriteBytesOn hsi2c19Base addr bs
  tas25xxRestoreBook0 addr book
  return r

private def tas25xxInitOne (ch : UInt64) : BaseIO UInt64 := do
  let revR ← tas25xxReadByte ch tas25xxRegRevId
  if (revR >>> 32) != 1 then return revR
  let _ ← tas25xxWriteByte ch tas25xxRegSwRst 0x01
  delayMs 20
  let _ ← tas25xxWriteByte ch 0x0B 0x02
  let _ ← tas25xxWriteByte ch 0x97 0x32
  let _ ← tas25xxWriteByte ch 0x3B 0xC5
  let _ ← tas25xxWriteByte ch 0x3A 0x02
  let _ ← tas25xxWriteByte ch 0xA8 0x0F
  let _ ← tas25xxWriteByte ch 0xA9 0x04
  let _ ← tas25xxWriteBlk4 ch 0x0208 0x436D9D00
  let _ ← tas25xxWriteBlk4 ch 0x020C 0x0015D800
  let _ ← tas25xxWriteBlk4 ch 0x021C 0x00168000
  let _ ← tas25xxWriteBlk4 ch 0x0278 0x00006600
  let _ ← tas25xxWriteBlk4 ch 0x01F4 0x00000000
  let _ ← tas25xxWriteBlk4 ch 0x0188 0x2B800000
  let _ ← tas25xxWriteByte ch 0x99 0x03
  let _ ← tas25xxWriteByte ch 0x8A 0x94
  let _ ← tas25xxWriteByte ch 0x04 0x84
  let _ ← tas25xxRmwByte ch 0x03 0xC0 0xC0
  -- 32-bit DSP_A 4-slot 48 kHz TDM (`stallion_tismartpa_driver_tuning.bin` + `mixer_paths.xml`)
  let _ ← tas25xxRmwByte ch tas25xxRegTdmCfg0 0xBF 0x80
  let chOff : UInt64 := if ch == 0 then 0x10 else 0x20
  let _ ← tas25xxRmwByte ch tas25xxRegTdmCfg1 0x3F (chOff ||| 0x0A)
  let _ ← tas25xxRmwByte ch tas25xxRegRxSlot0 0x0F (if ch == 0 then 0x00 else 0x01)
  let _ ← tas25xxRmwByte ch tas25xxRegTdmCfg4 0xF0 (if ch == 0 then 0x90 else 0x70)
  -- Boot default strictly MUTED (`PWR_CTL = 0x02`, DSP vol = 0)
  let _ ← tas25xxWriteBlk4 ch tas25xxRegDspVol tas25xxDigVolMute
  let _ ← tas25xxWriteByte ch tas25xxRegPwrCtl 0x02
  return ((1 : UInt64) <<< 32) ||| (revR &&& 0xFF)

/-- Probes & safely initializes dual `TAS2572` (`0x48` & `0x49` on `hsi2c_19@111F0000`) on `stallion`,
    leaving both speaker amps safely muted until a call activates.
    Returns `(onlineMask <<< 32) | ((rev0 & 0xFF) << 8) | (rev1 & 0xFF)` or diagnostic error. -/
def tas25xxInitStallion : BaseIO UInt64 := do
  enableHsi2c19Bus
  tas25xxHwReset
  let r0 ← tas25xxInitOne 0
  let r1 ← tas25xxInitOne 1
  let m0 : UInt64 := if (r0 >>> 32) == 1 then 1 else 0
  let m1 : UInt64 := if (r1 >>> 32) == 1 then 2 else 0
  let mask := m0 ||| m1
  tas25xxOnlineMaskRef.set mask
  if mask == 0 then
    return r0 &&& 0xFFFFFFFF
  return (mask <<< 32) ||| ((r0 &&& 0xFFFF) <<< 16) ||| (r1 &&& 0xFFFF)

/-- Enables or mutes initialized `stallion` `TAS2572` speaker amps with strict `<= music_17dB_stereo` cap.
    `activeMask` selects enabled channels (bit 0 = bottom `0x48`, bit 1 = top `0x49`; `3` = stereo speaker,
    `2` = top-only earpiece with bottom amp muted). -/
def tas25xxSetPlaybackEnable (enable digVol32 : UInt64) (activeMask : UInt64 := 3) : BaseIO UInt64 := do
  let mask ← tas25xxOnlineMaskRef.get
  if mask == 0 then return 0
  if enable == 0 then
    for ch in [(0 : UInt64), 1] do
      if (mask &&& ((1 : UInt64) <<< ch)) != 0 then
        let _ ← tas25xxWriteBlk4 ch tas25xxRegDspVol tas25xxDigVolMute
        let _ ← tas25xxWriteByte ch tas25xxRegPwrCtl 0x02
    return ((1 : UInt64) <<< 32) ||| mask
  let vol := if digVol32 == 0 then tas25xxDigVolCall else digVol32
  if !isSafeTas25xxGain 0x12 vol then return 0
  let mut enMask : UInt64 := 0
  for ch in [(0 : UInt64), 1] do
    let bit := (1 : UInt64) <<< ch
    if (mask &&& bit) != 0 then
      if (activeMask &&& bit) != 0 then
        let _ ← tas25xxRmwByte ch tas25xxRegAmpGain 0x3F 0x12
        let _ ← tas25xxWriteBlk4 ch tas25xxRegDspVol vol
        let _ ← tas25xxRmwByte ch tas25xxRegDigMute 0x40 0x00
        let _ ← tas25xxRmwByte ch tas25xxRegPwrCtl 0x03 0x00
        enMask := enMask ||| bit
      else
        let _ ← tas25xxWriteBlk4 ch tas25xxRegDspVol tas25xxDigVolMute
        let _ ← tas25xxWriteByte ch tas25xxRegPwrCtl 0x02
  delayMs 5
  if enMask == 0 then return 0
  return ((1 : UInt64) <<< 32) ||| enMask

/-- Packs live `TAS2572` diagnostic bytes:
    `[55:48]=INT_LIVE1(0x43) | [47:40]=INT_LIVE0(0x42) | [39:32]=RX_SLOT0(0x0A) | [31:24]=TDM_CFG1(0x09) | [23:16]=TDM_CFG0(0x08) | [15:8]=AMP_GAIN(0x07) | [7:0]=PWR_CTL(0x02)`. -/
def tas25xxDiagRegs (ch : UInt64) : BaseIO UInt64 := do
  let r02 ← tas25xxReadByte ch tas25xxRegPwrCtl
  let r07 ← tas25xxReadByte ch tas25xxRegAmpGain
  let r08 ← tas25xxReadByte ch tas25xxRegTdmCfg0
  let r09 ← tas25xxReadByte ch tas25xxRegTdmCfg1
  let r0a ← tas25xxReadByte ch tas25xxRegRxSlot0
  let r42 ← tas25xxReadByte ch 0x42
  let r43 ← tas25xxReadByte ch 0x43
  if (r02 >>> 32) != 1 then return 0xFFFFFFFFFFFFFFFF
  return ((r43 &&& 0xFF) <<< 48) ||| ((r42 &&& 0xFF) <<< 40) |||
         ((r0a &&& 0xFF) <<< 32) ||| ((r09 &&& 0xFF) <<< 24) |||
         ((r08 &&& 0xFF) <<< 16) ||| ((r07 &&& 0xFF) <<< 8) ||| (r02 &&& 0xFF)

/-- Uniform speaker playback enable/mute helper preserving `komodo` (`CS35L41`) & `stallion` (`TAS2572`).
    On `komodo`, locks both CS35L41 PLLs to live AoC `6.144 MHz` 4x32-bit 48 kHz TDM (`0x0510`) before
    unmuting at `-12 dB` (`0xBD00`) and fails closed (auto-mutes both) if any CS35L41 fault bit trips. -/
def setVoicePlaybackEnable (isStallion enable : Bool) : BaseIO UInt64 := do
  if isStallion then
    tas25xxSetPlaybackEnable (if enable then 1 else 0) tas25xxDigVolCall
  else if enable then
    let _ ← audioSetTdmConfig 0 48000 6144000 32 0
    let _ ← audioSetTdmConfig 1 48000 6144000 32 1
    let r0 ← audioSetPlaybackEnable 0 1 cs35AmpDigVolNeg12dB
    let r1 ← audioSetPlaybackEnable 1 1 cs35AmpDigVolNeg12dB
    let d0 ← audioDiagRegs 0
    let d1 ← audioDiagRegs 1
    if (r0 >>> 32) == 1 && (r1 >>> 32) == 1 && !cs35DiagHasFault d0 && !cs35DiagHasFault d1 then
      return ((1 : UInt64) <<< 32) ||| 3
    -- Fail closed: immediately mute BOTH CS35L41 amps on any lock/fault error!
    let _ ← audioSetPlaybackEnable 0 0 0
    let _ ← audioSetPlaybackEnable 1 0 0
    return 0
  else
    let _ ← audioSetPlaybackEnable 0 0 0
    let _ ← audioSetPlaybackEnable 1 0 0
    return ((1 : UInt64) <<< 32)

/-- Single-sink (`SINK_SPEAKER = 0`) earpiece vs speaker routing helper:
    - `enable == false`: mutes both smart amps and clears `hacAmpEnRef`.
    - `speakerMode == true`: enables both smart amps at safe call volume (`setVoicePlaybackEnable`).
    - `speakerMode == false` (earpiece): mutes bottom smart amp (`ampIdx = 0` / `ch = 0`) and drives
      only the top smart amp (`ampIdx = 1` / `ch = 1`) at reduced earpiece gain (`-24 dB` CS35L41 /
      `tas25xxDigVolEarpiece` TAS2572). Records optional `hacAmpEn` request (board GPIO remains safe). -/
def setVoiceRouteEnable (isStallion enable speakerMode : Bool) (hacAmpEn : Bool := false) : BaseIO UInt64 := do
  if !enable then
    hacAmpEnRef.set false
    return ← setVoicePlaybackEnable isStallion false
  if speakerMode then
    hacAmpEnRef.set false
    return ← setVoicePlaybackEnable isStallion true
  hacAmpEnRef.set hacAmpEn
  if isStallion then
    tas25xxSetPlaybackEnable 1 tas25xxDigVolEarpiece 0x2
  else
    let _ ← audioSetTdmConfig 1 48000 6144000 32 1
    let _ ← audioSetPlaybackEnable 0 0 0
    let r1 ← audioSetPlaybackEnable 1 1 cs35AmpDigVolEarpiece
    let d1 ← audioDiagRegs 1
    if (r1 >>> 32) == 1 && !cs35DiagHasFault d1 then
      return ((1 : UInt64) <<< 32) ||| 2
    let _ ← audioSetPlaybackEnable 0 0 0
    let _ ← audioSetPlaybackEnable 1 0 0
    return 0

def selfTestAudio (scratchBase : UInt64) : BaseIO Bool := do
  let safeOk := isSafeCs35VolCode 0xA678 && isSafeCs35VolCode 0xBA00 &&
                isSafeCs35VolCode 0xBD00 && isSafeCs35VolCode 0x8000 &&
                isSafeCs35VolCode cs35AmpDigVolEarpiece && isSafeChimeVolCode cs35AmpDigVolEarpiece &&
                !isSafeCs35VolCode 0x8001 && !isSafeCs35VolCode 0x0000
  let tasOk := tas25xxAddrForCh 0 == 0x48 && tas25xxAddrForCh 1 == 0x49 &&
               isSafeTas25xxGain 0x12 tas25xxDigVolCall &&
               isSafeTas25xxGain 0x12 tas25xxDigVolEarpiece &&
               tas25xxDigVolEarpiece < tas25xxDigVolCall &&
               !isSafeTas25xxGain 0x12 (tas25xxDigVolMax + 1)
  let dtmfOk := dtmfFreqs 1 == (((1209 : UInt64) <<< 16) ||| 697) &&
                dtmfFreqs 5 == (((1336 : UInt64) <<< 16) ||| 770) &&
                dtmfFreqs 0 == (((1336 : UInt64) <<< 16) ||| 941)
  let haptOk := isValidCs40l26DevId 0x0040A260 && !isValidCs40l26DevId 0 &&
                cs40l26HaloRegForRev 0xB2 == cs40l26RomHaloB2
  let ok := safeOk && tasOk && dtmfOk && haptOk
  SiloEl2.Console.puts scratchBase "QEMU Audio      : "
  if ok then SiloEl2.Console.println scratchBase "PASS (CS35L41/TAS2572 vol guard + CS40L26A)"
  else SiloEl2.Console.println scratchBase "FAIL"
  return ok

end Audio

end SiloEl2
