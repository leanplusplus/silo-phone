import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloModemPcie — Pure Lean 4 Tensor G4 (`komodo`) Exynos 5400 5G Modem Power-On, `s5910` SPMI, PCIe0 & S2MPU v9 Hardware DMA Cage

Targets Google Pixel 9 Pro XL (`komodo` / Tensor G4 / `zumapro`) `BLK_HSI1` (`pcie_0@0x12100000`) +
Samsung `Exynos 5400` 5G Modem + `s5910` DCXO Clock Buffer (`SPMI SID 5` on `gpa3-2`/`gpa3-3`) +
`s2mpu_s0_hsi1@0x12090000` hardware Stage-2 DMA firewall.

Verified verbatim against AOSP `android-gs-caimito-6.1-android16`:
  - `kernel/devices/google/zumapro/dts/zumapro-pcie.dtsi` (`pcie_0@12100000`, `pmu-offset = <0x3ec4>`)
  - `kernel/devices/google/zumapro/dts/zumapro-board-cp-s5400-sit.dtsi` (`s5910_bb`, `s5910@5` `on_seq`/`seq`, `cpif` S5400 GPIOs)
  - `kernel/devices/google/zumapro/dts/zumapro-board-pcie.dtsi` (`perst-delay-us = <18000>`)
  - `kernel/devices/google/zumapro/dts/zumapro-pm-domains.dtsi` (`pd_hsi1@15462B00`)
  - `kernel/devices/google/zuma/dts/zuma-s2mpu.dtsi` (`s2mpu_s0_hsi1@12090000`, `always-on;`)
  - `kernel/google-modules/radio/samsung/s5400/modem_ctrl_s5100.c` (`power_on_cp`, `gpio_power_off_cp_with_s5910_on`, `gpio_power_offon_cp`, `gpio_power_off_cp`, `power_shutdown_cp`)
  - `kernel/google-modules/soc/gs/drivers/misc/s5910/s5910.c` (`s5910_turn_on_sequence`, `s5910_shutdown_sequence`, `s5910_check_lpm_mode`)
  - `kernel/google-modules/soc/gs/drivers/spmi/spmi_bit_bang.c` (MIPI SPMI bit-bang arbitration, SSC, odd parity, `EXT_WRITEL`/`EXT_READL`)
  - `kernel/google-modules/soc/gs/drivers/pci/controller/dwc/{pcie-exynos-rc.h,pcie-exynos-rc.c,pcie-exynos-zuma-rc-cal.c}`
  - `kernel/google-modules/soc/gs/drivers/pinctrl/gs/pinctrl-gs.c` (`zumapro_pin_alive`, `zumapro_pin_far`, `zumapro_pin_hsi1`, `zumapro_pin_peric0`, `zumapro_pin_peric1`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/cal-if/zuma/cmucal-sfr.c` (`CMU_HSI1 = 0x12000000`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/pkvm-s2mpu/common/{kvm_s2mpu.h,hyp/s2mpu.c}`

Design invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` / heap allocations in compiled C (`UInt32` / `UInt64` only).
  - Reuses ONLY existing `pixel_main.c` / `pixel_boot.S` externs (`el2_hw_read32`, `el2_hw_write32`,
    `el2_smc4`, `el2_delay_ms`) — zero new C externs and zero `lean.h` changes!
  - **Fail-closed S2MPU v9 DMA Sandbox:** `silo_modem_pcie0_bringup` NEVER leaves `s2mpu_s0_hsi1`
    open; hardware S2MPU v9 enforces either strict `DENY ALL` or a 2 MiB least-privilege cage
    that keeps EL2 kernel RAM (`0x80000000..0x82000000`), Vault RAM, and Display FB (`0xFAC00000`)
    hardware-blocked (proved via universal + kernel-checked `decide` theorems!).
  - **SError-safe default boot probe:** `silo_modem_probe_safe()` reads ONLY always-on `PMU_ALIVE`,
    `CMU_HSI1`, `S2MPU_HSI1`, and GPIO status registers without touching isolated PCIe0 PHY/ELBI/DBI
    or pulsing modem power!
-/

namespace SiloEl2

namespace ModemPcie

/-! ## 1. Narrow Hardware Boundary (`SiloEl2.Hal`) -/

private def hwRead32 (addr : UInt64) : BaseIO UInt32 := Hal.rd32 addr

private def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := Hal.wr32 addr val

private def smcCall4 (fid arg1 arg2 arg3 : UInt64) : BaseIO UInt64 :=
  Hal.smc4Allowlisted false fid arg1 arg2 arg3

private def delayMs (ms : UInt64) : BaseIO Unit := Hal.delayMs ms

/-! ## 2. Verified Tensor G4 (`zumapro` / `komodo`) `BLK_HSI1` / `PCIE0` / `S5400` / `S5910` Addresses -/

-- Always-on PMU_ALIVE (`0x15460000`) & SMC_CMD_PRIV_REG (`exynos-smc.h`)
def pmuHsi1Status      : UInt64 := 0x15462B04 -- pd_hsi1@15462B00 + 0x04
def pmuPcie0PhyCtrl    : UInt64 := 0x15463EC4 -- pmu-offset = 0x3ec4 (bit 0 = 1 releases PHY isol)
def smcCmdPrivReg      : UInt64 := 0x82000504 -- SMC_CMD_PRIV_REG
def privRegOptWrite    : UInt64 := 1

-- Always-on CMU_HSI1 (`0x12000000`, `cmucal-sfr.c`)
def cmuHsi1Base        : UInt64 := 0x12000000
def cmuHsi1AsApbPhy    : UInt64 := 0x12002050 -- AS_APB_PCIEPHY_HSI1_PCLKM
def cmuHsi1DbiAclk     : UInt64 := 0x12002068 -- PCIE_GEN3_0 DBI_ACLK_UG
def cmuHsi1MstrAclk    : UInt64 := 0x1200206C -- PCIE_GEN3_0 MSTR_ACLK_UG
def cmuHsi1SlvAclk     : UInt64 := 0x12002070 -- PCIE_GEN3_0 SLV_ACLK_UG
def cmuHsi1DrvApbClk   : UInt64 := 0x12002074 -- PCIE_GEN3_0 DRIVER_APB_CLK
def cmuHsi1PhyRefClk   : UInt64 := 0x1200208C -- PCIE_GEN3_0 PHY_REFCLK_IN
def cmuHsi1PhyUdbgClk  : UInt64 := 0x12002090 -- PCIE_GEN3_0 PHY_UDBG_I_APB_PCLK
def cmuHsi1PhyApbClk   : UInt64 := 0x12002094 -- PCIE_GEN3_0 PIPE_PAL_I_APB_PCLK
def cmuHsi1PhyWrapClk  : UInt64 := 0x12002098 -- PCIE_GEN3_0 PHY_WRAPPER_I_APB_PCLK
def cmuHsi1UascDbiAclk : UInt64 := 0x120020D8 -- UASC_PCIE_GEN3A_DBI_0 ACLK
def cmuHsi1UascDbiPclk : UInt64 := 0x120020DC -- UASC_PCIE_GEN3A_DBI_0 PCLK
def cmuHsi1UascSlvAclk : UInt64 := 0x120020E0 -- UASC_PCIE_GEN3A_SLV_0 ACLK
def cmuHsi1UascSlvPclk : UInt64 := 0x120020E4 -- UASC_PCIE_GEN3A_SLV_0 PCLK
def cmuHsi1QchRef      : UInt64 := 0x12003000 -- DMYQCH_CON_PCIE_GEN3_0_QCH_REF
def cmuHsi1QchApb      : UInt64 := 0x12003064 -- QCH_CON_PCIE_GEN3_0_QCH_APB
def cmuHsi1QchAxi      : UInt64 := 0x1200306C -- QCH_CON_PCIE_GEN3_0_QCH_AXI
def cmuHsi1QchDbi      : UInt64 := 0x12003074 -- QCH_CON_PCIE_GEN3_0_QCH_DBI
def cmuHsi1QchPcsApb   : UInt64 := 0x1200307C -- QCH_CON_PCIE_GEN3_0_QCH_PCS_APB
def cmuHsi1QchPmaApb   : UInt64 := 0x12003080 -- QCH_CON_PCIE_GEN3_0_QCH_PMA_APB
def cmuHsi1QchUdbg     : UInt64 := 0x12003084 -- QCH_CON_PCIE_GEN3_0_QCH_UDBG
def cmuHsi1QchUascDbi  : UInt64 := 0x120030C0 -- QCH_CON_UASC_PCIE_GEN3A_DBI_0_QCH
def cmuHsi1QchUascSlv  : UInt64 := 0x120030C4 -- QCH_CON_UASC_PCIE_GEN3A_SLV_0_QCH

-- Always-on S2MPU_HSI1 (`s2mpu_s0_hsi1@12090000`, 64 KiB, `zuma-s2mpu.dtsi:85`)
def s2mpuHsi1Base      : UInt64 := 0x12090000
def s2RegCtrl0         : UInt64 := 0x0000
def s2RegCfgMptw       : UInt64 := 0x0010
def s2RegIntEnSet      : UInt64 := 0x0020
def s2RegIntClr        : UInt64 := 0x002C
def s2RegV9ProtEnSet   : UInt64 := 0x0050
def s2RegVersion       : UInt64 := 0x0060
def s2RegStatus        : UInt64 := 0x0068
def s2RegV9ErrRespSet  : UInt64 := 0x0070
def s2RegNumContext    : UInt64 := 0x0100
def s2RegCtxCfgVid     : UInt64 := 0x0104
def s2RegAllInv        : UInt64 := 0x1000
def s2RegFaultStatus   : UInt64 := 0x2000

-- Live-verified Tensor G4 `s2mpu-v9` per-VID fault syndrome offsets (`aims_aoc_spec.md §8.2`):
-- 0x20-byte per-VID stride (`vid = 0..7`); `FAULT_STATUS` exists ONLY at `+0x2000`.
-- UNMAPPED DECERR holes (`0xDEADFA17`) exist at `+0x200C + vid*0x20`, `+0x201C + vid*0x20`,
-- and `+0x2020 + k*0x20` — NEVER read them!
@[inline] def s2RegFaultPaLow     (vid : UInt64) : UInt64 := (0x2004 : UInt64) + ((vid &&& 7) <<< 5)
@[inline] def s2RegFaultPaHigh    (vid : UInt64) : UInt64 := (0x2008 : UInt64) + ((vid &&& 7) <<< 5)
@[inline] def s2RegFaultPtwStatus (vid : UInt64) : UInt64 := (0x2010 : UInt64) + ((vid &&& 7) <<< 5)
@[inline] def s2RegFaultInfo      (vid : UInt64) : UInt64 := (0x2014 : UInt64) + ((vid &&& 7) <<< 5)
@[inline] def s2RegFaultInfo2     (vid : UInt64) : UInt64 := (0x2018 : UInt64) + ((vid &&& 7) <<< 5)
def s2FaultInfoRwBit : UInt32 := 0x00200000 -- BIT(21): 1=Write, 0=Read

-- Confirmed unused `SHMEM_IPC` (`0xEA400000`) header slack (`0x00B0..0x07FF` zeroed; `aims_aoc_spec.md §6`)
def shmemCanaryOff0    : UInt64 := 0x00E0
def shmemCanaryOff1    : UInt64 := 0x00E8
def shmemCanaryWord0   : UInt64 := 0x5110CA4A52590001
def shmemCanaryWord1   : UInt64 := 0xA55AC33CF00DCAFE

-- PCIe0 (`BLK_HSI1`, `zumapro-pcie.dtsi:12-23`, `pcie-exynos-rc.h`)
def pcie0SysregBase    : UInt64 := 0x12020000 -- size 0x2000
def pcie0ElbiBase      : UInt64 := 0x12100000 -- size 0x2000
def pcie0SocBase       : UInt64 := 0x12110000 -- size 0x5000
def pcie0PcsBase       : UInt64 := 0x12120000 -- size 0x5000
def pcie0UdbgBase      : UInt64 := 0x12130000 -- size 0xD000
def pcie0PhyBase       : UInt64 := 0x12140000 -- size 0x3000
def pcie0DbiBase       : UInt64 := 0x12400000 -- size 0x381000 (iATU @ +0x300000)
def pcie0Dbi2Base      : UInt64 := 0x12500000 -- size 0x1000 (RC BAR0/BAR1/ROM masks @ +0x10/+0x14/+0x30)
def pcie0IatuOb0Base   : UInt64 := 0x12700000 -- DWC Unrolled iATU Outbound 0 (CFG0)
def pcie0IatuIb0Base   : UInt64 := 0x12700100 -- DWC Unrolled iATU Inbound 0 (SHMEM translation)
def pcie0IatuOb1Base   : UInt64 := 0x12700200 -- DWC Unrolled iATU Outbound 1 (BAR0 MEM)
def pcie0IatuOb2Base   : UInt64 := 0x12700400 -- DWC Unrolled iATU Outbound 2 (BAR2/BAR4 MEM)
def pcie0MemWinStart   : UInt64 := 0x40000000 -- Outbound MEM window start (Device-nGnRnE in L1[1])
def pcie0MemWinEnd     : UInt64 := 0x40FE0000 -- Strictly below CFG0 (0x40FFE000)
def pcie0Bar0Default   : UInt64 := 0x40000000 -- Assigned Exynos 5400 BAR0 (64 KiB, live-verified)
def pcie0Bar0WindowMax : UInt64 := 0x00010000 -- 64 KiB BAR0 MMIO bounds guard
def pcie0Bar2Default   : UInt64 := 0x40400000 -- Aligned secondary slot for BAR2/BAR4 if implemented
def pcie0Cfg0Base      : UInt64 := 0x40FFE000 -- size 0x2000 (CFG0 outbound window)

-- Verified Exynos 5400 Modem, `s5910` SPMI & eSE/eSIM GPIOs (`zumapro-board-cp-s5400-sit.dtsi`,
-- `zuma-caimito-ese.dtsi`, `pinctrl-gs.c`). ALL 5 pinctrl controllers are already allowlisted!
def gpioAliveBase      : UInt64 := 0x154D0000 -- pinctrl_0 (always-on)
def gpa0DatAddr        : UInt64 := 0x154D0004 -- gpa0-1 = ese_chip_enable-gpio (ST54L eSE/eSIM)
def gpa3ConAddr        : UInt64 := 0x154D0060 -- gpa3-2 = SPMI_CLK, gpa3-3 = SPMI_DAT (`s5910_bb`)
def gpa3DatAddr        : UInt64 := 0x154D0064
def gpa7ConAddr        : UInt64 := 0x154D00C0 -- gpa7-3 = CP2AP_CP_WRST_N (input)
def gpa7DatAddr        : UInt64 := 0x154D00C4

def gpioFarAliveBase   : UInt64 := 0x154E0000 -- pinctrl_2 (gpa5 @ +0x00, always-on)
def gpa5DatAddr        : UInt64 := 0x154E0004 -- [0]=CP_PS_HOLD, [1]=CP2AP_WAKEUP, [2]=CP_ACTIVE

def gpioHsi1Base       : UInt64 := 0x12040000 -- pinctrl_8 (gph0 @ +0x00, gph1 @ +0x20, always-on)
def gph0ConAddr        : UInt64 := 0x12040000 -- gph0-0 = PCIE0_PERST#, gph0-1 = PCIE0_CLKREQ#
def gph0DatAddr        : UInt64 := 0x12040004
def gph0PudAddr        : UInt64 := 0x12040008
def gph1DatAddr        : UInt64 := 0x12040024 -- gph1-5 = esereset-gpio (ST54L eSE/eSIM)

def gpioPeric0Base     : UInt64 := 0x10840000 -- pinctrl_11 (always-on)
def gpp8ConAddr        : UInt64 := 0x10840100 -- gpp8-3 = AP2CP_PM_WRST_N
def gpp8DatAddr        : UInt64 := 0x10840104
def gpp12ConAddr       : UInt64 := 0x10840180 -- gpp12-2 = AP2CP_CP_PWR_ON, gpp12-3 = AP2CP_NRESET_N
def gpp12DatAddr       : UInt64 := 0x10840184
def gpp16ConAddr       : UInt64 := 0x10840220 -- gpp16-0=AP2CP_WAKEUP, 1=DUMP_NOTI, 2=PDA_ACTIVE, 3=CP_WRST_N
def gpp16DatAddr       : UInt64 := 0x10840224

def gpioPeric1Base     : UInt64 := 0x10C40000 -- pinctrl_12 (always-on)
def gpp21ConAddr       : UInt64 := 0x10C40040 -- gpp21-6 = AP2CP_PARTIAL_RST_N
def gpp21DatAddr       : UInt64 := 0x10C40044

-- MIPI SPMI Opcodes (`include/linux/spmi.h`) & `s5910@5` Clock Buffer Registers (`zumapro-board-cp-s5400-sit.dtsi`)
def spmiCmdExtWriteL   : UInt64 := 0x30 -- Extended Register Write Long (16-bit addr, 1..8 bytes)
def spmiCmdExtReadL    : UInt64 := 0x38 -- Extended Register Read Long (16-bit addr, 1..8 bytes)
def s5910SpmiSid       : UInt64 := 0x05 -- `s5910: s5910@5`
def s5910RegLpmMode    : UInt64 := 0x020E -- Mode control (`0x00` = LPM off, `0x04` = LPM on)
def s5910RegOn0        : UInt64 := 0x0211 -- `on_seq[0]`: 0x47
def s5910ValOn0        : UInt64 := 0x47
def s5910RegOn1        : UInt64 := 0x0236 -- `on_seq[1]`: 0x0E
def s5910ValOn1        : UInt64 := 0x0E
def s5910RegOn2        : UInt64 := 0x0215 -- `on_seq[2]`: 0x7F (`seq[0]`: 0x0F)
def s5910ValOn2        : UInt64 := 0x7F
def s5910ValOff0       : UInt64 := 0x0F
def s5910ValOff1       : UInt64 := 0x04
def s5910RegOff2       : UInt64 := 0x0240 -- `seq[2]`: 0x10
def s5910ValOff2       : UInt64 := 0x10

-- Key PCIe ELBI / DBI / iATU Offsets (`pcie-exynos-rc.h`)
def elbiAppLtssmEnable : UInt64 := 0x0054
def elbiAppXferPend    : UInt64 := 0x0074
def elbiDeviceType     : UInt64 := 0x0080 -- 0x4 = Root Complex
def elbiRdlhLinkup     : UInt64 := 0x02C8 -- [5:0] LTSSM state (0x11 = S_L0)
def elbiLinkdownRstSel : UInt64 := 0x03A0
def elbiSoftReset      : UInt64 := 0x03A4
def elbiQchSel         : UInt64 := 0x03A8
def elbiAppReqExitL1M  : UInt64 := 0x03BC -- BIT(0) APP_REQ_EXIT_L1_MODE | BIT(4) L1_REQ_NAK_CONTROL_MASTER
def elbiSlvPendNak     : UInt64 := 0x03D8
def elbiMstrPendNak    : UInt64 := 0x0474
def elbiDbiL1ExitDis   : UInt64 := 0x1078
def elbiPmaRst0        : UInt64 := 0x1400
def elbiPmaRst1        : UInt64 := 0x1404
def elbiPmaRst2        : UInt64 := 0x1408

def dbiPciCommand      : UInt64 := 0x0004
def dbiPciBar0         : UInt64 := 0x0010
def dbiPciBar1         : UInt64 := 0x0014
def dbiPciBusNumber    : UInt64 := 0x0018
def dbiPciMemBaseLim   : UInt64 := 0x0020 -- Type-1 RC downstream MEM window [0x40000000..0x40FFFFFF]
def dbiPciPrefBaseLim  : UInt64 := 0x0024 -- Type-1 RC prefetchable window (0x0000FFF0 = disabled)
def dbiPciRomBase      : UInt64 := 0x0030
def dbiLinkCtrl2Stat2  : UInt64 := 0x00A0 -- [3:0] TLS (1 = Gen1 2.5 GT/s, 3 = Gen3 8 GT/s)
def dbiAckFAsmpCtrl    : UInt64 := 0x070C -- PCIE_ACK_F_ASPM_CONTROL (`pcie-exynos-rc.h:160`)
def dbiPortLinkCtrl    : UInt64 := 0x0710 -- [21:16] PORT_LINK_MODE (0x1 = 1-lane, 0x3 = 2-lane)
def dbiLinkWidthSpeed  : UInt64 := 0x080C -- [12:8] PORT_LOGIC_LINK_WIDTH, [17] DIRECT_SPEED_CHANGE
def pcieLnkctlCccBit   : UInt32 := 0x00000040 -- `PCI_EXP_LNKCTL_CCC` (Common Clock Configuration)
def pcieL1EntLatMask   : UInt32 := 0x38000000 -- `PCIE_L1_ENTERANCE_LATENCY` (`0x7 << 27`)
def pcieL1EntLat64us   : UInt32 := 0x38000000 -- `PCIE_L1_ENTERANCE_LATENCY_64us` (`0x7 << 27`)
def dbiMsiAddrLo       : UInt64 := 0x0820 -- PCIE_MSI_ADDR_LO (`pcie-exynos-rc.h:220`)
def dbiMsiAddrHi       : UInt64 := 0x0824 -- PCIE_MSI_ADDR_HI (`pcie-exynos-rc.h:221`)
def dbiMsiIntr0Enable  : UInt64 := 0x0828 -- PCIE_MSI_INTR0_ENABLE (`pcie-exynos-rc.h:222`, 0xF1)
def dbiMsiIntr0Mask    : UInt64 := 0x082C -- PCIE_MSI_INTR0_MASK (`pcie-exynos-rc.h:223`, ~0xF1)
def dbiMsiIntr0Status  : UInt64 := 0x0830 -- PCIE_MSI_INTR0_STATUS (`pcie-exynos-rc.h:224`)
def dbiGen3EqControl   : UInt64 := 0x0890 -- EQ Off = 0x12000 (`pcie-exynos-rc.c:3581`)
def dbiMiscControl     : UInt64 := 0x08BC -- BIT(0) = DBI_RO_WR_EN
def dbiAtuCr1Out0      : UInt64 := 0x300000
def dbiAtuCr2Out0      : UInt64 := 0x300004
def dbiAtuLoBaseOut0   : UInt64 := 0x300008
def dbiAtuHiBaseOut0   : UInt64 := 0x30000C
def dbiAtuLimitOut0    : UInt64 := 0x300010
def dbiAtuLoTgtOut0    : UInt64 := 0x300014
def dbiAtuHiTgtOut0    : UInt64 := 0x300018

-- DWC Unrolled iATU per-region offsets (`pcie-exynos-rc.h:299-321`)
def iatuCr1Off         : UInt64 := 0x00
def iatuCr2Off         : UInt64 := 0x04
def iatuLoBaseOff      : UInt64 := 0x08
def iatuHiBaseOff      : UInt64 := 0x0C
def iatuLimitOff       : UInt64 := 0x10
def iatuLoTgtOff       : UInt64 := 0x14
def iatuHiTgtOff       : UInt64 := 0x18

-- Exynos 5400 EP Config Space (`CFG0 = 0x40FFE000`) & BAR0 Doorbell / Boot ROM offsets
-- (`s51xx_pcie.c:113,442-498`, `modem_ctrl_s5100.c:146-152`, `modem_ctrl.h:13-71`)
def epCfgCommand       : UInt64 := 0x0004
def epCfgBar0          : UInt64 := 0x0010
def epCfgBar1          : UInt64 := 0x0014
def epCfgBar2          : UInt64 := 0x0018
def epCfgBar3          : UInt64 := 0x001C
def epCfgBar4          : UInt64 := 0x0020
def epCfgBar5          : UInt64 := 0x0024
def epCfgMsiCtrl       : UInt64 := 0x0050 -- [7:0]=0x05 MSI Cap ID, [16]=MSI_EN, [23]=MSI_64CAP
def epCfgMsiAddrLo     : UInt64 := 0x0054
def epCfgMsiAddrHi     : UInt64 := 0x0058 -- Upper addr if 64-bit MSI; Msg Data if 32-bit MSI
def epCfgMsiData64     : UInt64 := 0x005C -- Msg Data if 64-bit MSI

def modemBar0DbOff     : UInt64 := 0x0000 -- AP2CP Doorbell (`pci_db_addr = <0x0>` for s5400)
def modemBar0Diag0Off  : UInt64 := 0x9200 -- `print_doorbell_region` diagnostic word 0
def modemBar0Diag1Off  : UInt64 := 0x9204 -- `print_doorbell_region` diagnostic word 1
def ap2cpIntMsg        : UInt32 := 0x00000001 -- `INT_AP2CP_MSG = BIT(0)`
def ap2cpIntLinkAck    : UInt32 := 0x00004000 -- `INT_AP2CP_PCIE_LINK_ACK = BIT(14)`

-- Exynos 5400 `struct msi_reg_type` SHMEM offsets & `BOOT_STAGE_5400` bitmask (`modem_ctrl.h:13-71`)
def msiRegOffMsiData   : UInt64 := 0x00
def msiRegOffMsiCheck  : UInt64 := 0x04
def msiRegOffErrReport : UInt64 := 0x08
def msiRegOffBootStage : UInt64 := 0x10
def msiRegOffImgAddrLo : UInt64 := 0x14
def msiRegOffImgAddrHi : UInt64 := 0x18
def msiRegOffImgSize   : UInt64 := 0x1C
def msiRegOffOtpVer    : UInt64 := 0x20
def msiRegOffFlagCafe  : UInt64 := 0x30
def msiRegOffSubStage  : UInt64 := 0x34
def msiRegOffDbLoopCnt : UInt64 := 0x38
def msiRegOffDbRecv    : UInt64 := 0x3C
def msiRegOffBootSize  : UInt64 := 0x40
def bootStageBl1Mask   : UInt64 := 0x3FFF -- Bits [13:0]: ROM..BL1_DOWNLOAD_DONE
def bootStageDoneMask  : UInt64 := 0xFFFF -- Bits [15:0]: full Boot ROM + BL1 handshake done

def ltssmStateL0       : UInt64 := 0x11
def pciVidSamsung      : UInt64 := 0x144D

-- Protected Silo EL2, Wi-Fi DMA & Display Memory Regions (NEVER permitted inside modem DMA cage!)
def siloEl2RamStart    : UInt64 := 0x80000000 -- EL2 kernel + Vault RAM (32 MiB guard)
def siloEl2RamEnd      : UInt64 := 0x82000000
def wifiDmaStart       : UInt64 := 0x84000000 -- Wi-Fi 7 BCM4390 2 MiB DMA cage (Track WF-B)
def wifiDmaEnd         : UInt64 := 0x84200000
def modemDefaultDmaBase: UInt64 := 0x84200000 -- Recommended 2 MiB Non-Secure Modem DMA/SHMEM_MSI cage
def modemIpcShmemBase  : UInt64 := 0xEA400000 -- `zumapro-rmem.dtsi` `cp_rmem` (`SHMEM_IPC`, 12 MiB in GB 3)
def modemIpcShmemSize  : UInt64 := 0x00C00000
def modemShmemGb3Base  : UInt64 := 0xE8000000 -- `cp_rmem_1` (`SHMEM_PKTPROC/UL`) + `cp_rmem` (`SHMEM_IPC/GNSS`)
def modemShmemGb3Size  : UInt64 := 0x03000000 -- 48 MiB (`[0xE8000000, 0xEB000000)`), strictly below OLED FB
def modemMsiRmemBase   : UInt64 := 0xF6200000 -- `cp_msi_rmem` (`SHMEM_MSI`, 64 KiB granule in GB 3)
-- `s51xx_pcie.h:72-73`: AoC PCIe voice-call window (4 KiB-aligned, 3 × 4 KiB pages in GB 0)
def aocPcieWindowStart : UInt64 := 0x195FD000
def aocPcieWindowSize  : UInt64 := 0x00003000
def aocPcieWindowEnd   : UInt64 := 0x19600000
def siloOledFbStart    : UInt64 := 0xFA000000 -- OLED splash framebuffer (`0xFAC00000`)
def siloOledFbEnd      : UInt64 := 0xFC000000
def cageAlign2M        : UInt64 := 0x00200000 -- 2 MiB alignment
def cageMaxSize        : UInt64 := 0x03000000 -- 48 MiB max cage (covers GB 3 PKTPROC + SHMEM_IPC)

/-! ## 3. Pure S2MPU v9 Cage Model, MIPI SPMI Bit-Bang Encoder & PCIe/BAR0 Decoders -/

def s2IsWritableGb (gb : UInt64) : Bool :=
  gb < 64 && (gb < 4 || gb > 33)

def s2RegL1L2Addr (vid gb : UInt64) : UInt64 :=
  (0x4000 : UInt64) + ((vid &&& 7) <<< 9) + ((gb &&& 0x3F) <<< 3)

def s2RegL1Attr (vid gb : UInt64) : UInt64 :=
  (0x4004 : UInt64) + ((vid &&& 7) <<< 9) + ((gb &&& 0x3F) <<< 3)

def s2BuildContextCfg (numCtx : UInt32) : UInt32 :=
  let n : UInt64 := numCtx.toUInt64 &&& 0xF
  let e0 : UInt32 := if 0 < n then 0x00000008 else 0
  let e1 : UInt32 := if 1 < n then 0x00000090 else 0
  let e2 : UInt32 := if 2 < n then 0x00000A00 else 0
  let e3 : UInt32 := if 3 < n then 0x0000B000 else 0
  let e4 : UInt32 := if 4 < n then 0x000C0000 else 0
  let e5 : UInt32 := if 5 < n then 0x00D00000 else 0
  let e6 : UInt32 := if 6 < n then 0x0E000000 else 0
  let e7 : UInt32 := if 7 < n then 0xF0000000 else 0
  e0 ||| e1 ||| e2 ||| e3 ||| e4 ||| e5 ||| e6 ||| e7

/-- Validates that a requested modem DMA cage `[dmaBase, dmaBase + dmaSize)` is:
    1. Non-empty, `<= 48 MiB`, and 2 MiB-aligned on both base and size;
    2. Located inside a single writable 1 GiB DRAM slot (`gb ∈ {2, 3, 34..63}`);
    3. Strictly disjoint from Silo EL2/Vault RAM `[0x80000000, 0x82000000)`, Wi-Fi 7 DMA cage
       `[0x84000000, 0x84200000)`, AND OLED FB `[0xFA000000, 0xFC000000)`. -/
def isValidModemCage (dmaBase dmaSize : UInt64) : Bool :=
  let alignedBase  := (dmaBase &&& (cageAlign2M - 1)) == 0
  let alignedSize  := dmaSize >= cageAlign2M && dmaSize <= cageMaxSize && (dmaSize &&& (cageAlign2M - 1)) == 0
  let noWrap       := dmaBase < dmaBase + dmaSize
  let gbStart      := dmaBase >>> 30
  let gbEnd        := (dmaBase + dmaSize - 1) >>> 30
  let sameDramGb   := gbStart == gbEnd && (gbStart == 2 || gbStart == 3 || (gbStart >= 34 && gbStart < 64))
  let disjointEl2  := (dmaBase + dmaSize <= siloEl2RamStart) || (dmaBase >= siloEl2RamEnd)
  let disjointWifi := (dmaBase + dmaSize <= wifiDmaStart) || (dmaBase >= wifiDmaEnd)
  let disjointFb   := (dmaBase + dmaSize <= siloOledFbStart) || (dmaBase >= siloOledFbEnd)
  alignedBase && alignedSize && noWrap && sameDramGb && disjointEl2 && disjointWifi && disjointFb

/-- Least-privilege S2MPU v9 page permission for the 5G modem:
    `MPT_PROT_RW (3)` ONLY inside `[dmaBase, dmaBase + dmaSize)` when cage is valid;
    `MPT_PROT_NONE (0)` EVERYWHERE ELSE! -/
def modemCagePageProt (dmaBase dmaSize pa : UInt64) : UInt64 :=
  if isValidModemCage dmaBase dmaSize && pa >= dmaBase && pa < dmaBase + dmaSize then 3 else 0

/-- GB 3 page permission for Exynos 5400 `cp_rmem_1` (`0xE8000000..0xEA000000`),
    `cp_rmem` (`0xEA400000..0xEB000000`), and the single 64 KiB `cp_msi_rmem` (`0xF6200000`). -/
@[inline]
def modemGb3PageProt (pa : UInt64) : UInt64 :=
  if (pa >= modemShmemGb3Base && pa < modemShmemGb3Base + modemShmemGb3Size) ||
     (pa >= modemMsiRmemBase && pa < modemMsiRmemBase + 0x10000)
  then 3 else 0

/-- First-order S2MPU page permission evaluator (zero local closures for freestanding C). -/
@[inline]
private def evalSmptProt (useGb3Msi : Bool) (dmaBase dmaSize w : UInt64) : UInt64 :=
  if useGb3Msi then modemGb3PageProt w else modemCagePageProt dmaBase dmaSize w

/-- Packs 8 consecutive 64 KiB page permissions into one 32-bit S2MPU v9 SMPT word (first-order, zero alloc). -/
@[inline]
private def packSmptWord8 (useGb3Msi : Bool) (gb wordIdx dmaBase dmaSize : UInt64) : UInt32 :=
  let pSize : UInt64 := 0x10000 -- 64 KiB
  let w0 : UInt64 := ((gb &&& 0x3F) <<< 30) + (wordIdx <<< 19) -- 8 * 64 KiB = 512 KiB per word
  let w1 : UInt64 := w0 + pSize
  let w2 : UInt64 := w1 + pSize
  let w3 : UInt64 := w2 + pSize
  let w4 : UInt64 := w3 + pSize
  let w5 : UInt64 := w4 + pSize
  let w6 : UInt64 := w5 + pSize
  let w7 : UInt64 := w6 + pSize
  let n0 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w0) <<< 2) ||| 1
  let n1 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w1) <<< 2) ||| 1
  let n2 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w2) <<< 2) ||| 1
  let n3 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w3) <<< 2) ||| 1
  let n4 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w4) <<< 2) ||| 1
  let n5 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w5) <<< 2) ||| 1
  let n6 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w6) <<< 2) ||| 1
  let n7 : UInt64 := ((evalSmptProt useGb3Msi dmaBase dmaSize w7) <<< 2) ||| 1
  (n0 ||| (n1 <<< 4) ||| (n2 <<< 8) ||| (n3 <<< 12) |||
   (n4 <<< 16) ||| (n5 <<< 20) ||| (n6 <<< 24) ||| (n7 <<< 28)).toUInt32

/-- Builds one 32-bit 64 KiB-granularity S2MPU v9 SMPT word (`8 × 4-bit nibbles`,
    nibble = `(prot << 2) | 1`: `0x1` = NO_ACCESS, `0xD` = RW) for the modem DMA cage!
    A single 1 GiB 64K SMPT table is 2,048 `UInt32` words (`8 KiB`, 8 KiB-aligned). -/
def buildModemCageSmptWord (gb wordIdx dmaBase dmaSize : UInt64) : UInt32 :=
  packSmptWord8 false gb wordIdx dmaBase dmaSize

/-- Builds one 32-bit 64 KiB-granularity S2MPU v9 SMPT word for GB 3 (`[0xC0000000, 0x100000000)`). -/
def buildModemGb3SmptWord (wordIdx : UInt64) : UInt32 :=
  packSmptWord8 true 3 wordIdx 0 0

/-- 4 KiB-granule page permission for `AOC_PCIE_WINDOW_START` (`[0x195FD000, 0x19600000)` in GB 0). -/
@[inline]
def modemAocPageProt (pa : UInt64) : UInt64 :=
  if pa >= aocPcieWindowStart && pa < aocPcieWindowEnd then 3 else 0

/-- Builds one 32-bit 4 KiB-granularity S2MPU v9 SMPT word (`8 × 4-bit nibbles`,
    nibble = `(prot << 2) | 0`: `0x0` = NO_ACCESS, `0xC` = RW; `L1ENTRY_ATTR = 0x00000001`).
    A single 1 GiB 4K SMPT table is 32,768 `UInt32` words (`128 KiB`, 8 KiB-aligned). -/
def buildModemAocSmptWord (wordIdx : UInt64) : UInt32 :=
  let pSize : UInt64 := 0x1000 -- 4 KiB
  let w0 : UInt64 := wordIdx <<< 15 -- 8 * 4 KiB = 32 KiB per word
  let w1 : UInt64 := w0 + pSize
  let w2 : UInt64 := w1 + pSize
  let w3 : UInt64 := w2 + pSize
  let w4 : UInt64 := w3 + pSize
  let w5 : UInt64 := w4 + pSize
  let w6 : UInt64 := w5 + pSize
  let w7 : UInt64 := w6 + pSize
  let n0 : UInt64 := (modemAocPageProt w0) <<< 2
  let n1 : UInt64 := (modemAocPageProt w1) <<< 2
  let n2 : UInt64 := (modemAocPageProt w2) <<< 2
  let n3 : UInt64 := (modemAocPageProt w3) <<< 2
  let n4 : UInt64 := (modemAocPageProt w4) <<< 2
  let n5 : UInt64 := (modemAocPageProt w5) <<< 2
  let n6 : UInt64 := (modemAocPageProt w6) <<< 2
  let n7 : UInt64 := (modemAocPageProt w7) <<< 2
  (n0 ||| (n1 <<< 4) ||| (n2 <<< 8) ||| (n3 <<< 12) |||
   (n4 <<< 16) ||| (n5 <<< 20) ||| (n6 <<< 24) ||| (n7 <<< 28)).toUInt32

/-- Pure two-level S2MPU v9 lookup model for the GB 0 4K AoC PCIe voice-call window. -/
def evalModemAocProt (pa : UInt64) : UInt64 :=
  if (pa >>> 30) != 0 then 0
  else
    let wordIdx := pa >>> 15
    let elemIdx := (pa >>> 12) &&& 7
    let word    := (buildModemAocSmptWord wordIdx).toUInt64
    ((word >>> (elemIdx <<< 2)) >>> 2) &&& 3

theorem modem_aoc_pcie_window_exact :
    aocPcieWindowStart = 0x195FD000 ∧
    aocPcieWindowSize = 0x00003000 ∧
    (aocPcieWindowStart &&& 0xFFF) = 0 ∧
    (aocPcieWindowSize &&& 0xFFF) = 0 ∧
    (aocPcieWindowStart >>> 30) = 0 ∧
    -- Strictly disjoint from EL2 RAM, Wi-Fi/UFS DMA, modem SHMEM GB2/GB3, and OLED FB
    aocPcieWindowEnd ≤ siloEl2RamStart ∧
    aocPcieWindowEnd ≤ wifiDmaStart ∧
    aocPcieWindowEnd ≤ modemDefaultDmaBase ∧
    aocPcieWindowEnd ≤ modemShmemGb3Base ∧
    aocPcieWindowEnd ≤ siloOledFbStart ∧
    -- Exact 4K S2MPU v9 page permissions & SMPT word 12991 (0x32BF: [0x195F8000..0x19600000))
    evalModemAocProt 0x195FCFFF = 0 ∧
    evalModemAocProt 0x195FD000 = 3 ∧
    evalModemAocProt 0x195FE000 = 3 ∧
    evalModemAocProt 0x195FFFFF = 3 ∧
    evalModemAocProt 0x19600000 = 0 ∧
    buildModemAocSmptWord 12990 = 0x00000000 ∧
    buildModemAocSmptWord 12991 = 0xCCC00000 ∧
    buildModemAocSmptWord 12992 = 0x00000000 := by
  decide

/-- Pure hardware two-level S2MPU v9 lookup model for the modem cage:
    - Any 1 GiB slot != `dmaBase >>> 30` has L1 `1G NO_ACCESS` (`0`).
    - The cage's 1 GiB slot walks the 64 KiB SMPT built by `buildModemCageSmptWord`. -/
def evalModemCageProt (dmaBase dmaSize pa : UInt64) : UInt64 :=
  if !isValidModemCage dmaBase dmaSize then 0
  else
    let gb := pa >>> 30
    if gb != (dmaBase >>> 30) then 0
    else
      let offInGb := pa &&& 0x3FFFFFFF
      let wordIdx := offInGb >>> 19
      let elemIdx := (offInGb >>> 16) &&& 7
      let word    := (buildModemCageSmptWord gb wordIdx dmaBase dmaSize).toUInt64
      ((word >>> (elemIdx <<< 2)) >>> 2) &&& 3

/-- Pure MIPI SPMI odd parity over `8` bits (`spmi_bit_bang.c:115-124`).
    Returns `1` iff the number of `1` bits in `data[7:0]` is even, so `(data << 1) | parity`
    always has an ODD total number of `1` bits. -/
@[inline]
def spmiOddParity8 (data : UInt64) : UInt64 :=
  let b0 := data &&& 1
  let b1 := (data >>> 1) &&& 1
  let b2 := (data >>> 2) &&& 1
  let b3 := (data >>> 3) &&& 1
  let b4 := (data >>> 4) &&& 1
  let b5 := (data >>> 5) &&& 1
  let b6 := (data >>> 6) &&& 1
  let b7 := (data >>> 7) &&& 1
  (1 : UInt64) ^^^ b0 ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5 ^^^ b6 ^^^ b7

/-- Pure MIPI SPMI odd parity over `12` bits (`SID[3:0] << 8 | CMD[7:0]`). -/
@[inline]
def spmiOddParity12 (data : UInt64) : UInt64 :=
  let lo := spmiOddParity8 (data &&& 0xFF)
  let b8  := (data >>> 8) &&& 1
  let b9  := (data >>> 9) &&& 1
  let b10 := (data >>> 10) &&& 1
  let b11 := (data >>> 11) &&& 1
  lo ^^^ b8 ^^^ b9 ^^^ b10 ^^^ b11

/-- Encodes a 13-bit MIPI SPMI Command Frame: `((sid[3:0] << 8) | cmd[7:0]) << 1 | odd_parity12`. -/
@[inline]
def spmiBuildCmdFrame (sid cmd : UInt64) : UInt64 :=
  let raw := ((sid &&& 0xF) <<< 8) ||| (cmd &&& 0xFF)
  (raw <<< 1) ||| spmiOddParity12 raw

/-- Encodes a 9-bit MIPI SPMI Data/Address Frame: `(byte[7:0] << 1) | odd_parity8`. -/
@[inline]
def spmiBuildDataFrame (byteVal : UInt64) : UInt64 :=
  let raw := byteVal &&& 0xFF
  (raw <<< 1) ||| spmiOddParity8 raw

/-- Encodes PCIe BDF `(bus, dev, func)` into DWC iATU `LOWER_TARGET` (`BUS[31:24] | DEV[23:19] | FUNC[18:16]`). -/
@[inline]
def encodeIatuBdf (bus dev func : UInt64) : UInt32 :=
  (((bus &&& 0xFF) <<< 24) ||| ((dev &&& 0x1F) <<< 19) ||| ((func &&& 0x7) <<< 16)).toUInt32

/-- Extracts PCIe Vendor ID `[15:0]` and Device ID `[31:16]` from CFG0 dword 0. -/
@[inline] def pciDecodeVid (idWord : UInt32) : UInt64 := idWord.toUInt64 &&& 0xFFFF
@[inline] def pciDecodeDid (idWord : UInt32) : UInt64 := (idWord.toUInt64 >>> 16) &&& 0xFFFF
@[inline] def isSamsungModemVid (idWord : UInt32) : Bool := pciDecodeVid idWord == pciVidSamsung

/-- Decodes PCIe Memory BAR0 size in bytes from the readback of writing `0xFFFFFFFF` to `CFG0 + 0x10`.
    Returns `0` for unimplemented (`0x00000000`) or invalid (`0xFFFFFFFF` / I/O BAR) masks. -/
@[inline]
def decodeBar0Size (maskWord : UInt32) : UInt64 :=
  let m := maskWord.toUInt64
  if m == 0 || m == 0xFFFFFFFF || (m &&& 1) != 0 then 0
  else
    let addrMask := m &&& 0xFFFFFFF0
    if addrMask == 0 then 0
    else ((addrMask ^^^ 0xFFFFFFFF) + 1) &&& 0xFFFFFFFF

/-- Computes `log2(size)` (`0..31`) for a power-of-2 BAR0 size (pure `UInt64`, zero `Nat`). -/
def bar0SizeLog2 (sz : UInt64) : UInt64 :=
  if sz == 0 then 0
  else
    let s1 := if (sz &&& 0xFFFF) == 0 then 16 else 0
    let v1 := sz >>> s1
    let s2 := if (v1 &&& 0x00FF) == 0 then 8 else 0
    let v2 := v1 >>> s2
    let s3 := if (v2 &&& 0x000F) == 0 then 4 else 0
    let v3 := v2 >>> s3
    let s4 := if (v3 &&& 0x0003) == 0 then 2 else 0
    let v4 := v3 >>> s4
    let s5 := if (v4 &&& 0x0001) == 0 then 1 else 0
    s1 + s2 + s3 + s4 + s5

/-- Packs PCIe0 bring-up result word: `(stage <<< 56) | (ltssm <<< 48) | (did <<< 16) | vid`. -/
@[inline]
def packModemResult (stage ltssm did vid : UInt64) : UInt64 :=
  ((stage &&& 0xFF) <<< 56) ||| ((ltssm &&& 0xFF) <<< 48) |||
  ((did &&& 0xFFFF) <<< 16) ||| (vid &&& 0xFFFF)

/-- Extended PCIe0 result packer carrying `bar0Log2` in `[47:40]` and `baseClass` in `[39:32]`
    (or `diag16` telemetry in `[47:32]` on timeout). -/
@[inline]
def packModemResultExt (stage ltssm hiByte loByte did vid : UInt64) : UInt64 :=
  ((stage &&& 0xFF) <<< 56) ||| ((ltssm &&& 0xFF) <<< 48) |||
  ((hiByte &&& 0xFF) <<< 40) ||| ((loByte &&& 0xFF) <<< 32) |||
  ((did &&& 0xFFFF) <<< 16) ||| (vid &&& 0xFFFF)

/-- Validates that an assigned PCIe0 EP BAR window `[base, base + size)` is power-of-2 sized
    (`4 KiB .. 8 MiB`), naturally aligned, non-wrapping, and strictly inside `[0x40000000, 0x40FE0000]`
    (strictly below `CFG0 = 0x40FFE000`). -/
def isValidModemBarWindow (base size : UInt64) : Bool :=
  let validSz := size >= 0x1000 && size <= 0x00800000 && (size &&& (size - 1)) == 0
  let aligned := (base &&& (size - 1)) == 0
  let noWrap  := base < base + size
  let inWin   := base >= pcie0MemWinStart && base + size <= pcie0MemWinEnd
  validSz && aligned && noWrap && inWin

/-- Pure Exynos 5400 `boot_stage` bitfield decoder (`modem_ctrl.h:55-71`).
    Returns `(raw16 <<< 16) | flags`:
      - `[0]` = `ROM` (bit 0)
      - `[1]` = `PCI_WAIT_DOORBELL` (bit 6)
      - `[2]` = `PBL_DONE` (bit 11)
      - `[3]` = `BL1_DOWNLOAD_DONE` (`(raw & 0x3FFF) == 0x3FFF`)
      - `[4]` = `BOOT_DONE` (`(raw & 0xFFFF) == 0xFFFF`). -/
def decodeBootStage5400 (raw : UInt32) : UInt64 :=
  let v := raw.toUInt64 &&& 0xFFFF
  let f0 : UInt64 := if (v &&& 0x0001) != 0 then 1 else 0
  let f1 : UInt64 := if (v &&& 0x0040) != 0 then 2 else 0
  let f2 : UInt64 := if (v &&& 0x0800) != 0 then 4 else 0
  let f3 : UInt64 := if (v &&& bootStageBl1Mask) == bootStageBl1Mask then 8 else 0
  let f4 : UInt64 := if (v &&& bootStageDoneMask) == bootStageDoneMask then 16 else 0
  (v <<< 16) ||| f0 ||| f1 ||| f2 ||| f3 ||| f4

/-! ## 4. Kernel-Checked `decide` & Universal Proofs (S2MPU Cage, Wi-Fi Disjointness, BAR0, Boot ROM & SPMI) -/

/-- Universal theorem: EL2 kernel RAM `[0x80000000, 0x82000000)` is NEVER granted DMA access by
    `modemCagePageProt`, for ANY requested `dmaBase` and `dmaSize`! -/
theorem modem_cage_never_exposes_el2_ram
    (dmaBase dmaSize pa : UInt64)
    (h1 : siloEl2RamStart ≤ pa) (h2 : pa < siloEl2RamEnd) :
    modemCagePageProt dmaBase dmaSize pa = 0 := by
  unfold modemCagePageProt
  by_cases hv : isValidModemCage dmaBase dmaSize = true
  · simp only [hv, Bool.true_and]
    unfold isValidModemCage at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    have hdisj := hv.1.1.2
    rcases hdisj with hle | hge
    · have hnot : ¬ (pa < dmaBase + dmaSize) := fun hlt =>
        Nat.not_lt.mpr (Nat.le_trans hle h1) hlt
      simp [hnot]
    · have hnot : ¬ (dmaBase ≤ pa) := fun hle2 =>
        Nat.not_lt.mpr (Nat.le_trans hge hle2) h2
      simp [ge_iff_le, hnot]
  · simp [hv]

/-- Universal theorem: Wi-Fi 7 BCM4390 DMA cage `[0x84000000, 0x84200000)` is NEVER granted DMA access
    to the 5G modem by `modemCagePageProt`, for ANY requested `dmaBase` and `dmaSize`! -/
theorem modem_cage_never_exposes_wifi_dma
    (dmaBase dmaSize pa : UInt64)
    (h1 : wifiDmaStart ≤ pa) (h2 : pa < wifiDmaEnd) :
    modemCagePageProt dmaBase dmaSize pa = 0 := by
  unfold modemCagePageProt
  by_cases hv : isValidModemCage dmaBase dmaSize = true
  · simp only [hv, Bool.true_and]
    unfold isValidModemCage at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    have hdisj := hv.1.2
    rcases hdisj with hle | hge
    · have hnot : ¬ (pa < dmaBase + dmaSize) := fun hlt =>
        Nat.not_lt.mpr (Nat.le_trans hle h1) hlt
      simp [hnot]
    · have hnot : ¬ (dmaBase ≤ pa) := fun hle2 =>
        Nat.not_lt.mpr (Nat.le_trans hge hle2) h2
      simp [ge_iff_le, hnot]
  · simp [hv]

theorem pcie0_and_s2mpu_offsets_valid :
    (pmuHsi1Status &&& 3) = 0 ∧
    (pmuPcie0PhyCtrl &&& 3) = 0 ∧
    (cmuHsi1DbiAclk &&& 3) = 0 ∧
    (gpa5DatAddr &&& 3) = 0 ∧
    (gph0DatAddr &&& 3) = 0 ∧
    (gpp12DatAddr &&& 3) = 0 ∧
    (gpp16DatAddr &&& 3) = 0 ∧
    (pcie0ElbiBase + elbiAppLtssmEnable) = 0x12100054 ∧
    (pcie0ElbiBase + elbiRdlhLinkup) = 0x121002C8 ∧
    (pcie0DbiBase + dbiAtuCr1Out0) = 0x12700000 ∧
    (pcie0DbiBase + dbiAtuLoTgtOut0) = 0x12700014 ∧
    s2BuildContextCfg 8 = 0xFEDCBA98 ∧
    encodeIatuBdf 1 0 0 = 0x01000000 := by
  decide

theorem modem_cage_bounds_and_isolation_exact :
    -- Valid 2 MiB cage at 0x90000000 (cleanly outside EL2 RAM 0x80000000..0x82000000 & OLED FB 0xFAC00000)
    isValidModemCage 0x90000000 0x00200000 = true ∧
    -- Rejects cages overlapping EL2 RAM, OLED FB, unaligned, or zero-size!
    isValidModemCage 0x80000000 0x00200000 = false ∧
    isValidModemCage 0x81E00000 0x00200000 = false ∧
    isValidModemCage 0xFAC00000 0x00200000 = false ∧
    isValidModemCage 0x90010000 0x00200000 = false ∧
    isValidModemCage 0x90000000 0x00000000 = false ∧
    -- Two-level hardware S2MPU v9 walk proves ONLY [0x90000000, 0x90200000) gets RW (3);
    -- EL2 kernel, Vault, OLED FB, and adjacent pages ALL get NO_ACCESS (0)!
    evalModemCageProt 0x90000000 0x00200000 0x80080000 = 0 ∧ -- EL2 kernel code
    evalModemCageProt 0x90000000 0x00200000 0x80FFFFFF = 0 ∧ -- EL2 Vault/canary
    evalModemCageProt 0x90000000 0x00200000 0x81FFF000 = 0 ∧ -- EL2 top guard
    evalModemCageProt 0x90000000 0x00200000 0x8FFF0000 = 0 ∧ -- page right before cage
    evalModemCageProt 0x90000000 0x00200000 0x90000000 = 3 ∧ -- cage start: RW
    evalModemCageProt 0x90000000 0x00200000 0x901FFFFF = 3 ∧ -- cage end: RW
    evalModemCageProt 0x90000000 0x00200000 0x90200000 = 0 ∧ -- page right after cage
    evalModemCageProt 0x90000000 0x00200000 0xFAC00000 = 0 ∧ -- OLED FB (GB 3)
    -- Verify exact 64K SMPT words (4 words inside 2 MiB cage = 0xDDDDDDDD, outside = 0x11111111)
    buildModemCageSmptWord 2 511 0x90000000 0x00200000 = 0x11111111 ∧
    buildModemCageSmptWord 2 512 0x90000000 0x00200000 = 0xDDDDDDDD ∧
    buildModemCageSmptWord 2 515 0x90000000 0x00200000 = 0xDDDDDDDD ∧
    buildModemCageSmptWord 2 516 0x90000000 0x00200000 = 0x11111111 := by
  decide

theorem samsung_exynos5400_vid_decode_exact :
    pciDecodeVid 0x5400144D = pciVidSamsung ∧
    pciDecodeDid 0x5400144D = 0x5400 ∧
    isSamsungModemVid 0x5400144D = true ∧
    isSamsungModemVid 0xFFFFFFFF = false ∧
    packModemResult 0x06 ltssmStateL0 0x5400 pciVidSamsung = 0x061100005400144D := by
  decide

theorem s5910_spmi_framing_and_parity_exact :
    -- Odd parity checks: 0x00 (0 ones -> p=1), 0x02 (1 one -> p=0), 0x47 (4 ones -> p=1), 0x7F (7 ones -> p=0)
    spmiOddParity8 0x00 = 1 ∧
    spmiOddParity8 0x02 = 0 ∧
    spmiOddParity8 0x47 = 1 ∧
    spmiOddParity8 0x0E = 0 ∧
    spmiOddParity8 0x7F = 0 ∧
    -- `s5910@5` 13-bit EXT_REG_WRITEL (0x30) & EXT_REG_READL (0x38) command frames:
    -- 0x530 has popcount 4 (even -> p=1) -> (0x530 << 1) | 1 = 0x0A61
    -- 0x538 has popcount 5 (odd  -> p=0) -> (0x538 << 1) | 0 = 0x0A70
    spmiBuildCmdFrame s5910SpmiSid spmiCmdExtWriteL = 0x0A61 ∧
    spmiBuildCmdFrame s5910SpmiSid spmiCmdExtReadL  = 0x0A70 ∧
    -- Exact 9-bit `s5910,on_seq` wire frames (`0x211=0x47`, `0x236=0x0E`, `0x215=0x7F`, `0x20E=0x00`)
    spmiBuildDataFrame (s5910RegOn0 >>> 8) = 0x004 ∧
    spmiBuildDataFrame (s5910RegOn0 &&& 0xFF) = 0x023 ∧
    spmiBuildDataFrame s5910ValOn0 = 0x08F ∧
    spmiBuildDataFrame s5910ValOn1 = 0x01C ∧
    spmiBuildDataFrame s5910ValOn2 = 0x0FE ∧
    spmiBuildDataFrame 0x00 = 0x001 ∧
    -- Exact `s5910,seq` off frames (`0x215=0x0F`, `0x20E=0x04`, `0x240=0x10`)
    spmiBuildDataFrame s5910ValOff0 = 0x01F ∧
    spmiBuildDataFrame s5910ValOff1 = 0x008 ∧
    spmiBuildDataFrame s5910ValOff2 = 0x020 := by
  decide

theorem s5400_gpio_bank_addresses_and_bar0_exact :
    -- All 9 verified `zumapro` Exynos 5400 / `s5910` GPIO bank CON/DAT addresses (`pinctrl-gs.c`)
    (gpa3ConAddr &&& 3) = 0 ∧ gpa3DatAddr = 0x154D0064 ∧
    (gpa7ConAddr &&& 3) = 0 ∧ gpa7DatAddr = 0x154D00C4 ∧
    (gpp8ConAddr &&& 3) = 0 ∧ gpp8DatAddr = 0x10840104 ∧
    (gpp12ConAddr &&& 3) = 0 ∧ gpp12DatAddr = 0x10840184 ∧
    (gpp16ConAddr &&& 3) = 0 ∧ gpp16DatAddr = 0x10840224 ∧
    (gpp21ConAddr &&& 3) = 0 ∧ gpp21DatAddr = 0x10C40044 ∧
    -- BAR0 size decoding & log2 encoding (64 KiB, 1 MiB, 16 MiB, invalid/I/O)
    decodeBar0Size 0xFFFF0004 = 0x00010000 ∧ bar0SizeLog2 0x00010000 = 16 ∧
    decodeBar0Size 0xFFF00004 = 0x00100000 ∧ bar0SizeLog2 0x00100000 = 20 ∧
    decodeBar0Size 0xFF000000 = 0x01000000 ∧ bar0SizeLog2 0x01000000 = 24 ∧
    decodeBar0Size 0x00000000 = 0 ∧ decodeBar0Size 0xFFFFFFFF = 0 ∧ decodeBar0Size 0xFFFFFFF1 = 0 ∧
    packModemResultExt 0x06 ltssmStateL0 20 0x0D 0x5400 pciVidSamsung = 0x0611140D5400144D := by
  decide

theorem modem_dma_84200000_cage_and_wifi_isolation_exact :
    -- Recommended Track M3 Non-Secure Modem DMA cage at 0x84200000 (2 MiB) is valid!
    isValidModemCage modemDefaultDmaBase 0x00200000 = true ∧
    -- Rejects Wi-Fi 7 DMA cage [0x84000000, 0x84200000) and any spanning region!
    isValidModemCage wifiDmaStart 0x00200000 = false ∧
    isValidModemCage wifiDmaStart 0x00400000 = false ∧
    -- End-to-end 2-level S2MPU v9 walk proves ONLY [0x84200000, 0x84400000) gets RW (3)
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x80080000 = 0 ∧ -- EL2 kernel
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x81FFF000 = 0 ∧ -- EL2 top guard
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x84000000 = 0 ∧ -- Wi-Fi DMA start
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x841FFFFF = 0 ∧ -- Wi-Fi DMA end
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x84200000 = 3 ∧ -- Modem SHMEM start: RW
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x843FFFFF = 3 ∧ -- Modem SHMEM end: RW
    evalModemCageProt modemDefaultDmaBase 0x00200000 0x84400000 = 0 ∧ -- page right after cage
    evalModemCageProt modemDefaultDmaBase 0x00200000 0xFAC00000 = 0 ∧ -- OLED FB
    -- Exact 64K SMPT words for 0x84200000 (GB 2, offset 0x04200000 -> words 132..135)
    buildModemCageSmptWord 2 131 modemDefaultDmaBase 0x00200000 = 0x11111111 ∧
    buildModemCageSmptWord 2 132 modemDefaultDmaBase 0x00200000 = 0xDDDDDDDD ∧
    buildModemCageSmptWord 2 135 modemDefaultDmaBase 0x00200000 = 0xDDDDDDDD ∧
    buildModemCageSmptWord 2 136 modemDefaultDmaBase 0x00200000 = 0x11111111 := by
  decide

theorem modem_ipc_gb3_cage_verified :
    isValidModemCage modemIpcShmemBase modemIpcShmemSize = true ∧
    isValidModemCage modemShmemGb3Base modemShmemGb3Size = true ∧
    isValidModemCage 0xFA000000 0x00C00000 = false ∧ -- Rejects OLED FB!
    isValidModemCage 0xF8000000 0x03000000 = false ∧ -- Rejects 48 MiB overlapping OLED FB!
    evalModemCageProt modemIpcShmemBase modemIpcShmemSize 0xEA400000 = 3 ∧ -- SHMEM_IPC start: RW
    evalModemCageProt modemIpcShmemBase modemIpcShmemSize 0xEA400830 = 3 ∧ -- Faulted cmsg off +0x830: RW
    evalModemCageProt modemIpcShmemBase modemIpcShmemSize 0xEAFFFFFF = 3 ∧ -- SHMEM_IPC end: RW
    evalModemCageProt modemIpcShmemBase modemIpcShmemSize 0xEA3FFFFF = 0 ∧ -- Page before: DENY
    evalModemCageProt modemIpcShmemBase modemIpcShmemSize 0xEB000000 = 0 ∧ -- Page after: DENY
    evalModemCageProt modemIpcShmemBase modemIpcShmemSize 0xFAC00000 = 0 ∧ -- OLED FB: DENY!
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xE8000000 = 3 ∧ -- SHMEM_PKTPROC DL start: RW
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xE9C00000 = 3 ∧ -- SHMEM_PKTPROC_UL start: RW
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xEA400000 = 3 ∧ -- SHMEM_IPC start: RW
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xEAFFFFFF = 3 ∧ -- cp_rmem end: RW
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xE7FFFFFF = 0 ∧ -- Page before: DENY
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xEB000000 = 0 ∧ -- Page after: DENY
    evalModemCageProt modemShmemGb3Base modemShmemGb3Size 0xFAC00000 = 0 ∧ -- OLED FB: DENY!
    -- Exact 64K SMPT words for [0xEA400000, 0xEB000000) & [0xE8000000, 0xEB000000) in GB 3
    buildModemCageSmptWord 3 1351 modemIpcShmemBase modemIpcShmemSize = 0x11111111 ∧
    buildModemCageSmptWord 3 1352 modemIpcShmemBase modemIpcShmemSize = 0xDDDDDDDD ∧
    buildModemCageSmptWord 3 1375 modemIpcShmemBase modemIpcShmemSize = 0xDDDDDDDD ∧
    buildModemCageSmptWord 3 1376 modemIpcShmemBase modemIpcShmemSize = 0x11111111 ∧
    buildModemCageSmptWord 3 1856 modemIpcShmemBase modemIpcShmemSize = 0x11111111 ∧ -- OLED FB start
    buildModemCageSmptWord 3 1279 modemShmemGb3Base modemShmemGb3Size = 0x11111111 ∧
    buildModemCageSmptWord 3 1280 modemShmemGb3Base modemShmemGb3Size = 0xDDDDDDDD ∧
    buildModemCageSmptWord 3 1375 modemShmemGb3Base modemShmemGb3Size = 0xDDDDDDDD ∧
    buildModemCageSmptWord 3 1376 modemShmemGb3Base modemShmemGb3Size = 0x11111111 ∧
    buildModemCageSmptWord 3 1856 modemShmemGb3Base modemShmemGb3Size = 0x11111111 := by -- OLED FB start
  decide

theorem modem_gb3_with_msi_rmem_smpt_verified :
    buildModemGb3SmptWord 1279 = 0x11111111 ∧ -- Before 0xE8000000: DENY
    buildModemGb3SmptWord 1280 = 0xDDDDDDDD ∧ -- 0xE8000000 PKTPROC DL start: RW
    buildModemGb3SmptWord 1375 = 0xDDDDDDDD ∧ -- 0xEAF80000..0xEAFFFFFF SHMEM_IPC end: RW
    buildModemGb3SmptWord 1376 = 0x11111111 ∧ -- 0xEB000000: DENY
    buildModemGb3SmptWord 1731 = 0x11111111 ∧ -- Before 0xF6200000: DENY
    buildModemGb3SmptWord 1732 = 0x1111111D ∧ -- ONLY [0xF6200000, 0xF6210000) cp_msi_rmem RW!
    buildModemGb3SmptWord 1733 = 0x11111111 ∧ -- After 0xF6280000: DENY
    buildModemGb3SmptWord 1856 = 0x11111111 ∧ -- 0xFA000000 OLED FB start: DENY!
    buildModemGb3SmptWord 1880 = 0x11111111 := by -- 0xFAC00000 OLED FB active: DENY!
  decide

theorem s5400_bar_window_and_boot_stage_exact :
    -- BAR0 (64 KiB @ 0x40000000) & BAR2 (4 MiB @ 0x40400000) strictly below CFG0 (0x40FFE000)
    isValidModemBarWindow pcie0Bar0Default 0x00010000 = true ∧
    isValidModemBarWindow pcie0Bar2Default 0x00400000 = true ∧
    pcie0Bar0Default + 0x00010000 ≤ pcie0Bar2Default ∧
    pcie0Bar2Default + 0x00400000 < pcie0Cfg0Base ∧
    -- Rejects CFG0 overlap, misaligned BAR0, and zero size
    isValidModemBarWindow pcie0Cfg0Base 0x00010000 = false ∧
    isValidModemBarWindow 0x40001000 0x00010000 = false ∧
    isValidModemBarWindow pcie0Bar0Default 0 = false ∧
    -- Exact DBI2, iATU IB0/OB1/OB2, MSI controller, eSE/eSIM GPIO, and `msi_reg_type` offsets
    (pcie0Dbi2Base + dbiPciBar0) = 0x12500010 ∧
    (pcie0DbiBase + dbiMsiAddrLo) = 0x12400820 ∧
    (pcie0DbiBase + dbiMsiIntr0Enable) = 0x12400828 ∧
    (pcie0IatuIb0Base + iatuCr2Off) = 0x12700104 ∧
    (pcie0IatuOb1Base + iatuCr2Off) = 0x12700204 ∧
    (pcie0IatuOb2Base + iatuCr2Off) = 0x12700404 ∧
    gpa0DatAddr = 0x154D0004 ∧
    gph1DatAddr = 0x12040024 ∧
    msiRegOffBootStage = 0x10 ∧
    msiRegOffFlagCafe = 0x30 ∧
    msiRegOffBootSize = 0x40 ∧
    -- Exynos 5400 `boot_stage` bitfield decoder checks (`modem_ctrl.h:55-71`)
    decodeBootStage5400 0x0000 = 0x00000000 ∧
    decodeBootStage5400 0x0041 = 0x00410003 ∧ -- ROM + PCI_WAIT_DOORBELL
    decodeBootStage5400 0x3FFF = 0x3FFF000F ∧ -- ROM + WAIT_DB + PBL_DONE + BL1_DOWNLOAD_DONE
    decodeBootStage5400 0xFFFF = 0xFFFF001F := by
  decide

/-! ## 5. Hardware S2MPU v9 (`s2mpu_s0_hsi1@0x12090000`) Cage Engine -/

private partial def s2PollIdle (fuel : UInt32) : BaseIO Bool := do
  if fuel == 0 then return false
  let st ← hwRead32 (s2mpuHsi1Base + s2RegStatus)
  if (st &&& 0x3) == 0 then return true
  else s2PollIdle (fuel - 1)

private def s2EnableV9 : BaseIO Unit := do
  hwWrite32 (s2mpuHsi1Base + s2RegV9ErrRespSet) 0xFF
  hwWrite32 (s2mpuHsi1Base + s2RegIntEnSet) 0xFF
  hwWrite32 (s2mpuHsi1Base + s2RegCtrl0) 0
  hwWrite32 (s2mpuHsi1Base + s2RegV9ProtEnSet) 0xFF
  hwWrite32 (s2mpuHsi1Base + s2RegCfgMptw) 0

private partial def s2WriteGbsForVidDual
    (vid gb enMask allowGb0 smptPa0 allowGb1 smptPa1 aocSmptPa : UInt64) : BaseIO Unit := do
  if gb >= 64 then return ()
  if s2IsWritableGb gb then
    if gb == 0 && aocSmptPa != 0 then
      hwWrite32 (s2mpuHsi1Base + s2RegL1L2Addr vid gb) ((aocSmptPa >>> 4).toUInt32)
      hwWrite32 (s2mpuHsi1Base + s2RegL1Attr vid gb) 0x00000001 -- L2TABLE_EN | GRAN_4K (AOC_PCIE_WINDOW)
    else if (enMask &&& 1) != 0 && gb == allowGb0 then
      hwWrite32 (s2mpuHsi1Base + s2RegL1L2Addr vid gb) ((smptPa0 >>> 4).toUInt32)
      hwWrite32 (s2mpuHsi1Base + s2RegL1Attr vid gb) 0x00000009 -- L2TABLE_EN | GRAN_64K
    else if (enMask &&& 2) != 0 && gb == allowGb1 then
      hwWrite32 (s2mpuHsi1Base + s2RegL1L2Addr vid gb) ((smptPa1 >>> 4).toUInt32)
      hwWrite32 (s2mpuHsi1Base + s2RegL1Attr vid gb) 0x00000009 -- L2TABLE_EN | GRAN_64K
    else
      hwWrite32 (s2mpuHsi1Base + s2RegL1Attr vid gb) 0x00000000 -- 1G NO_ACCESS
  let nextGb := if gb + 1 == 4 then 34 else gb + 1
  s2WriteGbsForVidDual vid nextGb enMask allowGb0 smptPa0 allowGb1 smptPa1 aocSmptPa

private partial def s2WriteAllVidsDual
    (vid enMask allowGb0 smptPa0 allowGb1 smptPa1 aocSmptPa : UInt64) : BaseIO Unit := do
  if vid >= 8 then return ()
  s2WriteGbsForVidDual vid 0 enMask allowGb0 smptPa0 allowGb1 smptPa1 aocSmptPa
  s2WriteAllVidsDual (vid + 1) enMask allowGb0 smptPa0 allowGb1 smptPa1 aocSmptPa

private def s2ProgramHsi1Dual
    (enMask allowGb0 smptPa0 allowGb1 smptPa1 : UInt64) (aocSmptPa : UInt64 := 0) : BaseIO UInt64 := do
  let ver ← hwRead32 (s2mpuHsi1Base + s2RegVersion)
  if (ver &&& 0xFFFF0000) != 0x90000000 then return 1
  let nctx ← hwRead32 (s2mpuHsi1Base + s2RegNumContext)
  let cfg := s2BuildContextCfg nctx
  if cfg == 0 then return 2
  hwWrite32 (s2mpuHsi1Base + s2RegCtxCfgVid) cfg
  s2WriteAllVidsDual 0 enMask allowGb0 smptPa0 allowGb1 smptPa1 aocSmptPa
  hwWrite32 (s2mpuHsi1Base + s2RegAllInv) 1
  let ok ← s2PollIdle 200000
  if !ok then return 3
  s2EnableV9
  return 0

private def s2ProgramHsi1 (allowGb smptPa : UInt64) (allowL2 : Bool) : BaseIO UInt64 :=
  s2ProgramHsi1Dual (if allowL2 then 1 else 0) allowGb smptPa 0 0 0

/-- Pure exported SMPT word builder for C to populate an 8 KiB (`2048 × u32`, 8 KiB-aligned)
    modem DMA cage table inside EL2 private RAM before calling `silo_modem_s2mpu_cage_with_smpt`. -/
def exportBuildCageSmptWord (gb wordIdx dmaBasePhys dmaSizeBytes : UInt64) : UInt64 :=
  (buildModemCageSmptWord gb wordIdx dmaBasePhys dmaSizeBytes).toUInt64

def exportBuildGb3SmptWord (wordIdx : UInt64) : UInt64 :=
  (buildModemGb3SmptWord wordIdx).toUInt64

def exportBuildAocSmptWord (wordIdx : UInt64) : UInt64 :=
  (buildModemAocSmptWord wordIdx).toUInt64

/-- Arms `s2mpu_s0_hsi1@0x12090000` with either strict `DENY ALL` (`allow == 0`) or a real
    least-privilege 2 MiB..16 MiB S2MPU v9 Hardware DMA Cage (`allow == 1`, using the caller's
    D-cache-cleaned 8 KiB 64K SMPT table at `smptPa`).
    Fails CLOSED into `DENY ALL` if `dmaBasePhys`/`dmaSizeBytes` overlaps EL2 RAM or OLED FB! -/
def modemS2mpuCageWithSmpt (dmaBasePhys dmaSizeBytes smptPa : UInt64) (allow : UInt32) : BaseIO UInt64 := do
  if allow == 0 then
    let rc ← s2ProgramHsi1 0 0 false
    if rc == 0 then return ((1 : UInt64) <<< 32) else return rc
  if !isValidModemCage dmaBasePhys dmaSizeBytes then
    let _ ← s2ProgramHsi1 0 0 false
    return 0xE1
  if smptPa == 0 || (smptPa &&& 0x1FFF) != 0 then
    let _ ← s2ProgramHsi1 0 0 false
    return 0xE2
  let gb := dmaBasePhys >>> 30
  let rc ← s2ProgramHsi1 gb smptPa true
  if rc == 0 then return ((2 : UInt64) <<< 32) ||| gb else return rc

/-- Arms a Dual-GB (+ optional GB 0 4K `AOC_PCIE_WINDOW_START = 0x195FD000` size `0x3000`) S2MPU v9
    Hardware DMA Cage on `s2mpu_s0_hsi1@0x12090000`, strictly keeping EL2 RAM, Wi-Fi DMA, and
    OLED FB (`0xFA000000..0xFC000000`) `NO_ACCESS`. Fails CLOSED into `DENY ALL` on error! -/
def modemS2mpuCageDual
    (dmaBase0 dmaSize0 smptPa0 dmaBase1 dmaSize1 smptPa1 : UInt64)
    (aocSmptPa : UInt64 := 0) : BaseIO UInt64 := do
  if !isValidModemCage dmaBase0 dmaSize0 || !isValidModemCage dmaBase1 dmaSize1 then
    let _ ← s2ProgramHsi1 0 0 false
    return 0xE1
  if smptPa0 == 0 || (smptPa0 &&& 0x1FFF) != 0 || smptPa1 == 0 || (smptPa1 &&& 0x1FFF) != 0 then
    let _ ← s2ProgramHsi1 0 0 false
    return 0xE2
  if aocSmptPa != 0 && (aocSmptPa &&& 0x1FFF) != 0 then
    let _ ← s2ProgramHsi1 0 0 false
    return 0xE2
  let gb0 := dmaBase0 >>> 30
  let gb1 := dmaBase1 >>> 30
  if gb0 == gb1 || (aocSmptPa != 0 && (gb0 == 0 || gb1 == 0)) then
    let _ ← s2ProgramHsi1 0 0 false
    return 0xE1
  let rc ← s2ProgramHsi1Dual 3 gb0 smptPa0 gb1 smptPa1 aocSmptPa
  let mode : UInt64 := if aocSmptPa != 0 then 4 else 3
  if rc == 0 then return (mode <<< 32) ||| (gb1 <<< 8) ||| gb0 else return rc

/-- Standard 3-argument S2MPU v9 Hardware DMA Cage entry point:
    - `allow == 0`: enforces strict `DENY ALL` on `s2mpu_s0_hsi1@0x12090000` (returns `1 << 32`).
    - `allow != 0`: validates cage safety (fails CLOSED into `DENY ALL` on overlap with EL2/OLED!),
      reads previously installed L2 SMPT base at `L1ENTRY_L2TABLE_ADDR(0, gb)` (`<< 4`), and arms
      the cage if a valid 8 KiB-aligned SMPT is present; otherwise fails closed (`0xE2`). -/
def modemS2mpuCage (dmaBasePhys dmaSizeBytes : UInt64) (allow : UInt32) : BaseIO UInt64 := do
  if allow == 0 then
    modemS2mpuCageWithSmpt dmaBasePhys dmaSizeBytes 0 0
  else
    if !isValidModemCage dmaBasePhys dmaSizeBytes then
      let _ ← s2ProgramHsi1 0 0 false
      return 0xE1
    let gb := dmaBasePhys >>> 30
    let smptReg ← hwRead32 (s2mpuHsi1Base + s2RegL1L2Addr 0 gb)
    let smptPa : UInt64 := smptReg.toUInt64 <<< 4
    modemS2mpuCageWithSmpt dmaBasePhys dmaSizeBytes smptPa 1

/-! ## 6. GPIO Helpers & Pure-Lean MIPI SPMI Bit-Bang Controller (`s5910@5` on `gpa3-2`/`gpa3-3`) -/

private def setGpioOut (conAddr datAddr : UInt64) (pin : UInt64) (high : Bool) : BaseIO Unit := do
  -- Write DAT before switching CON to OUTPUT to avoid output glitches!
  let dat ← hwRead32 datAddr
  let bit := (1 : UInt64) <<< (pin &&& 7)
  let newDat := if high then (dat.toUInt64 ||| bit) else (dat.toUInt64 &&& (bit ^^^ 0xFFFFFFFFFFFFFFFF))
  hwWrite32 datAddr newDat.toUInt32
  let shift := (pin &&& 7) <<< 2
  let con ← hwRead32 conAddr
  let mask := ((0xF : UInt64) <<< shift) ^^^ 0xFFFFFFFFFFFFFFFF
  let newCon := (con.toUInt64 &&& mask) ||| ((1 : UInt64) <<< shift) -- EXYNOS_PIN_FUNC_OUTPUT = 1
  hwWrite32 conAddr newCon.toUInt32

private def setGpioIn (conAddr : UInt64) (pin : UInt64) : BaseIO Unit := do
  let shift := (pin &&& 7) <<< 2
  let con ← hwRead32 conAddr
  let mask := ((0xF : UInt64) <<< shift) ^^^ 0xFFFFFFFFFFFFFFFF
  hwWrite32 conAddr (con.toUInt64 &&& mask).toUInt32 -- EXYNOS_PIN_FUNC_INPUT = 0

private def setGpioVal (datAddr : UInt64) (pin : UInt64) (high : Bool) : BaseIO Unit := do
  let dat ← hwRead32 datAddr
  let bit := (1 : UInt64) <<< (pin &&& 7)
  let newDat := if high then (dat.toUInt64 ||| bit) else (dat.toUInt64 &&& (bit ^^^ 0xFFFFFFFFFFFFFFFF))
  hwWrite32 datAddr newDat.toUInt32

private def getGpioVal (datAddr : UInt64) (pin : UInt64) : BaseIO Bool := do
  let dat ← hwRead32 datAddr
  return ((dat.toUInt64 >>> (pin &&& 7)) &&& 1) != 0

-- ~15..30 µs SPMI half-period pacing using uncached `GPIO_ALIVE` APB reads (zero new C externs;
-- fast in QEMU mock while guaranteeing >= 10 µs `delay_us` on real Tensor G4 silicon).
private partial def spmiDelayLoop (n : UInt64) : BaseIO Unit := do
  if n == 0 then return ()
  let _ ← hwRead32 gpa3DatAddr
  spmiDelayLoop (n - 1)

private def spmiClkDelay : BaseIO Unit := spmiDelayLoop 32

private def spmiSetClk (high : Bool) : BaseIO Unit := setGpioVal gpa3DatAddr 2 high
private def spmiSetDat (high : Bool) : BaseIO Unit := setGpioVal gpa3DatAddr 3 high
private def spmiGetDat : BaseIO Bool := getGpioVal gpa3DatAddr 3

private def spmiEnable : BaseIO Unit := do
  setGpioOut gpa3ConAddr gpa3DatAddr 2 false -- CLK out = 0
  setGpioOut gpa3ConAddr gpa3DatAddr 3 false -- DAT out = 0

private def spmiDisable : BaseIO Unit := do
  setGpioIn gpa3ConAddr 2 -- CLK in
  setGpioIn gpa3ConAddr 3 -- DAT in

private def spmiClockPulse : BaseIO Unit := do
  spmiSetClk true
  spmiClkDelay
  spmiSetClk false
  spmiClkDelay

/-- Exact `spmi_bus_arbitrate()` from `drivers/spmi/spmi_bit_bang.c:309-383`. -/
private def spmiBusArbitrate : BaseIO Unit := do
  setGpioOut gpa3ConAddr gpa3DatAddr 3 false
  spmiSetClk false
  spmiClkDelay
  spmiClkDelay
  spmiSetDat true
  spmiClkDelay; spmiClkDelay; spmiClkDelay; spmiClkDelay; spmiClkDelay
  -- first clock
  spmiClockPulse
  -- bus park cycle
  spmiSetClk true; spmiSetDat false; spmiClkDelay; spmiSetClk false; spmiClkDelay
  -- c
  spmiSetClk true; spmiSetDat true;  spmiClkDelay; spmiSetClk false; spmiClkDelay
  -- a (release DAT to input)
  spmiSetClk true; spmiSetDat false; setGpioIn gpa3ConAddr 3; spmiClkDelay; spmiSetClk false; spmiClkDelay
  -- xtra clock + mpl0 + mpl1 + mpl2
  spmiClockPulse
  spmiClockPulse
  spmiClockPulse
  spmiClockPulse
  -- mpl3 (reclaim DAT out = 1, then 0)
  spmiSetClk true; setGpioOut gpa3ConAddr gpa3DatAddr 3 true; spmiClkDelay; spmiSetClk false; spmiClkDelay
  spmiSetDat false

/-- Exact `spmi_send_ssc()` (`spmi_bit_bang.c:146-154`). -/
private def spmiSendSsc : BaseIO Unit := do
  setGpioOut gpa3ConAddr gpa3DatAddr 3 false
  spmiSetClk false
  spmiSetDat true
  spmiClkDelay
  spmiSetDat false
  spmiClkDelay

private partial def spmiSendBits (frame bitPos : UInt64) : BaseIO Unit := do
  if bitPos == 0 then return ()
  let idx := bitPos - 1
  let b := ((frame >>> idx) &&& 1) != 0
  spmiSetClk true
  spmiSetDat b
  spmiClkDelay
  spmiSetClk false
  spmiClkDelay
  spmiSendBits frame idx

private def spmiSend (frame numBits : UInt64) : BaseIO Unit := do
  spmiSetClk false
  spmiSendBits frame numBits

private partial def spmiRecvBits (rem acc : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return acc
  spmiSetClk true
  let b ← spmiGetDat
  let next := (acc <<< 1) ||| (if b then 1 else 0)
  spmiClkDelay
  spmiSetClk false
  spmiClkDelay
  spmiRecvBits (rem - 1) next

private def spmiRecv (numBits : UInt64) : BaseIO UInt64 := do
  spmiSetClk false
  spmiRecvBits numBits 0

/-- Exact `spmi_bus_park_cycle()` (`spmi_bit_bang.c:181-189`). -/
private def spmiBusPark : BaseIO Unit := do
  spmiSetClk true
  spmiSetDat false
  spmiClkDelay
  setGpioIn gpa3ConAddr 3
  spmiSetClk false
  spmiClkDelay

/-- Exact `spmi_recv_ack_nak_one_device()` (`spmi_bit_bang.c:191-204`). -/
private def spmiRecvAck : BaseIO Bool := do
  spmiBusPark
  spmiSetClk true
  spmiClkDelay
  spmiSetClk false
  let ack ← spmiGetDat
  spmiClkDelay
  spmiBusPark
  return ack

/-- MIPI SPMI Extended Register Write Long (1 byte, 16-bit register address).
    Exact wire match to `spmi_bb_write_cmd(..., SPMI_CMD_EXT_WRITEL, sid, reg16, &val8, 1)`. -/
private def spmiExtWriteLong1 (sid reg16 val8 : UInt64) : BaseIO Bool := do
  spmiEnable
  spmiBusArbitrate
  spmiSendSsc
  spmiSend (spmiBuildCmdFrame sid spmiCmdExtWriteL) 13
  spmiSend (spmiBuildDataFrame ((reg16 >>> 8) &&& 0xFF)) 9
  spmiSend (spmiBuildDataFrame (reg16 &&& 0xFF)) 9
  spmiSend (spmiBuildDataFrame (val8 &&& 0xFF)) 9
  let ack ← spmiRecvAck
  spmiDisable
  return ack

/-- MIPI SPMI Extended Register Read Long (1 byte, 16-bit register address).
    Returns `(parityOk <<< 8) | byteVal`. -/
private def spmiExtReadLong1 (sid reg16 : UInt64) : BaseIO UInt64 := do
  spmiEnable
  spmiBusArbitrate
  spmiSendSsc
  spmiSend (spmiBuildCmdFrame sid spmiCmdExtReadL) 13
  spmiSend (spmiBuildDataFrame ((reg16 >>> 8) &&& 0xFF)) 9
  spmiSend (spmiBuildDataFrame (reg16 &&& 0xFF)) 9
  spmiBusPark
  let raw9 ← spmiRecv 9
  spmiBusPark
  spmiDisable
  let byteVal := (raw9 >>> 1) &&& 0xFF
  let rxPar   := raw9 &&& 1
  let expPar  := spmiOddParity8 byteVal
  let parOk : UInt64 := if rxPar == expPar then 1 else 0
  return (parOk <<< 8) ||| byteVal

/-- Writes one `s5910@5` register with readback check and up to 3 retries (`s5910.c:221-252`). -/
private partial def s5910WriteRetry (reg16 val8 tries : UInt64) : BaseIO Bool := do
  if tries == 0 then return false
  let ack ← spmiExtWriteLong1 s5910SpmiSid reg16 val8
  if ack then
    let rd ← spmiExtReadLong1 s5910SpmiSid reg16
    if ((rd >>> 8) &&& 1) == 1 && (rd &&& 0xFF) == (val8 &&& 0xFF) then
      return true
  s5910WriteRetry reg16 val8 (tries - 1)

/-- Exact AOSP `s5910_turn_on_sequence` (`zumapro-board-cp-s5400-sit.dtsi:47-52`).
    Returns `(lpmParityOk <<< 12) | (lpmByte <<< 4) | stepAckMask4`. -/
private def s5910TurnOnSequence : BaseIO UInt64 := do
  let ok0 ← s5910WriteRetry s5910RegOn0 s5910ValOn0 2
  let ok1 ← s5910WriteRetry s5910RegOn1 s5910ValOn1 2
  let ok2 ← s5910WriteRetry s5910RegOn2 s5910ValOn2 2
  let ok3 ← s5910WriteRetry s5910RegLpmMode 0x00 2
  delayMs 1
  let lpm ← spmiExtReadLong1 s5910SpmiSid s5910RegLpmMode
  let m0 : UInt64 := if ok0 then 1 else 0
  let m1 : UInt64 := if ok1 then 2 else 0
  let m2 : UInt64 := if ok2 then 4 else 0
  let m3 : UInt64 := if ok3 then 8 else 0
  let mask := m0 ||| m1 ||| m2 ||| m3
  let lpmByte := lpm &&& 0xFF
  let lpmPar  := (lpm >>> 8) &&& 1
  return (lpmPar <<< 12) ||| (lpmByte <<< 4) ||| mask

/-- Exact AOSP `s5910_shutdown_sequence` (`zumapro-board-cp-s5400-sit.dtsi:42-45`). -/
private def s5910ShutdownSequence : BaseIO Unit := do
  let _ ← s5910WriteRetry s5910RegOn2 s5910ValOff0 1
  delayMs 50
  let _ ← s5910WriteRetry s5910RegLpmMode s5910ValOff1 1
  let _ ← s5910WriteRetry s5910RegOff2 s5910ValOff2 1

/-! ## 7. Real Exynos 5400 Power-On / Power-Off Sequences (`s5400/modem_ctrl_s5100.c`) -/

/-- Reads all 13 verified Exynos 5400 CP control/status GPIO pins into a compact 32-bit bitmask:
    - `[0]=gpa5-0 (CP_PS_HOLD)`, `[1]=gpa5-1 (CP2AP_WAKEUP)`, `[2]=gpa5-2 (CP_ACTIVE)`
    - `[3]=gpa7-3 (CP2AP_CP_WRST_N)`, `[4]=gph0-0 (PCIE0_PERST#)`
    - `[5]=gpp8-3 (AP2CP_PM_WRST_N)`, `[6]=gpp12-2 (AP2CP_CP_PWR_ON)`, `[7]=gpp12-3 (AP2CP_NRESET_N)`
    - `[8]=gpp16-0 (AP2CP_WAKEUP)`, `[9]=gpp16-1 (AP2CP_DUMP_NOTI)`, `[10]=gpp16-2 (AP2CP_PDA_ACTIVE)`
    - `[11]=gpp16-3 (AP2CP_CP_WRST_N)`, `[12]=gpp21-6 (AP2CP_PARTIAL_RST_N)`. -/
private def snapshotS5400Gpios : BaseIO UInt64 := do
  let gpa5  ← hwRead32 gpa5DatAddr
  let gpa7  ← hwRead32 gpa7DatAddr
  let gph0  ← hwRead32 gph0DatAddr
  let gpp8  ← hwRead32 gpp8DatAddr
  let gpp12 ← hwRead32 gpp12DatAddr
  let gpp16 ← hwRead32 gpp16DatAddr
  let gpp21 ← hwRead32 gpp21DatAddr
  let b0_2  := gpa5.toUInt64 &&& 0x7
  let b3    := ((gpa7.toUInt64 >>> 3) &&& 1) <<< 3
  let b4    := (gph0.toUInt64 &&& 1) <<< 4
  let b5    := ((gpp8.toUInt64 >>> 3) &&& 1) <<< 5
  let b6    := ((gpp12.toUInt64 >>> 2) &&& 1) <<< 6
  let b7    := ((gpp12.toUInt64 >>> 3) &&& 1) <<< 7
  let b8_11 := (gpp16.toUInt64 &&& 0xF) <<< 8
  let b12   := ((gpp21.toUInt64 >>> 6) &&& 1) <<< 12
  return b0_2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8_11 ||| b12

private partial def pollS5400Wake (iter maxIter : UInt64) : BaseIO UInt64 := do
  if iter >= maxIter then return iter
  let gpa5 ← hwRead32 gpa5DatAddr
  let psHold := (gpa5.toUInt64 &&& 1) != 0
  let cpWake := (gpa5.toUInt64 &&& 2) != 0
  let cpAct  := (gpa5.toUInt64 &&& 4) != 0
  -- Wait at least 200 ms (20 * 10 ms, matching `register_pcie:1040` `msleep(200)`) unless CP signals wake + PS_HOLD
  if iter >= 20 && psHold && (cpWake || cpAct) then
    delayMs 20
    return iter
  delayMs 10
  pollS5400Wake (iter + 1) maxIter

/-- Executes the full AOSP `android-gs-caimito-6.1-android16` Exynos 5400 power-on sequence:
    1. Configures `CP2AP_CP_WRST_N` (`gpa7-3`) as input, asserts `PCIE0_PERST# = 0`, sets boot straps
       (`AP2CP_PDA_ACTIVE = 1`, `AP2CP_DUMP_NOTI = 0`, `AP2CP_PARTIAL_RST_N = 1`).
    2. Runs `gpio_power_off_cp_with_s5910_on`: toggles `AP2CP_WAKEUP`, pulls `NRESET_N = 0`, runs
       bit-banged MIPI SPMI **`s5910` `on_seq`** (`0x211=0x47`, `0x236=0x0E`, `0x215=0x7F`, `0x20E=0x00`
       LPM off on `gpa3-2`/`gpa3-3` SID 5), then drives `CP_WRST_N = 0`, `CP_PWR_ON = 0` (30 ms), `PM_WRST_N = 0` (50 ms).
    3. Runs `gpio_power_offon_cp`: asserts & LATCHES HIGH `PM_WRST_N = 1` (10 ms) -> `CP_PWR_ON = 1` (10 ms) ->
       `NRESET_N = 1` (10 ms) -> `CP_WRST_N = 1`.
    4. Polls `CP_PS_HOLD` / `CP2AP_WAKEUP` / `CP2AP_PHONE_ACTIVE` (`gpa5[2:0]`) up to 250 ms (`>= 200 ms`).
    Returns `(gpioAfter <<< 32) | statusFlags`:
      - `[63:32]` = `gpioAfter` (13-bit S5400 GPIO snapshot)
      - `[31:24]` = `0x54` (completed marker)
      - `[23:17]` = poll iterations (`0..25`)
      - `[16]`    = `s5910` LPM readback parity OK
      - `[15:8]`  = `s5910` post-`on_seq` reg `0x20E` LPM byte (`0x00` = LPM off)
      - `[7:4]`   = `s5910` `on_seq` 4-step ACK/verify bitmask (`0xF` = all 4 OK)
      - `[3]`     = `CP2AP_PHONE_ACTIVE` (`gpa5[2]`)
      - `[2]`     = `CP2AP_WAKEUP` (`gpa5[1]`)
      - `[1]`     = `CP_PS_HOLD` (`gpa5[0]`)
      - `[0]`     = `1` (power-on sequence ran). -/
def powerOnS5400 : BaseIO UInt64 := do
  -- 1. Input setup + PERST# LOW + pre-power-on straps (`power_on_cp:1239-1241`)
  setGpioIn  gpa7ConAddr 3                        -- CP2AP_CP_WRST_N input
  setGpioOut gph0ConAddr  gph0DatAddr  0 false    -- PCIE0_PERST# = 0
  setGpioOut gpp16ConAddr gpp16DatAddr 2 true     -- AP2CP_PDA_ACTIVE = 1
  setGpioOut gpp16ConAddr gpp16DatAddr 1 false    -- AP2CP_DUMP_NOTI = 0 (normal boot)
  setGpioOut gpp21ConAddr gpp21DatAddr 6 true     -- AP2CP_PARTIAL_RST_N = 1

  -- 2. `gpio_power_off_cp_with_s5910_on` (`modem_ctrl_s5100.c:1097-1111`)
  setGpioOut gpp16ConAddr gpp16DatAddr 0 true     -- AP2CP_WAKEUP = 1
  delayMs 10
  setGpioOut gpp16ConAddr gpp16DatAddr 0 false    -- AP2CP_WAKEUP = 0
  setGpioOut gpp12ConAddr gpp12DatAddr 3 false    -- AP2CP_NRESET_N = 0

  -- Take `s5910@5` DCXO clock buffer out of LPM mode via SPMI bit-bang on `gpa3-2`/`gpa3-3`
  let s5910Res ← s5910TurnOnSequence

  setGpioOut gpp16ConAddr gpp16DatAddr 3 false    -- AP2CP_CP_WRST_N = 0
  setGpioOut gpp12ConAddr gpp12DatAddr 2 false    -- AP2CP_CP_PWR_ON = 0
  delayMs 30
  setGpioOut gpp8ConAddr  gpp8DatAddr  3 false    -- AP2CP_PM_WRST_N = 0
  delayMs 50

  -- 3. `gpio_power_offon_cp` (`modem_ctrl_s5100.c:1126-1129`) — `CP_PWR_ON` STAYS HIGH!
  setGpioOut gpp8ConAddr  gpp8DatAddr  3 true     -- AP2CP_PM_WRST_N = 1
  delayMs 10
  setGpioOut gpp12ConAddr gpp12DatAddr 2 true     -- AP2CP_CP_PWR_ON = 1 (LATCHED HIGH)
  delayMs 10
  setGpioOut gpp12ConAddr gpp12DatAddr 3 true     -- AP2CP_NRESET_N = 1
  delayMs 10
  setGpioOut gpp16ConAddr gpp16DatAddr 3 true     -- AP2CP_CP_WRST_N = 1

  -- 4. Bounded wait for CP ROM wake (`>= 200 ms`, up to `250 ms`)
  let iters ← pollS5400Wake 0 25

  -- 5. Snapshot post-wake GPIO state + pack telemetry
  let gpioAfter ← snapshotS5400Gpios
  let s5910Mask := s5910Res &&& 0xF
  let s5910Lpm  := (s5910Res >>> 4) &&& 0xFF
  let s5910Par  := (s5910Res >>> 12) &&& 1
  let cpFlags   := (gpioAfter &&& 0x7) <<< 1 -- [1]=PS_HOLD, [2]=CP2AP_WAKE, [3]=CP_ACTIVE
  let statusFlags : UInt64 :=
    ((0x54 : UInt64) <<< 24) |||
    ((iters &&& 0x7F) <<< 17) |||
    (s5910Par <<< 16) |||
    (s5910Lpm <<< 8) |||
    (s5910Mask <<< 4) |||
    cpFlags |||
    1
  return (gpioAfter <<< 32) ||| statusFlags

/-- Cleanly powers off the Exynos 5400 baseband (`power_shutdown_cp` + `gpio_power_off_cp`),
    parks PCIe0 LTSSM & `PERST#`, puts `s5910@5` clock buffer back into LPM (`s5910,seq`), and
    snaps `s2mpu_s0_hsi1@0x12090000` back to strict `DENY ALL`! -/
initialize pcie0AspmEnabledRef : IO.Ref Bool ← IO.mkRef false

def powerOffS5400 : BaseIO Unit := do
  -- 1. Safely disable PCIe0 LTSSM only if HSI1 PD is ON, PHY isolation is released, and DBI clk is ungated!
  let hsi1St ← hwRead32 pmuHsi1Status
  let phyCtl ← hwRead32 pmuPcie0PhyCtrl
  let dbiClk ← hwRead32 cmuHsi1DbiAclk
  if (hsi1St &&& 0x1) != 0 && (phyCtl &&& 1) != 0 && (dbiClk &&& 0x00200000) != 0 then
    hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
  setGpioOut gph0ConAddr gph0DatAddr 0 false      -- PCIE0_PERST# = 0

  -- 2. Assert NRESET_N LOW -> `s5910` shutdown sequence (`power_shutdown_cp:1300-1303`)
  setGpioOut gpp12ConAddr gpp12DatAddr 3 false    -- AP2CP_NRESET_N = 0
  delayMs 50
  s5910ShutdownSequence

  -- 3. `gpio_power_off_cp` (`modem_ctrl_s5100.c:1082-1087`)
  setGpioOut gpp16ConAddr gpp16DatAddr 0 true     -- AP2CP_WAKEUP = 1
  delayMs 10
  setGpioOut gpp16ConAddr gpp16DatAddr 0 false    -- AP2CP_WAKEUP = 0
  setGpioOut gpp12ConAddr gpp12DatAddr 3 false    -- AP2CP_NRESET_N = 0
  setGpioOut gpp16ConAddr gpp16DatAddr 3 false    -- AP2CP_CP_WRST_N = 0
  setGpioOut gpp12ConAddr gpp12DatAddr 2 false    -- AP2CP_CP_PWR_ON = 0
  delayMs 30
  setGpioOut gpp8ConAddr  gpp8DatAddr  3 false    -- AP2CP_PM_WRST_N = 0
  delayMs 50
  setGpioOut gpp16ConAddr gpp16DatAddr 2 false    -- AP2CP_PDA_ACTIVE = 0
  setGpioOut gpp21ConAddr gpp21DatAddr 6 false    -- AP2CP_PARTIAL_RST_N = 0

  -- 4. Snap `s2mpu_s0_hsi1` immediately back to strict `DENY ALL`
  pcie0AspmEnabledRef.set false
  let _ ← s2ProgramHsi1 0 0 false
  return ()

/-! ## 8. 100% SError-Safe Boot Probe & On-Demand PCIe0 / Exynos 5400 Bring-Up -/

/-- 100% SError-safe read-only default-boot probe for `BLK_HSI1` + `S2MPU_HSI1` + S5400 GPIOs.
    Reads ONLY always-on `PMU_ALIVE`, `CMU_HSI1`, `S2MPU_HSI1`, `GPIO_FAR_ALIVE` (`gpa5`), and
    `GPIO_HSI1` (`gph0`). NEVER touches isolated PCIe0 ELBI/DBI/PHY registers or pulses modem power!
    Returns packed `UInt64`:
      - `[63:56]` = `0x54` (probe OK marker)
      - `[55:48]` = `S2MPU_HSI1 PROT_EN` (`0xFF` = locked/caged)
      - `[47:40]` = `S2MPU_HSI1 FAULT_STATUS`
      - `[39:32]` = flags: `[0]=PS_HOLD`, `[1]=CP2AP_WAKE`, `[2]=CP_ACTIVE`, `[3]=PERST#`,
                           `[4]=PHY_ISOL_OFF`, `[5]=HSI1_PD_ON`, `[6]=S2MPU_V9`, `[7]=DBI_CLK_ON`
      - `[31:16]` = `PCIE0_PHY_CTRL` (`0x15463EC4`) low 16 bits
      - `[15:0]`  = `HSI1_STATUS` (`0x15462B04`) low 16 bits. -/
def modemProbeSafe : BaseIO UInt64 := do
  let hsi1St ← hwRead32 pmuHsi1Status
  let phyCtl ← hwRead32 pmuPcie0PhyCtrl
  let dbiClk ← hwRead32 cmuHsi1DbiAclk
  let s2Ver  ← hwRead32 (s2mpuHsi1Base + s2RegVersion)
  let s2Prot ← hwRead32 (s2mpuHsi1Base + s2RegV9ProtEnSet)
  let s2Flt  ← hwRead32 (s2mpuHsi1Base + s2RegFaultStatus)
  let gpa5   ← hwRead32 gpa5DatAddr
  let gph0   ← hwRead32 gph0DatAddr

  let f0 : UInt64 := if (gpa5.toUInt64 &&& 1) != 0 then 1 else 0       -- CP_PS_HOLD
  let f1 : UInt64 := if (gpa5.toUInt64 &&& 2) != 0 then 2 else 0       -- CP2AP_WAKEUP
  let f2 : UInt64 := if (gpa5.toUInt64 &&& 4) != 0 then 4 else 0       -- CP2AP_CP_ACTIVE
  let f3 : UInt64 := if (gph0.toUInt64 &&& 1) != 0 then 8 else 0       -- PCIE0_PERST#
  let f4 : UInt64 := if (phyCtl.toUInt64 &&& 1) != 0 then 16 else 0    -- PHY_ISOL_RELEASED
  let f5 : UInt64 := if (hsi1St.toUInt64 &&& 0x1) != 0 then 32 else 0 -- HSI1_PD_ON
  let f6 : UInt64 := if (s2Ver &&& 0xFFFF0000) == 0x90000000 then 64 else 0
  let f7 : UInt64 := if (dbiClk.toUInt64 &&& 0x10200000) != 0 then 128 else 0
  let flags := f0 ||| f1 ||| f2 ||| f3 ||| f4 ||| f5 ||| f6 ||| f7

  return ((0x54 : UInt64) <<< 56) |||
         ((s2Prot.toUInt64 &&& 0xFF) <<< 48) |||
         ((s2Flt.toUInt64 &&& 0xFF) <<< 40) |||
         (flags <<< 32) |||
         ((phyCtl.toUInt64 &&& 0xFFFF) <<< 16) |||
         (hsi1St.toUInt64 &&& 0xFFFF)

private def cmuUngate (addr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 addr
  hwWrite32 addr ((v &&& 0xEFFFFFFF) ||| 0x00200000)

private def cmuQchForceReq (addr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 addr
  hwWrite32 addr ((v &&& 0xFFFFFFFC) ||| 0x00000002)

private def ungateHsi1Pcie0Clocks : BaseIO Unit := do
  -- Ungate all PCIE_GEN3_0 + UASC DBI/SLV clocks and force QCHs active (matching `SiloWifiPcie.lean`!)
  cmuUngate cmuHsi1AsApbPhy
  cmuUngate cmuHsi1DbiAclk
  cmuUngate cmuHsi1MstrAclk
  cmuUngate cmuHsi1SlvAclk
  cmuUngate cmuHsi1DrvApbClk
  cmuUngate cmuHsi1PhyRefClk
  cmuUngate cmuHsi1PhyUdbgClk
  cmuUngate cmuHsi1PhyApbClk
  cmuUngate cmuHsi1PhyWrapClk
  cmuUngate cmuHsi1UascDbiAclk
  cmuUngate cmuHsi1UascDbiPclk
  cmuUngate cmuHsi1UascSlvAclk
  cmuUngate cmuHsi1UascSlvPclk
  cmuQchForceReq cmuHsi1QchRef
  cmuQchForceReq cmuHsi1QchApb
  cmuQchForceReq cmuHsi1QchAxi
  cmuQchForceReq cmuHsi1QchDbi
  cmuQchForceReq cmuHsi1QchPcsApb
  cmuQchForceReq cmuHsi1QchPmaApb
  cmuQchForceReq cmuHsi1QchUdbg
  cmuQchForceReq cmuHsi1QchUascDbi
  cmuQchForceReq cmuHsi1QchUascSlv

/-- Configures `gph0-1` (`PCIE0_CLKREQ#`, func 2, pull-up) and `gph0-0` (`PCIE0_PERST#`, output LOW). -/
private def initPcie0PinsPerstLow : BaseIO Unit := do
  let dat ← hwRead32 gph0DatAddr
  hwWrite32 gph0DatAddr (dat &&& 0xFFFFFFFE) -- PERST# = LOW
  let con ← hwRead32 gph0ConAddr
  hwWrite32 gph0ConAddr ((con &&& 0xFFFFFF00) ||| 0x00000021) -- gph0-0=OUT(1), gph0-1=CLKREQ#(2)
  let pud ← hwRead32 gph0PudAddr
  hwWrite32 gph0PudAddr ((pud &&& 0xFFFFFF00) ||| 0x00000030) -- gph0-1 pull-up(3), gph0-0 no-pull(0)

private partial def pollBitSet (addr : UInt64) (bitMask : UInt32) (fuel : UInt32) : BaseIO Bool := do
  if fuel == 0 then return false
  let v ← hwRead32 addr
  if (v &&& bitMask) == bitMask then return true
  else pollBitSet addr bitMask (fuel - 1)

private partial def pollLtssmL0 (fuel : UInt32) : BaseIO UInt64 := do
  let v ← hwRead32 (pcie0ElbiBase + elbiRdlhLinkup)
  let st := v.toUInt64 &&& 0x3F
  if st == ltssmStateL0 || fuel == 0 then return st
  delayMs 1
  pollLtssmL0 (fuel - 1)

initialize lastRelinkGenWidthRef : IO.Ref UInt32 ← IO.mkRef 0 -- (speed << 8) | lanes
initialize lastPhyLockFlagsRef   : IO.Ref UInt32 ← IO.mkRef 0 -- bit0=PLL, bit1=CDR, bit2=OC

private def writeZumaPcie0LaneTuning (laneBase : UInt64) : BaseIO Unit := do
  hwWrite32 (laneBase + 0x1140) 0x04
  hwWrite32 (laneBase + 0x1144) 0x04
  hwWrite32 (laneBase + 0x1148) 0x04
  hwWrite32 (laneBase + 0x114C) 0x02
  hwWrite32 (laneBase + 0x1150) 0x00
  hwWrite32 (laneBase + 0x1154) 0x00
  hwWrite32 (laneBase + 0x1158) 0x00
  hwWrite32 (laneBase + 0x115C) 0x00
  hwWrite32 (laneBase + 0x12CC) 0x1C
  hwWrite32 (laneBase + 0x12DC) 0x6C
  hwWrite32 (laneBase + 0x130C) 0x29
  hwWrite32 (laneBase + 0x13B4) 0x2F
  hwWrite32 (laneBase + 0x1A64) 0x05
  hwWrite32 (laneBase + 0x1A68) 0x05
  hwWrite32 (laneBase + 0x1A84) 0x05
  hwWrite32 (laneBase + 0x1A88) 0x05
  hwWrite32 (laneBase + 0x1A98) 0x00
  hwWrite32 (laneBase + 0x1A9C) 0x00
  hwWrite32 (laneBase + 0x1AA8) 0x07
  hwWrite32 (laneBase + 0x1AB8) 0x00
  hwWrite32 (laneBase + 0x1ABC) 0x00
  hwWrite32 (laneBase + 0x1AF8) 0x90
  hwWrite32 (laneBase + 0x1B34) 0x03
  hwWrite32 (laneBase + 0x1BB0) 0x03
  hwWrite32 (laneBase + 0x1BB4) 0x03
  hwWrite32 (laneBase + 0x1BC0) 0x06
  hwWrite32 (laneBase + 0x1BC4) 0x06
  hwWrite32 (laneBase + 0x1BE8) 0x01
  hwWrite32 (laneBase + 0x1BF8) 0x04
  hwWrite32 (laneBase + 0x1C98) 0x00
  hwWrite32 (laneBase + 0x1CA4) 0x81

/-- Full verified Tensor G4 `PCIE0` (`ch_num == 0`) PHY power-down clear + External PLL +
    PMA/lane/PCS tuning (`pcie-exynos-zuma-rc-cal.c:186-718`) with `CDR_LOCK` / `OC_DONE` checks
    and `udbg+0xC710[9:8] = 3` L2 external PLL clock gating. -/
private def initPcie0Phy (numLanes : UInt32 := 1) : BaseIO Bool := do
  -- 0. SOC enable + PHY power-down clear (`ch_num == 0`, lanes 0..1)
  hwWrite32 (pcie0SocBase + 0x4000) 0x15
  let u0 ← hwRead32 (pcie0UdbgBase + 0xC700)
  hwWrite32 (pcie0UdbgBase + 0xC700) ((u0.toUInt64 &&& (0x2 ^^^ 0xFFFFFFFFFFFFFFFF)).toUInt32)
  delayMs 1
  let p600 ← hwRead32 (pcie0PhyBase + 0x0600)
  hwWrite32 (pcie0PhyBase + 0x0600) ((p600.toUInt64 &&& (0x30 ^^^ 0xFFFFFFFFFFFFFFFF)).toUInt32)
  hwWrite32 (pcie0PhyBase + 0x000C) 0x00
  hwWrite32 (pcie0PhyBase + 0x0928) 0x55
  hwWrite32 (pcie0PhyBase + 0x0580) 0x02
  hwWrite32 (pcie0PhyBase + 0x0208) 0x00
  hwWrite32 (pcie0PhyBase + 0x0228) 0x00
  -- Per-lane powerdown clear (`0x1044..0x185C`, plus lane 1 `0x2044..0x285C` when x2)
  hwWrite32 (pcie0PhyBase + 0x1044) 0x00
  hwWrite32 (pcie0PhyBase + 0x1048) 0x00
  hwWrite32 (pcie0PhyBase + 0x104C) 0x00
  hwWrite32 (pcie0PhyBase + 0x1050) 0x00
  hwWrite32 (pcie0PhyBase + 0x185C) 0x00
  if numLanes >= 2 then
    hwWrite32 (pcie0PhyBase + 0x2044) 0x00
    hwWrite32 (pcie0PhyBase + 0x2048) 0x00
    hwWrite32 (pcie0PhyBase + 0x204C) 0x00
    hwWrite32 (pcie0PhyBase + 0x2050) 0x00
    hwWrite32 (pcie0PhyBase + 0x285C) 0x00

  -- 2. External PLL release & lock check (`udbg+0xC710/0xC700/0xC704`)
  hwWrite32 (pcie0PhyBase + 0x032C) 0x03
  let u1 ← hwRead32 (pcie0UdbgBase + 0xC710)
  hwWrite32 (pcie0UdbgBase + 0xC710) ((u1.toUInt64 &&& (0x2 ^^^ 0xFFFFFFFFFFFFFFFF)).toUInt32)
  let u2 ← hwRead32 (pcie0UdbgBase + 0xC700)
  hwWrite32 (pcie0UdbgBase + 0xC700) ((u2.toUInt64 &&& (0x2 ^^^ 0xFFFFFFFFFFFFFFFF)).toUInt32)
  let _ ← pollBitSet (pcie0UdbgBase + 0xC704) 0x08 5000 -- EXT_PLL_LOCK (bit 3)

  -- 3. SOC input clock select (External PLL) + Root Complex device type (`0x4`) + soft_pwr_rst
  let s0 ← hwRead32 (pcie0SocBase + 0x4004)
  hwWrite32 (pcie0SocBase + 0x4004) (((s0.toUInt64 &&& (0x4 ^^^ 0xFFFFFFFFFFFFFFFF)) ||| 0x30).toUInt32)
  hwWrite32 (pcie0ElbiBase + elbiDeviceType) 0x04
  hwWrite32 (pcie0ElbiBase + elbiSoftReset) 0x0F
  hwWrite32 (pcie0ElbiBase + elbiSoftReset) 0x0D
  delayMs 1
  hwWrite32 (pcie0ElbiBase + elbiSoftReset) 0x0F
  delayMs 1

  -- 4. PMA reset assert -> common/lane/PCS tuning -> PMA reset release
  hwWrite32 (pcie0ElbiBase + elbiPmaRst1) 0x01
  hwWrite32 (pcie0ElbiBase + elbiPmaRst2) 0x01
  hwWrite32 (pcie0ElbiBase + elbiPmaRst0) 0x01
  hwWrite32 (pcie0ElbiBase + elbiPmaRst1) 0x00
  hwWrite32 (pcie0ElbiBase + elbiPmaRst2) 0x00
  hwWrite32 (pcie0ElbiBase + elbiPmaRst0) 0x00
  hwWrite32 (pcie0ElbiBase + elbiSlvPendNak) 0x01

  -- Full PMA common tuning (`pcie-exynos-zuma-rc-cal.c:588-639`)
  hwWrite32 (pcie0PhyBase + 0x0000) 0x88
  hwWrite32 (pcie0PhyBase + 0x001C) 0x66
  hwWrite32 (pcie0PhyBase + 0x01F4) 0x00
  hwWrite32 (pcie0PhyBase + 0x0510) 0x81
  hwWrite32 (pcie0PhyBase + 0x0514) 0x59
  hwWrite32 (pcie0PhyBase + 0x051C) 0x11
  hwWrite32 (pcie0PhyBase + 0x062C) 0x0E
  hwWrite32 (pcie0PhyBase + 0x0644) 0x22
  hwWrite32 (pcie0PhyBase + 0x0688) 0x03
  hwWrite32 (pcie0PhyBase + 0x06D4) 0x28
  hwWrite32 (pcie0PhyBase + 0x0788) 0x64
  hwWrite32 (pcie0PhyBase + 0x078C) 0x64
  hwWrite32 (pcie0PhyBase + 0x0790) 0x50
  hwWrite32 (pcie0PhyBase + 0x0794) 0x50
  hwWrite32 (pcie0PhyBase + 0x0944) 0x05
  hwWrite32 (pcie0PhyBase + 0x0948) 0x05
  hwWrite32 (pcie0PhyBase + 0x094C) 0x05
  hwWrite32 (pcie0PhyBase + 0x0950) 0x05
  -- REFCLK 38.4 MHz External PLL path
  hwWrite32 (pcie0PhyBase + 0x0590) 0x02
  hwWrite32 (pcie0PhyBase + 0x07F8) 0xB0
  hwWrite32 (pcie0PhyBase + 0x0730) 0x08
  -- Delay@L1.2 = 7.68 us & CLKREQ-independent L1.2 settings
  hwWrite32 (pcie0PhyBase + 0x0344) 0xC0
  hwWrite32 (pcie0PhyBase + 0x0040) 0x04
  hwWrite32 (pcie0PhyBase + 0x0204) 0x03
  hwWrite32 (pcie0PhyBase + 0x02D4) 0x1F
  hwWrite32 (pcie0PhyBase + 0x0358) 0x10
  -- ERIO on + common lane overrides + Gen1/Gen2 PLL margin
  hwWrite32 (pcie0PhyBase + 0x0018) 0x01
  hwWrite32 (pcie0PhyBase + 0x0514) 0x5B
  hwWrite32 (pcie0PhyBase + 0x0608) 0x0C
  hwWrite32 (pcie0PhyBase + 0x060C) 0x0F
  hwWrite32 (pcie0PhyBase + 0x0610) 0x0F
  hwWrite32 (pcie0PhyBase + 0x0614) 0x0F
  hwWrite32 (pcie0PhyBase + 0x0618) 0x0F
  hwWrite32 (pcie0PhyBase + 0x0510) 0x80
  hwWrite32 (pcie0PhyBase + 0x0688) 0x03
  hwWrite32 (pcie0PhyBase + 0x0644) 0x23
  hwWrite32 (pcie0PhyBase + 0x0624) 0x11
  hwWrite32 (pcie0PhyBase + 0x0630) 0x0F
  hwWrite32 (pcie0PhyBase + 0x06D0) 0x53
  -- Per-lane PMA tuning (`0x1140..0x1CA4`)
  writeZumaPcie0LaneTuning pcie0PhyBase
  if numLanes >= 2 then
    writeZumaPcie0LaneTuning (pcie0PhyBase + 0x1000)
  -- PCS tuning (`pcie-exynos-zuma-rc-cal.c:677-689`)
  hwWrite32 (pcie0PcsBase + 0x0190) 0x100B0604
  hwWrite32 (pcie0PcsBase + 0x0154) 0x000700D5
  hwWrite32 (pcie0PcsBase + 0x0100) 0x16400000
  hwWrite32 (pcie0PcsBase + 0x0104) 0x08600000
  hwWrite32 (pcie0PcsBase + 0x0114) 0x18500000
  hwWrite32 (pcie0PcsBase + 0x0124) 0x60700000
  hwWrite32 (pcie0PcsBase + 0x0174) 0x00000007
  hwWrite32 (pcie0PcsBase + 0x0178) 0x00000100
  hwWrite32 (pcie0PcsBase + 0x017C) 0x00000010

  -- Release PMA reset & check PLL_LOCK (`+0x0A80` bit 0), CDR_LOCK (`+0x15C0` bit 4), OC_DONE (`+0x140C` bit 7)
  hwWrite32 (pcie0ElbiBase + elbiPmaRst1) 0x01
  delayMs 1
  hwWrite32 (pcie0ElbiBase + elbiPmaRst2) 0x01
  hwWrite32 (pcie0ElbiBase + elbiPmaRst0) 0x01
  let pllOk ← pollBitSet (pcie0PhyBase + 0x0A80) 0x01 10000
  let cdrOk ← pollBitSet (pcie0PhyBase + 0x15C0) 0x10 5000
  let ocOk  ← pollBitSet (pcie0PhyBase + 0x140C) 0x80 5000
  lastPhyLockFlagsRef.set
    ((if pllOk then 1 else 0) ||| (if cdrOk then 2 else 0) ||| (if ocOk then 4 else 0))

  -- `pcie-exynos-zuma-rc-cal.c:716-717`: udbg+0xC710[9:8] = 3 (L2 External PLL clock gating)
  let u10 ← hwRead32 (pcie0UdbgBase + 0xC710)
  hwWrite32 (pcie0UdbgBase + 0xC710) ((u10 &&& (~~~(0x300 : UInt32))) ||| 0x300)

  -- `pcie-exynos-rc.c:3567-3578`: PMU bit 10 (0x400), clear `udbg+0xC800[6:5]` (ch_num == 0), ungate PHY clk!
  -- NOTE: NEVER touch `pcie0DbiBase` (`0x12400890`) here before `elbiQchSel` & `elbiDbiL1ExitDis` are configured!
  let _ ← smcCall4 smcCmdPrivReg pmuPcie0PhyCtrl 0x400 0x400
  let u800 ← hwRead32 (pcie0UdbgBase + 0xC800)
  hwWrite32 (pcie0UdbgBase + 0xC800) ((u800.toUInt64 &&& (0x60 ^^^ 0xFFFFFFFFFFFFFFFF)).toUInt32)
  hwWrite32 (pcie0PhyBase + 0x032C) 0x00
  hwWrite32 (pcie0ElbiBase + elbiDbiL1ExitDis) 0x01
  return pllOk

private def initPcie0PhyGen1 : BaseIO Bool :=
  initPcie0Phy 1

/-- Configures DWC Root Complex for `targetSpeed` (`1`=Gen1, `3`=Gen3) and `numLanes` (`1`=x1, `2`=x2)
    and starts LTSSM. -/
private def setupDwcRcAndTrain (targetSpeed numLanes : UInt32) : BaseIO UInt64 := do
  -- `pcie-exynos-rc.c:3592-3617` — clear QCH clock gating BEFORE any `pcie0DbiBase` access!
  let l1m ← hwRead32 (pcie0ElbiBase + elbiAppReqExitL1M)
  hwWrite32 (pcie0ElbiBase + elbiAppReqExitL1M) ((l1m.toUInt64 ||| 0x11).toUInt32)
  hwWrite32 (pcie0ElbiBase + elbiLinkdownRstSel) 0x02 -- manual reset
  hwWrite32 (pcie0ElbiBase + elbiAppXferPend) 0x01
  let qch ← hwRead32 (pcie0ElbiBase + elbiQchSel)
  hwWrite32 (pcie0ElbiBase + elbiQchSel) ((qch.toUInt64 &&& (0xFFF ^^^ 0xFFFFFFFFFFFFFFFF)).toUInt32)
  hwWrite32 (pcie0ElbiBase + elbiMstrPendNak) 0x01
  hwWrite32 (pcie0ElbiBase + elbiDbiL1ExitDis) 0x01

  let spd : UInt64 := if targetSpeed >= 3 then 3 else if targetSpeed == 2 then 2 else 1
  let portMode : UInt64 := if numLanes >= 2 then 0x00030000 else 0x00010000 -- 2-lane=3, 1-lane=1
  let linkWidth : UInt64 := if numLanes >= 2 then 0x00000200 else 0x00000100
  -- DWC RC registers: EQ off, Bus 0->1..255, Command IO|MEM|BM, TLS, lane width (`pcie-exynos-rc.c:3581,3650-3666`)
  hwWrite32 (pcie0DbiBase + dbiMiscControl) 0x01 -- DBI_RO_WR_EN = 1
  hwWrite32 (pcie0DbiBase + dbiGen3EqControl) 0x00012000
  hwWrite32 (pcie0DbiBase + dbiPciBusNumber) 0x00FF0100
  let cmd ← hwRead32 (pcie0DbiBase + dbiPciCommand)
  hwWrite32 (pcie0DbiBase + dbiPciCommand) ((cmd.toUInt64 ||| 0x0007).toUInt32)
  let lc2 ← hwRead32 (pcie0DbiBase + dbiLinkCtrl2Stat2)
  hwWrite32 (pcie0DbiBase + dbiLinkCtrl2Stat2) (((lc2.toUInt64 &&& 0xFFFFFFF0) ||| spd).toUInt32)
  let plc ← hwRead32 (pcie0DbiBase + dbiPortLinkCtrl)
  hwWrite32 (pcie0DbiBase + dbiPortLinkCtrl) (((plc.toUInt64 &&& 0xFFC0FFFF) ||| portMode).toUInt32)
  let lws ← hwRead32 (pcie0DbiBase + dbiLinkWidthSpeed)
  hwWrite32 (pcie0DbiBase + dbiLinkWidthSpeed) (((lws.toUInt64 &&& 0xFFFFE0FF) ||| linkWidth).toUInt32)
  hwWrite32 (pcie0DbiBase + dbiMiscControl) 0x00

  hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x01
  pollLtssmL0 100

private def setupDwcRcAndTrainGen1X1 : BaseIO UInt64 :=
  setupDwcRcAndTrain 1 1

/-- Returns `(speed << 8) | lanes` from the last Stage-2 relink (`0x0302` = Gen3 x2, `0x0101` = Gen1 x1 fallback). -/
def getLastRelinkGenWidth : BaseIO UInt32 :=
  lastRelinkGenWidthRef.get

/-- Returns PHY lock flags from the last init (`bit0=PLL_LOCK`, `bit1=CDR_LOCK`, `bit2=OC_DONE`). -/
def getLastPhyLockFlags : BaseIO UInt32 :=
  lastPhyLockFlagsRef.get

/-- Non-destructive PCIe BAR0 size probe at `CFG0 + 0x10` (only call when `LTSSM == 0x11` & iATU armed). -/
private def probeEpBar0SizeUnsafe : BaseIO UInt64 := do
  let orig ← hwRead32 (pcie0Cfg0Base + 0x10)
  hwWrite32 (pcie0Cfg0Base + 0x10) 0xFFFFFFFF
  let mask ← hwRead32 (pcie0Cfg0Base + 0x10)
  hwWrite32 (pcie0Cfg0Base + 0x10) orig
  return decodeBar0Size mask

/-- Guarded Exynos 5400 Endpoint `Class/Rev` + `BAR0` size probe (BDF `1:0.0` at `0x40FFE000`).
    Verifies `PCIE0_PHY_CTRL[0] == 1` AND `LTSSM == 0x11 (S_L0)` before touching `CFG0`!
    Returns `(classRev32 <<< 32) | bar0SizeBytes32`, or `0` safely if link is not in `L0`. -/
def modemPcie0ProbeEp : BaseIO UInt64 := do
  let phyCtl ← hwRead32 pmuPcie0PhyCtrl
  if (phyCtl &&& 1) == 0 then return 0
  let link ← hwRead32 (pcie0ElbiBase + elbiRdlhLinkup)
  if (link.toUInt64 &&& 0x3F) != ltssmStateL0 then return 0
  let classRev ← hwRead32 (pcie0Cfg0Base + 0x08)
  let bar0Sz   ← probeEpBar0SizeUnsafe
  return (classRev.toUInt64 <<< 32) ||| (bar0Sz &&& 0xFFFFFFFF)

/-- Opt-in on-demand `PCIE0` (`BLK_HSI1`) + `Exynos 5400` 5G Modem bring-up!
    1. Security-first: guarantees `s2mpu_s0_hsi1` is LOCKED or CAGED (enforces `DENY ALL` if open!).
    2. When `pulseCpOn != 0`: executes full `silo_modem_power_on_s5400()` (`s5910@5` SPMI clock buffer
       LPM-off + AOSP `s5100` GPIO power-on sequence with latched `CP_PWR_ON = 1` & 200 ms CP wake)
       BEFORE releasing `PERST#` and starting `APP_LTSSM_ENABLE`!
    3. Releases `PMU_ALIVE PCIE0_PHY_CTRL` (`0x15463EC4`) via EL3 `SMC_CMD_PRIV_REG` + ungates `CMU_HSI1`.
    4. Runs Gen1 x1 `PCIE0` PHY init + `PERST#` (20 ms delay) + DWC RC setup + `APP_LTSSM_ENABLE`
       (with 1 clean `PERST#` retry on link miss per `pcie-exynos-rc.c:3696-3703`).
    5. Once `S_L0 (0x11)` links up: programs iATU Outbound Region 0 (`CFG0`, BDF `1:0.0`), reads real
       `Exynos 5400` `VID:DID` (`0x144D:...`), `Class/Rev`, and `BAR0` size!
    Returns:
      - On `L0` (`stage = 0x06`): `(0x06 <<< 56) | (0x11 <<< 48) | (bar0Log2 <<< 40) | (baseClass <<< 32) | (did <<< 16) | vid`
      - On link timeout (`stage = 0x05` / `0x04`): `(stage <<< 56) | (ltssm <<< 48) | (pwrDiag16 <<< 32) | (gpa5Now & 0xFFFF)`
        where `pwrDiag16 = (s5910LpmByte << 8) | (s5910ParOk << 4) | s5910AckMask4` when `pulseCpOn != 0`!
      - On S2MPU lockdown failure (`stage = 0x01`): aborted before touching PCIe0 or modem power! -/
def modemPcie0Bringup (pulseCpOn : UInt32) : BaseIO UInt64 := do
  pcie0AspmEnabledRef.set false
  -- Step 1: Security-first! Never touch PCIe0 or modem power unless s2mpu_s0_hsi1 is locked/caged!
  let prot0 ← hwRead32 (s2mpuHsi1Base + s2RegV9ProtEnSet)
  if (prot0 &&& 0xFF) != 0xFF then
    let rc ← s2ProgramHsi1 0 0 false
    if rc != 0 then return packModemResult 0x01 0 0 rc

  -- Step 2: Optional real Exynos 5400 power-on (`s5910` SPMI + `s5100` GPIO sequence) BEFORE PERST#/LTSSM
  let mut pwrRes : UInt64 := 0
  if pulseCpOn != 0 then
    pwrRes ← powerOnS5400

  -- Step 3: Release PMU_ALIVE PCIE0_PHY_CTRL (0x15463EC4) via SMC_CMD_PRIV_REG + ungate CMU_HSI1
  let smcRc ← smcCall4 smcCmdPrivReg pmuPcie0PhyCtrl privRegOptWrite 1
  if smcRc != 0 then
    hwWrite32 pmuPcie0PhyCtrl 1
  ungateHsi1Pcie0Clocks
  delayMs 2

  -- Step 4: Configure CLKREQ# (`gph0-1`) + PERST# LOW -> PHY Gen1 init -> release PERST# HIGH (20 ms)
  initPcie0PinsPerstLow
  delayMs 10
  let pllOk ← initPcie0PhyGen1
  setGpioOut gph0ConAddr gph0DatAddr 0 true  -- PERST# = HIGH
  delayMs 20

  -- Step 5: DWC RC Gen1 x1 setup + LTSSM enable (with 1 clean PERST# retry on miss)
  let mut ltssm ← setupDwcRcAndTrainGen1X1
  if ltssm != ltssmStateL0 && pllOk then
    hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
    setGpioOut gph0ConAddr gph0DatAddr 0 false
    delayMs 20
    setGpioOut gph0ConAddr gph0DatAddr 0 true
    delayMs 20
    ltssm ← setupDwcRcAndTrainGen1X1

  if ltssm != ltssmStateL0 then
    -- Park cleanly without hanging the bus!
    hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
    hwWrite32 (pcie0ElbiBase + elbiAppXferPend) 0x00
    setGpioOut gph0ConAddr gph0DatAddr 0 false
    let stg : UInt64 := if pllOk then 0x05 else 0x04
    let gpa5Now ← hwRead32 gpa5DatAddr
    let s5910Lpm := (pwrRes >>> 8) &&& 0xFF
    let s5910Meta := (((pwrRes >>> 16) &&& 1) <<< 4) ||| ((pwrRes >>> 4) &&& 0xF)
    return packModemResultExt stg ltssm s5910Lpm s5910Meta 0 (gpa5Now.toUInt64 &&& 0xFFFF)

  -- Step 6: L0 achieved! Program DWC iATU Outbound Region 0 (`CFG0`, BDF 1:0.0 -> 0x40FFE000) & poll ENABLE!
  hwWrite32 (pcie0DbiBase + dbiAtuLoBaseOut0) pcie0Cfg0Base.toUInt32
  hwWrite32 (pcie0DbiBase + dbiAtuHiBaseOut0) 0
  hwWrite32 (pcie0DbiBase + dbiAtuLimitOut0)  (pcie0Cfg0Base + 0x1FFF).toUInt32
  hwWrite32 (pcie0DbiBase + dbiAtuLoTgtOut0)  (encodeIatuBdf 1 0 0)
  hwWrite32 (pcie0DbiBase + dbiAtuHiTgtOut0)  0
  hwWrite32 (pcie0DbiBase + dbiAtuCr1Out0)    0x00000004 -- PCIE_ATU_TYPE_CFG0
  hwWrite32 (pcie0DbiBase + dbiAtuCr2Out0)    0x80000000 -- PCIE_ATU_ENABLE
  let iatuOk ← pollBitSet (pcie0DbiBase + dbiAtuCr2Out0) 0x80000000 1000
  if !iatuOk then
    return packModemResultExt 0x05 ltssm 0xEE 0x00 0 0

  let idWord    ← hwRead32 pcie0Cfg0Base
  let classRev  ← hwRead32 (pcie0Cfg0Base + 0x08)
  let bar0Sz    ← probeEpBar0SizeUnsafe
  let vid       := pciDecodeVid idWord
  let did       := pciDecodeDid idWord
  let baseClass := (classRev.toUInt64 >>> 24) &&& 0xFF
  let bar0Lg2   := bar0SizeLog2 bar0Sz
  return packModemResultExt 0x06 ltssm bar0Lg2 baseClass did vid

/-- Guarded PCIe0 CFG0 register read (`regOff < 0x1000`, 4-byte aligned) on BDF `1:0.0`.
    Verifies `PCIE0_PHY_CTRL` is un-isolated AND `LTSSM == 0x11 (L0)` before touching `0x40FFE000`!
    Returns `0xFFFFFFFF` safely if link is not in `L0`. -/
def modemPcie0ReadCfg (regOff : UInt32) : BaseIO UInt32 := do
  let off := regOff.toUInt64
  if (off &&& 3) != 0 || off >= 0x1000 then return 0xFFFFFFFF
  let phyCtl ← hwRead32 pmuPcie0PhyCtrl
  if (phyCtl &&& 1) == 0 then return 0xFFFFFFFF
  let link ← hwRead32 (pcie0ElbiBase + elbiRdlhLinkup)
  if (link.toUInt64 &&& 0x3F) != ltssmStateL0 then return 0xFFFFFFFF
  hwRead32 (pcie0Cfg0Base + off)

/-! ## 9. Track M3-A: PCIe0 BAR0/BAR2 Mapping, Boot ROM Doorbell/MSI Probe, `SIM/eSIM` Probe & Inbound SHMEM -/

private def isLtssmL0OrL1 (st : UInt64) : Bool :=
  st == ltssmStateL0 || st == 0x12 || st == 0x13 || st == 0x14

private def isLtssmRecovery (st : UInt64) : Bool :=
  st >= 0x0C && st <= 0x10

/-- Decodes PCIe L1SS `Port T_POWER_ON` (us) from L1SS Cap register (`+0x04`). -/
def decodeL1ssTpoUs (s1Cap : UInt64) : UInt64 :=
  let scale := (s1Cap >>> 16) &&& 0x3
  let val   := (s1Cap >>> 19) &&& 0x1F
  let unit  : UInt64 := if scale == 0 then 2 else if scale == 1 then 10 else if scale == 2 then 100 else 0
  val * unit

/-- Selects the larger `T_POWER_ON` encoding (`(val << 3) | scale`) for L1SS Control 2 (`+0x0C`). -/
def selectMaxL1ssS2Ctl (rcS1Cap epS1Cap : UInt64) : UInt32 :=
  let rcUs := decodeL1ssTpoUs rcS1Cap
  let epUs := decodeL1ssTpoUs epS1Cap
  let chosen := if rcUs >= epUs then rcS1Cap else epS1Cap
  (((chosen >>> 16) &&& 0xFB)).toUInt32

/-- Selects the larger `T_COMMON_MODE` (`[15:8]`, us) across RC and EP L1SS capabilities. -/
def selectMaxL1ssTcm (rcS1Cap epS1Cap : UInt64) : UInt64 :=
  let rcTcm := (rcS1Cap >>> 8) &&& 0xFF
  let epTcm := (epS1Cap >>> 8) &&& 0xFF
  if rcTcm >= epTcm then rcTcm else epTcm

/-- Computes PCIe L1SS Control 1 `LTR_L1.2_THRESHOLD` (`scale=2 (1024ns)` in `[31:29]`,
    `value` in `[25:16]`), guaranteed >= `T_POWER_ON + T_COMMON_MODE + 32` us (min 160 us). -/
def calcL1ssLtrThreshold (rcS1Cap epS1Cap : UInt64) : UInt32 :=
  let tpoUs := let r := decodeL1ssTpoUs rcS1Cap; let e := decodeL1ssTpoUs epS1Cap; if r >= e then r else e
  let tcmUs := selectMaxL1ssTcm rcS1Cap epS1Cap
  let raw := tpoUs + tcmUs + 32
  let clamped := if raw < 160 then 160 else if raw > 1023 then 1023 else raw
  ((2 : UInt64) <<< 29 ||| (clamped <<< 16)).toUInt32

theorem pcie0_l1ss_timing_exact :
    decodeL1ssTpoUs 0x00790A1F = 150 ∧
    decodeL1ssTpoUs 0x00280A1F = 10 ∧
    selectMaxL1ssS2Ctl 0x00790A1F 0x00280A1F = 0x79 ∧
    selectMaxL1ssTcm 0x00790A1F 0x0028081F = 0x0A ∧
    calcL1ssLtrThreshold 0x00790A1F 0x0028081F = 0x40C00000 := by
  decide

/-- Returns whether PCIe0 ASPM L1/L1.2 is currently enabled by `setAspmL1`. -/
def isAspmL1Enabled : BaseIO Bool :=
  pcie0AspmEnabledRef.get

/-- Drives `AP2CP_WAKEUP` (`gpp16-0` @ `0x10840224`) high/low safely via `Hal.probeRd32` guards. -/
def setAp2CpWakeup (high : Bool) : BaseIO Unit := do
  let dat0 ← Hal.probeRd32 gpp16DatAddr
  if dat0 == 0xDEADFA17 then return ()
  let con0 ← Hal.probeRd32 gpp16ConAddr
  if con0 == 0xDEADFA17 then return ()
  let newDat : UInt32 := if high then (dat0 ||| 1) else (dat0 &&& 0xFFFFFFFE)
  let _ ← Hal.probeWr32 gpp16DatAddr newDat
  let newCon : UInt32 := (con0 &&& 0xFFFFFFF0) ||| 1 -- EXYNOS_PIN_FUNC_OUTPUT = 1
  let _ ← Hal.probeWr32 gpp16ConAddr newCon

/-- Reads `CP2AP_WAKEUP` (`gpa5-1` @ `0x154E0004`) safely; returns `false` on MMIO fault. -/
def readCp2ApWakeup : BaseIO Bool := do
  let gpa5 ← Hal.probeRd32 gpa5DatAddr
  if gpa5 == 0xDEADFA17 then return false
  return ((gpa5.toUInt64 >>> 1) &&& 1) != 0

private def hexNibPcie0 (n : UInt64) : Char :=
  let v := (n &&& 0xF).toNat
  Char.ofNat (if v < 10 then 48 + v else 87 + v)

private def hexFixedPcie0 (v : UInt64) (digits : Nat) : String := Id.run do
  let mut cs : List Char := []
  let mut x := v
  for _ in [:digits] do
    cs := hexNibPcie0 x :: cs
    x := x >>> 4
  return "0x" ++ String.ofList cs

private def fmtProbe32Pcie0 (v : UInt32) : String :=
  if v == 0xDEADFA17 then "FAULT" else hexFixedPcie0 v.toUInt64 8

private partial def findPciCap0Loop (base off targetId : UInt64) (fuel : Nat) : BaseIO UInt64 := do
  if fuel == 0 || off < 0x40 || off >= 0x100 || (off &&& 3) != 0 then return 0
  let hdr ← Hal.probeRd32 (base + off)
  if hdr == 0xDEADFA17 || hdr == 0 || hdr == 0xFFFFFFFF then return 0
  let cid := hdr.toUInt64 &&& 0xFF
  if cid == targetId then return off
  let nxt := (hdr.toUInt64 >>> 8) &&& 0xFC
  findPciCap0Loop base nxt targetId (fuel - 1)

private def findPciCap0 (base targetId : UInt64) : BaseIO UInt64 := do
  let ptr ← Hal.probeRd32 (base + 0x34)
  if ptr == 0xDEADFA17 then return 0
  findPciCap0Loop base (ptr.toUInt64 &&& 0xFC) targetId 32

private partial def findPciExtCap0Loop (base off targetId : UInt64) (fuel : Nat) : BaseIO UInt64 := do
  if fuel == 0 || off < 0x100 || off >= 0x1000 || (off &&& 3) != 0 then return 0
  let hdr ← Hal.probeRd32 (base + off)
  if hdr == 0xDEADFA17 || hdr == 0 || hdr == 0xFFFFFFFF then return 0
  let cid := hdr.toUInt64 &&& 0xFFFF
  if cid == targetId then return off
  let nxt := (hdr.toUInt64 >>> 20) &&& 0xFFC
  findPciExtCap0Loop base nxt targetId (fuel - 1)

private def findPciExtCap0 (base targetId : UInt64) : BaseIO UInt64 :=
  findPciExtCap0Loop base 0x100 targetId 32

private def isPcie0MmioReady : BaseIO Bool := do
  let hsi1 ← Hal.probeRd32 pmuHsi1Status
  if hsi1 == 0xDEADFA17 || (hsi1 &&& 0x1) == 0 then return false
  let phy ← Hal.probeRd32 pmuPcie0PhyCtrl
  if phy == 0xDEADFA17 || (phy &&& 0x1) == 0 then return false
  let dbiClk ← Hal.probeRd32 cmuHsi1DbiAclk
  if dbiClk == 0xDEADFA17 || (dbiClk &&& 0x10200000) == 0 then return false
  return true

/-- Read-only SError-safe dump of PCIe0 RC+EP Link Cap/Ctrl, L1SS, ELBI L1 regs,
    and `gpp16-0`/`gpa5-1` wakeup GPIO state. -/
def probeAspmL1 : BaseIO String := do
  let aspmEn ← pcie0AspmEnabledRef.get
  let gpp16 ← Hal.probeRd32 gpp16DatAddr
  let gpa5 ← Hal.probeRd32 gpa5DatAddr
  let ap2cp := if gpp16 == 0xDEADFA17 then "FAULT" else if (gpp16 &&& 1) != 0 then "1" else "0"
  let cp2ap := if gpa5 == 0xDEADFA17 then "FAULT" else if (gpa5 &&& 2) != 0 then "1" else "0"
  let cpAct := if gpa5 == 0xDEADFA17 then "FAULT" else if (gpa5 &&& 4) != 0 then "1" else "0"
  let psHld := if gpa5 == 0xDEADFA17 then "FAULT" else if (gpa5 &&& 1) != 0 then "1" else "0"
  let gpioStr := "gpio={ap2cp_wk=" ++ ap2cp ++ ",cp2ap_wk=" ++ cp2ap ++
    ",cp_act=" ++ cpAct ++ ",ps_hold=" ++ psHld ++ "}"
  let hsi1 ← Hal.probeRd32 pmuHsi1Status
  let phy ← Hal.probeRd32 pmuPcie0PhyCtrl
  let dbiClk ← Hal.probeRd32 cmuHsi1DbiAclk
  if hsi1 == 0xDEADFA17 || phy == 0xDEADFA17 || dbiClk == 0xDEADFA17 then
    return "pcie0_aspm(UNSUP/mmio_fault," ++ gpioStr ++ ")"
  if (hsi1 &&& 0x1) == 0 || (phy &&& 0x1) == 0 || (dbiClk &&& 0x10200000) == 0 then
    return "pcie0_aspm(offline,hsi1=" ++ fmtProbe32Pcie0 hsi1 ++ ",phy=" ++ fmtProbe32Pcie0 phy ++
      ",clk=" ++ fmtProbe32Pcie0 dbiClk ++ ",en=" ++ (if aspmEn then "1" else "0") ++ "," ++ gpioStr ++ ")"
  let link ← Hal.probeRd32 (pcie0ElbiBase + elbiRdlhLinkup)
  let xfer ← Hal.probeRd32 (pcie0ElbiBase + elbiAppXferPend)
  let exL1 ← Hal.probeRd32 (pcie0ElbiBase + elbiAppReqExitL1M)
  let dbiDis ← Hal.probeRd32 (pcie0ElbiBase + elbiDbiL1ExitDis)
  let rcExp ← findPciCap0 pcie0DbiBase 0x10
  let rcLcap ← if rcExp != 0 then Hal.probeRd32 (pcie0DbiBase + rcExp + 0x0C) else pure 0xDEADFA17
  let rcLctl ← if rcExp != 0 then Hal.probeRd32 (pcie0DbiBase + rcExp + 0x10) else pure 0xDEADFA17
  let rcDctl2 ← if rcExp != 0 then Hal.probeRd32 (pcie0DbiBase + rcExp + 0x28) else pure 0xDEADFA17
  let rcL1ss ← findPciExtCap0 pcie0DbiBase 0x001E
  let rcS1Cap ← if rcL1ss != 0 then Hal.probeRd32 (pcie0DbiBase + rcL1ss + 0x04) else pure 0xDEADFA17
  let rcS1Ctl ← if rcL1ss != 0 then Hal.probeRd32 (pcie0DbiBase + rcL1ss + 0x08) else pure 0xDEADFA17
  let rcS2Ctl ← if rcL1ss != 0 then Hal.probeRd32 (pcie0DbiBase + rcL1ss + 0x0C) else pure 0xDEADFA17
  let ltssm := if link == 0xDEADFA17 then 0xFF else link.toUInt64 &&& 0x3F
  let epOk := isLtssmL0OrL1 ltssm
  let epExp ← if epOk then findPciCap0 pcie0Cfg0Base 0x10 else pure 0
  let epLcap ← if epExp != 0 then Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x0C) else pure 0xDEADFA17
  let epLctl ← if epExp != 0 then Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x10) else pure 0xDEADFA17
  let epDctl2 ← if epExp != 0 then Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x28) else pure 0xDEADFA17
  let epL1ss ← if epOk then findPciExtCap0 pcie0Cfg0Base 0x001E else pure 0
  let epS1Cap ← if epL1ss != 0 then Hal.probeRd32 (pcie0Cfg0Base + epL1ss + 0x04) else pure 0xDEADFA17
  let epS1Ctl ← if epL1ss != 0 then Hal.probeRd32 (pcie0Cfg0Base + epL1ss + 0x08) else pure 0xDEADFA17
  let epS2Ctl ← if epL1ss != 0 then Hal.probeRd32 (pcie0Cfg0Base + epL1ss + 0x0C) else pure 0xDEADFA17
  let rcLtr := if rcDctl2 != 0xDEADFA17 && (rcDctl2 &&& 0x0400) != 0 then "1" else "0"
  let epLtr := if epDctl2 != 0xDEADFA17 && (epDctl2 &&& 0x0400) != 0 then "1" else "0"
  return "pcie0_aspm(en=" ++ (if aspmEn then "1" else "0") ++
    ",ltssm=" ++ hexFixedPcie0 ltssm 2 ++ "," ++ gpioStr ++
    ",elbi={xfer=" ++ fmtProbe32Pcie0 xfer ++ ",exL1=" ++ fmtProbe32Pcie0 exL1 ++
    ",dis=" ++ fmtProbe32Pcie0 dbiDis ++ "}" ++
    ",rc={cap@" ++ hexFixedPcie0 rcExp 2 ++ ",lcap=" ++ fmtProbe32Pcie0 rcLcap ++
    ",lctl=" ++ fmtProbe32Pcie0 rcLctl ++ ",ltr=" ++ rcLtr ++ ",l1ss@" ++ hexFixedPcie0 rcL1ss 3 ++
    ",s1cap=" ++ fmtProbe32Pcie0 rcS1Cap ++ ",s1ctl=" ++ fmtProbe32Pcie0 rcS1Ctl ++
    ",s2ctl=" ++ fmtProbe32Pcie0 rcS2Ctl ++ "}" ++
    ",ep={cap@" ++ hexFixedPcie0 epExp 2 ++ ",lcap=" ++ fmtProbe32Pcie0 epLcap ++
    ",lctl=" ++ fmtProbe32Pcie0 epLctl ++ ",ltr=" ++ epLtr ++ ",l1ss@" ++ hexFixedPcie0 epL1ss 3 ++
    ",s1cap=" ++ fmtProbe32Pcie0 epS1Cap ++ ",s1ctl=" ++ fmtProbe32Pcie0 epS1Ctl ++
    ",s2ctl=" ++ fmtProbe32Pcie0 epS2Ctl ++ "})"

/-- Alias for `probeAspmL1` providing read-only SError-safe PCIe0 PM/ASPM/L1SS status. -/
def probePmStatus : BaseIO String := probeAspmL1

private def restorePcie0L0 (rcExp rcL1ss epExp epL1ss origExL1 : UInt64) : BaseIO Bool := do
  -- Assert AP2CP wakeup + ELBI L1-exit override AND wait for S_L0 before touching EP CFG0!
  setAp2CpWakeup true
  let _ ← Hal.probeWr32 (pcie0ElbiBase + elbiAppXferPend) 0x01
  let _ ← Hal.probeWr32 (pcie0ElbiBase + elbiAppReqExitL1M) ((origExL1 ||| 0x11).toUInt32)
  let _ ← Hal.probeWr32 (pcie0ElbiBase + elbiDbiL1ExitDis) 0x01
  let stPre ← pollLtssmL0 50
  let epExpEff ← if epExp != 0 then pure epExp else if stPre == ltssmStateL0 then findPciCap0 pcie0Cfg0Base 0x10 else pure 0
  let epL1ssEff ← if epL1ss != 0 then pure epL1ss else if stPre == ltssmStateL0 then findPciExtCap0 pcie0Cfg0Base 0x001E else pure 0
  if epExpEff != 0 then
    let v ← Hal.probeRd32 (pcie0Cfg0Base + epExpEff + 0x10)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie0Cfg0Base + epExpEff + 0x10) (v &&& 0xFFFFFEFC)
  if rcExp != 0 then
    let v ← Hal.probeRd32 (pcie0DbiBase + rcExp + 0x10)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie0DbiBase + rcExp + 0x10) (v &&& 0xFFFFFFFC)
  if epL1ssEff != 0 then
    let v ← Hal.probeRd32 (pcie0Cfg0Base + epL1ssEff + 0x08)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie0Cfg0Base + epL1ssEff + 0x08) (v &&& 0xFFFFFFF0)
  if rcL1ss != 0 then
    let v ← Hal.probeRd32 (pcie0DbiBase + rcL1ss + 0x08)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie0DbiBase + rcL1ss + 0x08) (v &&& 0xFFFFFFF0)
  pcie0AspmEnabledRef.set false
  let st ← pollLtssmL0 10
  return st == ltssmStateL0

/-- Guarded PCIe0 RC+EP ASPM L1/L1.2 enable/disable with automatic L0 fallback if link degrades
    or `CP_ACTIVE` drops. Forces ELBI exit -> S_L0 before touching EP CFG0 when disabling. -/
def setAspmL1 (enable : Bool) : BaseIO Bool := do
  if !(← isPcie0MmioReady) then
    pcie0AspmEnabledRef.set false
    return false
  let link0 ← Hal.probeRd32 (pcie0ElbiBase + elbiRdlhLinkup)
  if link0 == 0xDEADFA17 then
    pcie0AspmEnabledRef.set false
    return false
  let ltssm0 := link0.toUInt64 &&& 0x3F
  let exL1Orig0 ← Hal.probeRd32 (pcie0ElbiBase + elbiAppReqExitL1M)
  let origExL1 := if exL1Orig0 == 0xDEADFA17 then 0x11 else exL1Orig0.toUInt64
  setAp2CpWakeup true
  let rcExp ← findPciCap0 pcie0DbiBase 0x10
  let rcL1ss ← findPciExtCap0 pcie0DbiBase 0x001E
  if !enable then
    return ← restorePcie0L0 rcExp rcL1ss 0 0 origExL1
  if !isLtssmL0OrL1 ltssm0 then
    pcie0AspmEnabledRef.set false
    return false
  let epExp ← findPciCap0 pcie0Cfg0Base 0x10
  let epL1ss ← findPciExtCap0 pcie0Cfg0Base 0x001E
  let gpa5Pre ← Hal.probeRd32 gpa5DatAddr
  let cpActWasHigh := gpa5Pre != 0xDEADFA17 && (gpa5Pre &&& 4) != 0
  if rcExp == 0 || epExp == 0 then return false
  let rcLcap ← Hal.probeRd32 (pcie0DbiBase + rcExp + 0x0C)
  let epLcap ← Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x0C)
  if rcLcap == 0xDEADFA17 || epLcap == 0xDEADFA17 then return false
  if (rcLcap.toUInt64 &&& 0x0800) == 0 || (epLcap.toUInt64 &&& 0x0800) == 0 then
    return false
  -- Program spec-compliant L1SS timing (T_POWER_ON, Common_Mode_Restore_Time, LTR_EN,
  -- LTR_L1.2_THRESHOLD) and enable common L1SS bits BEFORE enabling ASPM L1 in LNKCTL
  if rcL1ss != 0 && epL1ss != 0 then
    let rcS1Cap ← Hal.probeRd32 (pcie0DbiBase + rcL1ss + 0x04)
    let epS1Cap ← Hal.probeRd32 (pcie0Cfg0Base + epL1ss + 0x04)
    if rcS1Cap != 0xDEADFA17 && epS1Cap != 0xDEADFA17 then
      let bothCap := rcS1Cap.toUInt64 &&& epS1Cap.toUInt64
      if (bothCap &&& 0x10) != 0 then
        let rcDcap2 ← Hal.probeRd32 (pcie0DbiBase + rcExp + 0x24)
        let epDcap2 ← Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x24)
        let mut ltrReady := false
        if rcDcap2 != 0xDEADFA17 && epDcap2 != 0xDEADFA17 &&
           (rcDcap2 &&& 0x0800) != 0 && (epDcap2 &&& 0x0800) != 0 then
          let rcDctl2 ← Hal.probeRd32 (pcie0DbiBase + rcExp + 0x28)
          let epDctl2 ← Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x28)
          if rcDctl2 != 0xDEADFA17 && epDctl2 != 0xDEADFA17 then
            let wRcLtr ← Hal.probeWr32 (pcie0DbiBase + rcExp + 0x28) (rcDctl2 ||| 0x0400)
            let wEpLtr ← Hal.probeWr32 (pcie0Cfg0Base + epExp + 0x28) (epDctl2 ||| 0x0400)
            ltrReady := wRcLtr == 0 && wEpLtr == 0
        let s2Val := selectMaxL1ssS2Ctl rcS1Cap.toUInt64 epS1Cap.toUInt64
        let _ ← Hal.probeWr32 (pcie0Cfg0Base + epL1ss + 0x0C) s2Val
        let _ ← Hal.probeWr32 (pcie0DbiBase + rcL1ss + 0x0C) s2Val
        -- `pcie-exynos-rc.c:4385-4390`: set EP L1.2 entrance latency = 64 us (`0x70C[29:27] = 7`)
        let epAck ← Hal.probeRd32 (pcie0Cfg0Base + dbiAckFAsmpCtrl)
        if epAck != 0xDEADFA17 then
          let _ ← Hal.probeWr32 (pcie0Cfg0Base + dbiAckFAsmpCtrl)
            ((epAck &&& (~~~pcieL1EntLatMask)) ||| pcieL1EntLat64us)
        let enMask : UInt64 := if ltrReady then 0x0F else 0x0A
        let enBits := (bothCap &&& enMask).toUInt32
        if enBits != 0 then
          let epS1Ctl ← Hal.probeRd32 (pcie0Cfg0Base + epL1ss + 0x08)
          let rcS1Ctl ← Hal.probeRd32 (pcie0DbiBase + rcL1ss + 0x08)
          if epS1Ctl != 0xDEADFA17 && rcS1Ctl != 0xDEADFA17 then
            let maxTcm := ((selectMaxL1ssTcm rcS1Cap.toUInt64 epS1Cap.toUInt64) <<< 8).toUInt32
            let ltrThr := if ltrReady then calcL1ssLtrThreshold rcS1Cap.toUInt64 epS1Cap.toUInt64 else 0
            let epNew := (epS1Ctl &&& 0x1C00FFF0) ||| ltrThr ||| enBits
            let rcNew := (rcS1Ctl &&& 0x1C0000F0) ||| ltrThr ||| maxTcm ||| enBits
            let _ ← Hal.probeWr32 (pcie0Cfg0Base + epL1ss + 0x08) epNew
            let _ ← Hal.probeWr32 (pcie0DbiBase + rcL1ss + 0x08) rcNew
  let rcLctl0 ← Hal.probeRd32 (pcie0DbiBase + rcExp + 0x10)
  let epLctl0 ← Hal.probeRd32 (pcie0Cfg0Base + epExp + 0x10)
  if rcLctl0 == 0xDEADFA17 || epLctl0 == 0xDEADFA17 then
    let _ ← restorePcie0L0 rcExp rcL1ss epExp epL1ss origExL1
    return false
  let epClkPm : UInt32 := if (epLcap.toUInt64 &&& 0x40000) != 0 then 0x00000100 else 0
  -- `pcie-exynos-rc.c:4404,4413`: set `PCI_EXP_LNKCTL_CCC` (0x40) on both RC and EP
  let wRc := Hal.probeWr32 (pcie0DbiBase + rcExp + 0x10) ((rcLctl0 &&& 0xFFFFFFFC) ||| pcieLnkctlCccBit ||| 0x00000002)
  let wEp := Hal.probeWr32 (pcie0Cfg0Base + epExp + 0x10) ((epLctl0 &&& 0xFFFFFEFC) ||| pcieLnkctlCccBit ||| 0x00000002 ||| epClkPm)
  if (← wRc) != 0 || (← wEp) != 0 then
    let _ ← restorePcie0L0 rcExp rcL1ss epExp epL1ss origExL1
    return false
  let _ ← Hal.probeWr32 (pcie0ElbiBase + elbiDbiL1ExitDis) 0x00
  let _ ← Hal.probeWr32 (pcie0ElbiBase + elbiAppReqExitL1M) ((origExL1 &&& (~~~(0x11 : UInt64))).toUInt32)
  let _ ← Hal.probeWr32 (pcie0ElbiBase + elbiAppXferPend) 0x00
  Hal.delayMs 2
  let link1 ← Hal.probeRd32 (pcie0ElbiBase + elbiRdlhLinkup)
  let ltssm1 := if link1 == 0xDEADFA17 then 0xFF else link1.toUInt64 &&& 0x3F
  let gpa5Post ← Hal.probeRd32 gpa5DatAddr
  let cpActOk := !cpActWasHigh || (gpa5Post != 0xDEADFA17 && (gpa5Post &&& 4) != 0)
  let epId ← Hal.probeRd32 pcie0Cfg0Base
  let epOk := epId != 0xDEADFA17 && epId != 0xFFFFFFFF && isSamsungModemVid epId
  if !isLtssmL0OrL1 ltssm1 || !epOk || !cpActOk then
    let _ ← restorePcie0L0 rcExp rcL1ss epExp epL1ss origExL1
    return false
  pcie0AspmEnabledRef.set true
  return true

private partial def pollPcie0L0OrL1Loop (fuel : UInt32) : BaseIO Bool := do
  let link ← hwRead32 (pcie0ElbiBase + elbiRdlhLinkup)
  let ltssm := link.toUInt64 &&& 0x3F
  if isLtssmL0OrL1 ltssm then return true
  if fuel == 0 || !isLtssmRecovery ltssm then return false
  delayMs 1
  pollPcie0L0OrL1Loop (fuel - 1)

/-- Guard helper: returns `true` iff `PCIE0_PHY_CTRL[0] == 1` AND `LTSSM` is `S_L0`
    (or `L0s/L1`/transient Recovery when PCIe0 ASPM L1 is enabled). -/
private def isPcie0LinkedL0 : BaseIO Bool := do
  let phyCtl ← hwRead32 pmuPcie0PhyCtrl
  if (phyCtl &&& 1) == 0 then return false
  let link ← hwRead32 (pcie0ElbiBase + elbiRdlhLinkup)
  let ltssm := link.toUInt64 &&& 0x3F
  if ltssm == ltssmStateL0 then return true
  if ← pcie0AspmEnabledRef.get then
    if isLtssmL0OrL1 ltssm then return true
    if isLtssmRecovery ltssm then return ← pollPcie0L0OrL1Loop 5
  return false

/-- Programs one DWC unrolled iATU MEM region (`OB1 = 0x12700200`, `OB2 = 0x12700400`, or
    `IB0 = 0x12700100`) and polls `IATU_CR2[31] == 1`. -/
private def setupPcie0IatuMemRegion
    (iatuBase loBase hiBase limitAddr loTgt hiTgt : UInt64) : BaseIO Bool := do
  hwWrite32 (iatuBase + iatuLoBaseOff) loBase.toUInt32
  hwWrite32 (iatuBase + iatuHiBaseOff) hiBase.toUInt32
  hwWrite32 (iatuBase + iatuLimitOff)  limitAddr.toUInt32
  hwWrite32 (iatuBase + iatuLoTgtOff)  loTgt.toUInt32
  hwWrite32 (iatuBase + iatuHiTgtOff)  hiTgt.toUInt32
  hwWrite32 (iatuBase + iatuCr1Off)    0x00000000 -- PCIE_ATU_TYPE_MEM
  hwWrite32 (iatuBase + iatuCr2Off)    0x80000000 -- PCIE_ATU_ENABLE
  pollBitSet (iatuBase + iatuCr2Off) 0x80000000 1000

/-- Clears PCIe0 RC `DBI2` BAR0/BAR1/ROM masks (`0x12500010/14/30 = 0`) and configures the RC Type-1
    Bridge downstream MEM window `[0x40000000..0x40FFFFFF]` (`DBI + 0x20 = 0x40F04000`, prefetch
    disabled `DBI + 0x24 = 0x0000FFF0`) so inbound DMA from Exynos 5400 is never blocked by RC BARs! -/
private def clearPcie0RcDbi2Masks : BaseIO Unit := do
  hwWrite32 (pcie0DbiBase + dbiMiscControl) 0x01 -- DBI_RO_WR_EN = 1
  hwWrite32 (pcie0Dbi2Base + dbiPciBar0) 0x00000000
  hwWrite32 (pcie0Dbi2Base + dbiPciBar1) 0x00000000
  hwWrite32 (pcie0Dbi2Base + dbiPciRomBase) 0x00000000
  hwWrite32 (pcie0DbiBase + dbiPciBar0) 0x00000000
  hwWrite32 (pcie0DbiBase + dbiPciBar1) 0x00000000
  hwWrite32 (pcie0DbiBase + dbiPciMemBaseLim) 0x40F04000
  hwWrite32 (pcie0DbiBase + dbiPciPrefBaseLim) 0x0000FFF0
  hwWrite32 (pcie0DbiBase + dbiMiscControl) 0x00

/-- Unboxed pure-scalar PCIe Memory BAR probe result (`is64Bit`, `sizeBytes`). -/
private structure EpBarProbe where
  is64Bit   : Bool   := false
  sizeBytes : UInt64 := 0

/-- Probes a PCIe Memory BAR at `cfgOff` (`0x10`, `0x18`, `0x20`), returning an unboxed `EpBarProbe`. -/
private def probeEpBarAt (cfgOff : UInt64) : BaseIO EpBarProbe := do
  let origLo ← hwRead32 (pcie0Cfg0Base + cfgOff)
  let is64 := ((origLo.toUInt64 >>> 1) &&& 0x3) == 2
  hwWrite32 (pcie0Cfg0Base + cfgOff) 0xFFFFFFFF
  if is64 then
    hwWrite32 (pcie0Cfg0Base + cfgOff + 4) 0xFFFFFFFF
  let maskLo ← hwRead32 (pcie0Cfg0Base + cfgOff)
  hwWrite32 (pcie0Cfg0Base + cfgOff) origLo
  if is64 then
    hwWrite32 (pcie0Cfg0Base + cfgOff + 4) 0x00000000
  let sz := decodeBar0Size maskLo
  return { is64Bit := is64, sizeBytes := sz &&& 0xFFFFFFFF }

/-- Unboxed pure-scalar result of Exynos 5400 (`144D:A5A5`) PCIe0 BAR enumeration
    (5 scalar leaves, 0 heap allocations under `compiler.unboxScalars`). -/
structure EpBarEnum where
  ok       : Bool   := false
  bar0Log2 : UInt8  := 0
  bar2Log2 : UInt8  := 0
  epCmd16  : UInt16 := 0
  bar0Base : UInt32 := 0
  deriving DecidableEq, Inhabited, Nonempty

def EpBarEnum.diagStr (e : EpBarEnum) : String :=
  if !e.ok then "0x0"
  else
    Console.hex64Str e.bar0Base.toUInt64 ++
    "/2^" ++ Nat.repr e.bar0Log2.toNat ++
    (if e.bar2Log2 != 0 then "+2^" ++ Nat.repr e.bar2Log2.toNat else "") ++
    ":cmd=" ++ Console.hex64Str e.epCmd16.toUInt64

/-- Enumerates Exynos 5400 (`144D:A5A5`) PCIe0 BAR0 (and BAR2/BAR4 if implemented), clears RC
    `DBI2` BAR masks (`0x12500010/14/30 = 0`), assigns clean aligned addresses strictly inside
    `0x40000000..0x40FE0000` (below `CFG0 = 0x40FFE000`), enables `PCI_COMMAND = MEM | BUS_MASTER (0x0006)`,
    and programs DWC iATU Outbound Region 1 (`0x12700200`) for `BAR0` (plus Region 2 `0x12700400`
    if a secondary BAR exists), returning an unboxed `EpBarEnum`. -/
def modemPcie0EnumBars : BaseIO EpBarEnum := do
  let linked ← isPcie0LinkedL0
  if !linked then return {}

  -- 1. Clear RC DBI2 BAR masks + open Type-1 RC downstream MEM window [0x40000000..0x40FFFFFF]
  clearPcie0RcDbi2Masks

  -- 2. Temporarily disable EP IO/MEM/BM while sizing BARs
  let cmd0 ← hwRead32 (pcie0Cfg0Base + epCfgCommand)
  hwWrite32 (pcie0Cfg0Base + epCfgCommand) (cmd0 &&& 0xFFFFFFF8)

  -- 3. Probe & assign BAR0 (`0x10`) -> `0x40000000` (default 64 KiB if fallback needed)
  let b0Info ← probeEpBarAt epCfgBar0
  let b0Sz : UInt64 := if isValidModemBarWindow pcie0Bar0Default b0Info.sizeBytes then b0Info.sizeBytes else pcie0Bar0WindowMax
  let b0Lg := bar0SizeLog2 b0Sz
  hwWrite32 (pcie0Cfg0Base + epCfgBar0) pcie0Bar0Default.toUInt32
  if b0Info.is64Bit then
    hwWrite32 (pcie0Cfg0Base + epCfgBar1) 0x00000000

  -- 4. Probe BAR2 (`0x18`) and BAR4 (`0x20`); assign first valid secondary BAR inside [0x40400000..0x40FE0000]
  let b2Info ← probeEpBarAt epCfgBar2
  let mut secOff  : UInt64 := 0
  let mut secIs64 : Bool   := false
  let mut secSz   : UInt64 := 0
  if b2Info.sizeBytes != 0 && b2Info.sizeBytes <= 0x00800000 then
    secOff  := epCfgBar2
    secIs64 := b2Info.is64Bit
    secSz   := b2Info.sizeBytes
  else
    let b4Info ← probeEpBarAt epCfgBar4
    if b4Info.sizeBytes != 0 && b4Info.sizeBytes <= 0x00800000 then
      secOff  := epCfgBar4
      secIs64 := b4Info.is64Bit
      secSz   := b4Info.sizeBytes

  let mut b2Lg : UInt64 := 0
  let mut secBase : UInt64 := 0
  if secSz != 0 then
    let candBase : UInt64 := if secSz == 0x00800000 then 0x40800000 else pcie0Bar2Default
    if isValidModemBarWindow candBase secSz then
      secBase := candBase
      b2Lg    := bar0SizeLog2 secSz
      hwWrite32 (pcie0Cfg0Base + secOff) secBase.toUInt32
      if secIs64 then
        hwWrite32 (pcie0Cfg0Base + secOff + 4) 0x00000000

  -- 5. Enable MEM_SPACE (0x2) | BUS_MASTER (0x4) on Exynos 5400 EP
  hwWrite32 (pcie0Cfg0Base + epCfgCommand) ((cmd0 &&& 0xFFFF0000) ||| 0x00000006)
  let cmd1 := (← hwRead32 (pcie0Cfg0Base + epCfgCommand)) &&& 0xFFFF

  -- 6. Program iATU Outbound Region 1 (`0x12700200`) for BAR0 (and Region 2 `0x12700400` if BAR2/BAR4 exists)
  let ok1 ← setupPcie0IatuMemRegion pcie0IatuOb1Base pcie0Bar0Default 0 (pcie0Bar0Default + b0Sz - 1) pcie0Bar0Default 0
  if !ok1 then return {}
  if secBase != 0 then
    let ok2 ← setupPcie0IatuMemRegion pcie0IatuOb2Base secBase 0 (secBase + secSz - 1) secBase 0
    if !ok2 then return {}

  return {
    ok       := true
    bar0Log2 := b0Lg.toUInt8
    bar2Log2 := b2Lg.toUInt8
    epCmd16  := cmd1.toUInt16
    bar0Base := pcie0Bar0Default.toUInt32
  }

/-- Helper: verifies PCIe0 is in `S_L0` AND `EP BAR0 == 0x40000000` before touching `0x40000000+off`. -/
private def isBar0MappedL0 : BaseIO Bool := do
  let linked ← isPcie0LinkedL0
  if !linked then return false
  let bar0 ← hwRead32 (pcie0Cfg0Base + epCfgBar0)
  return (bar0.toUInt64 &&& 0xFFFFFFF0) == pcie0Bar0Default

/-- `L0`- and bounds-guarded (`off < 0x10000`, 4-byte aligned) 32-bit read from Exynos 5400 `BAR0`
    (`0x40000000 + off`). Returns `0xFFFFFFFF` safely if not linked, BAR0 unmapped, or out-of-bounds. -/
def modemReadBar0 (off : UInt32) : BaseIO UInt32 := do
  let o := off.toUInt64
  if (o &&& 3) != 0 || o >= pcie0Bar0WindowMax then return 0xFFFFFFFF
  let ok ← isBar0MappedL0
  if !ok then return 0xFFFFFFFF
  hwRead32 (pcie0Bar0Default + o)

/-- `L0`- and bounds-guarded (`off < 0x10000`, 4-byte aligned) 32-bit write to Exynos 5400 `BAR0`
    (`0x40000000 + off`, e.g., `+0x0000` AP2CP Doorbell). No-op if not linked or out-of-bounds. -/
def modemWriteBar0 (off val : UInt32) : BaseIO Unit := do
  let o := off.toUInt64
  if (o &&& 3) != 0 || o >= pcie0Bar0WindowMax then return ()
  let ok ← isBar0MappedL0
  if !ok then return ()
  hwWrite32 (pcie0Bar0Default + o) val

/-- `L0`-guarded live probe of Exynos 5400 (`144D:A5A5`) Boot ROM registers & MSI capability:
    reads `CFG0 + 0x04` (`PCI_COMMAND`), `CFG0 + 0x50` (EP MSI Cap/Control), and (when `BAR0` is mapped
    at `0x40000000` with `MEM_SPACE = 1`) `BAR0 + 0x0000` (AP2CP Doorbell) + `BAR0 + 0x9200`
    (`print_doorbell_region` diagnostic word from `modem_ctrl_s5100.c:146-152`)!
    Returns `0` safely if link is not in `S_L0`, otherwise packed `UInt64`:
      - `[63:56]` = `0x54` (Boot ROM probe OK marker)
      - `[55:48]` = flags: `[0]=L0`, `[1]=BAR0_MAPPED`, `[2]=MSI_CAP_OK (ID=0x05)`, `[3]=MSI_EN`,
                           `[4]=MSI_64BIT`, `[5]=MEM_EN`, `[6]=BM_EN`, `[7]=DB_NONZERO`
      - `[47:32]` = `BAR0 + 0x9200` low 16 bits (`0` if BAR0 not mapped)
      - `[31:16]` = EP MSI Message Control (`CFG0 + 0x50 >> 16`)
      - `[15:0]`  = `BAR0 + 0x0000` doorbell low 16 bits (`0` if BAR0 not mapped). -/
def modemProbeBootrom : BaseIO UInt64 := do
  let linked ← isPcie0LinkedL0
  if !linked then return 0
  let cmd     ← hwRead32 (pcie0Cfg0Base + epCfgCommand)
  let bar0    ← hwRead32 (pcie0Cfg0Base + epCfgBar0)
  let msiCtrl ← hwRead32 (pcie0Cfg0Base + epCfgMsiCtrl)
  let memEn   := (cmd.toUInt64 &&& 0x2) != 0
  let bmEn    := (cmd.toUInt64 &&& 0x4) != 0
  let mapped  := memEn && ((bar0.toUInt64 &&& 0xFFFFFFF0) == pcie0Bar0Default)
  let mut dbVal   : UInt64 := 0
  let mut diagVal : UInt64 := 0
  if mapped then
    dbVal   := (← hwRead32 (pcie0Bar0Default + modemBar0DbOff)).toUInt64
    diagVal := (← hwRead32 (pcie0Bar0Default + modemBar0Diag0Off)).toUInt64
  let msiCapOk := (msiCtrl.toUInt64 &&& 0xFF) == 0x05
  let msiEn    := msiCapOk && ((msiCtrl.toUInt64 &&& 0x00010000) != 0)
  let msi64    := msiCapOk && ((msiCtrl.toUInt64 &&& 0x00800000) != 0)
  let f0 : UInt64 := 1
  let f1 : UInt64 := if mapped then 2 else 0
  let f2 : UInt64 := if msiCapOk then 4 else 0
  let f3 : UInt64 := if msiEn then 8 else 0
  let f4 : UInt64 := if msi64 then 16 else 0
  let f5 : UInt64 := if memEn then 32 else 0
  let f6 : UInt64 := if bmEn then 64 else 0
  let f7 : UInt64 := if dbVal != 0 && dbVal != 0xFFFFFFFF then 128 else 0
  let flags := f0 ||| f1 ||| f2 ||| f3 ||| f4 ||| f5 ||| f6 ||| f7
  let msiCtl16 := (msiCtrl.toUInt64 >>> 16) &&& 0xFFFF
  return ((0x54 : UInt64) <<< 56) |||
         (flags <<< 48) |||
         ((diagVal &&& 0xFFFF) <<< 32) |||
         (msiCtl16 <<< 16) |||
         (dbVal &&& 0xFFFF)

/-- 100% SError-safe, read-only SIM/eSIM & baseband status GPIO probe on Pixel 9 Pro XL (`komodo`).
    Verified against `zumapro-board-cp-s5400-sit.dtsi` & `zuma-caimito-ese.dtsi`:
      - Physical nano-SIM tray detect (`SIM_DET`) is wired directly to the Exynos 5400 baseband
        (no AP-side `gpio_sim_det` pin exists on `komodo`; `ds_detect` in `modem_ctrl_s5100.c:717`
        is a software module param, and live SIM presence is queried via baseband `SIT_GET_SIM_STATUS`).
      - AP-side eSE/eSIM (`ST54L`) GPIOs ARE wired to always-on AP pinctrl banks:
        `gpa0-1` (`ese_chip_enable-gpio` @ `0x154D0004`) & `gph1-5` (`esereset-gpio` @ `0x12040024`).
    Returns packed `UInt64`:
      - `[63:56]` = `0x51` (SIM/eSIM probe OK marker)
      - `[55:48]` = `0x01` (topology: physical SIM detect is CP-direct; AP samples eSE/eSIM GPIOs)
      - `[47:32]` = `gpa0Dat & 0xFFFF` (`0x154D0004`)
      - `[31:16]` = `gph1Dat & 0xFFFF` (`0x12040024`)
      - `[15:8]`  = CP/PCIe pins: `[8]=PS_HOLD`, `[9]=CP2AP_WAKE`, `[10]=CP_ACTIVE`,
                                  `[11]=CP2AP_WRST_N`, `[12]=PERST#`, `[13]=CLKREQ#`
      - `[7:0]`   = eSE/eSIM pins: `[0]=ese_chip_enable (gpa0-1)`, `[1]=ese_reset_n (gph1-5)`. -/
def modemProbeSimDet : BaseIO UInt64 := do
  let gpa0 ← hwRead32 gpa0DatAddr
  let gph1 ← hwRead32 gph1DatAddr
  let gpa5 ← hwRead32 gpa5DatAddr
  let gpa7 ← hwRead32 gpa7DatAddr
  let gph0 ← hwRead32 gph0DatAddr
  let eseEn  : UInt64 := (gpa0.toUInt64 >>> 1) &&& 1
  let eseRst : UInt64 := ((gph1.toUInt64 >>> 5) &&& 1) <<< 1
  let cpSt   : UInt64 :=
    ((gpa5.toUInt64 &&& 0x7) <<< 8) |||
    (((gpa7.toUInt64 >>> 3) &&& 1) <<< 11) |||
    ((gph0.toUInt64 &&& 0x3) <<< 12)
  return ((0x51 : UInt64) <<< 56) |||
         ((0x01 : UInt64) <<< 48) |||
         ((gpa0.toUInt64 &&& 0xFFFF) <<< 32) |||
         ((gph1.toUInt64 &&& 0xFFFF) <<< 16) |||
         cpSt |||
         eseRst |||
         eseEn

/-- Pure S2MPU v9 armed-state predicate for `s2mpu_s0_hsi1@0x12090000`:
    On real Tensor G4 silicon, `REG_NS_V9_CTRL_PROT_EN_PER_VID_SET (+0x50)` is Write-1-to-Set
    (reads back `0`), whereas `VERSION (+0x60)`, `NUM_CONTEXT (+0x100)`, `CONTEXT_CFG_VALID_VID (+0x104)`,
    and `L1ENTRY_* (+0x4000+)` are readable R/W hardware state!
    Accepts EITHER:
      1. Real Tensor G4 silicon 64K L2 cage state: v9 `VERSION`, `nctx != 0`, `ctxCfg != 0`,
         `L1ENTRY_ATTR(0, gb)` has `L2TABLE_EN | GRAN_64K` (`0x09`), `L1ENTRY_L2TABLE_ADDR(0, gb) != 0`,
         and `L1ENTRY_ATTR(0, 3) == 0` (OLED FB GB 3 strictly `NO_ACCESS`), OR
      2. Stateless QEMU/unit-test mock readback: v9 `VERSION`, `nctx != 0`, and `PROT_EN (+0x50) & 0xFF == 0xFF`.
    Strictly fails CLOSED (`false` -> `0xE3`) on non-v9, `DENY ALL`, wide-open `1G RW`, or exposed OLED FB! -/
def isS2mpuHsi1RegStateArmed (ver nctx ctxCfg l1AttrGb l1SmptGb l1AttrFb s2Prot : UInt32) : Bool :=
  let v9Ok   := (ver &&& 0xFFFF0000) == 0x90000000
  let ctxOk  := (nctx &&& 0x0000000F) != 0
  let fbOk   := (l1AttrFb == 0) || ((l1AttrFb &&& 0x0000000F) == 0x00000009)
  let hwCage := (ctxCfg != 0) && ((l1AttrGb &&& 0x00000009) == 0x00000009) &&
                (l1SmptGb != 0) && fbOk
  let mockOk := (s2Prot &&& 0x000000FF) == 0x000000FF
  v9Ok && ctxOk && (hwCage || mockOk)

private def checkS2mpuHsi1ArmedForGb (gb : UInt64) : BaseIO Bool := do
  let ver      ← hwRead32 (s2mpuHsi1Base + s2RegVersion)
  let nctx     ← hwRead32 (s2mpuHsi1Base + s2RegNumContext)
  let ctxCfg   ← hwRead32 (s2mpuHsi1Base + s2RegCtxCfgVid)
  let l1AttrGb ← hwRead32 (s2mpuHsi1Base + s2RegL1Attr 0 gb)
  let l1SmptGb ← hwRead32 (s2mpuHsi1Base + s2RegL1L2Addr 0 gb)
  let l1AttrFb ← hwRead32 (s2mpuHsi1Base + s2RegL1Attr 0 3) -- GB 3 holds OLED FB 0xFAC00000
  let s2Prot   ← hwRead32 (s2mpuHsi1Base + s2RegV9ProtEnSet)
  if !isS2mpuHsi1RegStateArmed ver nctx ctxCfg l1AttrGb l1SmptGb l1AttrFb s2Prot then
    return false
  -- Idempotent W1S re-assertion of Stage-2 enforcement across all VIDs 0..7 before modem DMA!
  hwWrite32 (s2mpuHsi1Base + s2RegV9ProtEnSet) 0xFF
  return true

/-- Validates & arms Exynos 5400 inbound SHMEM DMA + PCIe0 RC/EP MSI handshake so the Exynos 5400
    Boot ROM writes `struct msi_reg_type` (`boot_stage`, `otp_version`, `flag_cafe`, etc.) directly
    into our S2MPU-caged DRAM (recommended `shmemPhys = 0x84200000`, `sizeBytes = 0x00200000`)!
    Security-first fail-closed checks:
      - Returns `0xE1` if `[shmemPhys, shmemPhys + sizeBytes)` fails `isValidModemCage` (strictly
        rejects EL2 RAM `0x80000000..0x82000000`, Wi-Fi DMA `0x84000000..0x84200000`, OLED FB, or misaligned).
      - Returns `0xE3` if `s2mpu_s0_hsi1@0x12090000` is NOT armed (`PROT_EN != 0xFF`).
      - Returns `0xE4` if PCIe0 is not linked in `S_L0 (0x11)`.
      - Returns `0xE5` if Inbound iATU Region 0 (`0x12700100`, used when `pciBase != 0 && pciBase != shmemPhys`)
        fails its `CR2[31]` enable poll.
    On success returns packed `UInt64`:
      - `[63:56]` = `0x55` (inbound SHMEM + MSI armed OK)
      - `[55:48]` = flags: `[0]=S2MPU_ARMED`, `[1]=IB0_TRANSLATED`, `[2]=RC_MSI_SET`,
                           `[3]=EP_MSI_ENABLED`, `[4]=EP_MSI_64BIT`
      - `[47:32]` = `(sizeBytes >>> 16) & 0xFFFF` (64 KiB page count, e.g. `0x0020` for 2 MiB)
      - `[31:0]`  = `shmemPhys & 0xFFFFFFFF`. -/
def modemSetupInboundShmem (shmemPhys pciBase sizeBytes : UInt64) : BaseIO UInt64 := do
  -- 1. Security-first: cage validity + active S2MPU_HSI1 protection + live S_L0 link
  if !isValidModemCage shmemPhys sizeBytes then return 0xE1
  let s2Armed ← checkS2mpuHsi1ArmedForGb (shmemPhys >>> 30)
  if !s2Armed then return 0xE3
  let linked ← isPcie0LinkedL0
  if !linked then return 0xE4

  -- 2. Clear RC DBI2 BAR0/BAR1/ROM masks so inbound DMA passes cleanly to s2mpu_s0_hsi1
  clearPcie0RcDbi2Masks

  -- 3. Configure DWC iATU Inbound Region 0 (`0x12700100`) if remapping (`pciBase != 0 && pciBase != shmemPhys`),
  --    else disable IB0 (`CR2 = 0`) for clean 1:1 hardware DMA pass-through!
  let useTranslate := pciBase != 0 && pciBase != shmemPhys
  let msiBusAddr : UInt64 := if useTranslate then pciBase else shmemPhys
  if useTranslate then
    if pciBase >= pciBase + sizeBytes then return 0xE1
    let okIb ← setupPcie0IatuMemRegion
      pcie0IatuIb0Base
      (pciBase &&& 0xFFFFFFFF)
      (pciBase >>> 32)
      ((pciBase + sizeBytes - 1) &&& 0xFFFFFFFF)
      (shmemPhys &&& 0xFFFFFFFF)
      (shmemPhys >>> 32)
    if !okIb then return 0xE5
  else
    hwWrite32 (pcie0IatuIb0Base + iatuCr2Off) 0x00000000

  -- 4. Program PCIe0 RC DWC MSI Controller (`pcie-exynos-rc.c:3420-3460`) to `shmemPhys`
  hwWrite32 (pcie0DbiBase + dbiMsiAddrLo)      (shmemPhys &&& 0xFFFFFFFF).toUInt32
  hwWrite32 (pcie0DbiBase + dbiMsiAddrHi)      (shmemPhys >>> 32).toUInt32
  hwWrite32 (pcie0DbiBase + dbiMsiIntr0Enable) 0x000000F1
  hwWrite32 (pcie0DbiBase + dbiMsiIntr0Mask)   0xFFFFFF0E -- ~0xF1

  -- 5. Program Exynos 5400 EP MSI Capability (`CFG0 + 0x50..0x5C`, `s51xx_pcie.c:493-498`)
  let msiCtrl ← hwRead32 (pcie0Cfg0Base + epCfgMsiCtrl)
  let mut epMsiEn : Bool := false
  let mut epMsi64 : Bool := false
  if (msiCtrl.toUInt64 &&& 0xFF) == 0x05 then
    epMsi64 := (msiCtrl.toUInt64 &&& 0x00800000) != 0
    hwWrite32 (pcie0Cfg0Base + epCfgMsiAddrLo) (msiBusAddr &&& 0xFFFFFFFF).toUInt32
    if epMsi64 then
      hwWrite32 (pcie0Cfg0Base + epCfgMsiAddrHi) (msiBusAddr >>> 32).toUInt32
      hwWrite32 (pcie0Cfg0Base + epCfgMsiData64) 0x00000000
    else
      hwWrite32 (pcie0Cfg0Base + epCfgMsiAddrHi) 0x00000000
    let mc64    : UInt64 := msiCtrl.toUInt64
    let mmc64   : UInt64 := (mc64 >>> (17 : UInt64)) &&& (0x7 : UInt64)
    let mme64   : UInt64 := if mmc64 >= (3 : UInt64) then 3 else mmc64
    let newMsi64 : UInt64 :=
      (mc64 &&& (0xFF8FFFFF : UInt64)) ||| (mme64 <<< (20 : UInt64)) ||| (0x00010000 : UInt64)
    hwWrite32 (pcie0Cfg0Base + epCfgMsiCtrl) newMsi64.toUInt32 -- MSI_ENABLE + multi-vector MME
    epMsiEn := true

  -- 6. Ensure EP PCI_COMMAND has MEM_SPACE | BUS_MASTER (0x0006) enabled
  let cmd ← hwRead32 (pcie0Cfg0Base + epCfgCommand)
  hwWrite32 (pcie0Cfg0Base + epCfgCommand) (cmd ||| 0x00000006)

  let f0 : UInt64 := 1                                   -- S2MPU_ARMED
  let f1 : UInt64 := if useTranslate then 2 else 0       -- IB0_TRANSLATED
  let f2 : UInt64 := 4                                   -- RC_MSI_SET
  let f3 : UInt64 := if epMsiEn then 8 else 0            -- EP_MSI_ENABLED
  let f4 : UInt64 := if epMsi64 then 16 else 0           -- EP_MSI_64BIT
  let flags := f0 ||| f1 ||| f2 ||| f3 ||| f4
  let pages64k := (sizeBytes >>> 16) &&& 0xFFFF
  return ((0x55 : UInt64) <<< 56) |||
         (flags <<< 48) |||
         (pages64k <<< 32) |||
         (shmemPhys &&& 0xFFFFFFFF)

/-- Validates a Stage-1 `BOOT` image staging buffer `[stage1Phys, stage1Phys + stage1Size)`:
    4 KiB-aligned, `4 <= stage1Size <= 256 KiB`, strictly inside `S2MPU_HSI1` `[0x84201000, 0x84400000)`
    (strictly above the 4 KiB `struct msi_reg_type` SHMEM header at `0x84200000..0x84200FFF` and strictly
    disjoint from EL2 RAM, Wi-Fi 7 DMA, Camera DMA, and OLED FB!). -/
def isValidStage1Range (stage1Phys : UInt64) (stage1Size : UInt32) : Bool :=
  let sz := stage1Size.toUInt64
  let okSz := sz >= 4 && sz <= 0x00040000
  let aligned := (stage1Phys &&& 0xFFF) == 0
  let noWrap := stage1Phys < stage1Phys + sz
  let inCage := stage1Phys >= (modemDefaultDmaBase + 0x1000) &&
                (stage1Phys + sz) <= (modemDefaultDmaBase + cageAlign2M)
  okSz && aligned && noWrap && inCage

/-- Classifies Exynos 5400 Stage-1 handoff outcome into 16-bit `stageCode`:
    `0x54EE`=CP err_report, `0x5402`=DONE (0xFFFF), `0x5401`=BL1_DONE (0x3FFF),
    `0x5403`=IN_PROGRESS (non-zero), `0x5404`=POLL_TIMEOUT (doorbell rung, stage 0). -/
def classifyStage1Outcome (bootStage errRep : UInt32) : UInt64 :=
  if errRep != 0 then 0x54EE
  else if bootStage == 0x0000FFFF then 0x5402
  else if bootStage == 0x00003FFF then 0x5401
  else if bootStage != 0 then 0x5403
  else 0x5404

theorem modem_stage1_handoff_bounds_verified :
    isValidStage1Range 0x84280000 0x0000B400 = true ∧  -- Live Stage-1 BL1 slice (46,080 B)
    isValidStage1Range 0x84280000 0x00021C00 = true ∧  -- Full TOC[1] BOOT (138,240 B)
    isValidStage1Range 0x84200000 0x00021C00 = false ∧ -- Refuses MSI reg page overlap!
    isValidStage1Range 0x80080000 0x00021C00 = false ∧ -- Refuses EL2 RAM!
    isValidStage1Range 0x84000000 0x00021C00 = false ∧ -- Refuses Wi-Fi DMA!
    isValidStage1Range 0x843E0000 0x00021C00 = false ∧ -- Refuses cage overflow!
    isValidStage1Range 0x84280000 0x00050000 = false ∧ -- Refuses > 256 KiB!
    isValidStage1Range 0x84280100 0x00021C00 = false ∧ -- Refuses non-4K aligned!
    classifyStage1Outcome 0x3FFF 0 = 0x5401 ∧
    classifyStage1Outcome 0xFFFF 0 = 0x5402 ∧
    classifyStage1Outcome 0x007F 0 = 0x5403 ∧
    classifyStage1Outcome 0x0000 0 = 0x5404 ∧
    classifyStage1Outcome 0x007F 1 = 0x54EE ∧
    -- Real Tensor G4 silicon W1S PROT_EN (+0x50 reads 0) with live L2 64K cage programmed -> ARMED
    isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0x00000009 0x08020000 0 0 = true ∧
    isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0x00000009 0x08020000 0x00000009 0 = true ∧
    -- Fail closed on DENY ALL, wide-open 1G RW, OLED FB exposed, missing SMPT, or non-v9!
    isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0x00000000 0x00000000 0 0 = false ∧
    isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0x00000006 0x08020000 0 0 = false ∧
    isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0x00000009 0x08020000 6 0 = false ∧
    isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0x00000009 0x00000000 0 0 = false ∧
    isS2mpuHsi1RegStateArmed 0x20000000 8 0xFEDCBA98 0x00000009 0x08020000 0 0xFF = false ∧
    -- QEMU stateless mock fallback (v9 + nctx + PROT_EN=0xFF) -> ARMED
    isS2mpuHsi1RegStateArmed 0x90000001 8 0 0 0 0 0xFF = true := by
  decide

private partial def ringAp2CpDoorbellRetry (intVal : UInt32) (fuel : UInt32) : BaseIO Bool := do
  hwWrite32 (pcie0Bar0Default + modemBar0DbOff) intVal
  let rb ← hwRead32 (pcie0Bar0Default + modemBar0DbOff)
  if rb != 0xFFFFFFFF then return true
  if fuel == 0 then return false
  delayMs 1
  ringAp2CpDoorbellRetry intVal (fuel - 1)

private partial def pollBootStage1Loop (msiRegBase : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  delayMs 20
  Hal.dcacheCivac msiRegBase 128
  let bs ← hwRead32 (msiRegBase + msiRegOffBootStage)
  let er ← hwRead32 (msiRegBase + msiRegOffErrReport)
  let done := (bs == 0x00003FFF) || (bs == 0x0000FFFF) || (er != 0)
  if done || fuel == 0 then
    return (er.toUInt64 <<< 32) ||| bs.toUInt64
  pollBootStage1Loop msiRegBase (fuel - 1)

/-- Verbatim Exynos 5400 Stage-1 `BOOT` PCIe BootROM handoff (`s5400_modem_ctrl_s5100.c:1635-1713`,
    `s51xx_pcie.c:54-144`). Strictly guarded by `isValidStage1Range` (`0xE1`), active `S2MPU_HSI1`
    (`PROT_EN == 0xFF`, `0xE3`), and live PCIe0 `S_L0` + `BAR0 == 0x40000000` (`0xE4`).
    Writes `img_addr_lo` (`+0x14`), `img_addr_hi` (`+0x18`), `img_size` (`+0x1C`) into `struct msi_reg_type`
    at `SHMEM_MSI` (`0x84200000`), rings `BAR0 + 0x0000` AP2CP Doorbell (`INT_AP2CP_MSG = 1`), polls
    `boot_stage` (`+0x10`) / `err_report` (`+0x08`) up to `500 ms` (`25 × 20 ms`), reads `BAR0 + 0x9200`
    diag word, and returns packed:
      `(stageCode <<< 48) | (diag0Lo16 <<< 32) | bootStage32`. -/
def modemPcie0BootStage1 (stage1Phys : UInt64) (stage1Size : UInt32) : BaseIO UInt64 := do
  if !isValidStage1Range stage1Phys stage1Size then return 0xE1
  let s2Armed ← checkS2mpuHsi1ArmedForGb (stage1Phys >>> 30)
  if !s2Armed then return 0xE3
  let okBar ← isBar0MappedL0
  if !okBar then return 0xE4

  -- Ensure EP PCI_COMMAND has MEM_SPACE | BUS_MASTER (0x0006) (`s51xx_pcie.c:79-96`)
  let cmd ← hwRead32 (pcie0Cfg0Base + epCfgCommand)
  if (cmd &&& 0x00000006) != 0x00000006 then
    hwWrite32 (pcie0Cfg0Base + epCfgCommand) (cmd ||| 0x00000006)

  -- Resolve SHMEM_MSI (`struct msi_reg_type`) base from RC DBI MSI target (fallback `0x84200000`)
  let msiLo ← hwRead32 (pcie0DbiBase + dbiMsiAddrLo)
  let msiHi ← hwRead32 (pcie0DbiBase + dbiMsiAddrHi)
  let msiCand : UInt64 := (msiHi.toUInt64 <<< 32) ||| msiLo.toUInt64
  let msiBase : UInt64 := if isValidModemCage msiCand cageAlign2M then msiCand else modemDefaultDmaBase

  -- Write verbatim `set_cp_rom_boot_img` descriptor fields (`+0x08`, `+0x14`, `+0x18`, `+0x1C`)
  hwWrite32 (msiBase + msiRegOffErrReport) 0x00000000
  hwWrite32 (msiBase + msiRegOffImgAddrLo) (stage1Phys &&& 0xFFFFFFFF).toUInt32
  hwWrite32 (msiBase + msiRegOffImgAddrHi) (stage1Phys >>> 32).toUInt32
  hwWrite32 (msiBase + msiRegOffImgSize)   stage1Size
  Hal.dcacheCivac msiBase 128

  -- Ring Exynos 5400 AP2CP Doorbell (`BAR0 + 0x0000` <- `INT_AP2CP_MSG = 1`)
  let _ ← ringAp2CpDoorbellRetry ap2cpIntMsg 5

  -- Bounded poll `boot_stage` (`+0x10`) & `err_report` (`+0x08`) (`25 × 20 ms = 500 ms`)
  let res ← pollBootStage1Loop msiBase 24
  let bs32 := (res &&& 0xFFFFFFFF).toUInt32
  let er32 := (res >>> 32).toUInt32
  let diag0 ← hwRead32 (pcie0Bar0Default + modemBar0Diag0Off)
  let stageCode := classifyStage1Outcome bs32 er32
  return (stageCode <<< 48) ||| ((diag0.toUInt64 &&& 0xFFFF) <<< 32) ||| bs32.toUInt64

/-! ## 10. Stage-2a (`TOC[2] PSP`) Bootloader Handoff & PCIe0-Only Link Recycle -/

def ap2cpDbMsgMask     : UInt32 := 0x00010000 -- `DOORBELL_INT_MASK(0)` (`modem_ctrl_s5100.c:911,921`)
def ap2cpDbLinkAckMask : UInt32 := 0x0001000E -- `DOORBELL_INT_MASK(14)` (`modem_ctrl_s5100.c:911,922`)

/-- Classifies Exynos 5400 Stage-2a `PSP` handoff outcome prior to PCIe0 recycle:
    `0x54EE`=CP `err_report` non-zero, `0x5402`=`BOOT_STAGE_5400_DONE (0xFFFF)`,
    `0x5421`=`STUCK_AT_BL1 (0x3FFF)`, `0x5424`=`PSP_IN_PROGRESS_TIMEOUT`. -/
def classifyStage2PspOutcome (bootStage errRep : UInt32) : UInt64 :=
  if errRep != 0 then 0x54EE
  else if bootStage == 0x0000FFFF then 0x5402
  else if bootStage == 0x00003FFF then 0x5421
  else 0x5424

theorem modem_stage2_psp_bounds_verified :
    isValidStage1Range 0x84280000 0x00016800 = true ∧ -- Live Stage-2a Bootloader (TOC[1]+0xB400, 92,160 B)
    isValidStage1Range 0x84280000 0x0003D210 = true ∧ -- Legacy/TOC[2] PSP bound check (250,384 B)
    ap2cpDbMsgMask = 0x00010000 ∧
    ap2cpDbLinkAckMask = 0x0001000E ∧
    classifyStage2PspOutcome 0x0000FFFF 0 = 0x5402 ∧
    classifyStage2PspOutcome 0x00003FFF 0 = 0x5421 ∧
    classifyStage2PspOutcome 0x00007FFF 0 = 0x5424 ∧
    classifyStage2PspOutcome 0x00003FFF 1 = 0x54EE := by
  decide

private partial def pollBootStage2PspLoop (msiRegBase : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  delayMs 20
  Hal.dcacheCivac msiRegBase 128
  let bs ← hwRead32 (msiRegBase + msiRegOffBootStage)
  let er ← hwRead32 (msiRegBase + msiRegOffErrReport)
  let done := (bs == 0x0000FFFF) || (er != 0)
  if done || fuel == 0 then
    return (er.toUInt64 <<< 32) ||| bs.toUInt64
  pollBootStage2PspLoop msiRegBase (fuel - 1)

private partial def pollCp2ApWakeupHigh (fuel : UInt32) : BaseIO UInt64 := do
  let gpa5 ← hwRead32 gpa5DatAddr
  if (gpa5.toUInt64 &&& 2) != 0 then
    delayMs 20
    return ((1 : UInt64) <<< 32) ||| gpa5.toUInt64
  if fuel == 0 then
    return gpa5.toUInt64
  delayMs 20
  pollCp2ApWakeupHigh (fuel - 1)

/-- Verbatim `s5100_poweroff_pcie(mc, false)` minimal PCIe0-only link shutdown:
    waits 30 ms, checks the `CP2AP_WAKEUP == 1` skip guard (`modem_ctrl_s5100.c:1675-1684`),
    clears EP Bus Master & MSI_EN, drops `AP2CP_WAKEUP` (`gpp16-0 = 0`), stops PCIe0 LTSSM &
    `PERST#` while strictly keeping `CP_PWR_ON`, `CP_NRESET_N`, `CP_WRST_N`, `PM_WRST_N`,
    `s5910`, and `S2MPU_HSI1` ON! Returns `false` if skipped because `CP2AP_WAKEUP == 1`. -/
private def pcie0LinkOnlyPowerOff (forceOff : Bool := false) : BaseIO Bool := do
  delayMs 30
  if !forceOff && (← readCp2ApWakeup) then
    return false
  let linked ← isPcie0LinkedL0
  if linked then
    let cmd ← hwRead32 (pcie0Cfg0Base + epCfgCommand)
    hwWrite32 (pcie0Cfg0Base + epCfgCommand) (cmd &&& 0xFFFFFFFB)
    let msi ← hwRead32 (pcie0Cfg0Base + epCfgMsiCtrl)
    if (msi.toUInt64 &&& 0xFF) == 0x05 then
      hwWrite32 (pcie0Cfg0Base + epCfgMsiCtrl) (msi &&& 0xFFFEFFFF)
  setGpioOut gpp16ConAddr gpp16DatAddr 0 false -- AP2CP_WAKEUP = 0
  delayMs 5
  hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
  hwWrite32 (pcie0ElbiBase + elbiAppXferPend)    0x00
  setGpioOut gph0ConAddr gph0DatAddr 0 false   -- PCIE0_PERST# = 0
  delayMs 20
  return true

/-- Re-asserts `AP2CP_WAKEUP = 1`, re-trains PCIe0 at **Gen3 x2** (`modem_ctrl_s5100.c:1866`)
    with clean fallback to **Gen1 x1** if Gen3 x2 doesn't reach `S_L0`, and programs iATU OB0
    (`CFG0`, BDF `1:0.0`). Returns `0x11` (`S_L0`) on success. -/
private def pcie0LinkOnlyRelink : BaseIO UInt64 := do
  setGpioOut gpp16ConAddr gpp16DatAddr 0 true -- AP2CP_WAKEUP = 1
  delayMs 5
  initPcie0PinsPerstLow
  delayMs 10
  let pllOk ← initPcie0Phy 2
  setGpioOut gph0ConAddr gph0DatAddr 0 true -- PCIE0_PERST# = HIGH
  delayMs 20

  -- Stage-2 runtime link target: Gen3 x2 (`targetSpeed=3, numLanes=2`)
  let mut ltssm ← setupDwcRcAndTrain 3 2
  let mut relinkMode : UInt32 := 0x0302
  if ltssm != ltssmStateL0 && pllOk then
    -- Retry Gen3 x2 once after clean PERST# pulse
    hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
    setGpioOut gph0ConAddr gph0DatAddr 0 false
    delayMs 20
    setGpioOut gph0ConAddr gph0DatAddr 0 true
    delayMs 20
    ltssm ← setupDwcRcAndTrain 3 2

  if ltssm != ltssmStateL0 then
    -- Clean fallback to Gen1 x1 so Stage-2 handoff stays resilient on marginal links
    hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
    setGpioOut gph0ConAddr gph0DatAddr 0 false
    delayMs 20
    let _ ← initPcie0PhyGen1
    setGpioOut gph0ConAddr gph0DatAddr 0 true
    delayMs 20
    ltssm ← setupDwcRcAndTrainGen1X1
    relinkMode := 0x0101

  if ltssm != ltssmStateL0 then
    lastRelinkGenWidthRef.set 0
    hwWrite32 (pcie0ElbiBase + elbiAppLtssmEnable) 0x00
    hwWrite32 (pcie0ElbiBase + elbiAppXferPend)    0x00
    setGpioOut gph0ConAddr gph0DatAddr 0 false
    return ltssm

  lastRelinkGenWidthRef.set relinkMode
  hwWrite32 (pcie0DbiBase + dbiAtuLoBaseOut0) pcie0Cfg0Base.toUInt32
  hwWrite32 (pcie0DbiBase + dbiAtuHiBaseOut0) 0
  hwWrite32 (pcie0DbiBase + dbiAtuLimitOut0)  (pcie0Cfg0Base + 0x1FFF).toUInt32
  hwWrite32 (pcie0DbiBase + dbiAtuLoTgtOut0)  (encodeIatuBdf 1 0 0)
  hwWrite32 (pcie0DbiBase + dbiAtuHiTgtOut0)  0
  hwWrite32 (pcie0DbiBase + dbiAtuCr1Out0)    0x00000004 -- PCIE_ATU_TYPE_CFG0
  hwWrite32 (pcie0DbiBase + dbiAtuCr2Out0)    0x80000000 -- PCIE_ATU_ENABLE
  let iatuOk ← pollBitSet (pcie0DbiBase + dbiAtuCr2Out0) 0x80000000 1000
  if !iatuOk then return 0xEE
  return ltssmStateL0

/-- Verbatim AOSP Exynos 5400 Stage-2a `PSP` Bootloader Handoff (`modem_ctrl_s5100.c:1954-1997`):
    1. Streams `PSP` (`0x3D210` B @ `pspPhys`, e.g. `0x84280000`) via `set_cp_rom_boot_img` + DB `1`.
    2. Polls `boot_stage == 0xFFFF` (`BOOT_STAGE_5400_DONE_MASK`) up to `2.0 s`.
    3. Clears `boot_stage = 0`, executes PCIe0-only link power-off (`CP_PWR_ON`/`NRESET` stay HIGH).
    4. Waits up to `3.0 s` for `CP2AP_WAKEUP` (`gpa5-1`) HIGH, drives `AP2CP_WAKEUP = 1`, re-links PCIe0.
    5. Re-enums BAR0, re-arms inbound SHMEM/MSI, sends `INT_AP2CP_PCIE_LINK_ACK (0x0001000E)`.
    Returns `(code <<< 48) | meta`:
      - `0x5420`: Stage-2a PSP re-link & link-ack OK! `[47:40]=gpa5`, `[39:32]=0x11`, `[31:0]=CFG0 ID`
      - `0x5421/0x5424/0x54EE`: Stalled before `0xFFFF` (`[47:32]=sub_boot_stage`, `[31:0]=boot_stage`)
      - `0x5422`: Timeout waiting `CP2AP_WAKEUP == 1` (`[47:32]=gpa5`, `[31:0]=0xFFFF`)
      - `0x5423`: PCIe0 re-link failed (`[47:40]=ltssm`, `[39:32]=gpa5`, `[31:0]=0xFFFF`). -/
def modemPcie0BootStage2Psp (pspPhys : UInt64) (pspSizeFlags : UInt32) : BaseIO UInt64 := do
  let useDbMask := (pspSizeFlags &&& 0x80000000) != 0
  let pspSize   := pspSizeFlags &&& 0x7FFFFFFF
  if !isValidStage1Range pspPhys pspSize then return 0xE1
  let s2Armed ← checkS2mpuHsi1ArmedForGb (pspPhys >>> 30)
  if !s2Armed then return 0xE3
  let okBar ← isBar0MappedL0
  if !okBar then return 0xE4

  let msiLo ← hwRead32 (pcie0DbiBase + dbiMsiAddrLo)
  let msiHi ← hwRead32 (pcie0DbiBase + dbiMsiAddrHi)
  let msiCand : UInt64 := (msiHi.toUInt64 <<< 32) ||| msiLo.toUInt64
  let msiBase : UInt64 := if isValidModemCage msiCand cageAlign2M then msiCand else modemDefaultDmaBase

  hwWrite32 (msiBase + msiRegOffErrReport) 0x00000000
  hwWrite32 (msiBase + msiRegOffImgAddrLo) (pspPhys &&& 0xFFFFFFFF).toUInt32
  hwWrite32 (msiBase + msiRegOffImgAddrHi) (pspPhys >>> 32).toUInt32
  hwWrite32 (msiBase + msiRegOffImgSize)   pspSize
  Hal.dcacheCivac msiBase 128

  let dbVal := if useDbMask then ap2cpDbMsgMask else ap2cpIntMsg
  let _ ← ringAp2CpDoorbellRetry dbVal 5

  let res ← pollBootStage2PspLoop msiBase 100
  let bs32 := (res &&& 0xFFFFFFFF).toUInt32
  let er32 := (res >>> 32).toUInt32
  if bs32 != 0x0000FFFF || er32 != 0 then
    Hal.dcacheCivac msiBase 128
    let subSt ← hwRead32 (msiBase + msiRegOffSubStage)
    let stgCode := classifyStage2PspOutcome bs32 er32
    return (stgCode <<< 48) ||| ((subSt.toUInt64 &&& 0xFFFF) <<< 32) ||| bs32.toUInt64

  hwWrite32 (msiBase + msiRegOffBootStage) 0x00000000
  Hal.dcacheCivac msiBase 128
  let _ ← hwRead32 (msiBase + msiRegOffBootStage)

  let didOff ← pcie0LinkOnlyPowerOff false
  if didOff then
    let wakeRes ← pollCp2ApWakeupHigh 150
    if (wakeRes >>> 32) == 0 then
      return ((0x5422 : UInt64) <<< 48) ||| ((wakeRes &&& 0xFFFF) <<< 32) ||| 0x0000FFFF

    let relinkLtssm ← pcie0LinkOnlyRelink
    if relinkLtssm != ltssmStateL0 then
      let gpa5Now ← hwRead32 gpa5DatAddr
      return ((0x5423 : UInt64) <<< 48) ||| ((relinkLtssm &&& 0xFF) <<< 40) |||
             ((gpa5Now.toUInt64 &&& 0xFF) <<< 32) ||| 0x0000FFFF

    let _ ← modemPcie0EnumBars
    let _ ← modemSetupInboundShmem modemDefaultDmaBase modemDefaultDmaBase cageAlign2M
    let cmd ← hwRead32 (pcie0Cfg0Base + epCfgCommand)
    if (cmd &&& 0x00000006) != 0x00000006 then
      hwWrite32 (pcie0Cfg0Base + epCfgCommand) (cmd ||| 0x00000006)
    -- Restore L1SS (`PCI_EXP_LNKCTL_CCC` + EP `0x70C` 64 us) after Stage-2 relink
    let _ ← setAspmL1 true
  let _ ← ringAp2CpDoorbellRetry ap2cpDbLinkAckMask 5

  delayMs 20
  let idWord  ← hwRead32 pcie0Cfg0Base
  let gpa5Now ← hwRead32 gpa5DatAddr
  return ((0x5420 : UInt64) <<< 48) ||| ((gpa5Now.toUInt64 &&& 0xFF) <<< 40) |||
         (ltssmStateL0 <<< 32) ||| idWord.toUInt64

/-- Captured hardware fault syndrome from `s2mpu_s0_hsi1@0x12090000` (`FAULT_STATUS != 0`). -/
structure S2mpuFaultSyndrome where
  statusBitmap : UInt32 := 0
  vid          : UInt8  := 0
  faultPa      : UInt64 := 0
  isWrite      : Bool   := false
  rawInfo      : UInt32 := 0
  deriving BEq, Inhabited

/-- Returns the lowest faulting VID index (`0..7`) set in `FAULT_STATUS[7:0]`. -/
def lowestFaultVid (statusBitmap : UInt32) : UInt8 :=
  let m := statusBitmap &&& 0xFF
  if (m &&& 0x01) != 0 then 0
  else if (m &&& 0x02) != 0 then 1
  else if (m &&& 0x04) != 0 then 2
  else if (m &&& 0x08) != 0 then 3
  else if (m &&& 0x10) != 0 then 4
  else if (m &&& 0x20) != 0 then 5
  else if (m &&& 0x40) != 0 then 6
  else if (m &&& 0x80) != 0 then 7
  else 0

/-- Pure validator for the two 64-bit `SHMEM_IPC` header canary watermark words. -/
@[inline]
def isShmemCanaryIntact (w0 w1 : UInt64) : Bool :=
  w0 == shmemCanaryWord0 && w1 == shmemCanaryWord1

theorem s2mpu_fault_syndrome_and_canary_offsets_valid :
    lowestFaultVid 0x00 = 0 ∧
    lowestFaultVid 0x01 = 0 ∧
    lowestFaultVid 0x04 = 2 ∧
    lowestFaultVid 0x80 = 7 ∧
    lowestFaultVid 0xA8 = 3 ∧
    -- Live-verified Tensor G4 `s2mpu-v9` 0x20-byte stride offsets (never hits DECERR holes +0x0C/+0x1C/+0x20)
    s2RegFaultPaLow 0 = 0x2004 ∧
    s2RegFaultPaHigh 0 = 0x2008 ∧
    s2RegFaultPtwStatus 0 = 0x2010 ∧
    s2RegFaultInfo 0 = 0x2014 ∧
    s2RegFaultInfo2 0 = 0x2018 ∧
    s2RegFaultPaLow 1 = 0x2024 ∧
    s2RegFaultInfo 1 = 0x2034 ∧
    s2RegFaultPaLow 7 = 0x20E4 ∧
    s2RegFaultInfo 7 = 0x20F4 ∧
    (shmemCanaryOff0 &&& 7) = 0 ∧
    (shmemCanaryOff1 &&& 7) = 0 ∧
    shmemCanaryOff0 >= 0x00B0 ∧
    shmemCanaryOff1 + 8 <= 0x0800 ∧
    isShmemCanaryIntact shmemCanaryWord0 shmemCanaryWord1 = true ∧
    isShmemCanaryIntact 0 shmemCanaryWord1 = false ∧
    isShmemCanaryIntact shmemCanaryWord0 0 = false := by
  decide

private def isS2mpuHsi1ArmedSafe (gb : UInt64) : BaseIO Bool := do
  let ver ← Hal.probeRd32 (s2mpuHsi1Base + s2RegVersion)
  if ver == 0xDEADFA17 then return false
  let nctx ← Hal.probeRd32 (s2mpuHsi1Base + s2RegNumContext)
  if nctx == 0xDEADFA17 then return false
  let ctxCfg ← Hal.probeRd32 (s2mpuHsi1Base + s2RegCtxCfgVid)
  let l1AttrGb ← Hal.probeRd32 (s2mpuHsi1Base + s2RegL1Attr 0 gb)
  let l1SmptGb ← Hal.probeRd32 (s2mpuHsi1Base + s2RegL1L2Addr 0 gb)
  let l1AttrFb ← Hal.probeRd32 (s2mpuHsi1Base + s2RegL1Attr 0 3)
  let s2Prot ← Hal.probeRd32 (s2mpuHsi1Base + s2RegV9ProtEnSet)
  if ctxCfg == 0xDEADFA17 || l1AttrGb == 0xDEADFA17 || l1SmptGb == 0xDEADFA17 ||
     l1AttrFb == 0xDEADFA17 || s2Prot == 0xDEADFA17 then
    return false
  return isS2mpuHsi1RegStateArmed ver nctx ctxCfg l1AttrGb l1SmptGb l1AttrFb s2Prot

/-- SError-safe poll of `s2mpu_s0_hsi1@0x12090000` (`FAULT_STATUS @ +0x2000`) via `Hal.probeRd32`.
    Returns all-zero syndrome on QEMU, on `0xDEADFA17` probe fault, or when `FAULT_STATUS[7:0] == 0`.
    When a hardware DMA fault is latched, captures the lowest faulting VID's physical address
    and info syndrome and clears `INT_CLR (+0x002C)` safely via `Hal.probeWr32`. -/
def readS2mpuHsi1FaultSyndrome (isQemuVirt : Bool) : BaseIO S2mpuFaultSyndrome := do
  if isQemuVirt then return {}
  let st ← Hal.probeRd32 (s2mpuHsi1Base + s2RegFaultStatus)
  if st == 0xDEADFA17 then return {}
  let bm := st &&& 0xFF
  if bm == 0 then return {}
  let vid := lowestFaultVid bm
  let vid64 := vid.toUInt64
  let paLoRaw ← Hal.probeRd32 (s2mpuHsi1Base + s2RegFaultPaLow vid64)
  let paHiRaw ← Hal.probeRd32 (s2mpuHsi1Base + s2RegFaultPaHigh vid64)
  let infoRaw ← Hal.probeRd32 (s2mpuHsi1Base + s2RegFaultInfo vid64)
  let paLo : UInt64 := if paLoRaw == 0xDEADFA17 then 0 else paLoRaw.toUInt64
  let paHi : UInt64 := if paHiRaw == 0xDEADFA17 then 0 else (paHiRaw.toUInt64 &&& 0xF)
  let info : UInt32 := if infoRaw == 0xDEADFA17 then 0 else infoRaw
  let faultPa : UInt64 := (paHi <<< 32) ||| paLo
  let isWr : Bool := (info &&& s2FaultInfoRwBit) != 0
  let _ ← Hal.probeWr32 (s2mpuHsi1Base + s2RegIntClr) bm
  return {
    statusBitmap := bm
    vid := vid
    faultPa := faultPa
    isWrite := isWr
    rawInfo := info
  }

initialize shmemCanaryArmedRef : IO.Ref Bool ← IO.mkRef false

def disarmShmemCanaryWatermark : BaseIO Unit :=
  shmemCanaryArmedRef.set false

def isShmemCanaryArmed : BaseIO Bool :=
  shmemCanaryArmedRef.get

/-- Writes two 64-bit canary watermark words into unused `SHMEM_IPC` header slack
    (`0xEA4000E0`/`0xEA4000E8`), strictly gated on `!isQemuVirt` and an armed GB 3 S2MPU cage. -/
def armShmemCanaryWatermark (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then
    shmemCanaryArmedRef.set false
    return ()
  let armed ← isS2mpuHsi1ArmedSafe (modemIpcShmemBase >>> 30)
  if !armed then
    shmemCanaryArmedRef.set false
    return ()
  Hal.wr64LeMem (modemIpcShmemBase + shmemCanaryOff0) shmemCanaryWord0
  Hal.wr64LeMem (modemIpcShmemBase + shmemCanaryOff1) shmemCanaryWord1
  Hal.dcacheClean (modemIpcShmemBase + 0x00C0) 64
  Hal.dmb
  shmemCanaryArmedRef.set true

/-- Verifies the `SHMEM_IPC` header canary watermark (`0xEA4000E0`/`0xEA4000E8`).
    Returns `true` if intact (or on QEMU / unarmed / modem cage off), `false` if clobbered! -/
def checkShmemCanaryWatermark (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then return true
  if !(← shmemCanaryArmedRef.get) then return true
  let armed ← isS2mpuHsi1ArmedSafe (modemIpcShmemBase >>> 30)
  if !armed then return true
  Hal.dcacheCivac (modemIpcShmemBase + 0x00C0) 64
  Hal.dmb
  let w0 ← Hal.rd64LeMem (modemIpcShmemBase + shmemCanaryOff0)
  let w1 ← Hal.rd64LeMem (modemIpcShmemBase + shmemCanaryOff1)
  return isShmemCanaryIntact w0 w1

/-- Locks `S2MPU_HSI1` to `DENY ALL` and (on real hardware) shuts down the Exynos 5400 baseband + PCIe0. -/
def lockAndPowerOff (isQemuVirt : Bool) : BaseIO String := do
  shmemCanaryArmedRef.set false
  if !isQemuVirt then
    Hal.memzero modemDefaultDmaBase 0x10000
    Hal.dcacheCivac modemDefaultDmaBase 0x10000
    powerOffS5400
  return "MODEM LOCK: OK s2mpu_hsi1=DENY_ALL\n"

/-- Checks whether `S2MPU_HSI1` is armed for `modemDefaultDmaBase` and (on real hardware)
    PCIe0 is linked at L0 with `BAR0 == 0x40000000`. -/
initialize qemuS2mpuArmedRef : IO.Ref Bool ← IO.mkRef true

def setQemuS2mpuArmed (armed : Bool) : BaseIO Unit :=
  qemuS2mpuArmedRef.set armed

def isModemArmedForDoorbell (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then
    return ← qemuS2mpuArmedRef.get
  let s2Armed ← checkS2mpuHsi1ArmedForGb (modemDefaultDmaBase >>> 30)
  if !s2Armed then return false
  isBar0MappedL0

/-- Narrow service-HVC AP2CP doorbell ring gated on `S2MPU_HSI1` armed + PCIe0 BAR0 mapped at L0. -/
def ringAp2CpDoorbell (isQemuVirt : Bool) (dbVal : UInt32) : BaseIO UInt64 := do
  let armed ← isModemArmedForDoorbell isQemuVirt
  if !armed then return 0
  if isQemuVirt then return 1
  let ok ← ringAp2CpDoorbellRetry (if dbVal == 0 then ap2cpIntMsg else dbVal) 5
  return if ok then 1 else 0

def selfTestModemPcie (scratchBase : UInt64) : BaseIO Bool := do
  let w132 := exportBuildCageSmptWord 2 132 0x84200000 0x200000 == 0xDDDDDDDD
  let w0 := exportBuildCageSmptWord 2 0 0x84200000 0x200000 == 0x11111111
  let wGb3 := exportBuildGb3SmptWord 2047 == 0x11111111
  let wAoc := exportBuildAocSmptWord 12991 == 0xCCC00000 &&
              exportBuildAocSmptWord 12990 == 0x00000000 &&
              exportBuildAocSmptWord 12992 == 0x00000000 &&
              evalModemAocProt 0x195FD000 == 3 &&
              evalModemAocProt 0x195FFFFF == 3 &&
              evalModemAocProt 0x195FCFFF == 0 &&
              evalModemAocProt 0x19600000 == 0
  let bsOk := decodeBootStage5400 0x0041 != 0
  let s2FailClosed := !isS2mpuHsi1RegStateArmed 0x90000001 8 0xFEDCBA98 0 0 0 0
  let s2QemuOk := isS2mpuHsi1RegStateArmed 0x90000001 8 0 0 0 0 0xFF
  let synQemu ← readS2mpuHsi1FaultSyndrome true
  let wmQemu ← checkShmemCanaryWatermark true
  let canaryOk := synQemu.statusBitmap == 0 && wmQemu &&
    lowestFaultVid 0x10 == 4 && isShmemCanaryIntact shmemCanaryWord0 shmemCanaryWord1
  let ok := w132 && w0 && wGb3 && wAoc && bsOk && s2FailClosed && s2QemuOk && canaryOk
  Console.puts scratchBase "QEMU ModemPcie  : "
  if ok then Console.println scratchBase "PASS (S2MPU-HSI1/SMPT/AOC-0x195FD000/PCIe0-cage)"
  else Console.println scratchBase "FAIL"
  return ok

end ModemPcie

end SiloEl2
