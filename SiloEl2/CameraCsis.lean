import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloCameraCsis — Pure Lean 4 Tensor G4 (`komodo`) `pd_ispfe` Power-Up, MIPI D/C-PHY, `CSIS` CSI-2 Receiver & S2MPU v9 DMA Cage

Targets Google Pixel 9 Pro XL (`komodo` / Tensor G4 / `zumapro`) `BLK_ISPFE` (`pd_ispfe@0x15462480`,
`CMU_ISPFE@0x1C000000`, `SYSREG_ISPFE@0x1C020000`, `CSIS0..8@0x1C040000..0x1C0C0000`,
`MIPI DCPHY@0x1C101000..0x1C103CFF`, `S2MPU_S0..S2_ISPFE@0x1C140000/1C180000/1C1C0000`,
and `ISPFE CSIS_CORE@0x1C320000`).

Verified verbatim against AOSP `android-gs-caimito-6.1-android16` & Samsung Exynos CSIS v8.0:
  - `kernel/devices/google/zumapro/dts/zumapro-pm-domains.dtsi` (`pd_ispfe@15462480`, `need_smc = <0x1C010204>`)
  - `kernel/devices/google/zuma/dts/zuma-isp.dtsi` (`sysreg_csis_reset@1C020500`, `mipi_phy_csis0..8`, `isolation = <0x3ebc>`, `lwis_isp_fe@1C000000`)
  - `kernel/devices/google/zuma/dts/zuma-isp-event-info.dtsi` + `include/dt-bindings/lwis/platform/zuma/isp_fe.h`
    (`CSIS_INT0 @ +0x14`, `CSIS_INT1 @ +0x1C`, `FS_INT @ +0x24`, `FE_INT @ +0x2C`, `CSIS_CORE LOCH0 @ 0x1C320424`)
  - `kernel/devices/google/zuma/dts/zuma-s2mpu.dtsi` (`s2mpu_s0/s1/s2_ispfe @ 0x1C140000 / 0x1C180000 / 0x1C1C0000`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/cal-if/zuma/flexpmu_cal_local_zuma.h` (`ispfe_on[]`, `ispfe_off[]`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/cal-if/{pmucal_local.c,pmucal_rae.c}` (`PMU_ALIVE` via `SMC_CMD_PRIV_REG`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/exynos-pd_el3.c` + `include/soc/google/exynos-el3_mon.h` + `exynos-smc.h`
    (`SMC_CMD_PREPARE_PD_ONOFF = 0x82000410`, `EXYNOS_WAKEUP_PD_DOWN = 1`, `RUNTIME_PM_TZPC_GROUP = 2`)
  - `kernel/google-modules/soc/gs/drivers/phy/samsung/phy-exynos-mipi.c` (`__set_phy_cfg_0504_0001_dcphy`, `isolation`)
  - `kernel/google-modules/soc/gs/drivers/soc/google/cal-if/zuma/cmucal-sfr.c` (`CMU_TOP`, `CMU_ISPFE`)

Design invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` / heap allocations in compiled C (`UInt32` / `UInt64` only).
  - Reuses ONLY existing `pixel_main.c` / `pixel_boot.S` externs (`el2_hw_read32`, `el2_hw_write32`,
    `el2_smc4`, `el2_delay_ms`) — zero new C externs and zero `lean.h` changes!
  - **STRICT SError Safety**: NEVER accesses any `0x1Cxxxxxx` register unless `PMU_ALIVE ISPFE_STATUS`
    (`0x15462484`) bit 0 == `1` AND EL3 TZPC restore (`0x1C010204`) succeeded!
  - **Camera DMA Isolation**: `CAM_DMA_BASE = 0x84600000` (4 MiB) is proved strictly disjoint from
    EL2 kernel/Vault (`0x80000000..0x82000000`), Wi-Fi 7 DMA (`0x84000000..0x84200000`),
    5G Modem DMA (`0x84200000..0x84400000`), and OLED FB (`0xFA000000..0xFC000000`)!
-/

namespace SiloEl2

namespace CameraCsis

/-! ## 1. Narrow Hardware Boundary (Zero New C Externs) -/

initialize camCsisQemuRef : IO.Ref Bool ← IO.mkRef false

@[inline] def hwRead32 (addr : UInt64) : BaseIO UInt32 := SiloEl2.Hal.rd32 addr
@[inline] def hwWrite32 (addr : UInt64) (val : UInt32) : BaseIO Unit := SiloEl2.Hal.wr32 addr val
def smcCall4 (fid arg1 arg2 arg3 : UInt64) : BaseIO UInt64 := do
  SiloEl2.Hal.smc4Allowlisted (← camCsisQemuRef.get) fid arg1 arg2 arg3
@[inline] def delayMs (ms : UInt64) : BaseIO Unit := SiloEl2.Hal.delayMs ms

/-! ## 2. Verified Tensor G4 (`zumapro`) `PMU_ALIVE`, `CMU_ISPFE`, `MIPI DCPHY`, `CSIS` & `S2MPU` Map -/

-- Always-on PMU_ALIVE (`0x15460000`) & EL3 Monitor SMCs (`exynos-smc.h`, `exynos-el3_mon.h`)
def pmuIspfeCfg         : UInt64 := 0x15462480 -- pd_ispfe LOCAL_PWR_CFG (bit 0 = 1 ON)
def pmuIspfeStatus      : UInt64 := 0x15462484 -- pd_ispfe STATUS (bit 0 = 1 ON)
def pmuMipiPhyIso       : UInt64 := 0x15463EBC -- isolation = <0x3ebc> (bit 0 = 1 bypass)
def smcCmdPreparePd     : UInt64 := 0x82000410 -- SMC_CMD_PREPARE_PD_ONOFF
def smcCmdPrivReg       : UInt64 := 0x82000504 -- SMC_CMD_PRIV_REG
def privRegOptWrite     : UInt64 := 1
def exynosPdDown        : UInt64 := 0          -- EXYNOS_GET_IN_PD_DOWN
def exynosPdWakeup      : UInt64 := 1          -- EXYNOS_WAKEUP_PD_DOWN
def runtimePmTzpcGroup  : UInt64 := 2          -- RUNTIME_PM_TZPC_GROUP
def ispfeNeedSmc        : UInt64 := 0x1C010204 -- pd_ispfe need_smc TZPC address

-- Always-on CMU_TOP (`0x26040000`, `cmucal-sfr.c`)
def cmuTopIspfeNocMux   : UInt64 := 0x260410BC -- CLK_CON_MUX_MUX_CLKCMU_ISPFE_NOC
def cmuTopIspfeNocDiv   : UInt64 := 0x260418B4 -- CLK_CON_DIV_CLKCMU_ISPFE_NOC
def cmuTopIspfeNocGat   : UInt64 := 0x260420E4 -- CLK_CON_GAT_GATE_CLKCMU_ISPFE_NOC

-- CMU_ISPFE (`0x1C000000`, ONLY access while pd_ispfe ON + TZPC restored! Verified in `cmucal-sfr.c`)
def cmuIspfeBase        : UInt64 := 0x1C000000
def cmuIspfeNocUser     : UInt64 := 0x1C000600 -- PLL_CON0_MUX_CLKCMU_ISPFE_NOC_USER
def cmuIspfeCtrlOpt     : UInt64 := 0x1C000800 -- ISPFE_CMU_ISPFE_CONTROLLER_OPTION (bit 24)
def cmuIspfeDivDcphy    : UInt64 := 0x1C001800 -- CLK_CON_DIV_DIV_CLK_ISPFE_DCPHY
def cmuIspfeDivNocp     : UInt64 := 0x1C001804 -- CLK_CON_DIV_DIV_CLK_ISPFE_NOCP
def cmuIspfeClkMipiApb  : UInt64 := 0x1C002000 -- AD_APB_MIPI_PHY_IPCLKPORT_PCLKM (DCPHY APB bridge!)
def cmuIspfeClkRef      : UInt64 := 0x1C002010 -- ISPFE_IPCLKPORT_CLK_REF
def cmuIspfeClkCsis8    : UInt64 := 0x1C002024 -- CSIS_LINK_ACLK_CSIS8
def cmuIspfePclkCsis0   : UInt64 := 0x1C00202C -- CSIS_LINK_PCLK_CSIS0
def cmuIspfePclkCsis1   : UInt64 := 0x1C002030 -- CSIS_LINK_PCLK_CSIS1
def cmuIspfePclkCsis2   : UInt64 := 0x1C00203C -- CSIS_LINK_PCLK_CSIS2..8 (stride 4: 203C..2054)
def cmuIspfeClkPhySPclk : UInt64 := 0x1C00205C -- MIPI_PHY_LINK_WRAP_IPCLKPORT_CSIS_PHY_S_PCLK
def cmuIspfeClkDcphyRst : UInt64 := 0x1C002070 -- RSTNSYNC_CLK_ISPFE_DCPHY_IPCLKPORT_CLK
def cmuIspfeClkNocdTop  : UInt64 := 0x1C002074 -- RSTNSYNC_CLK_ISPFE_NOCD_IPTOP
def cmuIspfeClkOscRst   : UInt64 := 0x1C002078 -- RSTNSYNC_CLK_ISPFE_OSCCLK
def cmuIspfeClkOscTop   : UInt64 := 0x1C00207C -- RSTNSYNC_CLK_ISPFE_OSCCLK_IPTOP
def cmuIspfeClkNocpSr   : UInt64 := 0x1C002080 -- RSTNSYNC_SR_CLK_ISPFE_NOCP
def cmuIspfeClkIspfe    : UInt64 := 0x1C0020B8 -- ISPFE_IPCLKPORT_CLK_ISPFE
def cmuIspfeClkLhD0     : UInt64 := 0x1C0020BC -- LH_AXI_SI_D0..D3_ISPFE (20BC..20C8)
def cmuIspfeClkCsis0    : UInt64 := 0x1C0020CC -- CSIS_LINK_ACLK_CSIS0..7 (stride 4: 20CC..20E8)
def cmuIspfeClkSysmmu0  : UInt64 := 0x1C00213C -- SYSMMU_S0_ISPFE
def cmuIspfeClkSysmmu00 : UInt64 := 0x1C002140 -- SYSMMU_S0_PMMU0_ISPFE
def cmuIspfeClkSysmmu01 : UInt64 := 0x1C002144 -- SYSMMU_S0_PMMU1_ISPFE
def cmuIspfeClkSysmmu1  : UInt64 := 0x1C002148 -- SYSMMU_S1_PMMU0_ISPFE
def cmuIspfeClkSysmmu2  : UInt64 := 0x1C00214C -- SYSMMU_S2_PMMU0_ISPFE
def cmuIspfeClkSysreg   : UInt64 := 0x1C002150 -- SYSREG_ISPFE_PCLK
def cmuIspfeQchIspfe    : UInt64 := 0x1C00302C -- QCH_CON_ISPFE_QCH_ISPFE
def cmuIspfeQchLhD0     : UInt64 := 0x1C003034 -- QCH_CON_LH_AXI_SI_D0..D3_ISPFE (3034..3040)
def cmuIspfeQchCsis0    : UInt64 := 0x1C003048 -- QCH_CON_MIPI_PHY_LINK_WRAP_QCH_CSIS0
def cmuIspfeQchCsis1    : UInt64 := 0x1C00304C -- QCH_CON_MIPI_PHY_LINK_WRAP_QCH_CSIS1
def cmuIspfeQchCsis2    : UInt64 := 0x1C003058 -- QCH_CON_MIPI_PHY_LINK_WRAP_QCH_CSIS2..8 (3058..3070)
def cmuIspfeQchSysreg   : UInt64 := 0x1C0030CC -- QCH_CON_SYSREG_ISPFE_QCH

-- SYSREG_ISPFE (`0x1C020000`, `zuma-isp.dtsi:15-17`)
def sysregCsisReset     : UInt64 := 0x1C020500 -- bits [8:0] = mipi_phy_csis0..8 reset release

-- CSIS_LINK (`0x1C040000 + ctx * 0x10000`, `ctx = 0..8`, `zuma-isp-event-info.dtsi` + `is-hw-csi-v8_0.h`)
def csisLinkBase0       : UInt64 := 0x1C040000
def csisLinkStride      : UInt64 := 0x00010000
def csisRegVersion      : UInt64 := 0x0000
def csisRegCmnCtrl      : UInt64 := 0x0004 -- [0]=CSI_EN [1]=SW_RST [2]=UPD_SDW_CTRL [9:8]=LANES [15:12]=DESKEW [20]=QCH [21]=PHY_SEL
def csisRegUpdSdw       : UInt64 := 0x000C -- Shadow update trigger
def csisRegIntMsk0      : UInt64 := 0x0010 -- Unmask 0x01FFF1FF (all 25 CSI-2/D-PHY/C-PHY error bits)
def csisRegIntSrc0      : UInt64 := 0x0014 -- ERR_ID..SKEW, DESKEW_OVER, RX_INV_CODE, SOT_HS/SYNC, PHY_TIMING
def csisRegIntMsk1      : UInt64 := 0x0018
def csisRegIntSrc1      : UInt64 := 0x001C -- [0]=LINE_END [1]=FE [2]=FS [3]=LOST_FE [4]=LOST_FS [5]=HRES [6]=VRES
def csisRegFsIntMsk     : UInt64 := 0x0020
def csisRegFsIntSrc     : UInt64 := 0x0024 -- Per-VC Frame Start [31:0]
def csisRegFeIntMsk     : UInt64 := 0x0028
def csisRegFeIntSrc     : UInt64 := 0x002C -- Per-VC Frame End [31:0]
def csisRegIspCfgCh0    : UInt64 := 0x0040 -- [7:2]=DATAFORMAT (0x2B=RAW10) [13:12]=PIX_MODE [20:16]=VC
def csisRegIspResolCh0  : UInt64 := 0x0044 -- [31:16]=VRESOL [15:0]=HRESOL
def csisRegFrmCntCh0    : UInt64 := 0x0500 -- Hardware received frame counter
def csisRegErrLostFs    : UInt64 := 0x0614 -- W1C lost FS per-VC latch
def csisRegErrLostFe    : UInt64 := 0x061C -- W1C lost FE per-VC latch
def csisRegErrVresol    : UInt64 := 0x0624 -- W1C vertical resolution mismatch latch
def csisRegErrHresol    : UInt64 := 0x062C -- W1C horizontal resolution mismatch latch
def csisRegLineEnd      : UInt64 := 0x0634 -- W1C line-end latch
def csisRegDbgIntMsk    : UInt64 := 0x0664 -- DBG_INTR_MSK (`is-hw-csi-v8_0.c:439` = 0x0000FF00)
def csisRegDbgIntSrc    : UInt64 := 0x0668 -- DBG_INTR_SRC (W1C)
def csisRegDbgOptSuite  : UInt64 := 0x0690 -- dbg_option_suite (cleared to 0)
def csisRegPhyStatus    : UInt64 := 0x0700 -- [0]=STOPSTATECLK [1]=ULPSCLK [7:4]=STOPSTATEDAT [11:8]=ULPSDAT
def csisRegPhyCmnCtrl   : UInt64 := 0x0704 -- [0]=ENABLE_CLK [4:1]=ENABLE_DAT[3:0]

-- MIPI DCPHY (`0x1C101000..0x1C103CFF`, `zuma-isp.dtsi:20-130`, Exynos v8.0/v8.1 DCPHY)
def mipiPhyBiasGrp0     : UInt64 := 0x1C101000 -- Group 0 (CSIS0, CSIS1) M_BIAS_CON0..4 + M_PLL_CON5..9
def mipiPhyBiasGrp1     : UInt64 := 0x1C102000 -- Group 1 (CSIS2, CSIS3, CSIS4)
def mipiPhyBiasGrp2     : UInt64 := 0x1C103000 -- Group 2 (CSIS5, CSIS6, CSIS7, CSIS8)
def mipiPhyBiasBase     : UInt64 := 0x1C101000 -- Alias for Group 0 bias base

-- S2MPU_S0/S1/S2_ISPFE (`zuma-s2mpu.dtsi:99-118`, inside `pd_ispfe`!)
def s2mpuIspfeS0Base    : UInt64 := 0x1C140000
def s2mpuIspfeS1Base    : UInt64 := 0x1C180000
def s2mpuIspfeS2Base    : UInt64 := 0x1C1C0000
def s2RegCtrl0          : UInt64 := 0x0000
def s2RegCfgMptw        : UInt64 := 0x0010
def s2RegIntEnSet       : UInt64 := 0x0020
def s2RegV9ProtEnSet    : UInt64 := 0x0050
def s2RegVersion        : UInt64 := 0x0060
def s2RegStatus         : UInt64 := 0x0068
def s2RegV9ErrRespSet   : UInt64 := 0x0070
def s2RegNumContext     : UInt64 := 0x0100
def s2RegCtxCfgVid      : UInt64 := 0x0104
def s2RegAllInv         : UInt64 := 0x1000
def s2RegFaultStatus    : UInt64 := 0x2000

-- ISPFE CSIS_CORE (`0x1C300000 + 0x20000 = 0x1C320000`, `zuma-isp-event-info.dtsi:1238-1671`
-- + live Pixel 9 Pro XL 256-word register dumps of `CSIS_CORE`, `LOCH0`, `LOCH6`)
def ispfeBase                 : UInt64 := 0x1C300000
def csisCoreBase              : UInt64 := 0x1C320000
def csisCoreCmnIntSrc         : UInt64 := 0x1C32008C -- LOCH0..29 aggregate IRQ status
def csisCoreCmnIntEn          : UInt64 := 0x1C320090 -- LOCH0..29 aggregate IRQ enable (reset 0x3FFFFFFF)
def csisCoreCmnIntMsk         : UInt64 := 0x1C320094 -- LOCH0..29 aggregate IRQ mask (reset 0x3FFFFFFF)
def csisCoreLochEn            : UInt64 := 0x1C32009C -- LOCH enable status bitmask
def csisCoreLochEnSet         : UInt64 := 0x1C3200A0 -- W1S LOCH enable
def csisCoreLochEnClr         : UInt64 := 0x1C3200A4 -- W1C LOCH enable
def csisCoreFrameIdClr        : UInt64 := 0x1C3200B0 -- W1C frame ID reset
def csisCoreEbufIntSrc        : UInt64 := 0x1C320110 -- EBUF_FULL IRQ status
def csisCoreEbufIntEn         : UInt64 := 0x1C320118 -- EBUF_FULL IRQ enable (reset 0x1)
def csisCoreEbufIntMsk        : UInt64 := 0x1C32011C -- EBUF_FULL IRQ mask (reset 0x1)
def csisCoreLoch0Base         : UInt64 := 0x1C320400 -- LOCH0..6 base (stride 0x400)
def csisCoreLochStride        : UInt64 := 0x00000400
def csisCoreOffImgLochCtl     : UInt64 := 0x0000     -- img_loch_ctl (enable = 1)
def csisCoreOffAbortSrc       : UInt64 := 0x0004     -- IMG_ABORT_DONE src (+0x0C en, +0x10 mask = 0x7)
def csisCoreOffAbortEn        : UInt64 := 0x000C
def csisCoreOffAbortMsk       : UInt64 := 0x0010
def csisCoreOffWdmaCtxEn      : UInt64 := 0x0018     -- wdma_context_enable
def csisCoreOffWdmaCfgEn      : UInt64 := 0x001C     -- wdma_config_enable (one-shot auto-clear after frame)
def csisCoreOffWdmaCfgMiss    : UInt64 := 0x0020     -- wdma_config_miss (W1C!)
def csisCoreOffProcSrc        : UInt64 := 0x0024     -- IMG_PROC src ([0]=SOF [1]=EOF [2]=EOL [3]=SDW [4]=DMA_DONE [5]=FRAME_DONE)
def csisCoreOffProcEn         : UInt64 := 0x002C
def csisCoreOffProcMsk        : UInt64 := 0x0030
def csisCoreOffErrSrc         : UInt64 := 0x0038     -- IMG_ERR src ([4]=CONFIG_MISS [10]=STREAM_ERR)
def csisCoreOffErrEn          : UInt64 := 0x0040
def csisCoreOffErrMsk         : UInt64 := 0x0044
def csisCoreOffMuteSrc        : UInt64 := 0x004C     -- IMG_MUTE src ([0]=MUTE_EN [1]=UNMUTE_EN)
def csisCoreOffMuteEn         : UInt64 := 0x0054
def csisCoreOffMuteMsk        : UInt64 := 0x0058
-- Verbatim `liblyric_hwl.so` `LOCH0/6` register map (`0x1C320400`/`0x1C321C00`, NEVER write `ebuf_fifo_intf*_ctl_0/1`!):
def csisCoreOffBatchMskSof    : UInt64 := 0x0060
def csisCoreOffBatchMskEof    : UInt64 := 0x0064
def csisCoreOffBatchMskDmaDone : UInt64 := 0x006C
def csisCoreOffBatchMskFrmDone : UInt64 := 0x0070
def csisCoreOffIspResol       : UInt64 := 0x0074     -- (H << 16) | W
def csisCoreOffSyncIntv0      : UInt64 := 0x0078     -- vblank cycles (0x2000)
def csisCoreOffSyncIntv1      : UInt64 := 0x007C     -- hblank cycles (0x180)
def csisCoreOffBatchCtl       : UInt64 := 0x0088     -- 0
def csisCoreOffCtl            : UInt64 := 0x008C     -- 0x06000200 (link 6, RAW10)
def csisCoreOffSqBaseLo       : UInt64 := 0x0110     -- sq_wdma.base_addr lo (`dstPhys + 0x00300000`)
def csisCoreOffSqBaseHi       : UInt64 := 0x0114     -- sq_wdma.base_addr hi
def csisCoreOffBayerEn        : UInt64 := 0x0140     -- bayer_wdma.enable
def csisCoreOffBayerCropEn    : UInt64 := 0x0144
def csisCoreOffBayerCropResol : UInt64 := 0x0148
def csisCoreOffBayerCropOfst  : UInt64 := 0x014C
def csisCoreOffBayerMemFmt    : UInt64 := 0x0150     -- 4 = RAW10 packed, 2 = RAW16 LE
def csisCoreOffBayerStride    : UInt64 := 0x0154     -- 32B-aligned row stride
def csisCoreOffBayerMaxBurst  : UInt64 := 0x0158     -- 1
def csisCoreOffBayerAxiAttr   : UInt64 := 0x015C     -- 0
def csisCoreOffBatchBase0     : UInt64 := 0x01C0     -- 16 × 64-bit `batch.base_addr[0..15]` (`+0x1C0..+0x23C`)
def csisCoreOffHdrBase0       : UInt64 := 0x0240     -- 16 × 64-bit `header_base_addr[0..15]` (`+0x240..+0x2BC`)
def csisCoreOffFbcCtl         : UInt64 := 0x02C0     -- 0
def csisCoreOffHdrStride      : UInt64 := 0x02C4     -- 0x20
def csisCoreOffHdrMaxBurst    : UInt64 := 0x02C8     -- 1
def csisCoreOffHdrAxiAttr     : UInt64 := 0x02CC     -- 0
def csisCoreWdmaBatchEntries  : UInt64 := 16
def csisCoreSqOffset          : UInt64 := 0x00300000 -- 0x84900000
def csisCoreHdrOffset         : UInt64 := 0x00380000 -- 0x84980000
def csisCoreLoch0Proc         : UInt64 := 0x1C320424
def csisCoreLoch0Err          : UInt64 := 0x1C320438
def ispfeRegEnd               : UInt64 := 0x1C395FFC -- End of PDMA WRAP (`0x1C395000 + 0x1000`)

-- MIPI CSI-2 Data Type for RAW10 (`0x2B`)
def csiDtRaw10          : UInt64 := 0x2B

-- Protected Memory Regions & Camera DMA Buffer (`CAM_DMA_BASE = 0x84600000`, 4 MiB)
def siloEl2RamStart     : UInt64 := 0x80000000 -- EL2 kernel + Vault (32 MiB)
def siloEl2RamEnd       : UInt64 := 0x82000000
def wifiDmaStart        : UInt64 := 0x84000000 -- Wi-Fi 7 BCM4390 DMA (2 MiB)
def wifiDmaEnd          : UInt64 := 0x84200000
def modemDmaStart       : UInt64 := 0x84200000 -- 5G Modem Exynos 5400 DMA (2 MiB)
def modemDmaEnd         : UInt64 := 0x84400000
def camDefaultDmaBase   : UInt64 := 0x84600000 -- Camera RAW10 ping-pong DMA window (8 MiB: 0x84600000..0x84E00000)
def camDefaultDmaSize   : UInt64 := 0x00800000
def camBufSlotSize      : UInt64 := 0x00400000 -- 4 MiB per ping-pong slot
def camBuf0Base         : UInt64 := 0x84600000 -- Ping buffer 0 [0x84600000, 0x84A00000)
def camBuf1Base         : UInt64 := 0x84A00000 -- Pong buffer 1 [0x84A00000, 0x84E00000)
def trustyDmaStart      : UInt64 := 0x84E00000 -- Trusty TIPC / TLS13 / Beeper / VoiceCall arena
def trustyDmaEnd        : UInt64 := 0x85000000
def siloOledFbStart     : UInt64 := 0xFA000000 -- OLED splash framebuffer (32 MiB)
def siloOledFbEnd       : UInt64 := 0xFC000000
def camCageAlign2M      : UInt64 := 0x00200000
def camCageMaxSize      : UInt64 := 0x01000000

/-! ## 3. Pure Address Resolvers, `RAW10` Stride Math & S2MPU v9 Camera Cage Model -/

/-- Returns `CSIS_LINK` register base (`0x1C040000 + ctx * 0x10000`) for `ctx ∈ 0..8`. -/
@[inline]
def csisLinkBase (ctx : UInt64) : UInt64 :=
  csisLinkBase0 + ((ctx &&& 0xF) <<< 16)

/-- Returns exact Tensor G4 `mipi_phy_csis<ctx>` MMIO base (`zuma-isp.dtsi:20-130`), or `0` if invalid. -/
def mipiPhyBase (ctx : UInt64) : UInt64 :=
  if ctx == 0 then 0x1C101200
  else if ctx == 1 then 0x1C101700
  else if ctx == 2 then 0x1C102200
  else if ctx == 3 then 0x1C102700
  else if ctx == 4 then 0x1C102C00
  else if ctx == 5 then 0x1C103100
  else if ctx == 6 then 0x1C103600
  else if ctx == 7 then 0x1C103700
  else if ctx == 8 then 0x1C103C00
  else 0

/-- Returns the shared analog BIAS/PLL MMIO base for `mipi_phy_csis<ctx>` (`zuma-isp.dtsi:20-130`):
    Group 0 (`csis0..1`) -> `0x1C101000`, Group 1 (`csis2..4`) -> `0x1C102000`, Group 2 (`csis5..8`) -> `0x1C103000`. -/
def mipiPhyBiasBaseFor (ctx : UInt64) : UInt64 :=
  if ctx <= 1 then mipiPhyBiasGrp0
  else if ctx <= 4 then mipiPhyBiasGrp1
  else if ctx <= 8 then mipiPhyBiasGrp2
  else 0

/-- Returns `CSIS_CORE` `LOCH<ch>` MMIO base (`0x1C320400 + ch * 0x400`, `ch ∈ 0..6`). -/
@[inline]
def csisCoreLochBase (ch : UInt64) : UInt64 :=
  let clamped := if ch <= 6 then ch else 0
  csisCoreLoch0Base + (clamped <<< 10)

/-- Returns `true` iff `ctx` is a full 4-lane D-PHY / 3-trio C-PHY `0x500`-byte PHY node (`0, 1, 2, 3, 5, 7`). -/
@[inline]
def isFull4LanePhy (ctx : UInt64) : Bool :=
  ctx == 0 || ctx == 1 || ctx == 2 || ctx == 3 || ctx == 5 || ctx == 7

/-- Returns `true` iff `ctx` is a `0x100`-byte overlay PHY node flanked by two full 4-lane blocks
    in Group 1 (`csis4` by `csis2/3`) or Group 2 (`csis6` by `csis5/7`, `csis8` by `csis5/7`). -/
@[inline]
def isOverlayComboCsis (ctx : UInt64) : Bool :=
  ctx == 4 || ctx == 6 || ctx == 8

/-- Returns `SYSREG_CSIS_RESET` bitmask for port `ctx` (multi-lane overlay ports reset their
    adjacent Group 1/2 combo DCPHY neighbors coherently). -/
@[inline]
def csisRstMaskForPort (ctx : UInt64) : UInt32 :=
  if ctx == 4 then 0x0000001C -- bits 2,3,4 (Group 1: csis2/3/4)
  else if ctx == 6 then 0x000000E0 -- bits 5,6,7 (Group 2: csis5/6/7)
  else if ctx == 8 then 0x000001A0 -- bits 5,7,8 (Group 2: csis5/7/8)
  else ((1 : UInt64) <<< (ctx &&& 0xF)).toUInt32

/-- Encodes `CSIS_CORE` `LOCH + 0x008C` link routing value using the **actual CSIS link index**
    (`idx <<< 24 | 0x200`), fixing `CSIS7`/`CSIS8` fallback to `LOCH0`! -/
@[inline]
def csisCoreLinkCtl (linkIdx : UInt64) : UInt32 :=
  (((linkIdx &&& 0xF) <<< 24) ||| 0x00000200).toUInt32

/-- Returns `true` iff the port's BIAS group has a dedicated `+0x100` PLL register window.
    Group 0 (`0x1C101000`: `csis0` at `+0x200`) and Group 1 (`0x1C102000`: `csis2` at `+0x200`) have PLL
    at `+0x100`, whereas Group 2 (`0x1C103000`) places `mipi_phy_csis5` directly at `+0x100` (`0x1C103100`)! -/
@[inline]
def mipiPhyGroupHasPll (ctx : UInt64) : Bool :=
  ctx <= 4

/-- Decodes `sensorSel` into target `CSIS_LINK` index (`0..8`, or `0xFF` if invalid):
    - `0` -> `0` (Rear `S5KGNK`), `1` -> `6` (live-verified Front `IMX858` on `CSIS6 @ 0x1C0A0000`),
      `2` -> `1` (live-verified Rear Ultra-Wide `IMX858` on `CSIS1 @ 0x1C050000`)
    - `0x10..0x18` (4L D-PHY), `0x20..0x28` (3T C-PHY), `0x30..0x38` (2L D-PHY),
      `0x40..0x48` (4L D-PHY low-rate), `0x50..0x58` (2L D-PHY low-rate),
      `0x60..0x68` (3T C-PHY low-rate), `0x70..0x78` (4L D-PHY >=1.5 Gbps deskew). -/
def decodeSensorSelPort (sel : UInt64) : UInt64 :=
  if sel == 0 then 0
  else if sel == 1 then 6
  else if sel == 2 then 1
  else
    let mode := sel >>> 4
    let port := sel &&& 0xF
    if mode >= 1 && mode <= 8 && port <= 8 then port else 0xFF

def decodeSensorSelCphy (sel : UInt64) : Bool :=
  let mode := sel >>> 4
  mode == 2 || mode == 6

def decodeSensorSelLanes (sel : UInt64) : UInt64 :=
  let mode := sel >>> 4
  if mode == 2 || mode == 6 then 3
  else if mode == 3 || mode == 5 then 2
  else 4

def decodeSensorSelLowRate (sel : UInt64) : Bool :=
  let mode := sel >>> 4
  mode == 4 || mode == 5 || mode == 6

def decodeSensorSelHighSpeed (sel : UInt64) : Bool :=
  (sel >>> 4) == 7

def decodeSensorSelStallionDphy (sel : UInt64) : Bool :=
  (sel >>> 4) == 8

/-- Lossless bit-exact packer for `silo_cam_csis_diag_port(csisIdx)` matching `cam_ctl.py:decode_csis_diag_port`:
    - `[63:48]` = `INT_SRC0[15:0]` (`ERR_ID..ERR_SKEW`, `ERR_DESKEW_OVER`, `RX_INVALID_CODE_HS[3:0]`)
    - `[47:32]` = `((INT_SRC1[6:0] | (INT_SRC0[24] << 7)) << 8) | INT_SRC0[23:16]`
                  (`[35:32]=ERR_SOT_HS[3:0]`, `[39:36]=ERR_SOT_SYNC_HS[3:0]`, `[46:40]=INT_SRC1[6:0]`, `[47]=PHY_TIMING_ERR`)
    - `[31:16]` = `((FE_INT_SRC & 0xFF) << 8) | (FS_INT_SRC & 0xFF)`
    - `[15:8]`  = `FRM_CNT_CH0 & 0xFF`
    - `[7:0]`   = `PHY_STATUS & 0xFF`. -/
def packCsisDiagPort (int0 int1 fs fe fcnt phySt : UInt32) : UInt64 :=
  let i0   := int0.toUInt64
  let i1   := int1.toUInt64
  let w0   := i0 &&& 0xFFFF
  let sot8 := (i0 >>> 16) &&& 0xFF
  let pte  := ((i0 >>> 24) &&& 1) <<< 7
  let w1   := (((i1 &&& 0x7F) ||| pte) <<< 8) ||| sot8
  let fsfe := ((fe.toUInt64 &&& 0xFF) <<< 8) ||| (fs.toUInt64 &&& 0xFF)
  (w0 <<< 48) ||| (w1 <<< 32) ||| (fsfe <<< 16) ||| ((fcnt.toUInt64 &&& 0xFF) <<< 8) ||| (phySt.toUInt64 &&& 0xFF)

/-- Pure Exynos v8.0/v8.1 C-PHY `SD_TIME_CON0 (+0x30)` builder for `silo_cam_csis_cphy_set_settle`:
    `calMode ∈ {0, 2}` -> `settle_clk_sel = 0` (fast settle clock);
    `calMode ∈ {1, 3}` -> `settle_clk_sel = 1` (low-speed settle clock). -/
@[inline]
def buildCphyTimeCon0 (hsSettle calMode : UInt32) : UInt32 :=
  let m := calMode &&& 0x3
  let clkSel : UInt32 := if m == 1 || m == 3 then 0x00000100 else 0x00000000
  clkSel ||| (hsSettle &&& 0x000000FF)

/-- Pure Exynos v8.0/v8.1 C-PHY `SD_TIME_CON1 (+0x34)` builder per `calMode`:
    `0, 1` -> `0x34` (verbatim `s5e9925`), `2` -> `0x14` (tight), `3` -> `0x74` (wide). -/
@[inline]
def buildCphyTimeCon1 (calMode : UInt32) : UInt32 :=
  let m := calMode &&& 0x3
  if m == 2 then 0x00000014
  else if m == 3 then 0x00000074
  else 0x00000034

/-- Pure Exynos v8.0/v8.1 C-PHY `SD_ANA_CON5 (+0x1C)` builder per `calMode`:
    `0, 2` -> `0x2200` (standard v8.0), `1, 3` -> `0x2100` (`PABLO_V10_0_0` `[10:8]=1`). -/
@[inline]
def buildCphyAnaCon5 (calMode : UInt32) : UInt32 :=
  let m := calMode &&& 0x3
  if m == 1 || m == 3 then 0x00002100 else 0x00002200

/-- Pure Exynos v8.0/v8.1 C-PHY `SD_CRC_CON1 (+0x64)` (Clock Recovery Circuit) builder per `calMode`:
    `2` -> `0x1500` (alternate CDR mode), `0, 1, 3` -> `0x1501` (standard `s5e9925`). -/
@[inline]
def buildCphyCrcCon1 (calMode : UInt32) : UInt32 :=
  if (calMode &&& 0x3) == 2 then 0x00001500 else 0x00001501

/-- Pure `CSIS_CMN_CTRL (+0x04)` builder for C-PHY 3-trio sweep (`calMode = 3` clears `DESKEW_LEVEL` to 0). -/
@[inline]
def buildCphyCmnCtrl (calMode : UInt32) : UInt32 :=
  if (calMode &&& 0x3) == 3 then 0x00200201 else 0x00205E01

/-- Computes the 32-byte-aligned primary `LOCH` `WDMA_CSR_CHECK` upper PA bound (`+0x0154`),
    matching Tensor G4 silicon reset value `0xFFFFFFE0` (low 5 bits masked to 0). -/
@[inline]
def wdmaCsrMaxAddrLo (dstPhys dmaSize : UInt64) : UInt32 :=
  (((dstPhys + dmaSize - 32) &&& 0xFFFFFFE0)).toUInt32

/-- Real-silicon S2MPU v9 armed predicate for `S2MPU_S0/S1/S2_ISPFE`:
    `REG_NS_V9_CTRL_PROT_EN_PER_VID_SET (+0x50)` is Write-1-to-Set (reads `0` on Tensor G4 silicon),
    so also accepts live `CONTEXT_CFG_VALID_VID (+0x104) != 0 && (L1ENTRY_ATTR(0, gb) & 0x9) == 0x9`! -/
def isS2mpuIspfeRegArmed (ctxCfg l1AttrGb s2Prot : UInt32) : Bool :=
  ((ctxCfg != 0) && ((l1AttrGb &&& 0x00000009) == 0x00000009)) || ((s2Prot &&& 0x000000FF) == 0x000000FF)

/-- Division-free, multiplication-free MIPI CSI-2 `RAW10` (`DT = 0x2B`) 16-byte-aligned line stride:
    `ceil(width * 5 / 4)` rounded up to a 16-byte DMA burst boundary! -/
@[inline]
def raw10StrideBytes (width : UInt64) : UInt64 :=
  let packed := ((width + (width <<< 2)) + 3) >>> 2
  (packed + 15) &&& 0xFFFFFFFFFFFFFFF0

/-- 32-byte-aligned MIPI CSI-2 `RAW10` row stride for `LOCH` `bayer_wdma.stride` (`640 -> 800`, `1920 -> 2400`). -/
@[inline]
def raw10Stride32 (width : UInt64) : UInt64 :=
  let packed := ((width + (width <<< 2)) + 3) >>> 2
  (packed + 31) &&& 0xFFFFFFFFFFFFFFE0

/-- Builds `ISP_CONFIG_CH0` value for `vc`, `dataFormat` (`0x2B = RAW10`), and 8PPC (`0x3000`). -/
@[inline]
def buildIspConfigCh0 (vc dataFormat : UInt64) : UInt32 :=
  (((vc &&& 0x1F) <<< 16) ||| (0x00003000 : UInt64) ||| ((dataFormat &&& 0x3F) <<< 2)).toUInt32

/-- Builds `ISP_RESOL_CH0` value: `(height << 16) | width`. -/
@[inline]
def buildIspResolCh0 (width height : UInt64) : UInt32 :=
  (((height &&& 0xFFFF) <<< 16) ||| (width &&& 0xFFFF)).toUInt32

/-- Builds `CSIS_CMN_CTRL` run value:
    - C-PHY (`useCphy = true`): `0x00205E01` for 3-trio (`PHY_SEL=1`, `[15:12]=5`, `[11:10]=3`, `LANE_NUMBER`, `CSI_EN=1`).
    - D-PHY (`useCphy = false`): `DESKEW_LEVEL=2`, `UPDATE_SHADOW_CTRL=0`, `CSI_EN=1`. -/
@[inline]
def buildCsisCmnCtrl (laneNum : UInt64) (useCphy : Bool) : UInt32 :=
  let phySel : UInt64 := if useCphy then ((1 : UInt64) <<< 21) else 0
  let deskew : UInt64 := if useCphy then (((5 : UInt64) <<< 12) ||| ((3 : UInt64) <<< 10)) else ((2 : UInt64) <<< 12)
  let lanes  : UInt64 := (laneNum &&& 0x3) <<< 8
  (phySel ||| deskew ||| lanes ||| 0x00000001).toUInt32 -- CSI_EN (bit 0); UPDATE_SHADOW_CTRL (bit 2) = 0!

/-- Returns `true` iff `addr` is 4-byte aligned and inside `BLK_ISPFE` (`0x1C000000..0x1C395FFC`). -/
@[inline]
def isValidIspfeAddr (addr : UInt64) : Bool :=
  (addr &&& 3) == 0 && addr >= cmuIspfeBase && addr <= ispfeRegEnd

/-- Returns `true` iff `addr` is 4-byte aligned and inside verbatim `zuma-isp.dtsi` writable `BLK_ISPFE`
    sub-blocks (`SYSREG_ISPFE`, `CSIS0..11`/`MIPI DCPHY`, and `ISPFE`/`CSIS_CORE`/`FC`/`LMP`/`PDMA`),
    strictly REFUSING `CMU_ISPFE`/`D_TZPC` (`0x1C000000..0x1C01FFFC`), `S2MPU_S0/S1/S2_ISPFE`
    (`0x1C140000..0x1C1FFFFC`), and the unmapped `0x1C200000..0x1C2FFFFC` gap! -/
def isSafeIspfeWriteAddr (addr : UInt64) : Bool :=
  if (addr &&& 3) != 0 then false
  else
    let inSysreg := addr >= 0x1C020000 && addr <= 0x1C02FFFC
    let inCsis   := addr >= 0x1C040000 && addr <= 0x1C103FFC
    let inIspfe  := addr >= 0x1C300000 && addr <= ispfeRegEnd
    inSysreg || inCsis || inIspfe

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

/-- Validates that a Camera DMA buffer `[dmaBase, dmaBase + dmaSize)` is:
    1. 2 MiB-aligned (`2 MiB .. 16 MiB`), non-wrapping, inside a single writable 1 GiB DRAM slot;
    2. Strictly disjoint from EL2 RAM (`0x80000000..0x82000000`), Wi-Fi DMA (`0x84000000..0x84200000`),
       5G Modem DMA (`0x84200000..0x84400000`), AND OLED FB (`0xFA000000..0xFC000000`)! -/
def isValidCamDmaCage (dmaBase dmaSize : UInt64) : Bool :=
  let alignedBase   := (dmaBase &&& (camCageAlign2M - 1)) == 0
  let alignedSize   := dmaSize >= camCageAlign2M && dmaSize <= camCageMaxSize && (dmaSize &&& (camCageAlign2M - 1)) == 0
  let noWrap        := dmaBase < dmaBase + dmaSize
  let gbStart       := dmaBase >>> 30
  let gbEnd         := (dmaBase + dmaSize - 1) >>> 30
  let sameDramGb    := gbStart == gbEnd && (gbStart == 2 || gbStart == 3 || (gbStart >= 34 && gbStart < 64))
  let disjointEl2    := (dmaBase + dmaSize <= siloEl2RamStart) || (dmaBase >= siloEl2RamEnd)
  let disjointWifi   := (dmaBase + dmaSize <= wifiDmaStart) || (dmaBase >= wifiDmaEnd)
  let disjointModem  := (dmaBase + dmaSize <= modemDmaStart) || (dmaBase >= modemDmaEnd)
  let disjointFb     := (dmaBase + dmaSize <= siloOledFbStart) || (dmaBase >= siloOledFbEnd)
  let disjointTrusty := (dmaBase + dmaSize <= trustyDmaStart) || (dmaBase >= trustyDmaEnd)
  alignedBase && alignedSize && noWrap && sameDramGb && disjointEl2 && disjointWifi && disjointModem && disjointFb && disjointTrusty

/-- Least-privilege S2MPU v9 page permission for `BLK_ISPFE` WDMA:
    `MPT_PROT_RW (3)` ONLY inside `[dmaBase, dmaBase + dmaSize)` when valid; `0` everywhere else! -/
def camDmaPageProt (dmaBase dmaSize pa : UInt64) : UInt64 :=
  if isValidCamDmaCage dmaBase dmaSize && pa >= dmaBase && pa < dmaBase + dmaSize then 3 else 0

/-- Builds one 32-bit 64 KiB-granularity S2MPU v9 SMPT word (`8 × 4-bit nibbles`) for `CAM_DMA_BASE`. -/
def buildCamDmaSmptWord (gb wordIdx dmaBase dmaSize : UInt64) : UInt32 :=
  let pSize : UInt64 := 0x10000
  let w0 : UInt64 := ((gb &&& 0x3F) <<< 30) + (wordIdx <<< 19)
  let w1 : UInt64 := w0 + pSize
  let w2 : UInt64 := w1 + pSize
  let w3 : UInt64 := w2 + pSize
  let w4 : UInt64 := w3 + pSize
  let w5 : UInt64 := w4 + pSize
  let w6 : UInt64 := w5 + pSize
  let w7 : UInt64 := w6 + pSize
  let n0 : UInt64 := ((camDmaPageProt dmaBase dmaSize w0) <<< 2) ||| 1
  let n1 : UInt64 := ((camDmaPageProt dmaBase dmaSize w1) <<< 2) ||| 1
  let n2 : UInt64 := ((camDmaPageProt dmaBase dmaSize w2) <<< 2) ||| 1
  let n3 : UInt64 := ((camDmaPageProt dmaBase dmaSize w3) <<< 2) ||| 1
  let n4 : UInt64 := ((camDmaPageProt dmaBase dmaSize w4) <<< 2) ||| 1
  let n5 : UInt64 := ((camDmaPageProt dmaBase dmaSize w5) <<< 2) ||| 1
  let n6 : UInt64 := ((camDmaPageProt dmaBase dmaSize w6) <<< 2) ||| 1
  let n7 : UInt64 := ((camDmaPageProt dmaBase dmaSize w7) <<< 2) ||| 1
  (n0 ||| (n1 <<< 4) ||| (n2 <<< 8) ||| (n3 <<< 12) |||
   (n4 <<< 16) ||| (n5 <<< 20) ||| (n6 <<< 24) ||| (n7 <<< 28)).toUInt32

def evalCamDmaProt (dmaBase dmaSize pa : UInt64) : UInt64 :=
  if !isValidCamDmaCage dmaBase dmaSize then 0
  else
    let gb := pa >>> 30
    if gb != (dmaBase >>> 30) then 0
    else
      let offInGb := pa &&& 0x3FFFFFFF
      let wordIdx := offInGb >>> 19
      let elemIdx := (offInGb >>> 16) &&& 7
      let word    := (buildCamDmaSmptWord gb wordIdx dmaBase dmaSize).toUInt64
      ((word >>> (elemIdx <<< 2)) >>> 2) &&& 3

/-! ## 4. Kernel-Checked Universal & `decide` Proofs -/

/-- Universal theorem: Camera WDMA is NEVER granted access to EL2 kernel/Vault RAM `[0x80000000, 0x82000000)`! -/
theorem cam_dma_cage_never_exposes_el2_ram
    (dmaBase dmaSize pa : UInt64)
    (h1 : siloEl2RamStart ≤ pa) (h2 : pa < siloEl2RamEnd) :
    camDmaPageProt dmaBase dmaSize pa = 0 := by
  unfold camDmaPageProt
  by_cases hv : isValidCamDmaCage dmaBase dmaSize = true
  · simp only [hv, Bool.true_and]
    unfold isValidCamDmaCage at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    have hdisj := hv.1.1.1.1.2
    rcases hdisj with hle | hge
    · have hnot : ¬ (pa < dmaBase + dmaSize) := fun hlt =>
        Nat.not_lt.mpr (Nat.le_trans hle h1) hlt
      simp [hnot]
    · have hnot : ¬ (dmaBase ≤ pa) := fun hle2 =>
        Nat.not_lt.mpr (Nat.le_trans hge hle2) h2
      simp [ge_iff_le, hnot]
  · simp [hv]

theorem ispfe_pmu_csis_dphy_offsets_verified :
    (pmuIspfeCfg &&& 3) = 0 ∧ pmuIspfeStatus = 0x15462484 ∧ pmuMipiPhyIso = 0x15463EBC ∧
    smcCmdPreparePd = 0x82000410 ∧ ispfeNeedSmc = 0x1C010204 ∧
    sysregCsisReset = 0x1C020500 ∧
    csisLinkBase 0 = 0x1C040000 ∧ (csisLinkBase 0 + csisRegIntSrc0) = 0x1C040014 ∧
    (csisLinkBase 0 + csisRegIntSrc1) = 0x1C04001C ∧ (csisLinkBase 0 + csisRegFsIntSrc) = 0x1C040024 ∧
    (csisLinkBase 0 + csisRegFeIntSrc) = 0x1C04002C ∧ (csisLinkBase 0 + csisRegPhyStatus) = 0x1C040700 ∧
    csisLinkBase 1 = 0x1C050000 ∧ csisLinkBase 7 = 0x1C0B0000 ∧
    mipiPhyBase 0 = 0x1C101200 ∧ mipiPhyBase 1 = 0x1C101700 ∧ mipiPhyBase 2 = 0x1C102200 ∧
    mipiPhyBase 3 = 0x1C102700 ∧ mipiPhyBase 5 = 0x1C103100 ∧ mipiPhyBase 7 = 0x1C103700 ∧
    isValidIspfeAddr 0x1C040000 = true ∧ isValidIspfeAddr 0x1C320424 = true ∧
    isValidIspfeAddr 0x15462484 = false := by
  decide

theorem cam_dma_84600000_disjoint_and_smpt_exact :
    -- 0x84600000 (8 MiB ping-pong window) is valid and strictly disjoint from EL2, Wi-Fi, Modem, Trusty, and OLED FB!
    isValidCamDmaCage camDefaultDmaBase camDefaultDmaSize = true ∧
    isValidCamDmaCage camBuf0Base camBufSlotSize = true ∧
    isValidCamDmaCage camBuf1Base camBufSlotSize = true ∧
    isValidCamDmaCage siloEl2RamStart 0x00200000 = false ∧
    isValidCamDmaCage wifiDmaStart 0x00200000 = false ∧
    isValidCamDmaCage modemDmaStart 0x00200000 = false ∧
    isValidCamDmaCage trustyDmaStart 0x00200000 = false ∧
    isValidCamDmaCage 0xFAC00000 0x00200000 = false ∧
    -- Two-level hardware S2MPU v9 walk proves ONLY [0x84600000, 0x84E00000) gets RW (3)
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x80080000 = 0 ∧ -- EL2 kernel
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84000000 = 0 ∧ -- Wi-Fi DMA
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84200000 = 0 ∧ -- Modem DMA
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x845F0000 = 0 ∧ -- page before cam DMA
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84600000 = 3 ∧ -- Cam buf0 start: RW
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x849FFFFF = 3 ∧ -- Cam buf0 end: RW
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84A00000 = 3 ∧ -- Cam buf1 start: RW
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84DFFFFF = 3 ∧ -- Cam buf1 end: RW
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84E00000 = 0 ∧ -- Trusty SHM: NO_ACCESS
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0xFAC00000 = 0 ∧ -- OLED FB
    -- Exact 64K SMPT words for 0x84600000..0x84E00000 (GB 2, offset 0x04600000 -> words 140..155)
    buildCamDmaSmptWord 2 139 camDefaultDmaBase camDefaultDmaSize = 0x11111111 ∧
    buildCamDmaSmptWord 2 140 camDefaultDmaBase camDefaultDmaSize = 0xDDDDDDDD ∧
    buildCamDmaSmptWord 2 155 camDefaultDmaBase camDefaultDmaSize = 0xDDDDDDDD ∧
    buildCamDmaSmptWord 2 156 camDefaultDmaBase camDefaultDmaSize = 0x11111111 := by
  decide

theorem raw10_stride_and_csis_register_encoding_exact :
    -- Exact MIPI CSI-2 RAW10 16-byte & 32-byte-aligned line strides (division-free!)
    raw10StrideBytes 640  = 800  ∧ -- 640 * 10 / 8 = 800 B (375 KiB @ 640x480)
    raw10StrideBytes 1280 = 1600 ∧ -- 1280 * 10 / 8 = 1600 B
    raw10StrideBytes 1920 = 2400 ∧ -- 1920 * 10 / 8 = 2400 B
    raw10StrideBytes 4080 = 5104 ∧ -- 4080 * 10 / 8 = 5100 -> 16B aligned = 5104 B
    raw10Stride32 640     = 800  ∧
    raw10Stride32 1920    = 2400 ∧
    -- Exact CSIS register encodings (8PPC RAW10 = 0x30AC, C-PHY = 0x00205E01)
    buildIspConfigCh0 0 csiDtRaw10 = 0x000030AC ∧
    buildIspResolCh0 640 480 = 0x01E00280 ∧
    buildIspResolCh0 1920 1080 = 0x04380780 ∧
    buildCsisCmnCtrl 3 false = 0x00002301 ∧ -- 4-lane D-PHY, DESKEW=2, UPDATE_SHADOW_CTRL=0, CSI_EN=1
    buildCsisCmnCtrl 2 true  = 0x00205E01 := by -- 3-trio C-PHY, PHY_SEL=1, [15:12]=5, [11:10]=3, CSI_EN=1
  decide

theorem csis_v8_dcphy_and_wdma_loch_verified :
    -- Per-group DCPHY BIAS/PLL bases cover all 9 ports (`zuma-isp.dtsi:20-130`)
    mipiPhyBiasBaseFor 0 = 0x1C101000 ∧ mipiPhyBiasBaseFor 1 = 0x1C101000 ∧
    mipiPhyBiasBaseFor 2 = 0x1C102000 ∧ mipiPhyBiasBaseFor 3 = 0x1C102000 ∧
    mipiPhyBiasBaseFor 4 = 0x1C102000 ∧ mipiPhyBiasBaseFor 5 = 0x1C103000 ∧
    mipiPhyBiasBaseFor 7 = 0x1C103000 ∧ mipiPhyBiasBaseFor 8 = 0x1C103000 ∧
    -- Exact `ISPFE CSIS_CORE` `LOCH0..6` WDMA IRQ bases (`zuma-isp-event-info.dtsi:1238-1671`)
    csisCoreLochBase 0 = 0x1C320400 ∧
    (csisCoreLochBase 0 + csisCoreOffProcSrc) = 0x1C320424 ∧
    (csisCoreLochBase 0 + csisCoreOffErrSrc)  = 0x1C320438 ∧
    csisCoreLochBase 1 = 0x1C320800 ∧
    (csisCoreLochBase 1 + csisCoreOffProcSrc) = 0x1C320824 ∧
    (csisCoreLochBase 6 + csisCoreOffProcSrc) = 0x1C321C24 ∧
    csisCoreCmnIntSrc = 0x1C32008C ∧ csisCoreEbufIntSrc = 0x1C320110 ∧
    csisCoreLochEn = 0x1C32009C ∧ csisCoreLochEnSet = 0x1C3200A0 ∧
    csisCoreLochEnClr = 0x1C3200A4 ∧ csisCoreFrameIdClr = 0x1C3200B0 ∧
    isValidIspfeAddr (csisCoreLochBase 6 + csisCoreOffErrSrc) = true ∧
    -- Live-verified `LOCH6` (`0x1C321C00`) `sq_wdma` / `bayer_wdma` / `batch` / `header` bases
    (csisCoreLochBase 6 + csisCoreOffWdmaCfgMiss) = 0x1C321C20 ∧
    (csisCoreLochBase 6 + csisCoreOffSqBaseLo)    = 0x1C321D10 ∧
    (csisCoreLochBase 6 + csisCoreOffBayerMemFmt) = 0x1C321D50 ∧
    (csisCoreLochBase 6 + csisCoreOffBayerStride) = 0x1C321D54 ∧
    (csisCoreLochBase 6 + csisCoreOffBatchBase0)  = 0x1C321DC0 ∧
    (csisCoreLochBase 6 + csisCoreOffHdrBase0)    = 0x1C321E40 ∧
    (csisCoreLochBase 6 + csisCoreOffHdrStride)   = 0x1C321EC4 ∧
    isSafeIspfeWriteAddr (csisCoreLochBase 6 + csisCoreOffBayerMemFmt) = true ∧
    isSafeIspfeWriteAddr (csisCoreLochBase 6 + csisCoreOffHdrBase0 + 124) = true ∧
    wdmaCsrMaxAddrLo camDefaultDmaBase camDefaultDmaSize = 0x84DFFFE0 ∧
    isS2mpuIspfeRegArmed 0xFEDCBA98 0x00000009 0 = true ∧
    isS2mpuIspfeRegArmed 0 0 0xFF = true ∧
    isS2mpuIspfeRegArmed 0 0 0 = false := by
  decide

theorem cmu_ispfe_mipi_clocks_and_all9_ports_verified :
    -- Exact CMU_ISPFE MIPI PHY / DCPHY / CSIS0..8 PCLK + QCH offsets (`cmucal-sfr.c`)
    cmuIspfeClkMipiApb = 0x1C002000 ∧ cmuIspfeClkPhySPclk = 0x1C00205C ∧
    cmuIspfeClkDcphyRst = 0x1C002070 ∧
    cmuIspfePclkCsis0 = 0x1C00202C ∧ cmuIspfePclkCsis1 = 0x1C002030 ∧
    cmuIspfePclkCsis2 = 0x1C00203C ∧ (cmuIspfePclkCsis2 + 0x18) = 0x1C002054 ∧
    cmuIspfeQchCsis0 = 0x1C003048 ∧ cmuIspfeQchCsis1 = 0x1C00304C ∧
    cmuIspfeQchCsis2 = 0x1C003058 ∧ (cmuIspfeQchCsis2 + 0x18) = 0x1C003070 ∧
    -- Exact 9-port `mipi_phy_csis0..8` bases + 4-lane vs 1-lane (0x100-byte) classification
    mipiPhyBase 4 = 0x1C102C00 ∧ isFull4LanePhy 4 = false ∧
    mipiPhyBase 6 = 0x1C103600 ∧ isFull4LanePhy 6 = false ∧
    mipiPhyBase 8 = 0x1C103C00 ∧ isFull4LanePhy 8 = false ∧
    csisLinkBase 4 = 0x1C080000 ∧ csisLinkBase 6 = 0x1C0A0000 ∧ csisLinkBase 8 = 0x1C0C0000 ∧
    isValidIspfeAddr (csisLinkBase 8 + csisRegPhyCmnCtrl) = true := by
  decide

theorem csis6_full_lane_diag_and_group2_bounds_verified :
    -- Front `IMX858` (`sensorSel = 1`) -> `CSIS6`, Rear UW `IMX858` (`sensorSel = 2`) -> `CSIS1`
    decodeSensorSelPort 0 = 0 ∧ decodeSensorSelPort 1 = 6 ∧ decodeSensorSelPort 2 = 1 ∧
    decodeSensorSelPort 0x16 = 6 ∧ decodeSensorSelLanes 0x16 = 4 ∧ decodeSensorSelCphy 0x16 = false ∧
    decodeSensorSelPort 0x26 = 6 ∧ decodeSensorSelLanes 0x26 = 3 ∧ decodeSensorSelCphy 0x26 = true ∧
    decodeSensorSelPort 0x36 = 6 ∧ decodeSensorSelLanes 0x36 = 2 ∧ decodeSensorSelCphy 0x36 = false ∧
    decodeSensorSelPort 0x46 = 6 ∧ decodeSensorSelLanes 0x46 = 4 ∧ decodeSensorSelLowRate 0x46 = true ∧
    decodeSensorSelPort 0x56 = 6 ∧ decodeSensorSelLanes 0x56 = 2 ∧ decodeSensorSelLowRate 0x56 = true ∧
    decodeSensorSelPort 0x66 = 6 ∧ decodeSensorSelCphy 0x66 = true ∧ decodeSensorSelLowRate 0x66 = true ∧
    decodeSensorSelPort 0x76 = 6 ∧ decodeSensorSelHighSpeed 0x76 = true ∧
    decodeSensorSelPort 0x86 = 6 ∧ decodeSensorSelPort 0x81 = 1 ∧ decodeSensorSelStallionDphy 0x86 = true ∧
    decodeSensorSelPort 0x19 = 0xFF ∧
    -- Group 2 BIAS (`0x1C103000`) has NO `+0x100` PLL (protects `mipi_phy_csis5 @ 0x1C103100`!)
    mipiPhyGroupHasPll 0 = true ∧ mipiPhyGroupHasPll 4 = true ∧
    mipiPhyGroupHasPll 5 = false ∧ mipiPhyGroupHasPll 6 = false ∧ mipiPhyGroupHasPll 7 = false ∧
    -- Exact 2-lane / 4-lane D-PHY & 3-trio C-PHY `CSIS_CMN_CTRL` encodings (`UPDATE_SHADOW_CTRL = 0`!)
    buildCsisCmnCtrl 1 false = 0x00002101 ∧
    buildCsisCmnCtrl 3 false = 0x00002301 ∧
    buildCsisCmnCtrl 2 true  = 0x00205E01 ∧
    -- Bit-exact `packCsisDiagPort` matching `cam_ctl.py:decode_csis_diag_port`
    packCsisDiagPort 0x01340006 0x00000006 0x00000001 0x00000001 0x00000007 0x00000072 = 0x0006863401010772 := by
  decide

theorem csis6_cphy_settle_sweep_profiles_verified :
    -- All 4 verbatim Exynos v8.1 C-PHY `calMode` profiles (0..3) and `hsSettle` bounds
    buildCphyTimeCon0 0x0C 0 = 0x0000000C ∧ buildCphyTimeCon1 0 = 0x00000034 ∧
    buildCphyAnaCon5 0 = 0x00002200 ∧ buildCphyCrcCon1 0 = 0x00001501 ∧ buildCphyCmnCtrl 0 = 0x00205E01 ∧
    buildCphyTimeCon0 0x18 1 = 0x00000118 ∧ buildCphyTimeCon1 1 = 0x00000034 ∧
    buildCphyAnaCon5 1 = 0x00002100 ∧ buildCphyCrcCon1 1 = 0x00001501 ∧ buildCphyCmnCtrl 1 = 0x00205E01 ∧
    buildCphyTimeCon0 0x08 2 = 0x00000008 ∧ buildCphyTimeCon1 2 = 0x00000014 ∧
    buildCphyAnaCon5 2 = 0x00002200 ∧ buildCphyCrcCon1 2 = 0x00001500 ∧ buildCphyCmnCtrl 2 = 0x00205E01 ∧
    buildCphyTimeCon0 0x48 3 = 0x00000148 ∧ buildCphyTimeCon1 3 = 0x00000074 ∧
    buildCphyAnaCon5 3 = 0x00002100 ∧ buildCphyCrcCon1 3 = 0x00001501 ∧ buildCphyCmnCtrl 3 = 0x00200201 := by
  decide

theorem ispfe_write_guard_and_wdma_subblocks_verified :
    -- Critical CMU, D_TZPC, S2MPU_S0/S1/S2, unmapped 0x1C200000 gap, and unaligned addrs REFUSED!
    isSafeIspfeWriteAddr 0x1C002000 = false ∧
    isSafeIspfeWriteAddr 0x1C010204 = false ∧
    isSafeIspfeWriteAddr 0x1C140000 = false ∧
    isSafeIspfeWriteAddr 0x1C180000 = false ∧
    isSafeIspfeWriteAddr 0x1C1C0000 = false ∧
    isSafeIspfeWriteAddr 0x1C200000 = false ∧
    isSafeIspfeWriteAddr 0x1C320001 = false ∧
    -- Verbatim `zuma-isp.dtsi` writable blocks (`SYSREG`, `CSIS6`, `ISPFE`, `LOCH0/6`, `PDMA`) ALLOWED!
    isSafeIspfeWriteAddr 0x1C020500 = true ∧
    isSafeIspfeWriteAddr 0x1C0A0004 = true ∧
    isSafeIspfeWriteAddr 0x1C300000 = true ∧
    isSafeIspfeWriteAddr 0x1C320400 = true ∧
    isSafeIspfeWriteAddr 0x1C321C00 = true ∧
    isSafeIspfeWriteAddr 0x1C395580 = true := by
  decide

theorem csis_overlay_ports_and_link_ctl_verified :
    -- All 3 overlay `0x100`-byte combo ports (`4, 6, 8`) reset their exact neighbor blocks
    isOverlayComboCsis 4 = true ∧ isOverlayComboCsis 6 = true ∧ isOverlayComboCsis 8 = true ∧
    isOverlayComboCsis 0 = false ∧ isOverlayComboCsis 5 = false ∧
    csisRstMaskForPort 0 = 0x00000001 ∧
    csisRstMaskForPort 4 = 0x0000001C ∧
    csisRstMaskForPort 6 = 0x000000E0 ∧
    csisRstMaskForPort 8 = 0x000001A0 ∧
    -- `CSIS_CORE` `LOCH + 0x008C` routes actual CSIS link ID (fixing `CSIS7`/`CSIS8` on `LOCH0`!)
    csisCoreLinkCtl 0 = 0x00000200 ∧
    csisCoreLinkCtl 6 = 0x06000200 ∧
    csisCoreLinkCtl 7 = 0x07000200 ∧
    csisCoreLinkCtl 8 = 0x08000200 := by
  decide

/-! ## 5. Low-Level Helpers (`PMU_ALIVE` SMC, `CMU_ISPFE`, `S2MPU_ISPFE`, `MIPI DCPHY`) -/

private def pmuPrivWrite (addr : UInt64) (val : UInt32) : BaseIO Unit := do
  let rc ← smcCall4 smcCmdPrivReg addr privRegOptWrite val.toUInt64
  if rc != 0 then
    hwWrite32 addr val

private def isIspfePoweredOn : BaseIO Bool := do
  let st ← hwRead32 pmuIspfeStatus
  return (st &&& 0x1) != 0

private partial def pollIspfeStatus (wantOn : Bool) (fuel : UInt32) : BaseIO Bool := do
  let st ← hwRead32 pmuIspfeStatus
  let isOn := (st &&& 0x1) != 0
  if isOn == wantOn then return true
  if fuel == 0 then return false
  pollIspfeStatus wantOn (fuel - 1)

private def cmuUngate (addr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 addr
  hwWrite32 addr ((v &&& 0xEFFFFFFF) ||| 0x00200000)

private def cmuQchForceReq (addr : UInt64) : BaseIO Unit := do
  let v ← hwRead32 addr
  -- Clear QCH ENABLE (bit 0) and set CLOCK_REQ (bit 1) | IGNORE_FORCE_PM_EN (bit 2) = 0x6 (`VCLK_QCH_DIS`)
  hwWrite32 addr ((v &&& 0xFFFFFFF8) ||| 0x00000006)

private partial def s2PollIdle (base : UInt64) (fuel : UInt32) : BaseIO Bool := do
  if fuel == 0 then return false
  let st ← hwRead32 (base + s2RegStatus)
  if (st &&& 0x3) == 0 then return true
  else s2PollIdle base (fuel - 1)

private partial def s2WriteGbsForVid (base vid gb allowGb smptPa : UInt64) (allowL2 : Bool) : BaseIO Unit := do
  if gb >= 64 then return ()
  if s2IsWritableGb gb then
    if allowL2 && gb == allowGb then
      hwWrite32 (base + s2RegL1L2Addr vid gb) ((smptPa >>> 4).toUInt32)
      hwWrite32 (base + s2RegL1Attr vid gb) 0x00000009 -- L2TABLE_EN | GRAN_64K
    else
      hwWrite32 (base + s2RegL1Attr vid gb) 0x00000000 -- 1G NO_ACCESS
  let nextGb := if gb + 1 == 4 then 34 else gb + 1
  s2WriteGbsForVid base vid nextGb allowGb smptPa allowL2

private partial def s2WriteAllVids (base vid allowGb smptPa : UInt64) (allowL2 : Bool) : BaseIO Unit := do
  if vid >= 8 then return ()
  s2WriteGbsForVid base vid 0 allowGb smptPa allowL2
  s2WriteAllVids base (vid + 1) allowGb smptPa allowL2

private def s2ProgramOne (base allowGb smptPa : UInt64) (allowL2 : Bool) : BaseIO UInt64 := do
  let ver ← hwRead32 (base + s2RegVersion)
  if (ver &&& 0xFFFF0000) != 0x90000000 then return 1
  let nctx ← hwRead32 (base + s2RegNumContext)
  let cfg := s2BuildContextCfg nctx
  if cfg == 0 then return 2
  hwWrite32 (base + s2RegCtxCfgVid) cfg
  s2WriteAllVids base 0 allowGb smptPa allowL2
  hwWrite32 (base + s2RegAllInv) 1
  let ok ← s2PollIdle base 100000
  if !ok then return 3
  hwWrite32 (base + s2RegV9ErrRespSet) 0xFF
  hwWrite32 (base + s2RegIntEnSet) 0xFF
  hwWrite32 (base + s2RegCtrl0) 0
  hwWrite32 (base + s2RegV9ProtEnSet) 0xFF
  hwWrite32 (base + s2RegCfgMptw) 0
  return 0

/-- Programs shared Exynos v8.0/v8.1 DCPHY BIAS (+ PLL for Groups 0 & 1 ONLY!).
    CRITICAL: Group 2 (`0x1C103000`) places `mipi_phy_csis5` directly at `+0x100` (`0x1C103100`),
    so `hasPll = false` skips `+0x114..+0x124` and NEVER clobbers `mipi_phy_csis5`'s clock lane! -/
private def initMipiDcphyBiasV8 (biasBase : UInt64) (hasPll useCphy : Bool) : BaseIO Unit := do
  hwWrite32 (biasBase + 0x0000) 0x00000010 -- M_BIAS_CON0
  hwWrite32 (biasBase + 0x0004) 0x00000110 -- M_BIAS_CON1
  hwWrite32 (biasBase + 0x0008) 0x00003223 -- M_BIAS_CON2
  hwWrite32 (biasBase + 0x0010) (if useCphy then 0x00000240 else 0x00000200) -- M_BIAS_CON4
  if hasPll then
    hwWrite32 (biasBase + 0x0114) 0x00000500 -- M_PLL_CON5
    hwWrite32 (biasBase + 0x0118) (if useCphy then 0x00000010 else 0x00000000) -- M_PLL_CON6
    hwWrite32 (biasBase + 0x011C) 0x00003D40 -- M_PLL_CON7
    hwWrite32 (biasBase + 0x0120) 0x00001E00 -- M_PLL_CON8
    hwWrite32 (biasBase + 0x0124) 0x00001300 -- M_PLL_CON9

/-- Exact Exynos CSIS v8.0/v8.1 (`0x08010000`) D-PHY data lane init (`__set_phy_cfg_0800_0000_dphy` +
    `phy-exynos-mipi.c:243-287`): disables `skew_cal_en` and uses `settle_clk_sel = 1, skew_delay_sel = 0`
    below `1.5 Gbps/lane` (`IMX858` 737 Mbps & 393 Mbps modes!) so RX never stalls awaiting deskew sync! -/
private def initMipiDcphyDphyLaneClkV8 (phyBase laneOff : UInt64) (isCombo highSpeed : Bool)
    (hsSettle settleClkSel : UInt32) : BaseIO Unit := do
  let b := phyBase + laneOff
  let ana2 : UInt32 := if highSpeed then 0x00000202 else 0x00000002 -- skew_delay_sel = 2 (>=2G) or 0 (<1.5G)
  let clkBit : UInt32 := if (settleClkSel &&& 1) != 0 then 0x00000100 else 0x00000000
  let time0 : UInt32 := clkBit ||| (hsSettle &&& 0xFF)
  let deskew0 : UInt32 := if highSpeed then 0x00000001 else 0x00000000 -- skew_cal_en ONLY >= 1.5 Gbps/lane!
  hwWrite32 (b + 0x0004) 0x00003D40 -- SD_GNR_CON1
  hwWrite32 (b + 0x0008) 0x00000004 -- SD_ANA_CON0
  hwWrite32 (b + 0x000C) 0x0000A0F0 -- SD_ANA_CON1
  hwWrite32 (b + 0x0010) ana2       -- SD_ANA_CON2
  hwWrite32 (b + 0x0014) 0x00008600 -- SD_ANA_CON3 (bit 15 required on v8.x!)
  hwWrite32 (b + 0x0018) (if isCombo then 0x00004000 else 0x00002000) -- SD_ANA_CON4
  hwWrite32 (b + 0x0030) time0      -- SD_TIME_CON0 (settle_clk_sel | hs_settle)
  hwWrite32 (b + 0x0034) 0x00000003 -- SD_TIME_CON1
  hwWrite32 (b + 0x0040) deskew0    -- SD_DESKEW_CON0
  hwWrite32 (b + 0x0050) 0x0000081A -- SD_DESKEW_CON4
  hwWrite32 (b + 0x0000) 0x00000001 -- SD_GNR_CON0 = enable (must be LAST)

private def initMipiDcphyDphyLaneV8 (phyBase laneOff : UInt64) (isCombo highSpeed : Bool) (hsSettle : UInt32) : BaseIO Unit :=
  initMipiDcphyDphyLaneClkV8 phyBase laneOff isCombo highSpeed hsSettle (if highSpeed then 0 else 1)

/-- Exact Exynos CSIS v8.0/v8.1 (`0x08010000`) C-PHY trio lane init (`__set_phy_cfg_0800_0000_cphy`)
    parameterized by `(hsSettle, calMode)` so both `camCsisInit` and `silo_cam_csis_cphy_set_settle`
    share one exact verbatim hardware sequence! -/
private def initMipiDcphyCphyLaneCalV8 (phyBase laneOff : UInt64) (hsSettle calMode : UInt32) : BaseIO Unit := do
  let b := phyBase + laneOff
  let m := calMode &&& 0x3
  hwWrite32 (b + 0x0004) 0x00003D40                         -- SD_GNR_CON1
  hwWrite32 (b + 0x0008) 0x00000031                         -- SD_ANA_CON0
  hwWrite32 (b + 0x000C) 0x0000B349                         -- SD_ANA_CON1
  hwWrite32 (b + 0x0010) 0x00000005                         -- SD_ANA_CON2
  hwWrite32 (b + 0x0014) 0x00008600                         -- SD_ANA_CON3
  hwWrite32 (b + 0x0018) 0x00004040                         -- SD_ANA_CON4
  hwWrite32 (b + 0x001C) (buildCphyAnaCon5 m)               -- SD_ANA_CON5 (`0x2200` std / `0x2100` PABLO_V10)
  hwWrite32 (b + 0x0020) 0x00000E08                         -- SD_ANA_CON6
  hwWrite32 (b + 0x0024) 0x00000040                         -- SD_ANA_CON7
  hwWrite32 (b + 0x0030) (buildCphyTimeCon0 hsSettle m)     -- SD_TIME_CON0 (`settle_clk_sel | hs_settle`)
  hwWrite32 (b + 0x0034) (buildCphyTimeCon1 m)              -- SD_TIME_CON1 (`0x34` / `0x14` / `0x74`)
  if m == 2 then
    hwWrite32 (b + 0x0040) 0x00000001                       -- SD_DESKEW_CON0 (alt cal/deskew)
    hwWrite32 (b + 0x0050) 0x0000081A                       -- SD_DESKEW_CON4
  else
    hwWrite32 (b + 0x0040) 0x00000000                       -- SD_DESKEW_CON0 (standard C-PHY v1.2)
  hwWrite32 (b + 0x005C) 0x00001000                         -- SD_CRC_DLY_CON0
  hwWrite32 (b + 0x0064) (buildCphyCrcCon1 m)               -- SD_CRC_CON1 (`0x1501` std / `0x1500` alt CDR)
  hwWrite32 (b + 0x0068) 0x00000023                         -- SD_CRC_CON2
  hwWrite32 (b + 0x009C) 0x00000080                         -- SD_CRC_DLY_CON3
  hwWrite32 (b + 0x0000) 0x00000001                         -- SD_GNR_CON0 = enable (must be LAST)

/-- Convenience wrapper for `camCsisInit` (`lowRate = false -> calMode 0`, `lowRate = true -> calMode 1`). -/
private def initMipiDcphyCphyLaneV8 (phyBase laneOff : UInt64) (lowRate : Bool) (hsSettle : UInt32) : BaseIO Unit :=
  initMipiDcphyCphyLaneCalV8 phyBase laneOff hsSettle (if lowRate then 1 else 0)

/-- Programs one full `0x500`-byte DCPHY block in 3-trio C-PHY mode with explicit `(hsSettle, calMode)`,
    disabling D-PHY-only `SC (+0x000)` and `SD3 (+0x400)` first! -/
private def initFullCphyBlockCalV8 (phyBase : UInt64) (hsSettle calMode : UInt32) : BaseIO Unit := do
  hwWrite32 (phyBase + 0x0000) 0x00000000 -- SC off
  hwWrite32 (phyBase + 0x0100) 0x00000000 -- SD0 off
  hwWrite32 (phyBase + 0x0200) 0x00000000 -- SD1 off
  hwWrite32 (phyBase + 0x0300) 0x00000000 -- SD2 off
  hwWrite32 (phyBase + 0x0400) 0x00000000 -- SD3 off
  delayMs 1
  initMipiDcphyCphyLaneCalV8 phyBase 0x0100 hsSettle calMode
  initMipiDcphyCphyLaneCalV8 phyBase 0x0200 hsSettle calMode
  initMipiDcphyCphyLaneCalV8 phyBase 0x0300 hsSettle calMode
  delayMs 1

/-- Programs one full `0x500`-byte 4-lane D-PHY / 3-trio C-PHY block (`csis0,1,2,3,5,7`).
    In C-PHY mode, explicitly disables D-PHY-only `SC (+0x000)` and `SD3 (+0x400)` so stale D-PHY
    analog front-ends from prior tests NEVER interfere with C-PHY trios `SD0..SD2`! -/
private def initFull4LanePhyBlockV8 (phyBase numLanes : UInt64) (useCphy lowRate highSpeed : Bool) (hsSettle : UInt32) : BaseIO Unit := do
  -- Disable ALL 5 lane blocks first (`SC` + `SD0..SD3`) for clean analog reset on mode switches!
  hwWrite32 (phyBase + 0x0000) 0x00000000
  hwWrite32 (phyBase + 0x0100) 0x00000000
  hwWrite32 (phyBase + 0x0200) 0x00000000
  hwWrite32 (phyBase + 0x0300) 0x00000000
  hwWrite32 (phyBase + 0x0400) 0x00000000
  delayMs 1

  if !useCphy then
    hwWrite32 (phyBase + 0x0004) 0x00003D40 -- SC_GNR_CON1
    hwWrite32 (phyBase + 0x0008) 0x00000004 -- SC_ANA_CON0
    hwWrite32 (phyBase + 0x000C) 0x0000A0F0 -- SC_ANA_CON1
    hwWrite32 (phyBase + 0x0010) 0x00000002 -- SC_ANA_CON2
    hwWrite32 (phyBase + 0x0014) 0x00008600 -- SC_ANA_CON3
    hwWrite32 (phyBase + 0x0018) 0x00004000 -- SC_ANA_CON4
    hwWrite32 (phyBase + 0x0030) 0x00000309 -- SC_TIME_CON0
    hwWrite32 (phyBase + 0x0040) 0x00000001 -- SC_DATA_CON0
    hwWrite32 (phyBase + 0x0000) 0x00000001 -- SC_GNR_CON0 = enable
    if numLanes >= 1 then initMipiDcphyDphyLaneV8 phyBase 0x0100 true  highSpeed hsSettle
    if numLanes >= 2 then initMipiDcphyDphyLaneV8 phyBase 0x0200 true  highSpeed hsSettle
    if numLanes >= 3 then initMipiDcphyDphyLaneV8 phyBase 0x0300 true  highSpeed hsSettle
    if numLanes >= 4 then initMipiDcphyDphyLaneV8 phyBase 0x0400 false highSpeed hsSettle
  else
    if numLanes >= 1 then initMipiDcphyCphyLaneV8 phyBase 0x0100 lowRate hsSettle
    if numLanes >= 2 then initMipiDcphyCphyLaneV8 phyBase 0x0200 lowRate hsSettle
    if numLanes >= 3 then initMipiDcphyCphyLaneV8 phyBase 0x0300 lowRate hsSettle
  delayMs 1

/-- Programs one `0x100`-byte single-lane PHY node (`csis4@1C102C00`, `csis6@1C103600`, `csis8@1C103C00`)
    strictly inside `[phyBase, phyBase + 0xFC]` in the requested D-PHY or C-PHY mode! -/
private def initSingleLanePhyBlockV8 (phyBase : UInt64) (useCphy lowRate highSpeed : Bool) (hsSettle : UInt32) : BaseIO Unit := do
  hwWrite32 (phyBase + 0x0000) 0x00000000
  delayMs 1
  if !useCphy then
    initMipiDcphyDphyLaneV8 phyBase 0x0000 true highSpeed hsSettle
  else
    initMipiDcphyCphyLaneV8 phyBase 0x0000 lowRate hsSettle
  delayMs 1

private def initMipiDcphyV8 (csisIdx phyBase numLanes : UInt64) (useCphy lowRate highSpeed stallionDphy : Bool) : BaseIO Unit := do
  let hsSettle : UInt32 :=
    if stallionDphy then 0x00000018
    else if lowRate then 0x00000014
    else 0x0000000C
  -- 1. Group-local BIAS (+ PLL ONLY for Groups 0 & 1 so Group 2 never clobbers `mipi_phy_csis5`!)
  let biasBase := mipiPhyBiasBaseFor csisIdx
  if biasBase != 0 then
    initMipiDcphyBiasV8 biasBase (mipiPhyGroupHasPll csisIdx) useCphy

  -- 2. Overlay `0x100`-byte combo ports flanked by 4-lane neighbors in Groups 1/2:
  --    - `CSIS4` (Group 1: `csis2@1C102200`, `csis3@1C102700`, `csis4@1C102C00`)
  --    - `CSIS6` (Group 2: `csis5@1C103100`, `csis6@1C103600`, `csis7@1C103700`, live-verified Front `IMX858`!)
  --    - `CSIS8` (Group 2: `csis5@1C103100`, `csis7@1C103700`, `csis8@1C103C00`)
  --    Every write stays strictly inside each `zuma-isp.dtsi` `reg` bound.
  if csisIdx == 4 then
    initFull4LanePhyBlockV8   (mipiPhyBase 2) numLanes useCphy lowRate highSpeed hsSettle
    initFull4LanePhyBlockV8   (mipiPhyBase 3) numLanes useCphy lowRate highSpeed hsSettle
    initSingleLanePhyBlockV8  (mipiPhyBase 4) useCphy lowRate highSpeed hsSettle
    return ()
  if csisIdx == 6 then
    initFull4LanePhyBlockV8   (mipiPhyBase 5) numLanes useCphy lowRate highSpeed hsSettle
    initSingleLanePhyBlockV8  (mipiPhyBase 6) useCphy lowRate highSpeed hsSettle
    initFull4LanePhyBlockV8   (mipiPhyBase 7) numLanes useCphy lowRate highSpeed hsSettle
    return ()
  if csisIdx == 8 then
    initFull4LanePhyBlockV8   (mipiPhyBase 5) numLanes useCphy lowRate highSpeed hsSettle
    initFull4LanePhyBlockV8   (mipiPhyBase 7) numLanes useCphy lowRate highSpeed hsSettle
    initSingleLanePhyBlockV8  (mipiPhyBase 8) useCphy lowRate highSpeed hsSettle
    return ()

  -- 3. Full 0x500-byte 4-lane D-PHY / 3-trio C-PHY ports (`csis0,1,2,3,5,7`)
  initFull4LanePhyBlockV8 phyBase numLanes useCphy lowRate highSpeed hsSettle

/-- Scans a single CSIS port (`0..8`), lazily powering its own DCPHY + CSIS enable if idle
    (preserving already-active ports and keeping `0x100`-byte nodes strictly in-bounds),
    and returns a 16-bit packed status slot (`flags8 << 8 | phyStatus[7:0]`). -/
private def scanOnePortMode16 (idx : UInt64) (useCphy : Bool) : BaseIO UInt64 := do
  if idx > 8 then return 0
  let b := csisLinkBase idx
  let phyCmn ← hwRead32 (b + csisRegPhyCmnCtrl)
  if phyCmn == 0 then
    let phyBase := mipiPhyBase idx
    let full4 := isFull4LanePhy idx
    let combo := full4 || isOverlayComboCsis idx
    let hsSettle : UInt32 := if useCphy then 0x00000014 else 0x0000000C
    if phyBase != 0 then
      if useCphy then
        let biasBase := mipiPhyBiasBaseFor idx
        if biasBase != 0 then
          initMipiDcphyBiasV8 biasBase (mipiPhyGroupHasPll idx) true
        if full4 then
          initFull4LanePhyBlockV8 phyBase 3 true true false hsSettle
        else
          initSingleLanePhyBlockV8 phyBase true true false hsSettle
      else if full4 then
        initMipiDcphyV8 idx phyBase 4 false false false false
      else
        -- Keep Group 1/2 BIAS in D-PHY (`false`) and keep `0x100`-byte nodes strictly in-bounds
        initSingleLanePhyBlockV8 phyBase false false false hsSettle
    hwWrite32 (b + csisRegIntMsk0) 0x01FFF1FF
    hwWrite32 (b + csisRegIntMsk1) 0x0000007F
    hwWrite32 (b + csisRegFsIntMsk) 0xFFFFFFFF
    hwWrite32 (b + csisRegFeIntMsk) 0xFFFFFFFF
    let enMask : UInt32 := if combo then 0x0000001F else 0x00000003
    let lnNum  : UInt64 := if useCphy then 2 else if combo then 3 else 0
    hwWrite32 (b + csisRegPhyCmnCtrl) enMask
    hwWrite32 (b + csisRegCmnCtrl) (buildCsisCmnCtrl lnNum useCphy)
    hwWrite32 (b + csisRegUpdSdw) 0xFFFFFFFF
  let st   ← hwRead32 (b + csisRegPhyStatus)
  let int0 ← hwRead32 (b + csisRegIntSrc0)
  let int1 ← hwRead32 (b + csisRegIntSrc1)
  let fs   ← hwRead32 (b + csisRegFsIntSrc)
  let fe   ← hwRead32 (b + csisRegFeIntSrc)
  let fcnt ← hwRead32 (b + csisRegFrmCntCh0)
  let s64  := st.toUInt64
  let i1   := int1.toUInt64
  let clkHs : UInt64 := if (s64 &&& (0x01 : UInt64)) == 0 then 2 else 0
  let datHs : UInt64 := if (s64 &&& (0xF0 : UInt64)) != 0xF0 then 4 else 0
  let fsBit : UInt64 := if fs != 0 || (i1 &&& (0x04 : UInt64)) != 0 then 8 else 0
  let feBit : UInt64 := if fe != 0 || (i1 &&& (0x02 : UInt64)) != 0 then 16 else 0
  let erBit : UInt64 := if int0 != 0 then 32 else 0
  let fcBit : UInt64 := if fcnt != 0 then 64 else 0
  let anyAct : UInt64 := if (clkHs ||| datHs ||| fsBit ||| feBit ||| erBit ||| fcBit) != 0 then 128 else 0
  let flg : UInt64 := (1 : UInt64) ||| clkHs ||| datHs ||| fsBit ||| feBit ||| erBit ||| fcBit ||| anyAct
  return (flg <<< 8) ||| (s64 &&& (0xFF : UInt64))

private def scanOnePort16 (idx : UInt64) : BaseIO UInt64 :=
  scanOnePortMode16 idx false

private def scanOneCsisPort (idx : UInt64) : BaseIO UInt64 := do
  let b := csisLinkBase idx
  hwWrite32 (b + csisRegPhyCmnCtrl) 0x0000001F
  let st   ← hwRead32 (b + csisRegPhyStatus)
  let int0 ← hwRead32 (b + csisRegIntSrc0)
  let int1 ← hwRead32 (b + csisRegIntSrc1)
  let fs   ← hwRead32 (b + csisRegFsIntSrc)
  let fe   ← hwRead32 (b + csisRegFeIntSrc)
  let fcnt ← hwRead32 (b + csisRegFrmCntCh0)
  let active : UInt64 :=
    if ((st.toUInt64 &&& 0xF1) != 0xF1) || fs != 0 || fe != 0 || int1 != 0 || int0 != 0 || fcnt != 0 then 1
    else 0
  return (active <<< 8) ||| (st.toUInt64 &&& 0xFF)

private def armOneLochIrqs (lochBase : UInt64) : BaseIO Unit := do
  hwWrite32 (lochBase + csisCoreOffAbortSrc) 0xFFFFFFFF
  hwWrite32 (lochBase + csisCoreOffAbortEn)  0x00000007
  hwWrite32 (lochBase + csisCoreOffAbortMsk) 0x00000007
  hwWrite32 (lochBase + csisCoreOffProcSrc)  0xFFFFFFFF
  hwWrite32 (lochBase + csisCoreOffProcEn)   0x0000003F
  hwWrite32 (lochBase + csisCoreOffProcMsk)  0x0000003F -- SOF|EOF|EOL|SDW|DMA_DONE|FRAME_DONE
  hwWrite32 (lochBase + csisCoreOffErrSrc)   0xFFFFFFFF
  hwWrite32 (lochBase + csisCoreOffErrEn)    0x00003FFF
  hwWrite32 (lochBase + csisCoreOffErrMsk)   0x00003FFF -- LOST_VSYNC..WDMA_ERROR..WDMA_CSR_CHECK_FAIL
  hwWrite32 (lochBase + csisCoreOffMuteSrc)  0xFFFFFFFF
  hwWrite32 (lochBase + csisCoreOffMuteEn)   0x00000003
  hwWrite32 (lochBase + csisCoreOffMuteMsk)  0x00000003 -- MUTE_EN|UNMUTE_EN

private def quiesceOneLoch (lochBase : UInt64) : BaseIO Unit := do
  hwWrite32 (lochBase + csisCoreOffWdmaCfgEn)  0
  hwWrite32 (lochBase + csisCoreOffWdmaCtxEn)  0
  hwWrite32 (lochBase + csisCoreOffBayerEn)    0
  hwWrite32 (lochBase + csisCoreOffImgLochCtl) 0
  hwWrite32 (lochBase + csisCoreOffProcMsk)    0

private partial def stageLochBasesLoop (lochBase idx : UInt64) (bayerLo hdrLo paHi : UInt32) : BaseIO Unit := do
  if idx >= csisCoreWdmaBatchEntries then return ()
  hwWrite32 (lochBase + csisCoreOffBatchBase0 + (idx <<< 3))     bayerLo
  hwWrite32 (lochBase + csisCoreOffBatchBase0 + (idx <<< 3) + 4) paHi
  hwWrite32 (lochBase + csisCoreOffHdrBase0   + (idx <<< 3))     hdrLo
  hwWrite32 (lochBase + csisCoreOffHdrBase0   + (idx <<< 3) + 4) paHi
  stageLochBasesLoop lochBase (idx + 1) bayerLo hdrLo paHi

private def checkOneIspfeS2mpuArmed (s2Base gb : UInt64) : BaseIO Bool := do
  let ctxCfg ← hwRead32 (s2Base + s2RegCtxCfgVid)
  let l1Attr ← hwRead32 (s2Base + s2RegL1Attr 0 gb)
  let s2Prot ← hwRead32 (s2Base + s2RegV9ProtEnSet)
  return isS2mpuIspfeRegArmed ctxCfg l1Attr s2Prot

private partial def scanNonZeroLoop (addr rem count firstNz : UInt64) : BaseIO UInt64 := do
  if rem == 0 || !isSafeIspfeWriteAddr addr then
    return (count <<< 32) ||| (firstNz &&& 0xFFFFFFFF)
  let v ← hwRead32 addr
  let newCnt   := if v != 0 then count + 1 else count
  let newFirst := if v != 0 && firstNz == 0 then addr else firstNz
  scanNonZeroLoop (addr + 4) (rem - 1) newCnt newFirst

/-! ## 6. Exported Bare-Metal Tensor G4 `pd_ispfe` / `CSIS` / `D-PHY` / `S2MPU` API (16 Exports) -/

/-- SError-safe Tensor G4 `pd_ispfe@0x15462480` power-on + EL3 TZPC restore (`0x1C010204`) +
    `CMU_ISPFE` ungate + MIPI PHY isolation bypass (`0x15463EBC`).
    Idempotent across `K -> C -> K` re-entries: checks `ISPFE_STATUS (0x15462484) & 1` FIRST; if
    `pd_ispfe` is ALREADY ON, skips `ISPFE_CONFIGURATION` + `SMC_CMD_PREPARE_PD_ONOFF` and cleanly
    re-verifies `CMU_ISPFE` clocks, `MIPI_PHY_CSIS_ISO`, and live `CSIS0_VERSION`!
    Returns packed `UInt64`:
      - `[63:56]` = `0xCA` (OK) or `0xE1` (power-domain timeout; `0x1Cxxxxxx` untouched!)
      - `[55:48]` = `s2mpu_s0_ispfe PROT_EN & 0xFF` (`0x00` = passthrough, `0xFF` = caged)
      - `[47:40]` = EL3 `exynos_pd_tz_restore(0x1C010204)` return code low byte (`0` = OK / warm)
      - `[39:32]` = `ISPFE_STATUS & 0xFF`
      - `[31:0]`  = live `CSIS0_VERSION` (`0x1C040000`). -/
def camCsisPowerOn : BaseIO UInt64 := do
  -- 1. Ungate always-on CMU_TOP CLKCMU_ISPFE_NOC (`0x260420E4`)
  cmuUngate cmuTopIspfeNocGat

  -- 2. Check if `pd_ispfe` is ALREADY ON (warm re-entry after `silo_cam_csis_power_off`):
  --    skip `ISPFE_CONFIGURATION` & `exynos_pd_tz_restore` so repeated `K -> C -> K` NEVER hangs!
  let alreadyOn ← isIspfePoweredOn
  let tzRc : UInt64 ←
    if alreadyOn then
      pure 0
    else
      let cfg0 ← hwRead32 pmuIspfeCfg
      pmuPrivWrite pmuIspfeCfg (cfg0 ||| 0x1)
      let ok ← pollIspfeStatus true 5000
      if !ok then
        return 0xFFFFFFFFFFFFFFFF -- sentinel handled below
      -- CRITICAL: EL3 TZPC restore (`exynos_pd_tz_restore(0x1C010204)`, `pmucal_local.c:59`)
      let rc ← smcCall4 smcCmdPreparePd exynosPdWakeup ispfeNeedSmc runtimePmTzpcGroup
      delayMs 1
      pure rc
  if tzRc == 0xFFFFFFFFFFFFFFFF then
    let stFail ← hwRead32 pmuIspfeStatus
    return ((0xE1 : UInt64) <<< 56) ||| ((stFail.toUInt64 &&& 0xFF) <<< 32)

  -- 3. Switch CMU_ISPFE NOC user mux & ungate ALL MIPI DCPHY + CSIS0..8 ACLK/PCLK/QCH + ISPFE/SYSMMU clocks!
  let mux0 ← hwRead32 cmuIspfeNocUser
  hwWrite32 cmuIspfeNocUser (mux0 ||| 0x00000010)
  -- Critical MIPI PHY APB, slave PCLK, DCPHY clock sync, and ISPFE ref/AXI gates (`cmucal-sfr.c:1791-1813`)
  cmuUngate cmuIspfeClkMipiApb
  cmuUngate cmuIspfeClkRef
  cmuUngate cmuIspfeClkPhySPclk
  cmuUngate cmuIspfeClkDcphyRst
  cmuUngate cmuIspfeClkNocdTop
  cmuUngate cmuIspfeClkOscRst
  cmuUngate cmuIspfeClkOscTop
  cmuUngate cmuIspfeClkNocpSr
  cmuUngate cmuIspfeClkIspfe
  cmuUngate cmuIspfeClkSysreg
  cmuUngate cmuIspfeClkLhD0
  cmuUngate (cmuIspfeClkLhD0 + 0x04)
  cmuUngate (cmuIspfeClkLhD0 + 0x08)
  cmuUngate (cmuIspfeClkLhD0 + 0x0C)
  -- ALL 9 CSIS0..8 PCLKs (`0x202C, 2030, 203C..2054`) & ACLKs (`0x20CC..20E8, 0x2024`)
  cmuUngate cmuIspfePclkCsis0
  cmuUngate cmuIspfePclkCsis1
  cmuUngate cmuIspfePclkCsis2
  cmuUngate (cmuIspfePclkCsis2 + 0x04) -- PCLK CSIS3
  cmuUngate (cmuIspfePclkCsis2 + 0x08) -- PCLK CSIS4
  cmuUngate (cmuIspfePclkCsis2 + 0x0C) -- PCLK CSIS5
  cmuUngate (cmuIspfePclkCsis2 + 0x10) -- PCLK CSIS6
  cmuUngate (cmuIspfePclkCsis2 + 0x14) -- PCLK CSIS7
  cmuUngate (cmuIspfePclkCsis2 + 0x18) -- PCLK CSIS8
  cmuUngate cmuIspfeClkCsis0
  cmuUngate (cmuIspfeClkCsis0 + 0x04) -- ACLK CSIS1
  cmuUngate (cmuIspfeClkCsis0 + 0x08) -- ACLK CSIS2
  cmuUngate (cmuIspfeClkCsis0 + 0x0C) -- ACLK CSIS3
  cmuUngate (cmuIspfeClkCsis0 + 0x10) -- ACLK CSIS4
  cmuUngate (cmuIspfeClkCsis0 + 0x14) -- ACLK CSIS5
  cmuUngate (cmuIspfeClkCsis0 + 0x18) -- ACLK CSIS6
  cmuUngate (cmuIspfeClkCsis0 + 0x1C) -- ACLK CSIS7
  cmuUngate cmuIspfeClkCsis8
  cmuUngate cmuIspfeClkSysmmu0
  cmuUngate cmuIspfeClkSysmmu00
  cmuUngate cmuIspfeClkSysmmu01
  cmuUngate cmuIspfeClkSysmmu1
  cmuUngate cmuIspfeClkSysmmu2
  -- Force QCHs active (`0x6 = CLOCK_REQ | IGNORE_FORCE_PM_EN`) across ISPFE, AXI, SYSREG & ALL 9 CSIS0..8!
  cmuQchForceReq cmuIspfeQchIspfe
  cmuQchForceReq cmuIspfeQchSysreg
  cmuQchForceReq cmuIspfeQchLhD0
  cmuQchForceReq (cmuIspfeQchLhD0 + 0x04)
  cmuQchForceReq (cmuIspfeQchLhD0 + 0x08)
  cmuQchForceReq (cmuIspfeQchLhD0 + 0x0C)
  cmuQchForceReq cmuIspfeQchCsis0
  cmuQchForceReq cmuIspfeQchCsis1
  cmuQchForceReq cmuIspfeQchCsis2
  cmuQchForceReq (cmuIspfeQchCsis2 + 0x04) -- QCH CSIS3
  cmuQchForceReq (cmuIspfeQchCsis2 + 0x08) -- QCH CSIS4
  cmuQchForceReq (cmuIspfeQchCsis2 + 0x0C) -- QCH CSIS5
  cmuQchForceReq (cmuIspfeQchCsis2 + 0x10) -- QCH CSIS6
  cmuQchForceReq (cmuIspfeQchCsis2 + 0x14) -- QCH CSIS7
  cmuQchForceReq (cmuIspfeQchCsis2 + 0x18) -- QCH CSIS8

  -- 5. Release PMU_ALIVE MIPI CSIS PHY isolation (`0x15463EBC` bit 0 = 1, `zuma-isp.dtsi:25`)
  let iso0 ← hwRead32 pmuMipiPhyIso
  if (iso0 &&& 0x1) == 0 then
    pmuPrivWrite pmuMipiPhyIso (iso0 ||| 0x1)

  -- 6. Read live CSIS0_VERSION & S2MPU_S0_ISPFE PROT_EN to confirm live NS EL2 access
  let stNow  ← hwRead32 pmuIspfeStatus
  let csisV  ← hwRead32 (csisLinkBase 0 + csisRegVersion)
  let s2Prot ← hwRead32 (s2mpuIspfeS0Base + s2RegV9ProtEnSet)
  return ((0xCA : UInt64) <<< 56) |||
         ((s2Prot.toUInt64 &&& 0xFF) <<< 48) |||
         ((tzRc &&& 0xFF) <<< 40) |||
         ((stNow.toUInt64 &&& 0xFF) <<< 32) |||
         csisV.toUInt64

/-- Cleanly quiesces ALL 9 `CSIS0..8` links (`CSI_EN = 0`, `PHY_CMN_CTRL = 0`, IRQs masked),
    masks `CSIS_CORE` `CMN`/`EBUF`/`LOCH0..6` IRQs, and holds `SYSREG_CSIS_RESET = 0` while keeping
    `pd_ispfe` warm/idle (does NOT clear `cmuIspfeCtrlOpt[24]` or power-gate `pd_ispfe` mid-session,
    permanently eliminating the back-to-back `K -> C -> K` re-power-on bus hang while external sensor
    rails `SLG51002` + `S2MPG15` still power completely off!).
    Returns `0` cleanly when quiesced. -/
def camCsisPowerOff : BaseIO UInt32 := do
  let on ← isIspfePoweredOn
  if on then
    -- Disable ALL 9 CSIS0..8 receivers, PHY lane enables, and link IRQ masks
    hwWrite32 (csisLinkBase 0 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 0 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 0 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 0 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 1 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 1 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 1 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 1 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 2 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 2 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 2 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 2 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 3 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 3 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 3 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 3 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 4 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 4 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 4 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 4 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 5 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 5 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 5 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 5 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 6 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 6 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 6 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 6 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 7 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 7 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 7 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 7 + csisRegIntMsk1) 0
    hwWrite32 (csisLinkBase 8 + csisRegCmnCtrl) 0
    hwWrite32 (csisLinkBase 8 + csisRegPhyCmnCtrl) 0
    hwWrite32 (csisLinkBase 8 + csisRegIntMsk0) 0
    hwWrite32 (csisLinkBase 8 + csisRegIntMsk1) 0
    -- Mask `CSIS_CORE` `CMN`, `EBUF`, and cleanly quiesce `LOCH0..6`
    hwWrite32 csisCoreLochEnClr  0x0000007F
    hwWrite32 csisCoreCmnIntMsk  0
    hwWrite32 csisCoreEbufIntMsk 0
    quiesceOneLoch (csisCoreLochBase 0)
    quiesceOneLoch (csisCoreLochBase 1)
    quiesceOneLoch (csisCoreLochBase 2)
    quiesceOneLoch (csisCoreLochBase 3)
    quiesceOneLoch (csisCoreLochBase 4)
    quiesceOneLoch (csisCoreLochBase 5)
    quiesceOneLoch (csisCoreLochBase 6)
    -- Assert MIPI PHY reset (`SYSREG_CSIS_RESET = 0`) cleanly while keeping `pd_ispfe` warm/idle!
    hwWrite32 sysregCsisReset 0
  return 0

/-- Pure exported 64 KiB-granularity S2MPU v9 SMPT word builder for `CAM_DMA_BASE = 0x84600000` (4 MiB). -/
def exportCamBuildSmptWord (gb wordIdx dmaBasePhys dmaSizeBytes : UInt64) : UInt64 :=
  (buildCamDmaSmptWord gb wordIdx dmaBasePhys dmaSizeBytes).toUInt64

/-- `pd_ispfe`-guarded S2MPU v9 cage programmer for `s2mpu_s0/s1/s2_ispfe` (`0x1C140000/180000/1C0000`).
    Returns `0xE0` if `pd_ispfe` is OFF, `0xE1` if `[dmaBase, dmaBase + dmaSize)` overlaps EL2/Wi-Fi/Modem/FB,
    `0xE2` if `smptPa` is not 8 KiB-aligned, or `(mode << 32) | gb` (`mode = 1` DENY ALL, `2` CAGED) on OK! -/
def camCsisS2mpuCage (dmaBasePhys dmaSizeBytes smptPa : UInt64) (allow : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0xE0
  if allow == 0 then
    let r0 ← s2ProgramOne s2mpuIspfeS0Base 0 0 false
    let r1 ← s2ProgramOne s2mpuIspfeS1Base 0 0 false
    let r2 ← s2ProgramOne s2mpuIspfeS2Base 0 0 false
    if r0 == 0 && r1 == 0 && r2 == 0 then return ((1 : UInt64) <<< 32)
    else return (r0 ||| (r1 <<< 4) ||| (r2 <<< 8))
  if !isValidCamDmaCage dmaBasePhys dmaSizeBytes then return 0xE1
  if smptPa == 0 || (smptPa &&& 0x1FFF) != 0 then return 0xE2
  let gb := dmaBasePhys >>> 30
  let r0 ← s2ProgramOne s2mpuIspfeS0Base gb smptPa true
  let r1 ← s2ProgramOne s2mpuIspfeS1Base gb smptPa true
  let r2 ← s2ProgramOne s2mpuIspfeS2Base gb smptPa true
  if r0 == 0 && r1 == 0 && r2 == 0 then return ((2 : UInt64) <<< 32) ||| gb
  else return (r0 ||| (r1 <<< 4) ||| (r2 <<< 8))

/-- `pd_ispfe`-guarded MIPI DCPHY + `CSIS_LINK` receiver init for `RAW10` (`DT = 0x2B`) capture!
    `sensorSel` mapping:
      - `0` = Rear 50 MP `S5KGNK` (default `CSIS0 @ 0x1C040000`, 4-lane D-PHY)
      - `1` = Front 42 MP `IMX858` (default live-verified **`CSIS6 @ 0x1C0A0000`**, 4-lane D-PHY!)
      - `0x10..0x18` = explicit `CSIS0..8` 4-lane D-PHY (`< 1.5 Gbps/lane`, `skew_cal_en = 0`)
      - `0x20..0x28` = explicit `CSIS0..8` 3-trio C-PHY (`PHY_SEL = 1`)
      - `0x30..0x38` = explicit `CSIS0..8` 2-lane D-PHY (`LANE_NUMBER = 1`, pairs with `IMX858 --2lane`)
      - `0x40..0x48` = explicit `CSIS0..8` 4-lane D-PHY low-rate (`~393 Mbps/lane`, `hs_settle = 0x14`)
      - `0x50..0x58` = explicit `CSIS0..8` 2-lane D-PHY low-rate (`~393 Mbps/lane`, `hs_settle = 0x14`)
      - `0x60..0x68` = explicit `CSIS0..8` 3-trio C-PHY low-rate (`hs_settle = 0x14`)
      - `0x70..0x78` = explicit `CSIS0..8` 4-lane D-PHY high-speed (`>= 1.5 Gbps/lane`, `skew_cal_en = 1`)
    Returns `0xE0` if `pd_ispfe` is OFF, `0xE1` if `dstPhys` fails `isValidCamDmaCage` (`0x84600000` 4 MiB),
    `0xE2` if `sensorSel` is invalid, or packed `UInt64`:
      - `[63:56]` = `0x5C` (OK)
      - `[55:48]` = `(modeMeta << 4) | (csisIdx & 0xF)` (`0=4L D-PHY`, `1=3T C-PHY`, `2=2L D-PHY`, `4..7=rate/mode`)
      - `[47:32]` = 16-byte-aligned `RAW10` stride in bytes (e.g. `800` for `640×480`)
      - `[31:16]` = live `PHY_STATUS (+0x700)` low 16 bits
      - `[15:0]`  = `CSIS_VERSION >> 16`. -/
def camCsisInit (sensorSel width height : UInt32) (dstPhys : UInt64) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0xE0
  if !isValidCamDmaCage dstPhys camBufSlotSize then return 0xE1

  let sel      := sensorSel.toUInt64
  let csisIdx  := decodeSensorSelPort sel
  if csisIdx > 8 then return 0xE2
  let useCphy      := decodeSensorSelCphy sel
  let lowRate      := decodeSensorSelLowRate sel
  let highSpeed    := decodeSensorSelHighSpeed sel
  let stallionDphy := decodeSensorSelStallionDphy sel
  let reqLanes     := decodeSensorSelLanes sel
  let numLanes : UInt64 :=
    if isFull4LanePhy csisIdx || isOverlayComboCsis csisIdx then reqLanes else 1
  let csisBase := csisLinkBase csisIdx
  let phyBase  := mipiPhyBase csisIdx
  if phyBase == 0 then return 0xE2

  let w : UInt64 := if width.toUInt64 == 0 then 640 else width.toUInt64
  let h : UInt64 := if height.toUInt64 == 0 then 480 else height.toUInt64

  -- 1. Verbatim `is-hw-phy.c:181-213` / `s5e9925-hw-phy-mipi.c:951-976` exact 3-step PHY reset sequence:
  --    (a) ASSERT `SYSREG_CSIS_RESET` (bit = 0; overlay ports `4/6/8` include neighbor bits) BEFORE DCPHY!
  let rst0 ← hwRead32 sysregCsisReset
  let rstMask : UInt32 := csisRstMaskForPort csisIdx
  let rstClrMask : UInt32 := 0xFFFFFFFF - rstMask
  hwWrite32 sysregCsisReset (rst0 &&& rstClrMask)
  delayMs 1

  --    (b) Program Exynos CSIS v8.0/v8.1 MIPI DCPHY WHILE RESET IS ASSERTED!
  initMipiDcphyV8 csisIdx phyBase numLanes useCphy lowRate highSpeed stallionDphy

  --    (c) RELEASE `SYSREG_CSIS_RESET` (bit = 1) AFTER DCPHY programming so the digital PPI FSM latches mode!
  let rst1 ← hwRead32 sysregCsisReset
  hwWrite32 sysregCsisReset (rst1 ||| rstMask)
  delayMs 1

  -- 2. Soft-reset CSIS link (`CSIS_CMN_CTRL[1] = 1`), clear & unmask ALL 25 INT0 + 7 INT1 + 32-VC FS/FE + DBG!
  hwWrite32 (csisBase + csisRegCmnCtrl)   0x00000002 -- SW_RESET
  delayMs 1
  hwWrite32 (csisBase + csisRegCmnCtrl)   0x00000000
  hwWrite32 (csisBase + csisRegIntSrc0)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegIntSrc1)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFsIntSrc)  0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFeIntSrc)  0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrLostFs) 0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrLostFe) 0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrVresol) 0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrHresol) 0xFFFFFFFF
  hwWrite32 (csisBase + csisRegLineEnd)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegDbgIntSrc) 0xFFFFFFFF
  hwWrite32 (csisBase + csisRegIntMsk0)   0x01FFF1FF -- ALL 25 error bits incl. RX_INVALID_CODE_HS & PHY_TIMING_ERR
  hwWrite32 (csisBase + csisRegIntMsk1)   0x0000007F
  hwWrite32 (csisBase + csisRegFsIntMsk)  0xFFFFFFFF -- ALL 32 VCs
  hwWrite32 (csisBase + csisRegFeIntMsk)  0xFFFFFFFF -- ALL 32 VCs
  hwWrite32 (csisBase + csisRegDbgIntMsk) 0x0000FF00 -- verbatim `is-hw-csi-v8_0.c:439`
  hwWrite32 (csisBase + csisRegFrmCntCh0) 0x00000000

  -- 3. Configure CH0: VC=0, DATAFORMAT=0x2B (RAW10), 8PPC (0x30AC), resolution (h << 16) | w
  hwWrite32 (csisBase + csisRegIspCfgCh0)   (buildIspConfigCh0 0 csiDtRaw10)
  hwWrite32 (csisBase + csisRegIspResolCh0) (buildIspResolCh0 w h)
  hwWrite32 (csisBase + csisRegDbgOptSuite) 0x00000000

  -- 4. Verbatim `csi_hw_s_lane` + `csi_hw_enable` (`is-hw-csi-v8_0.c:81-139, 1069-1098`):
  --    latch `CSIS_UPD_SDW = 0xFFFFFFFF`, program `PHY_SEL` + `LANE_NUMBER`, enable `PHY_CMN_CTRL`,
  --    then enable `CSI_EN = 1` (`UPDATE_SHADOW_CTRL = 0`, `QCHANNEL_EN = 0`) and latch `CSIS_UPD_SDW`!
  let cmnRun : UInt32 := buildCsisCmnCtrl (numLanes - 1) useCphy
  let phyEnMask : UInt32 :=
    if useCphy || isOverlayComboCsis csisIdx || numLanes >= 4 then 0x0000001F
    else if numLanes == 2 then 0x00000007
    else 0x00000003
  hwWrite32 (csisBase + csisRegUpdSdw)      0xFFFFFFFF
  hwWrite32 (csisBase + csisRegCmnCtrl)     (cmnRun &&& 0xFFFFFFFE) -- PHY_SEL + LANE_NUMBER before CSI_EN
  hwWrite32 (csisBase + csisRegPhyCmnCtrl)  phyEnMask               -- ENABLE_CLK | ENABLE_DAT[3:0]
  hwWrite32 (csisBase + csisRegCmnCtrl)     cmnRun                  -- CSI_EN = 1, UPDATE_SHADOW_CTRL = 0!
  hwWrite32 (csisBase + csisRegUpdSdw)      0xFFFFFFFF              -- final shadow latch!

  let phySt  ← hwRead32 (csisBase + csisRegPhyStatus)
  let csisV  ← hwRead32 (csisBase + csisRegVersion)
  let stride := raw10StrideBytes w
  let modeMeta : UInt64 :=
    if highSpeed then 7
    else if useCphy && lowRate then 6
    else if lowRate && numLanes == 2 then 5
    else if lowRate then 4
    else if numLanes == 2 then 2
    else if useCphy then 1
    else 0
  let portMeta : UInt64 := (modeMeta <<< 4) ||| (csisIdx &&& 0xF)
  return ((0x5C : UInt64) <<< 56) |||
         (portMeta <<< 48) |||
         ((stride &&& 0xFFFF) <<< 32) |||
         ((phySt.toUInt64 &&& 0xFFFF) <<< 16) |||
         ((csisV.toUInt64 >>> 16) &&& 0xFFFF)

/-- `pd_ispfe`-guarded live CSI-2 frame, error & MIPI D-PHY lane activity poll for `csisIdx ∈ 0..8`.
    Clears W1C interrupt latches after snapshot so each poll reports fresh hardware activity!
    Returns `0` safely if `pd_ispfe` is OFF, otherwise packed `UInt64`:
      - `[63:56]` = flags: `[0]=PD_ON`, `[1]=CLK_HS_ACTIVE`, `[2]=DAT_HS_ACTIVE`,
                           `[3]=FRAME_START`, `[4]=FRAME_END`, `[5]=DMA_DONE`,
                           `[6]=LINK_ERR`, `[7]=RESOL_ERR`
      - `[55:48]` = `FRM_CNT_CH0 & 0xFF` (`+0x500` hardware frame counter)
      - `[47:40]` = `CSIS_INT_SRC1 & 0xFF` (`+0x1C`)
      - `[39:24]` = compact `CSIS_INT_SRC0`: `[7:0]=int0[7:0]` (ID/CRC/ECC/OVER), `[15:8]=int0[23:16]` (SOT_HS/SYNC)
      - `[23:12]` = `PHY_STATUS & 0xFFF` (`[0]=STOPSTATECLK`, `[7:4]=STOPSTATEDAT`)
      - `[11:0]`  = `(csisIdx << 8) | (feAny << 7) | (fsAny << 6) | (loch0Proc & 0x3F)`. -/
def camCsisPollFrame (csisIdx : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64 &&& 0xF
  if idx > 8 then return 0
  let b := csisLinkBase idx
  let phySt ← hwRead32 (b + csisRegPhyStatus)
  let int0  ← hwRead32 (b + csisRegIntSrc0)
  let int1  ← hwRead32 (b + csisRegIntSrc1)
  let fs    ← hwRead32 (b + csisRegFsIntSrc)
  let fe    ← hwRead32 (b + csisRegFeIntSrc)
  let fcnt  ← hwRead32 (b + csisRegFrmCntCh0)
  let loch : UInt64 := if idx <= 6 then idx else 0
  let lochP ← hwRead32 (csisCoreLochBase loch + csisCoreOffProcSrc)
  -- Clear latched W1C status bits
  if int0 != 0 then hwWrite32 (b + csisRegIntSrc0) int0
  if int1 != 0 then hwWrite32 (b + csisRegIntSrc1) int1
  if fs   != 0 then hwWrite32 (b + csisRegFsIntSrc) fs
  if fe   != 0 then hwWrite32 (b + csisRegFeIntSrc) fe

  let p64 := phySt.toUInt64
  let i0  := int0.toUInt64
  let i1  := int1.toUInt64
  let lp  := lochP.toUInt64
  let f0 : UInt64 := 1                                                      -- PD_ON
  let f1 : UInt64 := if (p64 &&& (0x1 : UInt64)) == 0 then 2 else 0          -- CLK_HS_ACTIVE
  let f2 : UInt64 := if (p64 &&& (0xF0 : UInt64)) != 0xF0 then 4 else 0      -- DAT_HS_ACTIVE
  let f3 : UInt64 := if (i1 &&& (0x4 : UInt64)) != 0 || fs != 0 then 8 else 0  -- FRAME_START
  let f4 : UInt64 := if (i1 &&& (0x2 : UInt64)) != 0 || fe != 0 then 16 else 0 -- FRAME_END
  let f5 : UInt64 := if (lp &&& (0x30 : UInt64)) != 0 then 32 else 0         -- CSIS_CORE LOCH0 DMA_DONE/FRAME_DONE
  let f6 : UInt64 := if (i0 &&& (0x01FFF1FF : UInt64)) != 0 then 64 else 0   -- LINK_ERR (all 25 bits!)
  let f7 : UInt64 := if (i1 &&& (0x78 : UInt64)) != 0 then 128 else 0        -- RESOL_ERR
  let flags : UInt64 := f0 ||| f1 ||| f2 ||| f3 ||| f4 ||| f5 ||| f6 ||| f7
  let err16 : UInt64 := (i0 &&& (0xFF : UInt64)) ||| (((i0 >>> 16) &&& (0xFF : UInt64)) <<< 8)
  let fsBit : UInt64 := if fs != 0 then 0x40 else 0
  let feBit : UInt64 := if fe != 0 then 0x80 else 0
  let tail12 : UInt64 := (idx <<< 8) ||| feBit ||| fsBit ||| (lp &&& (0x3F : UInt64))
  return (flags <<< 56) |||
         ((fcnt.toUInt64 &&& (0xFF : UInt64)) <<< 48) |||
         ((i1 &&& (0xFF : UInt64)) <<< 40) |||
         (err16 <<< 24) |||
         ((p64 &&& (0xFFF : UInt64)) <<< 12) |||
         tail12

/-- `pd_ispfe`-guarded live MIPI activity scanner across all 6 full-width 4-lane CSIS ports
    (`CSIS0, 1, 2, 3, 5, 7`) to auto-identify which physical CSI-2 port on Pixel 9 Pro XL (`komodo`)
    receives Rear `S5KGNK` vs Front `IMX858` when streaming!
    Returns `0` if `pd_ispfe` is OFF, otherwise:
      - `[63:56]` = `activeMask` (bit 0=CSIS0, 1=CSIS1, 2=CSIS2, 3=CSIS3, 5=CSIS5, 7=CSIS7 saw HS/FS!)
      - `[55:48]` = `firstActiveIdx` (`0..7`, or `0xFF` if all idle in STOPSTATE `0xF1`)
      - `[47:40]` = `CSIS7 PHY_STATUS[7:0]`
      - `[39:32]` = `CSIS5 PHY_STATUS[7:0]`
      - `[31:24]` = `CSIS3 PHY_STATUS[7:0]`
      - `[23:16]` = `CSIS2 PHY_STATUS[7:0]`
      - `[15:8]`  = `CSIS1 PHY_STATUS[7:0]`
      - `[7:0]`   = `CSIS0 PHY_STATUS[7:0]`. -/
def camCsisScanActivity : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  -- Release reset for all 6 full-width ports (0,1,2,3,5,7 -> mask 0xAF)
  let rst0 ← hwRead32 sysregCsisReset
  hwWrite32 sysregCsisReset (rst0 ||| 0x000000AF)
  let p0 ← scanOneCsisPort 0
  let p1 ← scanOneCsisPort 1
  let p2 ← scanOneCsisPort 2
  let p3 ← scanOneCsisPort 3
  let p5 ← scanOneCsisPort 5
  let p7 ← scanOneCsisPort 7
  let a0 := (p0 >>> 8) &&& 1
  let a1 := (p1 >>> 8) &&& 1
  let a2 := (p2 >>> 8) &&& 1
  let a3 := (p3 >>> 8) &&& 1
  let a5 := (p5 >>> 8) &&& 1
  let a7 := (p7 >>> 8) &&& 1
  let mask := a0 ||| (a1 <<< 1) ||| (a2 <<< 2) ||| (a3 <<< 3) ||| (a5 <<< 5) ||| (a7 <<< 7)
  let firstIdx : UInt64 :=
    if a0 != 0 then 0 else if a1 != 0 then 1 else if a2 != 0 then 2
    else if a3 != 0 then 3 else if a5 != 0 then 5 else if a7 != 0 then 7 else 0xFF
  return (mask <<< 56) |||
         (firstIdx <<< 48) |||
         ((p7 &&& 0xFF) <<< 40) |||
         ((p5 &&& 0xFF) <<< 32) |||
         ((p3 &&& 0xFF) <<< 24) |||
         ((p2 &&& 0xFF) <<< 16) |||
         ((p1 &&& 0xFF) <<< 8) |||
         (p0 &&& 0xFF)

/-- `pd_ispfe`- and bounds-guarded 32-bit diagnostic read inside `BLK_ISPFE` (`0x1C000000..0x1C395FFC`).
    Returns `0xFFFFFFFF` safely if `pd_ispfe` is OFF or `addr` is out-of-bounds / unaligned! -/
def camCsisReadReg (addr : UInt64) : BaseIO UInt32 := do
  if !isValidIspfeAddr addr then return 0xFFFFFFFF
  let on ← isIspfePoweredOn
  if !on then return 0xFFFFFFFF
  hwRead32 addr

/-- `pd_ispfe`- and cage-guarded Tensor G4 `ISPFE CSIS_CORE` (`0x1C320000`, `LOCH0..6`) WDMA monitor &
    event-arming hook for `CAM_DMA_BASE = 0x84600000` (4 MiB).
    Strictly verifies `pd_ispfe` ON (`0xE0`), `isValidCamDmaCage dstPhys 0x00400000` (`0xE1`), and `csisIdx <= 8` (`0xE2`).
    Clears & unmasks verbatim AOSP `CSIS_CORE_CMN_CTL` (`0x1C32008C`/`0x94`), `EBUF_CTL` (`0x1C320110`/`0x11C`),
    and `LOCH[ch]` `IMG_ABORT`/`IMG_PROC`/`IMG_ERR` (`0x1C320400 + ch * 0x400`) and snapshots `CSIS_CORE`
    header + `S2MPU_S0_ISPFE PROT_EN`!
    Returns packed `UInt64`:
      - `[63:56]` = `0x5D` (armed OK)
      - `[55:48]` = `((s2ProtNonZero << 4) | (loch & 0xF))`
      - `[47:32]` = 16-byte-aligned `RAW10` line stride in bytes (e.g. `800` for `640×480`)
      - `[31:16]` = `CSIS_CORE + 0x0000` low 16 bits
      - `[15:0]`  = `((lochErr & 0xFF) << 8) | (lochProc & 0xFF)`. -/
def camCsisWdmaArm (csisIdx width height : UInt32) (dstPhys : UInt64) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0xE0
  if !isValidCamDmaCage dstPhys camBufSlotSize then return 0xE1
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0xE2

  let loch : UInt64 := if idx <= 6 then idx else 0
  let lochBase := csisCoreLochBase loch
  let lochBit  : UInt32 := ((1 : UInt64) <<< loch).toUInt32
  let w : UInt64 := if width.toUInt64 == 0 then 640 else width.toUInt64
  let h : UInt64 := if height.toUInt64 == 0 then 480 else height.toUInt64
  let resol  : UInt32 := buildIspResolCh0 w h
  let stride : UInt64 := raw10Stride32 w

  -- 1. Quiesce `LOCH[loch]` before touching DMA base addresses
  hwWrite32 csisCoreLochEnClr                  lochBit
  hwWrite32 (lochBase + csisCoreOffWdmaCfgEn)  0
  hwWrite32 (lochBase + csisCoreOffWdmaCtxEn)  0
  hwWrite32 (lochBase + csisCoreOffBayerEn)    0

  -- 2. Pre-seed ALL DMA bases strictly inside `[dstPhys, dstPhys + 4 MiB)`:
  --    `sq_wdma` (`+0x300000`), `batch[0..15]` (`dstPhys`), `header[0..15]` (`+0x380000`)
  let bayerLo : UInt32 := (dstPhys &&& 0xFFFFFFE0).toUInt32
  let sqLo    : UInt32 := ((dstPhys + csisCoreSqOffset) &&& 0xFFFFFFE0).toUInt32
  let hdrLo   : UInt32 := ((dstPhys + csisCoreHdrOffset) &&& 0xFFFFFFE0).toUInt32
  let paHi    : UInt32 := (dstPhys >>> 32).toUInt32
  hwWrite32 (lochBase + csisCoreOffSqBaseLo)   sqLo
  hwWrite32 (lochBase + csisCoreOffSqBaseHi)   paHi
  stageLochBasesLoop lochBase 0 bayerLo hdrLo paHi
  hwWrite32 (lochBase + csisCoreOffFbcCtl)      0x00000000
  hwWrite32 (lochBase + csisCoreOffHdrStride)   0x00000020
  hwWrite32 (lochBase + csisCoreOffHdrMaxBurst) 0x00000001
  hwWrite32 (lochBase + csisCoreOffHdrAxiAttr)  0x00000000

  -- 3. Configure verbatim `LOCH` geometry & `bayer_wdma` (NEVER write `ebuf_fifo_intf*_ctl_0/1`!)
  hwWrite32 (lochBase + csisCoreOffIspResol)       resol
  hwWrite32 (lochBase + csisCoreOffSyncIntv0)      0x00002000
  hwWrite32 (lochBase + csisCoreOffSyncIntv1)      0x00000180
  hwWrite32 (lochBase + csisCoreOffBatchCtl)       0x00000000
  hwWrite32 (lochBase + csisCoreOffCtl)            (csisCoreLinkCtl idx)
  hwWrite32 (lochBase + csisCoreOffBayerCropEn)    0x00000000
  hwWrite32 (lochBase + csisCoreOffBayerCropResol) resol
  hwWrite32 (lochBase + csisCoreOffBayerCropOfst)  0x00000000
  hwWrite32 (lochBase + csisCoreOffBayerMemFmt)    0x00000004 -- RAW10 packed
  hwWrite32 (lochBase + csisCoreOffBayerStride)    stride.toUInt32
  hwWrite32 (lochBase + csisCoreOffBayerMaxBurst)  0x00000001
  hwWrite32 (lochBase + csisCoreOffBayerAxiAttr)   0x00000000

  -- 4. Clear & unmask `CSIS_CORE` / `LOCH` IRQs + W1C `wdma_config_miss (+0x020)` + `frame_id_clr`
  hwWrite32 csisCoreCmnIntSrc  0xFFFFFFFF
  hwWrite32 csisCoreCmnIntEn   0x3FFFFFFF
  hwWrite32 csisCoreCmnIntMsk  0x3FFFFFFF
  hwWrite32 csisCoreEbufIntSrc 0xFFFFFFFF
  hwWrite32 csisCoreEbufIntEn  0x00000001
  hwWrite32 csisCoreEbufIntMsk 0x00000001
  armOneLochIrqs lochBase
  hwWrite32 (lochBase + csisCoreOffBatchMskSof)     0x00000001
  hwWrite32 (lochBase + csisCoreOffBatchMskEof)     0x00000001
  hwWrite32 (lochBase + csisCoreOffBatchMskDmaDone) 0x00000001
  hwWrite32 (lochBase + csisCoreOffBatchMskFrmDone) 0x00000001
  hwWrite32 (lochBase + csisCoreOffWdmaCfgMiss)     0x00000001 -- W1C
  hwWrite32 csisCoreFrameIdClr                      lochBit

  -- 5. Enable `bayer_wdma` -> `wdma_context_enable` -> `wdma_config_enable` -> `img_loch_ctl` -> `loch_en_set`
  hwWrite32 (lochBase + csisCoreOffBayerEn)    0x00000001
  hwWrite32 (lochBase + csisCoreOffWdmaCtxEn)  0x00000001
  hwWrite32 (lochBase + csisCoreOffWdmaCfgEn)  0x00000001
  hwWrite32 (lochBase + csisCoreOffImgLochCtl) 0x00000001
  hwWrite32 csisCoreLochEnSet                  lochBit

  let ringRb   ← hwRead32 (lochBase + csisCoreOffBatchBase0)
  let lochProc ← hwRead32 (lochBase + csisCoreOffProcSrc)
  let lochErr  ← hwRead32 (lochBase + csisCoreOffErrSrc)
  let gb       := dstPhys >>> 30
  let s2Arm0   ← checkOneIspfeS2mpuArmed s2mpuIspfeS0Base gb
  let s2Arm1   ← checkOneIspfeS2mpuArmed s2mpuIspfeS1Base gb
  let s2Arm2   ← checkOneIspfeS2mpuArmed s2mpuIspfeS2Base gb
  let s2Bit    : UInt64 := if s2Arm0 || s2Arm1 || s2Arm2 then 0x10 else 0
  let ringOk   : UInt64 := if ringRb == bayerLo then 0x20 else 0
  return ((0x5D : UInt64) <<< 56) |||
         ((ringOk ||| s2Bit ||| (loch &&& 0xF)) <<< 48) |||
         ((stride &&& (0xFFFF : UInt64)) <<< 32) |||
         (((ringRb.toUInt64 >>> 16) &&& (0xFFFF : UInt64)) <<< 16) |||
         (((lochErr.toUInt64 &&& (0xFF : UInt64)) <<< 8) ||| (lochProc.toUInt64 &&& (0xFF : UInt64)))

/-- `pd_ispfe`-guarded live `CSIS_CORE` (`LOCH0..6`) WDMA & `S2MPU_ISPFE` fault status snapshot.
    Returns `0` safely if `pd_ispfe` is OFF or `csisIdx > 8`, otherwise packed `UInt64`:
      - `[63:56]` = flags: `[0]=PD_ON`, `[1]=LOCH_SOF`, `[2]=LOCH_EOF`, `[3]=LOCH_DMA_DONE`,
                           `[4]=LOCH_FRAME_DONE`, `[5]=EBUF_FULL`, `[6]=WDMA_ERR`, `[7]=S2MPU_FAULT`
      - `[55:48]` = `CSIS[csisIdx] FRM_CNT_CH0 & 0xFF`
      - `[47:32]` = `LOCH[ch] IMG_ERR & 0xFFFF`
      - `[31:24]` = `s2mpu_s0_ispfe FAULT_STATUS & 0xFF`
      - `[23:16]` = `LOCH[ch] IMG_PROC & 0xFF`
      - `[15:0]`  = `CSIS_CORE_CMN_CTL (0x1C32008C) & 0xFFFF`. -/
def camCsisWdmaStatus (csisIdx : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0

  let loch : UInt64 := if idx <= 6 then idx else 0
  let lochBase := csisCoreLochBase loch
  let cmnSrc   ← hwRead32 csisCoreCmnIntSrc
  let ebufSrc  ← hwRead32 csisCoreEbufIntSrc
  let lochProc ← hwRead32 (lochBase + csisCoreOffProcSrc)
  let lochErr  ← hwRead32 (lochBase + csisCoreOffErrSrc)
  let fcnt     ← hwRead32 (csisLinkBase idx + csisRegFrmCntCh0)
  let s2Flt0   ← hwRead32 (s2mpuIspfeS0Base + s2RegFaultStatus)
  let s2Flt1   ← hwRead32 (s2mpuIspfeS1Base + s2RegFaultStatus)
  let s2Flt2   ← hwRead32 (s2mpuIspfeS2Base + s2RegFaultStatus)
  let s2Flt    := s2Flt0 ||| s2Flt1 ||| s2Flt2

  if lochProc != 0 then hwWrite32 (lochBase + csisCoreOffProcSrc) lochProc
  if lochErr  != 0 then hwWrite32 (lochBase + csisCoreOffErrSrc)  lochErr

  -- Continuous per-frame live video re-arm (verified Test 1G `METHOD_B_W1C`: W1C `+0x020 = 1` then `+0x01C = 1`)
  let cfgEn  ← hwRead32 (lochBase + csisCoreOffWdmaCfgEn)
  let lochEn ← hwRead32 csisCoreLochEn
  let lochBit : UInt32 := ((1 : UInt64) <<< loch).toUInt32
  if cfgEn == 0 && (lochEn &&& lochBit) != 0 && s2Flt == 0 then
    hwWrite32 (lochBase + csisCoreOffWdmaCfgMiss) 0x00000001
    hwWrite32 (lochBase + csisCoreOffWdmaCfgEn)   0x00000001

  let lp := lochProc.toUInt64
  let le := lochErr.toUInt64
  let eb := ebufSrc.toUInt64
  let sf := s2Flt.toUInt64
  let f0 : UInt64 := 1
  let f1 : UInt64 := if (lp &&& (0x01 : UInt64)) != 0 then 2 else 0   -- SOF
  let f2 : UInt64 := if (lp &&& (0x02 : UInt64)) != 0 then 4 else 0   -- EOF
  let f3 : UInt64 := if (lp &&& (0x10 : UInt64)) != 0 then 8 else 0   -- DMA_DONE
  let f4 : UInt64 := if (lp &&& (0x20 : UInt64)) != 0 then 16 else 0  -- FRAME_DONE
  let f5 : UInt64 := if (eb &&& (0x01 : UInt64)) != 0 then 32 else 0  -- EBUF_FULL
  let f6 : UInt64 := if (le &&& (0x3FFF : UInt64)) != 0 then 64 else 0 -- WDMA/IMG_ERR
  let f7 : UInt64 := if (sf &&& (0xFF : UInt64)) != 0 then 128 else 0  -- S2MPU_FAULT
  let flags : UInt64 := f0 ||| f1 ||| f2 ||| f3 ||| f4 ||| f5 ||| f6 ||| f7
  return (flags <<< 56) |||
         ((fcnt.toUInt64 &&& (0xFF : UInt64)) <<< 48) |||
         ((le &&& (0xFFFF : UInt64)) <<< 32) |||
         ((sf &&& (0xFF : UInt64)) <<< 24) |||
         ((lp &&& (0xFF : UInt64)) <<< 16) |||
         (cmnSrc.toUInt64 &&& (0xFFFF : UInt64))

/-- Polls `LOCH` WDMA status and, if `DMA_DONE` (`0x10`) or `FRAME_DONE` (`0x20`) fired,
    flips the active `LOCH` DMA target to `nextDstPhys` (`buf0` <-> `buf1`) before re-arming
    `wdma_config_enable`. Returns the same packed status word as `camCsisWdmaStatus`. -/
def camCsisWdmaFlipPoll (csisIdx : UInt32) (nextDstPhys : UInt64) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0
  let loch : UInt64 := if idx <= 6 then idx else 0
  let lochBase := csisCoreLochBase loch
  let cmnSrc   ← hwRead32 csisCoreCmnIntSrc
  let ebufSrc  ← hwRead32 csisCoreEbufIntSrc
  let lochProc ← hwRead32 (lochBase + csisCoreOffProcSrc)
  let lochErr  ← hwRead32 (lochBase + csisCoreOffErrSrc)
  let fcnt     ← hwRead32 (csisLinkBase idx + csisRegFrmCntCh0)
  let s2Flt0   ← hwRead32 (s2mpuIspfeS0Base + s2RegFaultStatus)
  let s2Flt1   ← hwRead32 (s2mpuIspfeS1Base + s2RegFaultStatus)
  let s2Flt2   ← hwRead32 (s2mpuIspfeS2Base + s2RegFaultStatus)
  let s2Flt    := s2Flt0 ||| s2Flt1 ||| s2Flt2
  if lochProc != 0 then hwWrite32 (lochBase + csisCoreOffProcSrc) lochProc
  if lochErr  != 0 then hwWrite32 (lochBase + csisCoreOffErrSrc)  lochErr

  let lp := lochProc.toUInt64
  let doneFired := (lp &&& (0x30 : UInt64)) != 0
  let cfgEn  ← hwRead32 (lochBase + csisCoreOffWdmaCfgEn)
  let lochEn ← hwRead32 csisCoreLochEn
  let lochBit : UInt32 := ((1 : UInt64) <<< loch).toUInt32
  if doneFired && s2Flt == 0 && isValidCamDmaCage nextDstPhys camBufSlotSize then
    let bayerLo : UInt32 := (nextDstPhys &&& 0xFFFFFFE0).toUInt32
    let sqLo    : UInt32 := ((nextDstPhys + csisCoreSqOffset) &&& 0xFFFFFFE0).toUInt32
    let hdrLo   : UInt32 := ((nextDstPhys + csisCoreHdrOffset) &&& 0xFFFFFFE0).toUInt32
    let paHi    : UInt32 := (nextDstPhys >>> 32).toUInt32
    hwWrite32 (lochBase + csisCoreOffSqBaseLo) sqLo
    hwWrite32 (lochBase + csisCoreOffSqBaseHi) paHi
    stageLochBasesLoop lochBase 0 bayerLo hdrLo paHi
  if (cfgEn == 0 || doneFired) && (lochEn &&& lochBit) != 0 && s2Flt == 0 then
    hwWrite32 (lochBase + csisCoreOffWdmaCfgMiss) 0x00000001
    hwWrite32 (lochBase + csisCoreOffWdmaCfgEn)   0x00000001

  let le := lochErr.toUInt64
  let eb := ebufSrc.toUInt64
  let sf := s2Flt.toUInt64
  let f0 : UInt64 := 1
  let f1 : UInt64 := if (lp &&& (0x01 : UInt64)) != 0 then 2 else 0
  let f2 : UInt64 := if (lp &&& (0x02 : UInt64)) != 0 then 4 else 0
  let f3 : UInt64 := if (lp &&& (0x10 : UInt64)) != 0 then 8 else 0
  let f4 : UInt64 := if (lp &&& (0x20 : UInt64)) != 0 then 16 else 0
  let f5 : UInt64 := if (eb &&& (0x01 : UInt64)) != 0 then 32 else 0
  let f6 : UInt64 := if (le &&& (0x3FFF : UInt64)) != 0 then 64 else 0
  let f7 : UInt64 := if (sf &&& (0xFF : UInt64)) != 0 then 128 else 0
  let flags : UInt64 := f0 ||| f1 ||| f2 ||| f3 ||| f4 ||| f5 ||| f6 ||| f7
  return (flags <<< 56) |||
         ((fcnt.toUInt64 &&& (0xFF : UInt64)) <<< 48) |||
         ((le &&& (0xFFFF : UInt64)) <<< 32) |||
         ((sf &&& (0xFF : UInt64)) <<< 24) |||
         ((lp &&& (0xFF : UInt64)) <<< 16) |||
         (cmnSrc.toUInt64 &&& (0xFFFF : UInt64))

/-- `pd_ispfe`-guarded 100%-coverage MIPI activity scanner across ALL 9 Tensor G4 `CSIS0..8` ports!
    Call with `startPort = 0` (`CSIS0..3`), `startPort = 4` (`CSIS4..7`), and `startPort = 8` (`CSIS8`)!
    Releases `SYSREG_CSIS_RESET |= 0x1FF` and lazily initializes any idle port's v8.1 DCPHY + group
    BIAS/PLL + CSIS receiver (strictly preserving already-configured ports and keeping `CSIS4/6/8`
    within their `0x100`-byte MMIO bounds!).
    Returns `0` if `pd_ispfe` is OFF, else 4 × 16-bit slots `[slot3 | slot2 | slot1 | slot0]`:
      - `slot[15:8]` = flags: `[0]=VALID`, `[1]=CLK_HS_ACTIVE`, `[2]=DAT_HS_ACTIVE`,
                              `[3]=FS_ANY`, `[4]=FE_ANY`, `[5]=ERR_ANY`, `[6]=FCNT_NZ`, `[7]=ANY_ACTIVITY`
      - `slot[7:0]`  = `PHY_STATUS[7:0]` (`0xF1` = LP11 idle, non-`0xF1` = active HS/LP!). -/
def camCsisScanAll9 (startPort : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let sp := startPort.toUInt64
  if sp > 8 then return 0
  let rst0 ← hwRead32 sysregCsisReset
  hwWrite32 sysregCsisReset (rst0 ||| 0x000001FF) -- Release reset for ALL 9 ports (0..8)
  let s0 ← scanOnePort16 sp
  let s1 ← scanOnePort16 (sp + 1)
  let s2 ← scanOnePort16 (sp + 2)
  let s3 ← scanOnePort16 (sp + 3)
  return s0 ||| (s1 <<< 16) ||| (s2 <<< 32) ||| (s3 <<< 48)

/-- C-PHY-aware 9-port activity scanner (`startPort = 0, 4, 8`) for locating Rear Ultra-Wide `IMX858`
    (`sensor-taotie-uw` 3-trio C-PHY) without flipping shared Group 0/1/2 BIAS back to D-PHY! -/
def camCsisScanAll9Cphy (startPort : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let sp := startPort.toUInt64
  if sp > 8 then return 0
  let rst0 ← hwRead32 sysregCsisReset
  hwWrite32 sysregCsisReset (rst0 ||| 0x000001FF)
  let s0 ← scanOnePortMode16 sp true
  let s1 ← scanOnePortMode16 (sp + 1) true
  let s2 ← scanOnePortMode16 (sp + 2) true
  let s3 ← scanOnePortMode16 (sp + 3) true
  return s0 ||| (s1 <<< 16) ||| (s2 <<< 32) ||| (s3 <<< 48)

/-- `pd_ispfe`-guarded non-destructive raw CSI-2 / D-PHY / C-PHY diagnostic snapshot for `csisIdx ∈ 0..8`.
    Reads raw unmasked `INT_SRC0 (+0x14)`, `INT_SRC1 (+0x1C)`, `FS_INT_SRC (+0x24)`, `FE_INT_SRC (+0x2C)`,
    `FRM_CNT_CH0 (+0x500)`, and `PHY_STATUS (+0x700)` WITHOUT clearing W1C latches so transient SOT/ECC/CRC/FS/FE
    events are never lost between USB polls!
    Returns `0` safely if `pd_ispfe` is OFF or `csisIdx > 8`; otherwise packs exact `packCsisDiagPort` layout
    matching `cam_ctl.py:decode_csis_diag_port`:
      - `[63:48]` = `INT_SRC0[15:0]` (`ERR_ID..ERR_SKEW`, `ERR_DESKEW_OVER`, `RX_INVALID_CODE_HS[3:0]`)
      - `[47:32]` = `((INT_SRC1[6:0] | (INT_SRC0[24] << 7)) << 8) | INT_SRC0[23:16]` (`ERR_SOT_HS`, `ERR_SOT_SYNC`, `INT1`, `PHY_TIMING`)
      - `[31:16]` = `((FE_INT_SRC & 0xFF) << 8) | (FS_INT_SRC & 0xFF)`
      - `[15:8]`  = `FRM_CNT_CH0 & 0xFF`
      - `[7:0]`   = `PHY_STATUS & 0xFF`. -/
def camCsisDiagPort (csisIdx : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0
  let b     := csisLinkBase idx
  let int0  ← hwRead32 (b + csisRegIntSrc0)
  let int1  ← hwRead32 (b + csisRegIntSrc1)
  let fs    ← hwRead32 (b + csisRegFsIntSrc)
  let fe    ← hwRead32 (b + csisRegFeIntSrc)
  let fcnt  ← hwRead32 (b + csisRegFrmCntCh0)
  let phySt ← hwRead32 (b + csisRegPhyStatus)
  return packCsisDiagPort int0 int1 fs fe fcnt phySt

/-- `pd_ispfe`-guarded read-only live control register readback for `CSIS[csisIdx]` (`csisIdx ∈ 0..8`).
    Returns `0` safely if `pd_ispfe` is OFF or `csisIdx > 8`; otherwise returns:
      `(CSIS_CMN_CTRL (+0x0004) <<< 32) | PHY_CMN_CTRL (+0x0704)`. -/
def camCsisDumpCtrl (csisIdx : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0
  let b := csisLinkBase idx
  let cmnCtrl    ← hwRead32 (b + csisRegCmnCtrl)
  let phyCmnCtrl ← hwRead32 (b + csisRegPhyCmnCtrl)
  return (cmnCtrl.toUInt64 <<< 32) ||| phyCmnCtrl.toUInt64

/-- `pd_ispfe`-guarded live Exynos v8.1 C-PHY `HS_SETTLE` × `calMode` hardware sweep helper for `CSIS[csisIdx]`.
    Cleanly executes the verbatim `0 -> DCPHY C-PHY (hsSettle, calMode) -> 1` `SYSREG_CSIS_RESET` sequence,
    re-arms `CSIS[csisIdx]` 3-trio C-PHY (`PHY_SEL = 1`, `LANE_NUMBER = 2`, `PHY_CMN_CTRL = 0x1F`,
    `UPDATE_SHADOW_CTRL = 0`, `CSIS_UPD_SDW = 0xFFFFFFFF`), clears all W1C `INT0/1`/`FS`/`FE` latches,
    waits `60 ms` (~2.4 frames at 40 FPS), and returns `silo_cam_csis_diag_port(csisIdx)`!
    `calMode`:
      - `0`: standard v8.1 C-PHY v1.2 (`settle_clk_sel = 0`, `SD_TIME_CON1 = 0x34`, `SD_ANA_CON5 = 0x2200`, `SD_CRC_CON1 = 0x1501`)
      - `1`: low-speed settle clock (`settle_clk_sel = 1`, `PABLO_V10` `SD_ANA_CON5 = 0x2100`, `SD_TIME_CON1 = 0x34`)
      - `2`: alternate CDR / deskew (`settle_clk_sel = 0`, `SD_TIME_CON1 = 0x14`, `SD_DESKEW_CON0 = 1`, `SD_CRC_CON1 = 0x1500`)
      - `3`: low-speed settle clock + wide `SD_TIME_CON1 = 0x74` + `DESKEW_LEVEL = 0` (`CSIS_CMN_CTRL = 0x00200201`). -/
def camCsisCphySetSettle (csisIdx hsSettle calMode : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0
  let csisBase := csisLinkBase idx
  let phyBase  := mipiPhyBase idx
  if phyBase == 0 then return 0
  let m := calMode &&& 0x3

  -- 1. Assert `SYSREG_CSIS_RESET` low (overlay ports 4/6/8 include neighbors) BEFORE touching DCPHY!
  let rst0 ← hwRead32 sysregCsisReset
  let rstMask : UInt32 := csisRstMaskForPort idx
  let rstClrMask : UInt32 := 0xFFFFFFFF - rstMask
  hwWrite32 sysregCsisReset (rst0 &&& rstClrMask)
  delayMs 1

  -- 2. Re-program Group BIAS (C-PHY, Group 2 safe!) + DCPHY C-PHY lanes with `(hsSettle, calMode)`
  let biasBase := mipiPhyBiasBaseFor idx
  if biasBase != 0 then
    initMipiDcphyBiasV8 biasBase (mipiPhyGroupHasPll idx) true
  if idx == 4 then
    initFullCphyBlockCalV8 (mipiPhyBase 2) hsSettle m
    initFullCphyBlockCalV8 (mipiPhyBase 3) hsSettle m
    hwWrite32 ((mipiPhyBase 4) + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyCphyLaneCalV8 (mipiPhyBase 4) 0x0000 hsSettle m
    delayMs 1
  else if idx == 6 then
    initFullCphyBlockCalV8 (mipiPhyBase 5) hsSettle m
    hwWrite32 ((mipiPhyBase 6) + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyCphyLaneCalV8 (mipiPhyBase 6) 0x0000 hsSettle m
    delayMs 1
    initFullCphyBlockCalV8 (mipiPhyBase 7) hsSettle m
  else if idx == 8 then
    initFullCphyBlockCalV8 (mipiPhyBase 5) hsSettle m
    initFullCphyBlockCalV8 (mipiPhyBase 7) hsSettle m
    hwWrite32 ((mipiPhyBase 8) + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyCphyLaneCalV8 (mipiPhyBase 8) 0x0000 hsSettle m
    delayMs 1
  else if isFull4LanePhy idx then
    initFullCphyBlockCalV8 phyBase hsSettle m
  else
    hwWrite32 (phyBase + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyCphyLaneCalV8 phyBase 0x0000 hsSettle m
    delayMs 1

  -- 3. Release `SYSREG_CSIS_RESET` high so digital PPI SOT-sync FSM latches new `HS_SETTLE` / CDR!
  let rst1 ← hwRead32 sysregCsisReset
  hwWrite32 sysregCsisReset (rst1 ||| rstMask)
  delayMs 1

  -- 4. Re-arm `CSIS[csisIdx]` 3-trio C-PHY receiver & latch shadow registers
  let cmnRun : UInt32 := buildCphyCmnCtrl m
  hwWrite32 (csisBase + csisRegCmnCtrl)    0x00000002 -- SW_RESET
  delayMs 1
  hwWrite32 (csisBase + csisRegCmnCtrl)    0x00000000
  hwWrite32 (csisBase + csisRegIntMsk0)    0x01FFF1FF
  hwWrite32 (csisBase + csisRegIntMsk1)    0x0000007F
  hwWrite32 (csisBase + csisRegFsIntMsk)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFeIntMsk)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegDbgIntMsk)  0x0000FF00
  hwWrite32 (csisBase + csisRegFrmCntCh0)  0x00000000
  hwWrite32 (csisBase + csisRegIspCfgCh0)  (buildIspConfigCh0 0 csiDtRaw10)
  hwWrite32 (csisBase + csisRegIspResolCh0) (buildIspResolCh0 640 480)
  hwWrite32 (csisBase + csisRegDbgOptSuite) 0x00000000
  hwWrite32 (csisBase + csisRegUpdSdw)     0xFFFFFFFF
  hwWrite32 (csisBase + csisRegCmnCtrl)    (cmnRun &&& 0xFFFFFFFE)
  hwWrite32 (csisBase + csisRegPhyCmnCtrl) 0x0000001F
  hwWrite32 (csisBase + csisRegCmnCtrl)    cmnRun
  hwWrite32 (csisBase + csisRegUpdSdw)     0xFFFFFFFF

  -- 5. Clear all W1C latches AFTER re-enable so we capture strictly fresh post-tune frames!
  hwWrite32 (csisBase + csisRegIntSrc0)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegIntSrc1)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFsIntSrc)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFeIntSrc)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrLostFs)  0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrLostFe)  0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrVresol)  0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrHresol)  0xFFFFFFFF
  hwWrite32 (csisBase + csisRegLineEnd)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegDbgIntSrc)  0xFFFFFFFF

  -- 6. Wait 60 ms (~2.4 full frames at 40 FPS) and return live `silo_cam_csis_diag_port(csisIdx)`!
  delayMs 60
  camCsisDiagPort csisIdx

private def initFullDphyBlockTimedV8 (phyBase : UInt64) (hsSettle settleClkSel : UInt32) : BaseIO Unit := do
  hwWrite32 (phyBase + 0x0000) 0x00000000
  hwWrite32 (phyBase + 0x0100) 0x00000000
  hwWrite32 (phyBase + 0x0200) 0x00000000
  hwWrite32 (phyBase + 0x0300) 0x00000000
  hwWrite32 (phyBase + 0x0400) 0x00000000
  delayMs 1
  hwWrite32 (phyBase + 0x0004) 0x00003D40
  hwWrite32 (phyBase + 0x0008) 0x00000004
  hwWrite32 (phyBase + 0x000C) 0x0000A0F0
  hwWrite32 (phyBase + 0x0010) 0x00000002
  hwWrite32 (phyBase + 0x0014) 0x00008600
  hwWrite32 (phyBase + 0x0018) 0x00004000
  hwWrite32 (phyBase + 0x0030) 0x00000309
  hwWrite32 (phyBase + 0x0040) 0x00000001
  hwWrite32 (phyBase + 0x0000) 0x00000001
  initMipiDcphyDphyLaneClkV8 phyBase 0x0100 true  false hsSettle settleClkSel
  initMipiDcphyDphyLaneClkV8 phyBase 0x0200 true  false hsSettle settleClkSel
  initMipiDcphyDphyLaneClkV8 phyBase 0x0300 true  false hsSettle settleClkSel
  initMipiDcphyDphyLaneClkV8 phyBase 0x0400 false false hsSettle settleClkSel
  delayMs 1

/-- Live Exynos v8.1 4-lane D-PHY `(hsSettle, settleClkSel)` sweep helper for `CSIS[csisIdx]` (`1920x1080` RAW10). -/
def camCsisDphySetSettle (csisIdx hsSettle settleClkSel width height : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let idx := csisIdx.toUInt64
  if idx > 8 then return 0
  let csisBase := csisLinkBase idx
  let phyBase  := mipiPhyBase idx
  if phyBase == 0 then return 0
  let w : UInt64 := if width.toUInt64 == 0 then 1920 else width.toUInt64
  let h : UInt64 := if height.toUInt64 == 0 then 1080 else height.toUInt64

  let rst0 ← hwRead32 sysregCsisReset
  let rstMask : UInt32 := csisRstMaskForPort idx
  let rstClrMask : UInt32 := 0xFFFFFFFF - rstMask
  hwWrite32 sysregCsisReset (rst0 &&& rstClrMask)
  delayMs 1

  let biasBase := mipiPhyBiasBaseFor idx
  if biasBase != 0 then
    initMipiDcphyBiasV8 biasBase (mipiPhyGroupHasPll idx) false
  if idx == 4 then
    initFullDphyBlockTimedV8 (mipiPhyBase 2) hsSettle settleClkSel
    initFullDphyBlockTimedV8 (mipiPhyBase 3) hsSettle settleClkSel
    hwWrite32 ((mipiPhyBase 4) + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyDphyLaneClkV8 (mipiPhyBase 4) 0x0000 true false hsSettle settleClkSel
    delayMs 1
  else if idx == 6 then
    initFullDphyBlockTimedV8 (mipiPhyBase 5) hsSettle settleClkSel
    hwWrite32 ((mipiPhyBase 6) + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyDphyLaneClkV8 (mipiPhyBase 6) 0x0000 true false hsSettle settleClkSel
    delayMs 1
    initFullDphyBlockTimedV8 (mipiPhyBase 7) hsSettle settleClkSel
  else if idx == 8 then
    initFullDphyBlockTimedV8 (mipiPhyBase 5) hsSettle settleClkSel
    initFullDphyBlockTimedV8 (mipiPhyBase 7) hsSettle settleClkSel
    hwWrite32 ((mipiPhyBase 8) + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyDphyLaneClkV8 (mipiPhyBase 8) 0x0000 true false hsSettle settleClkSel
    delayMs 1
  else if isFull4LanePhy idx then
    initFullDphyBlockTimedV8 phyBase hsSettle settleClkSel
  else
    hwWrite32 (phyBase + 0x0000) 0x00000000
    delayMs 1
    initMipiDcphyDphyLaneClkV8 phyBase 0x0000 true false hsSettle settleClkSel
    delayMs 1

  let rst1 ← hwRead32 sysregCsisReset
  hwWrite32 sysregCsisReset (rst1 ||| rstMask)
  delayMs 1

  let cmnRun : UInt32 := buildCsisCmnCtrl 3 false
  hwWrite32 (csisBase + csisRegCmnCtrl)     0x00000002
  delayMs 1
  hwWrite32 (csisBase + csisRegCmnCtrl)     0x00000000
  hwWrite32 (csisBase + csisRegIntMsk0)     0x01FFF1FF
  hwWrite32 (csisBase + csisRegIntMsk1)     0x0000007F
  hwWrite32 (csisBase + csisRegFsIntMsk)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFeIntMsk)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegDbgIntMsk)   0x0000FF00
  hwWrite32 (csisBase + csisRegFrmCntCh0)   0x00000000
  hwWrite32 (csisBase + csisRegIspCfgCh0)   (buildIspConfigCh0 0 csiDtRaw10)
  hwWrite32 (csisBase + csisRegIspResolCh0) (buildIspResolCh0 w h)
  hwWrite32 (csisBase + csisRegDbgOptSuite)  0x00000000
  hwWrite32 (csisBase + csisRegUpdSdw)      0xFFFFFFFF
  hwWrite32 (csisBase + csisRegCmnCtrl)     (cmnRun &&& 0xFFFFFFFE)
  hwWrite32 (csisBase + csisRegPhyCmnCtrl)  0x0000001F
  hwWrite32 (csisBase + csisRegCmnCtrl)     cmnRun
  hwWrite32 (csisBase + csisRegUpdSdw)      0xFFFFFFFF
  hwWrite32 (csisBase + csisRegIntSrc0)     0xFFFFFFFF
  hwWrite32 (csisBase + csisRegIntSrc1)     0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFsIntSrc)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegFeIntSrc)    0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrLostFs)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrLostFe)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrVresol)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegErrHresol)   0xFFFFFFFF
  hwWrite32 (csisBase + csisRegLineEnd)     0xFFFFFFFF
  hwWrite32 (csisBase + csisRegDbgIntSrc)   0xFFFFFFFF
  delayMs 60
  camCsisDiagPort csisIdx

/-- `pd_ispfe`- and safety-bounds-guarded 32-bit write inside writable `BLK_ISPFE` sub-blocks
    (`SYSREG_ISPFE 0x1C020000..0x1C02FFFC`, `CSIS0..11`/`MIPI DCPHY 0x1C040000..0x1C103FFC`,
    and `ISPFE`/`CSIS_CORE`/`FC`/`LMP`/`PDMA 0x1C300000..0x1C395FFC`).
    Strictly REFUSES `CMU_ISPFE`/`D_TZPC`, `S2MPU_S0/S1/S2_ISPFE`, and unmapped `0x1C200000..0x1C2FFFFC`!
    Returns `0` on OK, `0xE0` if `pd_ispfe` is OFF, or `0xE1` if `addr` is refused/unaligned. -/
def camCsisWriteReg (addr val : UInt32) : BaseIO UInt32 := do
  let on ← isIspfePoweredOn
  if !on then return 0xE0
  let a := addr.toUInt64
  if !isSafeIspfeWriteAddr a then return 0xE1
  hwWrite32 a val
  return 0

/-- `pd_ispfe`-guarded hardware block mapper: scans up to `countWords` (capped at `4096` = 16 KiB)
    consecutive 32-bit registers starting at `startAddr` inside verbatim writable `BLK_ISPFE` windows,
    stopping automatically at any window boundary.
    Returns `0` safely if `pd_ispfe` is OFF or `startAddr` is invalid, otherwise:
      `(nonZeroCount <<< 32) | firstNonZeroAddr`. -/
def camCsisFindNonZeroRange (startAddr countWords : UInt32) : BaseIO UInt64 := do
  let on ← isIspfePoweredOn
  if !on then return 0
  let start64 := startAddr.toUInt64
  if !isSafeIspfeWriteAddr start64 then return 0
  let nWords : UInt64 :=
    if countWords.toUInt64 > 4096 then 4096 else countWords.toUInt64
  scanNonZeroLoop start64 nWords 0 0


def selfTestCameraCsis (scratchBase : UInt64) : BaseIO Bool := do
  let w0 := buildCamDmaSmptWord 2 140 camDefaultDmaBase camDefaultDmaSize
  let w1 := buildCamDmaSmptWord 2 139 camDefaultDmaBase camDefaultDmaSize
  let ok :=
    isValidCamDmaCage camDefaultDmaBase camDefaultDmaSize &&
    !isValidCamDmaCage 0x84000000 0x00400000 &&
    !isValidCamDmaCage 0x84200000 0x00400000 &&
    !isValidCamDmaCage trustyDmaStart 0x00200000 &&
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84600000 == 3 &&
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84DFFFFF == 3 &&
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x845FFFFF == 0 &&
    evalCamDmaProt camDefaultDmaBase camDefaultDmaSize 0x84E00000 == 0 &&
    w0 == 0xDDDDDDDD && w1 == 0x11111111
  SiloEl2.Console.puts scratchBase "QEMU CamCsis    : "
  if ok then SiloEl2.Console.println scratchBase "PASS (S2MPU-0x84600000/CSIS-v8)"
  else SiloEl2.Console.println scratchBase "FAIL"
  return ok

end CameraCsis

end SiloEl2
