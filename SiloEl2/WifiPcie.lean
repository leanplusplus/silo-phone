import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.WifiS2mpu

/-! Pure Lean 4 Tensor G4 `pcie_1` (`BLK_HSI2`) + Broadcom `BCM4390` Wi-Fi 7 & IPC v9 MsgBuf/Flowring Driver.

Targets Tensor G4 `pcie_1: pcie@13120000` (`BLK_HSI2 PCIE_GEN3A_1`) + Broadcom `BCM4390` (`14E4:4438`).
- Uses linear (`@*`) `Hal.Pcie1Bus` (`Hal.mkPcie1Bus`) and `Hal.BcmBarWin` capability tokens
  and passes `@& Hal.Pcie1Bus` / `@& Hal.BcmBarWin` / `@& Hal.S2mpuWindow` to helpers.
- Uses ONLY `Hal.rd32`/`wr32`/`dcacheCivac`/`delayMs`/`smc4Allowlisted` and `Hal` memory primitives
  (zero new `@[extern]`).
- Gates ALL PCIe1 / PMU / CMU / GPIO / BCM4390 MMIO and SMC operations on `!isQemuVirt`.
- Provides `WifiPcie.selfTestWifiPcie (scratchBase : UInt64) : BaseIO Bool` for QEMU + HW verification.
-/

namespace SiloEl2

namespace WifiPcie

/-! ## 1. Verified Tensor G4 (`zumapro` / `komodo`) Physical Addresses & Registers -/

-- Always-on PMU, CMU_HSI2, SYSREG_HSI2, GPIO_HSI2, S2MPU_HSI2
def smcCmdPrivReg       : UInt64 := 0x82000504
def pmuPcie1PhyCtrl     : UInt64 := 0x15463EC8 -- PMU_ALIVE + 0x3EC8 (bit 0 = release, bit 10 = 0x400)

def cmuHsi2Base         : UInt64 := 0x13000000
def cmuHsi2PcieUserMux  : UInt64 := 0x13000620 -- PLL_CON0_MUX_CLKCMU_HSI2_PCIE_USER
def cmuGatPhyRefclk     : UInt64 := 0x1300201C
def cmuGatPhyTmApb      : UInt64 := 0x13002020
def cmuGatDbiAclk       : UInt64 := 0x13002088
def cmuGatMstrAclk      : UInt64 := 0x1300208C
def cmuGatSlvAclk       : UInt64 := 0x13002090
def cmuGatDriverApb     : UInt64 := 0x13002094
def cmuGatUdbgApb       : UInt64 := 0x13002098
def cmuGatPipePalApb    : UInt64 := 0x1300209C
def cmuGatQeAclk        : UInt64 := 0x130020BC
def cmuGatQePclk        : UInt64 := 0x130020C0
def cmuGatUascDbiAclk   : UInt64 := 0x130020EC
def cmuGatUascDbiPclk   : UInt64 := 0x130020F0
def cmuGatUascSlvAclk   : UInt64 := 0x130020F4
def cmuGatUascSlvPclk   : UInt64 := 0x130020F8
def cmuQchRef           : UInt64 := 0x13003000
def cmuQchApb           : UInt64 := 0x13003058
def cmuQchAxi           : UInt64 := 0x13003060
def cmuQchDbg           : UInt64 := 0x13003068
def cmuQchPcsApb        : UInt64 := 0x1300306C
def cmuQchPmaApb        : UInt64 := 0x13003070
def cmuQchUdbg          : UInt64 := 0x13003074
def cmuQchQe            : UInt64 := 0x13003088

def sysregHsi2Base      : UInt64 := 0x13020000
def sysregHsi2Sharable  : UInt64 := 0x13020730

def gpioGph3Con         : UInt64 := 0x13040000 -- pinctrl_9@13040000 (`gph3` bank +0x00)
def gpioGph3Dat         : UInt64 := 0x13040004
def gpioGph3Pud         : UInt64 := 0x13040008
def gpioGph3Drv         : UInt64 := 0x1304000C

-- PCIe1 Controller & PHY Sub-Blocks (`zumapro-pcie.dtsi`)
def pcie1ElbiBase       : UInt64 := 0x13120000 -- size 0x2000
def pcie1SocBase        : UInt64 := 0x13130000 -- size 0x5000
def pcie1PcsBase        : UInt64 := 0x13140000 -- size 0x5000
def pcie1UdbgBase       : UInt64 := 0x13150000 -- size 0xD000
def pcie1PhyBase        : UInt64 := 0x13160000 -- size 0x3000
def pcie1DbiBase        : UInt64 := 0x13400000 -- size 0x381000
def pcie1IatuOb0Off     : UInt64 := 0x00300000 -- DBI + 0x300000
def pcie1IatuOb1Off     : UInt64 := 0x00300200 -- DBI + 0x300200
def pcie1IatuOb2Off     : UInt64 := 0x00300400 -- DBI + 0x300400
def pcie1IatuOb0Base    : UInt64 := 0x13700000
def pcie1IatuOb1Base    : UInt64 := 0x13700200
def pcie1IatuOb2Base    : UInt64 := 0x13700400
def pcie1Cfg0Base       : UInt64 := 0x60FFE000 -- size 0x2000 (CFG0 outbound window)
def pcie1Cfg0Limit      : UInt64 := 0x60FFFFFF

@[inline] def mkStallionPcie1Bus (_ : Unit := ()) : @* Hal.Pcie1Bus :=
  Hal.mintTensorG4Pcie1Bus ()

@[inline] def mkBcmBarWin? (bus : @& Hal.Pcie1Bus) (pcie2Core : UInt64) : Option (@* Hal.BcmBarWin) :=
  Hal.mintBcmBarWin? bus pcie2Core

-- ELBI Register Offsets (`pcie-exynos-rc.h`)
def elbiAppLtssmEnable  : UInt64 := 0x0054
def elbiAppXferPending  : UInt64 := 0x0074
def elbiDeviceType      : UInt64 := 0x0080 -- 0x4 = Root Complex
def elbiRdlhLinkup      : UInt64 := 0x02C8 -- bits [5:0] = LTSSM state (`0x11` = S_L0)
def elbiPmDstate        : UInt64 := 0x02E8
def elbiLinkdownRstSel  : UInt64 := 0x03A0
def elbiSoftReset       : UInt64 := 0x03A4
def elbiQchSel          : UInt64 := 0x03A8
def elbiAppReqExitL1    : UInt64 := 0x03BC
def elbiSlvPendSelNak   : UInt64 := 0x03D8
def elbiMstrPendSelNak  : UInt64 := 0x0474
def elbiDbiL1ExitDis    : UInt64 := 0x1078
def elbiPmaRst0         : UInt64 := 0x1400
def elbiPmaRst1         : UInt64 := 0x1404
def elbiPmaRst2         : UInt64 := 0x1408

-- DWC RC DBI Offsets
def dbiVendorDeviceId   : UInt64 := 0x0000
def dbiCommand          : UInt64 := 0x0004
def dbiBusNumbers       : UInt64 := 0x0018
def dbiDevCtl           : UInt64 := 0x0078 -- RC PCIe DEV_CTL (MPS[7:5], MRRS[14:12])
def dbiLinkCap          : UInt64 := 0x007C
def dbiLinkCtrlStat     : UInt64 := 0x0080 -- PCIE_LINK_CTRL_STAT ([19:16] = negotiated speed)
def dbiLinkCtrl2        : UInt64 := 0x00A0 -- PCIE_LINK_CTRL2_STAT2 ([3:0] = target speed)
def epDevCtlDefault     : UInt64 := 0x00B4 -- BCM4390 EP PCIe DEV_CTL fallback
def dbiPortLinkCtrl     : UInt64 := 0x0710
def dbiLinkWidthSpeed   : UInt64 := 0x080C -- bit 17 = DIRECT_SPEED_CHANGE_ENABLE (0x20000)
def dbiGen3EqCtrl       : UInt64 := 0x0890 -- 0x12000 = EQ off
def dbiMiscControl      : UInt64 := 0x08BC -- bit 0 = DBI_RO_WR_EN
def directSpeedChangeBit  : UInt32 := 0x00020000
def directSpeedChangeMask : UInt32 := 0xFFFDFFFF
def pciExpDevCtlMpsMask   : UInt32 := 0x000000E0 -- bits [7:5]
def pciExpDevCtlMrrsMask  : UInt32 := 0x00007000 -- bits [14:12]
def pcieTargetMpsCode     : UInt32 := 1          -- 256 B MPS
def pcieTargetMrrsCode    : UInt32 := 4          -- 2048 B MRRS (512..4096 B range)

initialize pcie1LinkSpeedRef : IO.Ref UInt32 ← IO.mkRef 1
initialize pcie1MpsMrrsRef   : IO.Ref UInt32 ← IO.mkRef 0

/-- Extracts negotiated PCIe link speed (`1=Gen1, 2=Gen2, 3=Gen3`) from `PCIE_LINK_CTRL_STAT (+0x80)[19:16]`. -/
@[inline] def decodeCurrentLinkSpeed (lnkCtrlStat : UInt32) : UInt32 :=
  (lnkCtrlStat >>> 16) &&& 0xF

/-- Pure helper updating `DEV_CTL` `MPS[7:5]` (capped to common RC/EP `DEVCAP[2:0]`) and `MRRS[14:12]`. -/
@[inline] def applyMpsMrrsDevCtl (devCtl mpsCode mrrsCode : UInt32) : UInt32 :=
  let clr := devCtl &&& (~~~(pciExpDevCtlMpsMask ||| pciExpDevCtlMrrsMask))
  clr ||| ((mpsCode &&& 0x7) <<< 5) ||| ((mrrsCode &&& 0x7) <<< 12)

/-- Selects common safe `MPS` (`min(target, rcMax, epMax)`) and clamps `MRRS` to `0..5`. -/
@[inline] def selectCommonMpsMrrs (rcDevCap epDevCap wantMps wantMrrs : UInt32) : UInt32 × UInt32 :=
  let rcMax := rcDevCap &&& 0x7
  let epMax := epDevCap &&& 0x7
  let m1 := if rcMax < wantMps then rcMax else wantMps
  let mps := if epMax < m1 then epMax else m1
  let mrrs := if wantMrrs > 5 then 5 else wantMrrs
  (mps, mrrs)

def getNegotiatedLinkSpeed : BaseIO UInt32 := pcie1LinkSpeedRef.get
def getConfiguredMpsMrrs : BaseIO UInt32 := pcie1MpsMrrsRef.get

-- Unrolled iATU Outbound Region Offsets
def iatuCr1             : UInt64 := 0x0000
def iatuCr2             : UInt64 := 0x0004
def iatuLowerBase       : UInt64 := 0x0008
def iatuUpperBase       : UInt64 := 0x000C
def iatuLimit           : UInt64 := 0x0010
def iatuLowerTarget     : UInt64 := 0x0014
def iatuUpperTarget     : UInt64 := 0x0018

-- PCIe Protocol & BAR Constants
def ltssmStateMask      : UInt64 := 0x003F
def ltssmStateL0        : UInt64 := 0x0011 -- S_L0
def iatuTypeMem         : UInt64 := 0x0000
def iatuTypeCfg0        : UInt64 := 0x0004
def iatuEnableBit       : UInt64 := 0x80000000
def pciVidBroadcom      : UInt64 := 0x14E4
def pciDidBcm4390a      : UInt64 := 0x4441
def pciDidBcm4390b      : UInt64 := 0x4390

def pcie1Bar0BaseStd    : UInt64 := 0x60000000
def pcie1Bar0BaseHi     : UInt64 := 0x60800000
def pcie1Bar2Base4M     : UInt64 := 0x60400000
def pcie1Bar2Base8M     : UInt64 := 0x60000000

-- PCIe Endpoint Config Space Offsets
def pciCfgCommand       : UInt64 := 0x0004
def pciCfgBar0Lo        : UInt64 := 0x0010
def pciCfgBar0Hi        : UInt64 := 0x0014
def pciCfgBar2Lo        : UInt64 := 0x0018
def pciCfgBar2Hi        : UInt64 := 0x001C
def pciCfgPmCap         : UInt64 := 0x0048
def pciCfgPmCsr         : UInt64 := 0x004C
def pciCfgBar0Win       : UInt64 := 0x0080
def pciCfgBar1Win       : UInt64 := 0x0084
def pciCfgBar2Win       : UInt64 := 0x008C
def pciCfgBar0Win2      : UInt64 := 0x00AC

-- Bring-up Stage Codes
def stageOkLinkCfg0     : UInt64 := 0x07
def stageErrHsi2Offline : UInt64 := 0xE1
def stageErrPmuIsol     : UInt64 := 0xE2
def stageErrExtPllLock  : UInt64 := 0xE3
def stageErrPmaPllLock  : UInt64 := 0xE4
def stageErrLinkTimeout : UInt64 := 0xE6
def stageErrIatuTimeout : UInt64 := 0xE7

-- GPH3 GPIO Pin Bitmasks
def gph3BitPerst        : UInt64 := 0x01
def gph3BitClkreq       : UInt64 := 0x02
def gph3BitWlRegOn      : UInt64 := 0x10
def gph3BitWlDevWake    : UInt64 := 0x20

-- Broadcom AXI Backplane, ChipCommon, BOOKER NCI & SysMem Constants
def bcmSiEnumBase       : UInt64 := 0x18000000
def bcmChipId4390       : UInt64 := 0x4390
def bcmDid4390D11be     : UInt64 := 0x4438
def bcmChipId4383       : UInt64 := 0x4383
def bcmDid4383D11ax     : UInt64 := 0x4449
def bcm4383RamBase      : UInt64 := 0x006E0000
def bcm4390RamBase      : UInt64 := 0x002A0000
def bcm4390RamSize      : UInt64 := 0x00320000
def bcm4390RamEnd       : UInt64 := 0x005C0000
def bcmBar2WinSize      : UInt64 := 0x00400000

def bcmCcRegChipId      : UInt64 := 0x0000
def bcmCcRegCaps        : UInt64 := 0x0004
def bcmCcRegChipStatus  : UInt64 := 0x002C
def bcmCcRegEromPtr     : UInt64 := 0x00FC

def bcmCoreChipCommon   : UInt64 := 0x800
def bcmCoreSocRam       : UInt64 := 0x80E
def bcmCoreD11          : UInt64 := 0x812
def bcmCorePcie2        : UInt64 := 0x83C
def bcmCoreArmCr4       : UInt64 := 0x83E
def bcmCoreArmCa7       : UInt64 := 0x847
def bcmCoreSysMem       : UInt64 := 0x849

def bcmArmCr4CoreCap    : UInt64 := 0x0004
def bcmArmCr4BankIdx    : UInt64 := 0x0040
def bcmArmCr4BankInfo   : UInt64 := 0x0044

def bcmAidmpIoCtrl      : UInt64 := 0x0408
def bcmAidmpResetCtrl   : UInt64 := 0x0800
def bcmAidmpResetStatus : UInt64 := 0x0804
def bcmNciIdmResetCtrl  : UInt64 := 0x0140
def bcmNciIdmResetEntry : UInt64 := 0x0001
def bcmNciDmpCtrlOff    : UInt64 := 0x0008
def bcmPcie2DarIntStat  : UInt64 := 0x0A10
def bcmPcie2DarH2dDb0   : UInt64 := 0x0A20
def bcmPcie2DarMboxInt  : UInt64 := 0x0A68
def bcmPcie2DarSecStat  : UInt64 := 0x0A74
def bcmDarSecSbootMask  : UInt64 := 0x0002
def bcmSociNci          : UInt64 := 0x0006
def bcmSicfClockEn      : UInt64 := 0x0001
def bcmSicfFgc          : UInt64 := 0x0002
def bcmSicfCpuHalt      : UInt64 := 0x0020

def bcmSysMemCoreInfo   : UInt64 := 0x0000
def bcmSysMemBankIdx    : UInt64 := 0x0010
def bcmSysMemBankInfo   : UInt64 := 0x0040
def bcmFwpkgMagic0      : UInt64 := 0xDEAD2BAD
def bcmFwpkgMagic1      : UInt64 := 0xFEE1DEAD
def bcmRtlvRngSig       : UInt64 := 0xFEEDC0DE
def bcmRtlvFwSig        : UInt64 := 0xFEEDFE51
def bcmRtlvMemMap       : UInt64 := 0xFEEDFE53
def bcmRtlvStatus       : UInt64 := 0xFEEDFE54
def bcmRtlvEnd          : UInt64 := 0xFEED0E2D
def bcmBlHeapGap        : UInt64 := 0x00001000
def bcmBlHeapSize       : UInt64 := 0x00010000

-- Broadcom IPC v9 MsgBuf & Flowring Constants (`bcmmsgbuf.h` / `bcmpcie.h`)
def okBit                      : UInt64 := (1 : UInt64) <<< 63
def msgTypeFlowRingCreate      : UInt64 := 0x03
def msgTypeFlowRingCreateCmplt : UInt64 := 0x04
def msgTypeFlowRingDelete      : UInt64 := 0x05
def msgTypeFlowRingDeleteCmplt : UInt64 := 0x06
def msgTypeTxPost              : UInt64 := 0x0F
def msgTypeTxStatus            : UInt64 := 0x10
def msgTypeRxBufPost           : UInt64 := 0x11
def msgTypeRxCmplt             : UInt64 := 0x12

def h2dRingCtrlSubmit          : UInt64 := 0
def h2dRingRxPost              : UInt64 := 1
def h2dCommonMsgRings          : UInt64 := 2
def flowRingFirstId            : UInt64 := 2
def d2hRingCtrlCmpltIdx        : UInt64 := 0
def d2hRingTxCmpltIdx          : UInt64 := 1
def d2hRingRxCmpltIdx          : UInt64 := 2

def rxPostItemSize             : UInt64 := 32
def flowCreateReqItemSize      : UInt64 := 40
def flowCreateRespItemSize     : UInt64 := 24
def txPostBaseItemSize         : UInt64 := 48
def txCmpltItemSize            : UInt64 := 24
def rxCmpltItemSize            : UInt64 := 40

def ethHdrLen                  : UInt64 := 14
def pktFlagFrame8023           : UInt64 := 0x01
def pktFlagFrame80211          : UInt64 := 0x02

-- `host_rxbuf_post_t` (32 B)
def rxpOffMsgType              : UInt64 := 0x00
def rxpOffReqId                : UInt64 := 0x04
def rxpOffMetaLen              : UInt64 := 0x08
def rxpOffDataLen              : UInt64 := 0x0A
def rxpOffRsvd                 : UInt64 := 0x0C
def rxpOffMetaAddr             : UInt64 := 0x10
def rxpOffDataAddr             : UInt64 := 0x18

-- `tx_flowring_create_request_t` (40 B)
def flcOffMsgType              : UInt64 := 0x00
def flcOffReqId                : UInt64 := 0x04
def flcOffDa                   : UInt64 := 0x08
def flcOffSa                   : UInt64 := 0x0E
def flcOffTid                  : UInt64 := 0x14
def flcOffIfFlags              : UInt64 := 0x15
def flcOffFlowId               : UInt64 := 0x16
def flcOffTc                   : UInt64 := 0x18
def flcOffPrioMask             : UInt64 := 0x19
def flcOffIntVec               : UInt64 := 0x1A
def flcOffMaxItems             : UInt64 := 0x1C
def flcOffLenItem              : UInt64 := 0x1E
def flcOffRingPtr              : UInt64 := 0x20

-- `ring_create_response_t` (24 B)
def flrOffMsgType              : UInt64 := 0x00
def flrOffReqId                : UInt64 := 0x04
def flrOffStatus               : UInt64 := 0x08
def flrOffFlowId               : UInt64 := 0x0A
def flrOffMarker               : UInt64 := 0x14

-- `host_txbuf_post_v1_t` (48 B)
def txpOffMsgType              : UInt64 := 0x00
def txpOffReqId                : UInt64 := 0x04
def txpOffTxHdr                : UInt64 := 0x08
def txpOffFlags                : UInt64 := 0x16
def txpOffSegCnt               : UInt64 := 0x17
def txpOffMetaAddr             : UInt64 := 0x18
def txpOffDataAddr             : UInt64 := 0x20
def txpOffMetaLen              : UInt64 := 0x28
def txpOffDataLen              : UInt64 := 0x2A
def txpOffExtFlags             : UInt64 := 0x2C

-- `host_rxbuf_cmpl_t` (40 B)
def rxcOffMsgType              : UInt64 := 0x00
def rxcOffReqId                : UInt64 := 0x04
def rxcOffComplStatus          : UInt64 := 0x08
def rxcOffComplRingId          : UInt64 := 0x0A
def rxcOffMetaLen              : UInt64 := 0x0C
def rxcOffDataLen              : UInt64 := 0x0E
def rxcOffDataOffset           : UInt64 := 0x10
def rxcOffFlags                : UInt64 := 0x12
def rxcOffRxStatus0            : UInt64 := 0x14
def rxcOffRxStatus1            : UInt64 := 0x18

-- `host_txbuf_cmpl_t` (24 B)
def txcOffMsgType              : UInt64 := 0x00
def txcOffReqId                : UInt64 := 0x04
def txcOffStatus               : UInt64 := 0x08
def txcOffFlowId               : UInt64 := 0x0A
def txcOffTxStatus             : UInt64 := 0x0E

-- Data-plane DMA regions inside 2 MiB Wi-Fi cage
def wifiLiveDmaBase            : UInt64 := 0x84000000
def wifiLiveDmaSize            : UInt64 := 0x00200000
def msgBufUsedEndOff           : UInt64 := 0x00032000
def flowRing0Off               : UInt64 := 0x00032000
def flowRing1Off               : UInt64 := 0x00033000
def txDataPoolOff              : UInt64 := 0x00034000
def txDataPoolSize             : UInt64 := 0x00020000
def rxDataPoolOff              : UInt64 := 0x00012000

/-! ## 2. Pure Address, BAR, EROM, NVRAM/rTLV & Flowring Helpers -/

def isValidPcie1MmioAddr (addr : UInt64) : Bool :=
  if (addr &&& 3) != 0 then false
  else if addr == pmuPcie1PhyCtrl then true
  else if addr >= cmuHsi2Base && addr <= cmuHsi2Base + 0x3FFC then true
  else if addr >= sysregHsi2Base && addr <= sysregHsi2Base + 0x1FFC then true
  else if addr >= gpioGph3Con && addr <= gpioGph3Con + 0x0FFC then true
  else if addr >= pcie1ElbiBase && addr <= pcie1ElbiBase + 0x1FFC then true
  else if addr >= pcie1SocBase && addr <= pcie1SocBase + 0x4FFC then true
  else if addr >= pcie1PcsBase && addr <= pcie1PcsBase + 0x4FFC then true
  else if addr >= pcie1UdbgBase && addr <= pcie1UdbgBase + 0xCFFC then true
  else if addr >= pcie1PhyBase && addr <= pcie1PhyBase + 0x2FFC then true
  else if addr >= WifiS2mpu.s2mpuHsi2Base && addr <= WifiS2mpu.s2mpuHsi2Base + 0xFFFC then true
  else if addr >= pcie1DbiBase && addr <= pcie1DbiBase + 0x0FFC then true
  else if addr >= pcie1IatuOb0Base && addr <= pcie1IatuOb0Base + 0x0FFC then true
  else if addr >= 0x60000000 && addr <= 0x60FBFFFC then true
  else if addr >= pcie1Cfg0Base && addr <= pcie1Cfg0Base + 0x1FFC then true
  else false

def packIatuBdf (bus dev func : UInt64) : UInt64 :=
  ((bus &&& 0xFF) <<< 24) ||| ((dev &&& 0x1F) <<< 19) ||| ((func &&& 0x7) <<< 16)

def packIatuCr1 (atuType : UInt64) : UInt64 := atuType &&& 0x1F

def packIatuCr2 (enable : Bool) : UInt64 := if enable then iatuEnableBit else 0

def decodePciVid (idWord : UInt64) : UInt64 := idWord &&& 0xFFFF
def decodePciDid (idWord : UInt64) : UInt64 := (idWord >>> 16) &&& 0xFFFF

def isBroadcomWifiId (idWord : UInt64) : Bool :=
  let vid := decodePciVid idWord
  let did := decodePciDid idWord
  vid == pciVidBroadcom && did != 0 && did != 0xFFFF

def packWifiDiagWord (stage ltssm vid did : UInt64) : UInt64 :=
  ((stage &&& 0xFF) <<< 56) |||
  ((ltssm &&& 0xFF) <<< 48) |||
  ((did &&& 0xFFFF) <<< 16) |||
  (vid &&& 0xFFFF)

def barMaskToSizeLog2 (mask : UInt64) : UInt64 :=
  let m := mask &&& 0xFFFFFFF0
  if m == 0 || m == 0xFFFFFFF0 then 0
  else if (m &&& 0x00001000) != 0 then 12
  else if (m &&& 0x00002000) != 0 then 13
  else if (m &&& 0x00004000) != 0 then 14
  else if (m &&& 0x00008000) != 0 then 15
  else if (m &&& 0x00010000) != 0 then 16
  else if (m &&& 0x00020000) != 0 then 17
  else if (m &&& 0x00040000) != 0 then 18
  else if (m &&& 0x00080000) != 0 then 19
  else if (m &&& 0x00100000) != 0 then 20
  else if (m &&& 0x00200000) != 0 then 21
  else if (m &&& 0x00400000) != 0 then 22
  else if (m &&& 0x00800000) != 0 then 23
  else 0

def bar0AlignedBase (bar2SizeLog2 : UInt64) : UInt64 :=
  if bar2SizeLog2 == 23 then pcie1Bar0BaseHi else pcie1Bar0BaseStd

def bar2AlignedBase (bar2SizeLog2 : UInt64) : UInt64 :=
  if bar2SizeLog2 == 23 then pcie1Bar2Base8M else pcie1Bar2Base4M

def barWindowLimit (base sizeLog2 : UInt64) : UInt64 :=
  let lg := if sizeLog2 < 12 then 12 else if sizeLog2 > 23 then 23 else sizeLog2
  base + (((1 : UInt64) <<< lg) - 1)

def decodeChipId (ccChipId : UInt64) : UInt64 := ccChipId &&& 0xFFFF
def decodeChipRev (ccChipId : UInt64) : UInt64 := (ccChipId >>> 16) &&& 0xF
def decodeChipPkg (ccChipId : UInt64) : UInt64 := (ccChipId >>> 20) &&& 0xF
def decodeChipType (ccChipId : UInt64) : UInt64 := (ccChipId >>> 28) &&& 0xF

def nciOobrBase (erom2Ptr : UInt64) : UInt64 := erom2Ptr &&& 0xFFFFE000
def nciErom1Base (erom2Ptr : UInt64) : UInt64 := erom2Ptr &&& 0xFFFFF000
def nciNodePtr (desc0 : UInt64) : UInt64 := desc0 &&& 0xFFFFFFF8
def nciNodeType (desc0 : UInt64) : UInt64 := desc0 &&& 0x7
def nciWordOffset (desc1 : UInt64) : UInt64 := (desc1 >>> 28) &&& 0xF
def nciCoreTypeErom1 (desc1 : UInt64) : Bool := ((desc1 >>> 27) &&& 1) != 0
def nciIsMaster (desc1 : UInt64) : Bool := ((desc1 >>> 26) &&& 1) != 0
def nciCoreInfoOff (desc1 : UInt64) : UInt64 := desc1 &&& 0x1FFF
def nciDecodeCoreId (coreInfo : UInt64) : UInt64 :=
  let c := coreInfo &&& 0xFFF
  if c < 0xFF then c ||| 0x800 else c
def nciSlaveBase (adesc : UInt64) : UInt64 := adesc &&& 0xFFFFFF00
def nciSlaveSize (adesc : UInt64) : UInt64 := (1 : UInt64) <<< ((adesc &&& 0x1F) + 8)
def nciNextDescAddr (curAddr desc1 : UInt64) : UInt64 :=
  (curAddr + (4 : UInt64)) + ((nciWordOffset desc1) <<< (2 : UInt64))

def isValidSharedAddr (sharedAddr tcmSize : UInt64) : Bool :=
  sharedAddr != 0 && sharedAddr != 0xFFFFFFFF &&
  (sharedAddr &&& 3) == 0 && sharedAddr < tcmSize

def isValidSharedAddrInRange (sharedAddr ramBase ramEnd nvramToken : UInt64) : Bool :=
  sharedAddr != 0 && sharedAddr != 0xFFFFFFFF &&
  sharedAddr != nvramToken &&
  (sharedAddr &&& 3) == 0 &&
  sharedAddr >= ramBase && sharedAddr < ramEnd

def sysmemRomBanks (coreInfo coreRev : UInt64) : UInt64 :=
  if coreRev >= 12 then (coreInfo >>> 24) &&& 0xFF else (coreInfo >>> 5) &&& 0x1F
def sysmemRamBanks (coreInfo coreRev : UInt64) : UInt64 :=
  if coreRev >= 12 then (coreInfo >>> 16) &&& 0xFF else coreInfo &&& 0x1F
def sysmemBankBytes (bankInfo : UInt64) : UInt64 :=
  ((bankInfo &&& 0x7F) + 1) <<< 13

def armCr4BankBytes (bankInfo : UInt64) : UInt64 :=
  let shift : UInt64 := if (bankInfo &&& 0x200) != 0 then 10 else 13
  ((bankInfo &&& 0xFF) + 1) <<< shift

def bar2BpWindow (bpAddr : UInt64) : UInt64 := bpAddr &&& 0xFFC00000
def bar2WinOffset (bpAddr : UInt64) : UInt64 := bpAddr &&& 0x003FFFFF

def bcmRoundUp4 (n : UInt64) : UInt64 := (n + 3) &&& 0xFFFFFFFC

def bcmNvramToken (nvramBytes : UInt64) : UInt64 :=
  let words := ((nvramBytes + 3) >>> 2) &&& 0xFFFF
  (((words ^^^ 0xFFFF) &&& 0xFFFF) <<< 16) ||| words

def bcmRtlvLenWord (rtlvType byteLen : UInt64) : UInt64 :=
  let aligned := (bcmRoundUp4 byteLen) &&& 0xFFFF
  if rtlvType == bcmRtlvRngSig then aligned
  else (((aligned ^^^ 0xFFFF) &&& 0xFFFF) <<< 16) ||| aligned

def bcmNvramStep (state byte : UInt64) : UInt64 :=
  let b := byte &&& 0xFF
  if b == 0 then
    if state == 1 then ((1 : UInt64) <<< 32) else 0
  else if state == 2 then
    if b == 10 || b == 13 then 0 else 2
  else if state == 0 then
    if b == 35 then 2
    else if b == 10 || b == 13 || b == 32 || b == 9 then 0
    else ((1 : UInt64) <<< 32) ||| (b <<< 8) ||| 1
  else
    if b == 10 || b == 13 then ((1 : UInt64) <<< 32)
    else ((1 : UInt64) <<< 32) ||| (b <<< 8) ||| 1

def bcmFwpkgCheckHdr (magic0 magic1 ver pkgLen fileSize : UInt64) : Bool :=
  magic0 == bcmFwpkgMagic0 && magic1 == bcmFwpkgMagic1 &&
  ver == 1 && fileSize >= 20 && pkgLen <= fileSize

def eromIsEnd (ent : UInt64) : Bool := (ent &&& 0xF) == 0xF
def eromIsValidCi (ent : UInt64) : Bool := (ent &&& 0xF) == 0x1
def eromCiCoreId (cia : UInt64) : UInt64 := (cia >>> 8) &&& 0xFFF
def eromIsValidAddr (ent : UInt64) : Bool := (ent &&& 0x7) == 0x5
def eromAddrBase (asd : UInt64) : UInt64 := asd &&& 0xFFFFF000
def eromAddrType (asd : UInt64) : UInt64 := asd &&& 0xC0
def eromAddrHasSizeDesc (asd : UInt64) : Bool := (asd &&& 0x30) == 0x30
def eromAddrIs64 (asd : UInt64) : Bool := (asd &&& 0x08) != 0

def flowDoorbellWord (ringIdx wIdx : UInt64) : UInt64 :=
  (0xFF000000 : UInt64) ||| ((ringIdx &&& 0xFF) <<< 16) ||| (wIdx &&& 0xFFFF)

@[inline] def flowDoorbellWord32 (ringIdx wIdx : UInt32) : UInt32 :=
  (flowDoorbellWord ringIdx.toUInt64 wIdx.toUInt64).toUInt32

def txPayloadAddr (dataPhys : UInt64) : UInt64 := dataPhys + ethHdrLen

def txPayloadLen (ethLen : UInt64) : UInt64 :=
  if ethLen >= ethHdrLen then ethLen - ethHdrLen else 0

def macByte (macHi16 macLo32 idx : UInt64) : UInt64 :=
  if idx == 0 then (macHi16 >>> 8) &&& 0xFF
  else if idx == 1 then macHi16 &&& 0xFF
  else if idx == 2 then (macLo32 >>> 24) &&& 0xFF
  else if idx == 3 then (macLo32 >>> 16) &&& 0xFF
  else if idx == 4 then (macLo32 >>> 8) &&& 0xFF
  else macLo32 &&& 0xFF

def flowDmaRegionAddr (dmaBase regionId : UInt64) : UInt64 :=
  if regionId == 0 then dmaBase + flowRing0Off
  else if regionId == 1 then dmaBase + flowRing1Off
  else if regionId == 2 then dmaBase + txDataPoolOff
  else if regionId == 3 then dmaBase + rxDataPoolOff
  else 0

/-! ## 3. Kernel-Checked `decide` Proofs (EROM, BAR2 Window, Flowring) -/

theorem pcie1_bar2_window_and_iatu_exact :
    isValidPcie1MmioAddr pmuPcie1PhyCtrl = true ∧
    isValidPcie1MmioAddr (pcie1ElbiBase + elbiRdlhLinkup) = true ∧
    isValidPcie1MmioAddr (pcie1IatuOb1Base + iatuCr1) = true ∧
    isValidPcie1MmioAddr (pcie1IatuOb2Base + iatuCr2) = true ∧
    isValidPcie1MmioAddr pcie1Cfg0Base = true ∧
    isValidPcie1MmioAddr (pcie1Cfg0Base + 1) = false ∧
    packIatuBdf 1 0 0 = 0x01000000 ∧
    packIatuCr1 iatuTypeCfg0 = 0x00000004 ∧
    packIatuCr2 true = 0x80000000 ∧
    barMaskToSizeLog2 0xFFFF8004 = 15 ∧
    barMaskToSizeLog2 0xFFC00004 = 22 ∧
    barMaskToSizeLog2 0xFF800004 = 23 ∧
    barWindowLimit (bar0AlignedBase 22) 16 < bar2AlignedBase 22 ∧
    barWindowLimit (bar2AlignedBase 22) 22 < pcie1Cfg0Base ∧
    barWindowLimit (bar2AlignedBase 23) 23 < bar0AlignedBase 23 ∧
    barWindowLimit (bar0AlignedBase 23) 16 < pcie1Cfg0Base ∧
    bar2BpWindow bcm4390RamBase = 0x00000000 ∧
    bar2WinOffset bcm4390RamBase = 0x002A0000 ∧
    bar2BpWindow (bcm4390RamEnd - 4) = 0x00400000 ∧
    bar2WinOffset (bcm4390RamEnd - 4) = 0x001BFFFC ∧
    bar2BpWindow 0x006E0000 = 0x00400000 ∧
    bar2WinOffset 0x006E0000 = 0x002E0000 := by
  decide

theorem erom_and_nci_silicon_decode_exact :
    eromIsEnd 0x0000000F = true ∧
    eromIsValidCi 0x4BF80001 = true ∧
    eromCiCoreId 0x4BF80001 = bcmCoreChipCommon ∧
    eromCiCoreId 0x4BF83C01 = bcmCorePcie2 ∧
    eromCiCoreId 0x4BF84701 = bcmCoreArmCa7 ∧
    eromCiCoreId 0x4BF84901 = bcmCoreSysMem ∧
    eromIsValidAddr 0x18000005 = true ∧
    eromAddrBase 0x18000005 = bcmSiEnumBase ∧
    eromAddrType 0x18102085 = 0x80 ∧
    decodeChipType 0x60054390 = bcmSociNci ∧
    decodeChipId 0x60054390 = bcmChipId4390 ∧
    nciOobrBase 0x180070B0 = 0x18006000 ∧
    nciErom1Base 0x180070B0 = 0x18007000 ∧
    nciNodePtr 0x1851A000 = 0x1851A000 ∧
    nciWordOffset 0x14000140 = 1 ∧
    nciIsMaster 0x14000140 = true ∧
    nciCoreInfoOff 0x14000140 = 0x0140 ∧
    nciNextDescAddr 0x180070B0 0x14000140 = 0x180070B8 ∧
    nciSlaveBase 0x18000004 = 0x18000000 ∧
    nciSlaveSize 0x18000004 = 0x00001000 ∧
    nciDecodeCoreId 0x00000047 = bcmCoreArmCa7 ∧
    nciDecodeCoreId 0x0000083C = bcmCorePcie2 := by
  decide

theorem flowring_and_rtlv_layout_exact :
    msgTypeFlowRingCreate = 0x03 ∧
    msgTypeFlowRingCreateCmplt = 0x04 ∧
    msgTypeTxPost = 0x0F ∧
    msgTypeTxStatus = 0x10 ∧
    msgTypeRxBufPost = 0x11 ∧
    msgTypeRxCmplt = 0x12 ∧
    flowRingFirstId = 2 ∧
    rxpOffDataAddr + 8 = rxPostItemSize ∧
    flcOffRingPtr + 8 = flowCreateReqItemSize ∧
    flrOffMarker + 4 = flowCreateRespItemSize ∧
    txpOffTxHdr + ethHdrLen = txpOffFlags ∧
    txpOffDataAddr + 8 = txpOffMetaLen ∧
    txpOffExtFlags + 4 = txPostBaseItemSize ∧
    txPayloadAddr 0x84034000 = 0x8403400E ∧
    txPayloadLen 342 = 328 ∧
    flowDoorbellWord 0 7 = 0xFF000007 ∧
    flowDoorbellWord 1 16 = 0xFF010010 ∧
    flowDoorbellWord 2 1 = 0xFF020001 ∧
    flowDmaRegionAddr wifiLiveDmaBase 0 = 0x84032000 ∧
    flowDmaRegionAddr wifiLiveDmaBase 2 = 0x84034000 ∧
    flowDmaRegionAddr wifiLiveDmaBase 3 = 0x84012000 ∧
    bcmNvramToken 22335 = 0xEA2F15D0 ∧
    bcmRtlvLenWord bcmRtlvRngSig 128 = 0x00000080 ∧
    bcmRtlvLenWord bcmRtlvStatus 40 = 0xFFD70028 ∧
    isValidSharedAddrInRange 0x005B8000 bcm4390RamBase bcm4390RamEnd 0xEA2F15D0 = true ∧
    isValidSharedAddrInRange 0xEA2F15D0 bcm4390RamBase bcm4390RamEnd 0xEA2F15D0 = false := by
  decide

/-! ## 4. Hardware `pcie_1` Bring-Up, BAR0/BAR2, EROM & BCM4390 Firmware Control (`!isQemuVirt`) -/

private def cmuUngate (regAddr : UInt64) : BaseIO Unit := do
  let v ← Hal.rd32 regAddr
  Hal.wr32 regAddr ((v &&& 0xEFFFFFFF) ||| 0x00200000)

private def cmuQchForceReq (regAddr : UInt64) : BaseIO Unit := do
  let v ← Hal.rd32 regAddr
  Hal.wr32 regAddr ((v &&& 0xFFFFFFFC) ||| 0x00000002)

private def enableHsi2Pcie1Clocks : BaseIO Unit := do
  cmuUngate cmuGatPhyRefclk
  cmuUngate cmuGatPhyTmApb
  cmuUngate cmuGatDbiAclk
  cmuUngate cmuGatMstrAclk
  cmuUngate cmuGatSlvAclk
  cmuUngate cmuGatDriverApb
  cmuUngate cmuGatUdbgApb
  cmuUngate cmuGatPipePalApb
  cmuUngate cmuGatQeAclk
  cmuUngate cmuGatQePclk
  cmuUngate cmuGatUascDbiAclk
  cmuUngate cmuGatUascDbiPclk
  cmuUngate cmuGatUascSlvAclk
  cmuUngate cmuGatUascSlvPclk
  cmuQchForceReq cmuQchRef
  cmuQchForceReq cmuQchApb
  cmuQchForceReq cmuQchAxi
  cmuQchForceReq cmuQchDbg
  cmuQchForceReq cmuQchPcsApb
  cmuQchForceReq cmuQchPmaApb
  cmuQchForceReq cmuQchUdbg
  cmuQchForceReq cmuQchQe

private def initPcie1PinsPerstLow : BaseIO Unit := do
  let con ← Hal.rd32 gpioGph3Con
  Hal.wr32 gpioGph3Con ((con &&& 0xFFFFFF00) ||| 0x00000021)
  let pud ← Hal.rd32 gpioGph3Pud
  Hal.wr32 gpioGph3Pud ((pud &&& 0xFFFFFF00) ||| 0x00000030)
  let dat ← Hal.rd32 gpioGph3Dat
  Hal.wr32 gpioGph3Dat (dat &&& 0xFFFFFFFE)

private def setPerstHigh : BaseIO Unit := do
  let dat ← Hal.rd32 gpioGph3Dat
  Hal.wr32 gpioGph3Dat (dat ||| 0x00000001)

private def setPerstLow : BaseIO Unit := do
  let dat ← Hal.rd32 gpioGph3Dat
  Hal.wr32 gpioGph3Dat (dat &&& 0xFFFFFFFE)

private def setWlRegOn (high : Bool) : BaseIO Unit := do
  let con ← Hal.rd32 gpioGph3Con
  Hal.wr32 gpioGph3Con ((con &&& 0xFFF0FFFF) ||| 0x00010000)
  let dat ← Hal.rd32 gpioGph3Dat
  if high then
    Hal.wr32 gpioGph3Dat (dat ||| 0x00000010)
  else
    Hal.wr32 gpioGph3Dat (dat &&& 0xFFFFFFEF)

private partial def pollRegBit (addr bitMask : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let v ← Hal.rd32 addr
  if (v.toUInt64 &&& bitMask) != 0 then return 1
  pollRegBit addr bitMask (fuel - 1)

private partial def spinBarrier (addr : UInt64) (iters : UInt32) : BaseIO Unit := do
  if iters == 0 then return ()
  let _ ← Hal.rd32 addr
  spinBarrier addr (iters - 1)

private def phyPowerDownClear (bus : @& Hal.Pcie1Bus) : BaseIO Unit := do
  let u0 ← Hal.rd32 (pcie1UdbgBase + 0xC700)
  Hal.wr32 (pcie1UdbgBase + 0xC700) (u0 ||| 0x00000001)
  Hal.delayMs 1
  Hal.wr32 (bus.phyBase + 0x000C) 0x00
  Hal.wr32 (bus.phyBase + 0x0928) 0x55
  Hal.wr32 (bus.phyBase + 0x0580) 0x02
  Hal.wr32 (bus.phyBase + 0x0208) 0x00
  Hal.wr32 (bus.phyBase + 0x1044) 0x00
  Hal.wr32 (bus.phyBase + 0x1048) 0x00
  Hal.wr32 (bus.phyBase + 0x104C) 0x00
  Hal.wr32 (bus.phyBase + 0x1050) 0x00
  Hal.wr32 (bus.phyBase + 0x185C) 0x00

private def phyPowerDownPark (bus : @& Hal.Pcie1Bus) : BaseIO Unit := do
  let v ← Hal.rd32 (bus.phyBase + 0x0204)
  Hal.wr32 (bus.phyBase + 0x0204) (v &&& 0xFFFFFFF3)
  Hal.wr32 (bus.phyBase + 0x1044) 0x2A
  Hal.wr32 (bus.phyBase + 0x1048) 0xAA
  Hal.wr32 (bus.phyBase + 0x104C) 0xA8
  Hal.wr32 (bus.phyBase + 0x1050) 0x80
  Hal.wr32 (bus.phyBase + 0x185C) 0x0A
  Hal.wr32 (bus.phyBase + 0x0208) 0xFF
  Hal.wr32 (bus.phyBase + 0x0580) 0x0A
  Hal.wr32 (bus.phyBase + 0x0928) 0xAA
  Hal.wr32 (bus.phyBase + 0x000C) 0x0A
  Hal.delayMs 1
  let u0 ← Hal.rd32 (pcie1UdbgBase + 0xC700)
  Hal.wr32 (pcie1UdbgBase + 0xC700) (u0 &&& 0xFFFFFFFE)

private def runPcie1BcmPhyCal (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  let phy := bus.phyBase
  let elbi := bus.elbiBase
  Hal.wr32 (phy + 0x032C) 0x03
  let u0 ← Hal.rd32 (pcie1UdbgBase + 0xC700)
  Hal.wr32 (pcie1UdbgBase + 0xC700) (u0 ||| 0x00000001)
  let u1 ← Hal.rd32 (pcie1UdbgBase + 0xC700)
  Hal.wr32 (pcie1UdbgBase + 0xC700) (u1 &&& 0xFFFFFFFD)

  let extLock ← pollRegBit (pcie1UdbgBase + 0xC734) 0x00000004 20000
  if extLock == 0 then return stageErrExtPllLock

  let s0 ← Hal.rd32 (pcie1SocBase + 0x4004)
  Hal.wr32 (pcie1SocBase + 0x4004) ((s0 &&& 0xFFFFFFFB) ||| 0x00000030)

  Hal.wr32 (elbi + elbiDeviceType) 0x04
  Hal.wr32 (elbi + elbiSoftReset) 0x0F
  Hal.wr32 (elbi + elbiSoftReset) 0x0D
  spinBarrier (elbi + elbiSoftReset) 64
  Hal.wr32 (elbi + elbiSoftReset) 0x0F
  spinBarrier (elbi + elbiSoftReset) 64

  Hal.wr32 (elbi + elbiPmaRst1) 0x01
  Hal.wr32 (elbi + elbiPmaRst2) 0x01
  Hal.wr32 (elbi + elbiPmaRst0) 0x01
  Hal.wr32 (elbi + elbiPmaRst1) 0x00
  Hal.wr32 (elbi + elbiPmaRst2) 0x00
  Hal.wr32 (elbi + elbiPmaRst0) 0x00
  Hal.wr32 (elbi + elbiSlvPendSelNak) 0x01

  -- Common PMA settings
  Hal.wr32 (phy + 0x0000) 0x88; Hal.wr32 (phy + 0x001C) 0x66
  Hal.wr32 (phy + 0x01F4) 0x00; Hal.wr32 (phy + 0x0514) 0x59
  Hal.wr32 (phy + 0x051C) 0x11; Hal.wr32 (phy + 0x062C) 0x0E
  Hal.wr32 (phy + 0x0644) 0x22; Hal.wr32 (phy + 0x0688) 0x03
  Hal.wr32 (phy + 0x06D4) 0x28; Hal.wr32 (phy + 0x0788) 0x64
  Hal.wr32 (phy + 0x078C) 0x64; Hal.wr32 (phy + 0x0790) 0x50
  Hal.wr32 (phy + 0x0794) 0x50; Hal.wr32 (phy + 0x0944) 0x05
  Hal.wr32 (phy + 0x0948) 0x05; Hal.wr32 (phy + 0x094C) 0x05
  Hal.wr32 (phy + 0x0950) 0x05; Hal.wr32 (phy + 0x0590) 0x02
  Hal.wr32 (phy + 0x07F8) 0xB0; Hal.wr32 (phy + 0x0730) 0x08
  Hal.wr32 (phy + 0x0344) 0xC0; Hal.wr32 (phy + 0x0040) 0x04
  Hal.wr32 (phy + 0x0204) 0x03; Hal.wr32 (phy + 0x02D4) 0x1F
  Hal.wr32 (phy + 0x0358) 0x10; Hal.wr32 (phy + 0x0018) 0x01
  Hal.wr32 (phy + 0x0514) 0x5B; Hal.wr32 (phy + 0x0608) 0x0C
  Hal.wr32 (phy + 0x060C) 0x0F; Hal.wr32 (phy + 0x0610) 0x0F
  Hal.wr32 (phy + 0x0614) 0x0F; Hal.wr32 (phy + 0x0618) 0x0F
  Hal.wr32 (phy + 0x0510) 0x80; Hal.wr32 (phy + 0x0688) 0x03
  Hal.wr32 (phy + 0x0644) 0x23; Hal.wr32 (phy + 0x0624) 0x11
  Hal.wr32 (phy + 0x0630) 0x0F; Hal.wr32 (phy + 0x06D0) 0x53

  -- Lane 0 PMA settings
  Hal.wr32 (phy + 0x1140) 0x04; Hal.wr32 (phy + 0x1144) 0x04
  Hal.wr32 (phy + 0x1148) 0x04; Hal.wr32 (phy + 0x114C) 0x02
  Hal.wr32 (phy + 0x1150) 0x00; Hal.wr32 (phy + 0x1154) 0x00
  Hal.wr32 (phy + 0x1158) 0x00; Hal.wr32 (phy + 0x115C) 0x00
  Hal.wr32 (phy + 0x12CC) 0x1C; Hal.wr32 (phy + 0x12DC) 0x6C
  Hal.wr32 (phy + 0x130C) 0x29; Hal.wr32 (phy + 0x13B4) 0x2F
  Hal.wr32 (phy + 0x1A64) 0x05; Hal.wr32 (phy + 0x1A68) 0x05
  Hal.wr32 (phy + 0x1A84) 0x05; Hal.wr32 (phy + 0x1A88) 0x05
  Hal.wr32 (phy + 0x1A98) 0x00; Hal.wr32 (phy + 0x1A9C) 0x00
  Hal.wr32 (phy + 0x1AA8) 0x07; Hal.wr32 (phy + 0x1AB8) 0x00
  Hal.wr32 (phy + 0x1ABC) 0x00; Hal.wr32 (phy + 0x1AF8) 0x90
  Hal.wr32 (phy + 0x1B34) 0x03; Hal.wr32 (phy + 0x1BB0) 0x03
  Hal.wr32 (phy + 0x1BB4) 0x03; Hal.wr32 (phy + 0x1BC0) 0x06
  Hal.wr32 (phy + 0x1BC4) 0x06; Hal.wr32 (phy + 0x1BE8) 0x01
  Hal.wr32 (phy + 0x1BF8) 0x04; Hal.wr32 (phy + 0x1C98) 0x00
  Hal.wr32 (phy + 0x1CA4) 0x81

  -- BCM4390 (`EP_BCM_WIFI`) specific PMA & PCS tuning
  Hal.wr32 (phy + 0x1B20) 0x02
  Hal.wr32 (phy + 0x1340) 0x23
  Hal.wr32 (phy + 0x002C) 0x3C
  let p1350 ← Hal.rd32 (phy + 0x1350)
  Hal.wr32 (phy + 0x1350) (p1350 ||| 0x01)

  Hal.wr32 (pcie1PcsBase + 0x0190) 0x100B0604
  Hal.wr32 (pcie1PcsBase + 0x0154) 0x000700D5
  Hal.wr32 (pcie1PcsBase + 0x0100) 0x16400000
  Hal.wr32 (pcie1PcsBase + 0x0104) 0x08600000
  Hal.wr32 (pcie1PcsBase + 0x0114) 0x18500000
  Hal.wr32 (pcie1PcsBase + 0x0124) 0x60700000
  Hal.wr32 (pcie1PcsBase + 0x0174) 0x00000007
  Hal.wr32 (pcie1PcsBase + 0x0178) 0x00000100
  Hal.wr32 (pcie1PcsBase + 0x017C) 0x00000700
  Hal.wr32 (pcie1PcsBase + 0x0110) 0x01600202

  Hal.wr32 (elbi + elbiPmaRst1) 0x01
  spinBarrier (elbi + elbiPmaRst1) 64
  Hal.wr32 (elbi + elbiPmaRst2) 0x01
  Hal.wr32 (elbi + elbiPmaRst0) 0x01

  let pllLock ← pollRegBit (phy + 0x0A80) 0x00000001 20000
  if pllLock == 0 then return stageErrPmaPllLock
  let _ ← pollRegBit (phy + 0x15C0) 0x00000010 5000
  let _ ← pollRegBit (phy + 0x140C) 0x00000080 5000

  Hal.wr32 (phy + 0x032C) 0x00
  Hal.wr32 (elbi + elbiDbiL1ExitDis) 0x01
  return 0

private partial def pollLtssmL0 (bus : @& Hal.Pcie1Bus) (fuel : UInt32) : BaseIO UInt64 := do
  let st := (← Hal.rd32 (bus.elbiBase + elbiRdlhLinkup)).toUInt64 &&& ltssmStateMask
  if st == ltssmStateL0 then return st
  if fuel == 0 then return st
  Hal.delayMs 1
  pollLtssmL0 bus (fuel - 1)

private def setupIatuCfg0Bdf100 (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  let ob0 := bus.dbiBase + pcie1IatuOb0Off
  Hal.wr32 (ob0 + iatuLowerBase) bus.cfg0Base.toUInt32
  Hal.wr32 (ob0 + iatuUpperBase) 0x00000000
  Hal.wr32 (ob0 + iatuLimit) (bus.cfg0Base + 0x1FFF).toUInt32
  Hal.wr32 (ob0 + iatuLowerTarget) 0x01000000
  Hal.wr32 (ob0 + iatuUpperTarget) 0x00000000
  Hal.wr32 (ob0 + iatuCr1) 0x00000004
  Hal.wr32 (ob0 + iatuCr2) 0x80000000
  pollRegBit (ob0 + iatuCr2) 0x80000000 1000

/-- Always-on SError-safe read-only probe of PMU/CMU_HSI2/GPIO_HSI2/S2MPU_HSI2. Gated on `!isQemuVirt`. -/
def wifiProbeSafe (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then
    return ((0x57 : UInt64) <<< 56) ||| ((0x90 : UInt64) <<< 48) ||| ((0x0F : UInt64) <<< 16) ||| 0x0401
  let pmu ← Hal.rd32 pmuPcie1PhyCtrl
  let gApb ← Hal.rd32 cmuGatDriverApb
  let gDbi ← Hal.rd32 cmuGatDbiAclk
  let gRef ← Hal.rd32 cmuGatPhyRefclk
  let gMux ← Hal.rd32 cmuHsi2PcieUserMux
  let gph3 ← Hal.rd32 gpioGph3Dat
  let s2v ← Hal.rd32 (WifiS2mpu.s2mpuHsi2Base + WifiS2mpu.s2RegVersion)
  let bApb : UInt64 := if (gApb.toUInt64 &&& 0x00200000) != 0 then 0x01 else 0
  let bDbi : UInt64 := if (gDbi.toUInt64 &&& 0x00200000) != 0 then 0x02 else 0
  let bRef : UInt64 := if (gRef.toUInt64 &&& 0x00200000) != 0 then 0x04 else 0
  let bMux : UInt64 := if (gMux.toUInt64 &&& 0x00000010) != 0 then 0x08 else 0
  let clkBits : UInt64 := bApb ||| bDbi ||| bRef ||| bMux
  let s2Hi : UInt64 := (s2v.toUInt64 >>> 24) &&& 0xFF
  let gph3Lo : UInt64 := gph3.toUInt64 &&& 0xFF
  let pmuLo : UInt64 := pmu.toUInt64 &&& 0xFFFF
  return ((0x57 : UInt64) <<< 56) ||| (s2Hi <<< 48) ||| (gph3Lo <<< 32) ||| (clkBits <<< 16) ||| pmuLo

/-- Full Tensor G4 `pcie_1` (`BLK_HSI2`) + `BCM4390` link-up and CFG0 VID:DID discovery.
    Releases PMU `0x15463EC8` via `Hal.smc4Allowlisted` (`0x82000504`), ungates clocks, calibrates PHY,
    trains Gen1 link to `S_L0 (0x11)`, and programs iATU OB0 for `CFG0`. Gated on `!isQemuVirt`. -/
private def isPcie1MmioReady : BaseIO Bool := do
  let pmu ← Hal.probeRd32 pmuPcie1PhyCtrl
  if pmu == 0xDEADFA17 || (pmu.toUInt64 &&& 1) == 0 then return false
  let dbiClk ← Hal.probeRd32 cmuGatDbiAclk
  if dbiClk == 0xDEADFA17 || (dbiClk.toUInt64 &&& 0x10200000) == 0 then return false
  return true

initialize pcie1AspmEnabledRef : IO.Ref Bool ← IO.mkRef false

/-- Kernel-checked PCIe1 Gen3 dynamic upshift + MPS/MRRS bitfield math (`pcie-exynos-rc.h:127-183`). -/
theorem pcie1_speed_and_mps_mrrs_math :
    decodeCurrentLinkSpeed 0x00030040 = 3 ∧
    decodeCurrentLinkSpeed 0x00020040 = 2 ∧
    decodeCurrentLinkSpeed 0x00010040 = 1 ∧
    directSpeedChangeBit = 0x20000 ∧
    (0xFFFFFFFF &&& directSpeedChangeMask) = 0xFFFDFFFF ∧
    selectCommonMpsMrrs 0x00000002 0x00000001 pcieTargetMpsCode pcieTargetMrrsCode = (1, 4) ∧
    selectCommonMpsMrrs 0x00000000 0x00000002 pcieTargetMpsCode pcieTargetMrrsCode = (0, 4) ∧
    applyMpsMrrsDevCtl 0x00002810 1 4 = 0x00004830 ∧
    applyMpsMrrsDevCtl 0x00000000 1 2 = 0x00002020 := by
  decide

/-! ## 3. Hardware PCIe1 Power-Up, Gen3 Dynamic Upshift, MPS/MRRS & Backplane Helpers -/

private def delayUs10 : BaseIO Unit := do
  let frq ← Hal.cntfrq
  let ticks : UInt64 := if frq == 0 then 250 else frq / 100000
  let t0 ← Hal.cntpct
  let mut i : Nat := 0
  while i < 4096 && ((← Hal.cntpct) - t0) < ticks do
    Hal.cpuPause
    i := i + 1

private def tryChangePcie1Speed (bus : @& Hal.Pcie1Bus) (targetSpeed : UInt32) : BaseIO UInt32 := do
  let dbi := bus.dbiBase
  let elbi := bus.elbiBase
  let lctl2 ← Hal.probeRd32 (dbi + dbiLinkCtrl2)
  if lctl2 == 0xDEADFA17 then return 0
  let _ ← Hal.probeWr32 (dbi + dbiLinkCtrl2) ((lctl2 &&& 0xFFFFFFF0) ||| (targetSpeed &&& 0xF))
  -- Clear then set DIRECT_SPEED_CHANGE_ENABLE (bit 17) per pcie-exynos-rc.c:4783-4789
  let lws0 ← Hal.probeRd32 (dbi + dbiLinkWidthSpeed)
  if lws0 == 0xDEADFA17 then return 0
  let _ ← Hal.probeWr32 (dbi + dbiLinkWidthSpeed) (lws0 &&& directSpeedChangeMask)
  let lws1 ← Hal.probeRd32 (dbi + dbiLinkWidthSpeed)
  if lws1 == 0xDEADFA17 then return 0
  let _ ← Hal.probeWr32 (dbi + dbiLinkWidthSpeed) (lws1 ||| directSpeedChangeBit)
  -- Poll LTSSM back into L0/L1 (0x11..0x14)
  for _ in [:500] do
    let lk ← Hal.probeRd32 (elbi + elbiRdlhLinkup)
    let st := lk.toUInt64 &&& ltssmStateMask
    if st >= 0x11 && st <= 0x14 then break
    delayUs10
  -- Poll PCIE_LINK_CTRL_STAT (+0x80)[19:16] for negotiated speed
  let mut curSpd : UInt32 := 0
  for _ in [:500] do
    let lcs ← Hal.probeRd32 (dbi + dbiLinkCtrlStat)
    if lcs != 0xDEADFA17 then
      curSpd := decodeCurrentLinkSpeed lcs
      if curSpd == targetSpeed then break
    delayUs10
  return curSpd

/-- Safely upshifts PCIe1 from Gen1 L0 to Gen3 (falling back to Gen2, then leaving Gen1).
    Called after initial L0 training and iATU CFG0 setup so EP stays reachable on any board. -/
def upshiftPcie1Speed (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (wantSpeed : UInt32 := 3) : BaseIO UInt32 := do
  if isQemuVirt then
    pcie1LinkSpeedRef.set wantSpeed
    return wantSpeed
  let cur0 ← Hal.probeRd32 (bus.dbiBase + dbiLinkCtrlStat)
  let startSpd := if cur0 == 0xDEADFA17 then 1 else decodeCurrentLinkSpeed cur0
  if wantSpeed <= 1 || startSpd >= wantSpeed then
    pcie1LinkSpeedRef.set startSpd
    return startSpd
  let mut got : UInt32 := 0
  if wantSpeed >= 3 then
    got ← tryChangePcie1Speed bus 3
  if got != 3 then
    got ← tryChangePcie1Speed bus 2
  if got < 2 then
    -- Restore Gen1 target if neither Gen3 nor Gen2 trained
    let lctl2 ← Hal.probeRd32 (bus.dbiBase + dbiLinkCtrl2)
    if lctl2 != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (bus.dbiBase + dbiLinkCtrl2) ((lctl2 &&& 0xFFFFFFF0) ||| 1)
    let lk ← Hal.probeRd32 (bus.dbiBase + dbiLinkCtrlStat)
    got := if lk == 0xDEADFA17 then 1 else decodeCurrentLinkSpeed lk
  pcie1LinkSpeedRef.set got
  return got

/-- Configures matching RC (`+0x78` / `rcExp+0x08`) and EP (`+0xB4` / `epExp+0x08`) `MPS` (256 B,
    clamped by HW `DEVCAP[2:0]`) and `MRRS` (2048 B, code `4`). -/
def configurePcie1MpsMrrs (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO (UInt32 × UInt32) := do
  if isQemuVirt then
    let packed := (pcieTargetMpsCode <<< 8) ||| pcieTargetMrrsCode
    pcie1MpsMrrsRef.set packed
    return (pcieTargetMpsCode, pcieTargetMrrsCode)
  let rcDevCtlPa := bus.dbiBase + dbiDevCtl
  let epDevCtlPa := bus.cfg0Base + epDevCtlDefault
  let rcDevCap ← Hal.probeRd32 (rcDevCtlPa - 4)
  let epDevCap ← Hal.probeRd32 (epDevCtlPa - 4)
  if rcDevCap == 0xDEADFA17 || epDevCap == 0xDEADFA17 then
    return (0, 0)
  let (mps, mrrs) := selectCommonMpsMrrs rcDevCap epDevCap pcieTargetMpsCode pcieTargetMrrsCode
  let rcCtl ← Hal.probeRd32 rcDevCtlPa
  let epCtl ← Hal.probeRd32 epDevCtlPa
  if rcCtl != 0xDEADFA17 && epCtl != 0xDEADFA17 then
    let _ ← Hal.probeWr32 rcDevCtlPa (applyMpsMrrsDevCtl rcCtl mps mrrs)
    let _ ← Hal.probeWr32 epDevCtlPa (applyMpsMrrsDevCtl epCtl mps mrrs)
    pcie1MpsMrrsRef.set ((mps <<< 8) ||| mrrs)
  return (mps, mrrs)

def pcie1Powerup (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if isQemuVirt then
    let _ ← upshiftPcie1Speed true bus 3
    let _ ← configurePcie1MpsMrrs true bus
    return packWifiDiagWord stageOkLinkCfg0 ltssmStateL0 pciVidBroadcom bcmDid4390D11be
  pcie1AspmEnabledRef.set false
  let s2v ← Hal.rd32 (WifiS2mpu.s2mpuHsi2Base + WifiS2mpu.s2RegVersion)
  if (s2v.toUInt64 >>> 28) != 9 then
    return packWifiDiagWord stageErrHsi2Offline 0 0 0
  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuPcie1PhyCtrl 1 1
  Hal.delayMs 1
  let pmu1 ← Hal.rd32 pmuPcie1PhyCtrl
  if (pmu1.toUInt64 &&& 1) == 0 then
    return packWifiDiagWord stageErrPmuIsol 0 (pmu1.toUInt64 &&& 0xFFFF) 0

  enableHsi2Pcie1Clocks
  let _ ← Hal.probeWr32 (bus.elbiBase + elbiAppLtssmEnable) 0x00
  let _ ← Hal.probeWr32 (bus.elbiBase + elbiAppXferPending) 0x00
  initPcie1PinsPerstLow
  setWlRegOn false
  Hal.delayMs 30
  setWlRegOn true
  Hal.delayMs 100

  Hal.wr32 (pcie1SocBase + 0x4000) 0x15
  phyPowerDownClear bus
  let calErr ← runPcie1BcmPhyCal bus
  if calErr != 0 then
    phyPowerDownPark bus
    return packWifiDiagWord calErr 0 0 0

  let _ ← Hal.smc4Allowlisted false smcCmdPrivReg pmuPcie1PhyCtrl 0x400 0x400
  Hal.wr32 (pcie1UdbgBase + 0xC800) 0x421
  Hal.wr32 (bus.phyBase + 0x032C) 0x00
  Hal.wr32 (bus.dbiBase + dbiGen3EqCtrl) 0x00012000

  setPerstHigh
  Hal.delayMs 20

  let elbi := bus.elbiBase
  let dbi := bus.dbiBase
  let exL1 ← Hal.rd32 (elbi + elbiAppReqExitL1)
  Hal.wr32 (elbi + elbiAppReqExitL1) (exL1 ||| 0x00000011)
  Hal.wr32 (elbi + elbiLinkdownRstSel) 0x02
  Hal.wr32 (elbi + elbiAppXferPending) 0x01
  let qsel ← Hal.rd32 (elbi + elbiQchSel)
  Hal.wr32 (elbi + elbiQchSel) (qsel &&& 0xFFFFF000)
  Hal.wr32 (elbi + elbiMstrPendSelNak) 0x01
  Hal.wr32 (elbi + elbiDbiL1ExitDis) 0x01

  Hal.wr32 (dbi + dbiMiscControl) 0x01
  -- Advertise Gen3 capability (remove Gen1 clamp); keep initial target speed Gen1 for safe L0
  let lcap ← Hal.rd32 (dbi + dbiLinkCap)
  let capSpd := if (lcap &&& 0xF) < 3 then 3 else (lcap &&& 0xF)
  Hal.wr32 (dbi + dbiLinkCap) ((lcap &&& 0xFFFFFFF0) ||| capSpd)
  let lctl2 ← Hal.rd32 (dbi + dbiLinkCtrl2)
  Hal.wr32 (dbi + dbiLinkCtrl2) ((lctl2 &&& 0xFFFFFFF0) ||| 0x00000001)
  let plc ← Hal.rd32 (dbi + dbiPortLinkCtrl)
  Hal.wr32 (dbi + dbiPortLinkCtrl) ((plc &&& 0xFFC0FFFF) ||| 0x00010000)
  let lws ← Hal.rd32 (dbi + dbiLinkWidthSpeed)
  Hal.wr32 (dbi + dbiLinkWidthSpeed) ((lws &&& 0xFFFFE0FF) ||| 0x00000100)
  Hal.wr32 (dbi + dbiBusNumbers) 0x00FF0100
  Hal.wr32 (dbi + dbiCommand) 0x00000007
  Hal.wr32 (dbi + dbiMiscControl) 0x00

  Hal.wr32 (elbi + elbiAppLtssmEnable) 0x01
  let ltssm ← pollLtssmL0 bus 100
  if ltssm != ltssmStateL0 then
    Hal.wr32 (elbi + elbiAppLtssmEnable) 0x00
    Hal.wr32 (elbi + elbiAppXferPending) 0x00
    setPerstLow
    phyPowerDownPark bus
    return packWifiDiagWord stageErrLinkTimeout ltssm 0 0

  let iatuOk ← setupIatuCfg0Bdf100 bus
  if iatuOk == 0 then
    return packWifiDiagWord stageErrIatuTimeout ltssm 0 0
  -- Dynamic post-L0 upshift Gen1 -> Gen3 (fallback Gen2 -> Gen1) + matching RC/EP MPS/MRRS
  let _ ← upshiftPcie1Speed false bus 3
  let _ ← configurePcie1MpsMrrs false bus
  let idWord := (← Hal.rd32 bus.cfg0Base).toUInt64
  return packWifiDiagWord stageOkLinkCfg0 ltssm (decodePciVid idWord) (decodePciDid idWord)

/-- Cleanly powers down Broadcom Wi-Fi (`LTSSM=0`, `PERST#=LOW`, `WL_REG_ON=LOW`, PHY parked)
    without disturbing `BLK_HSI2` clocks or `UFS`. Guarantees true 0 mW LTE-only standby and
    100% clean cold power-on reset on the next `pcie1Powerup`. -/
def pcie1Powerdown (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO Bool := do
  pcie1AspmEnabledRef.set false
  if isQemuVirt then return true
  if !(← isPcie1MmioReady) then
    setPerstLow
    setWlRegOn false
    return true
  let _ ← Hal.probeWr32 (bus.elbiBase + elbiAppLtssmEnable) 0x00
  let _ ← Hal.probeWr32 (bus.elbiBase + elbiAppXferPending) 0x00
  setPerstLow
  Hal.delayMs 2
  setWlRegOn false
  phyPowerDownPark bus
  return true

private def isLtssmL0OrL1 (st : UInt64) : Bool :=
  st == ltssmStateL0 || st == 0x12 || st == 0x13 || st == 0x14

private def isLtssmRecovery (st : UInt64) : Bool :=
  st >= 0x0C && st <= 0x10

/-- Decodes PCIe L1SS `Port T_POWER_ON` (us) from L1SS Cap register (`+0x04`):
    `[17:16]` = scale (`0`=2us, `1`=10us, `2`=100us), `[23:19]` = value (`0..31`). -/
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

theorem pcie1_l1ss_timing_exact :
    decodeL1ssTpoUs 0x0079461F = 150 ∧
    decodeL1ssTpoUs 0x0029081F = 50 ∧
    selectMaxL1ssS2Ctl 0x0079461F 0x0029081F = 0x79 ∧
    selectMaxL1ssTcm 0x0079461F 0x0029081F = 0x46 ∧
    calcL1ssLtrThreshold 0x0079461F 0x0029081F = 0x40FC0000 := by
  decide

private partial def pollPcie1L0OrL1Loop (bus : @& Hal.Pcie1Bus) (fuel : UInt32) : BaseIO Bool := do
  let ltssm := (← Hal.rd32 (bus.elbiBase + elbiRdlhLinkup)).toUInt64 &&& ltssmStateMask
  if isLtssmL0OrL1 ltssm then return true
  if fuel == 0 || !isLtssmRecovery ltssm then return false
  Hal.delayMs 1
  pollPcie1L0OrL1Loop bus (fuel - 1)

private def isPcie1LinkedL0 (bus : @& Hal.Pcie1Bus) : BaseIO Bool := do
  let pmu ← Hal.rd32 pmuPcie1PhyCtrl
  if (pmu.toUInt64 &&& 1) == 0 then return false
  let ltssm := (← Hal.rd32 (bus.elbiBase + elbiRdlhLinkup)).toUInt64 &&& ltssmStateMask
  if ltssm == ltssmStateL0 then return true
  if ← pcie1AspmEnabledRef.get then
    if isLtssmL0OrL1 ltssm then return true
    if isLtssmRecovery ltssm then return ← pollPcie1L0OrL1Loop bus 5
  return false

private def hexNibPcie1 (n : UInt64) : Char :=
  let v := (n &&& 0xF).toNat
  Char.ofNat (if v < 10 then 48 + v else 87 + v)

private def hexFixedPcie1 (v : UInt64) (digits : Nat) : String := Id.run do
  let mut cs : List Char := []
  let mut x := v
  for _ in [:digits] do
    cs := hexNibPcie1 x :: cs
    x := x >>> 4
  return "0x" ++ String.ofList cs

private def fmtProbe32Pcie1 (v : UInt32) : String :=
  if v == 0xDEADFA17 then "FAULT" else hexFixedPcie1 v.toUInt64 8

private partial def findPciCapLoop (base off targetId : UInt64) (fuel : Nat) : BaseIO UInt64 := do
  if fuel == 0 || off < 0x40 || off >= 0x100 || (off &&& 3) != 0 then return 0
  let hdr ← Hal.probeRd32 (base + off)
  if hdr == 0xDEADFA17 || hdr == 0 || hdr == 0xFFFFFFFF then return 0
  let cid := hdr.toUInt64 &&& 0xFF
  if cid == targetId then return off
  let nxt := (hdr.toUInt64 >>> 8) &&& 0xFC
  findPciCapLoop base nxt targetId (fuel - 1)

private def findPciCap (base targetId : UInt64) : BaseIO UInt64 := do
  let ptr ← Hal.probeRd32 (base + 0x34)
  if ptr == 0xDEADFA17 then return 0
  findPciCapLoop base (ptr.toUInt64 &&& 0xFC) targetId 32

private partial def findPciExtCapLoop (base off targetId : UInt64) (fuel : Nat) : BaseIO UInt64 := do
  if fuel == 0 || off < 0x100 || off >= 0x1000 || (off &&& 3) != 0 then return 0
  let hdr ← Hal.probeRd32 (base + off)
  if hdr == 0xDEADFA17 || hdr == 0 || hdr == 0xFFFFFFFF then return 0
  let cid := hdr.toUInt64 &&& 0xFFFF
  if cid == targetId then return off
  let nxt := (hdr.toUInt64 >>> 20) &&& 0xFFC
  findPciExtCapLoop base nxt targetId (fuel - 1)

private def findPciExtCap (base targetId : UInt64) : BaseIO UInt64 :=
  findPciExtCapLoop base 0x100 targetId 32

/-- Returns whether PCIe1 ASPM L1/L1.2 is currently enabled by `setAspmL1`. -/
def isAspmL1Enabled : BaseIO Bool :=
  pcie1AspmEnabledRef.get

/-- Read-only SError-safe dump of PCIe1 RC+EP Link Cap/Ctrl, L1SS caps/ctl, and ELBI L1 exit regs. -/
def probeAspmL1 : BaseIO String := do
  let aspmEn ← pcie1AspmEnabledRef.get
  let pmu ← Hal.probeRd32 pmuPcie1PhyCtrl
  if pmu == 0xDEADFA17 then
    return "pcie1_aspm(UNSUP/mmio_fault)"
  let dbiClk ← Hal.probeRd32 cmuGatDbiAclk
  if (pmu.toUInt64 &&& 1) == 0 || dbiClk == 0xDEADFA17 || (dbiClk.toUInt64 &&& 0x10200000) == 0 then
    return "pcie1_aspm(offline,pmu=" ++ fmtProbe32Pcie1 pmu ++ ",clk=" ++ fmtProbe32Pcie1 dbiClk ++
      ",en=" ++ (if aspmEn then "1" else "0") ++ ")"
  let link ← Hal.probeRd32 (pcie1ElbiBase + elbiRdlhLinkup)
  let xfer ← Hal.probeRd32 (pcie1ElbiBase + elbiAppXferPending)
  let exL1 ← Hal.probeRd32 (pcie1ElbiBase + elbiAppReqExitL1)
  let dbiDis ← Hal.probeRd32 (pcie1ElbiBase + elbiDbiL1ExitDis)
  let pmDst ← Hal.probeRd32 (pcie1ElbiBase + elbiPmDstate)
  let rcExp ← findPciCap pcie1DbiBase 0x10
  let rcLcap ← if rcExp != 0 then Hal.probeRd32 (pcie1DbiBase + rcExp + 0x0C) else pure 0xDEADFA17
  let rcLctl ← if rcExp != 0 then Hal.probeRd32 (pcie1DbiBase + rcExp + 0x10) else pure 0xDEADFA17
  let rcDctl2 ← if rcExp != 0 then Hal.probeRd32 (pcie1DbiBase + rcExp + 0x28) else pure 0xDEADFA17
  let rcL1ss ← findPciExtCap pcie1DbiBase 0x001E
  let rcS1Cap ← if rcL1ss != 0 then Hal.probeRd32 (pcie1DbiBase + rcL1ss + 0x04) else pure 0xDEADFA17
  let rcS1Ctl ← if rcL1ss != 0 then Hal.probeRd32 (pcie1DbiBase + rcL1ss + 0x08) else pure 0xDEADFA17
  let rcS2Ctl ← if rcL1ss != 0 then Hal.probeRd32 (pcie1DbiBase + rcL1ss + 0x0C) else pure 0xDEADFA17
  let ltssm := if link == 0xDEADFA17 then 0xFF else link.toUInt64 &&& ltssmStateMask
  let epOk := isLtssmL0OrL1 ltssm
  let epExp ← if epOk then findPciCap pcie1Cfg0Base 0x10 else pure 0
  let epLcap ← if epExp != 0 then Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x0C) else pure 0xDEADFA17
  let epLctl ← if epExp != 0 then Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x10) else pure 0xDEADFA17
  let epDctl2 ← if epExp != 0 then Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x28) else pure 0xDEADFA17
  let epL1ss ← if epOk then findPciExtCap pcie1Cfg0Base 0x001E else pure 0
  let epS1Cap ← if epL1ss != 0 then Hal.probeRd32 (pcie1Cfg0Base + epL1ss + 0x04) else pure 0xDEADFA17
  let epS1Ctl ← if epL1ss != 0 then Hal.probeRd32 (pcie1Cfg0Base + epL1ss + 0x08) else pure 0xDEADFA17
  let epS2Ctl ← if epL1ss != 0 then Hal.probeRd32 (pcie1Cfg0Base + epL1ss + 0x0C) else pure 0xDEADFA17
  let rcLtr := if rcDctl2 != 0xDEADFA17 && (rcDctl2 &&& 0x0400) != 0 then "1" else "0"
  let epLtr := if epDctl2 != 0xDEADFA17 && (epDctl2 &&& 0x0400) != 0 then "1" else "0"
  return "pcie1_aspm(en=" ++ (if aspmEn then "1" else "0") ++
    ",ltssm=" ++ hexFixedPcie1 ltssm 2 ++
    ",elbi={xfer=" ++ fmtProbe32Pcie1 xfer ++ ",exL1=" ++ fmtProbe32Pcie1 exL1 ++
    ",dis=" ++ fmtProbe32Pcie1 dbiDis ++ ",pmd=" ++ fmtProbe32Pcie1 pmDst ++ "}" ++
    ",rc={cap@" ++ hexFixedPcie1 rcExp 2 ++ ",lcap=" ++ fmtProbe32Pcie1 rcLcap ++
    ",lctl=" ++ fmtProbe32Pcie1 rcLctl ++ ",ltr=" ++ rcLtr ++ ",l1ss@" ++ hexFixedPcie1 rcL1ss 3 ++
    ",s1cap=" ++ fmtProbe32Pcie1 rcS1Cap ++ ",s1ctl=" ++ fmtProbe32Pcie1 rcS1Ctl ++
    ",s2ctl=" ++ fmtProbe32Pcie1 rcS2Ctl ++ "}" ++
    ",ep={cap@" ++ hexFixedPcie1 epExp 2 ++ ",lcap=" ++ fmtProbe32Pcie1 epLcap ++
    ",lctl=" ++ fmtProbe32Pcie1 epLctl ++ ",ltr=" ++ epLtr ++ ",l1ss@" ++ hexFixedPcie1 epL1ss 3 ++
    ",s1cap=" ++ fmtProbe32Pcie1 epS1Cap ++ ",s1ctl=" ++ fmtProbe32Pcie1 epS1Ctl ++
    ",s2ctl=" ++ fmtProbe32Pcie1 epS2Ctl ++ "})"

/-- Alias for `probeAspmL1` providing read-only SError-safe PCIe1 PM/ASPM/L1SS status. -/
def probePmStatus : BaseIO String := probeAspmL1

private def restorePcie1L0 (rcExp rcL1ss epExp epL1ss origExL1 : UInt64) : BaseIO Bool := do
  -- Restore ELBI L1-exit override first AND wait for S_L0 before touching EP CFG0!
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppXferPending) 0x01
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppReqExitL1) ((origExL1 ||| 0x11).toUInt32)
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiDbiL1ExitDis) 0x01
  let bus := mkStallionPcie1Bus ()
  let stPre ← pollLtssmL0 bus 50
  let epExpEff ← if epExp != 0 then pure epExp else if stPre == ltssmStateL0 then findPciCap pcie1Cfg0Base 0x10 else pure 0
  let epL1ssEff ← if epL1ss != 0 then pure epL1ss else if stPre == ltssmStateL0 then findPciExtCap pcie1Cfg0Base 0x001E else pure 0
  if epExpEff != 0 then
    let v ← Hal.probeRd32 (pcie1Cfg0Base + epExpEff + 0x10)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie1Cfg0Base + epExpEff + 0x10) (v &&& 0xFFFFFEFC)
  if rcExp != 0 then
    let v ← Hal.probeRd32 (pcie1DbiBase + rcExp + 0x10)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie1DbiBase + rcExp + 0x10) (v &&& 0xFFFFFFFC)
  if epL1ssEff != 0 then
    let v ← Hal.probeRd32 (pcie1Cfg0Base + epL1ssEff + 0x08)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie1Cfg0Base + epL1ssEff + 0x08) (v &&& 0xFFFFFFF0)
  if rcL1ss != 0 then
    let v ← Hal.probeRd32 (pcie1DbiBase + rcL1ss + 0x08)
    if v != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (pcie1DbiBase + rcL1ss + 0x08) (v &&& 0xFFFFFFF0)
  pcie1AspmEnabledRef.set false
  let st ← pollLtssmL0 bus 20
  if st == ltssmStateL0 then
    Hal.delayMs 5 -- let BCM4390/BCM4383 PCIe2 clocks stabilize after L1.2/CLKPM exit
  return st == ltssmStateL0

/-- Guarded PCIe1 RC+EP ASPM L1/L1.2 enable/disable with automatic L0 fallback if link degrades
    or MMIO is unavailable. Clears `elbiDbiL1ExitDis` / `elbiAppReqExitL1` / `elbiAppXferPending`
    when enabling, and forces ELBI exit -> S_L0 *before* reading EP CFG0 when disabling. -/
def setAspmL1 (enable : Bool) : BaseIO Bool := do
  if !(← isPcie1MmioReady) then
    pcie1AspmEnabledRef.set false
    return false
  let exL1Orig0 ← Hal.probeRd32 (pcie1ElbiBase + elbiAppReqExitL1)
  let origExL1 := if exL1Orig0 == 0xDEADFA17 then 0x11 else exL1Orig0.toUInt64
  let rcExp ← findPciCap pcie1DbiBase 0x10
  let rcL1ss ← findPciExtCap pcie1DbiBase 0x001E
  if !enable then
    -- Always wake ELBI and clear RC/EP ASPM+L1SS even if LTSSM is transiently in Recovery (0x0C..0x10)
    return ← restorePcie1L0 rcExp rcL1ss 0 0 origExL1
  let link0 ← Hal.probeRd32 (pcie1ElbiBase + elbiRdlhLinkup)
  if link0 == 0xDEADFA17 then
    pcie1AspmEnabledRef.set false
    return false
  let ltssm0 := link0.toUInt64 &&& ltssmStateMask
  if !isLtssmL0OrL1 ltssm0 then
    pcie1AspmEnabledRef.set false
    return false
  let epExp ← findPciCap pcie1Cfg0Base 0x10
  let epL1ss ← findPciExtCap pcie1Cfg0Base 0x001E
  -- Require valid RC+EP PCIe Express Capability with ASPM L1 support (LNKCAP bit 11)
  if rcExp == 0 || epExp == 0 then return false
  let rcLcap ← Hal.probeRd32 (pcie1DbiBase + rcExp + 0x0C)
  let epLcap ← Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x0C)
  if rcLcap == 0xDEADFA17 || epLcap == 0xDEADFA17 then return false
  if (rcLcap.toUInt64 &&& 0x0800) == 0 || (epLcap.toUInt64 &&& 0x0800) == 0 then
    return false
  -- Program spec-compliant L1SS timing (T_POWER_ON, Common_Mode_Restore_Time, LTR_EN,
  -- LTR_L1.2_THRESHOLD) and enable common L1SS bits BEFORE enabling ASPM L1 in LNKCTL
  if rcL1ss != 0 && epL1ss != 0 then
    let rcS1Cap ← Hal.probeRd32 (pcie1DbiBase + rcL1ss + 0x04)
    let epS1Cap ← Hal.probeRd32 (pcie1Cfg0Base + epL1ss + 0x04)
    if rcS1Cap != 0xDEADFA17 && epS1Cap != 0xDEADFA17 then
      let bothCap := rcS1Cap.toUInt64 &&& epS1Cap.toUInt64
      if (bothCap &&& 0x10) != 0 then
        -- Check DEVCAP2 (+0x24) bit 11 (LTR supported) and enable DEVCTL2 (+0x28) bit 10 (LTR_EN)
        let rcDcap2 ← Hal.probeRd32 (pcie1DbiBase + rcExp + 0x24)
        let epDcap2 ← Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x24)
        let mut ltrReady := false
        if rcDcap2 != 0xDEADFA17 && epDcap2 != 0xDEADFA17 &&
           (rcDcap2 &&& 0x0800) != 0 && (epDcap2 &&& 0x0800) != 0 then
          let rcDctl2 ← Hal.probeRd32 (pcie1DbiBase + rcExp + 0x28)
          let epDctl2 ← Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x28)
          if rcDctl2 != 0xDEADFA17 && epDctl2 != 0xDEADFA17 then
            let wRcLtr ← Hal.probeWr32 (pcie1DbiBase + rcExp + 0x28) (rcDctl2 ||| 0x0400)
            let wEpLtr ← Hal.probeWr32 (pcie1Cfg0Base + epExp + 0x28) (epDctl2 ||| 0x0400)
            ltrReady := wRcLtr == 0 && wEpLtr == 0
        -- Program T_POWER_ON (L1SS_CTL2 +0x0C) on both RC and EP before enabling L1.2
        let s2Val := selectMaxL1ssS2Ctl rcS1Cap.toUInt64 epS1Cap.toUInt64
        let _ ← Hal.probeWr32 (pcie1Cfg0Base + epL1ss + 0x0C) s2Val
        let _ ← Hal.probeWr32 (pcie1DbiBase + rcL1ss + 0x0C) s2Val
        -- Only enable L1.2 bits (0x05) when LTR_EN + LTR_L1.2_THRESHOLD are armed; else L1.1 only (0x0A)
        let enMask : UInt64 := if ltrReady then 0x0F else 0x0A
        let enBits := (bothCap &&& enMask).toUInt32
        if enBits != 0 then
          let epS1Ctl ← Hal.probeRd32 (pcie1Cfg0Base + epL1ss + 0x08)
          let rcS1Ctl ← Hal.probeRd32 (pcie1DbiBase + rcL1ss + 0x08)
          if epS1Ctl != 0xDEADFA17 && rcS1Ctl != 0xDEADFA17 then
            let maxTcm := ((selectMaxL1ssTcm rcS1Cap.toUInt64 epS1Cap.toUInt64) <<< 8).toUInt32
            let ltrThr := if ltrReady then calcL1ssLtrThreshold rcS1Cap.toUInt64 epS1Cap.toUInt64 else 0
            let epNew := (epS1Ctl &&& 0x1C00FFF0) ||| ltrThr ||| enBits
            let rcNew := (rcS1Ctl &&& 0x1C0000F0) ||| ltrThr ||| maxTcm ||| enBits
            let _ ← Hal.probeWr32 (pcie1Cfg0Base + epL1ss + 0x08) epNew
            let _ ← Hal.probeWr32 (pcie1DbiBase + rcL1ss + 0x08) rcNew
  -- Program ASPM L1 (0x2) on RC and EP (plus CLKPM bit 8 on EP if supported)
  let rcLctl0 ← Hal.probeRd32 (pcie1DbiBase + rcExp + 0x10)
  let epLctl0 ← Hal.probeRd32 (pcie1Cfg0Base + epExp + 0x10)
  if rcLctl0 == 0xDEADFA17 || epLctl0 == 0xDEADFA17 then
    let _ ← restorePcie1L0 rcExp rcL1ss epExp epL1ss origExL1
    return false
  let epClkPm : UInt32 := if (epLcap.toUInt64 &&& 0x40000) != 0 then 0x00000100 else 0
  let wRc := Hal.probeWr32 (pcie1DbiBase + rcExp + 0x10) ((rcLctl0 &&& 0xFFFFFFFC) ||| 0x00000002)
  let wEp := Hal.probeWr32 (pcie1Cfg0Base + epExp + 0x10) ((epLctl0 &&& 0xFFFFFEFC) ||| 0x00000002 ||| epClkPm)
  if (← wRc) != 0 || (← wEp) != 0 then
    let _ ← restorePcie1L0 rcExp rcL1ss epExp epL1ss origExL1
    return false
  -- Release ELBI L1-exit override gates so link can enter/exit L1 cleanly
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiDbiL1ExitDis) 0x00
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppReqExitL1) ((origExL1 &&& (~~~(0x11 : UInt64))).toUInt32)
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppXferPending) 0x00
  Hal.delayMs 2
  -- Verify link remained healthy in L0 or L1 and EP config space still responds as Broadcom
  let link1 ← Hal.probeRd32 (pcie1ElbiBase + elbiRdlhLinkup)
  let ltssm1 := if link1 == 0xDEADFA17 then 0xFF else link1.toUInt64 &&& ltssmStateMask
  let epOk ←
    if isLtssmL0OrL1 ltssm1 then do
      -- Force ELBI L1 exit -> S_L0 before verifying EP CFG0 so L1.2/CLKPM never gates REFCLK
      let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiDbiL1ExitDis) 0x01
      let exV ← Hal.probeRd32 (pcie1ElbiBase + elbiAppReqExitL1)
      if exV != 0xDEADFA17 then
        let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppReqExitL1) (exV ||| 0x11)
      let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppXferPending) 0x01
      let busV := mkStallionPcie1Bus ()
      let stV ← pollLtssmL0 busV 25
      if stV == ltssmStateL0 then
        Hal.delayMs 2
        let epId ← Hal.probeRd32 pcie1Cfg0Base
        let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiDbiL1ExitDis) 0x00
        let exV2 ← Hal.probeRd32 (pcie1ElbiBase + elbiAppReqExitL1)
        if exV2 != 0xDEADFA17 then
          let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppReqExitL1) (exV2 &&& (~~~(0x11 : UInt32)))
        let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppXferPending) 0x00
        pure (epId != 0xDEADFA17 && epId != 0xFFFFFFFF && decodePciVid epId.toUInt64 == pciVidBroadcom)
      else
        pure false
    else
      pure false
  if !isLtssmL0OrL1 ltssm1 || !epOk then
    let _ ← restorePcie1L0 rcExp rcL1ss epExp epL1ss origExL1
    return false
  pcie1AspmEnabledRef.set true
  return true

/-- Safely wakes PCIe1 from ASPM L1/L1.1/L1.2 back to `S_L0` (`0x11`) before any outbound
    CFG0/BAR0/BAR2 MMIO access. Bounded 25 ms timeout, SError-guarded (`Hal.probeRd32`/`probeWr32`). -/
def ensurePcie1AwakeForMmio : BaseIO Bool := do
  if !(← isPcie1MmioReady) then return false
  let link0 ← Hal.probeRd32 (pcie1ElbiBase + elbiRdlhLinkup)
  if link0 == 0xDEADFA17 then return false
  let ltssm0 := link0.toUInt64 &&& ltssmStateMask
  if ltssm0 == ltssmStateL0 && !(← pcie1AspmEnabledRef.get) then
    return true
  -- Force ELBI L1 exit & prevent re-entry while MMIO is in flight
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiDbiL1ExitDis) 0x01
  let ex0 ← Hal.probeRd32 (pcie1ElbiBase + elbiAppReqExitL1)
  if ex0 != 0xDEADFA17 then
    let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppReqExitL1) (ex0 ||| 0x11)
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppXferPending) 0x01
  -- Always re-read LTSSM after asserting ELBI overrides to avoid S_L0 -> L1.2 TOCTOU race
  let frq ← Hal.cntfrq
  let t0 ← Hal.cntpct
  let maxTicks := (frq / 1000) * 25
  let mut inL0 := false
  let mut sawNonL0 := ltssm0 != ltssmStateL0
  for _ in [:25] do
    let lk ← Hal.probeRd32 (pcie1ElbiBase + elbiRdlhLinkup)
    if lk == 0xDEADFA17 then return false
    if (lk.toUInt64 &&& ltssmStateMask) == ltssmStateL0 then
      inL0 := true
      break
    sawNonL0 := true
    if (← Hal.cntpct) - t0 >= maxTicks then return false
    Hal.delayMs 1
  if !inL0 then return false
  if sawNonL0 then
    Hal.delayMs 2
  let epId ← Hal.probeRd32 pcie1Cfg0Base
  if epId == 0xDEADFA17 || epId == 0xFFFFFFFF || decodePciVid epId.toUInt64 != pciVidBroadcom then
    return false
  return true

/-- Releases temporary ELBI L1-exit override gates after guarded PCIe1 MMIO when ASPM L1 is active. -/
def allowPcie1L1Again : BaseIO Unit := do
  if !(← pcie1AspmEnabledRef.get) then return ()
  if !(← isPcie1MmioReady) then return ()
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiDbiL1ExitDis) 0x00
  let ex0 ← Hal.probeRd32 (pcie1ElbiBase + elbiAppReqExitL1)
  if ex0 != 0xDEADFA17 then
    let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppReqExitL1) (ex0 &&& (~~~(0x11 : UInt32)))
  let _ ← Hal.probeWr32 (pcie1ElbiBase + elbiAppXferPending) 0x00

def pcie1ReadCfg (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (regOff : UInt32) : BaseIO UInt32 := do
  let off := regOff.toUInt64
  if (off &&& 3) != 0 || off >= 0x1000 then return 0xFFFFFFFF
  if isQemuVirt then
    if off == 0 then return ((bcmDid4390D11be <<< 16) ||| pciVidBroadcom).toUInt32
    else return 0
  if !(← ensurePcie1AwakeForMmio) then return 0xFFFFFFFF
  let v ← Hal.probeRd32 (bus.cfg0Base + off)
  allowPcie1L1Again
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v

private def setupIatuMemRegion (obBase baseAddr limitAddr : UInt64) : BaseIO UInt64 := do
  Hal.wr32 (obBase + iatuLowerBase) baseAddr.toUInt32
  Hal.wr32 (obBase + iatuUpperBase) 0x00000000
  Hal.wr32 (obBase + iatuLimit) limitAddr.toUInt32
  Hal.wr32 (obBase + iatuLowerTarget) baseAddr.toUInt32
  Hal.wr32 (obBase + iatuUpperTarget) 0x00000000
  Hal.wr32 (obBase + iatuCr1) 0x00000000
  Hal.wr32 (obBase + iatuCr2) 0x80000000
  pollRegBit (obBase + iatuCr2) 0x80000000 1000

/-- Probes BAR0 & BAR2 sizes, clears PMCSR to D0, assigns non-overlapping BAR0/BAR2 windows
    strictly below `CFG0 (0x60FFE000)`, enables `MEM_SPACE | BUS_MASTER`, and configures
    DWC iATU Outbound Regions 1 & 2. Gated on `!isQemuVirt`. -/
def pcie1EnumBars (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if isQemuVirt then
    return ((15 : UInt64) <<< 56) ||| ((22 : UInt64) <<< 48) ||| ((0x0006 : UInt64) <<< 32) ||| pcie1Bar0BaseStd
  if !(← isPcie1LinkedL0 bus) then return 0

  let cfg0 := bus.cfg0Base
  let pmCap ← Hal.rd32 (cfg0 + pciCfgPmCap)
  if (pmCap.toUInt64 &&& 0xFF) == 0x01 then
    let pmCsr ← Hal.rd32 (cfg0 + pciCfgPmCsr)
    if (pmCsr.toUInt64 &&& 0x3) != 0 then
      Hal.wr32 (cfg0 + pciCfgPmCsr) (pmCsr &&& 0xFFFFFFFC)
      Hal.delayMs 10

  let cmd0 ← Hal.rd32 (cfg0 + pciCfgCommand)
  Hal.wr32 (cfg0 + pciCfgCommand) (cmd0 &&& 0xFFFFFFF8)

  Hal.wr32 (cfg0 + pciCfgBar0Lo) 0xFFFFFFFF
  Hal.wr32 (cfg0 + pciCfgBar0Hi) 0xFFFFFFFF
  let b0Mask := (← Hal.rd32 (cfg0 + pciCfgBar0Lo)).toUInt64
  let b0LgRaw := barMaskToSizeLog2 b0Mask
  let b0Lg : UInt64 := if b0LgRaw >= 12 && b0LgRaw <= 20 then b0LgRaw else 15

  Hal.wr32 (cfg0 + pciCfgBar2Lo) 0xFFFFFFFF
  Hal.wr32 (cfg0 + pciCfgBar2Hi) 0xFFFFFFFF
  let b2Mask := (← Hal.rd32 (cfg0 + pciCfgBar2Lo)).toUInt64
  let b2LgRaw := barMaskToSizeLog2 b2Mask
  let b2Lg : UInt64 := if b2LgRaw >= 16 && b2LgRaw <= 23 then b2LgRaw else 22

  let b0Base := bar0AlignedBase b2Lg
  let b2Base := bar2AlignedBase b2Lg
  Hal.wr32 (cfg0 + pciCfgBar0Lo) b0Base.toUInt32
  Hal.wr32 (cfg0 + pciCfgBar0Hi) 0x00000000
  Hal.wr32 (cfg0 + pciCfgBar2Lo) b2Base.toUInt32
  Hal.wr32 (cfg0 + pciCfgBar2Hi) 0x00000000

  Hal.wr32 (cfg0 + pciCfgCommand) ((cmd0 &&& 0xFFFF0000) ||| 0x0006)
  let cmd1 := (← Hal.rd32 (cfg0 + pciCfgCommand)).toUInt64 &&& 0xFFFF

  let ok1 ← setupIatuMemRegion (bus.dbiBase + pcie1IatuOb1Off) b0Base (barWindowLimit b0Base b0Lg)
  let ok2 ← setupIatuMemRegion (bus.dbiBase + pcie1IatuOb2Off) b2Base (barWindowLimit b2Base b2Lg)
  if ok1 == 0 || ok2 == 0 then return 0

  Hal.wr32 (cfg0 + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.rd32 (cfg0 + pciCfgBar0Win)
  return ((b0Lg &&& 0xFF) <<< 56) ||| ((b2Lg &&& 0xFF) <<< 48) ||| (cmd1 <<< 32) ||| (b0Base &&& 0xFFFFFFFF)

private def getActiveBar0Base (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if !(← ensurePcie1AwakeForMmio) then return 0
  let raw ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Lo)
  if raw == 0xDEADFA17 then
    allowPcie1L1Again
    return 0
  let b0 := raw.toUInt64 &&& 0xFFFFFFF0
  if b0 == pcie1Bar0BaseStd || b0 == pcie1Bar0BaseHi then return b0
  allowPcie1L1Again
  return 0

private def getActiveBar2Base (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if !(← ensurePcie1AwakeForMmio) then return 0
  let raw ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar2Lo)
  if raw == 0xDEADFA17 then
    allowPcie1L1Again
    return 0
  let b2 := raw.toUInt64 &&& 0xFFFFFFF0
  if b2 == pcie1Bar2Base4M || b2 == pcie1Bar2Base8M then return b2
  allowPcie1L1Again
  return 0

def bcmReadBar0 (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (winAddr regOff : UInt32) : BaseIO UInt32 := do
  let off := regOff.toUInt64
  if (off &&& 3) != 0 || off >= 0x1000 then return 0xFFFFFFFF
  if isQemuVirt then return 0
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then
    allowPcie1L1Again
    return 0xFFFFFFFF
  let page := winAddr.toUInt64 &&& 0xFFFFF000
  let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) page.toUInt32
  let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  let v ← Hal.probeRd32 (b0Base + off)
  allowPcie1L1Again
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v

def bcmWriteBar0 (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (winAddr regOff val : UInt32) : BaseIO Unit := do
  let off := regOff.toUInt64
  if (off &&& 3) != 0 || off >= 0x1000 then return ()
  if isQemuVirt then return ()
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then
    allowPcie1L1Again
    return ()
  let page := winAddr.toUInt64 &&& 0xFFFFF000
  let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) page.toUInt32
  let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  let _ ← Hal.probeWr32 (b0Base + off) val
  allowPcie1L1Again

private def readBackplane32 (bus : @& Hal.Pcie1Bus) (b0Base bpAddr : UInt64) : BaseIO UInt64 := do
  let page := bpAddr &&& 0xFFFFF000
  let off := bpAddr &&& 0x00000FFC
  let w ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) page.toUInt32
  let r ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  if w != 0 || r == 0xDEADFA17 then return 0xFFFFFFFF
  let v ← Hal.probeRd32 (b0Base + off)
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v.toUInt64

/-- Probes Broadcom `ChipCommon (0x18000000)` over BAR0. Returns `(1 <<< 63) | ((eromPtr & 0x7FFFFFFF) <<< 32) | chipId32`. -/
def bcmProbeBackplane (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if isQemuVirt then
    return okBit ||| ((0x180070B0 : UInt64) <<< 32) ||| 0x60054390
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  let w0 ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let r0 ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  if w0 != 0 || r0 == 0xDEADFA17 then
    allowPcie1L1Again
    return 0
  let chipIdRaw ← Hal.probeRd32 (b0Base + bcmCcRegChipId)
  let chipId := chipIdRaw.toUInt64
  if chipIdRaw == 0xDEADFA17 || chipId == 0 || chipId == 0xFFFFFFFF then
    allowPcie1L1Again
    return 0
  let _ ← Hal.probeRd32 (b0Base + bcmCcRegCaps)
  let _ ← Hal.probeRd32 (b0Base + bcmCcRegChipStatus)
  let eromPtrRaw ← Hal.probeRd32 (b0Base + bcmCcRegEromPtr)
  allowPcie1L1Again
  if eromPtrRaw == 0xDEADFA17 then return 0
  let eromPtr := eromPtrRaw.toUInt64
  return okBit ||| ((eromPtr &&& 0x7FFFFFFF) <<< 32) ||| (chipId &&& 0xFFFFFFFF)

private partial def walkEromLoop
    (bus : @& Hal.Pcie1Bus) (b0Base addr curCid presentMask d11Count armCoreId armWrapPage pcie2Page : UInt64)
    (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then
    return ((presentMask &&& 0xFF) <<< 56) ||| ((d11Count &&& 0xF) <<< 52) |||
           ((armCoreId &&& 0xFFF) <<< 40) ||| ((armWrapPage &&& 0xFFFFF) <<< 20) ||| (pcie2Page &&& 0xFFFFF)
  let ent ← readBackplane32 bus b0Base addr
  if ent == 0 || ent == 0xFFFFFFFF || eromIsEnd ent then
    return ((presentMask &&& 0xFF) <<< 56) ||| ((d11Count &&& 0xF) <<< 52) |||
           ((armCoreId &&& 0xFFF) <<< 40) ||| ((armWrapPage &&& 0xFFFFF) <<< 20) ||| (pcie2Page &&& 0xFFFFF)
  if eromIsValidCi ent then
    let cid := eromCiCoreId ent
    let m1 :=
      if cid == bcmCoreChipCommon then presentMask ||| 0x01
      else if cid == bcmCorePcie2 then presentMask ||| 0x02
      else if cid == bcmCoreArmCr4 then presentMask ||| 0x04
      else if cid == bcmCoreArmCa7 then presentMask ||| 0x08
      else if cid == bcmCoreD11 then presentMask ||| 0x10
      else if cid == bcmCoreSysMem || cid == bcmCoreSocRam then presentMask ||| 0x20
      else presentMask
    let d11' := if cid == bcmCoreD11 && d11Count < 15 then d11Count + 1 else d11Count
    let armId' := if cid == bcmCoreArmCr4 || cid == bcmCoreArmCa7 then cid else armCoreId
    walkEromLoop bus b0Base (addr + 8) cid m1 d11' armId' armWrapPage pcie2Page (fuel - 1)
  else if eromIsValidAddr ent then
    let basePage := (eromAddrBase ent) >>> 12
    let atype := eromAddrType ent
    let pcie2' := if curCid == bcmCorePcie2 && atype == 0x00 && pcie2Page == 0 then basePage else pcie2Page
    let armW' := if (curCid == bcmCoreArmCr4 || curCid == bcmCoreArmCa7) && (atype == 0x80 || atype == 0xC0) && armWrapPage == 0 then basePage else armWrapPage
    let stepAddr : UInt64 := if eromAddrIs64 ent then 8 else 4
    let nextAddr ←
      if eromAddrHasSizeDesc ent then do
        let szd ← readBackplane32 bus b0Base (addr + stepAddr)
        let stepSz : UInt64 := if (szd &&& 0x08) != 0 then 8 else 4
        pure (addr + stepAddr + stepSz)
      else
        pure (addr + stepAddr)
    walkEromLoop bus b0Base nextAddr curCid presentMask d11Count armCoreId armW' pcie2' (fuel - 1)
  else
    walkEromLoop bus b0Base (addr + 4) curCid presentMask d11Count armCoreId armWrapPage pcie2Page (fuel - 1)

private partial def walkNciEromLoop
    (bus : @& Hal.Pcie1Bus) (b0Base addr oobrBase erom1Base lastD11Off presentMask d11Count armCoreId armWrapPage pcie2Page : UInt64)
    (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then
    return ((presentMask &&& 0xFF) <<< 56) ||| ((d11Count &&& 0xF) <<< 52) |||
           ((armCoreId &&& 0xFFF) <<< 40) ||| ((armWrapPage &&& 0xFFFFF) <<< 20) ||| (pcie2Page &&& 0xFFFFF)
  let desc0 ← readBackplane32 bus b0Base addr
  if desc0 == 0 || desc0 == 0xFFFFFFFF then
    return ((presentMask &&& 0xFF) <<< 56) ||| ((d11Count &&& 0xF) <<< 52) |||
           ((armCoreId &&& 0xFFF) <<< 40) ||| ((armWrapPage &&& 0xFFFFF) <<< 20) ||| (pcie2Page &&& 0xFFFFF)
  let desc1 ← readBackplane32 bus b0Base (addr + 4)
  let woff := nciWordOffset desc1
  let cOff := nciCoreInfoOff desc1
  let cBase := if nciCoreTypeErom1 desc1 then erom1Base else oobrBase
  let coreInfo ← readBackplane32 bus b0Base (cBase + cOff)
  let cid := nciDecodeCoreId coreInfo
  let m1 :=
    if cid == bcmCoreChipCommon then presentMask ||| 0x01
    else if cid == bcmCorePcie2 then presentMask ||| 0x02
    else if cid == bcmCoreArmCr4 then presentMask ||| 0x04
    else if cid == bcmCoreArmCa7 then presentMask ||| 0x08
    else if cid == bcmCoreD11 then presentMask ||| 0x10
    else if cid == bcmCoreSysMem || cid == bcmCoreSocRam then presentMask ||| 0x20
    else presentMask
  let isNewD11 := cid == bcmCoreD11 && cOff != lastD11Off
  let d11' := if isNewD11 && d11Count < 15 then d11Count + 1 else d11Count
  let lastD11' := if cid == bcmCoreD11 then cOff else lastD11Off
  let armId' := if cid == bcmCoreArmCr4 || cid == bcmCoreArmCa7 then cid else armCoreId
  let nodePage := (nciNodePtr desc0) >>> 12
  let armW' := if (cid == bcmCoreArmCr4 || cid == bcmCoreArmCa7) && armWrapPage == 0 && nodePage != 0 then nodePage else armWrapPage
  let pcie2' ←
    if cid == bcmCorePcie2 && !nciIsMaster desc1 && woff >= 2 && pcie2Page == 0 then do
      let adesc ← readBackplane32 bus b0Base (addr + 8)
      pure ((nciSlaveBase adesc) >>> 12)
    else
      pure pcie2Page
  if woff == 0 then
    return ((m1 &&& 0xFF) <<< 56) ||| ((d11' &&& 0xF) <<< 52) |||
           ((armId' &&& 0xFFF) <<< 40) ||| ((armW' &&& 0xFFFFF) <<< 20) ||| (pcie2' &&& 0xFFFFF)
  else
    walkNciEromLoop bus b0Base (nciNextDescAddr addr desc1) oobrBase erom1Base lastD11' m1 d11' armId' armW' pcie2' (fuel - 1)

/-- Walks Broadcom EROM (supporting both BOOKER NCI `CID_TYPE=6` and classic AI `CID_TYPE=1`).
    Gated on `!isQemuVirt`. -/
def bcmProbeErom (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if isQemuVirt then
    return ((0x3B : UInt64) <<< 56) ||| ((2 : UInt64) <<< 52) |||
           (bcmCoreArmCa7 <<< 40) ||| ((0x1851C : UInt64) <<< 20) ||| 0x18002
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  let chipId ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegChipId)
  let eromPtr ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegEromPtr)
  if eromPtr < 0x18000000 || eromPtr >= 0x19000000 then
    allowPcie1L1Again
    return 0
  let res ←
    if decodeChipType chipId == bcmSociNci then
      walkNciEromLoop bus b0Base eromPtr (nciOobrBase eromPtr) (nciErom1Base eromPtr) 0xFFFF 0 0 0 0 0 256
    else
      walkEromLoop bus b0Base eromPtr 0 0 0 0 0 0 256
  let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  allowPcie1L1Again
  return res

private partial def findCoreNciLoop
    (bus : @& Hal.Pcie1Bus) (b0Base addr oobrBase erom1Base targetCid foundWrap foundCore : UInt64)
    (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return (foundWrap <<< 32) ||| (foundCore &&& 0xFFFFFFFF)
  let desc0 ← readBackplane32 bus b0Base addr
  if desc0 == 0 || desc0 == 0xFFFFFFFF then
    return (foundWrap <<< 32) ||| (foundCore &&& 0xFFFFFFFF)
  let desc1 ← readBackplane32 bus b0Base (addr + 4)
  let woff := nciWordOffset desc1
  let cOff := nciCoreInfoOff desc1
  let cBase := if nciCoreTypeErom1 desc1 then erom1Base else oobrBase
  let coreInfo ← readBackplane32 bus b0Base (cBase + cOff)
  let cid := nciDecodeCoreId coreInfo
  let w' := if cid == targetCid && foundWrap == 0 then nciNodePtr desc0 else foundWrap
  let c' ←
    if cid == targetCid && !nciIsMaster desc1 && woff >= 2 && foundCore == 0 then do
      let adesc ← readBackplane32 bus b0Base (addr + 8)
      pure (nciSlaveBase adesc)
    else
      pure foundCore
  if (w' != 0 && c' != 0) || woff == 0 then
    return (w' <<< 32) ||| (c' &&& 0xFFFFFFFF)
  else
    findCoreNciLoop bus b0Base (nciNextDescAddr addr desc1) oobrBase erom1Base targetCid w' c' (fuel - 1)

private partial def findCoreAiLoop
    (bus : @& Hal.Pcie1Bus) (b0Base addr curCid targetCid foundWrap foundCore : UInt64)
    (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return (foundWrap <<< 32) ||| (foundCore &&& 0xFFFFFFFF)
  let ent ← readBackplane32 bus b0Base addr
  if ent == 0 || ent == 0xFFFFFFFF || eromIsEnd ent then
    return (foundWrap <<< 32) ||| (foundCore &&& 0xFFFFFFFF)
  if eromIsValidCi ent then
    findCoreAiLoop bus b0Base (addr + 8) (eromCiCoreId ent) targetCid foundWrap foundCore (fuel - 1)
  else if eromIsValidAddr ent then
    let atype := eromAddrType ent
    let baseA := eromAddrBase ent
    let c' := if curCid == targetCid && atype == 0x00 && foundCore == 0 then baseA else foundCore
    let w' := if curCid == targetCid && (atype == 0x80 || atype == 0xC0) && foundWrap == 0 then baseA else foundWrap
    let stepAddr : UInt64 := if eromAddrIs64 ent then 8 else 4
    let nextAddr ←
      if eromAddrHasSizeDesc ent then do
        let szd ← readBackplane32 bus b0Base (addr + stepAddr)
        let stepSz : UInt64 := if (szd &&& 0x08) != 0 then 8 else 4
        pure (addr + stepAddr + stepSz)
      else
        pure (addr + stepAddr)
    if w' != 0 && c' != 0 then
      return (w' <<< 32) ||| (c' &&& 0xFFFFFFFF)
    else
      findCoreAiLoop bus b0Base nextAddr curCid targetCid w' c' (fuel - 1)
  else
    findCoreAiLoop bus b0Base (addr + 4) curCid targetCid foundWrap foundCore (fuel - 1)

/-- Locates `(wrapBase <<< 32) | coreBase` for `coreId` on both NCI and AI EROMs. Gated on `!isQemuVirt`. -/
def bcmFindCoreBase (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (coreId : UInt32) : BaseIO UInt64 := do
  let cid64 := coreId.toUInt64
  if isQemuVirt then
    if cid64 == bcmCoreChipCommon then return ((0x1851E000 : UInt64) <<< 32) ||| 0x18000000
    else if cid64 == bcmCorePcie2 then return ((0x1851B000 : UInt64) <<< 32) ||| 0x18002000
    else if cid64 == bcmCoreArmCa7 then return ((0x1851C000 : UInt64) <<< 32) ||| 0x18003000
    else if cid64 == bcmCoreSysMem then return ((0x1851D000 : UInt64) <<< 32) ||| 0x18004000
    else return 0
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  let chipId ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegChipId)
  let eromPtr ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegEromPtr)
  if eromPtr < 0x18000000 || eromPtr >= 0x19000000 then
    allowPcie1L1Again
    return 0
  let res ←
    if decodeChipType chipId == bcmSociNci then
      findCoreNciLoop bus b0Base eromPtr (nciOobrBase eromPtr) (nciErom1Base eromPtr) cid64 0 0 256
    else
      findCoreAiLoop bus b0Base eromPtr 0 cid64 0 0 256
  let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  allowPcie1L1Again
  return res

/-- Programs `PCI_BAR1_WIN (CFG0 + 0x84)` for 4 MiB-aligned `bpWin`. Gated on `!isQemuVirt`. -/
def bcmSetBar2Win (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (bpWin : UInt32) : BaseIO UInt32 := do
  let w64 := bpWin.toUInt64
  if (w64 &&& 0x003FFFFF) != 0 then return 0xFFFFFFFF
  if isQemuVirt then return bpWin
  if !(← ensurePcie1AwakeForMmio) then return 0xFFFFFFFF
  let w ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar1Win) w64.toUInt32
  let v ← if w == 0 then Hal.probeRd32 (bus.cfg0Base + pciCfgBar1Win) else pure 0xDEADFA17
  allowPcie1L1Again
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v

private def ensureBar1Win (bus : @& Hal.Pcie1Bus) (bpAddr : UInt64) : BaseIO Bool := do
  let wantWin := bar2BpWindow bpAddr
  let curRaw ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar1Win)
  if curRaw == 0xDEADFA17 then return false
  let curWin := curRaw.toUInt64 &&& 0xFFC00000
  if curWin != wantWin then
    let w ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar1Win) wantWin.toUInt32
    let r ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar1Win)
    if w != 0 || r == 0xDEADFA17 then return false
  return true

private def ramRead32Internal (bus : @& Hal.Pcie1Bus) (b2Base bpAddr : UInt64) : BaseIO UInt64 := do
  if !(← ensureBar1Win bus bpAddr) then return 0xFFFFFFFF
  let v ← Hal.probeRd32 (b2Base + bar2WinOffset bpAddr)
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v.toUInt64

private def ramWrite32Internal (bus : @& Hal.Pcie1Bus) (b2Base bpAddr val : UInt64) : BaseIO Bool := do
  if !(← ensureBar1Win bus bpAddr) then return false
  let w ← Hal.probeWr32 (b2Base + bar2WinOffset bpAddr) val.toUInt32
  return w == 0

/-- Bounds-checked 32-bit BAR2 TCM read (`off < 4 MiB`, 4-byte aligned). Gated on `!isQemuVirt`. -/
def bcmTcmRead32 (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (off : UInt32) : BaseIO UInt32 := do
  let off64 := off.toUInt64
  if (off64 &&& 3) != 0 || off64 >= bcmBar2WinSize then return 0xFFFFFFFF
  if isQemuVirt then return 0
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0xFFFFFFFF
  let v ← Hal.probeRd32 (b2 + off64)
  allowPcie1L1Again
  return if v == 0xDEADFA17 then 0xFFFFFFFF else v

/-- Bounds-checked 32-bit BAR2 TCM write (`off < 4 MiB`, 4-byte aligned). Gated on `!isQemuVirt`. -/
def bcmTcmWrite32 (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (off val : UInt32) : BaseIO UInt32 := do
  let off64 := off.toUInt64
  if (off64 &&& 3) != 0 || off64 >= bcmBar2WinSize then return 0
  if isQemuVirt then return 1
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0
  let w ← Hal.probeWr32 (b2 + off64) val
  allowPcie1L1Again
  return if w == 0 then 1 else 0

/-- Auto-window-switching 32-bit read across dongle RAM (`bpAddr < 16 MiB`). Gated on `!isQemuVirt`. -/
def bcmRamRead32 (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (bpAddr : UInt32) : BaseIO UInt32 := do
  let a64 := bpAddr.toUInt64
  if (a64 &&& 3) != 0 || a64 >= 0x01000000 then return 0xFFFFFFFF
  if isQemuVirt then return 0
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0xFFFFFFFF
  let v ← ramRead32Internal bus b2 a64
  allowPcie1L1Again
  return v.toUInt32

/-- Auto-window-switching 32-bit write across dongle RAM (`bpAddr < 16 MiB`). Gated on `!isQemuVirt`. -/
def bcmRamWrite32 (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (bpAddr val : UInt32) : BaseIO UInt32 := do
  let a64 := bpAddr.toUInt64
  if (a64 &&& 3) != 0 || a64 >= 0x01000000 then return 0
  if isQemuVirt then return 1
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0
  let ok ← ramWrite32Internal bus b2 a64 val.toUInt64
  allowPcie1L1Again
  return if ok then 1 else 0

private partial def findNciDmpCtrlLoop
    (bus : @& Hal.Pcie1Bus) (b0Base addr oobrBase erom1Base targetCid : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  if fuel == 0 then return 0
  let desc0 ← readBackplane32 bus b0Base addr
  if desc0 == 0 || desc0 == 0xFFFFFFFF then return 0
  let desc1 ← readBackplane32 bus b0Base (addr + 4)
  let woff := nciWordOffset desc1
  let cOff := nciCoreInfoOff desc1
  let isErom1 := nciCoreTypeErom1 desc1
  let cBase := if isErom1 then erom1Base else oobrBase
  let coreInfo ← readBackplane32 bus b0Base (cBase + cOff)
  let cid := nciDecodeCoreId coreInfo
  if cid == targetCid && !isErom1 then
    return oobrBase + cOff + bcmNciDmpCtrlOff
  if woff == 0 then return 0
  findNciDmpCtrlLoop bus b0Base (nciNextDescAddr addr desc1) oobrBase erom1Base targetCid (fuel - 1)

private def findNciCoreDmpCtrlAddr (bus : @& Hal.Pcie1Bus) (b0Base targetCid : UInt64) : BaseIO UInt64 := do
  let chipId ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegChipId)
  if decodeChipType chipId != bcmSociNci then return 0
  let eromPtr ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegEromPtr)
  if eromPtr < 0x18000000 || eromPtr >= 0x19000000 then return 0
  findNciDmpCtrlLoop bus b0Base eromPtr (nciOobrBase eromPtr) (nciErom1Base eromPtr) targetCid 256

/-- Halts (`halt != 0`) or boots (`halt == 0`) Broadcom `ARMCA7`/`ARMCR4` supporting both
    BOOKER NCI (`0x185xxxxx`) and classic AXI AIDMP (`0x181xxxxx`). Gated on `!isQemuVirt`. -/
def bcmArmHaltReset (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (armWrapBase halt : UInt32) : BaseIO UInt64 := do
  let wBase := armWrapBase.toUInt64
  if (wBase &&& 0xFFF) != 0 then return 0
  let validWrap := (wBase >= 0x18500000 && wBase < 0x18600000) || (wBase >= 0x18100000 && wBase < 0x18200000)
  if !validWrap then return 0
  if isQemuVirt then
    let rb : UInt64 := if halt != 0 then (bcmSicfCpuHalt ||| bcmSicfClockEn) else bcmSicfClockEn
    return ((1 : UInt64) <<< 32) ||| rb
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  if wBase >= 0x18500000 && wBase < 0x18600000 then
    let dmpAddr ← findNciCoreDmpCtrlAddr bus b0Base bcmCoreArmCa7
    let dmpPage := dmpAddr &&& 0xFFFFF000
    let dmpOff := dmpAddr &&& 0x00000FFF
    Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) wBase.toUInt32
    let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
    let rst0 := (← Hal.rd32 (b0Base + bcmNciIdmResetCtrl)).toUInt64
    let isUp := (rst0 &&& bcmNciIdmResetEntry) == 0
    if dmpPage != 0 then
      Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) dmpPage.toUInt32
      let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
      let dmp0 := (← Hal.rd32 (b0Base + dmpOff)).toUInt64
      let isHalt := (dmp0 &&& bcmSicfCpuHalt) != 0
      if halt.toUInt64 != 0 then
        if !(isUp && isHalt) then
          let d1 := (dmp0 &&& 0xFFFFFFFC) ||| bcmSicfCpuHalt
          Hal.wr32 (b0Base + dmpOff) (dmp0 &&& 0xFFFFFFFC).toUInt32
          Hal.delayMs 1
          Hal.wr32 (b0Base + dmpOff) d1.toUInt32
          Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) wBase.toUInt32
          let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
          Hal.wr32 (b0Base + bcmNciIdmResetCtrl) (rst0 ||| bcmNciIdmResetEntry).toUInt32
          Hal.delayMs 1
          Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) dmpPage.toUInt32
          let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
          Hal.wr32 (b0Base + dmpOff) (d1 ||| bcmSicfClockEn ||| bcmSicfFgc).toUInt32
          Hal.delayMs 1
          Hal.wr32 (b0Base + dmpOff) d1.toUInt32
          Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) wBase.toUInt32
          let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
          Hal.wr32 (b0Base + bcmNciIdmResetCtrl) (rst0 &&& 0xFFFFFFFE).toUInt32
          Hal.delayMs 1
          Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) dmpPage.toUInt32
          let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
          Hal.wr32 (b0Base + dmpOff) (d1 ||| bcmSicfClockEn ||| bcmSicfFgc).toUInt32
          Hal.delayMs 1
          Hal.wr32 (b0Base + dmpOff) (d1 ||| bcmSicfClockEn).toUInt32
      else
        if !isUp then
          Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) wBase.toUInt32
          let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
          Hal.wr32 (b0Base + bcmNciIdmResetCtrl) (rst0 &&& 0xFFFFFFFE).toUInt32
          Hal.delayMs 1
          Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) dmpPage.toUInt32
          let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
        let dRun := (dmp0 &&& 0xFFFFFFDF) ||| bcmSicfClockEn
        Hal.wr32 (b0Base + dmpOff) dRun.toUInt32
        Hal.delayMs 1
      let rb := (← Hal.rd32 (b0Base + dmpOff)).toUInt64
      Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
      let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
      allowPcie1L1Again
      return ((1 : UInt64) <<< 32) ||| (rb &&& 0xFFFFFFFF)
    else
      if halt.toUInt64 != 0 then
        Hal.wr32 (b0Base + bcmNciIdmResetCtrl) (rst0 ||| bcmNciIdmResetEntry).toUInt32
      else
        Hal.wr32 (b0Base + bcmNciIdmResetCtrl) (rst0 &&& 0xFFFFFFFE).toUInt32
      Hal.delayMs 1
      let rb := (← Hal.rd32 (b0Base + bcmNciIdmResetCtrl)).toUInt64
      Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
      let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
      allowPcie1L1Again
      return ((1 : UInt64) <<< 32) ||| (rb &&& 0xFFFFFFFF)
  else
    Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) wBase.toUInt32
    let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
    Hal.wr32 (b0Base + bcmAidmpResetCtrl) 0x00000001
    let _ ← Hal.rd32 (b0Base + bcmAidmpResetCtrl)
    Hal.delayMs 1
    let baseBits : UInt64 := if halt.toUInt64 != 0 then (bcmSicfCpuHalt ||| bcmSicfClockEn) else bcmSicfClockEn
    Hal.wr32 (b0Base + bcmAidmpIoCtrl) (baseBits ||| bcmSicfFgc).toUInt32
    let _ ← Hal.rd32 (b0Base + bcmAidmpIoCtrl)
    Hal.delayMs 1
    Hal.wr32 (b0Base + bcmAidmpResetCtrl) 0x00000000
    let _ ← Hal.rd32 (b0Base + bcmAidmpResetCtrl)
    Hal.delayMs 1
    Hal.wr32 (b0Base + bcmAidmpIoCtrl) baseBits.toUInt32
    let ioRb := (← Hal.rd32 (b0Base + bcmAidmpIoCtrl)).toUInt64
    Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
    let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
    allowPcie1L1Again
    return ((1 : UInt64) <<< 32) ||| (ioRb &&& 0xFFFFFFFF)

private partial def sumArmCr4BanksLoop
    (bus : @& Hal.Pcie1Bus) (b0Base bankIdx rem acc : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return acc
  Hal.wr32 (b0Base + bcmArmCr4BankIdx) bankIdx.toUInt32
  let binfo := (← Hal.rd32 (b0Base + bcmArmCr4BankInfo)).toUInt64
  sumArmCr4BanksLoop bus b0Base (bankIdx + 1) (rem - 1) (acc + armCr4BankBytes binfo)

private def measureArmCr4TcmBytes (bus : @& Hal.Pcie1Bus) (b0Base : UInt64) : BaseIO UInt64 := do
  let armFound ← bcmFindCoreBase false bus bcmCoreArmCr4.toUInt32
  let armBase := armFound &&& 0xFFFFF000
  let armWrap := armFound >>> 32
  if armBase < 0x18000000 || armBase >= 0x18100000 then return 0
  if armWrap >= 0x18100000 && armWrap < 0x18200000 then
    if !(← ensurePcie1AwakeForMmio) then return 0
    Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) armWrap.toUInt32
    let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
    let rst := (← Hal.rd32 (b0Base + bcmAidmpResetCtrl)).toUInt64
    if (rst &&& 1) != 0 then
      let _ ← bcmArmHaltReset false bus armWrap.toUInt32 1
  if !(← ensurePcie1AwakeForMmio) then return 0
  Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) armBase.toUInt32
  let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
  let corecap := (← Hal.rd32 (b0Base + bcmArmCr4CoreCap)).toUInt64
  let nab := corecap &&& 0xF
  let nbb := (corecap >>> 4) &&& 0xF
  let totb := if nab + nbb <= 32 then nab + nbb else 32
  let total ← sumArmCr4BanksLoop bus b0Base 0 totb 0
  Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
  return total

private partial def sumSysMemBanksLoop
    (b0Base bankIdx rem acc : UInt64) : BaseIO UInt64 := do
  if rem == 0 then return acc
  Hal.wr32 (b0Base + bcmSysMemBankIdx) bankIdx.toUInt32
  let binfo := (← Hal.rd32 (b0Base + bcmSysMemBankInfo)).toUInt64
  sumSysMemBanksLoop b0Base (bankIdx + 1) (rem - 1) (acc + sysmemBankBytes binfo)

private def measureSysmemBytes (bus : @& Hal.Pcie1Bus) (b0Base : UInt64) : BaseIO UInt64 := do
  let smFound ← bcmFindCoreBase false bus bcmCoreSysMem.toUInt32
  let smBase := smFound &&& 0xFFFFF000
  if smBase < 0x18000000 || smBase >= 0x19000000 then return 0
  if !(← ensurePcie1AwakeForMmio) then return 0
  let smRev := (smFound >>> 12) &&& 0xFF
  Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) smBase.toUInt32
  let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
  let coreInfo := (← Hal.rd32 (b0Base + bcmSysMemCoreInfo)).toUInt64
  let ramb := sysmemRamBanks coreInfo smRev
  let romb := sysmemRomBanks coreInfo smRev
  let ramBytes ← sumSysMemBanksLoop b0Base romb ramb 0
  Hal.wr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.rd32 (bus.cfg0Base + pciCfgBar0Win)
  return ramBytes

/-- Returns `(ramBase <<< 32) | ramSize` for `BCM4390`, `BCM4383`, or SysMem chips. -/
def bcmSysmemSize (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO UInt64 := do
  if isQemuVirt then return (bcm4390RamBase <<< 32) ||| bcm4390RamSize
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  let chipId ← readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegChipId)
  if decodeChipId chipId == bcmChipId4390 then
    allowPcie1L1Again
    return (bcm4390RamBase <<< 32) ||| bcm4390RamSize
  if decodeChipId chipId == bcmChipId4383 then
    let tcm ← measureArmCr4TcmBytes bus b0Base
    allowPcie1L1Again
    if tcm == 0 then return 0
    return (bcm4383RamBase <<< 32) ||| (tcm &&& 0xFFFFFFFF)
  let measured ← measureSysmemBytes bus b0Base
  allowPcie1L1Again
  if measured == 0 then return 0
  return ((0x00200000 : UInt64) <<< 32) ||| (measured &&& 0xFFFFFFFF)

/-- Reads `PCIe2 + 0xA74` (`dar_security_status`, bit 1 = `DAR_SEC_SBOOT_MASK`). -/
def bcmDarSecStatus (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) : BaseIO UInt32 := do
  if isQemuVirt then return 0
  let pcie2Found ← bcmFindCoreBase false bus bcmCorePcie2.toUInt32
  let pcie2Base := pcie2Found &&& 0xFFFFF000
  if pcie2Base < 0x18000000 || pcie2Base >= 0x18100000 then return 0
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  let w0 ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) pcie2Base.toUInt32
  let r0 ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  let v ← if w0 == 0 && r0 != 0xDEADFA17 then Hal.probeRd32 (b0Base + bcmPcie2DarSecStat) else pure 0xDEADFA17
  let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
  allowPcie1L1Again
  return if v == 0xDEADFA17 then 0 else v

private partial def writeZeroWordsLoop (bus : @& Hal.Pcie1Bus) (b2Base addr count : UInt64) : BaseIO Unit := do
  if count == 0 then return ()
  let _ ← ramWrite32Internal bus b2Base addr 0
  writeZeroWordsLoop bus b2Base (addr + 4) (count - 1)

private partial def writeRngWordsLoop (bus : @& Hal.Pcie1Bus) (b2Base addr idx : UInt64) : BaseIO Unit := do
  if idx >= 32 then return ()
  let w := ((0xA5C35A3C : UInt64) ^^^ (idx <<< 24) ^^^ (idx <<< 12) ^^^ (idx + 0x51100001)) &&& 0xFFFFFFFF
  let _ ← ramWrite32Internal bus b2Base (addr + (idx <<< 2)) w
  writeRngWordsLoop bus b2Base addr (idx + 1)

def bcmWriteRngRtlv (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (ramTop : UInt32) : BaseIO UInt32 := do
  let top64 := ramTop.toUInt64
  if (top64 &&& 3) != 0 || top64 < 0x00100000 || top64 > 0x01000000 then return 0
  let destAddr := top64 - 136
  if isQemuVirt then return destAddr.toUInt32
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0
  writeRngWordsLoop bus b2 destAddr 0
  let _ ← ramWrite32Internal bus b2 (destAddr + 128) (bcmRtlvLenWord bcmRtlvRngSig 128)
  let _ ← ramWrite32Internal bus b2 (destAddr + 132) bcmRtlvRngSig
  allowPcie1L1Again
  return destAddr.toUInt32

def bcmWriteSbootTail (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus)
    (fwAddr fwLen sigAddr sigLen ramTop : UInt32) : BaseIO UInt64 := do
  let fwA := fwAddr.toUInt64
  let fwL := fwLen.toUInt64
  let sigA := sigAddr.toUInt64
  let sigAligned := bcmRoundUp4 sigLen.toUInt64
  let top64 := ramTop.toUInt64
  if sigAligned == 0 || (sigA &&& 3) != 0 || (top64 &&& 3) != 0 then return 0
  if sigA + sigAligned + 8 != top64 then return 0
  if sigA < (fwA + fwL + bcmBlHeapGap + bcmBlHeapSize + 256) then return 0
  let vstatAddr := sigA - 48
  let mmapAddr := vstatAddr - 96
  let endAddr := mmapAddr - 8
  if isQemuVirt then return (vstatAddr <<< 32) ||| (endAddr &&& 0xFFFFFFFF)
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0
  let _ ← ramWrite32Internal bus b2 (sigA + sigAligned) (bcmRtlvLenWord bcmRtlvFwSig sigAligned)
  let _ ← ramWrite32Internal bus b2 (sigA + sigAligned + 4) bcmRtlvFwSig
  writeZeroWordsLoop bus b2 vstatAddr 10
  let _ ← ramWrite32Internal bus b2 (vstatAddr + 40) (bcmRtlvLenWord bcmRtlvStatus 40)
  let _ ← ramWrite32Internal bus b2 (vstatAddr + 44) bcmRtlvStatus
  writeZeroWordsLoop bus b2 mmapAddr 22
  let heapStart := bcmRoundUp4 (fwA + fwL + bcmBlHeapGap)
  let heapEnd := heapStart + bcmBlHeapSize
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x20) vstatAddr
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x24) (vstatAddr + 40)
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x28) fwA
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x2C) (fwA + fwL)
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x30) sigA
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x34) (sigA + sigAligned)
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x38) heapStart
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 0x3C) heapEnd
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 88) (bcmRtlvLenWord bcmRtlvMemMap 88)
  let _ ← ramWrite32Internal bus b2 (mmapAddr + 92) bcmRtlvMemMap
  let _ ← ramWrite32Internal bus b2 endAddr (bcmRtlvLenWord bcmRtlvEnd 0)
  let _ ← ramWrite32Internal bus b2 (endAddr + 4) bcmRtlvEnd
  allowPcie1L1Again
  return (vstatAddr <<< 32) ||| (endAddr &&& 0xFFFFFFFF)

private partial def pollSharedAddrRangeLoop
    (bus : @& Hal.Pcie1Bus) (b2Base tailAddr ramBase ramEnd preBootWord : UInt64) (fuel : UInt32) : BaseIO UInt64 := do
  let v ← ramRead32Internal bus b2Base tailAddr
  if isValidSharedAddrInRange v ramBase ramEnd preBootWord then return v
  if fuel == 0 then return v
  Hal.delayMs 1
  pollSharedAddrRangeLoop bus b2Base tailAddr ramBase ramEnd preBootWord (fuel - 1)

def bcmArmBootAndWait (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus)
    (armWrapBase tcmSize timeoutMs : UInt32) : BaseIO UInt64 := do
  let tsz := tcmSize.toUInt64
  if tsz < 0x1000 || tsz > 0x00400000 || (tsz &&& 3) != 0 then return 0
  if isQemuVirt then
    return okBit ||| ((0x00000007 : UInt64) <<< 32) ||| 0x005B8000
  let pcie2Found ← bcmFindCoreBase false bus bcmCorePcie2.toUInt32
  let pcie2Base := pcie2Found &&& 0xFFFFF000
  let b2 ← getActiveBar2Base bus
  if b2 == 0 then return 0
  let b0Base ← getActiveBar0Base bus
  let chipId ← if b0Base != 0 then readBackplane32 bus b0Base (bcmSiEnumBase + bcmCcRegChipId) else pure 0
  let ramBase : UInt64 :=
    if decodeChipId chipId == bcmChipId4390 then bcm4390RamBase
    else if decodeChipId chipId == bcmChipId4383 then bcm4383RamBase
    else if tsz == bcm4390RamSize then bcm4390RamBase
    else 0
  let ramEnd : UInt64 := ramBase + tsz
  let tailAddr := ramEnd - 4
  let preBootWord ← ramRead32Internal bus b2 tailAddr

  if pcie2Base >= 0x18000000 && pcie2Base < 0x18100000 && b0Base != 0 then
    let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) pcie2Base.toUInt32
    let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)
    let ist ← Hal.probeRd32 (b0Base + bcmPcie2DarIntStat)
    if ist != 0 && ist != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (b0Base + bcmPcie2DarIntStat) ist
    let mb ← Hal.probeRd32 (b0Base + bcmPcie2DarMboxInt)
    if mb != 0 && mb != 0xDEADFA17 then
      let _ ← Hal.probeWr32 (b0Base + bcmPcie2DarMboxInt) mb
    let _ ← Hal.probeWr32 (bus.cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
    let _ ← Hal.probeRd32 (bus.cfg0Base + pciCfgBar0Win)

  let bootRes ← bcmArmHaltReset false bus armWrapBase 0
  if (bootRes >>> 32) == 0 then return 0
  if !(← ensurePcie1AwakeForMmio) then return 0
  let ms := if timeoutMs.toUInt64 <= 5000 then timeoutMs else 5000
  let shAddr ← pollSharedAddrRangeLoop bus b2 tailAddr ramBase ramEnd preBootWord ms
  if isValidSharedAddrInRange shAddr ramBase ramEnd preBootWord then
    let flags ← ramRead32Internal bus b2 shAddr
    allowPcie1L1Again
    return okBit ||| ((flags &&& 0x7FFFFFFF) <<< 32) ||| (shAddr &&& 0xFFFFFFFF)
  else
    allowPcie1L1Again
    return ((shAddr &&& 0x7FFFFFFF) <<< 32)

/-- Rings `BCM4390` PCIe2 H2D Doorbell 0 (`+0xA20`) using `@& Hal.BcmBarWin`. Gated on `!isQemuVirt`. -/
def bcmRingH2dDoorbell (isQemuVirt : Bool) (bus : @& Hal.Pcie1Bus) (win : @& Hal.BcmBarWin) (val : UInt32) : BaseIO UInt64 := do
  let pBase := win.pcie2Core
  if (pBase &&& 0xFFF) != 0 || pBase < 0x18000000 || pBase >= 0x18100000 then return 0
  if isQemuVirt then return 1
  let b0Base ← getActiveBar0Base bus
  if b0Base == 0 then return 0
  let w0 ← Hal.probeWr32 (win.pcie1Cfg0Base + pciCfgBar0Win) pBase.toUInt32
  let r0 ← Hal.probeRd32 (win.pcie1Cfg0Base + pciCfgBar0Win)
  let w1 ← if w0 == 0 && r0 != 0xDEADFA17 then Hal.probeWr32 (b0Base + bcmPcie2DarH2dDb0) val else pure 1
  let _ ← Hal.probeWr32 (win.pcie1Cfg0Base + pciCfgBar0Win) bcmSiEnumBase.toUInt32
  let _ ← Hal.probeRd32 (win.pcie1Cfg0Base + pciCfgBar0Win)
  allowPcie1L1Again
  return if w1 == 0 then 1 else 0

/-! ## 5. Pure-Lean Broadcom IPC v9 MsgBuf / Flowring Descriptor Builders & Parsers -/

/-- Builds a 32-byte `host_rxbuf_post_t` (`MSG_TYPE_RXBUF_POST = 0x11`) directly at `descPa`. -/
def buildRxbufPost (descPa : UInt64) (pktId bufLen : UInt32) (bufPhys : UInt64) : BaseIO Bool := do
  let pid := pktId.toUInt64
  let blen := bufLen.toUInt64
  if descPa == 0 || pid == 0 || blen < 64 || blen > 4096 || bufPhys == 0 then return false
  Hal.memzero descPa rxPostItemSize
  Hal.wr8 (descPa + rxpOffMsgType) msgTypeRxBufPost.toUInt8
  Hal.wr32LeMem (descPa + rxpOffReqId) pktId
  Hal.wr16LeMem (descPa + rxpOffMetaLen) 0
  Hal.wr16LeMem (descPa + rxpOffDataLen) bufLen.toUInt16
  Hal.wr64LeMem (descPa + rxpOffMetaAddr) 0
  Hal.wr64LeMem (descPa + rxpOffDataAddr) bufPhys
  Hal.dcacheCivac descPa rxPostItemSize
  return true

/-- Parses a 32-byte `host_rxbuf_post_t` at `descPa`. Returns `some (pktId, dataLen, dataAddr)` or `none`. -/
def parseRxbufPost (descPa : UInt64) : BaseIO (Option (UInt32 × UInt16 × UInt64)) := do
  if descPa == 0 then return none
  let mt ← Hal.rd8 (descPa + rxpOffMsgType)
  if mt.toUInt64 != msgTypeRxBufPost then return none
  let pktId ← Hal.rd32LeMem (descPa + rxpOffReqId)
  let dataLen ← Hal.rd16LeMem (descPa + rxpOffDataLen)
  let dataAddr ← Hal.rd64LeMem (descPa + rxpOffDataAddr)
  return some (pktId, dataLen, dataAddr)

/-- Builds a 48-byte `host_txbuf_post_v1_t` (`MSG_TYPE_TX_POST = 0x0F`) directly at `descPa`,
    copying the 14-byte Ethernet II header from `ethHdrPa` inline into `txhdr[0..13]` and
    setting `data_buf_addr = dataPhys + 14`, `data_len = ethLen - 14`. -/
def buildTxPost (descPa ethHdrPa : UInt64) (pktId ethLen : UInt32) (dataPhys : UInt64) : BaseIO Bool := do
  let pid := pktId.toUInt64
  let elen := ethLen.toUInt64
  if descPa == 0 || ethHdrPa == 0 || pid == 0 || elen < ethHdrLen || elen > 1600 || dataPhys == 0 then
    return false
  Hal.memzero descPa txPostBaseItemSize
  Hal.wr8 (descPa + txpOffMsgType) msgTypeTxPost.toUInt8
  Hal.wr32LeMem (descPa + txpOffReqId) pktId
  Hal.memmove (descPa + txpOffTxHdr) ethHdrPa ethHdrLen
  Hal.wr8 (descPa + txpOffFlags) pktFlagFrame8023.toUInt8
  Hal.wr8 (descPa + txpOffSegCnt) 1
  Hal.wr64LeMem (descPa + txpOffMetaAddr) 0
  Hal.wr64LeMem (descPa + txpOffDataAddr) (txPayloadAddr dataPhys)
  Hal.wr16LeMem (descPa + txpOffMetaLen) 0
  Hal.wr16LeMem (descPa + txpOffDataLen) (txPayloadLen elen).toUInt16
  Hal.dcacheCivac descPa txPostBaseItemSize
  return true

/-- Parses a 48-byte `host_txbuf_post_v1_t` at `descPa`. Returns `some (pktId, flags, dataLen, dataAddr)` or `none`. -/
def parseTxPost (descPa : UInt64) : BaseIO (Option (UInt32 × UInt8 × UInt16 × UInt64)) := do
  if descPa == 0 then return none
  let mt ← Hal.rd8 (descPa + txpOffMsgType)
  let segCnt ← Hal.rd8 (descPa + txpOffSegCnt)
  if mt.toUInt64 != msgTypeTxPost || segCnt != 1 then return none
  let pktId ← Hal.rd32LeMem (descPa + txpOffReqId)
  let flags ← Hal.rd8 (descPa + txpOffFlags)
  let dataLen ← Hal.rd16LeMem (descPa + txpOffDataLen)
  let dataAddr ← Hal.rd64LeMem (descPa + txpOffDataAddr)
  return some (pktId, flags, dataLen, dataAddr)

/-- Builds a 40-byte `tx_flowring_create_request_t` (`MSG_TYPE_FLOW_RING_CREATE = 0x03`) directly at `descPa`. -/
def buildFlowCreateReq (descPa : UInt64)
    (reqId flowId maxItems daHi16 daLo32 saHi16 saLo32 : UInt32) (ringPhys : UInt64) : BaseIO Bool := do
  let fid := flowId.toUInt64
  let mit := maxItems.toUInt64
  if descPa == 0 || fid < flowRingFirstId || fid > 512 || mit < 8 || mit > 1024 || ringPhys == 0 then
    return false
  Hal.memzero descPa flowCreateReqItemSize
  Hal.wr8 (descPa + flcOffMsgType) msgTypeFlowRingCreate.toUInt8
  Hal.wr32LeMem (descPa + flcOffReqId) reqId
  for i in [:6] do
    Hal.wr8 (descPa + flcOffDa + i.toUInt64) (macByte daHi16.toUInt64 daLo32.toUInt64 i.toUInt64).toUInt8
    Hal.wr8 (descPa + flcOffSa + i.toUInt64) (macByte saHi16.toUInt64 saLo32.toUInt64 i.toUInt64).toUInt8
  Hal.wr16LeMem (descPa + flcOffFlowId) flowId.toUInt16
  Hal.wr16LeMem (descPa + flcOffMaxItems) maxItems.toUInt16
  Hal.wr16LeMem (descPa + flcOffLenItem) txPostBaseItemSize.toUInt16
  Hal.wr64LeMem (descPa + flcOffRingPtr) ringPhys
  Hal.dcacheCivac descPa flowCreateReqItemSize
  return true

/-- Parses a 24-byte `ring_create_response_t` (`MSG_TYPE_FLOW_RING_CREATE_CMPLT = 0x04`) at `descPa`. -/
def parseFlowCreateCmplt (descPa : UInt64) : BaseIO UInt64 := do
  if descPa == 0 then return 0
  let mt ← Hal.rd8 (descPa + flrOffMsgType)
  if mt.toUInt64 != msgTypeFlowRingCreateCmplt then return 0
  let reqId := (← Hal.rd32LeMem (descPa + flrOffReqId)).toUInt64
  let status := (← Hal.rd16LeMem (descPa + flrOffStatus)).toUInt64
  let flowId := (← Hal.rd16LeMem (descPa + flrOffFlowId)).toUInt64
  return okBit ||| ((status &&& 0xFFFF) <<< 40) ||| ((flowId &&& 0xFFFF) <<< 24) ||| (reqId &&& 0xFFFFFF)

/-- Builds a 40-byte `tx_flowring_delete_request` (`MSG_TYPE_FLOW_RING_DELETE = 0x05`) at `descPa`. -/
def buildFlowDeleteReq (descPa : UInt64) (reqId flowId : UInt32) : BaseIO Bool := do
  let fid := flowId.toUInt64
  if descPa == 0 || fid < flowRingFirstId || fid > 512 then
    return false
  Hal.memzero descPa flowCreateReqItemSize
  Hal.wr8 (descPa + flcOffMsgType) msgTypeFlowRingDelete.toUInt8
  Hal.wr32LeMem (descPa + flcOffReqId) reqId
  Hal.wr16LeMem (descPa + 0x08) flowId.toUInt16
  Hal.wr16LeMem (descPa + 0x0A) 0
  Hal.dcacheCivac descPa flowCreateReqItemSize
  return true

/-- Parses a 24-byte `tx_flowring_delete_response` (`MSG_TYPE_FLOW_RING_DELETE_CMPLT = 0x06`) at `descPa`. -/
def parseFlowDeleteCmplt (descPa : UInt64) : BaseIO UInt64 := do
  if descPa == 0 then return 0
  let mt ← Hal.rd8 (descPa + flrOffMsgType)
  if mt.toUInt64 != msgTypeFlowRingDeleteCmplt then return 0
  let reqId := (← Hal.rd32LeMem (descPa + flrOffReqId)).toUInt64
  let status := (← Hal.rd16LeMem (descPa + flrOffStatus)).toUInt64
  let flowId := (← Hal.rd16LeMem (descPa + flrOffFlowId)).toUInt64
  return okBit ||| ((status &&& 0xFFFF) <<< 40) ||| ((flowId &&& 0xFFFF) <<< 24) ||| (reqId &&& 0xFFFFFF)

/-- Parses a `host_rxbuf_cmpl_t` (`MSG_TYPE_RX_CMPLT = 0x12`) at `descPa`. -/
def parseRxCmplt (descPa : UInt64) : BaseIO UInt64 := do
  if descPa == 0 then return 0
  let mt ← Hal.rd8 (descPa + rxcOffMsgType)
  if mt.toUInt64 != msgTypeRxCmplt then return 0
  let pktId := (← Hal.rd32LeMem (descPa + rxcOffReqId)).toUInt64
  let dataLen := (← Hal.rd16LeMem (descPa + rxcOffDataLen)).toUInt64
  let dataOff := (← Hal.rd16LeMem (descPa + rxcOffDataOffset)).toUInt64
  return okBit ||| ((dataOff &&& 0xFFFF) <<< 40) ||| ((dataLen &&& 0xFFFF) <<< 24) ||| (pktId &&& 0xFFFFFF)

/-- Parses a `host_txbuf_cmpl_t` (`MSG_TYPE_TX_STATUS = 0x10`) at `descPa`. -/
def parseTxCmplt (descPa : UInt64) : BaseIO UInt64 := do
  if descPa == 0 then return 0
  let mt ← Hal.rd8 (descPa + txcOffMsgType)
  if mt.toUInt64 != msgTypeTxStatus then return 0
  let pktId := (← Hal.rd32LeMem (descPa + txcOffReqId)).toUInt64
  let status := (← Hal.rd16LeMem (descPa + txcOffStatus)).toUInt64
  let flowId := (← Hal.rd16LeMem (descPa + txcOffFlowId)).toUInt64
  return okBit ||| ((status &&& 0xFFFF) <<< 40) ||| ((flowId &&& 0xFFFF) <<< 24) ||| (pktId &&& 0xFFFFFF)

/-! ## 6. Self-Test (`WifiPcie.selfTestWifiPcie`) -/

def selfTestWifiPcie (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. S2MPU accept/reject (sealed Hal.mintS2mpuWindow? rejects EL2 RAM & OLED FB at mint time; accepts disjoint 2 MiB Wi-Fi + 64 KiB UFS)
  let smptPa := scratchBase + 0x20000
  let rejEl2 := (Hal.mintS2mpuWindow? 0x80000000 0x00200000).isNone
  let rejFb  := (Hal.mintS2mpuWindow? 0xFAC00000 0x00200000).isNone
  let some ufsWin := Hal.mintS2mpuWindow? 0x84400000 0x00010000 | return false
  let goodWifi := WifiS2mpu.mkDefaultWifiWindow ()
  let turboWifi := WifiS2mpu.mkTurboWifiWindow ()
  let accOk  ← WifiS2mpu.cageHsi2 true goodWifi ufsWin smptPa 1
  let smptW0 ← Hal.rd32 smptPa
  let smptW128 ← Hal.rd32 (smptPa + 128 * 4)
  let turboOk ← WifiS2mpu.cageHsi2 true turboWifi ufsWin smptPa 1
  let smptW159 ← Hal.rd32 (smptPa + 159 * 4)
  let smptW160 ← Hal.rd32 (smptPa + 160 * 4)
  let smptW175 ← Hal.rd32 (smptPa + 175 * 4)
  let smptW176 ← Hal.rd32 (smptPa + 176 * 4)
  let vidProbeQemu ← WifiS2mpu.probeSysmmuHsi2Vid true
  let rejOverRf := (Hal.mintS2mpuWindow? 0x85800000 0x00200000).isNone
  let s2mpuOk := rejEl2 && rejFb && rejOverRf &&
                 accOk == (((2 : UInt64) <<< 32) ||| 2) &&
                 smptW0 == 0x11111111 && smptW128 == 0xDDDDDDDD &&
                 turboOk == (((2 : UInt64) <<< 32) ||| 2) &&
                 smptW159 == 0x11111111 && smptW160 == 0xDDDDDDDD &&
                 smptW175 == 0xDDDDDDDD && smptW176 == 0x11111111 &&
                 vidProbeQemu == "UNSUP(qemu)"

  -- 2. EROM / BAR1 / PCIe1 gated bring-up math
  let bus := mkStallionPcie1Bus ()
  let pwr ← pcie1Powerup true bus
  let bars ← pcie1EnumBars true bus
  let bp ← bcmProbeBackplane true bus
  let erom ← bcmProbeErom true bus
  let ca7 ← bcmFindCoreBase true bus bcmCoreArmCa7.toUInt32
  let pcie2 ← bcmFindCoreBase true bus bcmCorePcie2.toUInt32
  let b2WinBad ← bcmSetBar2Win true bus 0x00001000
  let b2WinOk ← bcmSetBar2Win true bus 0x00400000
  let haltRes ← bcmArmHaltReset true bus 0x1851C000 1
  let runRes ← bcmArmHaltReset true bus 0x1851C000 0
  let dbSent ←
    match mkBcmBarWin? bus (pcie2 &&& 0xFFFFFFFF) with
    | some barWin => Hal.withBcmWindow barWin (fun w => bcmRingH2dDoorbell true bus w (flowDoorbellWord32 2 1))
    | none => pure 0
  let pcieMathOk :=
    decodePciVid pwr == pciVidBroadcom &&
    decodePciDid pwr == bcmDid4390D11be &&
    (← getNegotiatedLinkSpeed) == 3 &&
    (← getConfiguredMpsMrrs) == ((pcieTargetMpsCode <<< 8) ||| pcieTargetMrrsCode) &&
    (bars &&& 0xFFFFFFFF) == pcie1Bar0BaseStd &&
    (bp >>> 63) == 1 &&
    ((erom >>> 40) &&& 0xFFF) == bcmCoreArmCa7 &&
    (ca7 >>> 32) == 0x1851C000 &&
    b2WinBad == 0xFFFFFFFF && b2WinOk == 0x00400000 &&
    (haltRes &&& 0xFF) == (bcmSicfCpuHalt ||| bcmSicfClockEn) &&
    (runRes &&& 0xFF) == bcmSicfClockEn &&
    dbSent == 1 &&
    bar2BpWindow (bcm4390RamEnd - 4) == 0x00400000 &&
    bar2WinOffset (bcm4390RamEnd - 4) == 0x001BFFFC

  -- 3. Flowring / MsgBuf descriptor build/parse round-trip in scratch memory
  let descBase := scratchBase + 0x24000
  let rxPostPa := descBase + 0x000
  let ethHdrPa := descBase + 0x100
  let txPostPa := descBase + 0x200
  let flowCrPa := descBase + 0x300
  let flowRpPa := descBase + 0x400
  let rxCmplPa := descBase + 0x500
  let txCmplPa := descBase + 0x600

  let rxDataPa := flowDmaRegionAddr wifiLiveDmaBase 3
  let txDataPa := flowDmaRegionAddr wifiLiveDmaBase 2
  let rxBuilt ← buildRxbufPost rxPostPa 0x0201 2048 rxDataPa
  let rxParsed ← parseRxbufPost rxPostPa
  let rxRoundOk := match rxParsed with
    | some (pid, dlen, daddr) => pid == 0x0201 && dlen == 2048 && daddr == rxDataPa
    | none => false

  -- Stage 14-byte Ethernet II header (DA=FF..FF, SA=00:90:4C:12:D0:01, EtherType=0x0800)
  for i in [:6] do Hal.wr8 (ethHdrPa + i.toUInt64) 0xFF
  Hal.wr8 (ethHdrPa + 6) 0x00; Hal.wr8 (ethHdrPa + 7) 0x90
  Hal.wr8 (ethHdrPa + 8) 0x4C; Hal.wr8 (ethHdrPa + 9) 0x12
  Hal.wr8 (ethHdrPa + 10) 0xD0; Hal.wr8 (ethHdrPa + 11) 0x01
  Hal.wr8 (ethHdrPa + 12) 0x08; Hal.wr8 (ethHdrPa + 13) 0x00
  let txBuilt ← buildTxPost txPostPa ethHdrPa 0x0107 60 txDataPa
  let txParsed ← parseTxPost txPostPa
  let txHdrCheck ← Hal.rd8 (txPostPa + txpOffTxHdr + 7)
  let txRoundOk := match txParsed with
    | some (pid, fl, dlen, daddr) =>
      pid == 0x0107 && fl.toUInt64 == pktFlagFrame8023 && dlen == 46 &&
      daddr == txDataPa + 14 && txHdrCheck == 0x90
    | none => false

  let ring0Pa := flowDmaRegionAddr wifiLiveDmaBase 0
  let flBuilt ← buildFlowCreateReq flowCrPa 9 2 64 0xFFFF 0xFFFFFFFF 0x0090 0x4C12D001 ring0Pa
  let flIdRead ← Hal.rd16LeMem (flowCrPa + flcOffFlowId)
  let flRingRead ← Hal.rd64LeMem (flowCrPa + flcOffRingPtr)

  Hal.memzero flowRpPa flowCreateRespItemSize
  Hal.wr8 (flowRpPa + flrOffMsgType) msgTypeFlowRingCreateCmplt.toUInt8
  Hal.wr32LeMem (flowRpPa + flrOffReqId) 9
  Hal.wr16LeMem (flowRpPa + flrOffStatus) 0
  Hal.wr16LeMem (flowRpPa + flrOffFlowId) 2
  let flCmplt ← parseFlowCreateCmplt flowRpPa

  let flDelBuilt ← buildFlowDeleteReq flowCrPa 10 2
  let flDelIdRead ← Hal.rd16LeMem (flowCrPa + 0x08)
  Hal.memzero flowRpPa flowCreateRespItemSize
  Hal.wr8 (flowRpPa + flrOffMsgType) msgTypeFlowRingDeleteCmplt.toUInt8
  Hal.wr32LeMem (flowRpPa + flrOffReqId) 10
  Hal.wr16LeMem (flowRpPa + flrOffStatus) 0
  Hal.wr16LeMem (flowRpPa + flrOffFlowId) 2
  let flDelCmplt ← parseFlowDeleteCmplt flowRpPa

  Hal.memzero rxCmplPa rxCmpltItemSize
  Hal.wr8 (rxCmplPa + rxcOffMsgType) msgTypeRxCmplt.toUInt8
  Hal.wr32LeMem (rxCmplPa + rxcOffReqId) 0x0201
  Hal.wr16LeMem (rxCmplPa + rxcOffDataLen) 128
  Hal.wr16LeMem (rxCmplPa + rxcOffDataOffset) 44
  let rxCmplt ← parseRxCmplt rxCmplPa

  Hal.memzero txCmplPa txCmpltItemSize
  Hal.wr8 (txCmplPa + txcOffMsgType) msgTypeTxStatus.toUInt8
  Hal.wr32LeMem (txCmplPa + txcOffReqId) 0x0107
  Hal.wr16LeMem (txCmplPa + txcOffStatus) 0
  Hal.wr16LeMem (txCmplPa + txcOffFlowId) 2
  let txCmplt ← parseTxCmplt txCmplPa

  let flowOk :=
    rxBuilt && rxRoundOk && txBuilt && txRoundOk &&
    flBuilt && flIdRead == 2 && flRingRead == ring0Pa &&
    flCmplt == (okBit ||| ((2 : UInt64) <<< 24) ||| 9) &&
    flDelBuilt && flDelIdRead == 2 &&
    flDelCmplt == (okBit ||| ((2 : UInt64) <<< 24) ||| 10) &&
    rxCmplt == (okBit ||| ((44 : UInt64) <<< 40) ||| ((128 : UInt64) <<< 24) ||| 0x0201) &&
    txCmplt == (okBit ||| ((2 : UInt64) <<< 24) ||| 0x0107) &&
    flowDoorbellWord 0 7 == 0xFF000007 &&
    flowDoorbellWord 2 1 == 0xFF020001

  let ok := s2mpuOk && pcieMathOk && flowOk
  Console.puts scratchBase "QEMU WifiPcie   : "
  if ok then Console.println scratchBase "PASS (S2MPU-cage/EROM-BAR1/Flowring)"
  else Console.println scratchBase "FAIL"
  return ok

/-- Service-HVC narrow PCIe1 doorbell helper gated on S2MPU_HSI2 armed and (on hardware)
    PCIe1 link L0 + valid BAR0. Never exposes PCIe RC DBI/iATU config registers to EL1. -/
def ringDoorbellFromService (isQemuVirt : Bool) (ringIdx wIdx : UInt32) : BaseIO UInt64 := do
  if ringIdx.toUInt64 >= 256 then return 0
  let s2p ← WifiS2mpu.probeHsi2S2mpu isQemuVirt
  let protEn := (s2p >>> 40) &&& 0xFF
  let l1v1 := (s2p >>> 16) &&& 0xFF
  if protEn == 0 || l1v1 == 0 then return 0
  if isQemuVirt then return 1
  let bus := mkStallionPcie1Bus ()
  let linked ← isPcie1LinkedL0 bus
  if !linked then return 0
  let b0 ← getActiveBar0Base bus
  if b0 == 0 then return 0
  let pcie2 ← bcmFindCoreBase false bus bcmCorePcie2.toUInt32
  if (pcie2 &&& 0xFFFFFFFF) == 0 then return 0
  let dbVal := flowDoorbellWord32 ringIdx wIdx
  match mkBcmBarWin? bus (pcie2 &&& 0xFFFFFFFF) with
  | some barWin => Hal.withBcmWindow barWin (fun w => bcmRingH2dDoorbell false bus w dbVal)
  | none => pure 0

end WifiPcie

end SiloEl2
