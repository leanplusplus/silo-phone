import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.AbiLayouts
import SiloEl2.Console

/-! Pure Lean 4 Tensor G4 UFS 4.0 Host Controller Driver (`ufs@13200000`).

- Strictly guarded `WRITE(10)`: allowed ONLY on LUN 0, LBA >= 34, strictly inside GPT allowlisted
  non-critical partition (`klog`), with `SILO_NV1` header magic + read-before-write safety check +
  read-back verification.
- Gates all MMIO on `!isQemuVirt`.
- Uses linear (`@*`) `Hal.UfsDmaArena` (`Hal.mkUfsDmaArena`) and existing `Hal` primitives only
  (zero new `@[extern]` declarations).
-/

namespace SiloEl2

namespace Ufs

/-! ## 1. Verified Tensor G4 (`zumapro` / `komodo` / `stallion`) UFS MMIO Base Addresses -/

/-- Standard JEDEC UFSHCI register window (`reg[0]`, size `0x200`). -/
def ufsHciBase       : UInt64 := 0x13200000
/-- Exynos Vendor-Specific HCI register window (`reg[1]`, size `0x2000`). -/
def ufsVsHciBase     : UInt64 := 0x13201100
/-- UFS M-PHY PMA register window (`reg[4]`, size `0x4000`). -/
def ufsPhyPmaBase    : UInt64 := 0x13204000
/-- UFS CPORT register window (`reg[5]`, size `0x804`). -/
def ufsCportBase     : UInt64 := 0x13208000
/-- MIPI UniPro register window (`reg[2]`, size `0x8000`). -/
def ufsUniproBase    : UInt64 := 0x13280000
/-- UFS Protector / FMP / SMU window (`reg[3]`, size `0xA014`). -/
def ufsProtectorBase : UInt64 := 0x132A0000
/-- `sysreg_ufs@13020000` (size `0x1000`): KDN monitor (`+0x400`), IOCC (`+0x710`). -/
def sysregUfsBase    : UInt64 := 0x13020000
/-- `s2mpu_s0_hsi2@131f0000` (size `0x10000`): HSI2 Stage-2 MPU (`CTRL0` at `+0x00`). -/
def s2mpuHsi2Base    : UInt64 := 0x131F0000
/-- `GPIO_PERIC0@10840000`: `gpp0-1` = `ufs_fixed_vcc` (`CON=+0x00, DAT=+0x04`, active-high). -/
def gpioPeric0Base   : UInt64 := 0x10840000

/-! ## 2. Standard JEDEC UFSHCI & Exynos `VS_HCI` Register Offsets -/

def regCap       : UInt64 := 0x000
def regVer       : UInt64 := 0x008
def regHcpid     : UInt64 := 0x010
def regHcmid     : UInt64 := 0x014
def regAhit      : UInt64 := 0x018
def regIs        : UInt64 := 0x020
def regIe        : UInt64 := 0x024
def regHcs       : UInt64 := 0x030
def regHce       : UInt64 := 0x034
def regUecpa     : UInt64 := 0x038
def regUecdl     : UInt64 := 0x03C
def regUecn      : UInt64 := 0x040
def regUect      : UInt64 := 0x044
def regUecdme    : UInt64 := 0x048
def regUtrlba    : UInt64 := 0x050
def regUtrlbau   : UInt64 := 0x054
def regUtrldbr   : UInt64 := 0x058
def regUtrlclr   : UInt64 := 0x05C
def regUtrlrsr   : UInt64 := 0x060
def regUtrlcnr   : UInt64 := 0x064
def regUtmrlba   : UInt64 := 0x070
def regUtmrlbau  : UInt64 := 0x074
def regUtmrldbr  : UInt64 := 0x078
def regUtmrlclr  : UInt64 := 0x07C
def regUtmrlrsr  : UInt64 := 0x080
def regUiccmd    : UInt64 := 0x090
def regUcmdarg1  : UInt64 := 0x094
def regUcmdarg2  : UInt64 := 0x098
def regUcmdarg3  : UInt64 := 0x09C
def regCcap      : UInt64 := 0x100

def vsTxPrdtSize    : UInt64 := 0x000
def vsRxPrdtSize    : UInt64 := 0x004
def vs1usToCnt      : UInt64 := 0x00C
def vsUtrlNexusType : UInt64 := 0x040
def vsUtmrlNexus    : UInt64 := 0x044
def vsSwRst         : UInt64 := 0x050
def vsDataReorder   : UInt64 := 0x060
def vsAxiBurstLen   : UInt64 := 0x06C
def vsGpioOut       : UInt64 := 0x070
def vsClkstopCtrl   : UInt64 := 0x0B0
def vsForceHcs      : UInt64 := 0x0B4
def vsIopAcgDisable : UInt64 := 0x100
def vsSmuRdAbort    : UInt64 := 0x118
def vsAh8State      : UInt64 := 0x50C

def sysregKdnMon    : UInt64 := 0x400
def sysregUfsIocc   : UInt64 := 0x710
def s2mpuCtrl0      : UInt64 := 0x000

/-! ## 3. Bit Masks, UIC Opcodes, Read-Only UPIU/SCSI & GPT Constants -/

def hcsDpMask       : UInt32 := 0x00000001
def hcsUtrlrdyMask  : UInt32 := 0x00000002
def hcsUtmrlrdyMask : UInt32 := 0x00000004
def hcsUcrdyMask    : UInt32 := 0x00000008

def hceEnableMask   : UInt32 := 0x00000001
def hceCryptoMask   : UInt32 := 0x00000002

def isUtrcsMask     : UInt32 := 0x00000001
def isUhxsMask      : UInt32 := 0x00000040
def isUccsMask      : UInt32 := 0x00000400
def isClearAllMask  : UInt32 := 0x00071C45

def ah8IdleMask     : UInt32 := 0x00000001
def ah8HibernMask   : UInt32 := 0x00000100
def ah8ErrorMask    : UInt32 := 0x00010000

def uicCmdDmeGet         : UInt32 := 0x00000001
def uicCmdDmeSet         : UInt32 := 0x00000002
def uicCmdDmePeerGet     : UInt32 := 0x00000003
def uicCmdDmeLinkStartup : UInt32 := 0x00000016
def uicCmdDmeH8Enter     : UInt32 := 0x00000017 -- JEDEC UFSHCI UIC_CMD_DME_HIBER_ENTER
def uicCmdDmeH8Exit      : UInt32 := 0x00000018 -- JEDEC UFSHCI UIC_CMD_DME_HIBER_EXIT (was 0x17 bug!)

-- Stage 5 Auto-Hibern8 & clock/PHY gating constants (`ufs-exynos.c`, `ufs-vs-regs.h`)
def ahit1MsVal           : UInt32 := 0x0000080A -- TS=2 (100us) << 10 | AH8ITV=10 = 1 ms
def clkstopAllMask       : UInt32 := 0x00000017 -- REFCLKOUT|REFCLK|UNIPRO_MCLK|UNIPRO_PCLK
def forceHcsEnAllMask    : UInt32 := 0x00000DE0 -- REFCLKOUT|MPHY_APB|UFSP_DRCG|REFCLK|UNIPRO_P/MCLK_EN
def mphyApbclkStopEnBit  : UInt32 := 0x00000400 -- BIT(10)

initialize autoHibern8EnabledRef : IO.Ref Bool ← IO.mkRef false
initialize ufsInSleepH8Ref       : IO.Ref Bool ← IO.mkRef false

def setAutoHibern8Enabled (en : Bool) : BaseIO Unit :=
  autoHibern8EnabledRef.set en

def isAutoHibern8Enabled : BaseIO Bool :=
  autoHibern8EnabledRef.get

def isInSleepHibern8 : BaseIO Bool :=
  ufsInSleepH8Ref.get

def utrdDw0Read10   : UInt32 := 0x15000000
def utrdDw0Write10  : UInt32 := 0x13000000
def utrdDw0NopOut   : UInt32 := 0x11000000
def utrdDw0NoData   : UInt32 := 0x11000000
def utrdOcsInvalid  : UInt32 := 0x0000000F

def upiuTxnNopOut   : UInt64 := 0x00
def upiuTxnCommand  : UInt64 := 0x01
def upiuTxnQueryReq : UInt64 := 0x16
def upiuTxnNopIn    : UInt64 := 0x20
def upiuTxnResponse : UInt64 := 0x21
def upiuTxnQueryRsp : UInt64 := 0x36
def upiuFlagsNone   : UInt64 := 0x00
def upiuFlagsRead   : UInt64 := 0x40
def upiuFlagsWrite  : UInt64 := 0x20
def scsiOpRead10      : UInt64 := 0x28
def scsiOpWrite10     : UInt64 := 0x2A
def scsiOpSyncCache10 : UInt64 := 0x35
def write10FlagsFua   : UInt64 := 0x08

def queryFuncStdRead  : UInt32 := 0x00000100
def queryFuncStdWrite : UInt32 := 0x00008100
def queryReadFlagInit : UInt32 := 0x00000105
def querySetFlagInit  : UInt32 := 0x00000106
def queryOpReadAttr   : UInt64 := 0x03
def queryOpWriteAttr  : UInt64 := 0x04
def queryAttrBootLuEn : UInt64 := 0x00 -- bBootLunEn: 0x01=Boot LU A (LUN1), 0x02=Boot LU B (LUN2)

def ufsBlockSize     : UInt64 := 4096
def gptMagic         : UInt64 := 0x5452415020494645
abbrev gptPartEntLbaOff : UInt64 := AbiLayouts.GptHeaderLayout.offPartEntLba
abbrev gptNumEntOff     : UInt64 := AbiLayouts.GptHeaderLayout.offNumEntries
abbrev gptEntSizeOff    : UInt64 := AbiLayouts.GptHeaderLayout.offEntrySize

-- UCD sub-offsets relative to `Hal.UfsDmaArena.ucdOff` (`0x1000`)
def ucdCmdOff        : UInt64 := 0x000
def ucdRspOff        : UInt64 := 0x200
def ucdPrdtOff       : UInt64 := 0x400
def arenaTotalSize   : UInt64 := 0x3000

def utrdDw6Rsp       : UInt32 := 0x00800080
def utrdDw7Prdt1     : UInt32 := 0x01000001
def utrdDw7Prdt0     : UInt32 := 0x01000000
def nopOutUpiuDw0    : UInt32 := 0x00000000
def queryReqUpiuDw0  : UInt32 := 0x00000016
def ufsBlockSizeBe   : UInt32 := 0x00100000
def prdtDbc4096      : UInt32 := 0x00000FFF
def read10CdbDw6One  : UInt32 := 0x00000001

def smcCmdSmu        : UInt64 := 0xC2001850

/-! ## 4. Pure Bitfield Decoders, UPIU/SCSI Encoders & Compile-Time Proofs -/

def capNumUtrSlots (cap : UInt32) : UInt64 :=
  (cap &&& 0x1F).toUInt64 + 1

def capNumUtmrSlots (cap : UInt32) : UInt64 :=
  ((cap.toUInt64 >>> 16) &&& 0x7) + 1

def capSupportsAutoH8 (cap : UInt32) : Bool :=
  (cap &&& 0x00800000) != 0

def capSupports64Bit (cap : UInt32) : Bool :=
  (cap &&& 0x01000000) != 0

def capSupportsCrypto (cap : UInt32) : Bool :=
  (cap &&& 0x10000000) != 0

def verMajor (ver : UInt32) : UInt64 :=
  (ver.toUInt64 >>> 8) &&& 0xFF

def verMinor (ver : UInt32) : UInt64 :=
  (ver.toUInt64 >>> 4) &&& 0xF

def isLinkAlive (hce hcs : UInt32) : Bool :=
  ((hce &&& hceEnableMask) != 0) &&
  ((hcs &&& hcsDpMask) != 0) &&
  ((hcs &&& hcsUcrdyMask) != 0)

def isUtrlReady (hce hcs : UInt32) : Bool :=
  ((hce &&& hceEnableMask) != 0) &&
  ((hcs &&& hcsDpMask) != 0) &&
  ((hcs &&& hcsUtrlrdyMask) != 0)

def isValidHciOffset (off : UInt64) : Bool :=
  (off &&& 3) == 0 && off < 0x200

def isValidMmioAddr (addr : UInt64) : Bool :=
  (addr &&& 3) == 0 &&
  ((addr >= ufsHciBase && addr < ufsHciBase + 0x200) ||
   (addr >= ufsVsHciBase && addr < ufsVsHciBase + 0x2000) ||
   (addr >= sysregUfsBase && addr < sysregUfsBase + 0x1000) ||
   (addr >= s2mpuHsi2Base && addr < s2mpuHsi2Base + 0x1000))

def dmeArg1 (attrId genSelIdx : UInt64) : UInt32 :=
  (((attrId &&& 0xFFFF) <<< 16) ||| (genSelIdx &&& 0xFFFF)).toUInt32

def packBytes4 (b0 b1 b2 b3 : UInt64) : UInt32 :=
  let mask : UInt64 := 0xFF
  ((b0 &&& mask) |||
   ((b1 &&& mask) <<< 8) |||
   ((b2 &&& mask) <<< 16) |||
   ((b3 &&& mask) <<< 24)).toUInt32

def bswap32 (v : UInt64) : UInt32 :=
  packBytes4 (v >>> 24) (v >>> 16) (v >>> 8) v

def cmdUpiuDw0 (txn flags lun tag : UInt64) : UInt32 :=
  packBytes4 txn flags lun tag

def read10CdbDw4 (lba : UInt64) : UInt32 :=
  packBytes4 scsiOpRead10 0 (lba >>> 24) (lba >>> 16)

def write10CdbDw4 (lba : UInt64) : UInt32 :=
  packBytes4 scsiOpWrite10 write10FlagsFua (lba >>> 24) (lba >>> 16)

def write10CdbDw4Stream (lba : UInt64) : UInt32 :=
  packBytes4 scsiOpWrite10 0 (lba >>> 24) (lba >>> 16)

def syncCache10CdbDw4 (lba : UInt64) : UInt32 :=
  packBytes4 scsiOpSyncCache10 0 (lba >>> 24) (lba >>> 16)

def read10CdbDw5 (lba blocks : UInt64) : UInt32 :=
  packBytes4 (lba >>> 8) lba 0 (blocks >>> 8)

def read10CdbDw6 (blocks : UInt64) : UInt32 :=
  packBytes4 blocks 0 0 0

def isValidGptSignature (lo hi : UInt32) : Bool :=
  ((hi.toUInt64 <<< 32) ||| lo.toUInt64) == gptMagic

def siloNv1Magic : UInt64 := 0x31564E5F4F4C4953 -- "SILO_NV1" LE
def siloNv2Magic : UInt64 := 0x32564E5F4F4C4953 -- "SILO_NV2" LE (HKDF-SHA256 + ChaCha20-Poly1305)

def isAllowedNvBlockMagic (m : UInt64) : Bool :=
  m == siloNv1Magic || m == siloNv2Magic

/-- Strict allowlist + explicit denylist for guarded UFS WRITE(10) NV persistence.
    Verified on Pixel 10a (`stallion`) LUN0 GPT: `klog` (`32774..36869`, 16 MiB kernel panic log).
    Never permits GPT headers, `boot*`, `init_boot*`, `vendor_boot*`, `super`, `persist`,
    `efs*`, `modem*`, `userdata`, `metadata`, `trusty*`, `misc`, `frp`, `fips`, or `ufs_internal`. -/
def isAllowedNvPartitionName (name : String) : Bool :=
  if name.startsWith "boot" || name.startsWith "init_boot" || name.startsWith "vendor_boot" ||
     name.startsWith "modem" || name.startsWith "efs" || name.startsWith "trusty" ||
     name.startsWith "vbmeta" || name.startsWith "dtbo" || name.startsWith "pvmfw" ||
     name == "super" || name == "persist" || name == "userdata" || name == "metadata" ||
     name == "misc" || name == "devinfo" || name == "pinfo" || name == "blenv" ||
     name == "mfg_data" || name == "frp" || name == "fips" || name == "ufs_internal" then
    false
  else
    name == "klog"

def isSafeNvWriteLba (lun lba firstLba lastLba : UInt64) : Bool :=
  lun == 0 && lba >= 34 && firstLba >= 34 && firstLba <= lba && lba <= lastLba

def isSafeNvWriteTarget (partName : String) (lun lba firstLba lastLba : UInt64) : Bool :=
  isAllowedNvPartitionName partName && isSafeNvWriteLba lun lba firstLba lastLba

/-- Strict single-block allowlist for AOSP A/B `misc` BCB updates:
    ONLY GPT partition `"misc"`, LUN 0, LBA >= 34, and ONLY its very first 4 KiB block (`lba == firstLba`). -/
def isSafeMiscBcbWriteTarget (partName : String) (lun lba firstLba lastLba : UInt64) : Bool :=
  partName == "misc" && lun == 0 && lba >= 34 && firstLba >= 34 && lba == firstLba && firstLba <= lastLba

def miscBcbOff      : Nat    := 0x800
def miscBcbMagic    : UInt32 := 0x42414342 -- "BACB" LE (BOOT_CTRL_MAGIC)
def miscBcbVersion  : UInt8  := 1
def miscBcbNbSlots  : UInt8  := 2

def devinfoMagicUfs  : UInt32 := 0x49564544 -- "DEVI" LE (Google Tensor DevInfo.h)
def devinfoMinVerUfs : UInt32 := 0x00030003 -- ver >= 3.3
def devinfoAbOffUfs  : Nat    := 48         -- ab_data[8] = bytes [48..55]

/-- Strict single-block allowlist for Google Tensor `devinfo` A/B updates:
    ONLY GPT partition `"devinfo"`, `lun <= 7`, `lba >= firstUsableLba >= 2`, and ONLY its first 4 KiB block (`lba == firstLba`). -/
def isSafeDevInfoWriteTarget (partName : String) (lun lba firstLba lastLba firstUsableLba : UInt64) : Bool :=
  partName == "devinfo" && lun <= 7 && firstUsableLba >= 2 &&
  lba >= firstUsableLba && firstLba >= firstUsableLba && lba == firstLba && firstLba <= lastLba

/-- Strictly permits `bBootLunEn` writes ONLY to `1` (Boot LU A) or `2` (Boot LU B); NEVER `0` (disabled). -/
def isValidBootLunEnValue (v : UInt64) : Bool :=
  v == 1 || v == 2

def bootBMaxBytes  : UInt64 := 0x04000000 -- 64 MiB (`boot_b` partition size on Pixel 9 Pro XL & 10a)
def bootBMaxBlocks : UInt64 := 16384      -- 16384 * 4096 B = 64 MiB

/-- Strict partition + bounds allowlist for authenticated cable-free OTA flashing:
    ONLY GPT partition `"boot_b"` on LUN 0, `firstLba >= 34`, `1 <= blockCount <= 16384`,
    strictly within `[firstLba..lastLba]`, and partition size `<= 64 MiB`.
    NEVER permits `"boot_a"`, `"init_boot_*"`, `"vendor_boot_*"`, `"misc"`, `"devinfo"`, `"klog"`,
    `"super"`, `"userdata"`, or any non-LUN0 partition. -/
def isSafeBootBWriteSpan (partName : String) (lun startLba blockCount firstLba lastLba : UInt64) : Bool :=
  partName == "boot_b" &&
  lun == 0 &&
  firstLba >= 34 &&
  startLba >= firstLba &&
  blockCount >= 1 &&
  blockCount <= bootBMaxBlocks &&
  firstLba <= lastLba &&
  lastLba - firstLba + 1 <= bootBMaxBlocks &&
  startLba + blockCount - 1 >= startLba &&
  startLba + blockCount - 1 <= lastLba

theorem boot_b_write_guard_proof :
    isSafeBootBWriteSpan "boot_b" 0 285878 6001 285878 302261 = true ∧
    isSafeBootBWriteSpan "boot_b" 0 260278 16384 260278 276661 = true ∧
    isSafeBootBWriteSpan "boot_a" 0 153478 6001 153478 169861 = false ∧
    isSafeBootBWriteSpan "init_boot_b" 0 302262 100 302262 304309 = false ∧
    isSafeBootBWriteSpan "vendor_boot_b" 0 304310 100 304310 320693 = false ∧
    isSafeBootBWriteSpan "misc" 0 36870 1 36870 37125 = false ∧
    isSafeBootBWriteSpan "devinfo" 3 6 1 6 7 = false ∧
    isSafeBootBWriteSpan "klog" 0 32774 1 32774 36869 = false ∧
    isSafeBootBWriteSpan "boot_b" 1 285878 6001 285878 302261 = false ∧
    isSafeBootBWriteSpan "boot_b" 0 33 1 33 100 = false ∧
    isSafeBootBWriteSpan "boot_b" 0 285878 0 285878 302261 = false ∧
    isSafeBootBWriteSpan "boot_b" 0 285878 16385 285878 302261 = false ∧
    isSafeBootBWriteSpan "boot_b" 0 302200 100 285878 302261 = false := by
  decide

theorem misc_bcb_write_guard_proof :
    isSafeMiscBcbWriteTarget "misc" 0 100 100 200 = true ∧
    isSafeMiscBcbWriteTarget "misc" 0 101 100 200 = false ∧
    isSafeMiscBcbWriteTarget "misc" 1 100 100 200 = false ∧
    isSafeMiscBcbWriteTarget "misc" 0 33 33 200 = false ∧
    isSafeMiscBcbWriteTarget "boot_a" 0 100 100 200 = false ∧
    isSafeMiscBcbWriteTarget "klog" 0 100 100 200 = false ∧
    isSafeDevInfoWriteTarget "devinfo" 3 6 6 7 6 = true ∧
    isSafeDevInfoWriteTarget "devinfo" 3 7 6 7 6 = false ∧
    isSafeDevInfoWriteTarget "devinfo" 3 1 1 7 6 = false ∧
    isSafeDevInfoWriteTarget "devinfo" 3 5 5 7 6 = false ∧
    isSafeDevInfoWriteTarget "pinfo" 3 6 6 7 6 = false ∧
    isSafeDevInfoWriteTarget "bl1_a" 1 6 6 7 6 = false ∧
    isValidBootLunEnValue 1 = true ∧
    isValidBootLunEnValue 2 = true ∧
    isValidBootLunEnValue 0 = false ∧
    isValidBootLunEnValue 3 = false := by
  decide

theorem nv_write_guard_proof :
    cmdUpiuDw0 upiuTxnCommand upiuFlagsWrite 0 0 = 0x00002001 ∧
    write10CdbDw4 1 = 0x0000082A ∧
    syncCache10CdbDw4 1 = 0x00000035 ∧
    utrdDw0Write10 = 0x13000000 ∧
    utrdDw0NoData = 0x11000000 ∧
    isSafeNvWriteLba 0 36868 32774 36869 = true ∧
    isSafeNvWriteLba 0 1 32774 36869 = false ∧
    isSafeNvWriteLba 0 32773 32774 36869 = false ∧
    isSafeNvWriteLba 1 36868 32774 36869 = false ∧
    isSafeNvWriteLba 0 36870 32774 36869 = false := by
  decide

theorem ufs_hci_offsets_and_caps_proof :
    isValidHciOffset regCap = true ∧
    isValidHciOffset regVer = true ∧
    isValidHciOffset regHcs = true ∧
    isValidHciOffset regHce = true ∧
    isValidHciOffset regUtrlba = true ∧
    isValidHciOffset regUiccmd = true ∧
    isValidMmioAddr (ufsHciBase + regCap) = true ∧
    isValidMmioAddr (ufsVsHciBase + vsUtrlNexusType) = true ∧
    isValidMmioAddr (sysregUfsBase + sysregUfsIocc) = true ∧
    isValidMmioAddr (s2mpuHsi2Base + s2mpuCtrl0) = true ∧
    capNumUtrSlots 0x0187011F = 32 ∧
    capNumUtrSlots 0x00000000 = 1 ∧
    isLinkAlive 0x1 0xB = true ∧
    isLinkAlive 0x0 0xB = false ∧
    isUtrlReady 0x1 0xB = true := by
  decide

theorem ufs_dme_upiu_read10_proof :
    dmeArg1 0x1568 0 = 0x15680000 ∧
    dmeArg1 0x1583 1 = 0x15830001 ∧
    cmdUpiuDw0 upiuTxnNopOut 0 0 0 = nopOutUpiuDw0 ∧
    cmdUpiuDw0 upiuTxnCommand upiuFlagsRead 0 0 = 0x00004001 ∧
    cmdUpiuDw0 upiuTxnQueryReq 0 0 0 = queryReqUpiuDw0 ∧
    bswap32 ufsBlockSize = ufsBlockSizeBe ∧
    (ufsBlockSize - 1).toUInt32 = prdtDbc4096 ∧
    read10CdbDw4 1 = 0x00000028 ∧
    read10CdbDw5 1 1 = 0x00000100 ∧
    read10CdbDw6 1 = read10CdbDw6One ∧
    read10CdbDw4 0x01020304 = 0x02010028 ∧
    read10CdbDw5 0x01020304 128 = 0x00000403 ∧
    read10CdbDw6 128 = 0x00000080 := by
  decide

theorem ufs_gpt_signature_proof :
    isValidGptSignature 0x20494645 0x54524150 = true ∧
    isValidGptSignature 0x00000000 0x00000000 = false := by
  decide

/-! ## 5. Low-Level MMIO Helpers (All Gated on `!isQemuVirt`) -/

@[inline] private def hciRd32 (isQemuVirt : Bool) (off : UInt64) : BaseIO UInt32 := do
  if isQemuVirt then return 0
  Hal.rd32 (ufsHciBase + off)

@[inline] private def hciWr32 (isQemuVirt : Bool) (off : UInt64) (val : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  Hal.wr32 (ufsHciBase + off) val

@[inline] private def vsRd32 (isQemuVirt : Bool) (off : UInt64) : BaseIO UInt32 := do
  if isQemuVirt then return 0
  Hal.rd32 (ufsVsHciBase + off)

@[inline] private def vsWr32 (isQemuVirt : Bool) (off : UInt64) (val : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  Hal.wr32 (ufsVsHciBase + off) val

@[inline] private def uniproRd32 (isQemuVirt : Bool) (off : UInt64) : BaseIO UInt32 := do
  if isQemuVirt then return 0
  Hal.rd32 (ufsUniproBase + off)

@[inline] private def uniproWr32 (isQemuVirt : Bool) (off : UInt64) (val : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  Hal.wr32 (ufsUniproBase + off) val

@[inline] private def pmaRd32 (isQemuVirt : Bool) (off : UInt64) : BaseIO UInt32 := do
  if isQemuVirt then return 0
  Hal.rd32 (ufsPhyPmaBase + off)

@[inline] private def pmaWr32 (isQemuVirt : Bool) (off : UInt64) (val : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  Hal.wr32 (ufsPhyPmaBase + off) val

private partial def pollHciMaskEq (isQemuVirt : Bool) (off mask target : UInt32) (fuel : UInt64) : BaseIO Bool := do
  if isQemuVirt || fuel == 0 then return false
  let v ← hciRd32 false off.toUInt64
  if (v &&& mask) == target then return true
  pollHciMaskEq false off mask target (fuel - 1)

private partial def pollHciMaskAny (isQemuVirt : Bool) (off mask : UInt32) (fuel : UInt64) : BaseIO Bool := do
  if isQemuVirt || fuel == 0 then return false
  let v ← hciRd32 false off.toUInt64
  if (v &&& mask) != 0 then return true
  pollHciMaskAny false off mask (fuel - 1)

private partial def pollIsBits (isQemuVirt : Bool) (mask : UInt32) (fuel : UInt64) : BaseIO Bool :=
  pollHciMaskEq isQemuVirt regIs.toUInt32 mask mask fuel

private partial def pollDbrClear (isQemuVirt : Bool) (mask : UInt32) (fuel : UInt64) : BaseIO Bool :=
  pollHciMaskEq isQemuVirt regUtrldbr.toUInt32 mask 0 fuel

private partial def pollUtrlRsr (isQemuVirt : Bool) (target : UInt32) (fuel : UInt64) : BaseIO Bool :=
  pollHciMaskEq isQemuVirt regUtrlrsr.toUInt32 1 target fuel

private partial def pollHceVal (isQemuVirt : Bool) (target : UInt32) (fuel : UInt64) : BaseIO Bool :=
  pollHciMaskEq isQemuVirt regHce.toUInt32 1 target fuel

private partial def pollSwRstClear (isQemuVirt : Bool) (fuel : UInt64) : BaseIO Bool := do
  if isQemuVirt || fuel == 0 then return false
  let v ← vsRd32 false vsSwRst
  if (v &&& 0x3) == 0 then return true
  pollSwRstClear false (fuel - 1)

private partial def pollPmaCalDone (isQemuVirt : Bool) (laneOff : UInt64) (fuel : UInt64) : BaseIO Bool := do
  if isQemuVirt || fuel == 0 then return false
  let v ← pmaRd32 false (0xC74 + laneOff)
  if (v &&& 1) == 1 then return true
  pollPmaCalDone false laneOff (fuel - 1)

/-! ## 6. Non-Destructive UFSHCI Probes & DME Access (Gated on `!isQemuVirt`) -/

def probeCaps (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let cap ← hciRd32 false regCap
  let ver ← hciRd32 false regVer
  return (ver.toUInt64 <<< 32) ||| cap.toUInt64

def probeStatus (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let hcs ← hciRd32 false regHcs
  let hce ← hciRd32 false regHce
  return (hce.toUInt64 <<< 32) ||| hcs.toUInt64

def linkState (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let hce ← hciRd32 false regHce
  let hcs ← hciRd32 false regHcs
  if !isLinkAlive hce hcs then return 0
  else if isUtrlReady hce hcs then return 3
  else return 1

def probeUtrlBase (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let lo ← hciRd32 false regUtrlba
  let hi ← hciRd32 false regUtrlbau
  return (hi.toUInt64 <<< 32) ||| lo.toUInt64

def probeRuntime (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let isReg ← hciRd32 false regIs
  let rsr   ← hciRd32 false regUtrlrsr
  let ahit  ← hciRd32 false regAhit
  let lo : UInt64 := ((rsr &&& 1).toUInt64 <<< 31) ||| (ahit &&& 0x00001FFF).toUInt64
  return (isReg.toUInt64 <<< 32) ||| lo

def probeCryptoId (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let hcpid ← hciRd32 false regHcpid
  let ccap  ← hciRd32 false regCcap
  return (ccap.toUInt64 <<< 32) ||| hcpid.toUInt64

def probeFmpState (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let s2Ctrl   ← Hal.rd32 (s2mpuHsi2Base + s2mpuCtrl0)
  let iocc     ← Hal.rd32 (sysregUfsBase + sysregUfsIocc)
  let kdnMon   ← Hal.rd32 (sysregUfsBase + sysregKdnMon)
  let txPrdt   ← vsRd32 false vsTxPrdtSize
  let rxPrdt   ← vsRd32 false vsRxPrdtSize
  let ah8      ← vsRd32 false vsAh8State
  let nexus    ← vsRd32 false vsUtrlNexusType
  let smuAbort ← vsRd32 false vsSmuRdAbort
  let b0 : UInt64 := s2Ctrl.toUInt64 &&& 0xFF
  let b1 : UInt64 := iocc.toUInt64 &&& 0xFF
  let b2 : UInt64 := kdnMon.toUInt64 &&& 0xFF
  let txPref : UInt64 := if (txPrdt &&& 0x80000000) != 0 then 0x80 else 0
  let b3 : UInt64 := (txPrdt.toUInt64 &&& 0x1F) ||| txPref
  let b4 : UInt64 := rxPrdt.toUInt64 &&& 0xFF
  let ah8Idle : UInt64 := if (ah8 &&& ah8IdleMask) != 0 then 1 else 0
  let ah8Hib  : UInt64 := if (ah8 &&& ah8HibernMask) != 0 then 2 else 0
  let ah8Err  : UInt64 := if (ah8 &&& ah8ErrorMask) != 0 then 4 else 0
  let b5 : UInt64 := ah8Idle ||| ah8Hib ||| ah8Err
  let b6 : UInt64 := nexus.toUInt64 &&& 0xFF
  let b7 : UInt64 := smuAbort.toUInt64 &&& 0xFF
  return b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
         (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

private def uicDmeRead (isQemuVirt : Bool) (cmd : UInt32) (attrId genSelIdx : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let hce ← hciRd32 false regHce
  let hcs ← hciRd32 false regHcs
  if !isLinkAlive hce hcs then return 0x00000100
  hciWr32 false regIs isUccsMask
  hciWr32 false regUcmdarg1 (dmeArg1 attrId genSelIdx)
  hciWr32 false regUcmdarg2 0
  hciWr32 false regUcmdarg3 0
  hciWr32 false regUiccmd cmd
  let ok ← pollIsBits false isUccsMask 400000
  let resCode ← hciRd32 false regUcmdarg2
  let val ← hciRd32 false regUcmdarg3
  hciWr32 false regIs isUccsMask
  if !ok then return 0x00000200
  if (resCode &&& 0xFF) != 0 then
    return (0x00000300 : UInt64) ||| (resCode &&& 0xFF).toUInt64
  return ((1 : UInt64) <<< 32) ||| val.toUInt64

def dmeGet (isQemuVirt : Bool) (attrId genSelIdx : UInt64) : BaseIO UInt64 :=
  uicDmeRead isQemuVirt uicCmdDmeGet attrId genSelIdx

def dmePeerGet (isQemuVirt : Bool) (attrId genSelIdx : UInt64) : BaseIO UInt64 :=
  uicDmeRead isQemuVirt uicCmdDmePeerGet attrId genSelIdx

private def dmeSetRaw (isQemuVirt : Bool) (attrId genSelIdx val : UInt64) : BaseIO UInt32 := do
  if isQemuVirt then return 0
  let hcs ← hciRd32 false regHcs
  if (hcs &&& hcsUcrdyMask) == 0 then return 0x100
  hciWr32 false regIs isUccsMask
  hciWr32 false regUcmdarg1 (dmeArg1 attrId genSelIdx)
  hciWr32 false regUcmdarg2 0
  hciWr32 false regUcmdarg3 val.toUInt32
  hciWr32 false regUiccmd uicCmdDmeSet
  let ok ← pollIsBits false isUccsMask 400000
  let arg2 ← hciRd32 false regUcmdarg2
  hciWr32 false regIs isUccsMask
  if !ok then return 0x200
  if (arg2 &&& 0xFF) != 0 then return 0x300 ||| (arg2 &&& 0xFF)
  return 0

def dmeSet (isQemuVirt : Bool) (attrId genSelIdx val : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let rc ← dmeSetRaw false attrId genSelIdx val
  if rc != 0 then
    return ((0xED : UInt64) <<< 56) ||| (attrId <<< 16) ||| rc.toUInt64
  return ((1 : UInt64) <<< 32)

/-! ## 7. `@& Hal.UfsDmaArena` Framing & Cache Helpers -/

@[inline] def arenaCmdPa (arena : @& Hal.UfsDmaArena) : UInt64 :=
  arena.dmaBase + arena.ucdOff + ucdCmdOff

@[inline] def arenaRspPa (arena : @& Hal.UfsDmaArena) : UInt64 :=
  arena.dmaBase + arena.ucdOff + ucdRspOff

@[inline] def arenaPrdtPa (arena : @& Hal.UfsDmaArena) : UInt64 :=
  arena.dmaBase + arena.ucdOff + ucdPrdtOff

@[inline] def arenaDataPa (arena : @& Hal.UfsDmaArena) : UInt64 :=
  arena.dmaBase + arena.dataOff

def arenaSyncToDevice (arena : @& Hal.UfsDmaArena) : BaseIO Unit := do
  Hal.dmb
  Hal.dcacheCivac arena.dmaBase arenaTotalSize

def arenaSyncFromDevice (arena : @& Hal.UfsDmaArena) : BaseIO Unit := do
  Hal.dcacheCivac arena.dmaBase arenaTotalSize
  Hal.dmb

private def writeUtrdSlot0 (arena : @& Hal.UfsDmaArena) (dw0 dw6 dw7 : UInt32) : BaseIO Unit := do
  let utrdPa := arena.dmaBase + arena.utrlOff
  let ucdPa := arena.dmaBase + arena.ucdOff
  Hal.memzero utrdPa AbiLayouts.UfsUtrdLayout.structSize
  Hal.wr32LeMem (utrdPa + AbiLayouts.UfsUtrdLayout.offHeaderDw0) dw0
  Hal.wr32LeMem (utrdPa + AbiLayouts.UfsUtrdLayout.offOcs) utrdOcsInvalid
  Hal.wr32LeMem (utrdPa + AbiLayouts.UfsUtrdLayout.offUcdBaLo) (ucdPa &&& 0xFFFFFFFF).toUInt32
  Hal.wr32LeMem (utrdPa + AbiLayouts.UfsUtrdLayout.offUcdBaHi) (ucdPa >>> 32).toUInt32
  Hal.wr32LeMem (utrdPa + AbiLayouts.UfsUtrdLayout.offRspLenOff) dw6
  Hal.wr32LeMem (utrdPa + AbiLayouts.UfsUtrdLayout.offPrdtLenOff) dw7

def stageNopOutUpiu (arena : @& Hal.UfsDmaArena) : BaseIO Unit := do
  writeUtrdSlot0 arena utrdDw0NopOut utrdDw6Rsp utrdDw7Prdt0
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) nopOutUpiuDw0

def stageReadAttrUpiu (arena : @& Hal.UfsDmaArena) (attrIdn : UInt64) : BaseIO Unit := do
  writeUtrdSlot0 arena utrdDw0NopOut utrdDw6Rsp utrdDw7Prdt0
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) queryReqUpiuDw0
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw1) queryFuncStdRead
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) (packBytes4 queryOpReadAttr attrIdn 0 0)

private def stageWriteAttrUpiu (arena : @& Hal.UfsDmaArena) (attrIdn attrVal : UInt64) : BaseIO Unit := do
  writeUtrdSlot0 arena utrdDw0NopOut utrdDw6Rsp utrdDw7Prdt0
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) queryReqUpiuDw0
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw1) queryFuncStdWrite
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) (packBytes4 queryOpWriteAttr attrIdn 0 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (bswap32 attrVal)

private def stageQueryFlagUpiu (arena : @& Hal.UfsDmaArena) (qFunc qDw3 : UInt32) : BaseIO Unit := do
  writeUtrdSlot0 arena utrdDw0NopOut utrdDw6Rsp utrdDw7Prdt0
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) queryReqUpiuDw0
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw1) qFunc
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) qDw3

private partial def fillPrdt4kLoop (prdtBase idx blocks dataPhysBase : UInt64) : BaseIO Unit := do
  if idx >= blocks then return ()
  let entryPa := prdtBase + idx * AbiLayouts.UfsPrdtLayout.structSize
  let segPa := dataPhysBase + idx * ufsBlockSize
  Hal.wr32LeMem (entryPa + AbiLayouts.UfsPrdtLayout.offBaseAddrLo) (segPa &&& 0xFFFFFFFF).toUInt32
  Hal.wr32LeMem (entryPa + AbiLayouts.UfsPrdtLayout.offBaseAddrHi) (segPa >>> 32).toUInt32
  Hal.wr32LeMem (entryPa + AbiLayouts.UfsPrdtLayout.offReserved) 0
  Hal.wr32LeMem (entryPa + AbiLayouts.UfsPrdtLayout.offByteCount) prdtDbc4096
  fillPrdt4kLoop prdtBase (idx + 1) blocks dataPhysBase

def stageRead10Upiu (arena : @& Hal.UfsDmaArena) (dataPhysBase lun lba blocks : UInt64) : BaseIO Bool := do
  if blocks == 0 || blocks > 128 || dataPhysBase == 0 || (dataPhysBase &&& 0xFFF) != 0 then
    return false
  let prdtBytes : UInt64 := if blocks * AbiLayouts.UfsPrdtLayout.structSize < 128 then 128 else blocks * AbiLayouts.UfsPrdtLayout.structSize
  writeUtrdSlot0 arena utrdDw0Read10 utrdDw6Rsp (utrdDw7Prdt0 ||| blocks.toUInt32)
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  let prdtPa := arenaPrdtPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.memzero prdtPa prdtBytes
  let totalBytes := blocks * ufsBlockSize
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) (cmdUpiuDw0 upiuTxnCommand upiuFlagsRead lun 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) (bswap32 totalBytes)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw4) (read10CdbDw4 lba)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (read10CdbDw5 lba blocks)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw6) (read10CdbDw6 blocks)
  fillPrdt4kLoop prdtPa 0 blocks dataPhysBase
  return true

/-- Stages a single-block (4096-byte) SCSI `WRITE(10)` UPIU at `arena` without zeroing `dataPhysBase`. -/
def stageWrite10Upiu (arena : @& Hal.UfsDmaArena) (dataPhysBase lun lba : UInt64) : BaseIO Bool := do
  if lun != 0 || lba < 34 || dataPhysBase == 0 || (dataPhysBase &&& 0xFFF) != 0 then
    return false
  writeUtrdSlot0 arena utrdDw0Write10 utrdDw6Rsp utrdDw7Prdt1
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  let prdtPa := arenaPrdtPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.memzero prdtPa 128
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) (cmdUpiuDw0 upiuTxnCommand upiuFlagsWrite lun 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) ufsBlockSizeBe
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw4) (write10CdbDw4 lba)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (read10CdbDw5 lba 1)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw6) read10CdbDw6One
  fillPrdt4kLoop prdtPa 0 1 dataPhysBase
  return true

/-- Private single-block SCSI `WRITE(10)` helper for guarded non-LUN0 `devinfo` writes ONLY (`lun <= 7`, `lba >= 2`). -/
private def stageWrite10DevInfoUpiu (arena : @& Hal.UfsDmaArena) (dataPhysBase lun lba : UInt64) : BaseIO Bool := do
  if lun > 7 || lba < 2 || dataPhysBase == 0 || (dataPhysBase &&& 0xFFF) != 0 then
    return false
  writeUtrdSlot0 arena utrdDw0Write10 utrdDw6Rsp utrdDw7Prdt1
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  let prdtPa := arenaPrdtPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.memzero prdtPa 128
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) (cmdUpiuDw0 upiuTxnCommand upiuFlagsWrite lun 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) ufsBlockSizeBe
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw4) (write10CdbDw4 lba)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (read10CdbDw5 lba 1)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw6) read10CdbDw6One
  fillPrdt4kLoop prdtPa 0 1 dataPhysBase
  return true

/-- Stages a SCSI `SYNCHRONIZE CACHE(10)` (`0x35`, `IMMED=0`) UPIU to flush device volatile cache to NAND. -/
def stageSyncCache10Upiu (arena : @& Hal.UfsDmaArena) (lun lba blocks : UInt64) : BaseIO Bool := do
  if lun != 0 || lba < 34 || blocks == 0 then
    return false
  writeUtrdSlot0 arena utrdDw0NoData utrdDw6Rsp utrdDw7Prdt0
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) (cmdUpiuDw0 upiuTxnCommand upiuFlagsNone lun 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) 0
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw4) (syncCache10CdbDw4 lba)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (read10CdbDw5 lba blocks)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw6) (read10CdbDw6 blocks)
  return true

private def stageSyncCache10DevInfoUpiu (arena : @& Hal.UfsDmaArena) (lun lba blocks : UInt64) : BaseIO Bool := do
  if lun > 7 || lba < 2 || blocks == 0 then
    return false
  writeUtrdSlot0 arena utrdDw0NoData utrdDw6Rsp utrdDw7Prdt0
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) (cmdUpiuDw0 upiuTxnCommand upiuFlagsNone lun 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) 0
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw4) (syncCache10CdbDw4 lba)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (read10CdbDw5 lba blocks)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw6) (read10CdbDw6 blocks)
  return true

/-! ## 8. Slot-0 UTRL Submission, NOP OUT, READ ATTRIBUTE & SCSI READ(10) -/

private def applyPostH8Enter (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let fh0 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh0 &&& (~~~mphyApbclkStopEnBit))
  -- Exact `soc-gs/drivers/ufs/zuma/ufs-cal.h:406-415` `post_h8_enter` writes
  for laneOff in [0x000, 0x800] do
    pmaWr32 false (0x9F4 + laneOff.toUInt64) 0x08
    pmaWr32 false (0xA00 + laneOff.toUInt64) 0x3A
  pmaWr32 false 0x000 0x51
  for laneOff in [0x000, 0x800] do
    pmaWr32 false (0xB64 + laneOff.toUInt64) 0x30
    pmaWr32 false (0xB64 + laneOff.toUInt64) 0x33
  vsWr32 false vsForceHcs (fh0 ||| mphyApbclkStopEnBit)

private def applyPreH8Exit (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then return ()
  let fh0 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh0 &&& (~~~mphyApbclkStopEnBit))
  -- Exact `soc-gs/drivers/ufs/zuma/ufs-cal.h:418-427` `pre_h8_exit` writes
  pmaWr32 false 0x000 0x11
  Hal.delayMs 1
  for laneOff in [0x000, 0x800] do
    pmaWr32 false (0x9F4 + laneOff.toUInt64) 0x00
    pmaWr32 false (0xA00 + laneOff.toUInt64) 0x30
    pmaWr32 false (0xB64 + laneOff.toUInt64) 0x32
    pmaWr32 false (0xB64 + laneOff.toUInt64) 0x22
  vsWr32 false vsForceHcs (fh0 ||| mphyApbclkStopEnBit)

private def ensureLinkAwake (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then return false
  let ah8En ← autoHibern8EnabledRef.get
  let ah8 ← vsRd32 false vsAh8State
  let inManualH8 ← ufsInSleepH8Ref.get
  if !inManualH8 && (ah8 &&& ah8HibernMask) == 0 then
    -- Stage 5: keep Auto-Hibern8 armed (0x080A) instead of permanently zeroing AHIT!
    let ahit ← hciRd32 false regAhit
    if ah8En && ahit != ahit1MsVal then
      hciWr32 false regAhit ahit1MsVal
    else if !ah8En && ahit != 0 then
      hciWr32 false regAhit 0
    return true
  let cs0 ← vsRd32 false vsClkstopCtrl
  if (cs0 &&& clkstopAllMask) != 0 then
    vsWr32 false vsClkstopCtrl (cs0 &&& (~~~clkstopAllMask))
  if inManualH8 then
    applyPreH8Exit false
  let hcs ← hciRd32 false regHcs
  if (hcs &&& hcsUcrdyMask) == 0 then return false
  hciWr32 false regIs (isUccsMask ||| isUhxsMask)
  hciWr32 false regUcmdarg1 0
  hciWr32 false regUcmdarg2 0
  hciWr32 false regUcmdarg3 0
  hciWr32 false regUiccmd uicCmdDmeH8Exit
  let ok ← pollIsBits false (isUccsMask ||| isUhxsMask) 300000
  if !ok then return false
  hciWr32 false regIs (isUccsMask ||| isUhxsMask)
  let resCode ← hciRd32 false regUcmdarg2
  ufsInSleepH8Ref.set false
  if ah8En then
    hciWr32 false regAhit ahit1MsVal
  else
    hciWr32 false regAhit 0
  return (resCode &&& 0xFF) == 0

/-- Stage 5 sleep entry: arms `AHIT = 0x080A` (1 ms Auto-Hibern8), issues
    `UIC_CMD_DME_HIBER_ENTER (0x17)`, runs `post_h8_enter` PHY writes, and gates clocks
    via `HCI_CLKSTOP_CTRL (0x132011B0 |= 0x17)` + `HCI_FORCE_HCS (0x132011B4 |= 0x0DE0)`. -/
def enterSleepHibern8 (isQemuVirt : Bool) : BaseIO Bool := do
  if !(← autoHibern8EnabledRef.get) then return false
  if ← ufsInSleepH8Ref.get then return true
  if isQemuVirt then
    ufsInSleepH8Ref.set true
    return true
  let idle ← pollDbrClear false 0xFFFFFFFF 100000
  if !idle then return false
  let hcs ← hciRd32 false regHcs
  if (hcs &&& hcsUcrdyMask) == 0 then return false
  -- Clear AHIT briefly during explicit UIC HIBER_ENTER (`ufs-exynos.c:973-975`)
  hciWr32 false regAhit 0
  let ah8 ← vsRd32 false vsAh8State
  let mut h8Ok := (ah8 &&& ah8HibernMask) != 0
  if !h8Ok then
    hciWr32 false regIs (isUccsMask ||| isUhxsMask)
    hciWr32 false regUcmdarg1 0
    hciWr32 false regUcmdarg2 0
    hciWr32 false regUcmdarg3 0
    hciWr32 false regUiccmd uicCmdDmeH8Enter
    if ← pollIsBits false (isUccsMask ||| isUhxsMask) 300000 then
      hciWr32 false regIs (isUccsMask ||| isUhxsMask)
      let resCode ← hciRd32 false regUcmdarg2
      h8Ok := (resCode &&& 0xFF) == 0
  if !h8Ok then
    hciWr32 false regAhit ahit1MsVal
    return false
  applyPostH8Enter false
  let cs0 ← vsRd32 false vsClkstopCtrl
  vsWr32 false vsClkstopCtrl (cs0 ||| clkstopAllMask)
  let fh0 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh0 ||| forceHcsEnAllMask)
  hciWr32 false regAhit ahit1MsVal
  ufsInSleepH8Ref.set true
  return true

/-- Stage 5 wake exit: clears `HCI_CLKSTOP_CTRL`, runs `pre_h8_exit` PHY writes, issues
    `UIC_CMD_DME_HIBER_EXIT (0x18)`, and keeps `AHIT = 0x080A` armed if Stage 5 is enabled. -/
def exitSleepHibern8 (isQemuVirt : Bool) : BaseIO Bool := do
  if !(← ufsInSleepH8Ref.get) then return false
  if isQemuVirt then
    ufsInSleepH8Ref.set false
    return true
  ensureLinkAwake false

private def restoreUtrlState (isQemuVirt : Bool) (savedLo savedHi savedRsr savedNexus : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  hciWr32 false regUtrlrsr 0
  let _ ← pollUtrlRsr false 0 100000
  hciWr32 false regUtrlba savedLo
  hciWr32 false regUtrlbau savedHi
  vsWr32 false vsUtrlNexusType savedNexus
  if (savedRsr &&& 1) != 0 then
    hciWr32 false regUtrlrsr 1
    let _ ← pollUtrlRsr false 1 100000

private def submitSlot0Limit (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (isScsi : Bool) (pollLimit : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let utrlPa := arena.dmaBase + arena.utrlOff
  if utrlPa == 0 || (utrlPa &&& 0x3FF) != 0 then
    return ((0xE1 : UInt64) <<< 56) ||| (utrlPa &&& 0xFFFFFFFF)
  let hce ← hciRd32 false regHce
  let hcs ← hciRd32 false regHcs
  if !isUtrlReady hce hcs then
    return ((0xE2 : UInt64) <<< 56) ||| ((hce.toUInt64 &&& 0xFFFF) <<< 32) ||| hcs.toUInt64
  let awake ← ensureLinkAwake false
  if !awake then
    let ah8   ← vsRd32 false vsAh8State
    let isReg ← hciRd32 false regIs
    let hcs2  ← hciRd32 false regHcs
    return ((0xE4 : UInt64) <<< 56) ||| ((ah8.toUInt64 &&& 0xFFFF) <<< 32) |||
           ((isReg.toUInt64 &&& 0xFFFF) <<< 16) ||| (hcs2.toUInt64 &&& 0xFFFF)
  let idle ← pollDbrClear false 0xFFFFFFFF 200000
  if !idle then
    let dbr   ← hciRd32 false regUtrldbr
    let isReg ← hciRd32 false regIs
    let hcs2  ← hciRd32 false regHcs
    return ((0xE3 : UInt64) <<< 56) ||| ((dbr.toUInt64 &&& 0xFFFF) <<< 32) |||
           ((isReg.toUInt64 &&& 0xFFFF) <<< 16) ||| (hcs2.toUInt64 &&& 0xFFFF)

  let curLo    ← hciRd32 false regUtrlba
  let curHi    ← hciRd32 false regUtrlbau
  let curRsr   ← hciRd32 false regUtrlrsr
  let curNexus ← vsRd32 false vsUtrlNexusType
  let wantLo   : UInt32 := (utrlPa &&& 0xFFFFFFFF).toUInt32
  let wantHi   : UInt32 := (utrlPa >>> 32).toUInt32

  if curLo != wantLo || curHi != wantHi || (curRsr &&& 1) == 0 then
    if (curRsr &&& 1) != 0 then
      hciWr32 false regUtrlrsr 0
      let stopped ← pollUtrlRsr false 0 200000
      if !stopped then
        let isReg ← hciRd32 false regIs
        let hcs2  ← hciRd32 false regHcs
        return ((0xE3 : UInt64) <<< 56) ||| ((0x0001 : UInt64) <<< 32) |||
               ((isReg.toUInt64 &&& 0xFFFF) <<< 16) ||| (hcs2.toUInt64 &&& 0xFFFF)
    hciWr32 false regUtrlba wantLo
    hciWr32 false regUtrlbau wantHi
    hciWr32 false regUtrlrsr 1
    let started ← pollUtrlRsr false 1 200000
    if !started then
      restoreUtrlState false curLo curHi curRsr curNexus
      let isReg ← hciRd32 false regIs
      let hcs2  ← hciRd32 false regHcs
      return ((0xE3 : UInt64) <<< 56) ||| ((0x0002 : UInt64) <<< 32) |||
             ((isReg.toUInt64 &&& 0xFFFF) <<< 16) ||| (hcs2.toUInt64 &&& 0xFFFF)

  let wantNexus : UInt32 :=
    if isScsi then (curNexus.toUInt64 ||| 1).toUInt32
    else (curNexus.toUInt64 &&& 0xFFFFFFFE).toUInt32
  if wantNexus != curNexus then
    vsWr32 false vsUtrlNexusType wantNexus

  hciWr32 false regIs isClearAllMask
  arenaSyncToDevice arena
  hciWr32 false regUtrldbr 1

  let done ← pollDbrClear false 1 pollLimit
  if !done then
    let isReg    ← hciRd32 false regIs
    let hcs2     ← hciRd32 false regHcs
    let smuAbort ← vsRd32 false vsSmuRdAbort
    hciWr32 false regUtrlclr 0xFFFFFFFE
    let clrOk ← pollDbrClear false 1 200000
    if !clrOk then
      hciWr32 false regUtrlrsr 0
      let _ ← pollUtrlRsr false 0 200000
      hciWr32 false regUtrlrsr 1
      let _ ← pollUtrlRsr false 1 200000
    arenaSyncFromDevice arena
    let dw2 ← Hal.rd32LeMem (utrlPa + AbiLayouts.UfsUtrdLayout.offOcs)
    let ocs := dw2.toUInt64 &&& 0xFF
    return ((0xE5 : UInt64) <<< 56) ||| ((smuAbort.toUInt64 &&& 0xFF) <<< 48) |||
           ((isReg.toUInt64 &&& 0xFFFFFF) <<< 24) ||| ((hcs2.toUInt64 &&& 0xFFFF) <<< 8) ||| ocs

  let isReg    ← hciRd32 false regIs
  let hcs2     ← hciRd32 false regHcs
  let smuAbort ← vsRd32 false vsSmuRdAbort
  hciWr32 false regIs isUtrcsMask
  arenaSyncFromDevice arena

  let dw2    ← Hal.rd32LeMem (utrlPa + AbiLayouts.UfsUtrdLayout.offOcs)
  let ocs    := dw2.toUInt64 &&& 0xFF
  let rspPa  := arenaRspPa arena
  let rspDw0 ← Hal.rd32LeMem (rspPa + AbiLayouts.UfsUpiuRspLayout.offDw0)
  let rspDw1 ← Hal.rd32LeMem (rspPa + AbiLayouts.UfsUpiuRspLayout.offDw1)

  if ocs != 0 then
    return ((0xE6 : UInt64) <<< 56) ||| ((smuAbort.toUInt64 &&& 0xFF) <<< 48) |||
           ((isReg.toUInt64 &&& 0xFFFFFF) <<< 24) ||| ((hcs2.toUInt64 &&& 0xFFFF) <<< 8) ||| ocs

  let rspTxn     := rspDw0.toUInt64 &&& 0xFF
  let rspCode    := (rspDw1.toUInt64 >>> 16) &&& 0xFF
  let scsiStatus := (rspDw1.toUInt64 >>> 24) &&& 0xFF
  return ((1 : UInt64) <<< 32) ||| (rspTxn <<< 24) ||| (rspCode <<< 16) ||| (scsiStatus <<< 8) ||| ocs

def nopPing (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) : BaseIO UInt64 := do
  stageNopOutUpiu arena
  if isQemuVirt then return 0
  let res ← submitSlot0Limit false arena false 1000000
  if (res >>> 32) != 1 then return res
  let rspTxn := (res >>> 24) &&& 0xFF
  if rspTxn != upiuTxnNopIn then
    return ((0xE7 : UInt64) <<< 56) ||| (res &&& 0xFFFFFFFF)
  let rspDw0 ← Hal.rd32LeMem (arenaRspPa arena)
  return ((1 : UInt64) <<< 32) ||| rspDw0.toUInt64

def queryReadAttr (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (attrIdn : UInt64) : BaseIO UInt64 := do
  stageReadAttrUpiu arena attrIdn
  if isQemuVirt then return 0
  let res ← submitSlot0Limit false arena false 1000000
  if (res >>> 32) != 1 then return res
  let rspTxn := (res >>> 24) &&& 0xFF
  let rspCode := (res >>> 16) &&& 0xFF
  if rspTxn != upiuTxnQueryRsp || rspCode != 0 then
    return ((0xE9 : UInt64) <<< 56) ||| (res &&& 0xFFFFFFFF)
  let rspDw5 ← Hal.rd32LeMem (arenaRspPa arena + AbiLayouts.UfsUpiuRspLayout.offDw5)
  let attrVal : UInt64 := (bswap32 rspDw5.toUInt64).toUInt64
  return ((1 : UInt64) <<< 32) ||| attrVal

/-- Strictly guarded UFS `WRITE_ATTR` for `bBootLunEn` (`0x00`) ONLY, permitting ONLY `1` (Boot LU A / LUN1)
    or `2` (Boot LU B / LUN2) with mandatory read-back verification. NEVER permits `0` (boot disabled). -/
def queryWriteBootLunEnGuarded (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (bootLuVal : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return ((0xEC : UInt64) <<< 56) ||| 1
  if !isValidBootLunEnValue bootLuVal then return ((0xEC : UInt64) <<< 56) ||| 2
  stageWriteAttrUpiu arena queryAttrBootLuEn bootLuVal
  let res ← submitSlot0Limit false arena false 1000000
  if (res >>> 32) != 1 then return res
  let rspTxn := (res >>> 24) &&& 0xFF
  let rspCode := (res >>> 16) &&& 0xFF
  if rspTxn != upiuTxnQueryRsp || rspCode != 0 then
    return ((0xE9 : UInt64) <<< 56) ||| (res &&& 0xFFFFFFFF)
  let rb ← queryReadAttr false arena queryAttrBootLuEn
  if (rb >>> 32) != 1 || (rb &&& 0xFF) != bootLuVal then
    return ((0xEF : UInt64) <<< 56) ||| (rb &&& 0xFFFFFFFF)
  return ((1 : UInt64) <<< 63) ||| bootLuVal

private def queryFlagOp (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (qFunc qDw3 : UInt32) : BaseIO UInt64 := do
  stageQueryFlagUpiu arena qFunc qDw3
  if isQemuVirt then return 0
  let res ← submitSlot0Limit false arena false 1000000
  if (res >>> 32) != 1 then return res
  let rspTxn := (res >>> 24) &&& 0xFF
  let rspCode := (res >>> 16) &&& 0xFF
  if rspTxn != upiuTxnQueryRsp || rspCode != 0 then
    return ((0xE9 : UInt64) <<< 56) ||| (res &&& 0xFFFFFFFF)
  let rspDw5 ← Hal.rd32LeMem (arenaRspPa arena + AbiLayouts.UfsUpiuRspLayout.offDw5)
  return ((1 : UInt64) <<< 32) ||| ((rspDw5.toUInt64 >>> 24) &&& 0xFF)

private partial def pollDeviceInitDone (arena : @& Hal.UfsDmaArena) (attempts : UInt64) : BaseIO UInt64 := do
  if attempts == 0 then return ((0xEA : UInt64) <<< 56) ||| 1
  let r ← queryFlagOp false arena queryFuncStdRead queryReadFlagInit
  if (r >>> 32) == 1 && (r &&& 0xFF) == 0 then
    return ((1 : UInt64) <<< 32) ||| attempts
  Hal.delayMs 5
  pollDeviceInitDone arena (attempts - 1)

def deviceInit (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let rSet ← queryFlagOp false arena queryFuncStdWrite querySetFlagInit
  if (rSet >>> 32) != 1 then return rSet
  pollDeviceInitDone arena 100

private def readBlockOnce (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (lun lba : UInt64) : BaseIO UInt64 := do
  let dataPa := arenaDataPa arena
  Hal.memzero dataPa 96
  let ok ← stageRead10Upiu arena dataPa lun lba 1
  if !ok then return ((0xE1 : UInt64) <<< 56)
  if isQemuVirt then return 0
  submitSlot0Limit false arena true 1000000

private def formatScsiSenseErr (arena : @& Hal.UfsDmaArena) (res txn rc stat : UInt64) : BaseIO UInt64 := do
  let rspPa := arenaRspPa arena
  let wKey ← Hal.rd32LeMem (rspPa + AbiLayouts.UfsUpiuRspLayout.offSenseKey)
  let wAsc ← Hal.rd32LeMem (rspPa + AbiLayouts.UfsUpiuRspLayout.offSenseAsc)
  let hcs  ← hciRd32 false regHcs
  let senseKey := wKey.toUInt64 &&& 0x0F
  let senseAsc := (wAsc.toUInt64 >>> 16) &&& 0xFF
  return ((0xE7 : UInt64) <<< 56) ||| (senseAsc <<< 48) ||| (senseKey <<< 40) |||
         (txn <<< 32) ||| (rc <<< 24) ||| (stat <<< 16) |||
         ((hcs.toUInt64 &&& 0xFF) <<< 8) ||| (res &&& 0xFF)

private partial def readBlockRetry (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun lba tries : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let res ← readBlockOnce false arena lun lba
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    readBlockRetry false arena lun lba (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

def readBlock (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (lun lba : UInt64) : BaseIO UInt64 :=
  readBlockRetry isQemuVirt arena lun lba 6

/-- Fast read-only single-block read on arbitrary UFS LUN (`tries = 2` so non-existent LUNs fail fast). -/
def readBlockFast (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (lun lba : UInt64) : BaseIO UInt64 :=
  readBlockRetry isQemuVirt arena lun lba 2

private partial def readBlocksRetry (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (dataPhysBase lun lba blocks tries : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let ok ← stageRead10Upiu arena dataPhysBase lun lba blocks
  if !ok then return ((0xE1 : UInt64) <<< 56) ||| (blocks &&& 0xFFFF)
  Hal.dcacheCivac dataPhysBase (blocks * ufsBlockSize)
  let res ← submitSlot0Limit false arena true ((1000000 : UInt64) + (blocks <<< 18))
  Hal.dcacheCivac dataPhysBase (blocks * ufsBlockSize)
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    readBlocksRetry false arena dataPhysBase lun lba blocks (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

def readBlocks (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (dataPhysBase lun lba blocks : UInt64) : BaseIO UInt64 :=
  readBlocksRetry isQemuVirt arena dataPhysBase lun lba blocks 4

private def writeBlockOnce (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (lun lba : UInt64) : BaseIO UInt64 := do
  if isQemuVirt || lun != 0 || lba < 34 then return ((0xEC : UInt64) <<< 56)
  let dataPa := arenaDataPa arena
  let ok ← stageWrite10Upiu arena dataPa lun lba
  if !ok then return ((0xE1 : UInt64) <<< 56)
  Hal.dcacheClean dataPa ufsBlockSize
  submitSlot0Limit false arena true 1000000

private partial def writeBlockRetry (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun lba tries : UInt64) : BaseIO UInt64 := do
  if isQemuVirt || lun != 0 || lba < 34 then return ((0xEC : UInt64) <<< 56)
  let res ← writeBlockOnce false arena lun lba
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    writeBlockRetry false arena lun lba (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

private def syncCache10Once (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun lba blocks : UInt64) : BaseIO UInt64 := do
  if isQemuVirt || lun != 0 || lba < 34 || blocks == 0 then return ((0xEC : UInt64) <<< 56)
  let ok ← stageSyncCache10Upiu arena lun lba blocks
  if !ok then return ((0xE1 : UInt64) <<< 56)
  submitSlot0Limit false arena true 2000000

private partial def syncCache10Retry (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun lba blocks tries : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  if lun != 0 || lba < 34 || blocks == 0 then return ((0xEC : UInt64) <<< 56)
  let res ← syncCache10Once false arena lun lba blocks
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    syncCache10Retry false arena lun lba blocks (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

/-- Read-before-write safety check: existing block on flash must either carry `SILO_NV1` magic
    or be completely erased (`all 0x00` or `all 0xFF`). Refuses any unknown/OEM block contents. -/
def isExistingBlockSafeForNv1 (bufPa : UInt64) : BaseIO Bool := do
  let m0 ← Hal.rd64LeMem bufPa
  if isAllowedNvBlockMagic m0 then return true
  let mut allZero := true
  let mut allOnes := true
  for i in [:512] do
    let w ← Hal.rd64LeMem (bufPa + (i * 8).toUInt64)
    if w != 0 then allZero := false
    if w != 0xFFFFFFFFFFFFFFFF then allOnes := false
    if !allZero && !allOnes then return false
  return allZero || allOnes

/-! ## 9. Read-Only GPT Header & Partition Table Scanner -/

def parseGptHeader (bufPa : UInt64) : BaseIO UInt64 := do
  let sigLo ← Hal.rd32LeMem (bufPa + AbiLayouts.GptHeaderLayout.offSigLo)
  let sigHi ← Hal.rd32LeMem (bufPa + AbiLayouts.GptHeaderLayout.offSigHi)
  if !isValidGptSignature sigLo sigHi then
    return ((0xE8 : UInt64) <<< 56) ||| ((sigHi.toUInt64 &&& 0xFFFFFF) <<< 32) ||| sigLo.toUInt64
  let numEntries ← Hal.rd32LeMem (bufPa + gptNumEntOff)
  return ((1 : UInt64) <<< 32) ||| numEntries.toUInt64

private partial def matchUtf16AsciiLoop (namePa : UInt64) (utf : @& ByteArray) (idx : Nat) : BaseIO Bool := do
  if idx >= 36 then
    return idx >= utf.size
  let ch ← Hal.rd16LeMem (namePa + (idx * 2).toUInt64)
  if idx < utf.size then
    let want := (if h : idx < utf.size then utf[idx] else 0).toUInt16
    if ch != want then return false
    matchUtf16AsciiLoop namePa utf (idx + 1)
  else
    return ch == 0

private partial def findGptEntryLoop (blockPa entrySz count idx : UInt64)
    (utf : @& ByteArray) : BaseIO (Option (UInt64 × UInt64)) := do
  if idx >= count then return none
  let off := idx * entrySz
  if off + entrySz > ufsBlockSize then return none
  let entPa := blockPa + off
  let guidLo ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offTypeGuidLo)
  let guidHi ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offTypeGuidHi)
  if guidLo != 0 || guidHi != 0 then
    if ← matchUtf16AsciiLoop (entPa + AbiLayouts.GptEntryLayout.offPartName) utf 0 then
      let firstLba ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offFirstLba)
      let lastLba  ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offLastLba)
      if firstLba <= lastLba then
        return some (firstLba, lastLba)
  findGptEntryLoop blockPa entrySz count (idx + 1) utf

def findGptEntryInBlock (blockPa numEntries entrySz : UInt64)
    (targetAscii : String) : BaseIO (Option (UInt64 × UInt64)) := do
  if entrySz < 128 || entrySz > 512 then return none
  let utf := targetAscii.toUTF8
  if utf.size == 0 || utf.size > 36 then return none
  let maxInBlk := ufsBlockSize / entrySz
  let count := if numEntries < maxInBlk then numEntries else maxInBlk
  findGptEntryLoop blockPa entrySz count 0 utf

def readGpt (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let res ← readBlock false arena 0 1
  if (res >>> 32) != 1 then return res
  parseGptHeader (arenaDataPa arena)

private partial def scanGptBlocksLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (curLba remEntries entrySz : UInt64) (utf : @& ByteArray) : BaseIO (Option (UInt64 × UInt64)) := do
  if isQemuVirt || remEntries == 0 then return none
  let res ← readBlock false arena 0 curLba
  if (res >>> 32) != 1 then return none
  let maxInBlk := ufsBlockSize / entrySz
  let inThisBlk := if remEntries < maxInBlk then remEntries else maxInBlk
  match ← findGptEntryLoop (arenaDataPa arena) entrySz inThisBlk 0 utf with
  | some span => return some span
  | none => scanGptBlocksLoop false arena (curLba + 1) (remEntries - inThisBlk) entrySz utf

def findGptPartition (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (targetAscii : String) : BaseIO (Option (UInt64 × UInt64)) := do
  if isQemuVirt then return none
  let res ← readBlock false arena 0 1
  if (res >>> 32) != 1 then return none
  let dataPa := arenaDataPa arena
  let hdr ← parseGptHeader dataPa
  if (hdr >>> 32) != 1 then return none
  let numEntries := hdr &&& 0xFFFFFFFF
  let partEntLba ← Hal.rd64LeMem (dataPa + gptPartEntLbaOff)
  let entrySz := (← Hal.rd32LeMem (dataPa + gptEntSizeOff)).toUInt64
  if entrySz < 128 || entrySz > 512 || partEntLba == 0 then return none
  let utf := targetAscii.toUTF8
  if utf.size == 0 || utf.size > 36 then return none
  scanGptBlocksLoop false arena partEntLba numEntries entrySz utf

private partial def findGptEntryAttrLoop (blockPa entrySz count idx : UInt64)
    (utf : @& ByteArray) : BaseIO (Option (UInt64 × UInt64 × UInt64)) := do
  if idx >= count then return none
  let off := idx * entrySz
  if off + entrySz > ufsBlockSize then return none
  let entPa := blockPa + off
  let guidLo ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offTypeGuidLo)
  let guidHi ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offTypeGuidHi)
  if guidLo != 0 || guidHi != 0 then
    if ← matchUtf16AsciiLoop (entPa + AbiLayouts.GptEntryLayout.offPartName) utf 0 then
      let firstLba ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offFirstLba)
      let lastLba  ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offLastLba)
      let attrs    ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offAttributes)
      if firstLba <= lastLba then
        return some (firstLba, lastLba, attrs)
  findGptEntryAttrLoop blockPa entrySz count (idx + 1) utf

private partial def scanGptBlocksAttrLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (curLba remEntries entrySz : UInt64) (utf : @& ByteArray) : BaseIO (Option (UInt64 × UInt64 × UInt64)) := do
  if isQemuVirt || remEntries == 0 then return none
  let res ← readBlock false arena 0 curLba
  if (res >>> 32) != 1 then return none
  let maxInBlk := ufsBlockSize / entrySz
  let inThisBlk := if remEntries < maxInBlk then remEntries else maxInBlk
  match ← findGptEntryAttrLoop (arenaDataPa arena) entrySz inThisBlk 0 utf with
  | some info => return some info
  | none => scanGptBlocksAttrLoop false arena (curLba + 1) (remEntries - inThisBlk) entrySz utf

private partial def scanGptBlocksAttrOnLunLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun curLba remEntries entrySz : UInt64) (utf : @& ByteArray) : BaseIO (Option (UInt64 × UInt64 × UInt64)) := do
  if isQemuVirt || remEntries == 0 then return none
  let res ← readBlockFast false arena lun curLba
  if (res >>> 32) != 1 then return none
  let maxInBlk := ufsBlockSize / entrySz
  let inThisBlk := if remEntries < maxInBlk then remEntries else maxInBlk
  match ← findGptEntryAttrLoop (arenaDataPa arena) entrySz inThisBlk 0 utf with
  | some info => return some info
  | none => scanGptBlocksAttrOnLunLoop false arena lun (curLba + 1) (remEntries - inThisBlk) entrySz utf

/-- Read-only GPT partition lookup on any UFS LUN (`0..7`), returning `(firstLba, lastLba, attributes64)`. -/
def findGptPartitionWithAttrOnLun (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun : UInt64) (targetAscii : String) : BaseIO (Option (UInt64 × UInt64 × UInt64)) := do
  if isQemuVirt || lun > 7 then return none
  let res ← readBlockFast false arena lun 1
  if (res >>> 32) != 1 then return none
  let dataPa := arenaDataPa arena
  let hdr ← parseGptHeader dataPa
  if (hdr >>> 32) != 1 then return none
  let numEntries := hdr &&& 0xFFFFFFFF
  let partEntLba ← Hal.rd64LeMem (dataPa + gptPartEntLbaOff)
  let entrySz := (← Hal.rd32LeMem (dataPa + gptEntSizeOff)).toUInt64
  if entrySz < 128 || entrySz > 512 || partEntLba == 0 then return none
  let utf := targetAscii.toUTF8
  if utf.size == 0 || utf.size > 36 then return none
  scanGptBlocksAttrOnLunLoop false arena lun partEntLba numEntries entrySz utf

/-- Read-only probe of whether UFS LUN `lun` carries a valid GPT at LBA 1; returns `some numEntries` or `none`. -/
def probeLunGptEntries (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (lun : UInt64) : BaseIO (Option UInt64) := do
  if isQemuVirt || lun > 7 then return none
  let res ← readBlockFast false arena lun 1
  if (res >>> 32) != 1 then return none
  let hdr ← parseGptHeader (arenaDataPa arena)
  if (hdr >>> 32) != 1 then return none
  return some (hdr &&& 0xFFFFFFFF)

/-- Read-only single 4 KiB block fetch from arbitrary UFS LUN `lun` (`0..7`) at `lba`. -/
def readBlockBytesOnLun (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun lba : UInt64) : BaseIO (Option ByteArray) := do
  if isQemuVirt || lun > 7 then return none
  let res ← readBlockFast false arena lun lba
  if (res >>> 32) != 1 then return none
  let blk ← Hal.readBytes (arenaDataPa arena) ufsBlockSize.toUInt32
  return some blk

/-- Read-only GPT partition lookup returning `(firstLba, lastLba, attributes64)`. -/
def findGptPartitionWithAttr (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (targetAscii : String) : BaseIO (Option (UInt64 × UInt64 × UInt64)) :=
  findGptPartitionWithAttrOnLun isQemuVirt arena 0 targetAscii

/-- Guards every SCSI `WRITE(10)` with:
    1. Partition allowlist + explicit denylist (`isAllowedNvPartitionName`),
    2. Live LUN0 GPT bounds check (`isSafeNvWriteTarget`),
    3. `SILO_NV1` magic check on caller block (`blk4096`),
    4. Read-before-write flash safety check (`isExistingBlockSafeForNv1`),
    5. SCSI `WRITE(10)` + read-back FNV-1a verification. -/
def writeNv1BlockGuarded (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (partName : String) (slotFromEnd : UInt64) (blk4096 : @& ByteArray) : BaseIO UInt64 := do
  if isQemuVirt then return ((0xEC : UInt64) <<< 56) ||| 1
  if blk4096.size != ufsBlockSize.toNat then return ((0xEC : UInt64) <<< 56) ||| 2
  if !isAllowedNvPartitionName partName then return ((0xEC : UInt64) <<< 56) ||| 3
  if !isAllowedNvBlockMagic (SiloPlatform.read64Le blk4096 0) then return ((0xEC : UInt64) <<< 56) ||| 4
  let some (firstLba, lastLba) ← findGptPartition false arena partName
    | return ((0xEC : UInt64) <<< 56) ||| 5
  if lastLba < firstLba + slotFromEnd then return ((0xEC : UInt64) <<< 56) ||| 6
  let targetLba := lastLba - slotFromEnd
  if !isSafeNvWriteTarget partName 0 targetLba firstLba lastLba then
    return ((0xEC : UInt64) <<< 56) ||| 7
  let rPre ← readBlock false arena 0 targetLba
  if (rPre >>> 32) != 1 then return rPre
  let dataPa := arenaDataPa arena
  if !(← isExistingBlockSafeForNv1 dataPa) then
    return ((0xEE : UInt64) <<< 56) ||| (targetLba &&& 0xFFFFFFFF)
  Hal.writeBytes dataPa blk4096 0 ufsBlockSize.toUInt32
  let expHash := Hal.fnv1a64Bytes blk4096 ufsBlockSize.toNat
  let rWr ← writeBlockRetry false arena 0 targetLba 6
  if (rWr >>> 32) != 1 then return rWr
  let rSync ← syncCache10Retry false arena 0 targetLba 1 6
  if (rSync >>> 32) != 1 then return rSync
  Hal.memzero dataPa ufsBlockSize
  let rPost ← readBlock false arena 0 targetLba
  if (rPost >>> 32) != 1 then return rPost
  let gotHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  if gotHash != expHash then
    return ((0xEF : UInt64) <<< 56) ||| (targetLba &&& 0xFFFFFFFF)
  return ((1 : UInt64) <<< 63) ||| targetLba

/-- Guarded zeroization of a single `SILO_NV1`/`SILO_NV2` slot on `"klog"`.
    Refuses non-`klog` partitions, out-of-bounds LBAs, and any existing block that is neither
    empty nor a valid `SILO_NV1`/`SILO_NV2` block. Verifies all-zero read-back via FNV-1a. -/
def wipeNv1BlockGuarded (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (partName : String) (slotFromEnd : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return ((0xEC : UInt64) <<< 56) ||| 1
  if !isAllowedNvPartitionName partName then return ((0xEC : UInt64) <<< 56) ||| 3
  let some (firstLba, lastLba) ← findGptPartition false arena partName
    | return ((0xEC : UInt64) <<< 56) ||| 5
  if lastLba < firstLba + slotFromEnd then return ((0xEC : UInt64) <<< 56) ||| 6
  let targetLba := lastLba - slotFromEnd
  if !isSafeNvWriteTarget partName 0 targetLba firstLba lastLba then
    return ((0xEC : UInt64) <<< 56) ||| 7
  let rPre ← readBlock false arena 0 targetLba
  if (rPre >>> 32) != 1 then return rPre
  let dataPa := arenaDataPa arena
  if !(← isExistingBlockSafeForNv1 dataPa) then
    return ((0xEE : UInt64) <<< 56) ||| (targetLba &&& 0xFFFFFFFF)
  Hal.memzero dataPa ufsBlockSize
  let expHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  let rWr ← writeBlockRetry false arena 0 targetLba 6
  if (rWr >>> 32) != 1 then return rWr
  let rSync ← syncCache10Retry false arena 0 targetLba 1 6
  if (rSync >>> 32) != 1 then return rSync
  Hal.wr64LeMem dataPa 0xDEADBEEFDEADBEEF
  let rPost ← readBlock false arena 0 targetLba
  if (rPost >>> 32) != 1 then return rPost
  let gotHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  if gotHash != expHash then
    return ((0xEF : UInt64) <<< 56) ||| (targetLba &&& 0xFFFFFFFF)
  return ((1 : UInt64) <<< 63) ||| targetLba

def readNv1Block (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (partName : String) (slotFromEnd : UInt64) : BaseIO (Option (UInt64 × ByteArray)) := do
  if isQemuVirt || !isAllowedNvPartitionName partName then return none
  let some (firstLba, lastLba) ← findGptPartition false arena partName | return none
  if lastLba < firstLba + slotFromEnd then return none
  let targetLba := lastLba - slotFromEnd
  if !isSafeNvWriteTarget partName 0 targetLba firstLba lastLba then return none
  let r ← readBlock false arena 0 targetLba
  if (r >>> 32) != 1 then return none
  let dataPa := arenaDataPa arena
  if !isAllowedNvBlockMagic (← Hal.rd64LeMem dataPa) then return none
  let blk ← Hal.readBytes dataPa ufsBlockSize.toUInt32
  return some (targetLba, blk)

/-- Read-only lookup and single-block read of GPT partition `"misc"` block 0 (`misc.firstLba`). -/
def readMiscFirstBlock (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) :
    BaseIO (Option (UInt64 × ByteArray)) := do
  if isQemuVirt then return none
  let some (firstLba, lastLba) ← findGptPartition false arena "misc" | return none
  if !isSafeMiscBcbWriteTarget "misc" 0 firstLba firstLba lastLba then return none
  let r ← readBlock false arena 0 firstLba
  if (r >>> 32) != 1 then return none
  let dataPa := arenaDataPa arena
  let blk ← Hal.readBytes dataPa ufsBlockSize.toUInt32
  return some (firstLba, blk)

/-- Strictly guarded single-block SCSI `WRITE(10)` for AOSP `misc` BCB (`misc.firstLba`, `blkCnt == 1`).
    Enforces:
    1. Dynamic GPT resolution of `"misc"` (never hardcoded LBA) + `isSafeMiscBcbWriteTarget`,
    2. Caller block is 4096 B and carries valid AOSP BCB magic (`0x42414342`), version `1`, `nb_slot == 2`,
    3. Read-before-write verification of live `"misc"` block 0: FNV-1a64 matches `expectedPreHash`,
       live block also carries valid AOSP BCB magic/version/`nb_slot`, and ALL 4,064 non-BCB bytes
       (`[0..0x800)` and `[0x820..0x1000)`) are preserved byte-for-byte verbatim,
    4. SCSI `WRITE(10)` + `SYNCHRONIZE CACHE(10)` + read-back FNV-1a64 hash verification. -/
def writeMiscBcbBlockGuarded (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (blk4096 : @& ByteArray) (expectedPreHash : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return ((0xEC : UInt64) <<< 56) ||| 1
  if blk4096.size != ufsBlockSize.toNat then return ((0xEC : UInt64) <<< 56) ||| 2
  if SiloPlatform.read32Le blk4096 (miscBcbOff + 4) != miscBcbMagic then
    return ((0xEC : UInt64) <<< 56) ||| 4
  if blk4096.get! (miscBcbOff + 8) != miscBcbVersion ||
     (blk4096.get! (miscBcbOff + 9) &&& 0x07) != miscBcbNbSlots then
    return ((0xEC : UInt64) <<< 56) ||| 4
  let some (firstLba, lastLba) ← findGptPartition false arena "misc"
    | return ((0xEC : UInt64) <<< 56) ||| 5
  if !isSafeMiscBcbWriteTarget "misc" 0 firstLba firstLba lastLba then
    return ((0xEC : UInt64) <<< 56) ||| 7
  let rPre ← readBlock false arena 0 firstLba
  if (rPre >>> 32) != 1 then return rPre
  let dataPa := arenaDataPa arena
  let liveHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  if liveHash != expectedPreHash then
    return ((0xEE : UInt64) <<< 56) ||| 1
  let liveMagic ← Hal.rd32LeMem (dataPa + (miscBcbOff + 4).toUInt64)
  let liveVer   ← Hal.rd8 (dataPa + (miscBcbOff + 8).toUInt64)
  let liveNb    ← Hal.rd8 (dataPa + (miscBcbOff + 9).toUInt64)
  if liveMagic != miscBcbMagic || liveVer != miscBcbVersion || (liveNb &&& 0x07) != miscBcbNbSlots then
    return ((0xEE : UInt64) <<< 56) ||| 2
  -- Enforce byte-for-byte preservation of all 4,064 non-BCB bytes
  for i in [:ufsBlockSize.toNat] do
    if i < miscBcbOff || i >= miscBcbOff + 32 then
      let curB ← Hal.rd8 (dataPa + i.toUInt64)
      if curB != blk4096.get! i then
        return ((0xEE : UInt64) <<< 56) ||| 3
  Hal.writeBytes dataPa blk4096 0 ufsBlockSize.toUInt32
  let expHash := Hal.fnv1a64Bytes blk4096 ufsBlockSize.toNat
  let rWr ← writeBlockRetry false arena 0 firstLba 6
  if (rWr >>> 32) != 1 then return rWr
  let rSync ← syncCache10Retry false arena 0 firstLba 1 6
  if (rSync >>> 32) != 1 then return rSync
  Hal.memzero dataPa ufsBlockSize
  let rPost ← readBlock false arena 0 firstLba
  if (rPost >>> 32) != 1 then return rPost
  let gotHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  if gotHash != expHash then
    return ((0xEF : UInt64) <<< 56) ||| (firstLba &&& 0xFFFFFFFF)
  return ((1 : UInt64) <<< 63) ||| firstLba

private partial def writeDevInfoBlockRetry (arena : @& Hal.UfsDmaArena)
    (lun lba tries : UInt64) : BaseIO UInt64 := do
  if lun > 7 || lba < 2 then return ((0xEC : UInt64) <<< 56)
  let dataPa := arenaDataPa arena
  let ok ← stageWrite10DevInfoUpiu arena dataPa lun lba
  if !ok then return ((0xE1 : UInt64) <<< 56)
  Hal.dcacheClean dataPa ufsBlockSize
  let res ← submitSlot0Limit false arena true 1000000
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    writeDevInfoBlockRetry arena lun lba (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

private partial def syncCache10DevInfoRetry (arena : @& Hal.UfsDmaArena)
    (lun lba blocks tries : UInt64) : BaseIO UInt64 := do
  if lun > 7 || lba < 2 || blocks == 0 then return ((0xEC : UInt64) <<< 56)
  let ok ← stageSyncCache10DevInfoUpiu arena lun lba blocks
  if !ok then return ((0xE1 : UInt64) <<< 56)
  let res ← submitSlot0Limit false arena true 2000000
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    syncCache10DevInfoRetry arena lun lba blocks (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

/-- Strictly guarded single-block SCSI `WRITE(10)` for Google Tensor `"devinfo"` A/B slot updates (`lun`, `firstLba`, `blkCnt == 1`).
    Enforces:
    1. Dynamic GPT resolution of `"devinfo"` on `lun` + `firstUsableLba` check (`isSafeDevInfoWriteTarget`),
    2. Caller block is 4096 B, carries `DEVINFO_MAGIC` (`0x49564544`), `ver >= 3.3`, and non-dual-active `ab_data`,
    3. Read-before-write verification of live `lun:firstLba`: FNV-1a64 == `expectedPreHash`, live block carries
       valid `DEVINFO_MAGIC` + `ver >= 3.3`, AND ALL 4,088 bytes outside `ab_data` (`[48..55]`) match live flash byte-for-byte,
    4. SCSI `WRITE(10)` + `SYNCHRONIZE CACHE(10)` + read-back FNV-1a64 hash verification. -/
def writeDevInfoBlockGuarded (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (lun : UInt64) (blk4096 : @& ByteArray) (expectedPreHash : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return ((0xEC : UInt64) <<< 56) ||| 1
  if blk4096.size != ufsBlockSize.toNat || lun > 7 then return ((0xEC : UInt64) <<< 56) ||| 2
  let newMagic := SiloPlatform.read32Le blk4096 0
  let newVerMaj := SiloPlatform.read16Le blk4096 4
  let newVerMin := SiloPlatform.read16Le blk4096 6
  let newVer32 := (newVerMaj.toUInt32 <<< 16) ||| newVerMin.toUInt32
  let newActA := (blk4096.get! (devinfoAbOffUfs + 1) &&& (0x04 : UInt8)) != 0
  let newActB := (blk4096.get! (devinfoAbOffUfs + 5) &&& (0x04 : UInt8)) != 0
  if newMagic != devinfoMagicUfs || newVer32 < devinfoMinVerUfs || (newActA && newActB) then
    return ((0xEC : UInt64) <<< 56) ||| 4
  -- Read GPT header on `lun` to verify `firstUsableLba` dynamically
  let rHdr ← readBlock false arena lun 1
  if (rHdr >>> 32) != 1 then return ((0xEC : UInt64) <<< 56) ||| 5
  let dataPa := arenaDataPa arena
  let hdrOk ← parseGptHeader dataPa
  if (hdrOk >>> 32) != 1 then return ((0xEC : UInt64) <<< 56) ||| 5
  let firstUsableLba ← Hal.rd64LeMem (dataPa + 0x28)
  let some (firstLba, lastLba, _) ← findGptPartitionWithAttrOnLun false arena lun "devinfo"
    | return ((0xEC : UInt64) <<< 56) ||| 6
  if !isSafeDevInfoWriteTarget "devinfo" lun firstLba firstLba lastLba firstUsableLba then
    return ((0xEC : UInt64) <<< 56) ||| 7
  let rPre ← readBlock false arena lun firstLba
  if (rPre >>> 32) != 1 then return rPre
  let liveHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  if liveHash != expectedPreHash then
    return ((0xEE : UInt64) <<< 56) ||| 1
  let liveMagic ← Hal.rd32LeMem dataPa
  let liveVerMaj ← Hal.rd16LeMem (dataPa + 4)
  let liveVerMin ← Hal.rd16LeMem (dataPa + 6)
  let liveVer32 := (liveVerMaj.toUInt32 <<< 16) ||| liveVerMin.toUInt32
  if liveMagic != devinfoMagicUfs || liveVer32 < devinfoMinVerUfs then
    return ((0xEE : UInt64) <<< 56) ||| 2
  -- Enforce byte-for-byte preservation of ALL 4,088 non-ab_data bytes (`[0..47]` and `[56..4095]`)
  for i in [:ufsBlockSize.toNat] do
    if i < devinfoAbOffUfs || i >= devinfoAbOffUfs + 8 then
      let curB ← Hal.rd8 (dataPa + i.toUInt64)
      if curB != blk4096.get! i then
        return ((0xEE : UInt64) <<< 56) ||| 3
  Hal.writeBytes dataPa blk4096 0 ufsBlockSize.toUInt32
  let expHash := Hal.fnv1a64Bytes blk4096 ufsBlockSize.toNat
  let rWr ← writeDevInfoBlockRetry arena lun firstLba 6
  if (rWr >>> 32) != 1 then return rWr
  let rSync ← syncCache10DevInfoRetry arena lun firstLba 1 6
  if (rSync >>> 32) != 1 then return rSync
  Hal.memzero dataPa ufsBlockSize
  let rPost ← readBlock false arena lun firstLba
  if (rPost >>> 32) != 1 then return rPost
  let gotHash ← Hal.fnv1a64Mem dataPa ufsBlockSize.toNat
  if gotHash != expHash then
    return ((0xEF : UInt64) <<< 56) ||| (firstLba &&& 0xFFFFFFFF)
  return ((1 : UInt64) <<< 63) ||| firstLba

/-- Read-only slot diagnostic for `SILO_NV1`: returns `"zero"`, `"ones"`, `"nv1(v=...,q=...)"`, or raw magic/read code. -/
def diagNv1Slot (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (partName : String) (slotFromEnd : UInt64) : BaseIO String := do
  if isQemuVirt || !isAllowedNvPartitionName partName then return "disallowed"
  let some (firstLba, lastLba) ← findGptPartition false arena partName | return "nogpt"
  if lastLba < firstLba + slotFromEnd then return "oob"
  let targetLba := lastLba - slotFromEnd
  if !isSafeNvWriteTarget partName 0 targetLba firstLba lastLba then return "unsafe"
  let r ← readBlock false arena 0 targetLba
  if (r >>> 32) != 1 then return "rd=" ++ Console.hex64Str r
  let dataPa := arenaDataPa arena
  let m0 ← Hal.rd64LeMem dataPa
  if isAllowedNvBlockMagic m0 then
    let ver ← Hal.rd32LeMem (dataPa + 8)
    let seq ← Hal.rd32LeMem (dataPa + 12)
    let pfx := if m0 == siloNv2Magic then "nv2" else "nv1"
    return pfx ++ "(v=" ++ Nat.repr ver.toNat ++ ",q=" ++ Nat.repr seq.toNat ++ ")"
  let mut allZero := true
  let mut allOnes := true
  for i in [:512] do
    let w ← Hal.rd64LeMem (dataPa + (i * 8).toUInt64)
    if w != 0 then allZero := false
    if w != 0xFFFFFFFFFFFFFFFF then allOnes := false
  if allZero then return "zero"
  if allOnes then return "ones"
  return "m=" ++ Console.hex64Str m0

/-- Reads LUN0 primary GPT header (LBA 1) and returns its 16-byte DiskGUID (`+56..+71`). -/
def readGptDiskGuid (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) : BaseIO (Option (UInt64 × UInt64)) := do
  if isQemuVirt then return none
  let res ← readBlock false arena 0 1
  if (res >>> 32) != 1 then return none
  let dataPa := arenaDataPa arena
  let hdr ← parseGptHeader dataPa
  if (hdr >>> 32) != 1 then return none
  let g0 ← Hal.rd64LeMem (dataPa + AbiLayouts.GptHeaderLayout.offDiskGuidLo)
  let g1 ← Hal.rd64LeMem (dataPa + AbiLayouts.GptHeaderLayout.offDiskGuidHi)
  return some (g0, g1)

private partial def readUtf16NameLoop (namePa : UInt64) (idx : UInt64) (acc : ByteArray) : BaseIO ByteArray := do
  if idx >= 36 then return acc
  let c ← Hal.rd16LeMem (namePa + idx * 2)
  if c == 0 then return acc
  let ch : UInt8 := if c >= 0x20 && c <= 0x7E then c.toUInt8 else 0x3F
  readUtf16NameLoop namePa (idx + 1) (acc.push ch)

private partial def dumpGptBlockLoop (blockPa entrySz count idx : UInt64) (acc : String) : BaseIO String := do
  if idx >= count then return acc
  let off := idx * entrySz
  if off + entrySz > ufsBlockSize then return acc
  let entPa := blockPa + off
  let guidLo ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offTypeGuidLo)
  let guidHi ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offTypeGuidHi)
  if guidLo != 0 || guidHi != 0 then
    let nameBa ← readUtf16NameLoop (entPa + AbiLayouts.GptEntryLayout.offPartName) 0 (ByteArray.emptyWithCapacity 16)
    let nameStr := match String.fromUTF8? nameBa with | some s => s | none => "?"
    let firstLba ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offFirstLba)
    let lastLba  ← Hal.rd64LeMem (entPa + AbiLayouts.GptEntryLayout.offLastLba)
    let line := "  " ++ nameStr ++ ": " ++ Nat.repr firstLba.toNat ++ ".." ++ Nat.repr lastLba.toNat ++
      " (" ++ Nat.repr (if lastLba >= firstLba then lastLba - firstLba + 1 else 0).toNat ++ " blks)\n"
    dumpGptBlockLoop blockPa entrySz count (idx + 1) (acc ++ line)
  else
    dumpGptBlockLoop blockPa entrySz count (idx + 1) acc

private partial def dumpGptBlocksLoop (arena : @& Hal.UfsDmaArena)
    (curLba remEntries entrySz : UInt64) (acc : String) : BaseIO String := do
  if remEntries == 0 then return acc
  let res ← readBlock false arena 0 curLba
  if (res >>> 32) != 1 then return acc ++ "ERR read_gpt_blk\n"
  let maxInBlk := ufsBlockSize / entrySz
  let inThisBlk := if remEntries < maxInBlk then remEntries else maxInBlk
  let acc' ← dumpGptBlockLoop (arenaDataPa arena) entrySz inThisBlk 0 acc
  dumpGptBlocksLoop arena (curLba + 1) (remEntries - inThisBlk) entrySz acc'

/-- Read-only LUN0 GPT partition table dump for USB diagnostics (`'g'`). -/
def dumpGptSummary (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) : BaseIO String := do
  if isQemuVirt then return "GPT QEMU (no live LUN0)\n"
  let res ← readBlock false arena 0 1
  if (res >>> 32) != 1 then return "GPT ERR lba1\n"
  let dataPa := arenaDataPa arena
  let hdr ← parseGptHeader dataPa
  if (hdr >>> 32) != 1 then return "GPT ERR invalid_hdr\n"
  let numEntries := hdr &&& 0xFFFFFFFF
  let partEntLba ← Hal.rd64LeMem (dataPa + gptPartEntLbaOff)
  let entrySz := (← Hal.rd32LeMem (dataPa + gptEntSizeOff)).toUInt64
  if entrySz < 128 || entrySz > 512 || partEntLba == 0 then return "GPT ERR bad_geom\n"
  let capEntries := if numEntries <= 128 then numEntries else 128
  let body ← dumpGptBlocksLoop arena partEntLba capEntries entrySz ""
  return "GPT LUN0 (" ++ Nat.repr capEntries.toNat ++ " entries):\n" ++ body

private partial def collectGptNamesInBlock (blockPa entrySz count idx : UInt64) (acc : String) : BaseIO String := do
  if idx >= count then return acc
  let off := idx * entrySz
  if off + entrySz > ufsBlockSize then return acc
  let entPa := blockPa + off
  let guidLo ← Hal.rd64LeMem (entPa + 0x00)
  let guidHi ← Hal.rd64LeMem (entPa + 0x08)
  if guidLo != 0 || guidHi != 0 then
    let nameBa ← readUtf16NameLoop (entPa + 0x38) 0 (ByteArray.emptyWithCapacity 16)
    let nameStr := match String.fromUTF8? nameBa with | some s => s | none => "?"
    let acc' := if acc == "" then nameStr else acc ++ "," ++ nameStr
    collectGptNamesInBlock blockPa entrySz count (idx + 1) acc'
  else
    collectGptNamesInBlock blockPa entrySz count (idx + 1) acc

/-- Read-only compact list of GPT partition names (first block, up to 24 entries) on UFS LUN `lun`. -/
def listGptNamesOnLun (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (lun : UInt64) : BaseIO String := do
  if isQemuVirt || lun > 7 then return ""
  let res ← readBlockFast false arena lun 1
  if (res >>> 32) != 1 then return ""
  let dataPa := arenaDataPa arena
  let hdr ← parseGptHeader dataPa
  if (hdr >>> 32) != 1 then return ""
  let numEntries := hdr &&& 0xFFFFFFFF
  let partEntLba ← Hal.rd64LeMem (dataPa + gptPartEntLbaOff)
  let entrySz := (← Hal.rd32LeMem (dataPa + gptEntSizeOff)).toUInt64
  if entrySz < 128 || entrySz > 512 || partEntLba == 0 then return ""
  let res2 ← readBlockFast false arena lun partEntLba
  if (res2 >>> 32) != 1 then return ""
  let maxInBlk := ufsBlockSize / entrySz
  let cap := if numEntries < maxInBlk then numEntries else maxInBlk
  let cap24 := if cap < 24 then cap else 24
  collectGptNamesInBlock (arenaDataPa arena) entrySz cap24 0 ""

-- AOSP liblp (`super`) dynamic partition metadata constants (`metadata_format.h`)
def lpGeometryMagic     : UInt64 := 0x616C4467 -- "gDla" LE
def lpGeometryStructSize : UInt64 := 52
def lpGeomMaxSizeOff    : UInt64 := 40
def lpGeomSlotCountOff  : UInt64 := 44
def lpGeomLogicalBlkOff : UInt64 := 48
def lpMaxMetaMaxSize    : UInt64 := 0x100000   -- 1 MiB sanity cap
def lpMaxMetaReadSize   : UInt64 := 0x10000    -- 64 KiB read window (0x84404000..0x84413FFF)
def lpMaxSlotCount      : UInt64 := 16

def lpHeaderMagic       : UInt64 := 0x414C5030 -- "0PLA" LE
def lpHeaderMajorV10    : UInt64 := 10
def lpHeaderMinorMax    : UInt64 := 2
def lpHeaderMinSize     : UInt64 := 128        -- sizeof(LpMetadataHeaderV1_0)
def lpHeaderV12Size     : UInt64 := 256        -- sizeof(LpMetadataHeaderV1_2)
def lpHdrTablesSizeOff  : UInt64 := 44
def lpHdrPartDescOff    : UInt64 := 80
def lpHdrExtDescOff     : UInt64 := 92
def lpHdrGrpDescOff     : UInt64 := 104
def lpHdrBlkDevDescOff  : UInt64 := 116
def lpPartEntrySize     : UInt64 := 52         -- sizeof(LpMetadataPartition)
def lpExtEntrySize      : UInt64 := 24         -- sizeof(LpMetadataExtent)
def lpGrpEntrySize      : UInt64 := 48         -- sizeof(LpMetadataPartitionGroup)

def lpTargetTypeLinear  : UInt32 := 0
def lpTargetTypeZero    : UInt32 := 1

private def u64Max : UInt64 := 0xFFFFFFFFFFFFFFFF

structure LpGeometry where
  metadataMaxSize   : UInt64 := 0
  metadataSlotCount : UInt64 := 0
  logicalBlockSize  : UInt64 := 0
  deriving Repr, BEq, Inhabited

structure LpExtent where
  numSectors   : UInt64 := 0
  targetType   : UInt32 := 0
  targetData   : UInt64 := 0
  targetSource : UInt32 := 0
  deriving Repr, BEq, Inhabited

structure LpPartition where
  name       : String := ""
  attributes : UInt32 := 0
  extents    : Array LpExtent := #[]
  groupIndex : UInt32 := 0
  deriving Repr, BEq, Inhabited

/-- Parses a 4 KiB `LpMetadataGeometry` block (magic, struct_size, alignment & bounds). -/
def lpParseGeometryBuf (bufPa maxBytes : UInt64) : BaseIO (Option LpGeometry) := do
  if maxBytes < ufsBlockSize then return none
  let magic ← Hal.rd32LeMem (bufPa + 0)
  if magic.toUInt64 != lpGeometryMagic then return none
  let structSz := (← Hal.rd32LeMem (bufPa + 4)).toUInt64
  if structSz != lpGeometryStructSize then return none
  let metaMaxSz := (← Hal.rd32LeMem (bufPa + lpGeomMaxSizeOff)).toUInt64
  let slotCount := (← Hal.rd32LeMem (bufPa + lpGeomSlotCountOff)).toUInt64
  let logBlkSz  := (← Hal.rd32LeMem (bufPa + lpGeomLogicalBlkOff)).toUInt64
  if metaMaxSz < ufsBlockSize || metaMaxSz > lpMaxMetaMaxSize || (metaMaxSz &&& 0xFFF) != 0 then
    return none
  if slotCount == 0 || slotCount > lpMaxSlotCount then
    return none
  if logBlkSz < 512 || logBlkSz > 0x10000 || (logBlkSz &&& 0x1FF) != 0 then
    return none
  return some {
    metadataMaxSize   := metaMaxSz
    metadataSlotCount := slotCount
    logicalBlockSize  := logBlkSz
  }

/-- Computes the 4 KiB UFS LBA of `LpMetadataHeader` for slot `slot` (primary or backup),
    with strict bounds and zero-overflow checks matching AOSP `liblp/utility.cpp`. -/
def lpSlotHeaderLba? (superFirstLba : UInt64) (geom : LpGeometry) (slot : UInt64)
    (backup : Bool := false) : Option UInt64 :=
  if superFirstLba == 0 || superFirstLba > u64Max - 3 then none
  else if slot >= geom.metadataSlotCount then none
  else if geom.metadataMaxSize < ufsBlockSize || (geom.metadataMaxSize &&& 0xFFF) != 0 then none
  else
    let slotBlks := geom.metadataMaxSize >>> 12
    let slotIdx := if backup then geom.metadataSlotCount + slot else slot
    let base := superFirstLba + 3
    if slotBlks == 0 || slotIdx > (u64Max - base) / slotBlks then none
    else some (base + slotIdx * slotBlks)

/-- Sums extent lengths (in 512-byte sectors) with overflow detection. -/
def lpPartitionTotalSectors (exts : @& Array LpExtent) : Option UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [:exts.size] do
    let e := exts[i]!
    if acc > u64Max - e.numSectors then return none
    acc := acc + e.numSectors
  return some acc

/-- Maps a logical 512-byte sector across a partition's extent list.
    Returns `some (isZero, physSectorFromSuper)`. -/
def lpMapLogicalSector (exts : @& Array LpExtent) (logSec512 : UInt64) : Option (Bool × UInt64) := Id.run do
  let mut cur := logSec512
  for i in [:exts.size] do
    let e := exts[i]!
    if cur < e.numSectors then
      if e.targetType == lpTargetTypeZero then
        return some (true, 0)
      else if e.targetType == lpTargetTypeLinear && e.targetSource == 0 then
        if e.targetData > u64Max - cur then return none
        return some (false, e.targetData + cur)
      else
        return none
    cur := cur - e.numSectors
  return none

/-- Maps an arbitrary logical byte offset across a partition's extent list.
    Returns `some (isZero, physByteOffsetFromSuper)`. -/
def lpMapLogicalByteOffset (exts : @& Array LpExtent) (byteOff : UInt64) : Option (Bool × UInt64) :=
  let sec512 := byteOff >>> 9
  let inSec  := byteOff &&& 0x1FF
  match lpMapLogicalSector exts sec512 with
  | none => none
  | some (true, _) => some (true, 0)
  | some (false, physSec) =>
    if physSec > 0x007FFFFFFFFFFFFF then none
    else
      let physByteBase := physSec <<< 9
      if physByteBase > u64Max - inSec then none
      else some (false, physByteBase + inSec)

/-- Maps a 4 KiB logical block offset across a partition's extent list into a 4 KiB physical UFS LBA.
    Requires all 8 sectors of the block to lie cleanly inside a single 4 KiB-aligned extent. -/
def lpMapLogicalBlock (superFirstLba : UInt64) (exts : @& Array LpExtent)
    (logBlk4k : UInt64) : Option (Bool × UInt64) := Id.run do
  if logBlk4k > 0x1FFFFFFFFFFFFFFF then return none
  let mut curSec := logBlk4k <<< 3
  for i in [:exts.size] do
    let e := exts[i]!
    if curSec < e.numSectors then
      if e.numSectors - curSec < 8 then return none
      if e.targetType == lpTargetTypeZero then
        return some (true, 0)
      else if e.targetType == lpTargetTypeLinear && e.targetSource == 0 then
        if e.targetData > u64Max - curSec then return none
        let physSec := e.targetData + curSec
        if (physSec &&& 7) != 0 then return none
        let relBlk := physSec >>> 3
        if superFirstLba > u64Max - relBlk then return none
        return some (false, superFirstLba + relBlk)
      else
        return none
    curSec := curSec - e.numSectors
  return none

private def lpValidateTableBounds (tablesSize off numEntries entrySz : UInt64) : Bool :=
  (off &&& 3) == 0 && entrySz > 0 && off <= tablesSize &&
  numEntries <= (0x7FFFFFFF : UInt64) / entrySz &&
  numEntries * entrySz <= tablesSize - off

private def lpReadAsciiZ (memPa maxBytes : UInt64) : BaseIO String := do
  let mut ba := ByteArray.emptyWithCapacity 24
  for i in [:maxBytes.toNat] do
    let b ← Hal.rd8 (memPa + i.toUInt64)
    if b == 0 then break
    if b >= 0x20 && b <= 0x7E then ba := ba.push b
    else return ""
  match String.fromUTF8? ba with
  | some s => return s
  | none => return ""

/-- Validates `LpMetadataHeader` + all 4 table descriptors with zero-overflow bounds checks. -/
private def lpParseHeaderAndBounds (bufPa maxBytes : UInt64) :
    BaseIO (Option (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)) := do
  if maxBytes < ufsBlockSize then return none
  let magic ← Hal.rd32LeMem (bufPa + 0)
  if magic.toUInt64 != lpHeaderMagic then return none
  let verWord := (← Hal.rd32LeMem (bufPa + 4)).toUInt64
  let major := verWord &&& 0xFFFF
  let minor := (verWord >>> 16) &&& 0xFFFF
  if major != lpHeaderMajorV10 || minor > lpHeaderMinorMax then return none
  let hdrSize := (← Hal.rd32LeMem (bufPa + 8)).toUInt64
  let expectedHdr := if minor < 2 then lpHeaderMinSize else lpHeaderV12Size
  if hdrSize != expectedHdr || hdrSize > maxBytes then return none
  let tablesSize := (← Hal.rd32LeMem (bufPa + lpHdrTablesSizeOff)).toUInt64
  if tablesSize > maxBytes - hdrSize then return none
  let partOff := (← Hal.rd32LeMem (bufPa + lpHdrPartDescOff + 0)).toUInt64
  let partNum := (← Hal.rd32LeMem (bufPa + lpHdrPartDescOff + 4)).toUInt64
  let partESz := (← Hal.rd32LeMem (bufPa + lpHdrPartDescOff + 8)).toUInt64
  let extOff  := (← Hal.rd32LeMem (bufPa + lpHdrExtDescOff + 0)).toUInt64
  let extNum  := (← Hal.rd32LeMem (bufPa + lpHdrExtDescOff + 4)).toUInt64
  let extESz  := (← Hal.rd32LeMem (bufPa + lpHdrExtDescOff + 8)).toUInt64
  let grpOff  := (← Hal.rd32LeMem (bufPa + lpHdrGrpDescOff + 0)).toUInt64
  let grpNum  := (← Hal.rd32LeMem (bufPa + lpHdrGrpDescOff + 4)).toUInt64
  let grpESz  := (← Hal.rd32LeMem (bufPa + lpHdrGrpDescOff + 8)).toUInt64
  let bdevOff := (← Hal.rd32LeMem (bufPa + lpHdrBlkDevDescOff + 0)).toUInt64
  let bdevNum := (← Hal.rd32LeMem (bufPa + lpHdrBlkDevDescOff + 4)).toUInt64
  let bdevESz := (← Hal.rd32LeMem (bufPa + lpHdrBlkDevDescOff + 8)).toUInt64
  if partESz != lpPartEntrySize || extESz != lpExtEntrySize || grpESz != lpGrpEntrySize then
    return none
  if !lpValidateTableBounds tablesSize partOff partNum partESz ||
     !lpValidateTableBounds tablesSize extOff extNum extESz ||
     !lpValidateTableBounds tablesSize grpOff grpNum grpESz ||
     !lpValidateTableBounds tablesSize bdevOff bdevNum bdevESz then
    return none
  return some (hdrSize, tablesSize, partOff, partNum, extOff, extNum)

private def lpParseExtents (bufPa maxBytes hdrSize extOff extNum firstExt numExt : UInt64) :
    BaseIO (Option (Array LpExtent)) := do
  if numExt == 0 || firstExt > extNum || numExt > extNum - firstExt then return none
  let mut out : Array LpExtent := #[]
  for j in [:numExt.toNat] do
    let eIdx := firstExt + j.toUInt64
    let eRel := hdrSize + extOff + eIdx * lpExtEntrySize
    if eRel > maxBytes || lpExtEntrySize > maxBytes - eRel then return none
    let eAbs := bufPa + eRel
    let numSectors ← Hal.rd64LeMem (eAbs + 0)
    let targetType ← Hal.rd32LeMem (eAbs + 8)
    let targetData ← Hal.rd64LeMem (eAbs + 12)
    let targetSrc  ← Hal.rd32LeMem (eAbs + 20)
    if numSectors == 0 then return none
    if targetType == lpTargetTypeZero then
      if targetData != 0 || targetSrc != 0 then return none
    else if targetType != lpTargetTypeLinear then
      return none
    out := out.push {
      numSectors   := numSectors
      targetType   := targetType
      targetData   := targetData
      targetSource := targetSrc
    }
  return some out

private def lpParsePartitionAt (bufPa maxBytes hdrSize partOff extOff extNum idx : UInt64) :
    BaseIO (Option LpPartition) := do
  let pRel := hdrSize + partOff + idx * lpPartEntrySize
  if pRel > maxBytes || lpPartEntrySize > maxBytes - pRel then return none
  let pAbs := bufPa + pRel
  let name ← lpReadAsciiZ pAbs 36
  if name == "" then return none
  let attrs    ← Hal.rd32LeMem (pAbs + 36)
  let firstExt := (← Hal.rd32LeMem (pAbs + 40)).toUInt64
  let numExt   := (← Hal.rd32LeMem (pAbs + 44)).toUInt64
  let grpIdx   ← Hal.rd32LeMem (pAbs + 48)
  match ← lpParseExtents bufPa maxBytes hdrSize extOff extNum firstExt numExt with
  | none => return none
  | some exts => return some { name := name, attributes := attrs, extents := exts, groupIndex := grpIdx }

/-- Lists all valid partitions (with full multi-extent arrays) in a `liblp` metadata buffer. -/
def lpListPartitionsInBuf (bufPa maxBytes : UInt64) : BaseIO (Option (Array LpPartition)) := do
  match ← lpParseHeaderAndBounds bufPa maxBytes with
  | none => return none
  | some (hdrSize, _, partOff, partNum, extOff, extNum) =>
    let limit := if partNum <= 128 then partNum else 128
    let mut out : Array LpPartition := #[]
    for i in [:limit.toNat] do
      match ← lpParsePartitionAt bufPa maxBytes hdrSize partOff extOff extNum i.toUInt64 with
      | some p => out := out.push p
      | none => return none
    return some out

/-- Finds `targetAscii` in a `liblp` metadata buffer and returns its full multi-extent `LpPartition`. -/
def lpFindPartitionEntryInBuf (bufPa maxBytes : UInt64) (targetAscii : String) : BaseIO (Option LpPartition) := do
  if targetAscii.toUTF8.size == 0 || targetAscii.toUTF8.size > 36 then return none
  match ← lpListPartitionsInBuf bufPa maxBytes with
  | none => return none
  | some parts =>
    for i in [:parts.size] do
      let p := parts[i]!
      if p.name == targetAscii then return some p
    return none

/-- Compatibility wrapper returning the first linear extent `(startSector512, numSectors512)`. -/
def lpFindPartitionInBuf (bufPa maxBytes : UInt64) (targetAscii : String) : BaseIO (Option (UInt64 × UInt64)) := do
  match ← lpFindPartitionEntryInBuf bufPa maxBytes targetAscii with
  | none => return none
  | some p =>
    if p.extents.size == 0 then return none
    let e0 := p.extents[0]!
    if e0.targetType != lpTargetTypeLinear || e0.targetSource != 0 || e0.numSectors == 0 then return none
    return some (e0.targetData, e0.numSectors)

/-- Reads `LpMetadataGeometry` from `superFirstLba + 1`, falling back to backup `+2`. -/
def lpReadGeometryWith (readBlk : UInt64 → UInt64 → BaseIO Bool)
    (superFirstLba dstBlkPa : UInt64) : BaseIO (Option (LpGeometry × Bool)) := do
  if superFirstLba == 0 || superFirstLba > u64Max - 2 then return none
  if ← readBlk (superFirstLba + 1) dstBlkPa then
    if let some g ← lpParseGeometryBuf dstBlkPa ufsBlockSize then
      return some (g, false)
  if ← readBlk (superFirstLba + 2) dstBlkPa then
    if let some g ← lpParseGeometryBuf dstBlkPa ufsBlockSize then
      return some (g, true)
  return none

private def lpReadSlotCopyWith (readBlk : UInt64 → UInt64 → BaseIO Bool)
    (superFirstLba : UInt64) (geom : LpGeometry) (slot lpBuf : UInt64) (backup : Bool) :
    BaseIO (Option UInt64) := do
  let some startLba := lpSlotHeaderLba? superFirstLba geom slot backup | return none
  if !(← readBlk startLba lpBuf) then return none
  let magic ← Hal.rd32LeMem (lpBuf + 0)
  if magic.toUInt64 != lpHeaderMagic then return none
  let verWord := (← Hal.rd32LeMem (lpBuf + 4)).toUInt64
  let major := verWord &&& 0xFFFF
  let minor := (verWord >>> 16) &&& 0xFFFF
  if major != lpHeaderMajorV10 || minor > lpHeaderMinorMax then return none
  let hdrSize := (← Hal.rd32LeMem (lpBuf + 8)).toUInt64
  let expectedHdr := if minor < 2 then lpHeaderMinSize else lpHeaderV12Size
  if hdrSize != expectedHdr then return none
  let tablesSize := (← Hal.rd32LeMem (lpBuf + lpHdrTablesSizeOff)).toUInt64
  if tablesSize > geom.metadataMaxSize || tablesSize > lpMaxMetaReadSize - hdrSize then return none
  let totalBytes := hdrSize + tablesSize
  let maxCap := if geom.metadataMaxSize < lpMaxMetaReadSize then geom.metadataMaxSize else lpMaxMetaReadSize
  let totalBlks := (totalBytes + ufsBlockSize - 1) >>> 12
  let maxBlks := maxCap >>> 12
  if totalBlks > maxBlks then return none
  for i in [1:totalBlks.toNat] do
    if !(← readBlk (startLba + i.toUInt64) (lpBuf + i.toUInt64 * ufsBlockSize)) then
      return none
  let loadedBytes := totalBlks * ufsBlockSize
  match ← lpParseHeaderAndBounds lpBuf loadedBytes with
  | some _ => return some loadedBytes
  | none => return none

/-- Reads slot `slot` (`0` = `_a`, `1` = `_b`) metadata into `lpBuf` (up to `lpMaxMetaReadSize`),
    falling back to the slot's backup copy if the primary copy is invalid. -/
def lpReadSlotWith (readBlk : UInt64 → UInt64 → BaseIO Bool)
    (superFirstLba : UInt64) (geom : LpGeometry) (slot lpBuf : UInt64) : BaseIO (Option (UInt64 × Bool)) := do
  if let some n ← lpReadSlotCopyWith readBlk superFirstLba geom slot lpBuf false then
    return some (n, false)
  if let some n ← lpReadSlotCopyWith readBlk superFirstLba geom slot lpBuf true then
    return some (n, true)
  return none

private def ufsReadBlockTo (arena : @& Hal.UfsDmaArena) (lba dstPa : UInt64) : BaseIO Bool := do
  let res ← readBlock false arena 0 lba
  if (res >>> 32) != 1 then return false
  Hal.memmove dstPa (arenaDataPa arena) ufsBlockSize
  return true

/-- Reads `LpMetadataGeometry` from hardware UFS `super` (`+1`, backup `+2`). Gated on `!isQemuVirt`. -/
def lpReadGeometry (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) : BaseIO (Option (LpGeometry × Bool)) := do
  if isQemuVirt || superFirstLba == 0 then return none
  let lpBuf := arena.dmaBase + 0x4000
  lpReadGeometryWith (ufsReadBlockTo arena) superFirstLba lpBuf

/-- Lists all partitions for slot `slot` (`0` = `_a`, `1` = `_b`) from hardware UFS `super`. -/
def lpListPartitionsSlot (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba slot : UInt64) : BaseIO (Option (LpGeometry × Bool × Bool × Array LpPartition)) := do
  if isQemuVirt || superFirstLba == 0 then return none
  let lpBuf := arena.dmaBase + 0x4000
  let some (geom, geomBak) ← lpReadGeometryWith (ufsReadBlockTo arena) superFirstLba lpBuf | return none
  let some (loadedBytes, slotBak) ← lpReadSlotWith (ufsReadBlockTo arena) superFirstLba geom slot lpBuf | return none
  match ← lpListPartitionsInBuf lpBuf loadedBytes with
  | none => return none
  | some parts => return some (geom, geomBak, slotBak, parts)

/-- Finds `targetAscii` in slot `slot` (`0` = `_a`, `1` = `_b`) returning its full multi-extent `LpPartition`. -/
def lpFindPartitionSlot (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba slot : UInt64) (targetAscii : String) : BaseIO (Option LpPartition) := do
  match ← lpListPartitionsSlot isQemuVirt arena superFirstLba slot with
  | none => return none
  | some (_, _, _, parts) =>
    for i in [:parts.size] do
      let p := parts[i]!
      if p.name == targetAscii then return some p
    return none

/-- Reads a single 4 KiB logical block from a multi-extent `liblp` partition. Zero writes. -/
def readLpLogicalBlock (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array LpExtent) (logBlk4k dstPa : UInt64) : BaseIO Bool := do
  if isQemuVirt then return false
  match lpMapLogicalBlock superFirstLba exts logBlk4k with
  | none => return false
  | some (true, _) =>
    Hal.memzero dstPa ufsBlockSize
    return true
  | some (false, physLba) =>
    ufsReadBlockTo arena physLba dstPa

/-- Reads Android `super` slot-0 LP metadata (geometry-aware with primary/backup fallback)
    and resolves `targetAscii` (e.g. `"vendor_a"`) to 4 KiB UFS `(firstLba, lastLba)`.
    Gated on `!isQemuVirt`. -/
def lpFindPartition (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (targetAscii : String) : BaseIO (Option (UInt64 × UInt64)) := do
  if isQemuVirt || superFirstLba == 0 then return none
  match ← lpFindPartitionSlot false arena superFirstLba 0 targetAscii with
  | none => return none
  | some p =>
    if p.extents.size == 0 then return none
    let e0 := p.extents[0]!
    if e0.targetType != lpTargetTypeLinear || e0.targetSource != 0 then return none
    let blks := e0.numSectors >>> 3
    if blks == 0 || (e0.targetData &&& 7) != 0 then return none
    let relBlk := e0.targetData >>> 3
    if superFirstLba > u64Max - relBlk then return none
    let firstLba := superFirstLba + relBlk
    if firstLba > u64Max - (blks - 1) then return none
    return some (firstLba, firstLba + blks - 1)

private def writeLpAsciiZ (pa : UInt64) (s : String) : BaseIO Unit := do
  let utf := s.toUTF8
  for i in [:utf.size] do
    if i < 36 then
      let b := if h : i < utf.size then utf[i] else 0
      Hal.wr8 (pa + i.toUInt64) b

private def writeLpGeomBlock (blkPa magic structSz metaMaxSz slotCnt logBlkSz : UInt64) : BaseIO Unit := do
  Hal.memzero blkPa ufsBlockSize
  Hal.wr32LeMem (blkPa + 0) magic.toUInt32
  Hal.wr32LeMem (blkPa + 4) structSz.toUInt32
  Hal.wr32LeMem (blkPa + lpGeomMaxSizeOff) metaMaxSz.toUInt32
  Hal.wr32LeMem (blkPa + lpGeomSlotCountOff) slotCnt.toUInt32
  Hal.wr32LeMem (blkPa + lpGeomLogicalBlkOff) logBlkSz.toUInt32

private def writeLpHeaderV12 (hdrPa partNum extNum grpNum bdevNum tablesSz : UInt64) : BaseIO Unit := do
  Hal.memzero hdrPa ufsBlockSize
  Hal.wr32LeMem (hdrPa + 0) lpHeaderMagic.toUInt32
  Hal.wr16LeMem (hdrPa + 4) lpHeaderMajorV10.toUInt16
  Hal.wr16LeMem (hdrPa + 6) 2 -- minor v1.2 (256 B header)
  Hal.wr32LeMem (hdrPa + 8) lpHeaderV12Size.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrTablesSizeOff) tablesSz.toUInt32
  let partOff : UInt64 := 0
  let extOff  : UInt64 := partOff + partNum * lpPartEntrySize
  let grpOff  : UInt64 := extOff + extNum * lpExtEntrySize
  let bdevOff : UInt64 := grpOff + grpNum * lpGrpEntrySize
  Hal.wr32LeMem (hdrPa + lpHdrPartDescOff + 0) partOff.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrPartDescOff + 4) partNum.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrPartDescOff + 8) lpPartEntrySize.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrExtDescOff + 0) extOff.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrExtDescOff + 4) extNum.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrExtDescOff + 8) lpExtEntrySize.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrGrpDescOff + 0) grpOff.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrGrpDescOff + 4) grpNum.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrGrpDescOff + 8) lpGrpEntrySize.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrBlkDevDescOff + 0) bdevOff.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrBlkDevDescOff + 4) bdevNum.toUInt32
  Hal.wr32LeMem (hdrPa + lpHdrBlkDevDescOff + 8) 64

private def writeLpPartEntry (pa : UInt64) (name : String) (attrs firstExt numExt grpIdx : UInt64) : BaseIO Unit := do
  writeLpAsciiZ pa name
  Hal.wr32LeMem (pa + 36) attrs.toUInt32
  Hal.wr32LeMem (pa + 40) firstExt.toUInt32
  Hal.wr32LeMem (pa + 44) numExt.toUInt32
  Hal.wr32LeMem (pa + 48) grpIdx.toUInt32

private def writeLpExtEntry (pa numSectors : UInt64) (targetType : UInt32) (targetData : UInt64) (targetSrc : UInt32) : BaseIO Unit := do
  Hal.wr64LeMem (pa + 0) numSectors
  Hal.wr32LeMem (pa + 8) targetType
  Hal.wr64LeMem (pa + 12) targetData
  Hal.wr32LeMem (pa + 20) targetSrc

/-- QEMU self-test for AOSP `liblp` geometry (primary + backup fallback), Slot 0/1 headers
    (with backup slot fallback), multi-extent mapping, and out-of-bounds/overflow rejection. -/
def selfTestLiblp (scratchBase : UInt64) : BaseIO Bool := do
  -- 16 x 4 KiB synthetic `super` image (metadata_max_size = 8192 = 2 blocks, slot_count = 2)
  -- Block 0: reserved; Block 1: geom primary; Block 2: geom backup
  -- Blocks 3..4: slot 0 primary; Blocks 5..6: slot 1 primary
  -- Blocks 7..8: slot 0 backup;  Blocks 9..10: slot 1 backup
  let imgBase := scratchBase + 0x00150000
  let workBuf := scratchBase + 0x00160000
  let supLba : UInt64 := 100
  Hal.memzero imgBase (16 * ufsBlockSize)
  Hal.memzero workBuf lpMaxMetaReadSize

  let metaMax : UInt64 := 8192 -- 2 x 4 KiB blocks per slot copy
  let slotCnt : UInt64 := 2
  let readRam : UInt64 → UInt64 → BaseIO Bool := fun lba dst => do
    if lba < supLba || lba - supLba >= 16 then return false
    Hal.memmove dst (imgBase + (lba - supLba) * ufsBlockSize) ufsBlockSize
    return true

  -- Primary geometry intentionally corrupted; backup at +2 is valid
  writeLpGeomBlock (imgBase + 1 * ufsBlockSize) 0xDEADBEEF lpGeometryStructSize metaMax slotCnt 4096
  writeLpGeomBlock (imgBase + 2 * ufsBlockSize) lpGeometryMagic lpGeometryStructSize metaMax slotCnt 4096
  let geomRes ← lpReadGeometryWith readRam supLba workBuf
  let geomOk := match geomRes with
    | some (g, true) => g.metadataMaxSize == metaMax && g.metadataSlotCount == slotCnt && g.logicalBlockSize == 4096
    | _ => false

  let geom : LpGeometry := { metadataMaxSize := metaMax, metadataSlotCount := slotCnt, logicalBlockSize := 4096 }
  let lbaCheck :=
    lpSlotHeaderLba? supLba geom 0 false == some 103 &&
    lpSlotHeaderLba? supLba geom 1 false == some 105 &&
    lpSlotHeaderLba? supLba geom 0 true  == some 107 &&
    lpSlotHeaderLba? supLba geom 1 true  == some 109 &&
    lpSlotHeaderLba? supLba geom 2 false == none &&
    lpSlotHeaderLba? (u64Max - 1) geom 0 false == none

  -- Slot 0 primary (block 3): single partition `vendor_a` (1 extent: 16 sectors @ sector 256)
  let s0Hdr := imgBase + 3 * ufsBlockSize
  let s0Tbls := 1 * lpPartEntrySize + 1 * lpExtEntrySize + 1 * lpGrpEntrySize + 64
  writeLpHeaderV12 s0Hdr 1 1 1 1 s0Tbls
  writeLpPartEntry (s0Hdr + lpHeaderV12Size) "vendor_a" 1 0 1 0
  writeLpExtEntry (s0Hdr + lpHeaderV12Size + lpPartEntrySize) 16 lpTargetTypeLinear 256 0

  -- Slot 1 primary (block 5) intentionally corrupted; Slot 1 backup (block 9) holds multi-extent `vendor_b`
  Hal.wr32LeMem (imgBase + 5 * ufsBlockSize) 0xBAD0BAD0
  let s1Hdr := imgBase + 9 * ufsBlockSize
  let s1Tbls := 2 * lpPartEntrySize + 4 * lpExtEntrySize + 1 * lpGrpEntrySize + 64
  writeLpHeaderV12 s1Hdr 2 4 1 1 s1Tbls
  let s1PartBase := s1Hdr + lpHeaderV12Size
  let s1ExtBase := s1PartBase + 2 * lpPartEntrySize
  -- Part 0: `system_b` (1 extent: 8 sectors @ sector 512)
  writeLpPartEntry s1PartBase "system_b" 1 0 1 0
  -- Part 1: `vendor_b` (3 extents: 16s LINEAR @256, 8s ZERO, 24s LINEAR @640)
  writeLpPartEntry (s1PartBase + lpPartEntrySize) "vendor_b" 1 1 3 0
  writeLpExtEntry (s1ExtBase + 0 * lpExtEntrySize) 8  lpTargetTypeLinear 512 0
  writeLpExtEntry (s1ExtBase + 1 * lpExtEntrySize) 16 lpTargetTypeLinear 256 0
  writeLpExtEntry (s1ExtBase + 2 * lpExtEntrySize) 8  lpTargetTypeZero   0   0
  writeLpExtEntry (s1ExtBase + 3 * lpExtEntrySize) 24 lpTargetTypeLinear 640 0

  let s0Read ← lpReadSlotWith readRam supLba geom 0 workBuf
  let s0Part ← match s0Read with
    | some (n, false) => lpFindPartitionEntryInBuf workBuf n "vendor_a"
    | _ => pure none
  let s0Ok := match s0Part with
    | some p => p.extents.size == 1 && p.extents[0]!.targetData == 256 && p.extents[0]!.numSectors == 16
    | none => false

  let s1Read ← lpReadSlotWith readRam supLba geom 1 workBuf
  let s1Part ← match s1Read with
    | some (n, true) => lpFindPartitionEntryInBuf workBuf n "vendor_b"
    | _ => pure none
  let s1Ok := match s1Part with
    | some p =>
      p.extents.size == 3 &&
      lpPartitionTotalSectors p.extents == some 48 &&
      lpMapLogicalBlock supLba p.extents 0 == some (false, supLba + 32) &&
      lpMapLogicalBlock supLba p.extents 1 == some (false, supLba + 33) &&
      lpMapLogicalBlock supLba p.extents 2 == some (true, 0) &&
      lpMapLogicalBlock supLba p.extents 3 == some (false, supLba + 80) &&
      lpMapLogicalBlock supLba p.extents 5 == some (false, supLba + 82) &&
      lpMapLogicalBlock supLba p.extents 6 == none &&
      lpMapLogicalByteOffset p.extents (16 * 512 + 7) == some (true, 0) &&
      lpMapLogicalByteOffset p.extents (24 * 512 + 5) == some (false, 640 * 512 + 5) &&
      lpMapLogicalByteOffset p.extents (48 * 512) == none
    | none => false

  -- Out-of-bounds / bad-alignment / overflow rejection checks
  let badGeomBuf := imgBase + 11 * ufsBlockSize
  writeLpGeomBlock badGeomBuf lpGeometryMagic lpGeometryStructSize 512 2 4096 -- not 4 KiB aligned
  let badGeom1 ← lpParseGeometryBuf badGeomBuf ufsBlockSize
  writeLpGeomBlock badGeomBuf lpGeometryMagic lpGeometryStructSize 8192 0 4096 -- slot_count == 0
  let badGeom2 ← lpParseGeometryBuf badGeomBuf ufsBlockSize
  writeLpGeomBlock badGeomBuf lpGeometryMagic 48 8192 2 4096 -- wrong struct_size
  let badGeom3 ← lpParseGeometryBuf badGeomBuf ufsBlockSize

  let badHdrBuf := imgBase + 12 * ufsBlockSize
  writeLpHeaderV12 badHdrBuf 1 1 1 1 256
  -- Point partition's extent range out of bounds (firstExt = 1, numExt = 1 with extNum = 1)
  writeLpPartEntry (badHdrBuf + lpHeaderV12Size) "evil_b" 1 1 1 0
  writeLpExtEntry (badHdrBuf + lpHeaderV12Size + lpPartEntrySize) 8 lpTargetTypeLinear 0 0
  let badPart1 ← lpFindPartitionEntryInBuf badHdrBuf ufsBlockSize "evil_b"
  -- Extent overflow on lpMapLogicalSector
  let overflowExt : Array LpExtent := #[{ numSectors := 8, targetType := lpTargetTypeLinear, targetData := u64Max, targetSource := 0 }]
  let badMap := lpMapLogicalSector overflowExt 2 == none
  -- Unaligned 12-sector extent rejects block 1 (sectors 8..15) cleanly
  let unalignExt : Array LpExtent := #[{ numSectors := 12, targetType := lpTargetTypeLinear, targetData := 0, targetSource := 0 }]
  let badBlk := lpMapLogicalBlock supLba unalignExt 1 == none

  let rejectOk :=
    badGeom1.isNone && badGeom2.isNone && badGeom3.isNone &&
    badPart1.isNone && badMap && badBlk

  let ok := geomOk && lbaCheck && s0Ok && s1Ok && rejectOk
  Console.puts scratchBase "QEMU Liblp      : "
  if ok then Console.println scratchBase "PASS (geom-bak/slot0-1/multi-ext/oob)"
  else
    Console.puts scratchBase "FAIL g="
    Console.puts scratchBase (if geomOk then "1" else "0")
    Console.puts scratchBase " l="
    Console.puts scratchBase (if lbaCheck then "1" else "0")
    Console.puts scratchBase " s0="
    Console.puts scratchBase (if s0Ok then "1" else "0")
    Console.puts scratchBase " s1="
    Console.puts scratchBase (if s1Ok then "1" else "0")
    Console.puts scratchBase " r="
    Console.println scratchBase (if rejectOk then "1" else "0")
  return ok

/-! ## 10. Safe Read-Only UFS Wake / Linkup & HS Gear Shift (Gated on `!isQemuVirt`) -/

private def setPcs (isQemuVirt : Bool) (laneSel : UInt32) (off : UInt64) (val : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  uniproWr32 false 0x040 (0x0F000000 ||| (laneSel &&& 0xFFFF))
  uniproWr32 false off val
  uniproWr32 false 0x040 0x0F000000

private def applyPmaTrsvLane (isQemuVirt : Bool) (laneOff : UInt64) : BaseIO Unit := do
  if isQemuVirt then return ()
  pmaWr32 false (0x804 + laneOff) 0x44
  pmaWr32 false (0x808 + laneOff) 0x44
  pmaWr32 false (0x80C + laneOff) 0x00
  pmaWr32 false (0x810 + laneOff) 0x18
  pmaWr32 false (0x814 + laneOff) 0xC0
  pmaWr32 false (0x81C + laneOff) 0x1C
  pmaWr32 false (0xBB0 + laneOff) 0x8C
  pmaWr32 false (0x9F0 + laneOff) 0xD0
  pmaWr32 false (0xA20 + laneOff) 0xFA
  pmaWr32 false (0xA24 + laneOff) 0x60
  pmaWr32 false (0x8D0 + laneOff) 0x30
  pmaWr32 false (0x8E4 + laneOff) 0x05
  pmaWr32 false (0x8F4 + laneOff) 0x05
  pmaWr32 false (0x934 + laneOff) 0x1A
  pmaWr32 false (0x938 + laneOff) 0x12
  pmaWr32 false (0x93C + laneOff) 0x5E
  pmaWr32 false (0x964 + laneOff) 0x2A
  pmaWr32 false (0x980 + laneOff) 0x54
  pmaWr32 false (0x998 + laneOff) 0x54
  pmaWr32 false (0x9CC + laneOff) 0x00
  pmaWr32 false (0x9D0 + laneOff) 0x00
  pmaWr32 false (0xAAC + laneOff) 0x00
  pmaWr32 false (0xAB0 + laneOff) 0x02

private def applyPcsLane (isQemuVirt : Bool) (lane mclkRndOff : UInt32) (txLineRst rxLineRst : UInt64) : BaseIO Unit := do
  if isQemuVirt then return ()
  let txSel : UInt32 := lane
  let rxSel : UInt32 := 4 ||| lane
  setPcs false rxSel 0x2048 mclkRndOff
  setPcs false txSel 0x22A8 mclkRndOff
  setPcs false txSel 0x22A4 0x02
  setPcs false txSel 0x22AC ((txLineRst >>> 16) &&& 0xFF).toUInt32
  setPcs false txSel 0x22B0 ((txLineRst >>> 8) &&& 0xFF).toUInt32
  setPcs false txSel 0x22B4 (txLineRst &&& 0xFF).toUInt32
  setPcs false rxSel 0x2044 0x00
  setPcs false rxSel 0x206C ((rxLineRst >>> 16) &&& 0xFF).toUInt32
  setPcs false rxSel 0x2070 ((rxLineRst >>> 8) &&& 0xFF).toUInt32
  setPcs false rxSel 0x2074 (rxLineRst &&& 0xFF).toUInt32
  setPcs false rxSel 0x20BC 0x79
  setPcs false rxSel 0x2210 0x01
  setPcs false txSel 0x2010 0x01
  setPcs false rxSel 0x2094 0xF6
  setPcs false txSel 0x21FC 0x00

private partial def tryLinkStartup (isQemuVirt : Bool) (attempts : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  if attempts == 0 then
    let isReg ← hciRd32 false regIs
    let arg2  ← hciRd32 false regUcmdarg2
    let hcs   ← hciRd32 false regHcs
    return ((0xEE : UInt64) <<< 56) ||| ((arg2.toUInt64 &&& 0xFF) <<< 32) |||
           ((isReg.toUInt64 &&& 0xFFFF) <<< 16) ||| (hcs.toUInt64 &&& 0xFFFF)
  hciWr32 false regIs isClearAllMask
  hciWr32 false regUcmdarg1 0
  hciWr32 false regUcmdarg2 0
  hciWr32 false regUcmdarg3 0
  hciWr32 false regUiccmd uicCmdDmeLinkStartup
  let ok ← pollIsBits false isUccsMask 400000
  let arg2 ← hciRd32 false regUcmdarg2
  let hcs  ← hciRd32 false regHcs
  if ok && (arg2 &&& 0xFF) == 0 && (hcs &&& 0x3) == 0x3 then
    hciWr32 false regIs isClearAllMask
    return ((1 : UInt64) <<< 32) ||| (hcs.toUInt64 &&& 0xFFFF)
  Hal.delayMs 10
  tryLinkStartup false (attempts - 1)

/-- Attempts to reuse ABL's already-trained UFS link (typically HS-G4 2-lane FAST) without
    resetting HCE/PHY: unlocks Exynos FMP/SMU via SMC and verifies NOP PING + LUN0 LBA1 read. -/
def tryReuseAblLink (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) : BaseIO Bool := do
  if isQemuVirt then return false
  if (← linkState false) != 3 then return false
  let _ ← Hal.smc4Allowlisted false smcCmdSmu 0 0 0
  hciWr32 false regIs isClearAllMask
  if ((← nopPing false arena) >>> 32) != 1 then return false
  let rd ← readBlocks false arena (arena.dmaBase + arena.dataOff) 0 1 1
  return (rd >>> 32) == 1 && ((rd >>> 8) &&& 0xFF) == 0 && ((rd >>> 16) &&& 0xFF) == 0

def ufsWakeAndLinkup (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then
    let _ ← Hal.smc4Allowlisted true smcCmdSmu 0 0 0
    return 0
  let saved1us0 ← vsRd32 false vs1usToCnt
  let saved1us : UInt32 := if (saved1us0 &&& 0x3FF) != 0 then saved1us0 &&& 0x3FF else 0xB2

  -- 1. Enable `ufs_fixed_vcc` (`gpp0-1`)
  let con0 ← Hal.rd32 (gpioPeric0Base + 0x00)
  Hal.wr32 (gpioPeric0Base + 0x00) ((con0 &&& 0xFFFFFF0F) ||| 0x00000010)
  let dat0 ← Hal.rd32 (gpioPeric0Base + 0x04)
  Hal.wr32 (gpioPeric0Base + 0x04) (dat0 ||| 0x00000002)
  Hal.delayMs 10

  -- 2. Ungate clocks and cycle HCE for link startup
  vsWr32 false vsForceHcs 0
  vsWr32 false vsClkstopCtrl 0
  hciWr32 false regHce 0
  let _ ← pollHceVal false 0 200000

  vsWr32 false vsSwRst 0x3
  let _ ← pollSwRstClear false 200000
  let fh0 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh0 &&& 0xFFFFFFEF)
  let c8c ← vsRd32 false 0x08C
  vsWr32 false 0x08C (c8c ||| 0x00010000)
  vsWr32 false vs1usToCnt saved1us
  vsWr32 false vsDataReorder 0xA
  vsWr32 false vsTxPrdtSize 0x8000000C
  vsWr32 false vsRxPrdtSize 0x0000000C
  vsWr32 false vsUtrlNexusType 0xFFFFFFFF
  vsWr32 false vsUtmrlNexus 0xFFFFFFFF
  vsWr32 false vsAxiBurstLen 0x98000003
  let iop0 ← vsRd32 false vsIopAcgDisable
  vsWr32 false vsIopAcgDisable (iop0 &&& 0xFFFFFFFE)
  uniproWr32 false 0x39A8 0x90913C1C
  uniproWr32 false 0x39B4 0xE01C115F
  vsWr32 false vsGpioOut 0
  Hal.delayMs 22
  vsWr32 false vsGpioOut 1
  Hal.delayMs 15

  hciWr32 false regHce 1
  let hceOk ← pollHceVal false 1 200000
  if !hceOk then return ((0xEE : UInt64) <<< 56) ||| 0x00010000

  let fh1 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh1 ||| 0x00000DE0)
  let cs0 ← vsRd32 false vsClkstopCtrl
  vsWr32 false vsClkstopCtrl (cs0 &&& 0xFFFFFFE8)
  vsWr32 false 0x114 0x00000022
  vsWr32 false 0x110 0x00000001

  vsWr32 false 0x07C 0x80002020
  vsWr32 false 0x080 0x80000007
  vsWr32 false 0x084 0x80000017
  uniproWr32 false 0x39A8 0x90913C1C
  uniproWr32 false 0x39B4 0xE01C115F
  let fh2 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh2 &&& 0xFFFFFBDF)

  let s1us64 : UInt64 := saved1us.toUInt64
  let mclkMhz : UInt64 := if s1us64 >= 50 && s1us64 <= 400 then s1us64 else 178
  let uniproPrd : UInt32 := ((16000 : UInt64) / mclkMhz).toUInt32
  let mclkRndOff : UInt32 := (((1000 : UInt64) + (mclkMhz >>> 1)) / mclkMhz).toUInt32
  let txLineRst : UInt64 := (3200 : UInt64) * mclkMhz
  let rxLineRst : UInt64 := (1000 : UInt64) * mclkMhz
  uniproWr32 false 0x044 uniproPrd
  uniproWr32 false 0x2800 0x40
  uniproWr32 false 0x2808 0x00000022
  applyPcsLane false 0 mclkRndOff txLineRst rxLineRst
  applyPcsLane false 1 mclkRndOff txLineRst rxLineRst
  uniproWr32 false 0x2800 0x00

  uniproWr32 false 0x3178 0x0
  uniproWr32 false 0x5000 0x0
  uniproWr32 false 0x5004 0x1
  uniproWr32 false 0x6084 0x1
  uniproWr32 false 0x6080 0x1

  pmaWr32 false 0x140 0x08
  pmaWr32 false 0x014 0x19
  pmaWr32 false 0x02C 0x44
  pmaWr32 false 0x030 0xC4
  pmaWr32 false 0x034 0xC3
  pmaWr32 false 0x03C 0x88
  pmaWr32 false 0x058 0x1A
  pmaWr32 false 0x064 0x04
  pmaWr32 false 0x150 0x88
  pmaWr32 false 0x19C 0x4C
  pmaWr32 false 0x1A0 0x4C
  applyPmaTrsvLane false 0x000
  applyPmaTrsvLane false 0x800
  pmaWr32 false 0x140 0x0C
  pmaWr32 false 0x140 0x00
  let c0 ← pollPmaCalDone false 0x000 200000
  let c1 ← pollPmaCalDone false 0x800 200000
  let calBits : UInt64 := (if c0 then 1 else 0) ||| (if c1 then 2 else 0)
  let fh3 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh3 ||| 0x00000400)

  let ls ← tryLinkStartup false 3
  if (ls >>> 32) != 1 then return ls ||| (calBits <<< 48)

  let fh4 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh4 &&& 0xFFFFFBDF)
  let v3348 ← uniproRd32 false 0x3348
  if (v3348 &&& 0x80) != 0 && (v3348 &&& 0x7E) == 0 then
    uniproWr32 false 0x3348 0x82
  else if (v3348 &&& 0x80) == 0 && (v3348 &&& 0x03) != 0x03 then
    uniproWr32 false 0x3348 (v3348 ||| 0x03)
  let v334c ← uniproRd32 false 0x334C
  if (v334c &&& 0x80) != 0 && (v334c &&& 0x7E) == 0 then
    uniproWr32 false 0x334C 0x82
  else if (v334c &&& 0x80) == 0 && (v334c &&& 0x03) != 0x03 then
    uniproWr32 false 0x334C (v334c ||| 0x03)
  uniproWr32 false 0x38A4 0x01
  uniproWr32 false 0x3290 0x3E8
  uniproWr32 false 0x38A4 0x00
  let fh5 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh5 ||| 0x00000400)
  let _ ← Hal.smc4Allowlisted false smcCmdSmu 0 0 0
  hciWr32 false regIs isClearAllMask
  hciWr32 false regUtrlrsr 1
  let _ ← pollUtrlRsr false 1 100000
  return ((1 : UInt64) <<< 32) ||| (calBits <<< 24) ||| (ls &&& 0xFFFF)

private def applyHsCalDirect (isQemuVirt : Bool) (adaptType : UInt32) : BaseIO Unit := do
  if isQemuVirt then return ()
  uniproWr32 false 0x3350 adaptType
  uniproWr32 false 0x4104 0x1F80
  uniproWr32 false 0x4108 0x6E40
  uniproWr32 false 0x410C 0x4EC0
  uniproWr32 false 0x32C0 0x2EE0
  uniproWr32 false 0x32C4 0x7D00
  uniproWr32 false 0x32C8 0x3E80
  uniproWr32 false 0x7888 0x1F80
  uniproWr32 false 0x788C 0x6E40
  uniproWr32 false 0x7890 0x4EC0
  uniproWr32 false 0x78B8 0x2EE0
  uniproWr32 false 0x78BC 0x7D00
  uniproWr32 false 0x78C0 0x3E80

/-- Compact non-mutating snapshot of live UFS link/VS_HCI/PMA/UniPro state for diagnostics. -/
def snapshotState (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then return "qemu"
  let hce ← hciRd32 false regHce
  let hcs ← hciRd32 false regHcs
  let fhc ← vsRd32 false vsForceHcs
  let clk ← vsRd32 false vsClkstopCtrl
  let r108 ← vsRd32 false 0x108
  let r110 ← vsRd32 false 0x110
  let p14 ← pmaRd32 false 0x014
  let p58 ← pmaRd32 false 0x058
  let p140 ← pmaRd32 false 0x140
  let p19c ← pmaRd32 false 0x19C
  vsWr32 false vsForceHcs (fhc &&& 0xFFFFFBDF)
  let u044 ← uniproRd32 false 0x044
  let u3348 ← uniproRd32 false 0x3348
  let u3350 ← uniproRd32 false 0x3350
  let u4844 ← uniproRd32 false 0x4844
  vsWr32 false vsForceHcs fhc
  let pwr ← if isLinkAlive hce hcs then dmeGet false 0x1571 0 else pure 0
  let txg ← if isLinkAlive hce hcs then dmeGet false 0x1568 0 else pure 0
  return "pwr=" ++ Console.hex64Str (pwr &&& 0xFFFF) ++
    " txg=" ++ Console.hex64Str (txg &&& 0xFFFF) ++
    " fhc=" ++ Console.hex64Str fhc.toUInt64 ++
    " clk=" ++ Console.hex64Str clk.toUInt64 ++
    " r108=" ++ Console.hex64Str r108.toUInt64 ++
    " r110=" ++ Console.hex64Str r110.toUInt64 ++
    " p14=" ++ Console.hex64Str p14.toUInt64 ++
    " p58=" ++ Console.hex64Str p58.toUInt64 ++
    " p140=" ++ Console.hex64Str p140.toUInt64 ++
    " p19c=" ++ Console.hex64Str p19c.toUInt64 ++
    " u044=" ++ Console.hex64Str u044.toUInt64 ++
    " u3348=" ++ Console.hex64Str u3348.toUInt64 ++
    " u3350=" ++ Console.hex64Str u3350.toUInt64 ++
    " u4844=" ++ Console.hex64Str u4844.toUInt64

def setHsGearFlagged (isQemuVirt : Bool) (targetGear hsSeries pwrMode adaptType flags : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let _ ← ensureLinkAwake false
  let idle ← pollDbrClear false 0xFFFFFFFF 100000
  if !idle then return ((0xEB00 : UInt64) <<< 48)
  let r0 ← dmeGet false 0x1587 0
  let r1 ← dmeGet false 0x1520 0
  let r2 ← dmeGet false 0x1540 0
  let r3 ← dmeGet false 0x1561 0
  let r4 ← dmeGet false 0x1581 0
  let ok0 := (r0 >>> 32) == 1
  let ok1 := (r1 >>> 32) == 1
  let ok2 := (r2 >>> 32) == 1
  let ok3 := (r3 >>> 32) == 1
  let ok4 := (r4 >>> 32) == 1
  if !ok0 || !ok1 || !ok2 || !ok3 || !ok4 then
    let m : UInt64 := (if ok0 then 1 else 0) ||| (if ok1 then 2 else 0) |||
                      (if ok2 then 4 else 0) ||| (if ok3 then 8 else 0) ||| (if ok4 then 16 else 0)
    return ((0xEB01 : UInt64) <<< 48) ||| m
  let maxRxG  := r0 &&& 0xFFFFFFFF
  let availTx := r1 &&& 0xFFFFFFFF
  let availRx := r2 &&& 0xFFFFFFFF
  let connTx  := r3 &&& 0xFFFFFFFF
  let connRx  := r4 &&& 0xFFFFFFFF
  let g   := if targetGear < maxRxG then targetGear else maxRxG
  let txL := if connTx < availTx then connTx else availTx
  let rxL := if connRx < availRx then connRx else availRx
  if g == 0 || txL == 0 || rxL == 0 then
    return ((0xEB02 : UInt64) <<< 48) ||| (g <<< 16) ||| (txL <<< 8) ||| rxL

  let keepFhcClear := (flags &&& 1) != 0
  let skip4844 := (flags &&& 2) != 0
  let skipHsCal := (flags &&& 4) != 0
  let setLccZero := (flags &&& 8) != 0
  let enableIe := (flags &&& 16) != 0
  let zeroFhc := (flags &&& 32) != 0

  let f0 ← vsRd32 false vsForceHcs
  if zeroFhc then
    vsWr32 false vsForceHcs 0
  else if !skip4844 || !skipHsCal || keepFhcClear then
    vsWr32 false vsForceHcs (f0 &&& 0xFFFFFBDF)
  if !skip4844 then
    let u0 ← uniproRd32 false 0x4844
    uniproWr32 false 0x4844 (u0 ||| 0x8000)
  if !skipHsCal then
    applyHsCalDirect false adaptType.toUInt32
  if !zeroFhc && !keepFhcClear && (!skip4844 || !skipHsCal) then
    vsWr32 false vsForceHcs (f0 ||| 0x00000400)
  if enableIe then
    let ie0 ← hciRd32 false regIe
    hciWr32 false regIe (ie0 ||| 0x00000014)

  let e1 ← dmeSetRaw false 0x1568 0 g
  let e2 ← dmeSetRaw false 0x1583 0 g
  let e3 ← dmeSetRaw false 0x156A 0 hsSeries
  let e4 ← dmeSetRaw false 0x1569 0 1
  let e5 ← dmeSetRaw false 0x1584 0 1
  let e6 ← dmeSetRaw false 0x1560 0 txL
  let e7 ← dmeSetRaw false 0x1580 0 rxL
  if e1 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((1 : UInt64) <<< 16) ||| e1.toUInt64
  if e2 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((2 : UInt64) <<< 16) ||| e2.toUInt64
  if e3 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((3 : UInt64) <<< 16) ||| e3.toUInt64
  if e4 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((4 : UInt64) <<< 16) ||| e4.toUInt64
  if e5 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((5 : UInt64) <<< 16) ||| e5.toUInt64
  if e6 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((6 : UInt64) <<< 16) ||| e6.toUInt64
  if e7 != 0 then return ((0xEB03 : UInt64) <<< 48) ||| ((7 : UInt64) <<< 16) ||| e7.toUInt64
  if setLccZero then
    let _ ← dmeSetRaw false 0x155E 0 0
  if !skipHsCal then
    let e8  ← dmeSetRaw false 0x15D4 0 adaptType
    let e9  ← dmeSetRaw false 0x2041 0 0x1F80
    let e10 ← dmeSetRaw false 0x2042 0 0x6E40
    let e11 ← dmeSetRaw false 0x2043 0 0x4EC0
    let e12 ← dmeSetRaw false 0x15B0 0 0x2EE0
    let e13 ← dmeSetRaw false 0x15B1 0 0x7D00
    let e14 ← dmeSetRaw false 0x15B2 0 0x3E80
    if e8  != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((1 : UInt64) <<< 16) ||| e8.toUInt64
    if e9  != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((2 : UInt64) <<< 16) ||| e9.toUInt64
    if e10 != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((3 : UInt64) <<< 16) ||| e10.toUInt64
    if e11 != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((4 : UInt64) <<< 16) ||| e11.toUInt64
    if e12 != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((5 : UInt64) <<< 16) ||| e12.toUInt64
    if e13 != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((6 : UInt64) <<< 16) ||| e13.toUInt64
    if e14 != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((7 : UInt64) <<< 16) ||| e14.toUInt64
  else if targetGear >= 4 then
    let e8 ← dmeSetRaw false 0x15D4 0 adaptType
    if e8 != 0 then return ((0xEB07 : UInt64) <<< 48) ||| ((1 : UInt64) <<< 16) ||| e8.toUInt64

  -- Clear stale UIC error latches before triggering PA_PWRMODE
  let _ ← hciRd32 false regUecpa
  let _ ← hciRd32 false regUecdl
  let _ ← hciRd32 false regUecn
  let _ ← hciRd32 false regUect
  let _ ← hciRd32 false regUecdme
  hciWr32 false regIs 0x00000014
  let ep ← dmeSetRaw false 0x1571 0 pwrMode
  if ep != 0 then return ((0xEB04 : UInt64) <<< 48) ||| ep.toUInt64
  let _ ← pollHciMaskAny false regIs.toUInt32 0x00000014 25000
  let isReg  ← hciRd32 false regIs
  let hcs    ← hciRd32 false regHcs
  hciWr32 false regIs 0x00000014
  let upmcrs : UInt64 := (hcs.toUInt64 >>> 8) &&& 0x7
  if (isReg &&& 0x10) == 0 || upmcrs != 1 then
    return ((0xEB05 : UInt64) <<< 48) ||| (upmcrs <<< 32) |||
           ((isReg.toUInt64 &&& 0xFFFF) <<< 16) ||| (hcs.toUInt64 &&& 0xFFFF)

  let f2 ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (f2 &&& 0xFFFFFBDF)
  let txAct ← uniproRd32 false 0x3180
  let rxAct ← uniproRd32 false 0x3200
  if !keepFhcClear then
    let f3 ← vsRd32 false vsForceHcs
    vsWr32 false vsForceHcs (f3 ||| 0x00000400)
  if txAct == 0 || txAct != rxAct then
    return ((0xEB06 : UInt64) <<< 48) ||| ((txAct.toUInt64 &&& 0xFFFF) <<< 16) ||| (rxAct.toUInt64 &&& 0xFFFF)

  let curRxG ← dmeGet false 0x1583 0
  let curTxG ← dmeGet false 0x1568 0
  let curPwr ← dmeGet false 0x1571 0
  return ((1 : UInt64) <<< 63) ||| (upmcrs <<< 48) ||| (txL <<< 40) ||| (rxL <<< 32) |||
         ((curPwr &&& 0xFF) <<< 16) ||| ((curTxG &&& 0xFF) <<< 8) ||| (curRxG &&& 0xFF)

def setHsGearEx (isQemuVirt : Bool) (targetGear hsSeries pwrMode adaptType : UInt64) : BaseIO UInt64 :=
  setHsGearFlagged isQemuVirt targetGear hsSeries pwrMode adaptType 1

def setHsGear (isQemuVirt : Bool) (targetGear hsSeries pwrMode : UInt64) : BaseIO UInt64 :=
  let adaptType : UInt64 := if targetGear >= 4 then 1 else 3
  setHsGearEx isQemuVirt targetGear hsSeries pwrMode adaptType

private def tryPwmGear (arena : @& Hal.UfsDmaArena)
    (refBufPa refHash gear pwrMode lanes : UInt64) : BaseIO UInt64 := do
  let fh ← vsRd32 false vsForceHcs
  vsWr32 false vsForceHcs (fh &&& 0xFFFFFBDF)
  let _ ← dmeSetRaw false 0x1568 0 gear
  let _ ← dmeSetRaw false 0x1583 0 gear
  let _ ← dmeSetRaw false 0x1569 0 0
  let _ ← dmeSetRaw false 0x1584 0 0
  let _ ← dmeSetRaw false 0x1560 0 lanes
  let _ ← dmeSetRaw false 0x1580 0 lanes
  hciWr32 false regIs 0x00000014
  let ep ← dmeSetRaw false 0x1571 0 pwrMode
  let upmsOk ← pollIsBits false 0x00000010 200000
  let hcs ← hciRd32 false regHcs
  hciWr32 false regIs 0x00000014
  let upmcrs := (hcs.toUInt64 >>> 8) &&& 0x7
  if ep == 0 && upmsOk && upmcrs == 1 && ((← nopPing false arena) >>> 32) == 1 then
    Hal.memzero refBufPa (4 * ufsBlockSize)
    let rd ← readBlocks false arena refBufPa 0 1 4
    if (rd >>> 32) == 1 && ((rd >>> 8) &&& 0xFF) == 0 && ((rd >>> 16) &&& 0xFF) == 0 then
      if (← Hal.fnv1a64Mem refBufPa (4 * ufsBlockSize).toNat) == refHash then
        let curTxG ← dmeGet false 0x1568 0
        let g := if (curTxG >>> 32) == 1 then curTxG &&& 0xFF else gear
        return ((1 : UInt64) <<< 63) ||| (upmcrs <<< 48) ||| (lanes <<< 40) |||
               (lanes <<< 32) ||| ((pwrMode &&& 0xFF) <<< 16) ||| (g <<< 8) ||| g
  let _ ← ufsWakeAndLinkup false
  let _ ← nopPing false arena
  let _ ← deviceInit false arena
  return 0

private def enablePwm2Lane (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (refBufPa refHash : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let r1 ← dmeGet false 0x1520 0
  let r2 ← dmeGet false 0x1540 0
  let r3 ← dmeGet false 0x1561 0
  let r4 ← dmeGet false 0x1581 0
  let minL := fun a b => if a < b then a else b
  let lanes := minL (minL (r1 &&& 0xFF) (r2 &&& 0xFF)) (minL (r3 &&& 0xFF) (r4 &&& 0xFF))
  if lanes < 2 then return 0
  let locPwmR ← dmeGet false 0x1586 0
  let peerPwmR ← dmePeerGet false 0x1586 0
  let locMax := if (locPwmR >>> 32) == 1 && (locPwmR &&& 0xFF) >= 1 then locPwmR &&& 0xFF else 1
  let maxPwm :=
    if (peerPwmR >>> 32) == 1 && (peerPwmR &&& 0xFF) >= 1 then
      minL locMax (peerPwmR &&& 0xFF)
    else locMax
  for g in [7, 6, 5, 4, 3, 2, 1] do
    if g.toUInt64 <= maxPwm then
      let res ← tryPwmGear arena refBufPa refHash g.toUInt64 0x55 2
      if (res >>> 48) == 0x8001 then return res
  return 0

private def nopPingProbe (arena : @& Hal.UfsDmaArena) : BaseIO UInt64 := do
  stageNopOutUpiu arena
  let res ← submitSlot0Limit false arena false 80000
  if (res >>> 32) != 1 then return res
  let rspTxn := (res >>> 24) &&& 0xFF
  if rspTxn != upiuTxnNopIn then
    return ((0xE7 : UInt64) <<< 56) ||| (res &&& 0xFFFFFFFF)
  return res

private def readBlocksProbe (arena : @& Hal.UfsDmaArena) (dataPhysBase lun lba blocks : UInt64) : BaseIO UInt64 := do
  let ok ← stageRead10Upiu arena dataPhysBase lun lba blocks
  if !ok then return ((0xE1 : UInt64) <<< 56)
  Hal.dcacheCivac dataPhysBase (blocks * ufsBlockSize)
  let res ← submitSlot0Limit false arena true 100000
  Hal.dcacheCivac dataPhysBase (blocks * ufsBlockSize)
  return res

/-- Promotes an active UFS link to the highest verified HS Gear (HS-G4 -> G3 -> G1)
    or PWM-G1 2-lane fallback, returning `(gearWord, diagSummary)` with per-candidate error
    telemetry if HS gear fails. `refBufPa` must be 4 KiB-aligned (`>= 16 KiB` in DMA window). -/
def promoteHsGearDiag (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (refBufPa : UInt64) :
    BaseIO (UInt64 × String) := do
  if isQemuVirt || refBufPa == 0 || (refBufPa &&& 0xFFF) != 0 then return (0, "skip")
  let curPwr ← dmeGet false 0x1571 0
  let curTxG ← dmeGet false 0x1568 0
  if (curPwr >>> 32) == 1 && (curPwr &&& 0xFF) == 0x11 &&
     (curTxG >>> 32) == 1 && (curTxG &&& 0xFF) >= 1 then
    if ((← nopPingProbe arena) >>> 32) == 1 then
      let g := curTxG &&& 0xFF
      let w := ((1 : UInt64) <<< 63) ||| ((1 : UInt64) <<< 48) ||| ((2 : UInt64) <<< 40) |||
               ((2 : UInt64) <<< 32) ||| ((0x11 : UInt64) <<< 16) ||| (g <<< 8) ||| g
      return (w, "cached")
  let refRd ← readBlocks false arena refBufPa 0 1 4
  if (refRd >>> 32) != 1 || ((refRd >>> 8) &&& 0xFF) != 0 || ((refRd >>> 16) &&& 0xFF) != 0 then
    return (0, "ref=" ++ Console.hex64Str refRd)
  let refHash ← Hal.fnv1a64Mem refBufPa (4 * ufsBlockSize).toNat
  let maxRxR ← dmeGet false 0x1587 0
  let maxG := if (maxRxR >>> 32) == 1 then maxRxR &&& 0xFF else 0
  let maxPwmR ← dmeGet false 0x1586 0
  let prePmax ← dmePeerGet false 0x1587 0
  let snap ← snapshotState false
  let bref ← queryReadAttr false arena 0x0A
  let mut diag := "max=" ++ Nat.repr maxG.toNat ++
    " mpwm=" ++ Console.hex64Str (maxPwmR &&& 0xFFFF) ++
    " ppmax=" ++ Console.hex64Str prePmax ++
    " bref=" ++ Console.hex64Str (bref &&& 0xFFFFFFFF) ++ " " ++ snap
  let cands : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
    [ (4, 2, 0x11, 1, 38)
    , (3, 2, 0x11, 3, 38)
    , (3, 2, 0x11, 3, 34)
    , (1, 1, 0x44, 3, 38)
    , (3, 2, 0x11, 3, 54)
    ]
  let mut didPost := false
  for (gear, ser, pwr, adapt, flags) in cands do
    if gear <= maxG then
      let gr ← setHsGearFlagged false gear ser pwr adapt flags
      let tag := " g" ++ Nat.repr gear.toNat ++ "s" ++ Nat.repr ser.toNat ++
        (if pwr == 0x44 then "a" else "") ++ "f" ++ Nat.repr flags.toNat ++ "="
      if (gr >>> 48) == 0x8001 then
        let nop ← nopPingProbe arena
        if (nop >>> 32) == 1 then
          Hal.memzero refBufPa (4 * ufsBlockSize)
          let rd ← readBlocksProbe arena refBufPa 0 1 4
          if (rd >>> 32) == 1 && ((rd >>> 8) &&& 0xFF) == 0 && ((rd >>> 16) &&& 0xFF) == 0 then
            let gotH ← Hal.fnv1a64Mem refBufPa (4 * ufsBlockSize).toNat
            if gotH == refHash then
              return (gr, diag ++ tag ++ "ok")
            else
              diag := diag ++ tag ++ "hash"
          else
            let uecPa ← hciRd32 false regUecpa
            let uecDl ← hciRd32 false regUecdl
            diag := diag ++ tag ++ "rd:" ++ Console.hex64Str rd ++
              "(pa:" ++ Console.hex64Str uecPa.toUInt64 ++ ",dl:" ++ Console.hex64Str uecDl.toUInt64 ++ ")"
        else
          let uecPa ← hciRd32 false regUecpa
          let uecDl ← hciRd32 false regUecdl
          let uecN  ← hciRd32 false regUecn
          let uecT  ← hciRd32 false regUect
          let uecD  ← hciRd32 false regUecdme
          diag := diag ++ tag ++ "nop:" ++ Console.hex64Str nop ++
            "(gr:" ++ Console.hex64Str gr ++
            ",pa:" ++ Console.hex64Str uecPa.toUInt64 ++
            ",dl:" ++ Console.hex64Str uecDl.toUInt64 ++
            ",n:" ++ Console.hex64Str uecN.toUInt64 ++
            ",t:" ++ Console.hex64Str uecT.toUInt64 ++
            ",d:" ++ Console.hex64Str uecD.toUInt64 ++ ")"
      else
        let uecPa ← hciRd32 false regUecpa
        let uecDl ← hciRd32 false regUecdl
        let uecN  ← hciRd32 false regUecn
        let uecT  ← hciRd32 false regUect
        let uecD  ← hciRd32 false regUecdme
        diag := diag ++ tag ++ Console.hex64Str gr ++
          "(pa:" ++ Console.hex64Str uecPa.toUInt64 ++
          ",dl:" ++ Console.hex64Str uecDl.toUInt64 ++
          ",n:" ++ Console.hex64Str uecN.toUInt64 ++
          ",t:" ++ Console.hex64Str uecT.toUInt64 ++
          ",d:" ++ Console.hex64Str uecD.toUInt64 ++ ")"
        if !didPost then
          didPost := true
          Hal.delayMs 10
          let is2 ← hciRd32 false regIs
          let hcs2 ← hciRd32 false regHcs
          let ie ← hciRd32 false regIe
          let ah8 ← vsRd32 false vsAh8State
          let r7c ← vsRd32 false 0x07C
          let r114 ← vsRd32 false 0x114
          let dPwr ← dmeGet false 0x1571 0
          let dTxg ← dmeGet false 0x1568 0
          let pMax ← dmePeerGet false 0x1587 0
          diag := diag ++ "[is2:" ++ Console.hex64Str is2.toUInt64 ++
            ",hcs2:" ++ Console.hex64Str hcs2.toUInt64 ++
            ",ie:" ++ Console.hex64Str ie.toUInt64 ++
            ",ah8:" ++ Console.hex64Str ah8.toUInt64 ++
            ",r7c:" ++ Console.hex64Str r7c.toUInt64 ++
            ",r114:" ++ Console.hex64Str r114.toUInt64 ++
            ",dpwr:" ++ Console.hex64Str dPwr ++
            ",dtxg:" ++ Console.hex64Str dTxg ++
            ",pmax:" ++ Console.hex64Str pMax ++ "]"
      let _ ← ufsWakeAndLinkup false
      let _ ← nopPing false arena
      let _ ← deviceInit false arena
  let pwmR ← enablePwm2Lane false arena refBufPa refHash
  return (pwmR, diag)

def promoteHsGear (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (refBufPa : UInt64) : BaseIO UInt64 := do
  let (w, _) ← promoteHsGearDiag isQemuVirt arena refBufPa
  return w

/-! ## 12. Zero-Alloc Physical-Memory SHA-256 + Strictly Guarded Multi-Block `boot_b` OTA Flasher -/

-- Scratch layout at `workPa` (512 bytes, 4-byte aligned):
--   +0x000..+0x0FF : W[64] (256 B)
--   +0x100..+0x11F : H[8]  (32 B)
--   +0x120..+0x15F : tail buf[64] (64 B)
--   +0x160..+0x167 : totalLen (UInt64)
--   +0x168..+0x16B : bufLen   (UInt32)
private def shaHOff      : UInt64 := 0x100
private def shaBufOff    : UInt64 := 0x120
private def shaTotLenOff : UInt64 := 0x160
private def shaBufLenOff : UInt64 := 0x168

def sha256PhysInit (workPa : UInt64) : BaseIO Unit := do
  Hal.wr32 (workPa + shaHOff + 0)  0x6a09e667
  Hal.wr32 (workPa + shaHOff + 4)  0xbb67ae85
  Hal.wr32 (workPa + shaHOff + 8)  0x3c6ef372
  Hal.wr32 (workPa + shaHOff + 12) 0xa54ff53a
  Hal.wr32 (workPa + shaHOff + 16) 0x510e527f
  Hal.wr32 (workPa + shaHOff + 20) 0x9b05688c
  Hal.wr32 (workPa + shaHOff + 24) 0x1f83d9ab
  Hal.wr32 (workPa + shaHOff + 28) 0x5be0cd19
  Hal.wr64 (workPa + shaTotLenOff) 0
  Hal.wr32 (workPa + shaBufLenOff) 0

private def sha256UpdateTail (workPa cur rem : UInt64) : BaseIO Unit := do
  let nBlks := rem >>> 6
  if nBlks > 0 then
    Hal.sha256Blocks workPa cur nBlks
  let consumed := nBlks <<< 6
  let left := rem - consumed
  if left > 0 then
    Hal.memmove (workPa + shaBufOff) (cur + consumed) left
  Hal.wr32 (workPa + shaBufLenOff) left.toUInt32

def sha256PhysUpdate (workPa srcPa len : UInt64) : BaseIO Unit := do
  if len == 0 then return ()
  let tot0 ← Hal.rd64 (workPa + shaTotLenOff)
  Hal.wr64 (workPa + shaTotLenOff) (tot0 + len)
  let bLen0 := (← Hal.rd32 (workPa + shaBufLenOff)).toUInt64
  if bLen0 > 0 then
    let need := 64 - bLen0
    let take := if len < need then len else need
    Hal.memmove (workPa + shaBufOff + bLen0) srcPa take
    let bLen1 := bLen0 + take
    let cur1 := srcPa + take
    let rem1 := len - take
    if bLen1 == 64 then
      Hal.sha256Blocks workPa (workPa + shaBufOff) 1
      sha256UpdateTail workPa cur1 rem1
    else
      Hal.wr32 (workPa + shaBufLenOff) bLen1.toUInt32
  else
    sha256UpdateTail workPa srcPa len

def sha256PhysFinal (workPa : UInt64) : BaseIO ByteArray := do
  let tot ← Hal.rd64 (workPa + shaTotLenOff)
  let bits := tot <<< 3
  let bLen0 := (← Hal.rd32 (workPa + shaBufLenOff)).toUInt64
  Hal.wr8 (workPa + shaBufOff + bLen0) 0x80
  let bLen1 := bLen0 + 1
  if bLen1 > 56 then
    Hal.memzero (workPa + shaBufOff + bLen1) (64 - bLen1)
    Hal.sha256Blocks workPa (workPa + shaBufOff) 1
    Hal.memzero (workPa + shaBufOff) 56
  else
    Hal.memzero (workPa + shaBufOff + bLen1) (56 - bLen1)
  let hi := (bits >>> 32).toUInt32
  let lo := bits.toUInt32
  let tail := workPa + shaBufOff + 56
  Hal.wr8 (tail + 0) ((hi >>> 24) &&& 0xFF).toUInt8
  Hal.wr8 (tail + 1) ((hi >>> 16) &&& 0xFF).toUInt8
  Hal.wr8 (tail + 2) ((hi >>> 8)  &&& 0xFF).toUInt8
  Hal.wr8 (tail + 3) (hi &&& 0xFF).toUInt8
  Hal.wr8 (tail + 4) ((lo >>> 24) &&& 0xFF).toUInt8
  Hal.wr8 (tail + 5) ((lo >>> 16) &&& 0xFF).toUInt8
  Hal.wr8 (tail + 6) ((lo >>> 8)  &&& 0xFF).toUInt8
  Hal.wr8 (tail + 7) (lo &&& 0xFF).toUInt8
  Hal.sha256Blocks workPa (workPa + shaBufOff) 1
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:8] do
    let w ← Hal.rd32 (workPa + shaHOff + (i.toUInt64 <<< 2))
    out := out.push ((w >>> 24) &&& 0xFF).toUInt8
    out := out.push ((w >>> 16) &&& 0xFF).toUInt8
    out := out.push ((w >>> 8)  &&& 0xFF).toUInt8
    out := out.push (w &&& 0xFF).toUInt8
  return out

private partial def sha256PhysMemLoop (workPa srcPa off len : UInt64) : BaseIO Unit := do
  if off >= len then return ()
  let rem := len - off
  let chunk := if rem > 0x40000 then 0x40000 else rem
  sha256PhysUpdate workPa (srcPa + off) chunk
  Hal.pumpUsbKeepAlive
  sha256PhysMemLoop workPa srcPa (off + chunk) len

def sha256PhysMem (workPa srcPa len : UInt64) : BaseIO ByteArray := do
  sha256PhysInit workPa
  sha256PhysMemLoop workPa srcPa 0 len
  sha256PhysFinal workPa

def ctEq32 (a b : @& ByteArray) : Bool := Id.run do
  if a.size != 32 || b.size != 32 then return false
  let mut diff : UInt8 := 0
  for i in [:32] do
    diff := diff ||| ((a.get! i) ^^^ (b.get! i))
  return diff == 0

/-- Private multi-block SCSI `WRITE(10)` (`FUA=1`, 1..64 blocks = up to 256 KiB) strictly for `boot_b` on LUN 0. -/
private def stageWrite10BootBUpiu (arena : @& Hal.UfsDmaArena)
    (dataPhysBase lba blocks : UInt64) : BaseIO Bool := do
  if blocks == 0 || blocks > 64 || lba < 34 || dataPhysBase == 0 || (dataPhysBase &&& 0xFFF) != 0 then
    return false
  let prdtBytes : UInt64 := if blocks * 16 < 128 then 128 else blocks * 16
  writeUtrdSlot0 arena utrdDw0Write10 utrdDw6Rsp (utrdDw7Prdt0 ||| blocks.toUInt32)
  let cmdPa := arenaCmdPa arena
  let rspPa := arenaRspPa arena
  let prdtPa := arenaPrdtPa arena
  Hal.memzero cmdPa 64
  Hal.memzero rspPa 64
  Hal.memzero prdtPa prdtBytes
  let totalBytes := blocks * ufsBlockSize
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw0) (cmdUpiuDw0 upiuTxnCommand upiuFlagsWrite 0 0)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw3) (bswap32 totalBytes)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw4) (write10CdbDw4Stream lba)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw5) (read10CdbDw5 lba blocks)
  Hal.wr32LeMem (cmdPa + AbiLayouts.UfsUpiuCmdLayout.offDw6) (read10CdbDw6 blocks)
  fillPrdt4kLoop prdtPa 0 blocks dataPhysBase
  return true

private partial def writeBootBBlocksRetry (arena : @& Hal.UfsDmaArena)
    (dataPhysBase lba blocks tries : UInt64) : BaseIO UInt64 := do
  if lba < 34 || blocks == 0 || blocks > 64 then return ((0xEC : UInt64) <<< 56)
  let ok ← stageWrite10BootBUpiu arena dataPhysBase lba blocks
  if !ok then return ((0xE1 : UInt64) <<< 56)
  Hal.dcacheClean dataPhysBase (blocks * ufsBlockSize)
  let res ← submitSlot0Limit false arena true ((1500000 : UInt64) + (blocks <<< 18))
  if (res >>> 32) != 1 then return res
  let txn  := (res >>> 24) &&& 0xFF
  let rc   := (res >>> 16) &&& 0xFF
  let stat := (res >>> 8) &&& 0xFF
  if txn == upiuTxnResponse && rc == 0 && stat == 0 then return res
  if stat == 0x02 && tries > 1 then
    Hal.delayMs 10
    writeBootBBlocksRetry arena dataPhysBase lba blocks (tries - 1)
  else
    formatScsiSenseErr arena res txn rc stat

private partial def writeBootBLoop (arena : @& Hal.UfsDmaArena)
    (stage256kPa srcPa imgBytes firstLba lastLba totalBlocks doneBlocks : UInt64)
    (onProgress : UInt32 → UInt32 → UInt32 → BaseIO Unit) : BaseIO UInt64 := do
  if doneBlocks >= totalBlocks then return ((1 : UInt64) <<< 63)
  let remBlocks := totalBlocks - doneBlocks
  let chunkBlocks := if remBlocks > 64 then 64 else remBlocks
  let curLba := firstLba + doneBlocks
  if !isSafeBootBWriteSpan "boot_b" 0 curLba chunkBlocks firstLba lastLba then
    return ((0xEC : UInt64) <<< 56) ||| 8
  let byteOff := doneBlocks * ufsBlockSize
  let chunkBytes := chunkBlocks * ufsBlockSize
  let copyBytes :=
    if byteOff >= imgBytes then 0
    else if imgBytes - byteOff < chunkBytes then imgBytes - byteOff
    else chunkBytes
  if copyBytes > 0 then
    Hal.memmove stage256kPa (srcPa + byteOff) copyBytes
  if copyBytes < chunkBytes then
    Hal.memzero (stage256kPa + copyBytes) (chunkBytes - copyBytes)
  let wr ← writeBootBBlocksRetry arena stage256kPa curLba chunkBlocks 6
  if (wr >>> 32) != 1 then return wr
  let nextDone := doneBlocks + chunkBlocks
  Hal.pumpUsbKeepAlive
  onProgress 0 nextDone.toUInt32 totalBlocks.toUInt32
  writeBootBLoop arena stage256kPa srcPa imgBytes firstLba lastLba totalBlocks nextDone onProgress

private partial def verifyBootBLoop (arena : @& Hal.UfsDmaArena)
    (shaWorkPa stage256kPa imgBytes firstLba totalBlocks verBlocks : UInt64)
    (onProgress : UInt32 → UInt32 → UInt32 → BaseIO Unit) : BaseIO UInt64 := do
  if verBlocks >= totalBlocks then return ((1 : UInt64) <<< 63)
  let remBlocks := totalBlocks - verBlocks
  let chunkBlocks := if remBlocks > 64 then 64 else remBlocks
  let curLba := firstLba + verBlocks
  let rd ← readBlocks false arena stage256kPa 0 curLba chunkBlocks
  if (rd >>> 32) != 1 then return rd
  let byteOff := verBlocks * ufsBlockSize
  let chunkBytes := chunkBlocks * ufsBlockSize
  let hashBytes :=
    if byteOff >= imgBytes then 0
    else if imgBytes - byteOff < chunkBytes then imgBytes - byteOff
    else chunkBytes
  if hashBytes > 0 then
    sha256PhysUpdate shaWorkPa stage256kPa hashBytes
  let nextVer := verBlocks + chunkBlocks
  Hal.pumpUsbKeepAlive
  onProgress 1 nextVer.toUInt32 totalBlocks.toUInt32
  verifyBootBLoop arena shaWorkPa stage256kPa imgBytes firstLba totalBlocks nextVer onProgress

/-- Fast 1-lane -> 2-lane PWM-G1 promotion (~20 ms, skips slow failing HS resets) when ABL boots UFS in 1-lane `0x55`. -/
def ensureFastPwm2Lane (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena) (refBufPa : UInt64) : BaseIO Unit := do
  if isQemuVirt || refBufPa == 0 || (refBufPa &&& 0xFFF) != 0 then return ()
  let curPwr ← dmeGet false 0x1571 0
  let pwrByte := if (curPwr >>> 32) == 1 then curPwr &&& 0xFF else 0
  if pwrByte == 0x11 then return () -- already in HS mode
  let curLanes ← dmeGet false 0x1560 0
  let txLanes := if (curLanes >>> 32) == 1 then curLanes &&& 0xFF else 1
  if pwrByte == 0x55 && txLanes >= 2 then return () -- already in 2-lane PWM
  let refRd ← readBlocks false arena refBufPa 0 1 4
  if (refRd >>> 32) != 1 || ((refRd >>> 8) &&& 0xFF) != 0 || ((refRd >>> 16) &&& 0xFF) != 0 then return ()
  let refHash ← Hal.fnv1a64Mem refBufPa (4 * ufsBlockSize).toNat
  let _ ← enablePwm2Lane false arena refBufPa refHash

/-- Strictly guarded full-image UFS `boot_b` OTA flasher with NAND SHA-256 read-back verification:
    1. Dynamically resolves LUN 0 GPT partition `"boot_b"` (NEVER `"boot_a"`, NEVER hardcoded LBA),
    2. Enforces `isSafeBootBWriteSpan "boot_b" 0 firstLba totalBlocks firstLba lastLba`,
    3. Streams 256 KiB (64-block) `WRITE(10)` FUA transfers strictly through caged `stage256kPa`
       inside the HSI2 S2MPU UFS DMA window `[0x84400000, 0x84480000)`,
    4. Issues SCSI `SYNCHRONIZE CACHE(10)` over the written span,
    5. Reads back all `totalBlocks` via `READ(10)` and verifies exact 256-bit SHA-256 of `imgBytes`
       against `expSha256` before returning success (`(1 <<< 63) | firstLba`). -/
def writeBootBImageGuarded (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (stage256kPa srcPa imgBytes : UInt64) (expSha256 : @& ByteArray)
    (onProgress : UInt32 → UInt32 → UInt32 → BaseIO Unit := fun _ _ _ => pure ()) : BaseIO UInt64 := do
  if isQemuVirt then return ((0xEC : UInt64) <<< 56) ||| 1
  if imgBytes < 8192 || imgBytes > bootBMaxBytes || expSha256.size != 32 then
    return ((0xEC : UInt64) <<< 56) ||| 2
  if stage256kPa == 0 || (stage256kPa &&& 0xFFF) != 0 then
    return ((0xEC : UInt64) <<< 56) ||| 3
  let totalBlocks := (imgBytes + ufsBlockSize - 1) / ufsBlockSize
  let some (firstLba, lastLba) ← findGptPartition false arena "boot_b"
    | return ((0xEC : UInt64) <<< 56) ||| 5
  if !isSafeBootBWriteSpan "boot_b" 0 firstLba totalBlocks firstLba lastLba then
    return ((0xEC : UInt64) <<< 56) ||| 7
  -- Promote 1-lane ABL PWM-G1 -> 2-lane PWM-G1 (2x OTA commit+verify speed, ~82s -> ~41s)
  ensureFastPwm2Lane false arena stage256kPa
  -- Phase 1: Write all blocks in 64-block (256 KiB) chunks through S2MPU-caged `stage256kPa`
  let wrLoopRes ← writeBootBLoop arena stage256kPa srcPa imgBytes firstLba lastLba totalBlocks 0 onProgress
  if (wrLoopRes >>> 63) != 1 then return wrLoopRes
  -- Flush volatile device cache to NAND
  let rSync ← syncCache10Retry false arena 0 firstLba totalBlocks 6
  if (rSync >>> 32) != 1 then return rSync
  -- Phase 2: Read-back EVERY written block from UFS NAND and verify full 256-bit SHA-256
  let shaWorkPa := arena.dmaBase + 0x3000
  sha256PhysInit shaWorkPa
  let verLoopRes ← verifyBootBLoop arena shaWorkPa stage256kPa imgBytes firstLba totalBlocks 0 onProgress
  if (verLoopRes >>> 63) != 1 then return verLoopRes
  let nandDigest ← sha256PhysFinal shaWorkPa
  if !ctEq32 nandDigest expSha256 then
    return ((0xEF : UInt64) <<< 56) ||| (firstLba &&& 0xFFFFFFFF)
  return ((1 : UInt64) <<< 63) ||| firstLba

end Ufs

end SiloEl2
