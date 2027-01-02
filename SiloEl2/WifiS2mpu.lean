import SiloEl2.Hal
import SiloEl2.Console

/-! Pure Lean 4 Tensor G4 `s2mpu_s0_hsi2@0x131F0000` Shared UFS 4.0 + Wi-Fi 7 `BCM4390` Stage-2 DMA Cage.

Targets `s2mpu_s0_hsi2@0x131F0000` (`compatible = "google,s2mpu-v9"`, `always-on;`, 64 KiB MMIO)
covering `BLK_HSI2` (`ufs@13200000` + `pcie_1@13120000` BCM4390) on Tensor G4.
- Uses linear (`@*`) `Hal.S2mpuWindow` capability tokens (`Hal.mkS2mpuWindow`) and `@&` borrowed views.
- Enforces strict disjointness from EL2/Vault RAM `[0x80000000, 0x82000000)` and OLED FB
  `[0xFA000000, 0xFC000000)` before writing SMPT entries or arming S2MPU registers.
- Gates all `0x131F0000` MMIO accesses on `!isQemuVirt`.
-/

namespace SiloEl2

namespace WifiS2mpu

/-! ## 1. Verified Tensor G4 `s2mpu_s0_hsi2@0x131F0000` Register Map (`google,s2mpu-v9`) -/

def s2mpuHsi2Base    : UInt64 := 0x131F0000 -- 64 KiB, `always-on;`
def sysregHsi2Base   : UInt64 := 0x13020000 -- `SYSREG_HSI2` (sharability / AXI / VID ctrl)
def pcie1ElbiBase    : UInt64 := 0x13120000 -- `pcie_1` ELBI (`0x13120000`, 8 KiB)
def s2RegCtrl0       : UInt64 := 0x0000
def s2RegCfgMptw     : UInt64 := 0x0010
def s2RegIntEnSet    : UInt64 := 0x0020
def s2RegIntClr      : UInt64 := 0x002C
def s2RegProtEnSet   : UInt64 := 0x0050 -- V9_CTRL_PROT_EN_PER_VID_SET
def s2RegProtEnClr   : UInt64 := 0x0054 -- V9_CTRL_PROT_EN_PER_VID_CLR
def s2RegVersion     : UInt64 := 0x0060 -- 0x9000xxxx on v9
def s2RegInfo        : UInt64 := 0x0064
def s2RegStatus      : UInt64 := 0x0068 -- [0]=BUSY, [1]=ON_INVALIDATING
def s2RegErrRespSet  : UInt64 := 0x0070 -- V9_CTRL_ERR_RESP_T_PER_VID_SET (DECERR)
def s2RegNumContext  : UInt64 := 0x0100 -- [3:0]=NUM_CONTEXT (8 on Tensor G4)
def s2RegCtxCfgVid   : UInt64 := 0x0104 -- CONTEXT_CFG_VALID_VID (write BEFORE L1ENTRY!)
def s2RegAllInv      : UInt64 := 0x1000 -- ALL_INVALIDATION
def s2RegFaultStatus : UInt64 := 0x2000 -- [7:0] pending fault VID bitmap

def vidUfsDefault    : UInt64 := 0 -- Default Non-Secure VID
def vidPcie1Wifi     : UInt64 := 1 -- `sysmmu_hsi2` `pcie-vid-num = <1>`

-- Protected Silo EL2, Vault, and Display Memory Regions (NEVER exposed to HSI2 DMA!)
def siloEl2RamStart  : UInt64 := 0x80000000 -- EL2 kernel + Vault RAM (32 MiB guard)
def siloEl2RamEnd    : UInt64 := 0x82000000
def siloOledFbStart  : UInt64 := 0xFA000000 -- OLED splash framebuffer (`0xFAC00000`)
def siloOledFbEnd    : UInt64 := 0xFC000000

def wifiAlign2M        : UInt64 := 0x00200000 -- 2 MiB alignment for Wi-Fi MsgBuf/DMA ring
def wifiMaxSize        : UInt64 := 0x01000000 -- 16 MiB max Wi-Fi ring
def ufsAlign64K        : UInt64 := 0x00010000 -- 64 KiB page granularity (S2MPU v9 64K SMPT)
def ufsMaxSize         : UInt64 := 0x00200000 -- 2 MiB max UFS DMA window
def wifiDefaultDmaBase : UInt64 := 0x84000000 -- Safe default fail-open 2 MiB cage
def wifiDefaultDmaSize : UInt64 := 0x00200000
-- Turbo 8 MiB Wi-Fi 7 DMA cage (strictly disjoint from all `[0x84000000, 0x85000000)` arenas
-- and below `Modem.rfCfgRawPa = 0x86000000`). Note: probe RAM-boot FDT `reserved-memory` on
-- first live `komodo` test to confirm no ABL `no-map` region overlaps `0x85000000..0x85800000`.
def wifiTurboDmaBase   : UInt64 := 0x85000000
def wifiTurboDmaSize   : UInt64 := 0x00800000

-- Audited sibling DMA/arena boundaries for explicit disjointness proofs
def modemDmaStart      : UInt64 := 0x84200000
def modemDmaEnd        : UInt64 := 0x84400000
def ufsArenaStart      : UInt64 := 0x84400000
def ufsArenaEnd        : UInt64 := 0x84540000 -- UFS DMA + SMPT tables + Cam RGB staging
def camDmaStart        : UInt64 := 0x84600000
def camDmaEnd          : UInt64 := 0x84E00000 -- Camera RAW10 ping-pong DMA (8 MiB)
def trustyArenaStart   : UInt64 := 0x84E00000
def trustyArenaEnd     : UInt64 := 0x85000000 -- Trusty/AoC/Beeper/TLS13/VoiceCall/CapBroker
def modemRfStageStart  : UInt64 := 0x86000000
def modemRfStageEnd    : UInt64 := 0x86D00000
def kexecArenaStart    : UInt64 := 0x87000000
def kexecArenaEnd      : UInt64 := 0x87500000

def defaultUfsDmaBase  : UInt64 := 0x84400000
def defaultUfsDmaSize  : UInt64 := 0x00080000 -- 512 KiB UFS DMA window [0x84400000, 0x84480000)
def defaultWifiSmptPa  : UInt64 := 0x844D0000 -- 8 KiB SMPT table for HSI2 VID 1 (Wi-Fi)
def defaultUfsSmptPa   : UInt64 := 0x844D2000 -- 8 KiB SMPT table for HSI2 VID 0 (UFS)

def smptWordsCount   : Nat    := 2048       -- 2048 * 4 B = 8 KiB per 1 GiB slot (64 KiB pages)
def smptTableBytes   : UInt64 := 0x2000     -- 8 KiB

/-- Runtime profile toggle: `false` (boot default) keeps Core 0 Simple Default Wi-Fi fail-open
    inside the safe 2 MiB cage `[0x84000000, 0x84200000)`. Setting `true` selects the 8 MiB
    turbo cage `[0x85000000, 0x85800000)` (e.g. requested by the Fancy Wi-Fi App). -/
initialize turboProfileRef : IO.Ref Bool ← IO.mkRef false

def isTurboProfileActive : BaseIO Bool := turboProfileRef.get

def setTurboProfileActive (en : Bool) : BaseIO Unit :=
  turboProfileRef.set en

@[inline] def mkWifiWindow? (basePa sizeBytes : UInt64) : Option (@* Hal.S2mpuWindow) :=
  Hal.mintS2mpuWindow? basePa sizeBytes

@[inline] def mkDefaultWifiWindow (_ : Unit := ()) : @* Hal.S2mpuWindow :=
  Hal.mintDefaultWifiS2mpuWindow ()

@[inline] def mkTurboWifiWindow (_ : Unit := ()) : @* Hal.S2mpuWindow :=
  Hal.mintTurboWifiS2mpuWindow ()

def mkActiveWifiWindow : BaseIO (@* Hal.S2mpuWindow) := do
  if ← turboProfileRef.get then
    return Hal.mintTurboWifiS2mpuWindow ()
  else
    return Hal.mintDefaultWifiS2mpuWindow ()

@[inline] def mkDefaultUfsWindow (_ : Unit := ()) : @* Hal.S2mpuWindow :=
  Hal.mintDefaultUfsS2mpuWindow ()

/-! ## 2. Pure S2MPU v9 HSI2 Address, Validation & SMPT Allowlist Builders -/

def isWritableGb (gb : UInt64) : Bool :=
  gb < 64 && (gb < 4 || gb > 33)

def regL1L2Addr (vid gb : UInt64) : UInt64 :=
  (0x4000 : UInt64) + ((vid &&& 7) <<< 9) + ((gb &&& 0x3F) <<< 3)

def regL1Attr (vid gb : UInt64) : UInt64 :=
  (0x4004 : UInt64) + ((vid &&& 7) <<< 9) + ((gb &&& 0x3F) <<< 3)

def buildContextCfg (numCtx : UInt32) : UInt32 :=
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

/-- True iff `[base, base + size)` is strictly disjoint from EL2/Vault RAM `[0x80000000, 0x82000000)`
    AND OLED FB `[0xFA000000, 0xFC000000)`. -/
def isDisjointFromProtected (base size : UInt64) : Bool :=
  let noWrap := base < base + size
  let disjEl2 := (base + size <= siloEl2RamStart) || (base >= siloEl2RamEnd)
  let disjFb  := (base + size <= siloOledFbStart) || (base >= siloOledFbEnd)
  noWrap && disjEl2 && disjFb

@[inline] def isDisjointWindow (win : @& Hal.S2mpuWindow) : Bool :=
  isDisjointFromProtected win.basePa win.sizeBytes

/-- True iff `[wifiBase, wifiBase + wifiSize)` is a valid 2 MiB-aligned Wi-Fi DMA cage inside a
    single writable DRAM 1 GiB slot, strictly disjoint from EL2/Vault RAM and OLED FB. -/
def isValidWifiWindow (wifiBase wifiSize : UInt64) : Bool :=
  let alignedBase := (wifiBase &&& (wifiAlign2M - 1)) == 0
  let alignedSize := wifiSize >= wifiAlign2M && wifiSize <= wifiMaxSize &&
                     (wifiSize &&& (wifiAlign2M - 1)) == 0
  let gbStart := wifiBase >>> 30
  let gbEnd   := (wifiBase + wifiSize - 1) >>> 30
  let dramGb  := gbStart == gbEnd && (gbStart == 2 || gbStart == 3 || (gbStart >= 34 && gbStart < 64))
  alignedBase && alignedSize && dramGb && isDisjointFromProtected wifiBase wifiSize

@[inline] def isValidWifiS2mpuWin (win : @& Hal.S2mpuWindow) : Bool :=
  isValidWifiWindow win.basePa win.sizeBytes

/-- True iff `[ufsBase, ufsBase + ufsSize)` is either empty (`ufsSize == 0`) OR a valid
    64 KiB-aligned UFS DMA window inside a writable DRAM 1 GiB slot, strictly disjoint from
    EL2/Vault RAM and OLED FB. -/
def isValidUfsWindow (ufsBase ufsSize : UInt64) : Bool :=
  if ufsSize == 0 then true
  else
    let alignedBase := (ufsBase &&& (ufsAlign64K - 1)) == 0
    let alignedSize := ufsSize >= ufsAlign64K && ufsSize <= ufsMaxSize &&
                       (ufsSize &&& (ufsAlign64K - 1)) == 0
    let gbStart := ufsBase >>> 30
    let gbEnd   := (ufsBase + ufsSize - 1) >>> 30
    let dramGb  := gbStart == gbEnd && (gbStart == 2 || gbStart == 3 || (gbStart >= 34 && gbStart < 64))
    alignedBase && alignedSize && dramGb && isDisjointFromProtected ufsBase ufsSize

@[inline] def isValidUfsS2mpuWin (win : @& Hal.S2mpuWindow) : Bool :=
  isValidUfsWindow win.basePa win.sizeBytes

/-- True iff both the Wi-Fi cage and UFS DMA window are valid, safe, and share one 1 GiB DRAM slot. -/
def isValidHsi2UnionCage (wifiBase wifiSize ufsBase ufsSize : UInt64) : Bool :=
  isValidWifiWindow wifiBase wifiSize &&
  isValidUfsWindow ufsBase ufsSize &&
  (ufsSize == 0 || (ufsBase >>> 30) == (wifiBase >>> 30))

@[inline] def isValidHsi2UnionWins (wifiWin ufsWin : @& Hal.S2mpuWindow) : Bool :=
  isValidHsi2UnionCage wifiWin.basePa wifiWin.sizeBytes ufsWin.basePa ufsWin.sizeBytes

/-- Shared-VID Union page permission for `s2mpu_s0_hsi2`:
    Grants `MPT_PROT_RW (3)` ONLY inside `[wifiBase, +wifiSize)` OR `[ufsBase, +ufsSize)`
    when `isValidHsi2UnionCage` holds; `MPT_PROT_NONE (0)` everywhere else. -/
def hsi2UnionPageProt (wifiBase wifiSize ufsBase ufsSize pa : UInt64) : UInt64 :=
  if !isValidHsi2UnionCage wifiBase wifiSize ufsBase ufsSize then 0
  else
    let inWifi := pa >= wifiBase && pa < wifiBase + wifiSize
    let inUfs  := ufsSize > 0 && pa >= ufsBase && pa < ufsBase + ufsSize
    if inWifi || inUfs then 3 else 0

/-- Per-VID Split page permission for `s2mpu_s0_hsi2`:
    - `vid == 0` (UFS): `RW (3)` ONLY inside `[ufsBase, +ufsSize)` (0 if `ufsSize == 0`).
    - `vid == 1` (PCIe1 Wi-Fi): `RW (3)` ONLY inside `[wifiBase, +wifiSize)`.
    - `vid >= 2`: `NO_ACCESS (0)` always. -/
def hsi2SplitPageProt (vid wifiBase wifiSize ufsBase ufsSize pa : UInt64) : UInt64 :=
  if !isValidWifiWindow wifiBase wifiSize || !isValidUfsWindow ufsBase ufsSize then 0
  else if vid == vidPcie1Wifi then
    if pa >= wifiBase && pa < wifiBase + wifiSize then 3 else 0
  else if vid == vidUfsDefault then
    if ufsSize > 0 && pa >= ufsBase && pa < ufsBase + ufsSize then 3 else 0
  else 0

/-- Builds one 32-bit 64 KiB-granularity S2MPU v9 SMPT word (`8 × 4-bit nibbles`,
    nibble = `(prot << 2) | 1`: `0x1` = NO_ACCESS, `0xD` = RW) for Shared-VID Union mode. -/
def buildUnionSmptWord (gb wordIdx wifiBase wifiSize ufsBase ufsSize : UInt64) : UInt32 :=
  let pSize : UInt64 := 0x10000
  let w0 : UInt64 := ((gb &&& 0x3F) <<< 30) + (wordIdx <<< 19)
  let w1 : UInt64 := w0 + pSize
  let w2 : UInt64 := w1 + pSize
  let w3 : UInt64 := w2 + pSize
  let w4 : UInt64 := w3 + pSize
  let w5 : UInt64 := w4 + pSize
  let w6 : UInt64 := w5 + pSize
  let w7 : UInt64 := w6 + pSize
  let n0 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w0) <<< 2) ||| 1
  let n1 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w1) <<< 2) ||| 1
  let n2 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w2) <<< 2) ||| 1
  let n3 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w3) <<< 2) ||| 1
  let n4 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w4) <<< 2) ||| 1
  let n5 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w5) <<< 2) ||| 1
  let n6 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w6) <<< 2) ||| 1
  let n7 : UInt64 := ((hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize w7) <<< 2) ||| 1
  (n0 ||| (n1 <<< 4) ||| (n2 <<< 8) ||| (n3 <<< 12) |||
   (n4 <<< 16) ||| (n5 <<< 20) ||| (n6 <<< 24) ||| (n7 <<< 28)).toUInt32

/-- Builds one 32-bit 64 KiB-granularity S2MPU v9 SMPT word for Per-VID Split mode:
    - `vid == vidPcie1Wifi` (1): RW ONLY inside `[wifiBase, +wifiSize)`.
    - `vid == vidUfsDefault` (0): RW ONLY inside `[ufsBase, +ufsSize)`. -/
def buildSplitSmptWord (vid gb wordIdx wifiBase wifiSize ufsBase ufsSize : UInt64) : UInt32 :=
  let pSize : UInt64 := 0x10000
  let w0 : UInt64 := ((gb &&& 0x3F) <<< 30) + (wordIdx <<< 19)
  let w1 : UInt64 := w0 + pSize
  let w2 : UInt64 := w1 + pSize
  let w3 : UInt64 := w2 + pSize
  let w4 : UInt64 := w3 + pSize
  let w5 : UInt64 := w4 + pSize
  let w6 : UInt64 := w5 + pSize
  let w7 : UInt64 := w6 + pSize
  let n0 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w0) <<< 2) ||| 1
  let n1 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w1) <<< 2) ||| 1
  let n2 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w2) <<< 2) ||| 1
  let n3 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w3) <<< 2) ||| 1
  let n4 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w4) <<< 2) ||| 1
  let n5 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w5) <<< 2) ||| 1
  let n6 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w6) <<< 2) ||| 1
  let n7 : UInt64 := ((hsi2SplitPageProt vid wifiBase wifiSize ufsBase ufsSize w7) <<< 2) ||| 1
  (n0 ||| (n1 <<< 4) ||| (n2 <<< 8) ||| (n3 <<< 12) |||
   (n4 <<< 16) ||| (n5 <<< 20) ||| (n6 <<< 24) ||| (n7 <<< 28)).toUInt32

/-- Pure two-level S2MPU v9 hardware lookup model for Shared-VID Union mode. -/
def evalHsi2UnionProt (wifiBase wifiSize ufsBase ufsSize pa : UInt64) : UInt64 :=
  if !isValidHsi2UnionCage wifiBase wifiSize ufsBase ufsSize then 0
  else
    let gb := pa >>> 30
    if gb != (wifiBase >>> 30) then 0
    else
      let offInGb := pa &&& 0x3FFFFFFF
      let wordIdx := offInGb >>> 19
      let elemIdx := (offInGb >>> 16) &&& 7
      let word := (buildUnionSmptWord gb wordIdx wifiBase wifiSize ufsBase ufsSize).toUInt64
      ((word >>> (elemIdx <<< 2)) >>> 2) &&& 3

/-! ## 3. Universal Isolation Proof & Kernel-Checked `decide` Proofs -/

/-- Universal theorem: neither EL2/Vault RAM `[0x80000000, 0x82000000)` nor OLED Display FB
    `[0xFA000000, 0xFC000000)` can ever be granted DMA access by `hsi2UnionPageProt`. -/
theorem wifi_cage_never_exposes_el2_or_fb
    (wifiBase wifiSize ufsBase ufsSize pa : UInt64)
    (hprot : (siloEl2RamStart ≤ pa ∧ pa < siloEl2RamEnd) ∨
             (siloOledFbStart ≤ pa ∧ pa < siloOledFbEnd)) :
    hsi2UnionPageProt wifiBase wifiSize ufsBase ufsSize pa = 0 := by
  unfold hsi2UnionPageProt
  by_cases hv : isValidHsi2UnionCage wifiBase wifiSize ufsBase ufsSize = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold isValidHsi2UnionCage isValidWifiWindow isValidUfsWindow isDisjointFromProtected at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    have hWifiNot : ¬ (wifiBase ≤ pa ∧ pa < wifiBase + wifiSize) := by
      intro ⟨hlo, hhi⟩
      rcases hprot with ⟨hel2Lo, hel2Hi⟩ | ⟨hfbLo, hfbHi⟩
      · rcases hv.1.1.2.1.2 with hle | hge
        · exact Nat.not_lt.mpr (Nat.le_trans hle hel2Lo) hhi
        · exact Nat.not_lt.mpr (Nat.le_trans hge hlo) hel2Hi
      · rcases hv.1.1.2.2 with hle | hge
        · exact Nat.not_lt.mpr (Nat.le_trans hle hfbLo) hhi
        · exact Nat.not_lt.mpr (Nat.le_trans hge hlo) hfbHi
    have hUfsNot : ¬ (0 < ufsSize ∧ ufsBase ≤ pa ∧ pa < ufsBase + ufsSize) := by
      intro ⟨hpos, hlo, hhi⟩
      have hne : (ufsSize == 0) = false := by
        cases h0 : (ufsSize == 0)
        · rfl
        · exfalso
          have heq : ufsSize = 0 := eq_of_beq h0
          subst heq
          exact Nat.lt_irrefl 0 hpos
      have hUfsValid := hv.1.2
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hUfsValid
      rcases hprot with ⟨hel2Lo, hel2Hi⟩ | ⟨hfbLo, hfbHi⟩
      · rcases hUfsValid.2.1.2 with hle | hge
        · exact Nat.not_lt.mpr (Nat.le_trans hle hel2Lo) hhi
        · exact Nat.not_lt.mpr (Nat.le_trans hge hlo) hel2Hi
      · rcases hUfsValid.2.2 with hle | hge
        · exact Nat.not_lt.mpr (Nat.le_trans hle hfbLo) hhi
        · exact Nat.not_lt.mpr (Nat.le_trans hge hlo) hfbHi
    have hwF : (pa >= wifiBase && pa < wifiBase + wifiSize) = false := by
      cases h : (pa >= wifiBase && pa < wifiBase + wifiSize)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, ge_iff_le, decide_eq_true_eq] at h
        exact hWifiNot h
    have huF : (ufsSize > 0 && pa >= ufsBase && pa < ufsBase + ufsSize) = false := by
      cases h : (ufsSize > 0 && pa >= ufsBase && pa < ufsBase + ufsSize)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, gt_iff_lt, ge_iff_le, decide_eq_true_eq] at h
        exact hUfsNot ⟨h.1.1, h.1.2, h.2⟩
    simp [hwF, huF]
  · simp [hv]

theorem hsi2_s2mpu_offsets_and_disjoint_valid :
    (s2mpuHsi2Base &&& 0xFFFF) = 0 ∧
    (s2RegProtEnSet &&& 3) = 0 ∧
    (s2RegProtEnClr &&& 3) = 0 ∧
    (s2RegVersion &&& 3) = 0 ∧
    (s2RegNumContext &&& 3) = 0 ∧
    (s2RegFaultStatus &&& 3) = 0 ∧
    regL1L2Addr vidUfsDefault 2 = 0x4010 ∧
    regL1Attr vidUfsDefault 2 = 0x4014 ∧
    regL1L2Addr vidPcie1Wifi 2 = 0x4210 ∧
    regL1Attr vidPcie1Wifi 2 = 0x4214 ∧
    regL1Attr 7 63 = 0x4FFC ∧
    buildContextCfg 8 = 0xFEDCBA98 ∧
    isDisjointFromProtected 0x84000000 0x00200000 = true ∧
    isDisjointFromProtected 0x80000000 0x00200000 = false ∧
    isDisjointFromProtected 0x81F00000 0x00200000 = false ∧
    isDisjointFromProtected 0xFA000000 0x00200000 = false ∧
    isDisjointFromProtected 0xFAC00000 0x00200000 = false := by
  decide

theorem wifi_ufs_cage_isolation_and_smpt_exact :
    -- Valid shared-VID cage: Wi-Fi 2 MiB at 0x90200000 + UFS 64 KiB at 0x90400000 (GB 2)
    isValidHsi2UnionCage 0x90200000 0x00200000 0x90400000 0x00010000 = true ∧
    isValidHsi2UnionCage 0x84000000 0x00200000 0 0 = true ∧
    -- Rejects ANY overlap with EL2 RAM (0x80000000..0x82000000) or OLED FB (0xFA000000..0xFC000000)
    isValidHsi2UnionCage 0x80000000 0x00200000 0x90400000 0x00010000 = false ∧
    isValidHsi2UnionCage 0x90200000 0x00200000 0x800A0000 0x00010000 = false ∧
    isValidHsi2UnionCage 0xFAC00000 0x00200000 0 0 = false ∧
    -- SMPT 32-bit word encoding: 8 x 4-bit nibbles `(prot << 2) | 1` (`0x1` = NO_ACCESS, `0xD` = RW)
    buildUnionSmptWord 2 0 0x84000000 0x00200000 0 0 = 0x11111111 ∧
    -- `0x84000000` is offInGb = 0x04000000 -> wordIdx = 0x04000000 >> 19 = 128 (`0x80`), all 8 pages RW (`0xDDDDDDDD`)
    buildUnionSmptWord 2 128 0x84000000 0x00200000 0 0 = 0xDDDDDDDD ∧
    -- End of 2 MiB Wi-Fi cage (`0x84200000` = wordIdx 132) returns to NO_ACCESS
    buildUnionSmptWord 2 132 0x84000000 0x00200000 0 0 = 0x11111111 ∧
    -- Partial word for UFS 64 KiB page at `0x90400000` (wordIdx = 0x10400000 >> 19 = 520, slot 0 = 0xD, slots 1..7 = 0x1)
    buildUnionSmptWord 2 520 0x90200000 0x00200000 0x90400000 0x00010000 = 0x1111111D ∧
    -- Two-level hardware S2MPU v9 walk
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x80080000 = 0 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x90000000 = 0 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0xFAC00000 = 0 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x90200000 = 3 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x903FFFFF = 3 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x90400000 = 3 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x9040FFFF = 3 ∧
    evalHsi2UnionProt 0x90200000 0x00200000 0x90400000 0x00010000 0x90410000 = 0 ∧
    hsi2SplitPageProt vidPcie1Wifi 0x90200000 0x00200000 0x90400000 0x00010000 0x90200000 = 3 ∧
    hsi2SplitPageProt vidPcie1Wifi 0x90200000 0x00200000 0x90400000 0x00010000 0x90400000 = 0 ∧
    hsi2SplitPageProt vidUfsDefault 0x90200000 0x00200000 0x90400000 0x00010000 0x90400000 = 3 ∧
    -- Split-VID SMPT words strictly isolate VID 1 (Wi-Fi 0x84000000..0x84200000) and VID 0 (UFS 0x84400000..0x84480000)
    buildSplitSmptWord vidPcie1Wifi 2 128 wifiDefaultDmaBase wifiDefaultDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0xDDDDDDDD ∧
    buildSplitSmptWord vidPcie1Wifi 2 136 wifiDefaultDmaBase wifiDefaultDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0x11111111 ∧
    buildSplitSmptWord vidUfsDefault 2 128 wifiDefaultDmaBase wifiDefaultDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0x11111111 ∧
    buildSplitSmptWord vidUfsDefault 2 136 wifiDefaultDmaBase wifiDefaultDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0xDDDDDDDD ∧
    buildSplitSmptWord vidUfsDefault 2 137 wifiDefaultDmaBase wifiDefaultDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0x11111111 := by
  decide

/-- True iff `[base, base + size)` is strictly disjoint from `[rStart, rEnd)`. -/
private def disjointRange (base size rStart rEnd : UInt64) : Bool :=
  (base + size <= rStart) || (base >= rEnd)

/-- True iff `[base, base + size)` is strictly disjoint from ALL audited DRAM arenas:
    EL2/Vault RAM, Safe Wi-Fi, Modem, UFS/SMPT/CamRGB, Camera RAW10, Trusty/TLS/Beeper/CapBroker,
    Modem RF staging, Kexec, and OLED FB. -/
def isDisjointFromAllNonTurboArenas (base size : UInt64) : Bool :=
  isDisjointFromProtected base size &&
  disjointRange base size wifiDefaultDmaBase (wifiDefaultDmaBase + wifiDefaultDmaSize) &&
  disjointRange base size modemDmaStart modemDmaEnd &&
  disjointRange base size ufsArenaStart ufsArenaEnd &&
  disjointRange base size camDmaStart camDmaEnd &&
  disjointRange base size trustyArenaStart trustyArenaEnd &&
  disjointRange base size modemRfStageStart modemRfStageEnd &&
  disjointRange base size kexecArenaStart kexecArenaEnd

theorem turbo_wifi_cage_disjoint_and_smpt_exact :
    isValidWifiWindow wifiTurboDmaBase wifiTurboDmaSize = true ∧
    isDisjointFromAllNonTurboArenas wifiTurboDmaBase wifiTurboDmaSize = true ∧
    isValidHsi2UnionCage wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize = true ∧
    -- `0x85000000` is GB 2 offset `0x05000000` -> wordIdx = `0x05000000 >> 19 = 160`, 8 MiB = 16 words (160..175)
    buildSplitSmptWord vidPcie1Wifi 2 159 wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0x11111111 ∧
    buildSplitSmptWord vidPcie1Wifi 2 160 wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0xDDDDDDDD ∧
    buildSplitSmptWord vidPcie1Wifi 2 175 wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0xDDDDDDDD ∧
    buildSplitSmptWord vidPcie1Wifi 2 176 wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize = 0x11111111 ∧
    -- Turbo VID 1 strictly denies Modem, UFS, Camera, Trusty, EL2, and Safe Wi-Fi!
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x84000000 = 0 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x84200000 = 0 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x84400000 = 0 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x84600000 = 0 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x84E00000 = 0 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x85000000 = 3 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x857FFFFF = 3 ∧
    hsi2SplitPageProt vidPcie1Wifi wifiTurboDmaBase wifiTurboDmaSize defaultUfsDmaBase defaultUfsDmaSize 0x85800000 = 0 ∧
    -- Rejects overlap into Modem RF staging (0x86000000)
    isDisjointFromAllNonTurboArenas 0x85800000 0x00900000 = false := by
  decide

/-! ## 4. Hardware `s2mpu_s0_hsi2@0x131F0000` Probe & Live Sandbox Enforcement (`!isQemuVirt`) -/

private partial def pollIdle (fuel : UInt32) : BaseIO Bool := do
  if fuel == 0 then return false
  let st ← Hal.rd32 (s2mpuHsi2Base + s2RegStatus)
  if (st &&& 0x3) == 0 then return true
  else pollIdle (fuel - 1)

private def enableS2mpuV9 (vidMask : UInt32) : BaseIO Unit := do
  Hal.wr32 (s2mpuHsi2Base + s2RegErrRespSet) 0xFF
  Hal.wr32 (s2mpuHsi2Base + s2RegIntEnSet) 0xFF
  Hal.wr32 (s2mpuHsi2Base + s2RegCtrl0) 0
  Hal.wr32 (s2mpuHsi2Base + s2RegProtEnClr) 0xFF
  Hal.wr32 (s2mpuHsi2Base + s2RegProtEnSet) (vidMask &&& 0xFF)
  Hal.wr32 (s2mpuHsi2Base + s2RegCfgMptw) 0

private partial def writeGbsForVid (vid gb allowGb smptPa : UInt64) (allowL2 : Bool) : BaseIO Unit := do
  if gb >= 64 then return ()
  if isWritableGb gb then
    if allowL2 && gb == allowGb then
      Hal.wr32 (s2mpuHsi2Base + regL1L2Addr vid gb) ((smptPa >>> 4).toUInt32)
      Hal.wr32 (s2mpuHsi2Base + regL1Attr vid gb) 0x00000009 -- L2TABLE_EN | GRAN_64K
    else
      Hal.wr32 (s2mpuHsi2Base + regL1Attr vid gb) 0x00000000 -- 1G NO_ACCESS
  let nextGb := if gb + 1 == 4 then 34 else gb + 1
  writeGbsForVid vid nextGb allowGb smptPa allowL2

private partial def writeAllVidsUnion (vid allowGb smptPa : UInt64) : BaseIO Unit := do
  if vid >= 8 then return ()
  writeGbsForVid vid 0 allowGb smptPa true
  writeAllVidsUnion (vid + 1) allowGb smptPa

private partial def writeAllVidsSplit (vid wifiGb smptWifiPa ufsGb smptUfsPa : UInt64)
    (hasUfs : Bool) : BaseIO Unit := do
  if vid >= 8 then return ()
  if vid == vidPcie1Wifi then
    writeGbsForVid vid 0 wifiGb smptWifiPa true
  else if vid == vidUfsDefault && hasUfs then
    writeGbsForVid vid 0 ufsGb smptUfsPa true
  else
    writeGbsForVid vid 0 0 0 false
  writeAllVidsSplit (vid + 1) wifiGb smptWifiPa ufsGb smptUfsPa hasUfs

/-- Populates the 8 KiB (2048 × 32-bit word) 64 KiB-granularity SMPT table at `smptPa`
    for Shared-VID Union mode `[wifiWin] ∪ [ufsWin]`, after enforcing disjointness
    from EL2/Vault RAM and OLED FB. Cleans D-cache on completion. -/
def populateUnionSmpt (smptPa : UInt64) (wifiWin ufsWin : @& Hal.S2mpuWindow) : BaseIO Bool := do
  if !isValidHsi2UnionWins wifiWin ufsWin then return false
  if smptPa == 0 || (smptPa &&& 0x1FFF) != 0 then return false
  let gb := wifiWin.basePa >>> 30
  for i in [:smptWordsCount] do
    let word := buildUnionSmptWord gb i.toUInt64 wifiWin.basePa wifiWin.sizeBytes ufsWin.basePa ufsWin.sizeBytes
    Hal.wr32 (smptPa + i.toUInt64 * 4) word
  Hal.dcacheCivac smptPa smptTableBytes
  return true

/-- 100% SError-safe read-only probe of `s2mpu_s0_hsi2@0x131F0000` (`always-on;`).
    Gated on `!isQemuVirt`. Returns packed `UInt64`:
    `[63:48]=VER[31:16] | [47:40]=PROT_EN | [39:32]=FAULT_STATUS |
     [31:24]=NUM_CTX | [23:16]=L1ATTR(VID 1, GB 2) | [15:8]=L1ATTR(VID 0, GB 2) | [7:0]=STATUS`. -/
def probeHsi2S2mpu (isQemuVirt : Bool) : BaseIO UInt64 := do
  if isQemuVirt then
    return ((0x9000 : UInt64) <<< 48) |||
           ((0xFF : UInt64) <<< 40) |||
           ((8 : UInt64) <<< 24) |||
           ((0x09 : UInt64) <<< 16) |||
           ((0x09 : UInt64) <<< 8)
  let ver    ← Hal.probeRd32 (s2mpuHsi2Base + s2RegVersion)
  if ver == 0xDEADFA17 then return 0xDEADFA17
  let nctx   ← Hal.probeRd32 (s2mpuHsi2Base + s2RegNumContext)
  let protEn ← Hal.probeRd32 (s2mpuHsi2Base + s2RegProtEnSet)
  let fstat  ← Hal.probeRd32 (s2mpuHsi2Base + s2RegFaultStatus)
  let st     ← Hal.probeRd32 (s2mpuHsi2Base + s2RegStatus)
  let l1v0   ← Hal.probeRd32 (s2mpuHsi2Base + regL1Attr vidUfsDefault 2)
  let l1v1   ← Hal.probeRd32 (s2mpuHsi2Base + regL1Attr vidPcie1Wifi 2)
  return (((ver.toUInt64 >>> 16) &&& 0xFFFF) <<< 48) |||
         ((protEn.toUInt64 &&& 0xFF) <<< 40) |||
         ((fstat.toUInt64 &&& 0xFF) <<< 32) |||
         ((nctx.toUInt64 &&& 0xF) <<< 24) |||
         ((l1v1.toUInt64 &&& 0xFF) <<< 16) |||
         ((l1v0.toUInt64 &&& 0xFF) <<< 8) |||
         (st.toUInt64 &&& 0xFF)

/-- Populates separate 8 KiB SMPT tables for Per-VID Split mode:
    `smptWifiPa` (`VID 1` = Wi-Fi only) and `smptUfsPa` (`VID 0` = UFS only when `ufsWin.sizeBytes > 0`).
    Enforces disjointness from EL2/Vault RAM and OLED FB before writing any SMPT word. -/
def populateSplitSmpt (smptWifiPa smptUfsPa : UInt64) (wifiWin ufsWin : @& Hal.S2mpuWindow) : BaseIO Bool := do
  if !isValidWifiS2mpuWin wifiWin || !isValidUfsS2mpuWin ufsWin then return false
  if smptWifiPa == 0 || (smptWifiPa &&& 0x1FFF) != 0 then return false
  let wifiGb := wifiWin.basePa >>> 30
  for i in [:smptWordsCount] do
    let word := buildSplitSmptWord vidPcie1Wifi wifiGb i.toUInt64 wifiWin.basePa wifiWin.sizeBytes ufsWin.basePa ufsWin.sizeBytes
    Hal.wr32 (smptWifiPa + i.toUInt64 * 4) word
  Hal.dcacheCivac smptWifiPa smptTableBytes
  if ufsWin.sizeBytes > 0 then
    if smptUfsPa == 0 || (smptUfsPa &&& 0x1FFF) != 0 || smptUfsPa == smptWifiPa then return false
    let ufsGb := ufsWin.basePa >>> 30
    for i in [:smptWordsCount] do
      let word := buildSplitSmptWord vidUfsDefault ufsGb i.toUInt64 wifiWin.basePa wifiWin.sizeBytes ufsWin.basePa ufsWin.sizeBytes
      Hal.wr32 (smptUfsPa + i.toUInt64 * 4) word
    Hal.dcacheCivac smptUfsPa smptTableBytes
  return true

/-- Arms `s2mpu_s0_hsi2@0x131F0000` using separate Wi-Fi (`smptWifiPa`) and UFS (`smptUfsPa`) 8 KiB SMPT tables. -/
def cageHsi2WithSplitSmpt (isQemuVirt : Bool) (wifiWin ufsWin : @& Hal.S2mpuWindow)
    (smptWifiPa smptUfsPa : UInt64) (enable : UInt32) : BaseIO UInt64 := do
  if enable == 0 then
    if !isQemuVirt then
      Hal.wr32 (s2mpuHsi2Base + s2RegProtEnClr) 0xFF
    return ((1 : UInt64) <<< 32)

  if !isValidWifiS2mpuWin wifiWin || !isValidUfsS2mpuWin ufsWin then
    return 0xE1
  if smptWifiPa == 0 || (smptWifiPa &&& 0x1FFF) != 0 then
    return 0xE2
  if enable == 2 && ufsWin.sizeBytes > 0 && (smptUfsPa == 0 || (smptUfsPa &&& 0x1FFF) != 0 || smptUfsPa == smptWifiPa) then
    return 0xE2

  let wifiGb := wifiWin.basePa >>> 30
  let ufsGb  := ufsWin.basePa >>> 30
  let modeTag : UInt64 := if enable == 2 then 3 else 2
  if isQemuVirt then
    return (modeTag <<< 32) ||| wifiGb

  let ver ← Hal.rd32 (s2mpuHsi2Base + s2RegVersion)
  if (ver &&& 0xFFFF0000) != 0x90000000 then return 1
  let nctx ← Hal.rd32 (s2mpuHsi2Base + s2RegNumContext)
  let cfg := buildContextCfg nctx
  if cfg == 0 then return 2

  Hal.wr32 (s2mpuHsi2Base + s2RegCtxCfgVid) cfg
  if enable == 2 then
    writeAllVidsSplit 0 wifiGb smptWifiPa ufsGb smptUfsPa (ufsWin.sizeBytes > 0)
  else
    writeAllVidsUnion 0 wifiGb smptWifiPa

  Hal.wr32 (s2mpuHsi2Base + s2RegAllInv) 1
  let ok ← pollIdle 200000
  if !ok then return 3
  enableS2mpuV9 0xFF
  return (modeTag <<< 32) ||| wifiGb

/-- Arms `s2mpu_s0_hsi2@0x131F0000` using a pre-populated 8 KiB SMPT table at `smptPa`
    (for `enable == 2`, `smptPa` holds the Wi-Fi SMPT and `smptPa + 0x2000` holds the UFS SMPT). -/
def cageHsi2WithSmpt (isQemuVirt : Bool) (wifiWin ufsWin : @& Hal.S2mpuWindow)
    (smptPa : UInt64) (enable : UInt32) : BaseIO UInt64 := do
  if enable == 2 then
    cageHsi2WithSplitSmpt isQemuVirt wifiWin ufsWin smptPa (smptPa + smptTableBytes) 2
  else
    if enable != 0 && !isValidHsi2UnionWins wifiWin ufsWin then return 0xE1
    cageHsi2WithSplitSmpt isQemuVirt wifiWin ufsWin smptPa smptPa enable

/-- Populates the SMPT table(s) at `smptPa` (using 8 KiB for `enable == 1`, or 16 KiB `[smptPa, smptPa + 0x2000)`
    for `enable == 2` split-VID) and arms `s2mpu_s0_hsi2`.
    Enforces EL2/Vault RAM & OLED FB disjointness before writing any SMPT word. -/
def cageHsi2 (isQemuVirt : Bool) (wifiWin ufsWin : @& Hal.S2mpuWindow)
    (smptPa : UInt64) (enable : UInt32) : BaseIO UInt64 := do
  if enable == 0 then
    return ← cageHsi2WithSmpt isQemuVirt wifiWin ufsWin 0 0
  if enable == 2 then
    if !isValidWifiS2mpuWin wifiWin || !isValidUfsS2mpuWin ufsWin then
      return 0xE1
    let smptUfs := smptPa + smptTableBytes
    if !(← populateSplitSmpt smptPa smptUfs wifiWin ufsWin) then
      return 0xE2
    return ← cageHsi2WithSplitSmpt isQemuVirt wifiWin ufsWin smptPa smptUfs 2
  if !isValidHsi2UnionWins wifiWin ufsWin then
    return 0xE1
  if !(← populateUnionSmpt smptPa wifiWin ufsWin) then
    return 0xE2
  cageHsi2WithSmpt isQemuVirt wifiWin ufsWin smptPa enable

/-- Linear (`@*`) convenience entry point consuming an owned `Hal.S2mpuWindow`. -/
def cageHsi2Owned (isQemuVirt : Bool) (wifiWin : @* Hal.S2mpuWindow)
    (ufsBase ufsSize smptPa : UInt64) (enable : UInt32) : BaseIO UInt64 := do
  match Hal.mintS2mpuWindow? ufsBase ufsSize with
  | none => return 0xE1
  | some ufsWin => cageHsi2 isQemuVirt wifiWin ufsWin smptPa enable

private def hexFixedStr (v : UInt64) (nibbles : Nat) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let mut chars : List Char := []
  for i in [:nibbles] do
    let nib := ((v >>> ((nibbles - 1 - i).toUInt64 * 4)) &&& 0xF).toNat
    chars := Char.ofNat (digits.get! nib).toNat :: chars
  return "0x" ++ String.ofList chars.reverse

/-- Formats packed `probeHsi2S2mpu` word as a crisp hex summary showing
    `VER`, `PROT_EN`, `FAULT_STATUS`, and GB2 `L1ATTR` for VID 1 / VID 0. -/
def formatProbeSummary (probeWord : UInt64) : String :=
  if probeWord == 0xDEADFA17 then
    "ERR(mmio_fault)"
  else
    let ver    := (probeWord >>> 48) &&& 0xFFFF
    let protEn := (probeWord >>> 40) &&& 0xFF
    let fstat  := (probeWord >>> 32) &&& 0xFF
    let l1v1   := (probeWord >>> 16) &&& 0xFF
    let l1v0   := (probeWord >>> 8)  &&& 0xFF
    Console.hex64Str probeWord ++ "(ver=" ++ hexFixedStr ver 4 ++
      ",protEn=" ++ hexFixedStr protEn 2 ++
      ",fault=" ++ hexFixedStr fstat 2 ++
      ",l1v1=" ++ hexFixedStr l1v1 2 ++
      ",l1v0=" ++ hexFixedStr l1v0 2 ++ ")"

private def fmtProbeReg32 (v : UInt32) : String :=
  if v == 0xDEADFA17 then "FAULT" else hexFixedStr v.toUInt64 8

/-- 100% SError-safe read-only probe of Tensor G4 `BLK_HSI2` VID routing & `s2mpu_s0_hsi2` state:
    inspects `SYSREG_HSI2` (`0x13020000`), `pcie_1` ELBI (`0x13120000`), and `s2mpu_s0_hsi2`
    (`0x131F0000`: `CTRL0`, `PROT_EN_SET`, `INFO`, `NUM_CONTEXT`, `CONTEXT_CFG_VALID_VID`,
    `FAULT_STATUS`, GB2 `L1_L2ADDR`/`L1_ATTR` for VID 0 & VID 1) using exclusively `Hal.probeRd32`.
    Gated on `!isQemuVirt`. Never mutates any register; runtime caging remains `enable = 1` (union-VID). -/
def probeSysmmuHsi2Vid (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then
    return "UNSUP(qemu)"
  -- SYSREG_HSI2 (`0x13020000`) read-only inspection
  let sr000 ← Hal.probeRd32 (sysregHsi2Base + 0x0000)
  let sr400 ← Hal.probeRd32 (sysregHsi2Base + 0x0400)
  let sr700 ← Hal.probeRd32 (sysregHsi2Base + 0x0700)
  let sr730 ← Hal.probeRd32 (sysregHsi2Base + 0x0730) -- SHARABILITY_CTRL
  let sr800 ← Hal.probeRd32 (sysregHsi2Base + 0x0800)
  -- PCIe1 ELBI (`0x13120000`) read-only inspection (gated if clock/power off -> FAULT sentinel)
  let elDev  ← Hal.probeRd32 (pcie1ElbiBase + 0x0080) -- ELBI_DEVICE_TYPE
  let elLink ← Hal.probeRd32 (pcie1ElbiBase + 0x02C8) -- ELBI_RDLH_LINKUP
  let elQch  ← Hal.probeRd32 (pcie1ElbiBase + 0x03A8) -- ELBI_QCH_SEL
  -- s2mpu_s0_hsi2 (`0x131F0000`, always-on) read-only VID & protection inspection
  let s2Ctrl0  ← Hal.probeRd32 (s2mpuHsi2Base + s2RegCtrl0)
  let s2ProtEn ← Hal.probeRd32 (s2mpuHsi2Base + s2RegProtEnSet)
  let s2Info   ← Hal.probeRd32 (s2mpuHsi2Base + s2RegInfo)
  let s2Nctx   ← Hal.probeRd32 (s2mpuHsi2Base + s2RegNumContext)
  let s2CtxVid ← Hal.probeRd32 (s2mpuHsi2Base + s2RegCtxCfgVid)
  let s2Fstat  ← Hal.probeRd32 (s2mpuHsi2Base + s2RegFaultStatus)
  let v0L2     ← Hal.probeRd32 (s2mpuHsi2Base + regL1L2Addr vidUfsDefault 2)
  let v1L2     ← Hal.probeRd32 (s2mpuHsi2Base + regL1L2Addr vidPcie1Wifi 2)
  return "sysreg(0=" ++ fmtProbeReg32 sr000 ++
    ",400=" ++ fmtProbeReg32 sr400 ++
    ",700=" ++ fmtProbeReg32 sr700 ++
    ",730=" ++ fmtProbeReg32 sr730 ++
    ",800=" ++ fmtProbeReg32 sr800 ++
    ") elbi(dev=" ++ fmtProbeReg32 elDev ++
    ",link=" ++ fmtProbeReg32 elLink ++
    ",qch=" ++ fmtProbeReg32 elQch ++
    ") s2(ctrl0=" ++ fmtProbeReg32 s2Ctrl0 ++
    ",protEn=" ++ fmtProbeReg32 s2ProtEn ++
    ",info=" ++ fmtProbeReg32 s2Info ++
    ",nctx=" ++ fmtProbeReg32 s2Nctx ++
    ",ctxVid=" ++ fmtProbeReg32 s2CtxVid ++
    ",fault=" ++ fmtProbeReg32 s2Fstat ++
    ",v0l2=" ++ fmtProbeReg32 v0L2 ++
    ",v1l2=" ++ fmtProbeReg32 v1L2 ++ ")"

def logS2mpuStatus (scratchBase probeWord : UInt64) : BaseIO Unit := do
  Console.puts scratchBase "S2MPU_HSI2: ver="
  Console.putHex64 scratchBase (probeWord >>> 48)
  Console.puts scratchBase " protEn="
  Console.putHex64 scratchBase ((probeWord >>> 40) &&& 0xFF)
  Console.puts scratchBase " fault="
  Console.putHex64 scratchBase ((probeWord >>> 32) &&& 0xFF)
  Console.println scratchBase ""

end WifiS2mpu

end SiloEl2
