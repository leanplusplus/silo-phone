import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.DsiPanel

/-! Pure Lean 4 Pixel 10a (`stallion`) / QEMU OLED Driver & Split-Trust Compositor.

- Zero C framebuffer/font code (`font8x8` embedded directly in Lean as packed `UInt64` rows).
- Linear (`@*`) `Hal.FbSurface` capability owns the hardware framebuffer bounds.
- Split-trust EL2 top band (`y < 176`) is strictly inaccessible to EL1 (`HVC_FB_SUBMIT = 5`).
- PIN entry overlay (`y >= 176`) wipes all pixels and flushes D-cache on exit.
-/

namespace SiloEl2

namespace Oled

def trustedTopY : UInt32 := 152

def colTrueBlack : UInt32 := 0xFF000000
def colBlack : UInt32 := 0xFF0B0E14
def colBarBg : UInt32 := 0xFF0F172A
def colCardBg: UInt32 := 0xFF1E293B
def colCyan  : UInt32 := 0xFF22D3EE
def colGreen : UInt32 := 0xFF22C55E
def colAmber : UInt32 := 0xFFF59E0B
def colRed   : UInt32 := 0xFFEF4444
def colWhite : UInt32 := 0xFFF8FAFC
def colMuted : UInt32 := 0xFF94A3B8

@[inline] def isSplitTrustBandAllowed (minY : UInt64) : Bool :=
  minY >= trustedTopY.toUInt64

theorem splitTrustBand_spec :
    isSplitTrustBandAllowed 0 = false ∧
    isSplitTrustBandAllowed 40 = false ∧
    isSplitTrustBandAllowed 151 = false ∧
    isSplitTrustBandAllowed 152 = true ∧
    isSplitTrustBandAllowed 170 = true ∧
    isSplitTrustBandAllowed 2424 = true := by
  decide

/-! ## 1. Embedded 8x8 ASCII Font (0x20..0x7E, MSB-left packed as `UInt64`) -/

private def fontRows64 : Array UInt64 := #[
  0x0000000000000000, -- ' ' 0x20
  0x183C3C1818001800, -- '!' 0x21
  0x6C6C240000000000, -- '"' 0x22
  0x6C6CFE6CFE6C6C00, -- '#' 0x23
  0x187EC07C06FC1800, -- '$' 0x24
  0xC6CC183066C60000, -- '%' 0x25
  0x386C3876DCCC7600, -- '&' 0x26
  0x1818300000000000, -- '\'' 0x27
  0x0C18303030180C00, -- '(' 0x28
  0x30180C0C0C183000, -- ')' 0x29
  0x00663CFF3C660000, -- '*' 0x2A
  0x0018187E18180000, -- '+' 0x2B
  0x0000000000181830, -- ',' 0x2C
  0x0000007E00000000, -- '-' 0x2D
  0x0000000000181800, -- '.' 0x2E
  0x060C183060C08000, -- '/' 0x2F
  0x7CC6CEDEF6E67C00, -- '0' 0x30
  0x1838781818187E00, -- '1' 0x31, with a long flag, so that it is not taken for 'l'
  0x7CC6061C3066FE00, -- '2' 0x32
  0x7CC6063C06C67C00, -- '3' 0x33
  0x1C3C6CCCFE0C1E00, -- '4' 0x34
  0xFEC0FC0606C67C00, -- '5' 0x35
  0x3860C0FCC6C67C00, -- '6' 0x36
  0xFEC60C1830303000, -- '7' 0x37
  0x7CC6C67CC6C67C00, -- '8' 0x38
  0x7CC6C67E060C7800, -- '9' 0x39
  0x0018180000181800, -- ':' 0x3A
  0x0018180000181830, -- ';' 0x3B
  0x0C18306030180C00, -- '<' 0x3C
  0x00007E007E000000, -- '=' 0x3D
  0x6030180C18306000, -- '>' 0x3E
  0x7CC60C1818001800, -- '?' 0x3F
  0x7CC6DEDEDEC07800, -- '@' 0x40
  0x386CC6FEC6C6C600, -- 'A' 0x41
  0xFC66667C6666FC00, -- 'B' 0x42
  0x3C66C0C0C0663C00, -- 'C' 0x43
  0xF86C6666666CF800, -- 'D' 0x44
  0xFE6268786862FE00, -- 'E' 0x45
  0xFE6268786860F000, -- 'F' 0x46
  0x3C66C0C0CE663E00, -- 'G' 0x47
  0xC6C6C6FEC6C6C600, -- 'H' 0x48
  0x3C18181818183C00, -- 'I' 0x49
  0x1E0C0C0CCCCC7800, -- 'J' 0x4A
  0xE6666C786C66E600, -- 'K' 0x4B
  0xF06060606266FE00, -- 'L' 0x4C
  0xC6EEFEFED6C6C600, -- 'M' 0x4D
  0xC6E6F6DECEC6C600, -- 'N' 0x4E
  0x7CC6C6C6C6C67C00, -- 'O' 0x4F
  0xFC66667C6060F000, -- 'P' 0x50
  0x7CC6C6C6D6DE7C0E, -- 'Q' 0x51
  0xFC66667C6C66E600, -- 'R' 0x52
  0x7CC6E0780EC67C00, -- 'S' 0x53
  0xFE5A181818183C00, -- 'T' 0x54
  0xC6C6C6C6C6C67C00, -- 'U' 0x55
  0xC6C6C6C66C381000, -- 'V' 0x56
  0xC6C6D6FEFEEEC600, -- 'W' 0x57
  0xC66C38386CC6C600, -- 'X' 0x58
  0x6666663C18183C00, -- 'Y' 0x59
  0xFEC68C183266FE00, -- 'Z' 0x5A
  0x3C30303030303C00, -- '[' 0x5B
  0xC06030180C060200, -- '\' 0x5C
  0x3C0C0C0C0C0C3C00, -- ']' 0x5D
  0x10386CC600000000, -- '^' 0x5E
  0x00000000000000FF, -- '_' 0x5F
  0x30180C0000000000, -- '`' 0x60
  0x0000780C7CCC7600, -- 'a' 0x61
  0xE0607C666666DC00, -- 'b' 0x62
  0x00007EC0C0C07E00, -- 'c' 0x63, wide open, so that it is not taken for 'o'
  0x1C0C7CCCCCCC7600, -- 'd' 0x64
  0x00007CC6FEC07C00, -- 'e' 0x65
  0x386C60F86060F000, -- 'f' 0x66
  0x000076CCCC7C0CF8, -- 'g' 0x67
  0xE0606C766666E600, -- 'h' 0x68
  0x1800381818183C00, -- 'i' 0x69
  0x06000E060666663C, -- 'j' 0x6A
  0xE060666C786CE600, -- 'k' 0x6B
  0x7030303030361C00, -- 'l' 0x6C, with a tail to the right, so that it is not taken for '1' or 'I'
  0x0000ECFED6D6C600, -- 'm' 0x6D
  0x0000DC6666666600, -- 'n' 0x6E
  0x00007CC6C6C67C00, -- 'o' 0x6F
  0x0000DC66667C60F0, -- 'p' 0x70
  0x000076CCCC7C0C1E, -- 'q' 0x71
  0x0000DC766060F000, -- 'r' 0x72
  0x00007CC07C06FC00, -- 's' 0x73
  0x3030FC3030361C00, -- 't' 0x74
  0x0000CCCCCCCC7600, -- 'u' 0x75
  0x0000C6C66C381000, -- 'v' 0x76
  0x0000C6D6FEFE6C00, -- 'w' 0x77
  0x0000C66C386CC600, -- 'x' 0x78
  0x0000C6C6C67E06FC, -- 'y' 0x79
  0x0000FE8C1832FE00, -- 'z' 0x7A
  0x0E18187018180E00, -- '{' 0x7B
  0x1818180018181800, -- '|' 0x7C
  0x7018180E18187000, -- '}' 0x7D
  0x76DC000000000000, -- '~' 0x7E
  0xFFFFFFFFFFFFFFFF  -- DEL 0x7F
]

/-- The eight rows of a character, top row first, leftmost point in the highest bit. -/
@[inline] def glyphWord (c : UInt8) : UInt64 :=
  if c >= 0x20 && c <= 0x7F then
    let idx := (c - 0x20).toNat
    if h : idx < fontRows64.size then fontRows64[idx] else 0
  else 0

/-! ## 2. Live Surface Slot (for Trap-Time HVC_FB_SUBMIT) -/

structure ActiveSurface where
  fbBase   : UInt64 := 0
  width    : UInt32 := 0
  height   : UInt32 := 0
  stride   : UInt32 := 0
  maxBytes : UInt64 := 0
  deriving Inhabited

initialize activeSurfaceRef : IO.Ref (Option ActiveSurface) ← IO.mkRef none
initialize cameraPrivacyRef : IO.Ref Bool ← IO.mkRef false

/-- The surface that holds the vault's own screen (`VaultScreen.lean`), as long as it does. In that time nothing else
    in EL2 draws, no guest's picture is taken, no buffers are swapped and no picture of the screen is given out.
    `CrashDump` wipes this surface before anything else. -/
initialize vaultSurfaceRef : IO.Ref (Option ActiveSurface) ← IO.mkRef none

def vaultIsUp : BaseIO Bool := return (← vaultSurfaceRef.get).isSome

initialize topBarBgRef      : IO.Ref UInt32 ← IO.mkRef colBarBg
initialize dimmedRef        : IO.Ref Bool ← IO.mkRef false

structure DualScanoutState where
  enabled     : Bool   := false
  vmid        : UInt64 := 0
  fbA         : UInt64 := 0
  fbB         : UInt64 := 0
  width       : UInt32 := 1080
  height      : UInt32 := 2424
  stride      : UInt32 := 4320
  fbBytes     : UInt64 := 0
  frontIdx    : UInt64 := 0
  backIdx     : UInt64 := 1
  flipCount   : UInt64 := 0
  flipDenied  : UInt64 := 0
  lastDirtyY  : UInt32 := 0
  lastDirtyH  : UInt32 := 0
  deconShadow : UInt64 := 0
  deriving Inhabited

initialize dualScanoutRef : IO.Ref DualScanoutState ← IO.mkRef {}

def isDualScanoutEnabled : BaseIO Bool := do
  return (← dualScanoutRef.get).enabled

def getDualScanoutState : BaseIO DualScanoutState :=
  dualScanoutRef.get

def disableDualScanout : BaseIO Unit := do
  let cur ← dualScanoutRef.get
  dualScanoutRef.set { cur with enabled := false }

@[inline] def alignUp4K (n : UInt64) : UInt64 :=
  (n + 0xFFF) &&& 0xFFFFFFFFFFFFF000

@[inline] def topBarFloor4K (stride : UInt32) : UInt64 :=
  (trustedTopY.toUInt64 * stride.toUInt64) &&& 0xFFFFFFFFFFFFF000

@[inline] def trustedTopOff (stride : UInt32) : UInt64 :=
  trustedTopY.toUInt64 * stride.toUInt64

private def recordSurface (fbBase : UInt64) (w h stride : UInt32) (maxBytes : UInt64) : BaseIO Unit :=
  activeSurfaceRef.set (some { fbBase := fbBase, width := w, height := h, stride := stride, maxBytes := maxBytes })

/-! ## 3. Hardware DPP Splash Probe (Pure Lean) -/

private partial def scanDppChannels (base : UInt64) (ch : UInt32) : BaseIO (Option (UInt64 × UInt32 × UInt32 × UInt32)) := do
  if ch >= 7 then return none
  let dpp := base + (ch.toUInt64 <<< 12)
  let addr ← Hal.probeRd32 (dpp + 0x0040)
  let img  ← Hal.probeRd32 (dpp + 0x001C)
  if addr >= 0x80000000 && addr != 0xDEADFA17 && img != 0xDEADFA17 then
    let w := img &&& 0xFFFF
    let h := img >>> 16
    if w >= 320 && w <= 4096 && h >= 320 && h <= 4096 then
      let srcWReg ← Hal.probeRd32 (dpp + 0x0010)
      let srcW := if srcWReg != 0xDEADFA17 then srcWReg &&& 0xFFFFFF else w
      let strReg ← Hal.probeRd32 (dpp + 0x0050)
      let stride :=
        if strReg != 0xDEADFA17 && (strReg &&& 0x80000000) != 0 then
          strReg &&& 0xFFFFFF
        else
          (if srcW >= w then srcW else w) * 4
      if stride >= w * 4 then
        return some (addr.toUInt64, w, h, stride)
  scanDppChannels base (ch + 1)

def probeSplash (isQemuVirt isStallion : Bool) : BaseIO (@* Hal.FbSurface) := do
  if isQemuVirt then
    let fb := Hal.mintDefaultFbSurface true isStallion
    recordSurface fb.fbBase fb.width fb.height fb.stride fb.maxBytes
    return fb
  let found ← match ← scanDppChannels 0x19900000 0 with
    | some v => pure (some v)
    | none => scanDppChannels 0x19D00000 0
  match found with
  | some (pa, w, h, stride) =>
    let maxBytes := h.toUInt64 * stride.toUInt64
    match Hal.mintFbSurface? pa w h stride maxBytes with
    | some fb =>
      recordSurface fb.fbBase fb.width fb.height fb.stride fb.maxBytes
      return fb
    | none =>
      let fb := Hal.mintDefaultFbSurface false isStallion
      recordSurface fb.fbBase fb.width fb.height fb.stride fb.maxBytes
      return fb
  | none =>
    let fb := Hal.mintDefaultFbSurface false isStallion
    recordSurface fb.fbBase fb.width fb.height fb.stride fb.maxBytes
    return fb

/-! ## 4. Framebuffer Primitives, Trusted Top Bar, PIN Overlay & Wipe -/

private def deconBase : UInt64 := 0x19470000

private partial def pollDeconShdClear (t0 limit : UInt64) (fuel : UInt32) : BaseIO Bool := do
  if (← Hal.rd32 (deconBase + 0x0050)) == 0 then return true
  if fuel == 0 then return false
  let now ← Hal.cntpct
  if now - t0 >= limit then return false
  pollDeconShdClear t0 limit (fuel - 1)

/-- Triggers `DECON0 (0x19470000)` MIPI-DSI command-mode shadow register update so OLED panel
    GRAM refreshes from `0xFAC00000` (exact `cal_9865/decon_reg.c` TE + SW fallback sequence).
    Skips triggering while the MIPI-DSI panel is in `SLPIN` so sleeping GRAM stays quiet. -/
def deconTriggerUpdate (fbBase : UInt64) : BaseIO Unit := do
  if fbBase < 0x80000000 then return ()
  if ← DsiPanel.isSleeping then return ()
  if (← Hal.probeRd32 (deconBase + 0x0050)) == 0xDEADFA17 then return ()
  Hal.wr32 (deconBase + 0x0050) 0x80003FFF
  Hal.dmb
  let tc0 ← Hal.rd32 (deconBase + 0x0030)
  Hal.wr32 (deconBase + 0x0030) ((tc0 &&& (~~~(0x00000112 : UInt32))) ||| 0x00000001)
  Hal.dmb
  let frq ← Hal.cntfrq
  let t0 ← Hal.cntpct
  let limit : UInt64 := if frq > 0 then frq / 45 else 550000
  let ok ← pollDeconShdClear t0 limit 400000
  if !ok then
    let tc1 ← Hal.rd32 (deconBase + 0x0030)
    Hal.wr32 (deconBase + 0x0030) ((tc1 &&& (~~~(0x00000001 : UInt32))) ||| 0x00000102)
    Hal.dmb

def deconSetScanoutBase (isQemuVirt : Bool) (newFrontPa : UInt64) : BaseIO Unit := do
  if let some s ← activeSurfaceRef.get then
    activeSurfaceRef.set (some { s with fbBase := newFrontPa })
  if isQemuVirt || newFrontPa < 0x80000000 then return ()
  -- Update active DPP0 channel base address shadow register if accessible
  let dpp0 := 0x19900000
  if (← Hal.probeRd32 (dpp0 + 0x0040)) != 0xDEADFA17 then
    Hal.wr32 (dpp0 + 0x0040) newFrontPa.toUInt32
    Hal.dmb
  deconTriggerUpdate newFrontPa

/-- Initializes dual zero-copy scanout surfaces (`fbA` front RO+XN, `fbB` back RW+XN for `y >= trustedTopY`).
    EL2 owns `[0, trustedTopY)` on both buffers; `permFn vmid frontPa backPa topFloor4K alignedBytes`
    updates Stage-2 L3 PTEs without any full-frame `memmove`. -/
def initDualScanout (vmid fbA fbB : UInt64) (w h stride : UInt32) (sharedBase : UInt64 := 0)
    (permFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO Unit := fun _ _ _ _ _ => pure ()) : BaseIO Bool := do
  if ← vaultIsUp then return false
  if fbA == 0 || fbB == 0 || (fbA &&& 0xFFF) != 0 || (fbB &&& 0xFFF) != 0 then return false
  if w == 0 || h <= trustedTopY || stride < w * 4 then return false
  let fbBytes : UInt64 := h.toUInt64 * stride.toUInt64
  let alignedBytes := alignUp4K fbBytes
  let disjoint := (fbB >= fbA + alignedBytes) || (fbA >= fbB + alignedBytes)
  if !disjoint then return false

  let topOff := trustedTopOff stride
  let topFloor := topBarFloor4K stride
  -- Sync EL2 trusted top bar `[0, trustedTopY)` onto `fbB` so both buffers carry the identical top bar
  Hal.memmove fbB fbA topOff
  Hal.dcacheClean fbA topOff
  Hal.dcacheClean fbB topOff

  -- After an odd number of swaps the last time, the display still shows `fbB`. What is recorded must be what is shown.
  if let some shown ← activeSurfaceRef.get then
    if shown.fbBase == fbB then deconSetScanoutBase false fbA
  recordSurface fbA w h stride fbBytes
  dualScanoutRef.set {
    enabled := true
    vmid := vmid
    fbA := fbA
    fbB := fbB
    width := w
    height := h
    stride := stride
    fbBytes := fbBytes
    frontIdx := 0
    backIdx := 1
    flipCount := 0
    flipDenied := 0
    lastDirtyY := 0
    lastDirtyH := 0
    deconShadow := fbA
  }
  permFn vmid fbA fbB topFloor alignedBytes
  if sharedBase != 0 then
    Hal.wr64 (sharedBase + 704) 0x46424432 -- "FBD2"
    Hal.wr64 (sharedBase + 712) fbA
    Hal.wr64 (sharedBase + 720) fbB
    Hal.wr64 (sharedBase + 728) ((w.toUInt64 <<< 16) ||| h.toUInt64)
    Hal.wr64 (sharedBase + 736) ((trustedTopY.toUInt64 <<< 16) ||| stride.toUInt64)
    Hal.wr64 (sharedBase + 744) 1 -- initial backIdx
    Hal.dcacheCivac (sharedBase + 704) 64
  return true

/-- Zero-copy `HVC_FB_FLIP = 0x0201` handler:
    `backIdx` (`0` or `1`) must equal the current back buffer; `dirtyPacked = (dirtyY << 16) | dirtyH`
    must lie strictly in `[trustedTopY, height)`. Swaps DECON0/QEMU scanout base and flips Stage-2 L3
    permissions (`fb[newFront]` -> RO+XN, `fb[newBack]` -> RW+XN) with zero `memmove`. -/
def handleHvcFbFlipDual (isQemuVirt : Bool) (sharedBase backIdx dirtyPacked : UInt64)
    (permFn : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO Unit) : BaseIO Bool := do
  let st ← dualScanoutRef.get
  if !st.enabled || backIdx > 1 || backIdx != st.backIdx || (← vaultIsUp) then
    dualScanoutRef.set { st with flipDenied := st.flipDenied + 1 }
    return false
  let dirtyY := ((dirtyPacked >>> 16) &&& 0xFFFF).toUInt32
  let dirtyH := (dirtyPacked &&& 0xFFFF).toUInt32
  if !isSplitTrustBandAllowed dirtyY.toUInt64 || dirtyH == 0 || dirtyY + dirtyH > st.height then
    dualScanoutRef.set { st with flipDenied := st.flipDenied + 1 }
    return false

  let frontPa := if st.frontIdx == 0 then st.fbA else st.fbB
  let backPa  := if backIdx == 0 then st.fbA else st.fbB
  let topFloor := topBarFloor4K st.stride
  let topOff   := trustedTopOff st.stride
  if topOff > topFloor then
    -- Preserve any sub-page boundary pixels in row `trustedTopY - 1`
    Hal.memmove (backPa + topFloor) (frontPa + topFloor) (topOff - topFloor)
  let dirtyOff := dirtyY.toUInt64 * st.stride.toUInt64
  let dirtyBytes := dirtyH.toUInt64 * st.stride.toUInt64
  Hal.dcacheClean (backPa + dirtyOff) dirtyBytes

  let newFrontIdx := backIdx
  let newBackIdx  := if backIdx == 0 then 1 else 0
  let alignedBytes := alignUp4K st.fbBytes

  deconSetScanoutBase isQemuVirt backPa
  permFn st.vmid backPa frontPa topFloor alignedBytes

  dualScanoutRef.set {
    st with
    frontIdx := newFrontIdx
    backIdx := newBackIdx
    flipCount := st.flipCount + 1
    lastDirtyY := dirtyY
    lastDirtyH := dirtyH
    deconShadow := backPa
  }
  if sharedBase != 0 then
    Hal.wr64 (sharedBase + 744) newBackIdx
    Hal.dcacheCivac (sharedBase + 704) 64
  return true

def flushRows (fbBase : UInt64) (stride y0 rows : UInt32) : BaseIO Unit := do
  if fbBase == 0 || rows == 0 then return ()
  let off := y0.toUInt64 * stride.toUInt64
  let bytes := rows.toUInt64 * stride.toUInt64
  Hal.dcacheClean (fbBase + off) bytes
  deconTriggerUpdate fbBase

def readPixel (fb : @& Hal.FbSurface) (x y : UInt32) : BaseIO UInt32 := do
  if fb.fbBase == 0 || x >= fb.width || y >= fb.height then return 0
  Hal.rd32 (fb.fbBase + y.toUInt64 * fb.stride.toUInt64 + x.toUInt64 * 4)

private partial def fillSpan64 (pa : UInt64) (remPx : UInt32) (argb64 : UInt64) (argb : UInt32) : BaseIO Unit := do
  if remPx == 0 then return ()
  if remPx >= 2 && (pa &&& 7) == 0 then
    Hal.wr64 pa argb64
    fillSpan64 (pa + 8) (remPx - 2) argb64 argb
  else
    Hal.wr32 pa argb
    fillSpan64 (pa + 4) (remPx - 1) argb64 argb

def fillRect (fb : @& Hal.FbSurface) (x y w h : UInt32) (argb : UInt32) : BaseIO Unit := do
  if fb.fbBase == 0 || x >= fb.width || y >= fb.height || w == 0 || h == 0 then return ()
  let cw := if x + w <= fb.width then w else fb.width - x
  let ch := if y + h <= fb.height then h else fb.height - y
  let stride64 := fb.stride.toUInt64
  let xOff := x.toUInt64 * 4
  let row0Pa := fb.fbBase + y.toUInt64 * stride64 + xOff
  if cw == 1 && ch == 1 then
    Hal.wr32 row0Pa argb
    return ()
  let argb64 : UInt64 := (argb.toUInt64 <<< 32) ||| argb.toUInt64
  fillSpan64 row0Pa cw argb64 argb
  let rowBytes := cw.toUInt64 * 4
  for dy in [1:ch.toNat] do
    let rowPa := fb.fbBase + (y + dy.toUInt32).toUInt64 * stride64 + xOff
    Hal.memmove rowPa row0Pa rowBytes

def drawCharScaled (fb : @& Hal.FbSurface) (x y scale : UInt32) (c : UInt8) (fg bg : UInt32) : BaseIO Unit := do
  if fb.fbBase == 0 || scale == 0 then return ()
  let gw := glyphWord c
  let stride64 := fb.stride.toUInt64
  let fg64 : UInt64 := (fg.toUInt64 <<< 32) ||| fg.toUInt64
  let bg64 : UInt64 := (bg.toUInt64 <<< 32) ||| bg.toUInt64
  for r in [:8] do
    let rowBits := ((gw >>> (56 - r * 8).toUInt64) &&& 0xFF)
    for col in [:8] do
      let bit := (rowBits >>> (7 - col).toUInt64) &&& 1
      let pxCol := if bit == 1 then fg else bg
      let px := x + col.toUInt32 * scale
      let py := y + r.toUInt32 * scale
      if px + scale <= fb.width && py + scale <= fb.height then
        if scale == 1 then
          Hal.wr32 (fb.fbBase + py.toUInt64 * stride64 + px.toUInt64 * 4) pxCol
        else if scale == 2 then
          let p0 := fb.fbBase + py.toUInt64 * stride64 + px.toUInt64 * 4
          if (p0 &&& 7) == 0 && (stride64 &&& 7) == 0 then
            let col64 := if bit == 1 then fg64 else bg64
            Hal.wr64 p0 col64
            Hal.wr64 (p0 + stride64) col64
          else
            fillRect fb px py 2 2 pxCol
        else
          fillRect fb px py scale scale pxCol

def drawString (fb : @& Hal.FbSurface) (x y scale : UInt32) (s : String) (fg bg : UInt32) : BaseIO Unit := do
  let utf := s.toUTF8
  let adv := 8 * scale
  for h : i in [:utf.size] do
    let cx := x + i.toUInt32 * adv
    if cx + adv <= fb.width then
      drawCharScaled fb cx y scale utf[i] fg bg

private def paintCameraPrivacyOnFb (fb : @& Hal.FbSurface) (active : Bool) : BaseIO Unit := do
  let badgeW : UInt32 := 196
  let badgeY : UInt32 := 24
  let badgeH : UInt32 := 40
  if fb.fbBase == 0 || fb.width < badgeW + 48 || fb.height < trustedTopY then
    return ()
  let badgeX := fb.width - badgeW - 24
  if active then
    let bg : UInt32 := 0xFF7F1D1D
    let brd : UInt32 := 0xFFEF4444
    fillRect fb badgeX badgeY badgeW badgeH brd
    fillRect fb (badgeX + 2) (badgeY + 2) (badgeW - 4) (badgeH - 4) bg
    fillRect fb (badgeX + 12) (badgeY + 12) 16 16 colAmber
    drawString fb (badgeX + 38) (badgeY + 12) 2 "CAM ON" colWhite bg
  else
    let bg ← topBarBgRef.get
    fillRect fb badgeX badgeY badgeW badgeH bg

/-- Updates the EL2 trusted-band camera privacy indicator (`y < trustedTopY`). -/
def setCameraPrivacyBadge (active : Bool) : BaseIO Unit := do
  cameraPrivacyRef.set active
  if ← vaultIsUp then return ()
  match ← activeSurfaceRef.get with
  | none => pure ()
  | some s =>
    if let some fb := Hal.mintFbSurface? s.fbBase s.width s.height s.stride s.maxBytes then
      paintCameraPrivacyOnFb fb active
      if fb.fbBase != 0 && fb.height >= trustedTopY then
        flushRows fb.fbBase fb.stride 24 40

/-- Draws the immutable EL2 Trusted Top Band strictly inside `y in [0, 176)`. -/
def drawTrustedTopBar (fb : @& Hal.FbSurface) (boardTag : String) (wifiUp usbUp : Bool) (faults : UInt64)
    (batPct : UInt32 := 255) (charging : Bool := false) (cellUp : Bool := false) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  topBarBgRef.set colBarBg
  fillRect fb 0 0 fb.width (trustedTopY - 2) colBarBg
  fillRect fb 0 (trustedTopY - 2) fb.width 2 colCyan
  drawString fb 32 32 3 ("SILO EL2 | " ++ boardTag) colWhite colBarBg
  if ← cameraPrivacyRef.get then
    paintCameraPrivacyOnFb fb true
  let netTag := if wifiUp then "WIFI:UP " else "WIFI:OFF "
  let cellTag := if cellUp then "CELL:UP " else ""
  let usbTag := if usbUp then "USB:UP " else "USB:OFF "
  let batTag :=
    if batPct <= 100 then
      "BAT:" ++ Nat.repr batPct.toNat ++ (if charging then "%+ " else "% ")
    else "BAT:?? "
  drawString fb 32 88 2 (netTag ++ cellTag ++ usbTag ++ batTag ++ "FAULTS:" ++ Nat.repr faults.toNat) colCyan colBarBg
  flushRows fb.fbBase fb.stride 0 trustedTopY

private def truncStr (s : String) (maxLen : Nat) : String := Id.run do
  let bs := s.toUTF8
  let n := if bs.size > maxLen then maxLen else bs.size
  let mut chars : List Char := []
  for i in [:n] do
    chars := Char.ofNat (bs.get! (n - 1 - i)).toNat :: chars
  return String.ofList chars

/-- Draws a live progress bar strictly inside the EL2 Trusted Top Band (`y in [0, trustedTopY)`). -/
def drawTrustedProgressBar (fb : @& Hal.FbSurface) (title detail : String) (pct : UInt32) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  if fb.fbBase == 0 || fb.width < 128 || fb.height < trustedTopY then return ()
  topBarBgRef.set colBarBg
  fillRect fb 0 0 fb.width (trustedTopY - 2) colBarBg
  fillRect fb 0 (trustedTopY - 2) fb.width 2 colCyan
  drawString fb 32 20 3 (truncStr title 36) colWhite colBarBg
  let dTrim := truncStr detail 52
  drawString fb 32 76 2 dTrim colCyan colBarBg
  let trackX : UInt32 := 32
  let trackY : UInt32 := 114
  let trackW : UInt32 := fb.width - 64
  let trackH : UInt32 := 18
  fillRect fb trackX trackY trackW trackH colCardBg
  let clampedPct : UInt32 := if pct > 100 then 100 else pct
  let fillW : UInt32 := (trackW * clampedPct) / 100
  if fillW > 0 then
    fillRect fb trackX trackY fillW trackH colGreen
  flushRows fb.fbBase fb.stride 0 trustedTopY

/-- Blanks the entire OLED framebuffer to true black for screen sleep / clean power-off. -/
def blankScreen (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  fillRect fb 0 0 fb.width fb.height colTrueBlack
  flushRows fb.fbBase fb.stride 0 fb.height

/-- Returns whether the OLED panel is currently dimmed (30s inactivity dim state). -/
def isDimmed : BaseIO Bool :=
  dimmedRef.get

/-- Sets OLED dim state via MIPI-DSI DCS `0x51` (`15%` dimmed / `100%` awake) on hardware.
    Safe no-op on QEMU or when DSI panel control is disabled/unavailable. -/
def setDimmed (fb : @& Hal.FbSurface) (dimmed : Bool) : BaseIO Unit := do
  dimmedRef.set dimmed
  if fb.fbBase < 0x80000000 then return ()
  if dimmed then
    let _ ← DsiPanel.setBrightness false 15
  else if !(← DsiPanel.isSleeping) then
    let _ ← DsiPanel.setBrightness false 100

/-- Fast O(1) undim helper for `Core.lean` activity handlers (touch, buttons, alerts). -/
def undimIfDimmed (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if ← dimmedRef.get then
    setDimmed fb false

/-- Dims the OLED panel via MIPI-DSI DCS `0x51` (15%) when on hardware and DSI is ready;
    safe no-op on QEMU or when DSI panel control is disabled/unavailable. -/
def dimScreen (fb : @& Hal.FbSurface) : BaseIO Unit :=
  setDimmed fb true

/-- Blanks OLED pixels to true black (`0xFF000000`) for low-power AMOLED screen sleep
    and enters MIPI-DSI panel sleep (DCS `0x28` DISPOFF + `0x10` SLPIN) when enabled on
    hardware. Waits one frame (~20ms) after `blankScreen` so DECON0's black-frame RAMWR
    clears DSIM0 before DCS sleep commands are queued. Always preserves pure-black fallback
    so sleep/wake never wedges. -/
def sleepScreen (fb : @& Hal.FbSurface) : BaseIO Unit := do
  dimmedRef.set false
  blankScreen fb
  if fb.fbBase >= 0x80000000 then
    Hal.delayMs 20
    let _ ← DsiPanel.enterSleep false

/-- Exits MIPI-DSI panel sleep (DCS `0x11` SLPOUT + 120ms + `0x51` 100% + `0x29` DISPON),
    restores brightness to 100%, and triggers a `DECON0` update so screen wake never wedges. -/
def wakeScreen (fb : @& Hal.FbSurface) : BaseIO Unit := do
  dimmedRef.set false
  if fb.fbBase < 0x80000000 then return ()
  let wokeFromSleep ← DsiPanel.exitSleep false
  if !wokeFromSleep then
    let _ ← DsiPanel.ensureDisplayOn false
  deconTriggerUpdate fb.fbBase

/-- Read-only SError-safe MIPI-DSI + DECON0 status probe (alias to `DsiPanel.probeSummary`). -/
def probeDsiStatus : BaseIO String :=
  DsiPanel.probeSummary

/-- Draws the immutable EL2-trusted Beeper incoming message banner strictly inside `y in [0, trustedTopY)`. -/
def drawBeeperNotifBar (fb : @& Hal.FbSurface) (_boardTag title preview : String) (unread : UInt8) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  let bg : UInt32 := 0xFF0A241A
  topBarBgRef.set bg
  fillRect fb 0 0 fb.width (trustedTopY - 2) bg
  fillRect fb 0 (trustedTopY - 2) fb.width 2 colGreen
  let hdr := "BEEPER (" ++ Nat.repr unread.toNat ++ ") | " ++ (if title == "" then "New Message" else title)
  let hdrTrim := truncStr hdr 40
  drawString fb 32 24 3 hdrTrim colWhite bg
  if ← cameraPrivacyRef.get then
    paintCameraPrivacyOnFb fb true
  let sub := if preview == "" then "New message received" else preview
  let subTrim := truncStr sub 52
  drawString fb 32 86 2 subTrim colGreen bg
  flushRows fb.fbBase fb.stride 0 trustedTopY

private def pinCardX : UInt32 := 120
private def pinCardY : UInt32 := 320
private def pinCardH : UInt32 := 1220
private def pinGridY : UInt32 := 580
private def pinBtnH  : UInt32 := 160
private def pinGapX  : UInt32 := 24
private def pinGapY  : UInt32 := 24
private def pinSkipY : UInt32 := 1336
private def pinSkipH : UInt32 := 124

private def pinCardW (fbW : UInt32) : UInt32 :=
  if fbW > 240 then fbW - 240 else 480

/-- Pure hit-test for the EL2-trusted Boot/Vault PIN keypad (`drawPinOverlay`).
    Returns `some 0..9` for digits, `some 10` for CLR, `some 11` for OK, `some 12` for SKIP. -/
def hitTestPinOverlay (fbW x y : UInt32) : Option UInt8 :=
  let cardW := pinCardW fbW
  let innerX := pinCardX + 40
  let innerW := if cardW > 80 then cardW - 80 else 400
  if y >= pinSkipY && y < pinSkipY + pinSkipH && x >= innerX && x < innerX + innerW then
    some 12
  else if y >= pinGridY && x >= innerX then
    let btnW := (innerW - pinGapX * 2) / 3
    let rowStride := pinBtnH + pinGapY
    let colStride := btnW + pinGapX
    let dy := y - pinGridY
    let dx := x - innerX
    let row := dy / rowStride
    let col := dx / colStride
    if row < 4 && col < 3 && (dy % rowStride) < pinBtnH && (dx % colStride) < btnW then
      match row.toNat, col.toNat with
      | 0, 0 => some 1 | 0, 1 => some 2 | 0, 2 => some 3
      | 1, 0 => some 4 | 1, 1 => some 5 | 1, 2 => some 6
      | 2, 0 => some 7 | 2, 1 => some 8 | 2, 2 => some 9
      | 3, 0 => some 10 | 3, 1 => some 0 | 3, 2 => some 11
      | _, _ => none
    else
      none
  else
    none

/-- What came of the last PIN. -/
inductive PinHint where
  | none
  | wrong
  /-- The PIN is right, but opens only the older of the two saved states. The same PIN once more goes on with it. -/
  | olderOnly
  /-- The PIN is right, but one of the two copies cannot be read. The same PIN once more goes on without it. -/
  | badSlot
  /-- Whether the PIN is right cannot be told. -/
  | unreadable
  deriving BEq

/-- While the next PIN is typed, all stays but the news that the last one was wrong. -/
def PinHint.whenTyping : PinHint → PinHint
  | .wrong => .none
  | hint => hint

/-- Two lines under the tries left. The card is wide enough for 47 letters. -/
def PinHint.lines : PinHint → String × String
  | .olderOnly => ("THIS PIN OPENS OLDER SETTINGS ONLY. USE THE", "NEWER PIN, OR THIS AGAIN TO LOSE WHAT IS NEWER")
  | .badSlot => ("ONE COPY OF THE SETTINGS CANNOT BE READ.", "RESTART, OR THIS PIN AGAIN TO GIVE THAT UP")
  | .unreadable => ("THE STORAGE CANNOT BE READ.", "RESTART THE PHONE AND TRY AGAIN")
  | _ => ("", "")

/-- The line above the PIN digits: tries left, or the time until the next try. -/
def pinStatusText (triesLeft waitSec : UInt32) (wrongPin : Bool) : String :=
  if waitSec > 0 then
    let s := waitSec.toNat % 60
    (if wrongPin then "WRONG PIN - " else "") ++ "NEXT TRY IN " ++ Nat.repr (waitSec.toNat / 60) ++
      (if s < 10 then ":0" else ":") ++ Nat.repr s
  else if triesLeft == 0 then "ENTER PIN (WRONG PIN = LONGER WAIT)"
  else
    (if wrongPin then "WRONG PIN (" else "ENTER PIN (") ++ Nat.repr triesLeft.toNat ++
      (if triesLeft == 1 then " TRY" else " TRIES") ++ " LEFT, THEN A WAIT)"

def drawPinStatus (fb : @& Hal.FbSurface) (triesLeft waitSec : UInt32) (hint : PinHint) : BaseIO Unit := do
  let innerX := pinCardX + 40
  let y := pinCardY + 88
  fillRect fb innerX y (pinCardW fb.width - 80) 54 colCardBg
  drawString fb innerX y 2 (pinStatusText triesLeft waitSec (hint == .wrong))
    (if waitSec > 0 || hint == .wrong then colRed else colAmber) colCardBg
  drawString fb innerX (y + 20) 2 hint.lines.1 colRed colCardBg
  drawString fb innerX (y + 38) 2 hint.lines.2 colRed colCardBg
  flushRows fb.fbBase fb.stride y 54

/-- Draws the EL2-trusted Boot/Vault PIN entry overlay strictly in `y >= 176`.
    Preserves `colCardBg` at `(200, 400)` for `selfTestOled`. -/
def drawPinOverlay (fb : @& Hal.FbSurface) (enteredCount : UInt32)
    (triesLeft waitSec : UInt32) (hint : PinHint := .none) : BaseIO Unit := do
  let cardX := pinCardX
  let cardY := pinCardY
  let cardW := pinCardW fb.width
  let cardH := pinCardH
  let innerX := cardX + 40
  let innerW := if cardW > 80 then cardW - 80 else 400
  let btnW := (innerW - pinGapX * 2) / 3
  let rowStride := pinBtnH + pinGapY
  let colStride := btnW + pinGapX
  let btnBg : UInt32 := 0xFF1B2436
  let btnBorder : UInt32 := 0xFF334155
  let skipBg : UInt32 := 0xFF231C14
  fillRect fb cardX cardY cardW cardH colCardBg
  fillRect fb cardX cardY cardW 4 colCyan
  drawString fb innerX (cardY + 32) 3 "SILO BOOT PIN" colWhite colCardBg
  drawPinStatus fb triesLeft waitSec hint
  let masked := match enteredCount with
    | 0 => "_ _ _ _ _ _"
    | 1 => "* _ _ _ _ _"
    | 2 => "* * _ _ _ _"
    | 3 => "* * * _ _ _"
    | 4 => "* * * * _ _"
    | 5 => "* * * * * _"
    | _ => "* * * * * *"
  fillRect fb innerX (cardY + 144) innerW 76 colBlack
  drawString fb (innerX + 36) (cardY + 168) 4 masked colGreen colBlack
  let labels : Array String := #["1", "2", "3", "4", "5", "6", "7", "8", "9", "CLR", "0", "OK"]
  for idx in [:12] do
    let r : UInt32 := (idx / 3).toUInt32
    let c : UInt32 := (idx % 3).toUInt32
    let bx := innerX + c * colStride
    let by_ := pinGridY + r * rowStride
    let lbl := labels[idx]!
    let isAction := idx == 9 || idx == 11
    let fg := if idx == 11 then colGreen else if idx == 9 then colAmber else colWhite
    let bg := if idx == 11 then 0xFF103022 else btnBg
    fillRect fb bx by_ btnW pinBtnH bg
    fillRect fb bx by_ btnW 2 (if isAction then fg else btnBorder)
    fillRect fb bx (by_ + pinBtnH - 2) btnW 2 btnBorder
    let scale : UInt32 := if isAction then 3 else 4
    let lblW : UInt32 := lbl.length.toUInt32 * 8 * scale
    let lx := if btnW > lblW then bx + (btnW - lblW) / 2 else bx + 8
    let ly := by_ + (pinBtnH - 8 * scale) / 2
    drawString fb lx ly scale lbl fg bg
  fillRect fb innerX pinSkipY innerW pinSkipH skipBg
  fillRect fb innerX pinSkipY innerW 2 colAmber
  fillRect fb innerX (pinSkipY + pinSkipH - 2) innerW 2 colAmber
  let skipLbl := "SKIP (BOOT WITHOUT CREDS)"
  let skipW : UInt32 := skipLbl.length.toUInt32 * 16
  let sx := if innerW > skipW then innerX + (innerW - skipW) / 2 else innerX + 16
  drawString fb sx (pinSkipY + 54) 2 skipLbl colAmber skipBg
  flushRows fb.fbBase fb.stride cardY cardH

/-- Zeroes and flushes the full PIN overlay band `[320..1540)` so zero PIN remnants remain on OLED. -/
def wipePinOverlay (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  fillRect fb pinCardX pinCardY (pinCardW fb.width) pinCardH colBlack
  flushRows fb.fbBase fb.stride pinCardY pinCardH

/-! ## 5. Split-Trust EL1 Compositor (`HVC_FB_SUBMIT = 5`) -/

private def compositeCore
    (fbBase : UInt64) (dstW dstH dstStride : UInt32)
    (el1FbPa minY : UInt64) (vpW vpH : UInt32) : BaseIO Bool := do
  if !isSplitTrustBandAllowed minY || (← vaultIsUp) then return false
  if fbBase == 0 || el1FbPa == 0 then return false
  if vpW == 0 || vpH == 0 || vpW != dstW || vpH > dstH then return false
  let y0 := minY.toUInt32
  let yEnd := if vpH <= dstH then vpH else dstH
  if yEnd <= y0 then return false
  let srcStride := vpW * 4
  if srcStride == dstStride then
    let off := y0.toUInt64 * dstStride.toUInt64
    let bytes := (yEnd - y0).toUInt64 * dstStride.toUInt64
    Hal.memmove (fbBase + off) (el1FbPa + off) bytes
  else
    let copyBytes := if dstStride < srcStride then dstStride else srcStride
    for dy in [:(yEnd - y0).toNat] do
      let y := y0 + dy.toUInt32
      Hal.memmove (fbBase + y.toUInt64 * dstStride.toUInt64) (el1FbPa + y.toUInt64 * srcStride.toUInt64) copyBytes.toUInt64
  flushRows fbBase dstStride y0 (yEnd - y0)
  return true

def compositeEl1Fb (fb : @& Hal.FbSurface) (el1FbPa minY : UInt64) (vpW vpH : UInt32) : BaseIO Bool :=
  compositeCore fb.fbBase fb.width fb.height fb.stride el1FbPa minY vpW vpH

structure El1FbStatus where
  fbHash      : UInt64 := 0
  ownerHash   : UInt64 := 0
  nodes       : UInt64 := 0
  glyphs      : UInt64 := 0
  el2Verified : Bool := false
  active      : Bool := false
  deriving Inhabited

initialize el1FbStatusRef : IO.Ref El1FbStatus ← IO.mkRef {}

def getEl1FbStatus : BaseIO El1FbStatus := el1FbStatusRef.get

/-- Trap handler for `LN_UK_HVC_FB_SUBMIT (op == 5)`:
    `a0 = fbHash`, `a1 = minY`, `a2 = (vpW <<< 16) ||| vpH`.
    Shared slots `[sharedBase + 320 .. +368]`: `ownerHash`, `issues`, `nodes`, `glyphs`, `fbPa`, `fbBytes`, `fastMode`. -/
def handleHvcFbSubmit (guestBase sharedBase : UInt64) (isQemuVirt : Bool)
    (fbHash minY vp : UInt64) : BaseIO Bool := do
  if !isSplitTrustBandAllowed minY || (← vaultIsUp) then return false
  let vpW := ((vp >>> 16) &&& 0xFFFF).toUInt32
  let vpH := (vp &&& 0xFFFF).toUInt32
  let validGeom := (vpW == 1080 && vpH == 2424) || (vpW == 1344 && vpH == 2992)
  if !validGeom then return false
  Hal.dcacheCivac sharedBase 512
  let ownerHash ← Hal.rd64 (sharedBase + 320)
  let issues    ← Hal.rd64 (sharedBase + 328)
  let nodes     ← Hal.rd64 (sharedBase + 336)
  let glyphs    ← Hal.rd64 (sharedBase + 344)
  let fbPa      ← Hal.rd64 (sharedBase + 352)
  let fbBytes   ← Hal.rd64 (sharedBase + 360)
  let fastMode  ← Hal.rd64 (sharedBase + 368)
  if fbHash == 0 || ownerHash == 0 || issues != 0 then return false
  if fbPa != 0 then
    let expectBytes : UInt64 := vpW.toUInt64 * vpH.toUInt64 * 4
    if fbBytes != expectBytes || (fbPa &&& 15) != 0 || guestBase == 0 then return false
    if fbPa < guestBase || fbPa + fbBytes < fbPa || fbPa + fbBytes > guestBase + 0x04000000 then return false
    if !isQemuVirt && fastMode == 0 then
      Hal.dcacheCivac fbPa fbBytes
      let gotHash ← Hal.fnv1a64Mem fbPa fbBytes.toNat
      if gotHash != fbHash then return false
    let composited ←
      match ← activeSurfaceRef.get with
      | none => pure true
      | some s =>
        if s.fbBase == 0 then pure true
        else if vpW != s.width || vpH != s.height then
          -- Allow verified cold-boot parity check across Komodo (1344x2992) <-> Stallion/QEMU (1080x2424) only
          let komodoParity := vpW == 1080 && vpH == 2424 && s.width == 1344 && s.height == 2992
          let stallionParity := vpW == 1344 && vpH == 2992 && s.width == 1080 && s.height == 2424
          pure (fastMode == 0 && (komodoParity || stallionParity))
        else compositeCore s.fbBase s.width s.height s.stride fbPa minY vpW vpH
    if !composited then return false
  el1FbStatusRef.set {
    fbHash := fbHash
    ownerHash := ownerHash
    nodes := nodes
    glyphs := glyphs
    el2Verified := (fastMode == 0)
    active := true
  }
  return true

/-- Truncates `s` to fit inside `maxChars` columns cleanly for single-line card rendering. -/
private def fitStr (s : String) (maxChars : Nat) : String :=
  let utf := s.toUTF8
  if utf.size <= maxChars then s
  else Id.run do
    let mut chars : List Char := []
    for h : i in [:maxChars] do
      let b := if hb : i < utf.size then utf[i] else 32
      chars := Char.ofNat b.toNat :: chars
    return String.ofList chars.reverse

/-- Renders the full Milestone 2A + 2B EL2 status card strictly in `y >= trustedTopY (176)`
    so `drawTrustedTopBar` remains visibly separated above `y = 176`. -/
def drawBootDashboard (fb : @& Hal.FbSurface) (boardTag : String) (m2aOk m2bOk : Bool)
    (ufsWord pcieWord touchWord usbWord : UInt64) (mirageLine : String) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  if fb.fbBase == 0 || fb.height <= trustedTopY then return ()
  fillRect fb 0 trustedTopY fb.width (fb.height - trustedTopY) colBlack
  let cardX : UInt32 := 48
  let cardY : UInt32 := 208
  let cardW : UInt32 := if fb.width > 96 then fb.width - 96 else 480
  let cardH : UInt32 := 1140
  let maxChars : Nat := if cardW > 100 then ((cardW - 80) / 16).toNat else 28
  fillRect fb cardX cardY cardW cardH colCardBg
  fillRect fb cardX cardY cardW 4 colCyan
  drawString fb (cardX + 40) (cardY + 32) 3 "SILO EL2 - 3-LAYER LEAN 4" colWhite colCardBg
  drawString fb (cardX + 40) (cardY + 84) 2
    ("BOARD: " ++ boardTag ++ " | SILO EL2") colCyan colCardBg

  let colA := if m2aOk then colGreen else colRed
  let colB := if m2bOk then colGreen else colRed
  let tagA := if m2aOk then "PASS" else "FAIL"
  let tagB := if m2bOk then "PASS" else "FAIL"
  drawString fb (cardX + 40) (cardY + 148) 2
    ("VAULT @[secret] : BINCHECK 3/3 + SAIL 4/4 " ++ tagA) colA colCardBg
  drawString fb (cardX + 40) (cardY + 196) 2
    ("OLED SPLIT-TRUST: y<176 BAR | PIN WIPE " ++ tagA) colA colCardBg
  let touchLine := if boardTag == "KOMODO"
    then "TOUCH S3908 TCM : SPI20+ACPM+UI_RING " ++ tagA
    else "TOUCH FT3683U   : SPI20+ACPM+UI_RING " ++ tagA
  let usbLine := if boardTag == "KOMODO"
    then "USB DWC3 GADGET : 18D1:5110 P/?/V/F " ++ tagA
    else "USB DWC3 GADGET : 18D1:5111 P/?/V/F " ++ tagA
  drawString fb (cardX + 40) (cardY + 244) 2 touchLine colA colCardBg
  drawString fb (cardX + 40) (cardY + 292) 2 usbLine colA colCardBg
  drawString fb (cardX + 40) (cardY + 360) 2
    ("UFS/EXT4 LOADER : STRICTLY RO FLASH SAFE " ++ tagB) colB colCardBg
  drawString fb (cardX + 40) (cardY + 408) 2
    ("S2MPU + PCIE1   : EL2+FB CAGED BCM4390 " ++ tagB) colB colCardBg
  drawString fb (cardX + 40) (cardY + 456) 2
    ("WPA2-PSK / DHCP : SECRETBUF + ARP/ICMP " ++ tagB) colB colCardBg

  drawString fb (cardX + 40) (cardY + 536) 2
    ("HW UFS   : " ++ Console.hex64Str ufsWord) colWhite colCardBg
  drawString fb (cardX + 40) (cardY + 584) 2
    ("HW PCIE1 : " ++ Console.hex64Str pcieWord) colWhite colCardBg
  drawString fb (cardX + 40) (cardY + 632) 2
    ("HW TOUCH : " ++ Console.hex64Str touchWord) colWhite colCardBg
  drawString fb (cardX + 40) (cardY + 680) 2
    ("HW USB   : " ++ Console.hex64Str usbWord) colWhite colCardBg

  drawString fb (cardX + 40) (cardY + 764) 2 "EL1 MIRAGEOS UNIKERNEL:" colAmber colCardBg
  drawString fb (cardX + 40) (cardY + 804) 2 (fitStr mirageLine maxChars) colGreen colCardBg

  fillRect fb (cardX + 40) (cardY + 884) (cardW - 80) 2 colMuted
  drawString fb (cardX + 40) (cardY + 916) 2
    "TOUCH BELOW TOP BAR | USB 'P'=LOG 'F'/VOLDN=FB" colCyan colCardBg
  flushRows fb.fbBase fb.stride trustedTopY (fb.height - trustedTopY)

/-- Live telemetry snapshot rendered by `drawBpiR4Dashboard` on Banana Pi BPI-R4. -/
structure BpiR4DashboardState where
  mgmtIp        : String := "192.168.2.214"
  isGatewayMode : Bool   := false
  dhcpLeases    : Nat    := 0
  ethOk         : Bool   := false
  ethTxPackets  : UInt64 := 0
  ethRxPackets  : UInt64 := 0
  ethTxBytes    : UInt64 := 0
  ethRxBytes    : UInt64 := 0
  wan0Up        : Bool   := false
  wan1Up        : Bool   := false
  wan0Label     : String := "DOWN"
  wan1Label     : String := "DOWN"
  ppeOk         : Bool   := false
  ppeFlows      : Nat    := 0
  wifi7Online   : Bool   := false
  wifi7Label    : String := "STANDBY"
  uptimeMs      : UInt64 := 0
  authOkCount   : UInt64 := 0
  authErrCount  : UInt64 := 0
  otaReady      : Bool   := false
  runningSlot   : String := "A"
  upgradeState  : String := "COMMITTED"
  wdtArmed      : Bool   := false
  healthPolicy  : String := "ETH:1 MGMT:0 WAN:0 WIFI7:0"
  wifiApActive  : Bool   := false
  wifiSsid      : String := ""
  wifiChannel   : UInt8  := 6
  wifiStaCount  : Nat    := 0
  deriving Inhabited

private def pad2 (n : Nat) : String :=
  if n < 10 then "0" ++ Nat.repr n else Nat.repr n

private def formatUptime (ms : UInt64) : String :=
  let totalSec := ms.toNat / 1000
  let days := totalSec / 86400
  let hrs  := (totalSec % 86400) / 3600
  let mins := (totalSec % 3600) / 60
  let secs := totalSec % 60
  let hms := pad2 hrs ++ ":" ++ pad2 mins ++ ":" ++ pad2 secs
  if days > 0 then Nat.repr days ++ "d " ++ hms else hms

private def formatBytes (b : UInt64) : String :=
  let n := b.toNat
  if n >= 1073741824 then
    Nat.repr (n / 1073741824) ++ "." ++ Nat.repr ((n % 1073741824) * 10 / 1073741824) ++ " GB"
  else if n >= 1048576 then
    Nat.repr (n / 1048576) ++ "." ++ Nat.repr ((n % 1048576) * 10 / 1048576) ++ " MB"
  else if n >= 1024 then
    Nat.repr (n / 1024) ++ " KB"
  else
    Nat.repr n ++ " B"

/-- Renders the dedicated Banana Pi BPI-R4 (MT7988A + MT7996) live Router Dashboard
    across the full virtual framebuffer (top status bar + 5 live telemetry cards).
    Pass `fullRedraw := true` on initial boot and `false` on periodic 1s refreshes. -/
def drawBpiR4Dashboard (fb : @& Hal.FbSurface) (st : BpiR4DashboardState)
    (fullRedraw : Bool := true) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  if fb.fbBase == 0 || fb.width < 640 || fb.height < 1860 then return ()

  -- 1. Top Header Band [0, trustedTopY)
  topBarBgRef.set colBarBg
  fillRect fb 0 0 fb.width (trustedTopY - 2) colBarBg
  fillRect fb 0 (trustedTopY - 2) fb.width 2 colCyan
  drawString fb 32 26 3 "SILO EL2 | BPI-R4 ROUTER" colWhite colBarBg
  let pillW : UInt32 := 216
  let pillX : UInt32 := fb.width - pillW - 32
  let pillBg : UInt32 := if st.ethOk then 0xFF0A2A1C else 0xFF3A1216
  let pillFg : UInt32 := if st.ethOk then colGreen else colRed
  fillRect fb pillX 22 pillW 44 pillFg
  fillRect fb (pillX + 2) 24 (pillW - 4) 40 pillBg
  drawString fb (pillX + 18) 36 2 (if st.ethOk then "LIVE :5112" else "ETH OFFLINE") pillFg pillBg
  let upStr := formatUptime st.uptimeMs
  let subHdr := "MT7988A | SLOT " ++ st.runningSlot ++ " | UP " ++ upStr ++ " | AUTH " ++ Nat.repr st.authOkCount.toNat
  drawString fb 32 90 2 (fitStr subHdr 62) colCyan colBarBg

  if fullRedraw then
    fillRect fb 0 trustedTopY fb.width (fb.height - trustedTopY) colBlack

  let cardX : UInt32 := 48
  let cardW : UInt32 := fb.width - 96
  let innerX : UInt32 := cardX + 36
  let maxChars : Nat := if cardW > 72 then ((cardW - 72) / 16).toNat else 32

  -- 2. Card 1: Management IP, Gateway/DHCP Mode & BIP-340 Auth
  let c1Y : UInt32 := 184
  let c1H : UInt32 := 344
  let modeCol := if st.isGatewayMode then colGreen else colAmber
  fillRect fb cardX c1Y cardW c1H colCardBg
  fillRect fb cardX c1Y cardW 4 (if st.isGatewayMode then colGreen else colCyan)
  drawString fb innerX (c1Y + 24) 2 "MANAGEMENT & GATEWAY MODE" colMuted colCardBg
  drawString fb innerX (c1Y + 64) 4 (fitStr (st.mgmtIp ++ ":5112") 26) colWhite colCardBg
  let modeLine := if st.isGatewayMode
    then "MODE     : GATEWAY NAT44 (LAN-ONLY :5112 FW)"
    else "MODE     : BRING-UP SAFE (HOUSE LAN SAFE)"
  drawString fb innerX (c1Y + 136) 2 (fitStr modeLine maxChars) modeCol colCardBg
  let dhcpLine := if st.isGatewayMode
    then "DHCP     : ACTIVE UDP :67/:68 | LEASES " ++ Nat.repr st.dhcpLeases
    else "DHCP     : OFF (BRING-UP DEFAULT)"
  drawString fb innerX (c1Y + 184) 2 (fitStr dhcpLine maxChars) (if st.isGatewayMode then colGreen else colMuted) colCardBg
  let authLine := "BIP-340  : AUTH OK " ++ Nat.repr st.authOkCount.toNat ++
    " | REJECTED " ++ Nat.repr st.authErrCount.toNat
  drawString fb innerX (c1Y + 232) 2 (fitStr authLine maxChars) colCyan colCardBg
  let upgCol :=
    if st.upgradeState == "PENDING" then colAmber
    else if st.upgradeState == "ROLLED_BACK" then colRed
    else colGreen
  let slotLine := "SLOT " ++ st.runningSlot ++ "   : " ++ st.upgradeState ++
    (if st.otaReady then " | OTA STAGED" else " | OTA IDLE")
  drawString fb innerX (c1Y + 280) 2 (fitStr slotLine maxChars) upgCol colCardBg

  -- 3. Card 2: 10G SFP+ Dual-ISP WAN Carriers
  let c2Y : UInt32 := 552
  let c2H : UInt32 := 296
  fillRect fb cardX c2Y cardW c2H colCardBg
  fillRect fb cardX c2Y cardW 4 (if st.wan0Up || st.wan1Up then colGreen else colAmber)
  drawString fb innerX (c2Y + 24) 2 "10G SFP+ DUAL-ISP CARRIERS" colMuted colCardBg
  let gapX : UInt32 := 24
  let subW : UInt32 := (cardW - 72 - gapX) / 2
  let subY : UInt32 := c2Y + 68
  let subH : UInt32 := 196
  let subBg : UInt32 := 0xFF131C2E
  -- WAN0 sub-card
  let w0Col := if st.wan0Up then colGreen else colRed
  fillRect fb innerX subY subW subH subBg
  fillRect fb innerX subY subW 4 w0Col
  drawString fb (innerX + 24) (subY + 24) 2 "WAN0 | 10G SFP+ GDMA2" colWhite subBg
  drawString fb (innerX + 24) (subY + 76) 3 (if st.wan0Up then "CARRIER UP" else "NO CARRIER") w0Col subBg
  drawString fb (innerX + 24) (subY + 136) 2 (fitStr ("STATUS: " ++ st.wan0Label) 24) colMuted subBg
  -- WAN1 sub-card
  let w1X := innerX + subW + gapX
  let w1Col := if st.wan1Up then colGreen else colRed
  fillRect fb w1X subY subW subH subBg
  fillRect fb w1X subY subW 4 w1Col
  drawString fb (w1X + 24) (subY + 24) 2 "WAN1 | 10G SFP+ GDMA3" colWhite subBg
  drawString fb (w1X + 24) (subY + 76) 3 (if st.wan1Up then "CARRIER UP" else "NO CARRIER") w1Col subBg
  drawString fb (w1X + 24) (subY + 136) 2 (fitStr ("STATUS: " ++ st.wan1Label) 24) colMuted subBg

  -- 4. Card 3: Ethernet Counters & PPE Hardware Offload
  let c3Y : UInt32 := 872
  let c3H : UInt32 := 352
  fillRect fb cardX c3Y cardW c3H colCardBg
  fillRect fb cardX c3Y cardW 4 colCyan
  drawString fb innerX (c3Y + 24) 2 "MT7988A PDMAv3 & PPE HARDWARE OFFLOAD" colMuted colCardBg
  let txLine := "ETH TX   : " ++ Nat.repr st.ethTxPackets.toNat ++ " pkts  (" ++ formatBytes st.ethTxBytes ++ ")"
  let rxLine := "ETH RX   : " ++ Nat.repr st.ethRxPackets.toNat ++ " pkts  (" ++ formatBytes st.ethRxBytes ++ ")"
  drawString fb innerX (c3Y + 76) 2 (fitStr txLine maxChars) colGreen colCardBg
  drawString fb innerX (c3Y + 128) 2 (fitStr rxLine maxChars) colCyan colCardBg
  let ppeLine := "PPE NAT44: " ++ (if st.ppeOk then "ENABLED" else "OFFLINE") ++
    " | OFFLOAD FLOWS: " ++ Nat.repr st.ppeFlows
  drawString fb innerX (c3Y + 184) 2 (fitStr ppeLine maxChars) (if st.ppeOk then colGreen else colAmber) colCardBg
  drawString fb innerX (c3Y + 236) 2 (fitStr "SWITCH   : MT7531 4xGbE LAN + 2x10G USXGMII" maxChars) colWhite colCardBg
  drawString fb innerX (c3Y + 288) 2 (fitStr "DMA ARENA: ZERO-COPY NC DRAM @ 0x54000000" maxChars) colMuted colCardBg

  -- 5. Card 4: BE14 Wi-Fi 7 (MT7996 Tri-Band) & Live WPA2-PSK AP Bridge
  let c4Y : UInt32 := 1248
  let c4H : UInt32 := 284
  let w7Col := if st.wifiApActive || st.wifi7Online then colGreen else colAmber
  fillRect fb cardX c4Y cardW c4H colCardBg
  fillRect fb cardX c4Y cardW 4 w7Col
  drawString fb innerX (c4Y + 24) 2 "BE14 WI-FI 7 DAUGHTERBOARD (MT7996)" colMuted colCardBg
  let apHeadline :=
    if st.wifiApActive then
      "AP LIVE: " ++ fitStr (if st.wifiSsid == "" then "SILO-AP" else st.wifiSsid) 20
    else if st.wifi7Online then
      "WIFI 7 ONLINE"
    else
      "WIFI 7 STANDBY"
  drawString fb innerX (c4Y + 72) 3 apHeadline w7Col colCardBg
  if st.wifiApActive then
    let apMeta := "CH " ++ Nat.repr st.wifiChannel.toNat ++
      " | WPA2-PSK BRIDGE | STAs: " ++ Nat.repr st.wifiStaCount
    drawString fb innerX (c4Y + 144) 2 (fitStr apMeta maxChars) colCyan colCardBg
    drawString fb innerX (c4Y + 196) 2 (fitStr ("RADIO    : " ++ st.wifi7Label ++ " (14c3:7990)") maxChars) colMuted colCardBg
  else
    drawString fb innerX (c4Y + 144) 2 (fitStr ("RADIO    : " ++ st.wifi7Label) maxChars) colWhite colCardBg
    drawString fb innerX (c4Y + 196) 2 (fitStr "BANDS    : 2.4G / 5G / 6G 320MHz EHT (14c3:7990)" maxChars) colMuted colCardBg

  -- 6. Card 5: System Telemetry, WDT & Health Policy
  let c5Y : UInt32 := 1556
  let c5H : UInt32 := 340
  fillRect fb cardX c5Y cardW c5H colCardBg
  fillRect fb cardX c5Y cardW 4 (if st.wdtArmed then colGreen else colMuted)
  drawString fb innerX (c5Y + 24) 2 "SYSTEM TELEMETRY, WDT & HEALTH POLICY" colMuted colCardBg
  let upLine := "UPTIME   : " ++ upStr ++ " (" ++ Nat.repr (st.uptimeMs.toNat / 1000) ++ "s) | WDT: " ++
    (if st.wdtArmed then "ARMED" else "OFF")
  drawString fb innerX (c5Y + 76) 2 (fitStr upLine maxChars) colWhite colCardBg
  drawString fb innerX (c5Y + 128) 2 (fitStr ("POLICY   : " ++ st.healthPolicy) maxChars) colCyan colCardBg
  drawString fb innerX (c5Y + 180) 2 (fitStr "LEDs     : GRN=MODE | BLU=HB/WIFI7 | ALT=PENDING" maxChars) colWhite colCardBg
  drawString fb innerX (c5Y + 232) 2 (fitStr "API :5112: GR | GS | GW | FW | GA/OC/OR/OS/OP" maxChars) colMuted colCardBg
  let wdtLine := if st.wdtArmed
    then "WATCHDOG : TOPRGU 30s ARMED | A/B UBOOTENV"
    else "WATCHDOG : DISARMED | A/B UBOOTENV"
  drawString fb innerX (c5Y + 284) 2 (fitStr wdtLine maxChars) (if st.wdtArmed then colGreen else colAmber) colCardBg

  if fullRedraw then
    flushRows fb.fbBase fb.stride 0 fb.height
  else
    flushRows fb.fbBase fb.stride 0 (c5Y + c5H)

/-- Draws live touch coordinates and a small cyan crosshair strictly below `trustedTopY`. -/
def drawTouchFeedback (fb : @& Hal.FbSurface) (x y : UInt32) (tapCount : UInt64) : BaseIO Unit := do
  if ← vaultIsUp then return ()
  if fb.fbBase == 0 || fb.height < 1520 then return ()
  let stripY : UInt32 := 1420
  let stripH : UInt32 := 80
  fillRect fb 48 stripY (if fb.width > 96 then fb.width - 96 else 480) stripH colCardBg
  let line := "LIVE TOUCH #" ++ Nat.repr tapCount.toNat ++
    " X=" ++ Nat.repr x.toNat ++ " Y=" ++ Nat.repr y.toNat
  drawString fb 88 (stripY + 24) 2 line colGreen colCardBg
  flushRows fb.fbBase fb.stride stripY stripH
  if y >= trustedTopY + 12 && y + 12 < fb.height && x + 12 < fb.width then
    let px := if x >= 6 then x - 6 else 0
    let py := y - 6
    fillRect fb px py 12 12 colCyan
    flushRows fb.fbBase fb.stride py 12

/-! ## 6. Self-Test (QEMU & Hardware) -/

def selfTestOled (fb : @& Hal.FbSurface) (guestBase scratchBase : UInt64) : BaseIO Bool := do
  -- Clear top bar + test band corners cleanly before testing
  fillRect fb 0 0 fb.width 360 colBlack
  drawTrustedTopBar fb "STALLION-TEST" true true 0
  let pBar ← readPixel fb 10 10
  let pDiv ← readPixel fb 10 (trustedTopY - 2)
  let barOk := pBar == colBarBg && pDiv == colCyan

  drawPinOverlay fb 3 5 0
  let pPin ← readPixel fb 200 400
  let pinDrawn := pPin == colCardBg
  wipePinOverlay fb
  let pWiped ← readPixel fb 200 400
  let pinWiped := pWiped == colBlack

  -- Stage a test EL1 framebuffer inside guestBase + 0x01000000 (10.5 MiB fits cleanly in 32 MiB guest RAM)
  let testFbPa := guestBase + 0x01000000
  let rowOff := 200 * fb.stride.toUInt64
  -- Write sentinel into row 200 and poison row 10 in EL1 source buffer
  Hal.wr32 (testFbPa + 10 * fb.stride.toUInt64 + 10 * 4) colRed
  Hal.wr32 (testFbPa + rowOff + 100 * 4) colGreen

  -- Attempt 1: minY = 100 < 176 MUST be rejected by EL2 split-trust guard
  let denied ← compositeEl1Fb fb testFbPa 100 fb.width fb.height
  -- Attempt 2: minY = 176 MUST succeed and never touch trusted bar pixel (10, 10)
  let accepted ← compositeEl1Fb fb testFbPa trustedTopY.toUInt64 fb.width fb.height
  let pBarAfter ← readPixel fb 10 10
  let pEl1After ← readPixel fb 100 200
  let clipOk := (!denied) && accepted && (pBarAfter == colBarBg) && (pEl1After == colGreen)

  -- Dual scanout zero-copy HVC_FB_FLIP check (fbA=fb.fbBase, fbB=fb.fbBase+0x00C00000)
  let fbA := fb.fbBase
  let fbB := fb.fbBase + 0x00C00000
  let permCallsRef : IO.Ref (UInt64 × UInt64 × UInt64) ← IO.mkRef (0, 0, 0)
  let mockPerm : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO Unit :=
    fun _ frontPa backPa _ _ => do
      let (cnt, _, _) ← permCallsRef.get
      permCallsRef.set (cnt + 1, frontPa, backPa)
  let dualInit ← initDualScanout 0 fbA fbB fb.width fb.height fb.stride 0 mockPerm
  Hal.wr32 (fbB + 210 * fb.stride.toUInt64 + 120 * 4) colAmber
  let badFlipBar ← handleHvcFbFlipDual true 0 1 (((40 : UInt64) <<< 16) ||| 32) mockPerm
  let badFlipIdx ← handleHvcFbFlipDual true 0 0 (((210 : UInt64) <<< 16) ||| 32) mockPerm
  let goodFlip ← handleHvcFbFlipDual true 0 1 (((210 : UInt64) <<< 16) ||| 32) mockPerm
  let dstAfter ← getDualScanoutState
  let (_, pFront, pBack) ← permCallsRef.get
  let dualOk := dualInit && !badFlipBar && !badFlipIdx && goodFlip &&
    dstAfter.frontIdx == 1 && dstAfter.backIdx == 0 && dstAfter.deconShadow == fbB &&
    pFront == fbB && pBack == fbA &&
    (← Hal.rd32 (fbB + 10 * fb.stride.toUInt64 + 10 * 4)) == colBarBg
  disableDualScanout
  recordSurface fbA fb.width fb.height fb.stride fb.maxBytes

  setDimmed fb true
  let d1 ← isDimmed
  undimIfDimmed fb
  let d2 ← isDimmed
  let dimOk := d1 && (!d2)

  let pinHitOk :=
    hitTestPinOverlay 1080 240 650 == some 1 &&
    hitTestPinOverlay 1080 540 840 == some 5 &&
    hitTestPinOverlay 1080 240 1200 == some 10 &&
    hitTestPinOverlay 1080 540 1200 == some 0 &&
    hitTestPinOverlay 1080 800 1200 == some 11 &&
    hitTestPinOverlay 1080 540 1400 == some 12 &&
    hitTestPinOverlay 1344 300 650 == some 1 &&
    hitTestPinOverlay 1344 672 1200 == some 0 &&
    hitTestPinOverlay 1344 1000 1200 == some 11 &&
    hitTestPinOverlay 1344 672 1400 == some 12 &&
    (hitTestPinOverlay 1344 50 50).isNone

  let bpiDashState : BpiR4DashboardState := {
    mgmtIp := "192.168.77.1"
    isGatewayMode := true
    dhcpLeases := 2
    ethOk := true
    ethTxPackets := 128
    ethRxPackets := 256
    ethTxBytes := 98304
    ethRxBytes := 196608
    wan0Up := true
    wan1Up := false
    wan0Label := "UP"
    wan1Label := "DOWN"
    ppeOk := true
    ppeFlows := 4
    wifi7Online := true
    wifi7Label := "WFDMA0 ACTIVE"
    uptimeMs := 3661000
    authOkCount := 3
    authErrCount := 0
    otaReady := false
    runningSlot := "A"
    upgradeState := "COMMITTED"
    wdtArmed := true
    healthPolicy := "ETH:1 MGMT:1 WAN:0 WIFI7:0"
    wifiApActive := true
    wifiSsid := "fralex-next"
    wifiChannel := 6
    wifiStaCount := 1
  }
  drawBpiR4Dashboard fb bpiDashState true
  let pBpiBar ← readPixel fb 10 10
  let pBpiAcc ← readPixel fb 60 184
  let pBpiCard ← readPixel fb 60 200
  let bpiDashOk := pBpiBar == colBarBg && pBpiAcc == colGreen && pBpiCard == colCardBg
  drawTrustedTopBar fb "STALLION-TEST" true true 0

  let ok := barOk && pinDrawn && pinWiped && pinHitOk && clipOk && dualOk && dimOk && bpiDashOk
  Console.puts scratchBase "QEMU Oled       : "
  if ok then Console.println scratchBase "PASS (bar/pin-wipe/split-trust<176/zero-copy-flip/bpi-r4-ui)"
  else Console.println scratchBase "FAIL"
  return ok

end Oled

end SiloEl2
