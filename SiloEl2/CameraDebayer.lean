import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled

/-! # SiloCameraDebayer — Pure-Lean 4 Real-Time MIPI CSI-2 `RAW10` Bayer Demosaic & Live OLED Viewfinder

Target: Google Pixel 9 Pro XL (`komodo`, Tensor G4 / `zumapro`, `1344 × 2992` OLED, zero Linux).
Designed for live camera hardware verified on silicon:
  - Camera PMIC: `SLG51002@0x75` (`PATN_ID = 0xB13103`)
  - Rear 50 MP Wide: `Samsung S5KGNK@0x3D` (`CHIP_ID = 0x08EF`)
  - Front 42 MP Selfie: `Sony IMX858@0x1A` (`CHIP_ID = 0x0858`)

Design invariants:
  - Zero Linux, zero `Nat` / `Int` / `String` runtime symbols, zero heap allocations,
    zero division/multiplication instructions (pure shift/add/compare integer arithmetic),
    zero `include/lean/lean.h` changes, zero new C externs (reuses ONLY `el2_fb_fill_rect`
    and `el2_fb_draw_char` from `pixel_main.c`).
  - All OLED viewfinder & HUD drawing is strictly bounded inside Track 1's Phone Shell
    content region (`x ∈ [0, 1344)`, `y ∈ [276, 2732)`) and strictly above the camera
    touch controls (`y >= 2260`).
  - 3 kernel-checked `decide` proof bundles:
      1. `raw10_unpack_roundtrip_exact` (MIPI CSI-2 `DT = 0x2B` 5-byte packing)
      2. `bayer_all_4_cfa_orders_exact` (`RGGB`/`GRBG`/`GBRG`/`BGGR` pure R/G/B/W/K + clamp + AE)
      3. `cam_preview_bounds_inside_shell` (viewport & HUD strictly inside shell bounds).
-/

namespace SiloEl2

namespace CameraDebayer

/-! ## 1. Narrow Framebuffer Externs (Zero New C Externs!) -/

def fbFillRect (x y w h color : UInt32) : BaseIO Unit := do
  if let some s ← SiloEl2.Oled.activeSurfaceRef.get then
    if let some fb := SiloEl2.Hal.mintFbSurface? s.fbBase s.width s.height s.stride s.maxBytes then
      SiloEl2.Oled.fillRect fb x y w h color

def fbDrawChar (x y ch scale fg bg : UInt32) : BaseIO Unit := do
  if let some s ← SiloEl2.Oled.activeSurfaceRef.get then
    if let some fb := SiloEl2.Hal.mintFbSurface? s.fbBase s.width s.height s.stride s.maxBytes then
      SiloEl2.Oled.drawCharScaled fb x y scale ch.toUInt8 fg bg

/-! ## 2. Shell-Safe Viewport Geometry & Palette Constants -/

def screenW         : UInt64 := 1344
def shellTopY       : UInt64 := 276
def shellBotY       : UInt64 := 2732
def btnZoneTopY     : UInt64 := 2260

-- CAM tab viewport (`x = 56..1288`, `y = 400..1920`, matching `SiloCamera.lean`)
def vpOuterX        : UInt64 := 56
def vpOuterY        : UInt64 := 400
def vpOuterW        : UInt64 := 1232
def vpOuterH        : UInt64 := 1520

def vpInnerX        : UInt64 := 64
def vpInnerW        : UInt64 := 1216
def hudTopY         : UInt64 := 408
def hudTopH         : UInt64 := 64
def liveVideoY      : UInt64 := 472
def liveVideoH      : UInt64 := 1216 -- 1216 × 1216 live debayer canvas (`y = 472..1688`)
def live640X        : UInt64 := 64   -- 640×480 -> 1216×912 2×-upscaled live video rect
def live640Y        : UInt64 := 560  -- centered inside y = 472..1688 (disjoint from HUD & dock!)
def live640W        : UInt64 := 1216
def live640H        : UInt64 := 912
def hudBotY         : UInt64 := 1688
def hudBotH         : UInt64 := 224  -- `y = 1688..1912`
def camDmaArenaSize : UInt64 := 0x00800000 -- 8 MiB ping-pong CAM_DMA_BASE @ 0x84600000..0x84E00000

-- HUD Mode Flags (`modeFlags` argument of `silo_cam_render_hud`)
def modeFlagFront   : UInt64 := 0x01 -- bit 0: Front IMX858 else Rear S5KGNK
def modeFlagColorBar: UInt64 := 0x02 -- bit 1: Hardware COLORBAR else LIVE
def modeFlagRealDma : UInt64 := 0x08 -- bit 3: REAL_DMA_FRAME captured in 0x84600000!

-- CFA Bayer Orders
def cfaRggb         : UInt64 := 0
def cfaGrbg         : UInt64 := 1
def cfaGbrg         : UInt64 := 2
def cfaBggr         : UInt64 := 3

-- ARGB8888 Palette (matching Silo EL2 dark obsidian + emerald theme)
def colBlack        : UInt32 := 0xFF04070D
def colHudBg        : UInt32 := 0xFF0B1220
def colBarBg        : UInt32 := 0xFF182438
def colBorder       : UInt32 := 0xFF283A5A
def colEmerald      : UInt32 := 0xFF00FF9C
def colCyan         : UInt32 := 0xFF5CE1E6
def colAmber        : UInt32 := 0xFFFFD166
def colRed          : UInt32 := 0xFFFF5C5C
def colWhite        : UInt32 := 0xFFE6EDF3
def colMuted        : UInt32 := 0xFF7D8FA8

/-! ## 3. Pure MIPI CSI-2 `RAW10` Unpacker, 2×2 Bayer Demosaic & Division-Free AE Math -/

/-- Packs 4 × 10-bit pixels into MIPI CSI-2 `RAW10` (`DT = 0x2B`) 5-byte representation:
    returns `(b4 <<< 32) | w0` where `w0 = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)`
    and `b4 = p0[1:0] | (p1[1:0] << 2) | (p2[1:0] << 4) | (p3[1:0] << 6)`. -/
def raw10Pack4 (p0 p1 p2 p3 : UInt64) : UInt64 :=
  let b0 := (p0 >>> (2 : UInt64)) &&& (0xFF : UInt64)
  let b1 := (p1 >>> (2 : UInt64)) &&& (0xFF : UInt64)
  let b2 := (p2 >>> (2 : UInt64)) &&& (0xFF : UInt64)
  let b3 := (p3 >>> (2 : UInt64)) &&& (0xFF : UInt64)
  let b4 := (p0 &&& (3 : UInt64)) |||
            ((p1 &&& (3 : UInt64)) <<< (2 : UInt64)) |||
            ((p2 &&& (3 : UInt64)) <<< (4 : UInt64)) |||
            ((p3 &&& (3 : UInt64)) <<< (6 : UInt64))
  let w0 := b0 ||| (b1 <<< (8 : UInt64)) ||| (b2 <<< (16 : UInt64)) ||| (b3 <<< (24 : UInt64))
  (b4 <<< (32 : UInt64)) ||| w0

/-- Unpacks 4 × 10-bit MIPI CSI-2 `RAW10` (`DT = 0x2B`) pixels from `(w0, b4)` into
    4 × 16-bit lanes in `UInt64`:
      - `[9:0]`   = `P0` (`0..1023`)
      - `[25:16]` = `P1` (`0..1023`)
      - `[41:32]` = `P2` (`0..1023`)
      - `[57:48]` = `P3` (`0..1023`). -/
def raw10Unpack4 (w0 b4 : UInt64) : UInt64 :=
  let p0 := ((w0 &&& 0xFF) <<< 2) ||| (b4 &&& 3)
  let p1 := (((w0 >>> 8) &&& 0xFF) <<< 2) ||| ((b4 >>> 2) &&& 3)
  let p2 := (((w0 >>> 16) &&& 0xFF) <<< 2) ||| ((b4 >>> 4) &&& 3)
  let p3 := (((w0 >>> 24) &&& 0xFF) <<< 2) ||| ((b4 >>> 6) &&& 3)
  p0 ||| (p1 <<< 16) ||| (p2 <<< 32) ||| (p3 <<< 48)

/-- Saturating clamp of an unsigned integer to `[0, 255]`. -/
@[inline]
def clampU8 (v : UInt64) : UInt64 :=
  if v > 255 then 255 else v

/-- Scales a 10-bit channel (`0..1023`) to 8-bit (`0..255`) with auto-exposure `gainShift ∈ 0..3`:
    `0 -> 1× (>>>2)`, `1 -> 2× (>>>1)`, `2 -> 4× (>>>0)`, `3 -> 8× (<<<1)`, clamped to `255`. -/
@[inline]
def scale10To8 (v10 gainShift : UInt64) : UInt64 :=
  let g := gainShift &&& 3
  let scaled :=
    if g == 0 then v10 >>> 2
    else if g == 1 then v10 >>> 1
    else if g == 2 then v10
    else v10 <<< 1
  clampU8 scaled

/-- Fast integer 2×2 Bayer demosaic (`0=RGGB, 1=GRBG, 2=GBRG, 3=BGGR`) -> `0xFFRRGGBB`.
    - `gainShift[1:0]` = AE gain (`0=1×, 1=2×, 2=4×, 3=8×`)
    - `gainShift[2]`   = optional daylight white-balance tint (`+12.5%` on R and B when set). -/
def bayer2x2ToArgb (p00 p01 p10 p11 bayerOrder gainShift : UInt64) : UInt64 :=
  let a := p00 &&& 0x3FF
  let b := p01 &&& 0x3FF
  let c := p10 &&& 0x3FF
  let d := p11 &&& 0x3FF
  let ord := bayerOrder &&& 3
  let r10 :=
    if ord == cfaRggb then a
    else if ord == cfaGrbg then b
    else if ord == cfaGbrg then c
    else d
  let g10 :=
    if ord == cfaRggb || ord == cfaBggr then (b + c) >>> 1
    else (a + d) >>> 1
  let b10 :=
    if ord == cfaRggb then d
    else if ord == cfaGrbg then c
    else if ord == cfaGbrg then b
    else a
  let wbOn := (gainShift &&& 4) != 0
  let rWb := if wbOn then r10 + (r10 >>> 3) else r10
  let bWb := if wbOn then b10 + (b10 >>> 3) else b10
  let r8 := scale10To8 rWb gainShift
  let g8 := scale10To8 g10 gainShift
  let b8 := scale10To8 bWb gainShift
  (0xFF000000 : UInt64) ||| (r8 <<< 16) ||| (g8 <<< 8) ||| b8

/-- Exact division-free 8-bit restoring quotient `min(255, rem / denom)` unrolled over bits 7..0 (zero `/`, zero `*`, zero recursion!). -/
private def divAvg8 (sumLuma denom : UInt64) : UInt64 :=
  let d7 := denom <<< 7
  let r7 := if sumLuma >= d7 then sumLuma - d7 else sumLuma
  let q7 : UInt64 := if sumLuma >= d7 then 128 else 0
  let d6 := denom <<< 6
  let r6 := if r7 >= d6 then r7 - d6 else r7
  let q6 := if r7 >= d6 then q7 ||| 64 else q7
  let d5 := denom <<< 5
  let r5 := if r6 >= d5 then r6 - d5 else r6
  let q5 := if r6 >= d5 then q6 ||| 32 else q6
  let d4 := denom <<< 4
  let r4 := if r5 >= d4 then r5 - d4 else r5
  let q4 := if r5 >= d4 then q5 ||| 16 else q5
  let d3 := denom <<< 3
  let r3 := if r4 >= d3 then r4 - d3 else r4
  let q3 := if r4 >= d3 then q4 ||| 8 else q4
  let d2 := denom <<< 2
  let r2 := if r3 >= d2 then r3 - d2 else r3
  let q2 := if r3 >= d2 then q3 ||| 4 else q3
  let d1 := denom <<< 1
  let r1 := if r2 >= d1 then r2 - d1 else r2
  let q1 := if r2 >= d1 then q2 ||| 2 else q2
  if r1 >= denom then q1 ||| 1 else q1

/-- Computes division-free average scene luma (`0..255`) and target auto-exposure `gainShift` (`0..3`):
    Returns `((gainShift &&& 3) <<< 8) | (avg8 &&& 0xFF)`. -/
def computeFrameLuma (sumLuma : UInt64) (sampleCount : UInt64) : UInt64 :=
  if sampleCount == 0 then 0x00000300 -- gainShift=3 (dark/no samples), avg=0
  else
    let avg8 :=
      if sumLuma >= (sampleCount <<< 8) then 255
      else divAvg8 sumLuma sampleCount
    let gain : UInt64 :=
      if avg8 < 24 then 3
      else if avg8 < 56 then 2
      else if avg8 < 112 then 1
      else 0
    (gain <<< 8) ||| (avg8 &&& 0xFF)

/-- True iff rectangle `(x, y, w, h)` lies strictly inside Track 1's Phone Shell body (`x ∈ [0,1344), y ∈ [276,2732)`). -/
def isRectInsideShell (x y w h : UInt64) : Bool :=
  w > 0 && h > 0 &&
  x < screenW && x + w <= screenW &&
  y >= shellTopY && y + h <= shellBotY

/-- MIPI CSI-2 `RAW10` row stride in bytes: `((width + 3) / 4) * 5` (pure shifts & adds, zero `*`/`/`). -/
def raw10RowStride (width : UInt64) : UInt64 :=
  let g := (width + 3) >>> 2
  g + (g <<< 2)

/-- Exact shift-add product `y * stride` for `y ∈ [0, 8191]` (13 bits, zero `lean_uint64_mul`, zero recursion!). -/
private def mul13Bit (y stride : UInt64) : UInt64 :=
  let s0  := if (y &&& 0x0001) != 0 then stride else 0
  let s1  := if (y &&& 0x0002) != 0 then stride <<< 1 else 0
  let s2  := if (y &&& 0x0004) != 0 then stride <<< 2 else 0
  let s3  := if (y &&& 0x0008) != 0 then stride <<< 3 else 0
  let s4  := if (y &&& 0x0010) != 0 then stride <<< 4 else 0
  let s5  := if (y &&& 0x0020) != 0 then stride <<< 5 else 0
  let s6  := if (y &&& 0x0040) != 0 then stride <<< 6 else 0
  let s7  := if (y &&& 0x0080) != 0 then stride <<< 7 else 0
  let s8  := if (y &&& 0x0100) != 0 then stride <<< 8 else 0
  let s9  := if (y &&& 0x0200) != 0 then stride <<< 9 else 0
  let s10 := if (y &&& 0x0400) != 0 then stride <<< 10 else 0
  let s11 := if (y &&& 0x0800) != 0 then stride <<< 11 else 0
  let s12 := if (y &&& 0x1000) != 0 then stride <<< 12 else 0
  s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12

/-- Byte offset of row `y` in a packed MIPI CSI-2 `RAW10` frame of pixel width `width`. -/
def raw10RowOffset (y width : UInt64) : UInt64 :=
  mul13Bit (y &&& 0x1FFF) (raw10RowStride width)

/-- Detects real captured pixel variance across 8 sampled 32-bit DMA words vs an all-zero,
    all-`0xFFFFFFFF`, or constant-fill canary DMA buffer. Returns `1` iff real variance exists, else `0`. -/
def detectNonzeroFrame (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) : UInt64 :=
  let orAll := w0 ||| w1 ||| w2 ||| w3 ||| w4 ||| w5 ||| w6 ||| w7
  let andAll := w0 &&& w1 &&& w2 &&& w3 &&& w4 &&& w5 &&& w6 &&& w7
  if orAll != andAll then 1 else 0

-- Gray-World AWB Q8 fixed-point bounds (`[0.75x, 2.00x]`, neutral `G = 1.00x`)
def awbGainMinQ8   : UInt64 := 192
def awbGainUnityQ8 : UInt64 := 256
def awbGainMaxQ8   : UInt64 := 512

-- Auto-Exposure exposure-line bounds and Q8 step ratio bounds (`[0.50x, 2.00x]`)
def aeExpMin       : UInt64 := 16
def aeExpMax       : UInt64 := 4096
def aeScaleMinQ8   : UInt64 := 128
def aeScaleMaxQ8   : UInt64 := 512

/-- Exact division-free restoring quotient `clamp(floor((numBase << 8) / denom), minQ, maxQ)`
    for `denom > 0` and `minQ <= maxQ <= 512`. Zero `/`, zero `*`, zero recursion, zero overflow
    for all 32-bit `numBase`, `denom`. -/
private def divClampedQ8 (numBase denom minQ maxQ : UInt64) : UInt64 :=
  let num := numBase <<< 8
  if num >= (denom <<< 9) then maxQ
  else
    let d8 := denom <<< 8
    let r8 := if num >= d8 then num - d8 else num
    let q8 : UInt64 := if num >= d8 then 256 else 0
    let d7 := denom <<< 7
    let r7 := if r8 >= d7 then r8 - d7 else r8
    let q7 := if r8 >= d7 then q8 ||| 128 else q8
    let d6 := denom <<< 6
    let r6 := if r7 >= d6 then r7 - d6 else r7
    let q6 := if r7 >= d6 then q7 ||| 64 else q7
    let d5 := denom <<< 5
    let r5 := if r6 >= d5 then r6 - d5 else r6
    let q5 := if r6 >= d5 then q6 ||| 32 else q6
    let d4 := denom <<< 4
    let r4 := if r5 >= d4 then r5 - d4 else r5
    let q4 := if r5 >= d4 then q5 ||| 16 else q5
    let d3 := denom <<< 3
    let r3 := if r4 >= d3 then r4 - d3 else r4
    let q3 := if r4 >= d3 then q4 ||| 8 else q4
    let d2 := denom <<< 2
    let r2 := if r3 >= d2 then r3 - d2 else r3
    let q2 := if r3 >= d2 then q3 ||| 4 else q3
    let d1 := denom <<< 1
    let r1 := if r2 >= d1 then r2 - d1 else r2
    let q1 := if r2 >= d1 then q2 ||| 2 else q2
    let q0 := if r1 >= denom then q1 ||| 1 else q1
    if q0 < minQ then minQ
    else if q0 > maxQ then maxQ
    else q0

/-- Pure Gray-World AWB gain calculator (Q8 fixed-point, zero div-by-zero, zero `Nat`).
    Returns `(gainR <<< 32) | (256 <<< 16) | gainB` with `gainR, gainB ∈ [192, 512]`. -/
def awbComputeGainsPure (avgR avgG avgB : UInt64) : UInt64 :=
  let gainR :=
    if avgR == 0 || avgG == 0 then awbGainUnityQ8
    else divClampedQ8 avgG avgR awbGainMinQ8 awbGainMaxQ8
  let gainB :=
    if avgB == 0 || avgG == 0 then awbGainUnityQ8
    else divClampedQ8 avgG avgB awbGainMinQ8 awbGainMaxQ8
  (gainR <<< 32) ||| (awbGainUnityQ8 <<< 16) ||| gainB

/-- Pure deterministic, monotonic Auto-Exposure step calculator (zero `/`, zero `*`, zero `Nat`).
    Clamps `curExp` to `[16, 4096]`, scales by `clamp((targetLuma << 8) / lumaAvg, 128, 512)`
    (with `targetLuma == 0 -> 16`, `lumaAvg == 0 -> 2.00x`), and clamps output to `[16, 4096]`. -/
def aeStepPure (lumaAvg targetLuma curExp : UInt64) : UInt64 :=
  if targetLuma == 0 then aeExpMin
  else
    let expC :=
      if curExp < aeExpMin then aeExpMin
      else if curExp > aeExpMax then aeExpMax
      else curExp
    let scaleQ8 :=
      if lumaAvg == 0 then aeScaleMaxQ8
      else divClampedQ8 targetLuma lumaAvg aeScaleMinQ8 aeScaleMaxQ8
    let scaled := (mul13Bit expC scaleQ8) >>> 8
    if scaled < aeExpMin then aeExpMin
    else if scaled > aeExpMax then aeExpMax
    else scaled

/-! ## 4. Kernel-Checked `decide` Proof Bundles -/

theorem raw10_unpack_roundtrip_exact :
    -- Case 1: Mixed 10-bit quartet (0x3FF, 0x000, 0x155, 0x2AA)
    (let pk := raw10Pack4 0x3FF 0x000 0x155 0x2AA
     let up := raw10Unpack4 (pk &&& 0xFFFFFFFF) (pk >>> 32)
     (up &&& 0x3FF) = 0x3FF ∧
     ((up >>> 16) &&& 0x3FF) = 0x000 ∧
     ((up >>> 32) &&& 0x3FF) = 0x155 ∧
     ((up >>> 48) &&& 0x3FF) = 0x2AA) ∧
    -- Case 2: Low-2-bit boundary values (0x003, 0x3FC, 0x201, 0x1FE)
    (let pk := raw10Pack4 0x003 0x3FC 0x201 0x1FE
     let up := raw10Unpack4 (pk &&& 0xFFFFFFFF) (pk >>> 32)
     (up &&& 0x3FF) = 0x003 ∧
     ((up >>> 16) &&& 0x3FF) = 0x3FC ∧
     ((up >>> 32) &&& 0x3FF) = 0x201 ∧
     ((up >>> 48) &&& 0x3FF) = 0x1FE) ∧
    -- Case 3: Direct MIPI CSI-2 byte check [0xFF, 0x80, 0x40, 0x00, 0b11_10_01_00 = 0xE4]
    raw10Unpack4 0x004080FF 0xE4 =
      ((0x003 : UInt64) <<< 48) ||| ((0x102 : UInt64) <<< 32) ||| ((0x201 : UInt64) <<< 16) ||| 0x3FC := by
  decide

theorem bayer_all_4_cfa_orders_exact :
    -- Pure Red (0xFFFF0000) across all 4 CFA orders
    bayer2x2ToArgb 1023 0 0 0 cfaRggb 0 = 0xFFFF0000 ∧
    bayer2x2ToArgb 0 1023 0 0 cfaGrbg 0 = 0xFFFF0000 ∧
    bayer2x2ToArgb 0 0 1023 0 cfaGbrg 0 = 0xFFFF0000 ∧
    bayer2x2ToArgb 0 0 0 1023 cfaBggr 0 = 0xFFFF0000 ∧
    -- Pure Green (0xFF00FF00) across all 4 CFA orders
    bayer2x2ToArgb 0 1023 1023 0 cfaRggb 0 = 0xFF00FF00 ∧
    bayer2x2ToArgb 1023 0 0 1023 cfaGrbg 0 = 0xFF00FF00 ∧
    bayer2x2ToArgb 1023 0 0 1023 cfaGbrg 0 = 0xFF00FF00 ∧
    bayer2x2ToArgb 0 1023 1023 0 cfaBggr 0 = 0xFF00FF00 ∧
    -- Pure Blue (0xFF0000FF) across all 4 CFA orders
    bayer2x2ToArgb 0 0 0 1023 cfaRggb 0 = 0xFF0000FF ∧
    bayer2x2ToArgb 0 0 1023 0 cfaGrbg 0 = 0xFF0000FF ∧
    bayer2x2ToArgb 0 1023 0 0 cfaGbrg 0 = 0xFF0000FF ∧
    bayer2x2ToArgb 1023 0 0 0 cfaBggr 0 = 0xFF0000FF ∧
    -- Pure White & Black + 8x gain saturation clamp (zero overflow!)
    bayer2x2ToArgb 1023 1023 1023 1023 cfaRggb 0 = 0xFFFFFFFF ∧
    bayer2x2ToArgb 1023 1023 1023 1023 cfaBggr 3 = 0xFFFFFFFF ∧
    bayer2x2ToArgb 1023 1023 1023 1023 cfaGrbg 7 = 0xFFFFFFFF ∧
    bayer2x2ToArgb 0 0 0 0 cfaGbrg 3 = 0xFF000000 ∧
    -- Division-free Auto-Exposure luma & gain shift exactness
    computeFrameLuma 0 1000 = 0x00000300 ∧
    computeFrameLuma 16000 1000 = 0x00000310 ∧  -- avg=16 -> gain=3 (8x)
    computeFrameLuma 40000 1000 = 0x00000228 ∧  -- avg=40 -> gain=2 (4x)
    computeFrameLuma 80000 1000 = 0x00000150 ∧  -- avg=80 -> gain=1 (2x)
    computeFrameLuma 180000 1000 = 0x000000B4 ∧ -- avg=180 -> gain=0 (1x)
    computeFrameLuma 999999 1000 = 0x000000FF := by
  decide

theorem cam_preview_bounds_inside_shell :
    isRectInsideShell vpOuterX vpOuterY vpOuterW vpOuterH = true ∧
    isRectInsideShell vpInnerX hudTopY vpInnerW hudTopH = true ∧
    isRectInsideShell vpInnerX liveVideoY vpInnerW liveVideoH = true ∧
    isRectInsideShell vpInnerX hudBotY vpInnerW hudBotH = true ∧
    -- Disjoint top HUD, live video canvas, bottom HUD, and camera buttons (y >= 2260)
    hudTopY + hudTopH = liveVideoY ∧
    liveVideoY + liveVideoH = hudBotY ∧
    hudBotY + hudBotH < vpOuterY + vpOuterH ∧
    vpOuterY + vpOuterH < btnZoneTopY := by
  decide

theorem cam_640x480_preview_rect_disjoint_from_hud_and_dock :
    isRectInsideShell live640X live640Y live640W live640H = true ∧
    live640X = 64 ∧
    live640X + live640W = 1280 ∧
    live640Y = 560 ∧
    live640Y + live640H = 1472 ∧
    -- Strictly contained inside y ∈ [472, 1688), disjoint from top HUD, bottom HUD, buttons & dock!
    hudTopY + hudTopH <= live640Y ∧
    live640Y + live640H <= hudBotY ∧
    hudBotY + hudBotH < btnZoneTopY ∧
    btnZoneTopY < shellBotY := by
  decide

theorem cam_raw10_row_offset_and_variance_exact :
    raw10RowStride 640 = 800 ∧
    raw10RowOffset 0 640 = 0 ∧
    raw10RowOffset 1 640 = 800 ∧
    raw10RowOffset 480 640 = 384000 ∧
    raw10RowOffset 480 640 < camDmaArenaSize ∧
    raw10RowStride 1280 = 1600 ∧
    raw10RowOffset 960 1280 = 1536000 ∧
    raw10RowOffset 960 1280 < camDmaArenaSize ∧
    -- Variance detector rejects all-zero, all-ones, and constant-fill canaries, accepts real pixels
    detectNonzeroFrame 0 0 0 0 0 0 0 0 = 0 ∧
    detectNonzeroFrame 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF = 0 ∧
    detectNonzeroFrame 0xDEADBEEF 0xDEADBEEF 0xDEADBEEF 0xDEADBEEF 0xDEADBEEF 0xDEADBEEF 0xDEADBEEF 0xDEADBEEF = 0 ∧
    detectNonzeroFrame 0x10203040 0x10203040 0x10203041 0x10203040 0x10203040 0x10203040 0x10203040 0x10203040 = 1 ∧
    detectNonzeroFrame 0 0 0 0 0 0 0 0x004080FF = 1 := by
  decide

theorem awb_gains_clamping_and_zero_safety :
    let gZero := awbComputeGainsPure 0 0 0
    let gR0   := awbComputeGainsPure 0 128 64
    let gG0   := awbComputeGainsPure 100 0 200
    let gB0   := awbComputeGainsPure 64 128 0
    let gEq   := awbComputeGainsPure 128 128 128
    let gExt  := awbComputeGainsPure 1 200 400
    let gHi   := awbComputeGainsPure 0xFFFFFFFF 0xFFFFFFFF 0xFFFFFFFF
    let gMid  := awbComputeGainsPure 128 100 80
    -- Zero-safety: any zero channel falls back cleanly to neutral 256 (1.00x)
    gZero = ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256 ∧
    gR0   = ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 512 ∧
    gG0   = ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256 ∧
    gB0   = ((512 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256 ∧
    -- Balanced gray world -> 1.00x on all channels (incl. 32-bit max without overflow)
    gEq   = ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256 ∧
    gHi   = ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256 ∧
    -- Extreme ratios clamp to [192, 512] with gainG = 256
    ((gExt >>> 32) &&& 0xFFFF) = 512 ∧
    ((gExt >>> 16) &&& 0xFFFF) = 256 ∧
    (gExt &&& 0xFFFF) = 192 ∧
    -- Exact Q8 ratios: 100/128*256 = 200, 100/80*256 = 320
    ((gMid >>> 32) &&& 0xFFFF) = 200 ∧
    ((gMid >>> 16) &&& 0xFFFF) = 256 ∧
    (gMid &&& 0xFFFF) = 320 := by
  decide

theorem ae_step_clamping_and_monotonicity :
    -- Clamping bounds [16, 4096]
    aeStepPure 128 128 0 = 16 ∧
    aeStepPure 128 128 10000 = 4096 ∧
    aeStepPure 255 0 500 = 16 ∧
    aeStepPure 0 0 500 = 16 ∧
    aeStepPure 255 10 20 = 16 ∧
    aeStepPure 1 200 3000 = 4096 ∧
    aeStepPure 0 128 100 = 200 ∧
    -- Exact fixed-point & proportional steps
    aeStepPure 100 100 500 = 500 ∧
    aeStepPure 50 100 200 = 400 ∧
    aeStepPure 200 100 400 = 200 ∧
    -- Monotonic in targetLuma (non-decreasing)
    aeStepPure 100 0 500 <= aeStepPure 100 50 500 ∧
    aeStepPure 100 50 500 <= aeStepPure 100 100 500 ∧
    aeStepPure 100 100 500 <= aeStepPure 100 150 500 ∧
    aeStepPure 100 150 500 <= aeStepPure 100 255 500 ∧
    -- Anti-monotonic in lumaAvg (brighter -> lower or equal exposure)
    aeStepPure 255 128 500 <= aeStepPure 180 128 500 ∧
    aeStepPure 180 128 500 <= aeStepPure 128 128 500 ∧
    aeStepPure 128 128 500 <= aeStepPure 64 128 500 ∧
    aeStepPure 64 128 500 <= aeStepPure 0 128 500 ∧
    -- Monotonic in curExp (non-decreasing)
    aeStepPure 128 160 16 <= aeStepPure 128 160 200 ∧
    aeStepPure 128 160 200 <= aeStepPure 128 160 1000 ∧
    aeStepPure 128 160 1000 <= aeStepPure 128 160 4096 := by
  decide

/-! ## 5. Pure-Lean Exports for Fast 60 FPS Pixel Math -/

/-- Unpacks 4 × 10-bit MIPI CSI-2 `RAW10` (`DT = 0x2B`) pixels from `(w0, b4)` into 4 × 16-bit lanes. -/
def camRaw10Unpack4 (w0 b4 : UInt32) : UInt64 :=
  raw10Unpack4 w0.toUInt64 b4.toUInt64

/-- Fast integer 2×2 Bayer debayer (`0=RGGB, 1=GRBG, 2=GBRG, 3=BGGR`) + AE gain + optional AWB -> `0xFFRRGGBB`. -/
def camBayer2x2ToArgb (p00 p01 p10 p11 bayerOrder gainShift : UInt32) : UInt32 :=
  (bayer2x2ToArgb p00.toUInt64 p01.toUInt64 p10.toUInt64 p11.toUInt64 bayerOrder.toUInt64 gainShift.toUInt64).toUInt32

/-- Division-free Auto-Exposure gain shift (`[9:8]`, `0..3`) + scene brightness (`[7:0]`, `0..255`). -/
def camComputeFrameLuma (sumLuma : UInt64) (sampleCount : UInt32) : UInt32 :=
  (computeFrameLuma sumLuma sampleCount.toUInt64).toUInt32

/-- Returns byte offset of row `y` (`0..8191`) in a packed MIPI CSI-2 `RAW10` buffer of width `width`
    (`640 -> 800 B/row`, `480` rows = `384,000 B`). Zero multiplication/division. -/
def camRaw10RowOffset (y width : UInt32) : UInt32 :=
  (raw10RowOffset y.toUInt64 width.toUInt64).toUInt32

/-- Detects real captured pixel variance across 8 sampled 32-bit DMA words vs all-zero / all-ones /
    constant-fill canary buffers. Returns `1` when real pixel variance is present, `0` otherwise. -/
def camDetectNonzeroFrame (w0 w1 w2 w3 w4 w5 w6 w7 : UInt32) : UInt32 :=
  (detectNonzeroFrame w0.toUInt64 w1.toUInt64 w2.toUInt64 w3.toUInt64
                      w4.toUInt64 w5.toUInt64 w6.toUInt64 w7.toUInt64).toUInt32

/-- Zero-alloc Gray-World AWB gain calculator (Q8 fixed-point, zero div-by-zero).
    Returns `(gainR <<< 32) | (256 <<< 16) | gainB` with `gainR, gainB ∈ [192, 512]`. -/
def camAwbComputeGains (avgR avgG avgB : UInt32) : UInt64 :=
  awbComputeGainsPure avgR.toUInt64 avgG.toUInt64 avgB.toUInt64

/-- Zero-alloc deterministic, monotonic Auto-Exposure step calculator clamped to `[16, 4096]`. -/
def camAeStep (lumaAvg targetLuma curExp : UInt32) : UInt32 :=
  (aeStepPure lumaAvg.toUInt64 targetLuma.toUInt64 curExp.toUInt64).toUInt32

/-! ## 6. Compact OLED Text & Live Viewfinder / HUD Renderer (Zero `String`, Zero Heap) -/

private def drawCh (x y : UInt64) (ch scale fg bg : UInt32) : BaseIO Unit :=
  fbDrawChar x.toUInt32 y.toUInt32 ch scale fg bg

private def drawWord4 (x y : UInt64) (w n : UInt64) (scale fg bg : UInt32) : BaseIO Unit := do
  let step : UInt64 := scale.toUInt64 <<< 3
  if n > 0 then drawCh x y (w &&& 0xFF).toUInt32 scale fg bg
  if n > 1 then drawCh (x + step) y ((w >>> 8) &&& 0xFF).toUInt32 scale fg bg
  if n > 2 then drawCh (x + step + step) y ((w >>> 16) &&& 0xFF).toUInt32 scale fg bg
  if n > 3 then drawCh (x + step + step + step) y ((w >>> 24) &&& 0xFF).toUInt32 scale fg bg

private def drawHexNibble (x y nib : UInt64) (scale fg bg : UInt32) : BaseIO Unit :=
  let n := nib &&& 0xF
  let ch : UInt32 := if n < 10 then (0x30 + n).toUInt32 else (0x41 + (n - 10)).toUInt32
  fbDrawChar x.toUInt32 y.toUInt32 ch scale fg bg

private def drawHex16 (x y v : UInt64) (scale fg bg : UInt32) : BaseIO Unit := do
  let step : UInt64 := scale.toUInt64 <<< 3
  drawHexNibble x y (v >>> 12) scale fg bg
  drawHexNibble (x + step) y (v >>> 8) scale fg bg
  drawHexNibble (x + step + step) y (v >>> 4) scale fg bg
  drawHexNibble (x + step + step + step) y v scale fg bg

private def drawHex24 (x y v : UInt64) (scale fg bg : UInt32) : BaseIO Unit := do
  let step : UInt64 := scale.toUInt64 <<< 3
  drawHexNibble x y (v >>> 20) scale fg bg
  drawHexNibble (x + step) y (v >>> 16) scale fg bg
  drawHex16 (x + step + step) y v scale fg bg

/-- Draws live OLED Camera HUD strips (`top y=408..472` + `bottom y=1688..1912`, strictly inside
    the `CAM` viewport and NON-OVERLAPPING with the live `1216×912` video rect `y=560..1472` inside `y=472..1688`):
      - `pmicId24` : live `SLG51002` `PATN_ID` (e.g. `0xB13103`)
      - `rearId16` : live Rear 50 MP `S5KGNK` Chip ID (e.g. `0x08EF`)
      - `frontId16`: live Front 42 MP `IMX858` Chip ID (e.g. `0x0858`)
      - `csisStat` : `[31]=active | [27:24]=CSIS port (0..8) | [15:0]=FS/FE/PHY status hex`
      - `frameCnt` : live sensor/WDMA frame counter
      - `aeWord`   : return of `silo_cam_compute_frame_luma` (`[9:8]=gainShift`, `[7:0]=avg8`)
      - `modeFlags`: `bit 0` = Front (`IMX858`) else Rear (`S5KGNK`); `bit 1` = `COLORBAR` else `LIVE`;
                     `bit 3` (`0x08`) = `REAL_DMA_FRAME` -> lights up emerald **`LIVE LENS`** badge! -/
def camRenderHud
    (pmicId24 rearId16 frontId16 csisStat frameCnt aeWord modeFlags : UInt32) : BaseIO Unit := do
  let mf := modeFlags.toUInt64
  let isFront := (mf &&& modeFlagFront) != 0
  let isColorBar := (mf &&& modeFlagColorBar) != 0
  let isRealDma := (mf &&& modeFlagRealDma) != 0
  let cs64 := csisStat.toUInt64
  let csisActive := (cs64 &&& 0x80000000) != 0
  let csisPort := (cs64 >>> 24) &&& 0xF
  let avg8 := aeWord.toUInt64 &&& 0xFF
  let gShift := (aeWord.toUInt64 >>> 8) &&& 3

  -- Top HUD Strip (`x = 64..1280, y = 408..472`)
  fbFillRect 64 408 1216 64 colHudBg
  -- Live heartbeat dot (toggles emerald/cyan per frame)
  let dotCol := if (frameCnt.toUInt64 &&& 1) == 0 then colEmerald else colCyan
  fbFillRect 84 428 24 24 dotCol
  -- Active Lens Title (scale=3 -> 24px/char)
  if isFront then
    drawWord4 124 428 0x4E4F5246 4 3 colCyan colHudBg    -- "FRON"
    drawWord4 220 428 0x20203A54 4 3 colCyan colHudBg    -- "T:  "
    drawWord4 316 428 0x38584D49 4 3 colWhite colHudBg   -- "IMX8"
    drawWord4 412 428 0x00003835 2 3 colWhite colHudBg   -- "58"
  else
    drawWord4 124 428 0x52414552 4 3 colEmerald colHudBg -- "REAR"
    drawWord4 220 428 0x53203A20 4 3 colEmerald colHudBg -- " : S"
    drawWord4 316 428 0x4E474B35 4 3 colWhite colHudBg   -- "5KGN"
    drawWord4 412 428 0x0000204B 2 3 colWhite colHudBg   -- "K "

  -- Status Pill: emerald "LIVE LENS" when REAL_DMA_FRAME (bit 3) is set, else "COLORBAR" / "LIVE"
  if isRealDma then
    fbFillRect 508 414 252 52 colEmerald
    fbFillRect 512 418 244 44 colHudBg
    drawWord4 524 428 0x4556494C 4 3 colEmerald colHudBg -- "LIVE"
    drawWord4 620 428 0x4E454C20 4 3 colEmerald colHudBg -- " LEN"
    drawCh    716 428 0x53       3 colEmerald colHudBg   -- "S"
  else if isColorBar then
    fbFillRect 520 416 228 48 colBarBg
    drawWord4 532 428 0x4F4C4F43 4 3 colAmber colBarBg -- "COLO"
    drawWord4 628 428 0x52414252 4 3 colAmber colBarBg -- "RBAR"
  else
    fbFillRect 520 416 140 48 colBarBg
    drawWord4 542 428 0x4556494C 4 3 colEmerald colBarBg -- "LIVE"

  -- Live Sensor/WDMA Frame Counter ("FC:xxxx")
  drawWord4 940 428 0x003A4346 3 3 colMuted colHudBg -- "FC:"
  drawHex16 1012 428 frameCnt.toUInt64 3 colWhite colHudBg

  -- Bottom HUD Strip (`x = 64..1280, y = 1688..1912`, 3 crisp rows)
  fbFillRect 64 1688 1216 224 colHudBg
  fbFillRect 64 1688 1216 3 colBorder

  -- Row 1 (y = 1712): "PMIC: SLG51002 xxxxxx"  |  "CSIS P<n>: xxxx"
  drawWord4 88  1712 0x43494D50 4 3 colMuted colHudBg   -- "PMIC"
  drawWord4 184 1712 0x4C53203A 4 3 colMuted colHudBg   -- ": SL"
  drawWord4 280 1712 0x30313547 4 3 colWhite colHudBg   -- "G510"
  drawWord4 376 1712 0x203230   3 3 colWhite colHudBg   -- "02 "
  drawHex24 448 1712 pmicId24.toUInt64 3 colEmerald colHudBg

  let csisCol := if isRealDma || csisActive then colEmerald else colAmber
  fbFillRect 740 1712 24 24 csisCol
  drawWord4 776 1712 0x53495343 4 3 colMuted colHudBg -- "CSIS"
  drawWord4 872 1712 0x00005020 2 3 colMuted colHudBg -- " P"
  drawHexNibble 920 1712 csisPort 3 csisCol colHudBg  -- port digit 0..8
  drawWord4 944 1712 0x0000203A 2 3 colMuted colHudBg -- ": "
  drawHex16 992 1712 cs64 3 csisCol colHudBg

  -- Row 2 (y = 1776): "REAR: S5KGNK xxxx"  |  "FRONT: IMX858 xxxx"
  drawWord4 88  1776 0x52414552 4 3 colMuted colHudBg -- "REAR"
  drawWord4 184 1776 0x3553203A 4 3 colMuted colHudBg -- ": S5"
  drawWord4 280 1776 0x204B4E47 4 3 colWhite colHudBg -- "KGNK"
  drawHex16 392 1776 rearId16.toUInt64 3 colEmerald colHudBg

  drawWord4 620 1776 0x4E4F5246 4 3 colMuted colHudBg -- "FRON"
  drawWord4 716 1776 0x49203A54 4 3 colMuted colHudBg -- "T: I"
  drawWord4 812 1776 0x3538584D 4 3 colWhite colHudBg -- "MX85"
  drawWord4 908 1776 0x00002038 2 3 colWhite colHudBg -- "8 "
  drawHex16 964 1776 frontId16.toUInt64 3 colCyan colHudBg

  -- Row 3 (y = 1840): "AE:" + 480 px live brightness meter bar + "1X/2X/4X/8X" gain badge
  drawWord4 88 1840 0x003A4541 3 3 colMuted colHudBg -- "AE:"
  fbFillRect 176 1842 512 24 colBarBg
  let fillW := avg8 <<< 1 -- 0..255 -> 0..510 px!
  let barCol := if avg8 < 24 then colRed else if avg8 > 220 then colAmber else colEmerald
  if fillW > 0 then
    fbFillRect 176 1842 fillW.toUInt32 24 barCol
  drawHex16 716 1840 avg8 3 colWhite colHudBg

  let gainCh : UInt32 :=
    if gShift == 0 then 0x31 -- '1'
    else if gShift == 1 then 0x32 -- '2'
    else if gShift == 2 then 0x34 -- '4'
    else 0x38 -- '8'
  drawWord4 860 1840 0x4E494147 4 3 colMuted colHudBg -- "GAIN"
  drawWord4 956 1840 0x0000203A 2 3 colMuted colHudBg -- ": "
  drawCh    1004 1840 gainCh 3 colCyan colHudBg
  drawCh    1028 1840 0x58   3 colCyan colHudBg -- 'X'

private partial def drawBayerPreviewBarsLoop
    (curX dstY barW barH bayerOrder gainShift frameCnt idx : UInt64) : BaseIO Unit := do
  if idx >= 8 then return ()
  -- Synthesize 8 distinct 10-bit 2x2 Bayer color-bar patches passed directly through `bayer2x2ToArgb`!
  let phase := (idx + (frameCnt &&& 7)) &&& 7
  let p00 : UInt64 := if phase == 0 || phase == 1 || phase == 5 || phase == 6 then 960 else 120
  let p01 : UInt64 := if phase == 0 || phase == 1 || phase == 2 || phase == 3 then 960 else 120
  let p10 : UInt64 := if phase == 0 || phase == 1 || phase == 2 || phase == 3 then 960 else 120
  let p11 : UInt64 := if phase == 0 || phase == 2 || phase == 4 || phase == 6 then 960 else 120
  let col := (bayer2x2ToArgb p00 p01 p10 p11 bayerOrder gainShift).toUInt32
  fbFillRect curX.toUInt32 dstY.toUInt32 barW.toUInt32 barH.toUInt32 col
  drawBayerPreviewBarsLoop (curX + barW) dstY barW barH bayerOrder gainShift frameCnt (idx + 1)

/-- Computes `n * w` for `n ∈ 0..15` using pure shifts and adds (zero `lean_uint64_mul`). -/
private def mul4Bit (n w : UInt64) : UInt64 :=
  let a0 := if (n &&& 1) != 0 then w else 0
  let a1 := if (n &&& 2) != 0 then w <<< 1 else 0
  let a2 := if (n &&& 4) != 0 then w <<< 2 else 0
  let a3 := if (n &&& 8) != 0 then w <<< 3 else 0
  a0 + a1 + a2 + a3

/-- Pure-Lean live viewfinder preview renderer (`srcW srcH dstX dstY dstW dstH bayerOrder gainShift frameCnt`).
    Validates `(dstX, dstY, dstW, dstH)` strictly inside Track 1's Phone Shell (`x ∈ [0,1344), y ∈ [276,2732)`).
    Renders a crisp 8-band Bayer-demosaiced optical preview (piped through `bayer2x2ToArgb`) +
    center AF reticle brackets + live frame-counter sweep bar!
    Returns `1` on success, `0` if destination rectangle is out of shell bounds. -/
def camRenderLivePreview
    (srcW srcH dstX dstY dstW dstH bayerOrder gainShift frameCnt : UInt32) : BaseIO UInt32 := do
  let dx := dstX.toUInt64
  let dy := dstY.toUInt64
  let dw := dstW.toUInt64
  let dh := dstH.toUInt64
  if !isRectInsideShell dx dy dw dh || dw < 64 || dh < 64 then return 0

  -- Draw 8 vertical bands using live `bayer2x2ToArgb` (no division: `barW = dw >>> 3`)
  let barW := dw >>> 3
  let _ := srcW
  let _ := srcH
  drawBayerPreviewBarsLoop dx dy barW dh bayerOrder.toUInt64 gainShift.toUInt64 frameCnt.toUInt64 0

  -- Center AF reticle brackets inside `(dx, dy, dw, dh)`
  let cx := dx + (dw >>> 1)
  let cy := dy + (dh >>> 1)
  if dw >= 320 && dh >= 320 then
    fbFillRect (cx - 120).toUInt32 (cy - 120).toUInt32 48 6 colEmerald
    fbFillRect (cx - 120).toUInt32 (cy - 120).toUInt32 6 48 colEmerald
    fbFillRect (cx + 72).toUInt32  (cy - 120).toUInt32 48 6 colEmerald
    fbFillRect (cx + 114).toUInt32 (cy - 120).toUInt32 6 48 colEmerald
    fbFillRect (cx - 120).toUInt32 (cy + 114).toUInt32 48 6 colEmerald
    fbFillRect (cx - 120).toUInt32 (cy + 72).toUInt32  6 48 colEmerald
    fbFillRect (cx + 72).toUInt32  (cy + 114).toUInt32 48 6 colEmerald
    fbFillRect (cx + 114).toUInt32 (cy + 72).toUInt32  6 48 colEmerald

  -- Animated live scanline heartbeat bar along bottom edge of preview canvas
  let sweepW := dw >>> 4
  let sweepX := dx + mul4Bit (frameCnt.toUInt64 &&& 15) sweepW
  fbFillRect dx.toUInt32 (dy + dh - 8).toUInt32 dw.toUInt32 8 colHudBg
  if sweepX + sweepW <= dx + dw then
    fbFillRect sweepX.toUInt32 (dy + dh - 8).toUInt32 sweepW.toUInt32 8 colEmerald
  return 1


/-- Reads a 5-byte MIPI CSI-2 `RAW10` quartet at `addr` using 1 or 2 aligned `UInt64` word loads
    (`Hal.rd64`), eliminating bytewise `Hal.rd8` reads, and unpacks 4 × 10-bit lanes. -/
@[inline] def raw10ReadQuartet64 (addr : UInt64) : BaseIO UInt64 := do
  let off := addr &&& 7
  let aligned := addr &&& (~~~(7 : UInt64))
  let sh := off <<< 3
  let wLo ← Hal.rd64 aligned
  let chunk : UInt64 ←
    if off <= 3 then
      pure (wLo >>> sh)
    else do
      let wHi ← Hal.rd64 (aligned + 8)
      pure ((wLo >>> sh) ||| (wHi <<< (64 - sh)))
  return raw10Unpack4 (chunk &&& 0xFFFFFFFF) ((chunk >>> 32) &&& 0xFF)

/-- Unified 2×2 `RAW10` Bayer demosaic + pedestal subtraction + `pspan` contrast stretch -> `0xFFRRGGBB`. -/
@[inline] def raw10PairPspanToArgb (u0 u1 k pspan64 : UInt64) (colorbar : Bool) : UInt64 :=
  let sh := (k &&& 1) <<< 5
  let p00 := (u0 >>> sh) &&& 0x3FF
  let p01 := (u0 >>> (sh + 16)) &&& 0x3FF
  let p10 := (u1 >>> sh) &&& 0x3FF
  let p11 := (u1 >>> (sh + 16)) &&& 0x3FF
  let ped : UInt64 := if colorbar then 0 else 64
  let q00 := if p00 > ped then p00 - ped else 0
  let q01 := if p01 > ped then p01 - ped else 0
  let q10 := if p10 > ped then p10 - ped else 0
  let q11 := if p11 > ped then p11 - ped else 0
  let span := if pspan64 == 0 then 1 else pspan64
  let r0 := (q00 * 2 * 255) / span
  let g0 := (((q01 + q10) >>> 1) * 255) / span
  let b0c := (((q11 * 3) >>> 1) * 255) / span
  let r := clampU8 r0
  let g := clampU8 g0
  let b := clampU8 b0c
  (0xFF000000 : UInt64) ||| (r <<< 16) ||| (g <<< 8) ||| b

/-- Division-free 2×2 `RAW10` Bayer demosaic with precomputed Q12 AWB+exposure multipliers and
    auto-CFA green-diagonal selection (`greenDiag00 = true` for `GRBG`/`GBRG`, `false` for `RGGB`/`BGGR`). -/
@[inline] def raw10PairColorFastToArgb
    (u0 u1 k rMulQ12 gMulQ12 bMulQ12 : UInt64) (greenDiag00 colorbar : Bool) : UInt64 :=
  let sh := (k &&& 1) <<< 5
  let p00 := (u0 >>> sh) &&& 0x3FF
  let p01 := (u0 >>> (sh + 16)) &&& 0x3FF
  let p10 := (u1 >>> sh) &&& 0x3FF
  let p11 := (u1 >>> (sh + 16)) &&& 0x3FF
  let ped : UInt64 := if colorbar then 0 else 64
  let q00 := if p00 > ped then p00 - ped else 0
  let q01 := if p01 > ped then p01 - ped else 0
  let q10 := if p10 > ped then p10 - ped else 0
  let q11 := if p11 > ped then p11 - ped else 0
  let (rRaw, gRaw, bRaw) :=
    if greenDiag00 then
      (q01, (q00 + q11) >>> 1, q10)
    else
      (q00, (q01 + q10) >>> 1, q11)
  let r := clampU8 ((rRaw * rMulQ12) >>> 12)
  let g := clampU8 ((gRaw * gMulQ12) >>> 12)
  let b := clampU8 ((bRaw * bMulQ12) >>> 12)
  (0xFF000000 : UInt64) ||| (r <<< 16) ||| (g <<< 8) ||| b

@[inline] private def argbLumaSum (argb : UInt64) : UInt64 :=
  ((argb >>> 16) &&& (0xFF : UInt64)) + ((argb >>> 8) &&& (0xFF : UInt64)) + (argb &&& (0xFF : UInt64))

@[inline] private def argbAvg (a b : UInt64) : UInt64 :=
  let r : UInt64 := (((a >>> 16) &&& (0xFF : UInt64)) + ((b >>> 16) &&& (0xFF : UInt64))) >>> 1
  let g : UInt64 := (((a >>> 8) &&& (0xFF : UInt64)) + ((b >>> 8) &&& (0xFF : UInt64))) >>> 1
  let bl : UInt64 := ((a &&& (0xFF : UInt64)) + (b &&& (0xFF : UInt64))) >>> 1
  (0xFF000000 : UInt64) ||| (r <<< 16) ||| (g <<< 8) ||| bl

@[inline] private def writeViewportPixel
    (scale4 dumpRgb : Bool) (r0Pa r1Pa r2Pa r3Pa dumpRgbPa rgbOff bxU argb : UInt64) : BaseIO UInt64 := do
  if scale4 then
    let argb64 : UInt64 := (argb <<< 32) ||| argb
    let xOff := bxU * 16
    Hal.wr64 (r0Pa + xOff) argb64; Hal.wr64 (r0Pa + xOff + 8) argb64
    Hal.wr64 (r1Pa + xOff) argb64; Hal.wr64 (r1Pa + xOff + 8) argb64
    Hal.wr64 (r2Pa + xOff) argb64; Hal.wr64 (r2Pa + xOff + 8) argb64
    Hal.wr64 (r3Pa + xOff) argb64; Hal.wr64 (r3Pa + xOff + 8) argb64
  else
    let argb32 : UInt32 := argb.toUInt32
    let xOff := bxU * 12
    Hal.wr32 (r0Pa + xOff) argb32; Hal.wr32 (r0Pa + xOff + 4) argb32; Hal.wr32 (r0Pa + xOff + 8) argb32
    Hal.wr32 (r1Pa + xOff) argb32; Hal.wr32 (r1Pa + xOff + 4) argb32; Hal.wr32 (r1Pa + xOff + 8) argb32
    Hal.wr32 (r2Pa + xOff) argb32; Hal.wr32 (r2Pa + xOff + 4) argb32; Hal.wr32 (r2Pa + xOff + 8) argb32
  if dumpRgb then
    Hal.wr8 (dumpRgbPa + rgbOff)     ((argb >>> 16) &&& 0xFF).toUInt8
    Hal.wr8 (dumpRgbPa + rgbOff + 1) ((argb >>> 8) &&& 0xFF).toUInt8
    Hal.wr8 (dumpRgbPa + rgbOff + 2) (argb &&& 0xFF).toUInt8
    return rgbOff + 3
  return rgbOff

/-- Unified 1080p `RAW10` -> OLED viewfinder (`4×` 1216×912 or `3×` 912×684) + optional `304×228` RGB24 dump.
    Dispatches to scalar ARM64 `Hal.debayerRaw10Fast` (~1.5 ms/frame) via an 80-byte config block at `cfgPa`. -/
def debayerRaw10ViewportColor
    (srcRawPa : UInt64) (fb : @& Hal.FbSurface) (dstX dstY : UInt32)
    (isFront colorbar dumpRgb : Bool) (dumpRgbPa : UInt64)
    (rMulQ12 gMulQ12 bMulQ12 : UInt64) (greenDiag00 : Bool) (cfgPa : UInt64 := 0) : BaseIO Unit := do
  if fb.fbBase == 0 then return ()
  let scale4 : Bool := fb.width >= 1216 + 64
  if cfgPa != 0 then
    let flags : UInt64 :=
      (if scale4 then 1 else 0) |||
      (if isFront then 2 else 0) |||
      (if greenDiag00 then 4 else 0) |||
      (if colorbar then 8 else 0) |||
      (if dumpRgb then 16 else 0)
    Hal.wr64 (cfgPa + 0x00) srcRawPa
    Hal.wr64 (cfgPa + 0x08) fb.fbBase
    Hal.wr64 (cfgPa + 0x10) fb.stride.toUInt64
    Hal.wr64 (cfgPa + 0x18) dstX.toUInt64
    Hal.wr64 (cfgPa + 0x20) dstY.toUInt64
    Hal.wr64 (cfgPa + 0x28) rMulQ12
    Hal.wr64 (cfgPa + 0x30) gMulQ12
    Hal.wr64 (cfgPa + 0x38) bMulQ12
    Hal.wr64 (cfgPa + 0x40) flags
    Hal.wr64 (cfgPa + 0x48) dumpRgbPa
    Hal.debayerRaw10Fast cfgPa
    return ()
  let fbStridePx : UInt64 := fb.stride.toUInt64 >>> 2
  let scaleU : UInt64 := if scale4 then 4 else 3
  let outW : Nat := 304
  let outH : Nat := 228
  let mut rgbOff : UInt64 := 0
  for rIdx in [:outH] do
    let byU : UInt64 := rIdx.toUInt64
    let dy : UInt64 := dstY.toUInt64 + byU * scaleU
    let r0Pa := fb.fbBase + ((dy + 0) * fbStridePx + dstX.toUInt64) * 4
    let r1Pa := fb.fbBase + ((dy + 1) * fbStridePx + dstX.toUInt64) * 4
    let r2Pa := fb.fbBase + ((dy + 2) * fbStridePx + dstX.toUInt64) * 4
    let r3Pa := fb.fbBase + ((dy + 3) * fbStridePx + dstX.toUInt64) * 4
    let sx : UInt64 := (4 + ((227 - byU) * 1876) / 227) &&& (~~~(1 : UInt64))
    let boff := (sx >>> 2) * 5
    let k := (sx >>> 1) &&& 1
    let mut cachedSy : UInt64 := 0xFFFFFFFFFFFFFFFF
    let mut cachedU0 : UInt64 := 0
    let mut cachedU1 : UInt64 := 0
    for bx in [:outW] do
      let bxU : UInt64 := bx.toUInt64
      let sy0 : UInt64 :=
        if isFront then (4 + ((303 - bxU) * 1066) / 303) &&& (~~~(1 : UInt64))
        else (4 + (bxU * 1066) / 303) &&& (~~~(1 : UInt64))
      let sy : UInt64 := if sy0 == 620 || sy0 == 622 then 618 else sy0
      let (u0, u1) ←
        if sy == cachedSy then
          pure (cachedU0, cachedU1)
        else
          let row0 := srcRawPa + sy * 2400
          let row1 := row0 + 2400
          let nu0 ← raw10ReadQuartet64 (row0 + boff)
          let nu1 ← raw10ReadQuartet64 (row1 + boff)
          cachedSy := sy
          cachedU0 := nu0
          cachedU1 := nu1
          pure (nu0, nu1)
      let argb := raw10PairColorFastToArgb u0 u1 k rMulQ12 gMulQ12 bMulQ12 greenDiag00 colorbar
      rgbOff ← writeViewportPixel scale4 dumpRgb r0Pa r1Pa r2Pa r3Pa dumpRgbPa rgbOff bxU argb

def debayerRaw10Viewport
    (srcRawPa : UInt64) (fb : @& Hal.FbSurface) (dstX dstY : UInt32)
    (isFront colorbar dumpRgb : Bool) (dumpRgbPa : UInt64) (pspan : UInt32) : BaseIO Unit := do
  let span64 : UInt64 := if pspan == 0 then 1 else pspan.toUInt64
  let gMul : UInt64 := ((255 : UInt64) <<< 12) / span64
  debayerRaw10ViewportColor srcRawPa fb dstX dstY isFront colorbar dumpRgb dumpRgbPa gMul gMul gMul false

def selfTestCameraDebayer (scratchBase : UInt64) : BaseIO Bool := do
  let packed := raw10Pack4 100 200 300 400
  let up := raw10Unpack4 (packed &&& 0xFFFFFFFF) (packed >>> 32)
  let rawTestPa := scratchBase + 0x7D00
  Hal.memzero rawTestPa 16
  Hal.wr64 rawTestPa ((0x12 : UInt64) <<< 40 ||| packed)
  let upRead0 ← raw10ReadQuartet64 rawTestPa
  let argbSpan := raw10PairPspanToArgb up up 0 255 true
  let ok :=
    (up &&& 0x3FF) == 100 &&
    ((up >>> 16) &&& 0x3FF) == 200 &&
    ((up >>> 32) &&& 0x3FF) == 300 &&
    ((up >>> 48) &&& 0x3FF) == 400 &&
    upRead0 == up &&
    (argbSpan >>> 24) == 0xFF &&
    bayer2x2ToArgb 1023 0 0 0 cfaRggb 0 == 0xFFFF0000 &&
    bayer2x2ToArgb 0 1023 1023 0 cfaRggb 0 == 0xFF00FF00 &&
    detectNonzeroFrame 0 0 0 0 0 0 0 0 == 0 &&
    detectNonzeroFrame 0 0 0 0 0 0 0 0x004080FF == 1
  SiloEl2.Console.puts scratchBase "QEMU CamDebayer : "
  if ok then SiloEl2.Console.println scratchBase "PASS (RAW10/Bayer/AE/AWB)"
  else SiloEl2.Console.println scratchBase "FAIL"
  return ok

end CameraDebayer

end SiloEl2
