import SiloEl1.Hal
import SiloEl1.FontAtlas

/-! Pure Lean 4 Zero-C Framebuffer UI Engine (`SiloEl1.Fb`) — replaces `ln_fb_core.c` + `ln_ttf.c`.

    - Zero C files, zero floating-point math (safe even with `CPTR_EL2` FP/NEON gated off).
    - Fast 64-bit-paired ARGB8888 fills via `Hal.fillU32Rect` and fast integer 4-bit alpha
      anti-aliased proportional text rendering (`SiloEl1.FontAtlas` + `Hal.blendGlyph`).
    - Embedded 96-glyph crisp 8x8 ASCII font kept intact (`drawGlyph`, `drawBitmapText`).
    - Rounded cards, bordered pill buttons, labeled rows, toggles, focusable text inputs,
      3-mode on-screen QWERTY/SYM keyboard, vertical scroll clipping, and persistent
      hit-rect table + app state at `guest_base + 0x0020_0000`. -/

namespace SiloEl1

namespace Fb

/-! ## Silo Dark Palette (ARGB8888) -/

def colBg          : UInt32 := 0xFF0A0F1A
def colCardBg      : UInt32 := 0xFF111827
def colCardBorder  : UInt32 := 0xFF24324D
def colBtnSecBg    : UInt32 := 0xFF182235
def colBtnSecBdr   : UInt32 := 0xFF334155
def colBtnPriBg    : UInt32 := 0xFF2563EB
def colBtnPriBdr   : UInt32 := 0xFF3B82F6
def colBtnDestBg   : UInt32 := 0xFFDC2626
def colBtnDestBdr  : UInt32 := 0xFFEF4444
def colBtnDisBg    : UInt32 := 0xFF0F172A
def colBtnDisBdr   : UInt32 := 0xFF1E293B
def colInputBg     : UInt32 := 0xFF0B1220
def colWhite       : UInt32 := 0xFFF8FAFC
def colMuted       : UInt32 := 0xFF94A3B8
def colSubtle      : UInt32 := 0xFF64748B
def colCyan        : UInt32 := 0xFF22D3EE
def colGreen       : UInt32 := 0xFF22C55E
def colGreenDark   : UInt32 := 0xFF14532D
def colAmber       : UInt32 := 0xFFF59E0B
def colDivider     : UInt32 := 0xFF1F2937

def el1StateOffset : UInt64 := 0x00200000
def appStateOffset : UInt64 := 0x00202000
def fbArenaOffset  : UInt64 := 0x00300000
def hitTableMagic  : UInt64 := 0x53494C4F48495432 -- "SILOHIT2"
def maxHitRects    : UInt64 := 96
def hitLabelOff    : UInt64 := 0x1300 -- 96 x 32 B = 3072 B inside statePa (< 0x2000)
def hitTreeShmOff  : UInt64 := 0x00160000
def hitTreeMagic   : UInt32 := 0x31544853 -- "SHT1" LE

-- Internal UI action IDs (never collide with EL2 action IDs 1..99)
def actBackLocal   : UInt64 := 1000
def actKbdChar     : UInt64 := 2001 -- arg = ASCII byte
def actKbdShift    : UInt64 := 2002 -- arg = target kbd mode (0=abc, 1=ABC)
def actKbdSym      : UInt64 := 2003 -- arg = 2 (SYM)
def actKbdSpc      : UInt64 := 2004
def actKbdBksp     : UInt64 := 2005
def actKbdClr      : UInt64 := 2006
def actKbdSubmit   : UInt64 := 2007

def safeTopFor (_width : UInt64) : UInt64 :=
  152

/-! ## Embedded 8x8 ASCII Font (0x20..0x7F, MSB-left packed `UInt64`) -/

private def fontRows64 : Array UInt64 := #[
  0x0000000000000000, -- ' '
  0x183C3C1818001800, -- '!'
  0x6C6C240000000000, -- '"'
  0x6C6CFE6CFE6C6C00, -- '#'
  0x187EC07C06FC1800, -- '$'
  0xC6CC183066C60000, -- '%'
  0x386C3876DCCC7600, -- '&'
  0x1818300000000000, -- '\''
  0x0C18303030180C00, -- '('
  0x30180C0C0C183000, -- ')'
  0x00663CFF3C660000, -- '*'
  0x0018187E18180000, -- '+'
  0x0000000000181830, -- ','
  0x0000007E00000000, -- '-'
  0x0000000000181800, -- '.'
  0x060C183060C08000, -- '/'
  0x7CC6CEDEF6E67C00, -- '0'
  0x1838181818187E00, -- '1'
  0x7CC6061C3066FE00, -- '2'
  0x7CC6063C06C67C00, -- '3'
  0x1C3C6CCCFE0C1E00, -- '4'
  0xFEC0FC0606C67C00, -- '5'
  0x3860C0FCC6C67C00, -- '6'
  0xFEC60C1830303000, -- '7'
  0x7CC6C67CC6C67C00, -- '8'
  0x7CC6C67E060C7800, -- '9'
  0x0018180000181800, -- ':'
  0x0018180000181830, -- ';'
  0x0C18306030180C00, -- '<'
  0x00007E007E000000, -- '='
  0x6030180C18306000, -- '>'
  0x7CC60C1818001800, -- '?'
  0x7CC6DEDEDEC07800, -- '@'
  0x386CC6FEC6C6C600, -- 'A'
  0xFC66667C6666FC00, -- 'B'
  0x3C66C0C0C0663C00, -- 'C'
  0xF86C6666666CF800, -- 'D'
  0xFE6268786862FE00, -- 'E'
  0xFE6268786860F000, -- 'F'
  0x3C66C0C0CE663E00, -- 'G'
  0xC6C6C6FEC6C6C600, -- 'H'
  0x3C18181818183C00, -- 'I'
  0x1E0C0C0CCCCC7800, -- 'J'
  0xE6666C786C66E600, -- 'K'
  0xF06060606266FE00, -- 'L'
  0xC6EEFEFED6C6C600, -- 'M'
  0xC6E6F6DECEC6C600, -- 'N'
  0x7CC6C6C6C6C67C00, -- 'O'
  0xFC66667C6060F000, -- 'P'
  0x7CC6C6C6D6DE7C0E, -- 'Q'
  0xFC66667C6C66E600, -- 'R'
  0x7CC6E0780EC67C00, -- 'S'
  0xFE5A181818183C00, -- 'T'
  0xC6C6C6C6C6C67C00, -- 'U'
  0xC6C6C6C66C381000, -- 'V'
  0xC6C6D6FEFEEEC600, -- 'W'
  0xC66C38386CC6C600, -- 'X'
  0x6666663C18183C00, -- 'Y'
  0xFEC68C183266FE00, -- 'Z'
  0x3C30303030303C00, -- '['
  0xC06030180C060200, -- '\\'
  0x3C0C0C0C0C0C3C00, -- ']'
  0x10386CC600000000, -- '^'
  0x00000000000000FF, -- '_'
  0x30180C0000000000, -- '`'
  0x0000780C7CCC7600, -- 'a'
  0xE0607C666666DC00, -- 'b'
  0x00007CC6C0C67C00, -- 'c'
  0x1C0C7CCCCCCC7600, -- 'd'
  0x00007CC6FEC07C00, -- 'e'
  0x386C60F86060F000, -- 'f'
  0x000076CCCC7C0CF8, -- 'g'
  0xE0606C766666E600, -- 'h'
  0x1800381818183C00, -- 'i'
  0x06000E060666663C, -- 'j'
  0xE060666C786CE600, -- 'k'
  0x3818181818183C00, -- 'l'
  0x0000ECFED6D6C600, -- 'm'
  0x0000DC6666666600, -- 'n'
  0x00007CC6C6C67C00, -- 'o'
  0x0000DC66667C60F0, -- 'p'
  0x000076CCCC7C0C1E, -- 'q'
  0x0000DC766060F000, -- 'r'
  0x00007CC07C06FC00, -- 's'
  0x3030FC3030361C00, -- 't'
  0x0000CCCCCCCC7600, -- 'u'
  0x0000C6C66C381000, -- 'v'
  0x0000C6D6FEFE6C00, -- 'w'
  0x0000C66C386CC600, -- 'x'
  0x0000C6C6C67E06FC, -- 'y'
  0x0000FE8C1832FE00, -- 'z'
  0x0E18187018180E00, -- '{'
  0x1818180018181800, -- '|'
  0x7018180E18187000, -- '}'
  0x76DC000000000000, -- '~'
  0xFFFFFFFFFFFFFFFF  -- DEL
]

@[inline] private def glyphWord (c : UInt8) : UInt64 :=
  if c >= 0x20 && c <= 0x7F then
    let idx := (c - 0x20).toNat
    if h : idx < fontRows64.size then fontRows64[idx] else 0
  else 0

structure Surface where
  fbPa        : UInt64
  width       : UInt64
  height      : UInt64
  strideBytes : UInt64
  fbBytes     : UInt64
  safeTop     : UInt64
  statePa     : UInt64
  appStatePa  : UInt64
  scrollY     : UInt64
  deriving Inhabited

def mkSurface (guestBase width height : UInt64) (scrollY : UInt64 := 0) : Surface :=
  let stride := width * 4
  { fbPa := guestBase + fbArenaOffset
    width := width
    height := height
    strideBytes := stride
    fbBytes := stride * height
    safeTop := safeTopFor width
    statePa := guestBase + el1StateOffset
    appStatePa := guestBase + appStateOffset
    scrollY := scrollY }

def readViewport (sharedBase : UInt64) : BaseIO (UInt64 × UInt64) := do
  let vpReq0 ← Hal.shmRd64 sharedBase 72
  let vpReq := if vpReq0 == 0 then ((1080 : UInt64) <<< 16) ||| 2424 else vpReq0
  let w0 := (vpReq >>> 16) &&& 0xFFFF
  let h0 := vpReq &&& 0xFFFF
  let w := if w0 < 320 || w0 > 2048 then 1080 else w0
  let h := if h0 < 480 || h0 > 4096 then 2424 else h0
  return (w, h)

/-! ## Scroll & Persistent Hit-Rect Table at `guest_base + 0x0020_0000` -/

-- Layout at `statePa`:
--   +0  : magic (`hitTableMagic`)
--   +8  : count (`0..maxHitRects`)
--   +16 : scrollPx (UInt64)
--   +24 : contentBottomPx (UInt64)
--   +32 + i * 48 : [x, y, w, h, actId, actArg] (6 x UInt64)

def getScroll (guestBase : UInt64) : BaseIO UInt64 := do
  let sp := guestBase + el1StateOffset
  if (← Hal.rd64 sp) != hitTableMagic then return 0
  let cur ← Hal.rd64 (sp + 16)
  let bot ← Hal.rd64 (sp + 24)
  if cur > 0x00100000 || (bot != 0 && cur > bot) then
    Hal.wr64 (sp + 16) 0
    return 0
  return cur

def setScroll (guestBase v : UInt64) : BaseIO Unit := do
  let sp := guestBase + el1StateOffset
  Hal.wr64 (sp + 16) v

def applyScrollDelta (guestBase height deltaRaw : UInt64) : BaseIO UInt64 := do
  let sp := guestBase + el1StateOffset
  if (← Hal.rd64 sp) != hitTableMagic then return 0
  let cur ← Hal.rd64 (sp + 16)
  let bot ← Hal.rd64 (sp + 24)
  let maxScr : UInt64 := if bot > height then bot - height + 80 else 0
  let next : UInt64 :=
    if deltaRaw >= 0x8000000000000000 then
      let neg := 0 - deltaRaw
      if cur > neg then cur - neg else 0
    else
      let cand := cur + deltaRaw
      if cand > maxScr then maxScr else cand
  Hal.wr64 (sp + 16) next
  return next

def resetHitTable (s : Surface) : BaseIO Unit := do
  if (← Hal.rd64 s.statePa) != hitTableMagic then
    Hal.wr64 (s.statePa + 24) 0
  Hal.wr64 s.statePa hitTableMagic
  Hal.wr64 (s.statePa + 8) 0
  Hal.wr64 (s.statePa + 16) s.scrollY

def setContentBottom (s : Surface) (bottomY : UInt64) : BaseIO Unit := do
  Hal.wr64 (s.statePa + 24) bottomY

def addHitRect (s : Surface) (x y w h actId actArg : UInt64)
    (label : String := "") (roleCode : UInt8 := 0) : BaseIO Unit := do
  if y + h <= s.scrollY + s.safeTop then return ()
  let sy0 := if y >= s.scrollY then y - s.scrollY else 0
  let sy1 := y + h - s.scrollY
  let cy0 := if sy0 < s.safeTop then s.safeTop else sy0
  let cy1 := if sy1 > s.height then s.height else sy1
  if cy1 <= cy0 then return ()
  let cnt ← Hal.rd64 (s.statePa + 8)
  if cnt >= maxHitRects then return ()
  let base := s.statePa + 32 + cnt * 48
  Hal.wr64 base x
  Hal.wr64 (base + 8) cy0
  Hal.wr64 (base + 16) w
  Hal.wr64 (base + 24) (cy1 - cy0)
  Hal.wr64 (base + 32) actId
  Hal.wr64 (base + 40) actArg
  let lbase := s.statePa + hitLabelOff + cnt * 32
  let lbs := label.toUTF8
  let ltake := if lbs.size > 28 then 28 else lbs.size
  Hal.wr8 lbase roleCode
  Hal.wr8 (lbase + 1) ltake.toUInt8
  for i in [:ltake] do
    Hal.wr8 (lbase + 2 + i.toUInt64) (lbs.get! i)
  Hal.wr64 (s.statePa + 8) (cnt + 1)

def hitTest (s : Surface) (tx ty : UInt64) : BaseIO (UInt64 × UInt64) := do
  if (← Hal.rd64 s.statePa) != hitTableMagic then return (0, 0)
  let cnt ← Hal.rd64 (s.statePa + 8)
  let n := if cnt > maxHitRects then maxHitRects.toNat else cnt.toNat
  for i in [:n] do
    let base := s.statePa + 32 + i.toUInt64 * 48
    let x ← Hal.rd64 base
    let y ← Hal.rd64 (base + 8)
    let w ← Hal.rd64 (base + 16)
    let h ← Hal.rd64 (base + 24)
    if tx >= x && tx < x + w && ty >= y && ty < y + h then
      let actId ← Hal.rd64 (base + 32)
      let actArg ← Hal.rd64 (base + 40)
      return (actId, actArg)
  return (0, 0)

def getHitCount (s : Surface) : BaseIO UInt64 :=
  Hal.rd64 (s.statePa + 8)

/-! ## Scrolled Drawing Primitives -/

/-- Fill a rectangle in virtual canvas coordinates (auto-applies `s.scrollY` and clips to `[s.safeTop, s.height)`). -/
def fillRect (s : Surface) (x y w h : UInt64) (col : UInt32) : BaseIO Unit := do
  if x >= s.width || w == 0 || h == 0 then return ()
  if y + h <= s.scrollY + s.safeTop then return ()
  let sy0 := if y >= s.scrollY then y - s.scrollY else 0
  let sy1 := y + h - s.scrollY
  let y0 := if sy0 < s.safeTop then s.safeTop else sy0
  let y1 := if sy1 > s.height then s.height else sy1
  if y1 <= y0 then return ()
  let x1Raw := x + w
  let x1 := if x1Raw > s.width then s.width else x1Raw
  if x1 <= x then return ()
  Hal.fillU32Rect s.fbPa s.strideBytes x y0 (x1 - x) (y1 - y0) col

def clearCanvas (s : Surface) (col : UInt32 := colBg) : BaseIO Unit := do
  if s.height > s.safeTop then
    Hal.fillU32Rect s.fbPa s.strideBytes 0 s.safeTop s.width (s.height - s.safeTop) col

/-- Smooth rounded-corner filled rectangle (integer radius `r`, zero hairline artifacts). -/
def fillRoundedRect (s : Surface) (x y w h r : UInt64) (col : UInt32) : BaseIO Unit := do
  if w == 0 || h == 0 then return ()
  if y + h <= s.scrollY + s.safeTop || y >= s.scrollY + s.height then return ()
  let rad := if r * 2 > h then h / 2 else if r * 2 > w then w / 2 else r
  if rad == 0 then
    fillRect s x y w h col
    return ()
  if h > rad * 2 then
    fillRect s x (y + rad) w (h - rad * 2) col
  let r2 := rad * rad
  for row in [:rad.toNat] do
    let dy := rad - row.toUInt64
    let dy2 := dy * dy
    let mut dx : UInt64 := rad
    for k in [:rad.toNat + 1] do
      let rem := rad - k.toUInt64
      if rem * rem + dy2 <= r2 then
        dx := k.toUInt64
        break
    let stripW := if w > dx * 2 then w - dx * 2 else 0
    if stripW > 0 then
      fillRect s (x + dx) (y + row.toUInt64) stripW 1 col
      fillRect s (x + dx) (y + h - 1 - row.toUInt64) stripW 1 col

def drawCard (s : Surface) (x y w h r : UInt64) (bg border : UInt32) : BaseIO Unit := do
  fillRoundedRect s x y w h r border
  if w > 4 && h > 4 then
    let ir := if r > 2 then r - 2 else 0
    fillRoundedRect s (x + 2) (y + 2) (w - 4) (h - 4) ir bg

def drawDivider (s : Surface) (x y w : UInt64) : BaseIO Unit :=
  fillRect s x y w 2 colDivider

def drawGlyph (s : Surface) (x y scale : UInt64) (ch : UInt8) (fg : UInt32) : BaseIO Unit := do
  if y + 8 * scale <= s.scrollY + s.safeTop || y >= s.scrollY + s.height then return ()
  let gw := glyphWord ch
  if gw == 0 then return ()
  for row in [:8] do
    let shift : UInt64 := (7 - row).toUInt64 * 8
    let bits := (gw >>> shift) &&& 0xFF
    if bits != 0 then
      let py := y + row.toUInt64 * scale
      for col in [:8] do
        if ((bits >>> (7 - col).toUInt64) &&& 1) != 0 then
          fillRect s (x + col.toUInt64 * scale) py scale scale fg

def drawBitmapText (s : Surface) (x y scale : UInt64) (text : String) (fg : UInt32) : BaseIO Unit := do
  if y + 8 * scale <= s.scrollY + s.safeTop || y >= s.scrollY + s.height then return ()
  let bs := text.toUTF8
  let adv := 8 * scale
  for i in [:bs.size] do
    let px := x + i.toUInt64 * adv
    if px + adv > s.width then break
    let ch := bs.get! i
    if ch != 0x20 then
      drawGlyph s px y scale ch fg

/-! ## Anti-Aliased Proportional Text & Alpha-Blend Primitives (Zero-FP) -/

@[inline] def scaleToPropSize (scale : UInt64) : UInt8 :=
  if scale <= 2 then FontAtlas.sizeCaption
  else if scale == 3 then FontAtlas.sizeBody
  else if scale == 4 then FontAtlas.sizeHeading
  else FontAtlas.sizeTitle

/-- Blend a translucent rectangle in virtual canvas coordinates (auto-applies `s.scrollY` and clips). -/
def blendRect (s : Surface) (x y w h : UInt64) (col : UInt32) (alpha : UInt8) : BaseIO Unit := do
  if x >= s.width || w == 0 || h == 0 || alpha == 0 then return ()
  if y + h <= s.scrollY + s.safeTop then return ()
  let sy0 := if y >= s.scrollY then y - s.scrollY else 0
  let sy1 := y + h - s.scrollY
  let y0 := if sy0 < s.safeTop then s.safeTop else sy0
  let y1 := if sy1 > s.height then s.height else sy1
  if y1 <= y0 then return ()
  let x1Raw := x + w
  let x1 := if x1Raw > s.width then s.width else x1Raw
  if x1 <= x then return ()
  Hal.blendU32Rect s.fbPa s.strideBytes x y0 (x1 - x) (y1 - y0) col alpha

/-- Two's-complement signed 64-bit helper over `UInt64` (zero `Int` / `MiniRt` deps). -/
@[inline] def s64SignBit : UInt64 := 0x8000000000000000
@[inline] def s64Le (a b : UInt64) : Bool := (a ^^^ s64SignBit) <= (b ^^^ s64SignBit)
@[inline] def s64Lt (a b : UInt64) : Bool := (a ^^^ s64SignBit) <  (b ^^^ s64SignBit)

/-- Draw a single pre-rasterized anti-aliased glyph in screen coordinates (`penX`, `lineTop` are two's-complement `UInt64`).
    Returns `(advance, drewInk)`. -/
def drawPropGlyphScreen (s : Surface) (penX lineTop : UInt64) (sizeIdx : UInt8) (cp : UInt32)
    (fg : UInt32) (clipX0 clipY0 clipX1 clipY1 : UInt64) : BaseIO (UInt64 × Bool) := do
  let gm := FontAtlas.glyphMeta sizeIdx (FontAtlas.cpSlot cp)
  let adv := FontAtlas.metaAdvance gm
  let gw := FontAtlas.metaWidth gm
  let gh := FontAtlas.metaHeight gm
  let dlen := FontAtlas.metaDataLen gm
  if gw == 0 || gh == 0 || dlen == 0 then
    return (adv, false)
  let gx : UInt64 := penX + FontAtlas.metaXOffBias gm - 16
  let gy : UInt64 := lineTop + FontAtlas.metaTopOff gm
  if s64Le (gx + gw) clipX0 || s64Le clipX1 gx ||
     s64Le (gy + gh) clipY0 || s64Le clipY1 gy then
    return (adv, false)
  let dstXB := gx + 4096
  let dstYB := gy + 4096
  let cx0B := clipX0 + 4096
  let cy0B := clipY0 + 4096
  let cx1B := clipX1 + 4096
  let cy1B := clipY1 + 4096
  Hal.blendGlyph s.fbPa s.strideBytes dstXB dstYB cx0B cy0B cx1B cy1B
    FontAtlas.atlasData (FontAtlas.metaDataOff gm) dlen gw fg
  return (adv, true)

/-- Draw anti-aliased proportional text in screen coordinates (`x`, `y` two's-complement `UInt64`) clipped to `[clipX0, clipX1) × [clipY0, clipY1)`.
    Returns number of visible glyphs drawn. -/
def drawPropTextScreen (s : Surface) (x y : UInt64) (sizeIdx : UInt8) (text : String) (fg : UInt32)
    (clipX0 clipY0 clipX1 clipY1 : UInt64) : BaseIO UInt64 := do
  if clipX1 <= clipX0 || clipY1 <= clipY0 then return 0
  let lh := FontAtlas.lineHeight sizeIdx
  if s64Le (y + lh) clipY0 || s64Le clipY1 y then
    return 0
  let ns := FontAtlas.normalizeText text
  let n := ns.utf8ByteSize
  let mut i : Nat := 0
  let mut penX : UInt64 := x
  let mut glyphs : UInt64 := 0
  while i < n do
    let (cp, nxt) := FontAtlas.nextCodepoint ns i
    i := nxt
    if cp == 0x0A || cp == 0x0D then continue
    if s64Le clipX1 penX then break
    let (adv, drew) ← drawPropGlyphScreen s penX y sizeIdx cp fg clipX0 clipY0 clipX1 clipY1
    if drew then glyphs := glyphs + 1
    penX := penX + adv
  return glyphs

/-- Draw anti-aliased proportional text in virtual canvas coordinates (auto-applies `s.scrollY` and clips). -/
def drawPropText (s : Surface) (x y : UInt64) (sizeIdx : UInt8) (text : String) (fg : UInt32) : BaseIO Unit := do
  let lh := FontAtlas.lineHeight sizeIdx
  if y + lh <= s.scrollY + s.safeTop || y >= s.scrollY + s.height then return ()
  let sy : UInt64 := y - s.scrollY
  let _ ← drawPropTextScreen s x sy sizeIdx text fg 0 s.safeTop s.width s.height

def drawPropTextCentered (s : Surface) (boxX boxY boxW boxH : UInt64) (sizeIdx : UInt8)
    (text : String) (fg : UInt32) : BaseIO Unit := do
  let pad : UInt64 := if boxW > 16 then 8 else 0
  let maxW := if boxW > pad * 2 then boxW - pad * 2 else boxW
  let clipped := FontAtlas.truncateToWidth sizeIdx text maxW
  let tw := FontAtlas.measureText sizeIdx clipped
  let lh := FontAtlas.lineHeight sizeIdx
  let tx := if boxW > tw then boxX + (boxW - tw) / 2 else boxX
  let ty := if boxH > lh then boxY + (boxH - lh) / 2 else boxY
  drawPropText s tx ty sizeIdx clipped fg

def drawText (s : Surface) (x y scale : UInt64) (text : String) (fg : UInt32) : BaseIO Unit :=
  drawPropText s x y (scaleToPropSize scale) text fg

def drawTextCentered (s : Surface) (boxX boxY boxW boxH scale : UInt64) (text : String) (fg : UInt32) : BaseIO Unit :=
  drawPropTextCentered s boxX boxY boxW boxH (scaleToPropSize scale) text fg

/-! ## High-Level UI Widgets -/

/-- Style: 0=secondary, 1=primary, 2=destructive, 3=disabled. -/
def drawButton (s : Surface) (x y w h : UInt64) (label : String) (style : UInt8)
    (actId actArg : UInt64) (textScale : UInt64 := 4) : BaseIO Unit := do
  let (bg, bdr, fg) :=
    if style == 1 then (colBtnPriBg, colBtnPriBdr, colWhite)
    else if style == 2 then (colBtnDestBg, colBtnDestBdr, colWhite)
    else if style == 3 then (colBtnDisBg, colBtnDisBdr, colSubtle)
    else (colBtnSecBg, colBtnSecBdr, colWhite)
  drawCard s x y w h 22 bg bdr
  drawTextCentered s x y w h textScale label fg
  if style != 3 && actId != 0 then
    addHitRect s x y w h actId actArg label 0

def drawHeaderBar (s : Surface) (padX : UInt64) (title : String) (showBack : Bool)
    (badge : String := "") : BaseIO UInt64 := do
  let titleSize : UInt8 := if s.width >= 1200 then FontAtlas.sizeTitle else FontAtlas.sizeHeading
  let tlh := FontAtlas.lineHeight titleSize
  let y : UInt64 := s.safeTop + 28
  if showBack then
    let bw : UInt64 := if s.width >= 1200 then 210 else 184
    let bh : UInt64 := if s.width >= 1200 then 76 else 68
    drawButton s padX y bw bh "< Back" 0 actBackLocal 0 3
    let ty := if bh > tlh then y + (bh - tlh) / 2 else y
    drawPropText s (padX + bw + 28) ty titleSize title colWhite
    if badge.utf8ByteSize > 0 then
      let bsz := FontAtlas.sizeCaption
      let btw := FontAtlas.measureText bsz badge
      let blh := FontAtlas.lineHeight bsz
      if s.width > padX + btw then
        let by_ := if bh > blh then y + (bh - blh) / 2 else y
        drawPropText s (s.width - padX - btw) by_ bsz badge colCyan
    return y + bh + 30
  else
    drawPropText s padX y titleSize title colWhite
    if badge.utf8ByteSize > 0 then
      let bsz := FontAtlas.sizeCaption
      let btw := FontAtlas.measureText bsz badge
      let blh := FontAtlas.lineHeight bsz
      let by_ := if tlh > blh then y + (tlh - blh) / 2 else y
      let titleW := FontAtlas.measureText titleSize title
      if s.width > padX * 2 + titleW + 24 + btw then
        drawPropText s (s.width - padX - btw) by_ bsz badge colCyan
      else if padX + titleW + 24 < s.width then
        drawPropText s (padX + titleW + 24) by_ bsz badge colCyan
    return y + tlh + 26

def drawLabeledRow (s : Surface) (x y w h : UInt64) (label val : String)
    (valCol : UInt32 := colWhite) (scale : UInt64 := 3) : BaseIO Unit := do
  let sz := scaleToPropSize scale
  let th := FontAtlas.lineHeight sz
  let ty := if h > th then y + (h - th) / 2 else y
  let lBudget := if w > 80 then w * 44 / 100 else w / 2
  let lStr := FontAtlas.truncateToWidth sz label lBudget
  let lw := FontAtlas.measureText sz lStr
  drawPropText s (x + 20) ty sz lStr colMuted
  let rSpace := if w > 56 + lw then w - 56 - lw else 40
  let vStr := FontAtlas.truncateToWidth sz val rSpace
  let vw := FontAtlas.measureText sz vStr
  let vx := if x + w > 20 + vw then x + w - 20 - vw else x + 20
  drawPropText s vx ty sz vStr valCol

def drawToggleRow (s : Surface) (x y w h : UInt64) (label : String) (on : Bool)
    (actId actArg : UInt64) (scale : UInt64 := 3) : BaseIO Unit := do
  drawCard s x y w h 18 colBtnSecBg colBtnSecBdr
  let sz := scaleToPropSize scale
  let th := FontAtlas.lineHeight sz
  let ty := if h > th then y + (h - th) / 2 else y
  let pillW : UInt64 := 116
  let lblMax := if w > pillW + 64 then w - pillW - 64 else 80
  drawPropText s (x + 24) ty sz (FontAtlas.truncateToWidth sz label lblMax) colWhite
  let pillH : UInt64 := if h > 28 then h - 28 else h
  let pillX := x + w - 20 - pillW
  let pillY := y + (h - pillH) / 2
  let (pBg, pBdr, pLbl) :=
    if on then (colGreenDark, colGreen, "ON")
    else (colInputBg, colSubtle, "OFF")
  drawCard s pillX pillY pillW pillH 16 pBg pBdr
  drawPropTextCentered s pillX pillY pillW pillH FontAtlas.sizeBody pLbl (if on then colGreen else colMuted)
  addHitRect s x y w h actId actArg label 1

def drawInputBox (s : Surface) (x y w h : UInt64) (label placeholder val : String)
    (focused : Bool) (actId actArg : UInt64) : BaseIO Unit := do
  let bdr := if focused then colCyan else colCardBorder
  drawCard s x y w h 18 colInputBg bdr
  drawPropText s (x + 20) (y + 10) FontAtlas.sizeCaption label (if focused then colCyan else colMuted)
  let maxW := if w > 40 then w - 40 else w
  let isEmpty := val.utf8ByteSize == 0
  let disp := FontAtlas.truncateToWidth FontAtlas.sizeBody (if isEmpty then placeholder else val) maxW
  drawPropText s (x + 20) (y + 46) FontAtlas.sizeBody disp (if isEmpty then colSubtle else colWhite)
  if actId != 0 then
    addHitRect s x y w h actId actArg label 2

/-! ## 3-Mode On-Screen Keyboard (`0=abc`, `1=ABC`, `2=SYM`) -/

private def drawCharKeyRow (s : Surface) (x y rowW keyH : UInt64) (keys : String) : BaseIO Unit := do
  let bs := keys.toUTF8
  let n := bs.size.toUInt64
  if n == 0 then return ()
  let gap : UInt64 := 8
  let kw := (rowW - gap * (n - 1)) / n
  for i in [:bs.size] do
    let ch := bs.get! i
    let kx := x + i.toUInt64 * (kw + gap)
    let lbl := String.ofList [Char.ofNat ch.toNat]
    drawButton s kx y kw keyH lbl 0 actKbdChar ch.toUInt64 3

def drawKeyboard (s : Surface) (padX y0 cardW : UInt64) (kbdMode : UInt8) (submitLbl : String) : BaseIO UInt64 := do
  let keyH : UInt64 := if s.height >= 2600 then 86 else 74
  let rowGap : UInt64 := 12
  let kPad : UInt64 := 16
  let innerW := cardW - kPad * 2
  let nRows : UInt64 := 5
  let cardH := kPad * 2 + nRows * keyH + (nRows - 1) * rowGap
  drawCard s padX y0 cardW cardH 24 colCardBg colCardBorder
  let mut y := y0 + kPad
  let x := padX + kPad
  let gap : UInt64 := 8

  -- Row 0: digits 1..0
  drawCharKeyRow s x y innerW keyH "1234567890"
  y := y + keyH + rowGap

  if kbdMode == 1 then
    drawCharKeyRow s x y innerW keyH "QWERTYUIOP"
    y := y + keyH + rowGap
    drawCharKeyRow s x y innerW keyH "ASDFGHJKL"
    y := y + keyH + rowGap
    -- aa + ZXCVBNM + <=
    let kw := (innerW - gap * 8) / 9
    drawButton s x y kw keyH "aa" 0 actKbdShift 0 3
    let r3 := "ZXCVBNM".toUTF8
    for i in [:r3.size] do
      let ch := r3.get! i
      drawButton s (x + (i + 1).toUInt64 * (kw + gap)) y kw keyH (String.ofList [Char.ofNat ch.toNat]) 0 actKbdChar ch.toUInt64 3
    drawButton s (x + 8 * (kw + gap)) y kw keyH "<=" 0 actKbdBksp 0 3
    y := y + keyH + rowGap
    let bw := (innerW - gap * 3) / 4
    drawButton s x y bw keyH "SYM" 0 actKbdSym 2 3
    drawButton s (x + bw + gap) y bw keyH "SPC" 0 actKbdSpc 0 3
    drawButton s (x + (bw + gap) * 2) y bw keyH "CLR" 0 actKbdClr 0 3
    drawButton s (x + (bw + gap) * 3) y bw keyH submitLbl 1 actKbdSubmit 0 3
  else if kbdMode == 2 then
    drawCharKeyRow s x y innerW keyH "!@#$%^&*()"
    y := y + keyH + rowGap
    drawCharKeyRow s x y innerW keyH "-_=+[]{}\\|~"
    y := y + keyH + rowGap
    -- 10 symbols + <= (11 keys on row 4)
    let kw := (innerW - gap * 10) / 11
    let r3 := ";:'\",.<>/?".toUTF8
    for i in [:r3.size] do
      let ch := r3.get! i
      drawButton s (x + i.toUInt64 * (kw + gap)) y kw keyH (String.ofList [Char.ofNat ch.toNat]) 0 actKbdChar ch.toUInt64 3
    drawButton s (x + 10 * (kw + gap)) y kw keyH "<=" 0 actKbdBksp 0 3
    y := y + keyH + rowGap
    -- Row 5 (matches abc/ABC 5-row height): abc, `, SPC, CLR, submitLbl
    let bw := (innerW - gap * 4) / 5
    drawButton s x y bw keyH "abc" 0 actKbdShift 0 3
    drawButton s (x + bw + gap) y bw keyH "`" 0 actKbdChar 0x60 3
    drawButton s (x + (bw + gap) * 2) y bw keyH "SPC" 0 actKbdSpc 0 3
    drawButton s (x + (bw + gap) * 3) y bw keyH "CLR" 0 actKbdClr 0 3
    drawButton s (x + (bw + gap) * 4) y bw keyH submitLbl 1 actKbdSubmit 0 3
  else
    drawCharKeyRow s x y innerW keyH "qwertyuiop"
    y := y + keyH + rowGap
    drawCharKeyRow s x y innerW keyH "asdfghjkl"
    y := y + keyH + rowGap
    let kw := (innerW - gap * 8) / 9
    drawButton s x y kw keyH "Aa" 0 actKbdShift 1 3
    let r3 := "zxcvbnm".toUTF8
    for i in [:r3.size] do
      let ch := r3.get! i
      drawButton s (x + (i + 1).toUInt64 * (kw + gap)) y kw keyH (String.ofList [Char.ofNat ch.toNat]) 0 actKbdChar ch.toUInt64 3
    drawButton s (x + 8 * (kw + gap)) y kw keyH "<=" 0 actKbdBksp 0 3
    y := y + keyH + rowGap
    let bw := (innerW - gap * 3) / 4
    drawButton s x y bw keyH "SYM" 0 actKbdSym 2 3
    drawButton s (x + bw + gap) y bw keyH "SPC" 0 actKbdSpc 0 3
    drawButton s (x + (bw + gap) * 2) y bw keyH "CLR" 0 actKbdClr 0 3
    drawButton s (x + (bw + gap) * 3) y bw keyH submitLbl 1 actKbdSubmit 0 3

  return y0 + cardH

/-! ## Interactive Frame Submit Helper -/

/-- Fast-path exit when a tap or key event resolves to a non-zero EL2 action (`actId != 0`):
    skips rendering and compositing a throwaway pre-action frame since EL2 immediately
    executes `handleEl1Action` and re-renders the post-action state (`evType == 0`). -/
def submitActionOnly (sharedBase : UInt64) (s : Surface)
    (selectedTab actId actArg : UInt64) : BaseIO Unit := do
  Hal.shmWr64 sharedBase 80 actId
  Hal.shmWr64 sharedBase 81 actArg
  Hal.shmWr64 sharedBase 82 selectedTab
  Hal.shmWr64 sharedBase 83 s.scrollY
  Hal.dmb
  let _ ← Hal.callHvc 4 1 0 0

private def fbJsonEsc (bs : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity (bs.size + 8)
  for i in [:bs.size] do
    let c := bs.get! i
    if c == 34 || c == 92 then out := out.push 92 |>.push c
    else if c < 32 || c > 126 then out := out.push 32
    else out := out.push c
  return (String.fromUTF8? out).getD ""

private def writeFbHitTreeShm (sharedBase : UInt64) (s : Surface) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let cnt0 ← getHitCount s
  let n := if cnt0 > maxHitRects then maxHitRects.toNat else cnt0.toNat
  let mut js := "{\"kind\":\"fb\",\"w\":" ++ Nat.repr s.width.toNat ++
    ",\"h\":" ++ Nat.repr s.height.toNat ++
    ",\"scrollY\":" ++ Nat.repr s.scrollY.toNat ++
    ",\"modal\":false,\"nodes\":["
  for i in [:n] do
    let base := s.statePa + 32 + i.toUInt64 * 48
    let x ← Hal.rd64 base
    let y ← Hal.rd64 (base + 8)
    let w ← Hal.rd64 (base + 16)
    let h ← Hal.rd64 (base + 24)
    let actId ← Hal.rd64 (base + 32)
    let actArg ← Hal.rd64 (base + 40)
    let lbase := s.statePa + hitLabelOff + i.toUInt64 * 32
    let rc ← Hal.rd8 lbase
    let llen0 ← Hal.rd8 (lbase + 1)
    let llen := if llen0.toNat > 28 then 28 else llen0.toNat
    let mut lbs := ByteArray.emptyWithCapacity llen
    for k in [:llen] do
      lbs := lbs.push (← Hal.rd8 (lbase + 2 + k.toUInt64))
    let role := if rc == 1 then "toggle" else if rc == 2 then "field" else "button"
    if i > 0 then js := js ++ ","
    js := js ++ "{\"id\":\"\",\"pid\":\"\",\"role\":\"" ++ role ++
      "\",\"label\":\"" ++ fbJsonEsc lbs ++
      "\",\"value\":\"\",\"x\":" ++ Nat.repr x.toNat ++
      ",\"y\":" ++ Nat.repr y.toNat ++
      ",\"w\":" ++ Nat.repr w.toNat ++
      ",\"h\":" ++ Nat.repr h.toNat ++
      ",\"act\":" ++ Nat.repr actId.toNat ++
      ",\"arg\":" ++ Nat.repr actArg.toNat ++
      ",\"int\":true,\"en\":true,\"foc\":false,\"tog\":false,\"clip\":false,\"trunc\":false,\"obs\":false,\"mod\":false,\"ph\":false,\"txt\":false}"
  js := js ++ "],\"issues\":[]}"
  let outBs := js.toUTF8
  let outN := if outBs.size > 122880 then 122880 else outBs.size
  let dst := sharedBase + hitTreeShmOff
  for i in [:outN] do
    Hal.wr8 (dst + 8 + i.toUInt64) (outBs.get! i)
  Hal.wr32 (dst + 4) outN.toUInt32
  Hal.dmb
  Hal.wr32 dst hitTreeMagic

def submitInteractiveFrame (sharedBase : UInt64) (s : Surface)
    (selectedTab actId actArg : UInt64) : BaseIO Unit := do
  writeFbHitTreeShm sharedBase s
  let fbHash ← Hal.fbHashFast64 s.fbPa s.fbBytes
  let hitCnt ← getHitCount s
  let vpOut := (s.width <<< 16) ||| s.height
  Hal.shmWr64 sharedBase 40 1
  Hal.shmWr64 sharedBase 41 0
  Hal.shmWr64 sharedBase 42 hitCnt
  Hal.shmWr64 sharedBase 43 96
  Hal.shmWr64 sharedBase 44 s.fbPa
  Hal.shmWr64 sharedBase 45 s.fbBytes
  Hal.shmWr64 sharedBase 46 1
  Hal.shmWr64 sharedBase 80 actId
  Hal.shmWr64 sharedBase 81 actArg
  Hal.shmWr64 sharedBase 82 selectedTab
  Hal.shmWr64 sharedBase 83 s.scrollY
  Hal.dmb
  let _ ← Hal.callHvc 5 fbHash s.safeTop vpOut
  let _ ← Hal.callHvc 4 1 0 0

end Fb
end SiloEl1
