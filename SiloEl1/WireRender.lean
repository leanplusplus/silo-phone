import SiloEl1.Hal
import SiloEl1.FontAtlas
import SiloEl1.Fb

/-! Pure Lean 4 Zero-C `LeanNative.Wire` JSON & View-Tree Renderer (`SiloEl1.WireRender`).

    Replaces `ln_fb_core.c` (3,900 LOC), `ln_ttf.c` (1,092 LOC), `ln_unikernel_wire.c`,
    and `mv_wire.c` (611 LOC) for zero-C `WinnowEl1` and `MailVaultEl1`.

    - Zero C files, zero floating-point math, zero `Int` / `Init` stdlib runtime dependencies
      (`UNDEF=0` against `El1NativeHal` + `MiniRt` + `Mini`).
    - Pre-rasterized 4-bit anti-aliased proportional font (`SiloEl1.FontAtlas`, SIL OFL Lato).
    - Supports all 29 LeanNative Wire node types, `Decor` flattening, dark/light WCAG AA palettes,
      word wrapping, badges, cards, buttons, inputs/secureFields/textAreas, toggles, pickers,
      steppers, disclosures, progress bars, icons, QR codes, empty states, tabs dock, split panes,
      modal sheets & alerts with translucent scrim, vertical scroll (main + modal + scroll-into-view),
      exact tap hit-testing (`TapAction`), and integer WCAG 2.1 visual audit (`auditVisual`). -/

namespace SiloEl1
namespace WireRender

/-! ## Two's-Complement Signed 64-bit Arithmetic over `UInt64` (Zero `Int` Runtime Deps) -/

abbrev S64 := UInt64

@[inline] private def s64Sign : S64 := 0x8000000000000000
@[inline] def s64Lt (a b : S64) : Bool := (a ^^^ s64Sign) < (b ^^^ s64Sign)
@[inline] def s64Le (a b : S64) : Bool := (a ^^^ s64Sign) <= (b ^^^ s64Sign)
@[inline] def s64Gt (a b : S64) : Bool := s64Lt b a
@[inline] def s64Ge (a b : S64) : Bool := s64Le b a
@[inline] def s64IsNeg (a : S64) : Bool := a >= s64Sign
@[inline] def s64Neg (a : S64) : S64 := 0 - a
@[inline] def s64Abs (a : S64) : S64 := if a >= s64Sign then 0 - a else a
@[inline] def s64Min (a b : S64) : S64 := if s64Lt a b then a else b
@[inline] def s64Max (a b : S64) : S64 := if s64Gt a b then a else b
@[inline] def s64Clamp (v lo hi : S64) : S64 := s64Max lo (s64Min v hi)
@[inline] def s64ToNat0 (a : S64) : Nat := if a >= s64Sign then 0 else a.toNat
@[inline] def s64DivPos (a d : S64) : S64 :=
  if d == 0 then 0
  else if a >= s64Sign then 0 - ((0 - a) / d)
  else a / d

/-! ## Core Geometry, Config & Palette (Zero Floating Point) -/

structure Rect where
  x : S64 := 0
  y : S64 := 0
  w : S64 := 0
  h : S64 := 0
  deriving Inhabited, BEq

def Rect.intersect (a b : Rect) : Rect :=
  let x0 := s64Max a.x b.x
  let y0 := s64Max a.y b.y
  let x1 := s64Min (a.x + a.w) (b.x + b.w)
  let y1 := s64Min (a.y + a.h) (b.y + b.h)
  let rw := if s64Gt x1 x0 then x1 - x0 else 0
  let rh := if s64Gt y1 y0 then y1 - y0 else 0
  ⟨x0, y0, rw, rh⟩

def Rect.contains (r : Rect) (px py : S64) : Bool :=
  s64Gt r.w 0 && s64Gt r.h 0 &&
  s64Ge px r.x && s64Lt px (r.x + r.w) &&
  s64Ge py r.y && s64Lt py (r.y + r.h)

structure Config where
  widthPx      : Nat := 1080
  heightPx     : Nat := 2424
  scaleNum     : Nat := 11 -- 11/4 = 2.75x (1080x2424), 13/4 = 3.25x (1344x2992)
  scaleDen     : Nat := 4
  safeTopPx    : Nat := 152
  safeBottomPx : Nat := 2388
  dark         : Bool := true
  deriving Inhabited

def Config.forViewport (w h : Nat) (dark : Bool := true) : Config :=
  if w >= 1200 then
    { widthPx := w, heightPx := h, scaleNum := 13, scaleDen := 4,
      safeTopPx := 152, safeBottomPx := if h > 36 then h - 36 else h, dark := dark }
  else
    { widthPx := w, heightPx := h, scaleNum := 11, scaleDen := 4,
      safeTopPx := 152, safeBottomPx := if h > 36 then h - 36 else h, dark := dark }

@[inline] def pt (cfg : Config) (pts : Nat) : Nat :=
  (pts * cfg.scaleNum + cfg.scaleDen / 2) / cfg.scaleDen

structure Palette where
  canvas             : UInt32
  card               : UInt32
  elevated           : UInt32
  border             : UInt32
  divider            : UInt32
  primary            : UInt32
  primaryText        : UInt32
  destructive        : UInt32
  destructiveText    : UInt32
  secondaryBtn       : UInt32
  secondaryBtnBorder : UInt32
  secondaryBtnText   : UInt32
  disabledBg         : UInt32
  disabledText       : UInt32
  text               : UInt32
  secondary          : UInt32
  placeholder        : UInt32
  accent             : UInt32
  positive           : UInt32
  negative           : UInt32
  warning            : UInt32
  badgePosBg         : UInt32
  badgePosFg         : UInt32
  badgeNegBg         : UInt32
  badgeNegFg         : UInt32
  badgeWarnBg        : UInt32
  badgeWarnFg        : UInt32
  badgeTintBg        : UInt32
  badgeTintFg        : UInt32
  inputBg            : UInt32
  rowSel             : UInt32
  toggleOn           : UInt32
  toggleOff          : UInt32
  toggleThumb        : UInt32
  navBg              : UInt32
  dockBg             : UInt32
  dockPill           : UInt32
  scrimRgb           : UInt32
  scrimAlpha         : UInt8
  deriving Inhabited

def getPalette (dark : Bool) : Palette :=
  if dark then
    { canvas             := 0xFF0B1120
      card               := 0xFF162033
      elevated           := 0xFF1E293B
      border             := 0xFF334155
      divider            := 0xFF263348
      primary            := 0xFF2563EB
      primaryText        := 0xFFFFFFFF
      destructive        := 0xFFB91C1C
      destructiveText    := 0xFFFFFFFF
      secondaryBtn       := 0xFF1E293B
      secondaryBtnBorder := 0xFF3B4C63
      secondaryBtnText   := 0xFFF8FAFC
      disabledBg         := 0xFF1E293B
      disabledText       := 0xFF64748B
      text               := 0xFFF8FAFC
      secondary          := 0xFFCBD5E1
      placeholder        := 0xFF94A3B8
      accent             := 0xFF60A5FA
      positive           := 0xFF4ADE80
      negative           := 0xFFF87171
      warning            := 0xFFFBBF24
      badgePosBg         := 0xFF14532D
      badgePosFg         := 0xFF86EFAC
      badgeNegBg         := 0xFF450A0A
      badgeNegFg         := 0xFFFCA5A5
      badgeWarnBg        := 0xFF451A03
      badgeWarnFg        := 0xFFFDE047
      badgeTintBg        := 0xFF172554
      badgeTintFg        := 0xFF93C5FD
      inputBg            := 0xFF0F172A
      rowSel             := 0xFF1E3A5F
      toggleOn           := 0xFF16A34A
      toggleOff          := 0xFF334155
      toggleThumb        := 0xFFFFFFFF
      navBg              := 0xFF0B1120
      dockBg             := 0xFF162033
      dockPill           := 0xFF172554
      scrimRgb           := 0xFF020617
      scrimAlpha         := 175 }
  else
    { canvas             := 0xFFF2F4F8
      card               := 0xFFFFFFFF
      elevated           := 0xFFE2E8F0
      border             := 0xFFCBD5E1
      divider            := 0xFFE2E8F0
      primary            := 0xFF1D4ED8
      primaryText        := 0xFFFFFFFF
      destructive        := 0xFFB91C1C
      destructiveText    := 0xFFFFFFFF
      secondaryBtn       := 0xFFE2E8F0
      secondaryBtnBorder := 0xFFCBD5E1
      secondaryBtnText   := 0xFF0F172A
      disabledBg         := 0xFFE2E8F0
      disabledText       := 0xFF94A3B8
      text               := 0xFF0F172A
      secondary          := 0xFF475569
      placeholder        := 0xFF64748B
      accent             := 0xFF1D4ED8
      positive           := 0xFF166534
      negative           := 0xFFB91C1C
      warning            := 0xFF92400E
      badgePosBg         := 0xFFDCFCE7
      badgePosFg         := 0xFF166534
      badgeNegBg         := 0xFFFEE2E2
      badgeNegFg         := 0xFF991B1B
      badgeWarnBg        := 0xFFFEF3C7
      badgeWarnFg        := 0xFF92400E
      badgeTintBg        := 0xFFDBEAFE
      badgeTintFg        := 0xFF1E40AF
      inputBg            := 0xFFF8FAFC
      rowSel             := 0xFFDBEAFE
      toggleOn           := 0xFF15803D
      toggleOff          := 0xFFCBD5E1
      toggleThumb        := 0xFFFFFFFF
      navBg              := 0xFFF2F4F8
      dockBg             := 0xFFFFFFFF
      dockPill           := 0xFFDBEAFE
      scrimRgb           := 0xFF0F172A
      scrimAlpha         := 120 }

private def toneFg (p : Palette) (tone : String) (dflt : UInt32) : UInt32 :=
  if tone == "secondary" then p.secondary
  else if tone == "tint" then p.accent
  else if tone == "positive" then p.positive
  else if tone == "negative" then p.negative
  else if tone == "warning" then p.warning
  else dflt

private def badgeColors (p : Palette) (tone : String) : UInt32 × UInt32 :=
  if tone == "positive" then (p.badgePosBg, p.badgePosFg)
  else if tone == "negative" then (p.badgeNegBg, p.badgeNegFg)
  else if tone == "warning" then (p.badgeWarnBg, p.badgeWarnFg)
  else (p.badgeTintBg, p.badgeTintFg)

/-! ## Pluggable ARGB8888 Pixel Backend (Bare-Metal EL1 + Host Offline PNG) -/

structure Backend where
  width      : Nat
  height     : Nat
  fillRect   : Nat → Nat → Nat → Nat → UInt32 → BaseIO Unit
  blendRect  : Nat → Nat → Nat → Nat → UInt32 → UInt8 → BaseIO Unit
  blendGlyph : S64 → S64 → Nat → Nat → Nat → Nat → String → UInt64 → UInt64 → UInt64 → UInt32 → BaseIO Unit

def Backend.bareMetal (fbPa strideBytes width height : UInt64) : Backend :=
  { width := width.toNat
    height := height.toNat
    fillRect := fun x y w h col =>
      if w > 0 && h > 0 then
        Hal.fillU32Rect fbPa strideBytes x.toUInt64 y.toUInt64 w.toUInt64 h.toUInt64 col
      else pure ()
    blendRect := fun x y w h col alpha =>
      if w > 0 && h > 0 && alpha > 0 then
        Hal.blendU32Rect fbPa strideBytes x.toUInt64 y.toUInt64 w.toUInt64 h.toUInt64 col alpha
      else pure ()
    blendGlyph := fun gx gy cx0 cy0 cx1 cy1 atlas off len gw fg =>
      if gw > 0 && len > 0 && cx1 > cx0 && cy1 > cy0 then
        Hal.blendGlyph fbPa strideBytes (gx + 4096) (gy + 4096)
          (cx0.toUInt64 + 4096) (cy0.toUInt64 + 4096)
          (cx1.toUInt64 + 4096) (cy1.toUInt64 + 4096)
          atlas off len gw fg
      else pure () }

def Backend.ofSurface (s : Fb.Surface) : Backend :=
  Backend.bareMetal s.fbPa s.strideBytes s.width s.height

/-! ## Wire AST & Minimal Zero-FP JSON Parser -/

structure Decor where
  tone       : String := "standard"
  mono       : Bool := false
  badge      : Bool := false
  centered   : Bool := false
  symbol     : String := ""
  chevron    : Bool := false
  swipe      : String := "none"
  selected   : Bool := false
  menu       : Bool := false
  key        : String := ""
  pointer    : String := ""
  selectable : Bool := false
  deriving Inhabited

inductive WireNode where
  | text       (s style : String) (decor : Decor := {}) (id : String := "")
  | col        (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | row        (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | button     (label role : String) (enabled : Bool) (decor : Decor := {}) (id : String := "")
  | field      (placeholder value : String) (submits : Bool) (decor : Decor := {}) (id : String := "")
  | toggle     (label : String) (on : Bool) (decor : Decor := {}) (id : String := "")
  | divider    (decor : Decor := {}) (id : String := "")
  | spacer     (decor : Decor := {}) (id : String := "")
  | input      (kind label placeholder value : String) (submits : Bool) (decor : Decor := {}) (id : String := "")
  | list       (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | section    (header footer : String) (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | labeled    (label value : String) (decor : Decor := {}) (id : String := "")
  | screen     (title : String) (back refreshable largeTitle : Bool) (depth : Nat)
               (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | toolbar    (placement : String) (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | tabs       (labels icons : Array String) (selected : Nat) (children : Array WireNode)
               (decor : Decor := {}) (id : String := "")
  | split      (shown : Nat) (children : Array WireNode) (decor : Decor := {}) (id : String := "")
  | sheet      (title size : String) (dismissable largeTitle : Bool) (children : Array WireNode)
               (decor : Decor := {}) (id : String := "")
  | alert      (title message style : String) (children : Array WireNode)
               (decor : Decor := {}) (id : String := "")
  | picker     (label : String) (options : Array String) (selected : Nat)
               (decor : Decor := {}) (id : String := "")
  | progress   (label : String) (decor : Decor := {}) (id : String := "")
  | icon       (name : String) (decor : Decor := {}) (id : String := "")
  | qr         (text : String) (decor : Decor := {}) (id : String := "")
  | share      (label text : String) (file : Bool) (decor : Decor := {}) (id : String := "")
  | link       (label url : String) (decor : Decor := {}) (id : String := "")
  | page       (path : String) (decor : Decor := {}) (id : String := "")
  | document   (doc : String) (remote : Bool) (decor : Decor := {}) (id : String := "")
  | empty      (title icon message : String) (children : Array WireNode)
               (decor : Decor := {}) (id : String := "")
  | disclosure (title : String) (expanded : Bool) (children : Array WireNode)
               (decor : Decor := {}) (id : String := "")
  | stepper    (label detail : String) (value lo hi : Nat) (decor : Decor := {}) (id : String := "")
  deriving Inhabited

private inductive JVal where
  | null
  | bool (b : Bool)
  | int  (n : S64)
  | str  (s : String)
  | arr  (xs : Array JVal)
  | obj  (kvs : Array (String × JVal))
  deriving Inhabited

private def JVal.get? (j : JVal) (k : String) : Option JVal :=
  match j with
  | .obj kvs =>
    let rec go (i : Nat) : Option JVal :=
      if h : i < kvs.size then
        let (key, v) := kvs[i]
        if key == k then some v else go (i + 1)
      else none
    go 0
  | _ => none

private def JVal.getStr (j : JVal) (k : String) (dflt : String := "") : String :=
  match j.get? k with
  | some (.str s) => s
  | _ => dflt

private def JVal.getBool (j : JVal) (k : String) (dflt : Bool := false) : Bool :=
  match j.get? k with
  | some (.bool b) => b
  | _ => dflt

private def JVal.getNat (j : JVal) (k : String) (dflt : Nat := 0) : Nat :=
  match j.get? k with
  | some (.int n) => if !s64IsNeg n then n.toNat else dflt
  | _ => dflt

private def JVal.getArr (j : JVal) (k : String) : Array JVal :=
  match j.get? k with
  | some (.arr xs) => xs
  | _ => #[]

private def JVal.getStrArr (j : JVal) (k : String) : Array String :=
  (j.getArr k).map fun
    | .str s => s
    | _ => ""

private def skipWs (s : String) (pos : Nat) : Nat := Id.run do
  let n := s.utf8ByteSize
  let mut i := pos
  while i < n do
    let b := FontAtlas.byteAt s i
    if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then i := i + 1
    else break
  return i

private def hexDigit? (b : UInt8) : Option UInt32 :=
  if b >= 0x30 && b <= 0x39 then some (b - 0x30).toUInt32
  else if b >= 0x61 && b <= 0x66 then some (b - 0x61 + 10).toUInt32
  else if b >= 0x41 && b <= 0x46 then some (b - 0x41 + 10).toUInt32
  else none

private def parseHex4 (s : String) (pos : Nat) : Except String (UInt32 × Nat) := do
  if pos + 4 > s.utf8ByteSize then throw "truncated \\u escape"
  let mut v : UInt32 := 0
  for k in [:4] do
    match hexDigit? (FontAtlas.byteAt s (pos + k)) with
    | some d => v := (v <<< 4) ||| d
    | none => throw "invalid hex in \\u escape"
  return (v, pos + 4)

private def parseJsonString (s : String) (pos0 : Nat) : Except String (String × Nat) := do
  let n := s.utf8ByteSize
  let mut i := skipWs s pos0
  if i >= n || FontAtlas.byteAt s i != 0x22 then throw "expected '\"'"
  i := i + 1
  let mut out : String := ""
  while i < n do
    let b := FontAtlas.byteAt s i
    if b == 0x22 then
      return (out, i + 1)
    if b == 0x5C then
      i := i + 1
      if i >= n then throw "unterminated escape"
      let e := FontAtlas.byteAt s i
      i := i + 1
      if e == 0x22 then out := out.push '"'
      else if e == 0x5C then out := out.push '\\'
      else if e == 0x2F then out := out.push '/'
      else if e == 0x62 then out := out.push (Char.ofNat 0x08)
      else if e == 0x66 then out := out.push (Char.ofNat 0x0C)
      else if e == 0x6E then out := out.push '\n'
      else if e == 0x72 then out := out.push '\r'
      else if e == 0x74 then out := out.push '\t'
      else if e == 0x75 then
        let (cp0, i1) ← parseHex4 s i
        i := i1
        let mut cp := cp0
        if cp >= 0xD800 && cp <= 0xDBFF && i + 2 <= n &&
           FontAtlas.byteAt s i == 0x5C && FontAtlas.byteAt s (i + 1) == 0x75 then
          let (lo, i2) ← parseHex4 s (i + 2)
          i := i2
          if lo >= 0xDC00 && lo <= 0xDFFF then
            cp := (0x10000 : UInt32) + (((cp - 0xD800) <<< 10) ||| (lo - 0xDC00))
        out := out.push (Char.ofNat cp.toNat)
      else
        throw "unknown JSON escape"
    else if b < 0x80 then
      out := out.push (Char.ofNat b.toNat)
      i := i + 1
    else
      let (cp, nxt) := FontAtlas.nextCodepoint s i
      out := out.push (Char.ofNat cp.toNat)
      i := nxt
  throw "unterminated JSON string"

private partial def parseJsonValue (s : String) (pos0 : Nat) (depth : Nat) : Except String (JVal × Nat) := do
  if depth > 64 then throw "JSON nesting too deep"
  let n := s.utf8ByteSize
  let i := skipWs s pos0
  if i >= n then throw "unexpected EOF"
  let c := FontAtlas.byteAt s i
  if c == 0x22 then
    let (str, nxt) ← parseJsonString s i
    return (.str str, nxt)
  if c == 0x7B then
    let mut j := skipWs s (i + 1)
    let mut kvs : Array (String × JVal) := #[]
    if j < n && FontAtlas.byteAt s j == 0x7D then return (.obj kvs, j + 1)
    while j < n do
      let (key, j1) ← parseJsonString s j
      let j2 := skipWs s j1
      if j2 >= n || FontAtlas.byteAt s j2 != 0x3A then throw "expected ':'"
      let (v, j3) ← parseJsonValue s (j2 + 1) (depth + 1)
      kvs := kvs.push (key, v)
      let j4 := skipWs s j3
      if j4 < n && FontAtlas.byteAt s j4 == 0x2C then
        j := j4 + 1
      else if j4 < n && FontAtlas.byteAt s j4 == 0x7D then
        return (.obj kvs, j4 + 1)
      else
        throw "expected ',' or '}'"
    throw "unterminated JSON object"
  if c == 0x5B then
    let mut j := skipWs s (i + 1)
    let mut xs : Array JVal := #[]
    if j < n && FontAtlas.byteAt s j == 0x5D then return (.arr xs, j + 1)
    while j < n do
      let (v, j1) ← parseJsonValue s j (depth + 1)
      xs := xs.push v
      let j2 := skipWs s j1
      if j2 < n && FontAtlas.byteAt s j2 == 0x2C then
        j := j2 + 1
      else if j2 < n && FontAtlas.byteAt s j2 == 0x5D then
        return (.arr xs, j2 + 1)
      else
        throw "expected ',' or ']'"
    throw "unterminated JSON array"
  if c == 0x74 then
    if i + 4 <= n && FontAtlas.byteAt s (i + 1) == 0x72 &&
       FontAtlas.byteAt s (i + 2) == 0x75 && FontAtlas.byteAt s (i + 3) == 0x65 then
      return (.bool true, i + 4)
    throw "invalid literal"
  if c == 0x66 then
    if i + 5 <= n && FontAtlas.byteAt s (i + 1) == 0x61 &&
       FontAtlas.byteAt s (i + 2) == 0x6C && FontAtlas.byteAt s (i + 3) == 0x73 &&
       FontAtlas.byteAt s (i + 4) == 0x65 then
      return (.bool false, i + 5)
    throw "invalid literal"
  if c == 0x6E then
    if i + 4 <= n && FontAtlas.byteAt s (i + 1) == 0x75 &&
       FontAtlas.byteAt s (i + 2) == 0x6C && FontAtlas.byteAt s (i + 3) == 0x6C then
      return (.null, i + 4)
    throw "invalid literal"
  if c == 0x2D || (c >= 0x30 && c <= 0x39) then
    let mut j := i
    let neg := c == 0x2D
    if neg then j := j + 1
    let mut acc : S64 := 0
    let mut digits : Nat := 0
    while j < n do
      let b := FontAtlas.byteAt s j
      if b >= 0x30 && b <= 0x39 then
        acc := acc * 10 + (b - 0x30).toUInt64
        digits := digits + 1
        j := j + 1
      else break
    if digits == 0 then throw "invalid number"
    if j < n && FontAtlas.byteAt s j == 0x2E then
      j := j + 1
      while j < n do
        let b := FontAtlas.byteAt s j
        if b >= 0x30 && b <= 0x39 then j := j + 1 else break
    if j < n && (FontAtlas.byteAt s j == 0x65 || FontAtlas.byteAt s j == 0x45) then
      j := j + 1
      if j < n && (FontAtlas.byteAt s j == 0x2B || FontAtlas.byteAt s j == 0x2D) then j := j + 1
      while j < n do
        let b := FontAtlas.byteAt s j
        if b >= 0x30 && b <= 0x39 then j := j + 1 else break
    return (.int (if neg then s64Neg acc else acc), j)
  throw "unexpected JSON token"

private def parseDecor (j : JVal) : Decor :=
  match j.get? "decor" with
  | some d =>
    { tone       := d.getStr "tone" "standard"
      mono       := d.getBool "mono" false
      badge      := d.getBool "badge" false
      centered   := d.getBool "centered" false
      symbol     := d.getStr "symbol" ""
      chevron    := d.getBool "chevron" false
      swipe      := d.getStr "swipe" "none"
      selected   := d.getBool "selected" false
      menu       := d.getBool "menu" false
      key        := d.getStr "key" ""
      pointer    := d.getStr "pointer" ""
      selectable := d.getBool "selectable" false }
  | none => {}

private partial def jvalToWire (j : JVal) : WireNode :=
  let tag := j.getStr "t" ""
  let dec := parseDecor j
  let nid := j.getStr "id" ""
  let kids := (j.getArr "c").map jvalToWire
  if tag == "text" then .text (j.getStr "s") (j.getStr "style" "body") dec nid
  else if tag == "col" then .col kids dec nid
  else if tag == "row" then .row kids dec nid
  else if tag == "button" then .button (j.getStr "label") (j.getStr "role" "plain") (j.getBool "enabled" true) dec nid
  else if tag == "field" then .field (j.getStr "placeholder") (j.getStr "value") (j.getBool "submits" false) dec nid
  else if tag == "toggle" then .toggle (j.getStr "label") (j.getBool "on" false) dec nid
  else if tag == "divider" then .divider dec nid
  else if tag == "spacer" then .spacer dec nid
  else if tag == "input" then
    .input (j.getStr "kind" "plain") (j.getStr "label") (j.getStr "placeholder") (j.getStr "value") (j.getBool "submits" false) dec nid
  else if tag == "list" then .list kids dec nid
  else if tag == "section" then .section (j.getStr "header") (j.getStr "footer") kids dec nid
  else if tag == "labeled" then .labeled (j.getStr "label") (j.getStr "value") dec nid
  else if tag == "screen" then
    .screen (j.getStr "title") (j.getBool "back" false) (j.getBool "refreshable" false)
            (j.getBool "largeTitle" true) (j.getNat "depth" 0) kids dec nid
  else if tag == "toolbar" then .toolbar (j.getStr "placement" "trailing") kids dec nid
  else if tag == "tabs" then .tabs (j.getStrArr "labels") (j.getStrArr "icons") (j.getNat "selected" 0) kids dec nid
  else if tag == "split" then .split (j.getNat "shown" 0) kids dec nid
  else if tag == "sheet" then
    .sheet (j.getStr "title") (j.getStr "size" "large") (j.getBool "dismissable" true)
           (j.getBool "largeTitle" false) kids dec nid
  else if tag == "alert" then
    .alert (j.getStr "title") (j.getStr "message") (j.getStr "style" "alert") kids dec nid
  else if tag == "picker" then .picker (j.getStr "label") (j.getStrArr "options") (j.getNat "selected" 0) dec nid
  else if tag == "progress" then .progress (j.getStr "label") dec nid
  else if tag == "icon" then .icon (j.getStr "name") dec nid
  else if tag == "qr" then .qr (j.getStr "text") dec nid
  else if tag == "share" then .share (j.getStr "label") (j.getStr "text") (j.getBool "file" false) dec nid
  else if tag == "link" then .link (j.getStr "label") (j.getStr "url") dec nid
  else if tag == "page" then .page (j.getStr "path") dec nid
  else if tag == "document" then .document (j.getStr "doc") (j.getBool "remote" false) dec nid
  else if tag == "empty" then .empty (j.getStr "title") (j.getStr "icon") (j.getStr "message") kids dec nid
  else if tag == "disclosure" then .disclosure (j.getStr "title") (j.getBool "expanded" false) kids dec nid
  else if tag == "stepper" then
    .stepper (j.getStr "label") (j.getStr "detail") (j.getNat "value" 0) (j.getNat "lo" 0) (j.getNat "hi" 10) dec nid
  else .spacer dec nid

/-- Parse a `LeanNative.Wire` JSON string into a `WireNode` tree (zero floating point). -/
def parseWireJson (json : String) : Except String WireNode := do
  let (jv, _) ← parseJsonValue json 0 0
  return jvalToWire jv

/-! ## Hit-Test Nodes, Actions, Audit Issues & Render State -/

structure HitNode where
  id             : String := ""
  parentId       : String := ""
  role           : String := ""
  label          : String := ""
  value          : String := ""
  wirePath       : List Nat := []
  frame          : Rect := {}
  clip           : Rect := {}
  z              : S64 := 0
  enabled        : Bool := true
  interactive    : Bool := false
  isText         : Bool := false
  isPlaceholder  : Bool := false
  obscured       : Bool := false
  inModal        : Bool := false
  inScroll       : Bool := false
  focused        : Bool := false
  truncated      : Bool := false
  clipped        : Bool := false
  fgArgb         : UInt32 := 0xFFFFFFFF
  bgArgb         : UInt32 := 0xFF000000
  toggleOn       : Bool := false
  tabIndex       : Nat := 0
  optionCount    : Nat := 0
  optionSelected : Nat := 0
  stepperVal     : Nat := 0
  stepperLo      : Nat := 0
  stepperHi      : Nat := 0
  minusRect      : Rect := {}
  plusRect       : Rect := {}
  deriving Inhabited

/-- Semantic event produced by tapping at `(px, py)` — maps directly to `LeanNative.Event`. -/
inductive TapAction where
  | none
  | openKeyboard (path : List Nat) (currentValue : String) (isSecure : Bool)
  | click        (path : List Nat)
  | toggle       (path : List Nat) (newVal : Bool)
  | select       (path : List Nat) (index : Nat)
  | dismiss      (path : List Nat)
  deriving Inhabited, BEq

structure AuditIssue where
  kind   : String
  label  : String
  detail : String
  rect   : Rect
  deriving Inhabited

structure RenderState where
  cfg             : Config := {}
  lastTree        : Option WireNode := none
  nodes           : Array HitNode := #[]
  glyphCount      : Nat := 0
  scrollY         : S64 := 0
  maxScrollY      : S64 := 0
  contentHeight   : S64 := 0
  scrollTop       : S64 := 0
  scrollBot       : S64 := 0
  modalActive     : Bool := false
  modalScrollY    : S64 := 0
  modalMaxScrollY : S64 := 0
  modalScrollTop  : S64 := 0
  modalScrollBot  : S64 := 0
  focusPath       : Option (List Nat) := none
  frameId         : Nat := 0
  deriving Inhabited

def init (cfg : Config) : RenderState :=
  { cfg := cfg }

def setConfig (st : RenderState) (cfg : Config) : RenderState :=
  { st with cfg := cfg }

def setFocus (st : RenderState) (path : Option (List Nat)) : RenderState :=
  { st with focusPath := path }

def currentScrollY (st : RenderState) : S64 :=
  if st.modalActive then st.modalScrollY else st.scrollY

/-! ## Integer Raster Primitives (Zero Floating Point) -/

private def clipAndFill (b : Backend) (x y w h : S64) (col : UInt32) (clip : Rect) : BaseIO Unit := do
  if s64Le w 0 || s64Le h 0 then return ()
  let vp : Rect := ⟨0, 0, b.width.toUInt64, b.height.toUInt64⟩
  let r := Rect.intersect (Rect.intersect ⟨x, y, w, h⟩ clip) vp
  if s64Gt r.w 0 && s64Gt r.h 0 then
    b.fillRect r.x.toNat r.y.toNat r.w.toNat r.h.toNat (col ||| (0xFF000000 : UInt32))

private def clipAndBlend (b : Backend) (x y w h : S64) (col : UInt32) (alpha : UInt8) (clip : Rect) : BaseIO Unit := do
  if s64Le w 0 || s64Le h 0 || alpha == 0 then return ()
  let vp : Rect := ⟨0, 0, b.width.toUInt64, b.height.toUInt64⟩
  let r := Rect.intersect (Rect.intersect ⟨x, y, w, h⟩ clip) vp
  if s64Gt r.w 0 && s64Gt r.h 0 then
    b.blendRect r.x.toNat r.y.toNat r.w.toNat r.h.toNat col alpha

private def fillRoundedRect (b : Backend) (x y w h r : S64) (col : UInt32) (clip : Rect) : BaseIO Unit := do
  if s64Le w 0 || s64Le h 0 then return ()
  let rad0 := if s64IsNeg r then 0 else r
  let rad1 := if rad0 * 2 > h then h / 2 else rad0
  let rad := if rad1 * 2 > w then w / 2 else rad1
  if rad == 0 then
    clipAndFill b x y w h col clip
    return ()
  if h > rad * 2 then
    clipAndFill b x (y + rad) w (h - rad * 2) col clip
  let radN := rad.toNat
  let r2 := radN * radN
  for row in [:radN] do
    let dy := radN - row
    let dy2 := dy * dy
    let mut dx : Nat := radN
    for k in [:radN + 1] do
      let rem := radN - k
      if rem * rem + dy2 <= r2 then
        dx := k
        break
    let dx2 := (dx * 2).toUInt64
    if w > dx2 then
      let stripW := w - dx2
      let rowU := row.toUInt64
      clipAndFill b (x + dx.toUInt64) (y + rowU) stripW 1 col clip
      clipAndFill b (x + dx.toUInt64) (y + h - 1 - rowU) stripW 1 col clip

private def fillCard (b : Backend) (x y w h r borderW : S64) (fillCol borderCol : UInt32) (clip : Rect) : BaseIO Unit := do
  if s64Gt borderW 0 && (borderCol >>> 24) > 0 then
    fillRoundedRect b x y w h r borderCol clip
    if w > borderW * 2 && h > borderW * 2 then
      let ir := if r > borderW then r - borderW else 0
      fillRoundedRect b (x + borderW) (y + borderW) (w - borderW * 2) (h - borderW * 2) ir fillCol clip
  else
    fillRoundedRect b x y w h r fillCol clip

private def fillCircle (b : Backend) (cx cy radius : S64) (col : UInt32) (clip : Rect) : BaseIO Unit := do
  if s64Le radius 0 then return ()
  let rN := radius.toNat
  let r2 := rN * rN
  for dy in [:rN + 1] do
    let dy2 := dy * dy
    let mut span : Nat := 0
    for dx in [:rN + 1] do
      if dx * dx + dy2 <= r2 then span := dx else break
    let w := (span * 2 + 1).toUInt64
    let sx := cx - span.toUInt64
    clipAndFill b sx (cy - dy.toUInt64) w 1 col clip
    if dy > 0 then
      clipAndFill b sx (cy + dy.toUInt64) w 1 col clip

private def drawLineInt (b : Backend) (x0 y0 x1 y1 thick : S64) (col : UInt32) (clip : Rect) : BaseIO Unit := do
  let dx := s64Abs (x1 - x0)
  let dy := s64Abs (y1 - y0)
  let steps := (if dx > dy then dx else dy).toNat
  let t := if s64Lt thick 2 then 2 else thick
  let ht := t / 2
  if steps == 0 then
    clipAndFill b (x0 - ht) (y0 - ht) t t col clip
    return ()
  let stU := steps.toUInt64
  for i in [:steps + 1] do
    let iU := i.toUInt64
    let px := x0 + s64DivPos ((x1 - x0) * iU) stU
    let py := y0 + s64DivPos ((y1 - y0) * iU) stU
    clipAndFill b (px - ht) (py - ht) t t col clip

private def drawIcon (b : Backend) (name : String) (cx cy size : S64) (col : UInt32) (clip : Rect) : BaseIO Unit := do
  if name.utf8ByteSize == 0 || s64Le size 4 then return ()
  let t := if size / 9 < 3 then 3 else size / 9
  let hs := size / 2
  if name == "chevron.left" then
    drawLineInt b (cx + hs / 3) (cy - hs * 2 / 3) (cx - hs / 3) cy t col clip
    drawLineInt b (cx - hs / 3) cy (cx + hs / 3) (cy + hs * 2 / 3) t col clip
  else if name == "chevron.right" || name == "chevron.forward" then
    drawLineInt b (cx - hs / 3) (cy - hs * 2 / 3) (cx + hs / 3) cy t col clip
    drawLineInt b (cx + hs / 3) cy (cx - hs / 3) (cy + hs * 2 / 3) t col clip
  else if name == "chevron.down" then
    drawLineInt b (cx - hs * 2 / 3) (cy - hs / 4) cx (cy + hs / 3) t col clip
    drawLineInt b cx (cy + hs / 3) (cx + hs * 2 / 3) (cy - hs / 4) t col clip
  else if name == "chevron.up.chevron.down" then
    let st := if t > 2 then t - 1 else 2
    drawLineInt b (cx - hs / 2) (cy - hs / 6) cx (cy - hs * 2 / 3) st col clip
    drawLineInt b cx (cy - hs * 2 / 3) (cx + hs / 2) (cy - hs / 6) st col clip
    drawLineInt b (cx - hs / 2) (cy + hs / 6) cx (cy + hs * 2 / 3) st col clip
    drawLineInt b cx (cy + hs * 2 / 3) (cx + hs / 2) (cy + hs / 6) st col clip
  else if Hal.strContains name "shield" || Hal.strContains name "lock" then
    let hw := size * 34 / 100
    let top := cy - size * 38 / 100
    let mid := cy + size * 6 / 100
    let bot := cy + size * 40 / 100
    drawLineInt b cx top (cx + hw) (top + size / 8) t col clip
    drawLineInt b cx top (cx - hw) (top + size / 8) t col clip
    drawLineInt b (cx - hw) (top + size / 8) (cx - hw * 85 / 100) mid t col clip
    drawLineInt b (cx + hw) (top + size / 8) (cx + hw * 85 / 100) mid t col clip
    drawLineInt b (cx - hw * 85 / 100) mid cx bot t col clip
    drawLineInt b (cx + hw * 85 / 100) mid cx bot t col clip
    fillCircle b cx (cy - size / 16) (if t < 4 then 3 else t) col clip
    drawLineInt b cx (cy - size / 16) cx (cy + size / 6) t col clip
  else if Hal.strContains name "check" then
    drawLineInt b (cx - hs * 2 / 3) (cy + hs / 8) (cx - hs / 6) (cy + hs * 2 / 3) t col clip
    drawLineInt b (cx - hs / 6) (cy + hs * 2 / 3) (cx + hs * 3 / 4) (cy - hs * 2 / 3) t col clip
  else if Hal.strContains name "plus" then
    drawLineInt b (cx - hs * 2 / 3) cy (cx + hs * 2 / 3) cy t col clip
    drawLineInt b cx (cy - hs * 2 / 3) cx (cy + hs * 2 / 3) t col clip
  else if Hal.strContains name "tray" || Hal.strContains name "archive" || Hal.strContains name "envelope" then
    let bw := size * 76 / 100
    let bh := size * 54 / 100
    let lx := cx - bw / 2
    let ty := cy - bh / 2
    drawLineInt b lx ty (lx + bw) ty t col clip
    drawLineInt b lx (ty + bh) (lx + bw) (ty + bh) t col clip
    drawLineInt b lx ty lx (ty + bh) t col clip
    drawLineInt b (lx + bw) ty (lx + bw) (ty + bh) t col clip
    drawLineInt b lx ty cx (cy + bh / 8) (if t > 2 then t - 1 else 2) col clip
    drawLineInt b (lx + bw) ty cx (cy + bh / 8) (if t > 2 then t - 1 else 2) col clip
  else if Hal.strContains name "arrow.down.left" then
    let d := hs * 55 / 100
    drawLineInt b (cx + d) (cy - d) (cx - d) (cy + d) t col clip
    drawLineInt b (cx - d) (cy + d) (cx + d / 4) (cy + d) t col clip
    drawLineInt b (cx - d) (cy + d) (cx - d) (cy - d / 4) t col clip
  else if Hal.strContains name "arrow.up.right" then
    let d := hs * 55 / 100
    drawLineInt b (cx - d) (cy + d) (cx + d) (cy - d) t col clip
    drawLineInt b (cx + d) (cy - d) (cx - d / 4) (cy - d) t col clip
    drawLineInt b (cx + d) (cy - d) (cx + d) (cy + d / 4) t col clip
  else if Hal.strContains name "person" then
    let hr := if size * 20 / 100 < 3 then 3 else size * 20 / 100
    fillCircle b cx (cy - size * 22 / 100) hr col clip
    let sw := size * 36 / 100
    drawLineInt b (cx - sw) (cy + size * 34 / 100) (cx - sw * 65 / 100) (cy + size * 10 / 100) t col clip
    drawLineInt b (cx - sw * 65 / 100) (cy + size * 10 / 100) (cx + sw * 65 / 100) (cy + size * 10 / 100) t col clip
    drawLineInt b (cx + sw * 65 / 100) (cy + size * 10 / 100) (cx + sw) (cy + size * 34 / 100) t col clip
  else if Hal.strContains name "arrow" || Hal.strContains name "share" then
    drawLineInt b cx (cy + hs * 2 / 3) cx (cy - hs * 2 / 3) t col clip
    drawLineInt b (cx - hs / 2) (cy - hs / 6) cx (cy - hs * 2 / 3) t col clip
    drawLineInt b (cx + hs / 2) (cy - hs / 6) cx (cy - hs * 2 / 3) t col clip
  else if Hal.strContains name "magnifying" then
    let r := size * 28 / 100
    fillCircle b (cx - r / 3) (cy - r / 3) r col clip
    drawLineInt b (cx + r / 3) (cy + r / 3) (cx + hs * 3 / 4) (cy + hs * 3 / 4) t col clip
  else
    let bw := size * 60 / 100
    let lx := cx - bw / 2
    let ty := cy - bw / 2
    drawLineInt b lx ty (lx + bw) ty t col clip
    drawLineInt b lx (ty + bw) (lx + bw) (ty + bw) t col clip
    drawLineInt b lx ty lx (ty + bw) t col clip
    drawLineInt b (lx + bw) ty (lx + bw) (ty + bw) t col clip
    fillCircle b cx cy (if t < 3 then 2 else t - 1) col clip

private def qrGfMul (a b : UInt8) : UInt8 := Id.run do
  let mut p : UInt8 := 0
  let mut x := a
  let mut y := b
  for _ in [:8] do
    if (y &&& 1) != 0 then p := p ^^^ x
    let hi := (x &&& 0x80) != 0
    x := x <<< 1
    if hi then x := x ^^^ 0x1D
    y := y >>> 1
  return p

private def qrRsGen (ecLen : Nat) : Array UInt8 := Id.run do
  let mut g : Array UInt8 := #[1]
  let mut root : UInt8 := 1
  for _ in [:ecLen] do
    let mut nxt : Array UInt8 := Array.replicate (g.size + 1) 0
    for j in [:g.size] do
      nxt := nxt.set! j (nxt[j]! ^^^ g[j]!)
      nxt := nxt.set! (j + 1) (nxt[j + 1]! ^^^ qrGfMul g[j]! root)
    g := nxt
    root := qrGfMul root 2
  return g

private def qrRsEcc (data : Array UInt8) (ecLen : Nat) : Array UInt8 := Id.run do
  let gen := qrRsGen ecLen
  let mut rem : Array UInt8 := Array.replicate ecLen 0
  for b in data do
    let factor := b ^^^ rem[0]!
    for j in [:ecLen - 1] do
      rem := rem.set! j (rem[j + 1]! ^^^ qrGfMul gen[j + 1]! factor)
    rem := rem.set! (ecLen - 1) (qrGfMul gen[ecLen]! factor)
  return rem

private def qrFinderAt (lx ly : Nat) : Bool :=
  lx == 0 || lx == 6 || ly == 0 || ly == 6 || (lx >= 2 && lx <= 4 && ly >= 2 && ly <= 4)

private def qrMaskBit (mask x y : Nat) : Bool :=
  match mask with
  | 0 => (y + x) % 2 == 0
  | 1 => y % 2 == 0
  | 2 => x % 3 == 0
  | 3 => (y + x) % 3 == 0
  | 4 => (y / 2 + x / 3) % 2 == 0
  | 5 => (y * x) % 2 + (y * x) % 3 == 0
  | 6 => ((y * x) % 2 + (y * x) % 3) % 2 == 0
  | _ => ((y + x) % 2 + (y * x) % 3) % 2 == 0

private def qrFormatBitsL (mask : Nat) : UInt32 := Id.run do
  let data5 : UInt32 := ((1 : UInt32) <<< 3) ||| ((mask.toUInt32) &&& 7) -- ECC level L = 01
  let mut rem : UInt32 := data5 <<< 10
  for i in [:5] do
    let bit : UInt32 := (14 - i).toUInt32
    if (rem &&& ((1 : UInt32) <<< bit)) != 0 then
      rem := rem ^^^ ((0x537 : UInt32) <<< (bit - 10))
  return ((data5 <<< 10) ||| rem) ^^^ 0x5412

private def qrApplyFormat (mods : Array Bool) (dim mask : Nat) : Array Bool := Id.run do
  let fmt : UInt32 := qrFormatBitsL mask
  let bit (k : Nat) : Bool := ((fmt >>> k.toUInt32) &&& 1) != 0
  let mut m := mods
  -- Copy 1 around top-left finder
  for x in [:6] do
    m := m.set! (8 * dim + x) (bit (14 - x))
  m := m.set! (8 * dim + 7) (bit 8)
  m := m.set! (8 * dim + 8) (bit 7)
  m := m.set! (7 * dim + 8) (bit 6)
  for y in [:6] do
    m := m.set! (y * dim + 8) (bit y)
  -- Copy 2 along bottom-left vertical + top-right horizontal
  for i in [:7] do
    m := m.set! ((dim - 1 - i) * dim + 8) (bit (14 - i))
  for i in [:8] do
    m := m.set! (8 * dim + (dim - 8 + i)) (bit (7 - i))
  return m

private def qrPenalty (mods : Array Bool) (dim : Nat) : Nat := Id.run do
  let mut pen : Nat := 0
  let mut darkCnt : Nat := 0
  -- Rule 1: horizontal runs >= 5 & dark count
  for y in [:dim] do
    let mut runCol := mods[y * dim]!
    let mut runLen : Nat := 1
    if runCol then darkCnt := darkCnt + 1
    for x in [1:dim] do
      let c := mods[y * dim + x]!
      if c then darkCnt := darkCnt + 1
      if c == runCol then
        runLen := runLen + 1
      else
        if runLen >= 5 then pen := pen + 3 + (runLen - 5)
        runCol := c
        runLen := 1
    if runLen >= 5 then pen := pen + 3 + (runLen - 5)
  -- Rule 1: vertical runs >= 5
  for x in [:dim] do
    let mut runCol := mods[x]!
    let mut runLen : Nat := 1
    for y in [1:dim] do
      let c := mods[y * dim + x]!
      if c == runCol then
        runLen := runLen + 1
      else
        if runLen >= 5 then pen := pen + 3 + (runLen - 5)
        runCol := c
        runLen := 1
    if runLen >= 5 then pen := pen + 3 + (runLen - 5)
  -- Rule 2: 2x2 same-color blocks
  for y in [:dim - 1] do
    for x in [:dim - 1] do
      let c := mods[y * dim + x]!
      if c == mods[y * dim + x + 1]! && c == mods[(y + 1) * dim + x]! && c == mods[(y + 1) * dim + x + 1]! then
        pen := pen + 3
  -- Rule 3: finder-like 1:1:3:1:1 + 4-light patterns (horizontal & vertical)
  let isFinderPat (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
    (b0 && !b1 && b2 && b3 && b4 && !b5 && b6 && !b7 && !b8 && !b9 && !b10) ||
    (!b0 && !b1 && !b2 && !b3 && b4 && !b5 && b6 && b7 && b8 && !b9 && b10)
  for y in [:dim] do
    for x in [:dim - 10] do
      let o := y * dim + x
      if isFinderPat mods[o]! mods[o+1]! mods[o+2]! mods[o+3]! mods[o+4]! mods[o+5]! mods[o+6]! mods[o+7]! mods[o+8]! mods[o+9]! mods[o+10]! then
        pen := pen + 40
  for x in [:dim] do
    for y in [:dim - 10] do
      if isFinderPat mods[y*dim+x]! mods[(y+1)*dim+x]! mods[(y+2)*dim+x]! mods[(y+3)*dim+x]! mods[(y+4)*dim+x]! mods[(y+5)*dim+x]! mods[(y+6)*dim+x]! mods[(y+7)*dim+x]! mods[(y+8)*dim+x]! mods[(y+9)*dim+x]! mods[(y+10)*dim+x]! then
        pen := pen + 40
  -- Rule 4: dark ratio balance
  let total := dim * dim
  let pct := (darkCnt * 100) / total
  let diff := if pct >= 50 then pct - 50 else 50 - pct
  pen := pen + (diff / 5) * 10
  return pen

/-- Pure-Lean ISO/IEC 18004 Byte-Mode ECC-L QR encoder supporting Versions 1–6 (up to 134 bytes). -/
def encodeQr (text : String) : Nat × Array Bool := Id.run do
  let rawLen := text.utf8ByteSize
  let dataLen := if rawLen > 134 then 134 else rawLen
  let ver : Nat :=
    if dataLen <= 17 then 1
    else if dataLen <= 32 then 2
    else if dataLen <= 53 then 3
    else if dataLen <= 78 then 4
    else if dataLen <= 106 then 5
    else 6
  let dim : Nat := 17 + 4 * ver
  let totalDataCw : Nat :=
    match ver with
    | 1 => 19 | 2 => 34 | 3 => 55 | 4 => 80 | 5 => 108 | _ => 136
  let ecPerBlock : Nat :=
    match ver with
    | 1 => 7 | 2 => 10 | 3 => 15 | 4 => 20 | 5 => 26 | _ => 18

  -- Pack byte-mode bit stream: mode(0100) + len(8b) + payload + terminator + pad
  let mut bits : Array Bool := Array.emptyWithCapacity (totalDataCw * 8)
  let pushBits := fun (arr : Array Bool) (val nBits : Nat) => Id.run do
    let mut a := arr
    for k in [:nBits] do
      let sh := nBits - 1 - k
      a := a.push (((val >>> sh) &&& 1) != 0)
    return a
  bits := pushBits bits 0x4 4
  bits := pushBits bits dataLen 8
  for i in [:dataLen] do
    bits := pushBits bits (FontAtlas.byteAt text i).toNat 8
  let maxBits := totalDataCw * 8
  let term := min 4 (if maxBits > bits.size then maxBits - bits.size else 0)
  bits := pushBits bits 0 term
  let remMod := bits.size % 8
  if remMod != 0 then
    bits := pushBits bits 0 (8 - remMod)

  let mut dataCw : Array UInt8 := Array.emptyWithCapacity totalDataCw
  let nByte := bits.size / 8
  for bi in [:nByte] do
    let mut b : UInt8 := 0
    for k in [:8] do
      b := (b <<< 1) ||| (if bits[bi * 8 + k]! then 1 else 0)
    dataCw := dataCw.push b
  let mut padToggle := false
  while dataCw.size < totalDataCw do
    dataCw := dataCw.push (if padToggle then 0x11 else 0xEC)
    padToggle := !padToggle

  -- RS error correction + block interleaving (V1..V5: 1 block; V6: 2 blocks of 68 data + 18 ECC)
  let mut codewords : Array UInt8 := Array.emptyWithCapacity 172
  if ver <= 5 then
    let ec := qrRsEcc dataCw ecPerBlock
    codewords := dataCw
    for b in ec do codewords := codewords.push b
  else
    let mut b0 : Array UInt8 := Array.emptyWithCapacity 68
    let mut b1 : Array UInt8 := Array.emptyWithCapacity 68
    for i in [:68] do
      b0 := b0.push dataCw[i]!
      b1 := b1.push dataCw[68 + i]!
    let e0 := qrRsEcc b0 18
    let e1 := qrRsEcc b1 18
    for i in [:68] do
      codewords := codewords.push b0[i]!
      codewords := codewords.push b1[i]!
    for i in [:18] do
      codewords := codewords.push e0[i]!
      codewords := codewords.push e1[i]!

  -- Initialize module matrix and function-pattern mask
  let mut mods : Array Bool := Array.replicate (dim * dim) false
  let mut isFunc : Array Bool := Array.replicate (dim * dim) false

  -- 1. Three 7x7 finder patterns + 1-module white separators
  for y in [:8] do
    for x in [:8] do
      -- Top-left
      isFunc := isFunc.set! (y * dim + x) true
      if x < 7 && y < 7 then mods := mods.set! (y * dim + x) (qrFinderAt x y)
      -- Top-right
      let trx := dim - 8 + x
      isFunc := isFunc.set! (y * dim + trx) true
      if x >= 1 && y < 7 then mods := mods.set! (y * dim + trx) (qrFinderAt (x - 1) y)
      -- Bottom-left
      let bly := dim - 8 + y
      isFunc := isFunc.set! (bly * dim + x) true
      if x < 7 && y >= 1 then mods := mods.set! (bly * dim + x) (qrFinderAt x (y - 1))

  -- 2. Single 5x5 alignment pattern at (dim - 7, dim - 7) for Versions 2..6
  if ver >= 2 then
    let ac := dim - 7
    for dy in [:5] do
      for dx in [:5] do
        let ax := ac - 2 + dx
        let ay := ac - 2 + dy
        isFunc := isFunc.set! (ay * dim + ax) true
        let dark := dx == 0 || dx == 4 || dy == 0 || dy == 4 || (dx == 2 && dy == 2)
        mods := mods.set! (ay * dim + ax) dark

  -- 3. Timing patterns along row 6 and column 6
  for i in [8 : dim - 8] do
    let d := (i % 2) == 0
    isFunc := isFunc.set! (6 * dim + i) true
    mods := mods.set! (6 * dim + i) d
    isFunc := isFunc.set! (i * dim + 6) true
    mods := mods.set! (i * dim + 6) d

  -- 4. Dark module at (8, dim - 8) & reserve format information strips
  isFunc := isFunc.set! ((dim - 8) * dim + 8) true
  mods := mods.set! ((dim - 8) * dim + 8) true
  for i in [:9] do
    isFunc := isFunc.set! (8 * dim + i) true
    isFunc := isFunc.set! (i * dim + 8) true
  for i in [:8] do
    isFunc := isFunc.set! (8 * dim + (dim - 8 + i)) true
  for i in [:7] do
    isFunc := isFunc.set! ((dim - 7 + i) * dim + 8) true

  -- 5. Zigzag data placement from right to left (skipping column 6)
  let totalBits := codewords.size * 8
  let mut bitIdx : Nat := 0
  let mut up := true
  let mut right : Nat := dim - 1
  while right > 0 do
    if right == 6 then right := 5
    for step in [:dim] do
      let y := if up then (dim - 1 - step) else step
      for dx in [:2] do
        let x := right - dx
        let idx := y * dim + x
        if !isFunc[idx]! then
          let dark :=
            if bitIdx < totalBits then
              let cw := codewords[bitIdx / 8]!
              let sh := 7 - (bitIdx % 8)
              ((cw.toNat >>> sh) &&& 1) != 0
            else false
          mods := mods.set! idx dark
          bitIdx := bitIdx + 1
    up := !up
    if right >= 2 then right := right - 2 else right := 0

  -- 6. Evaluate masks 0..7 with ISO penalty and choose lowest-penalty masked matrix
  let mut bestMods := mods
  let mut bestPen : Nat := 1000000000
  for mask in [:8] do
    let mut cand := mods
    for y in [:dim] do
      for x in [:dim] do
        let idx := y * dim + x
        if !isFunc[idx]! && qrMaskBit mask x y then
          cand := cand.set! idx (!cand[idx]!)
    cand := qrApplyFormat cand dim mask
    let pen := qrPenalty cand dim
    if pen < bestPen then
      bestPen := pen
      bestMods := cand

  return (dim, bestMods)

private def drawQr (b : Backend) (text : String) (x y sz : S64) (clip : Rect) : BaseIO Unit := do
  fillCard b x y sz sz 24 2 0xFFFFFFFF 0xFFCBD5E1 clip
  let (dim, mods) := encodeQr text
  -- Enforce >= 4-module white quiet zone on all 4 sides (ISO/IEC 18004)
  let totalMods := dim + 8
  let modN := max 2 (sz.toNat / totalMods)
  let mod := modN.toUInt64
  let qrPx := (dim * modN).toUInt64
  let ox := x + (if sz > qrPx then (sz - qrPx) / 2 else 0)
  let oy := y + (if sz > qrPx then (sz - qrPx) / 2 else 0)
  for my in [:dim] do
    for mx in [:dim] do
      if mods[my * dim + mx]! then
        clipAndFill b (ox + mx.toUInt64 * mod) (oy + my.toUInt64 * mod) mod mod 0xFF000000 clip

/-! ## Proportional Text Wrapping & Anti-Aliased Drawing (Zero Floating Point) -/

private def styleToSize (cfg : Config) (style : String) : UInt8 :=
  let hi := cfg.widthPx >= 1200
  if style == "largeTitle" then FontAtlas.sizeTitle
  else if style == "title" then FontAtlas.sizeTitle
  else if style == "title3" then FontAtlas.sizeHeading
  else if style == "headline" then FontAtlas.sizeHeading
  else if style == "subheadline" then if hi then FontAtlas.sizeHeading else FontAtlas.sizeBody
  else if style == "callout" || style == "body" then FontAtlas.sizeBody
  else FontAtlas.sizeCaption

private structure TextLine where
  startByte : Nat
  endByte   : Nat
  widthPx   : Nat
  deriving Inhabited

/-- Word-wrap normalized text into lines fitting within `maxW` pixels (zero-FP, handles `\n` & long tokens). -/
private def wrapText (sizeIdx : UInt8) (ns : String) (maxW : Nat) (maxLines : Nat := 64) :
    Array TextLine × Bool := Id.run do
  let n := ns.utf8ByteSize
  if n == 0 || maxLines == 0 then return (#[], false)
  let limW := if maxW < 24 then 24 else maxW
  let mut lines : Array TextLine := #[]
  let mut pos : Nat := 0
  while pos < n && lines.size < maxLines do
    let b0 := FontAtlas.byteAt ns pos
    if b0 == 0x0A then
      lines := lines.push ⟨pos, pos, 0⟩
      pos := pos + 1
      continue
    let lineStart := pos
    let mut curW : Nat := 0
    let mut lastBreakEnd : Nat := 0
    let mut lastBreakNext : Nat := 0
    let mut lastBreakW : Nat := 0
    let mut hasBreak := false
    let mut fitEnd := pos
    let mut brokeEarly := false
    while pos < n do
      let b := FontAtlas.byteAt ns pos
      if b == 0x0A then
        fitEnd := pos
        break
      if b == 0x0D then
        pos := pos + 1
        fitEnd := pos
        continue
      let (cp, nxt) := FontAtlas.nextCodepoint ns pos
      let adv := (FontAtlas.cpAdvance sizeIdx cp).toNat
      if cp == 0x20 || cp == 0x2D || cp == 0x2F then
        hasBreak := true
        lastBreakEnd := if cp == 0x20 then pos else nxt
        lastBreakNext := nxt
        lastBreakW := if cp == 0x20 then curW else curW + adv
      if curW + adv > limW && pos > lineStart then
        if hasBreak && lastBreakEnd > lineStart then
          lines := lines.push ⟨lineStart, lastBreakEnd, lastBreakW⟩
          pos := lastBreakNext
          brokeEarly := true
          break
        else
          fitEnd := pos
          break
      curW := curW + adv
      pos := nxt
      fitEnd := pos
    if !brokeEarly then
      lines := lines.push ⟨lineStart, fitEnd, curW⟩
      if pos < n && FontAtlas.byteAt ns pos == 0x0A then
        pos := pos + 1
  return (lines, pos < n)

private def drawTextSlice (b : Backend) (ns : String) (startByte endByte : Nat)
    (x y : S64) (sizeIdx : UInt8) (fg : UInt32) (clip : Rect) : BaseIO Nat := do
  let vp : Rect := ⟨0, 0, b.width.toUInt64, b.height.toUInt64⟩
  let eff := Rect.intersect clip vp
  if s64Le eff.w 0 || s64Le eff.h 0 then return 0
  let lh := FontAtlas.lineHeight sizeIdx
  if s64Le (y + lh) eff.y || s64Ge y (eff.y + eff.h) then return 0
  let cx0 := eff.x.toNat
  let cy0 := eff.y.toNat
  let cx1 := (eff.x + eff.w).toNat
  let cy1 := (eff.y + eff.h).toNat
  let effX1 := eff.x + eff.w
  let effY1 := eff.y + eff.h
  let lim := if endByte < ns.utf8ByteSize then endByte else ns.utf8ByteSize
  let mut i := startByte
  let mut penX := x
  let mut glyphs : Nat := 0
  while i < lim do
    let (cp, nxt) := FontAtlas.nextCodepoint ns i
    i := nxt
    if cp == 0x0A || cp == 0x0D then continue
    if s64Ge penX effX1 then break
    let gm := FontAtlas.glyphMeta sizeIdx (FontAtlas.cpSlot cp)
    let adv := FontAtlas.metaAdvance gm
    let gw := FontAtlas.metaWidth gm
    let gh := FontAtlas.metaHeight gm
    let dlen := FontAtlas.metaDataLen gm
    if gw > 0 && gh > 0 && dlen > 0 then
      let gx : S64 := penX + FontAtlas.metaXOffBias gm - 16
      let gy : S64 := y + FontAtlas.metaTopOff gm
      if s64Gt (gx + gw) eff.x && s64Lt gx effX1 &&
         s64Gt (gy + gh) eff.y && s64Lt gy effY1 then
        b.blendGlyph gx gy cx0 cy0 cx1 cy1 FontAtlas.atlasData (FontAtlas.metaDataOff gm) dlen gw fg
        glyphs := glyphs + 1
    penX := penX + adv
  return glyphs

private def drawTextLine (b : Backend) (s : String) (x y : S64) (sizeIdx : UInt8)
    (fg : UInt32) (clip : Rect) : BaseIO Nat := do
  let ns := FontAtlas.normalizeText s
  drawTextSlice b ns 0 ns.utf8ByteSize x y sizeIdx fg clip

private def drawTextWrapped (b : Backend) (s : String) (x y maxW : S64) (sizeIdx : UInt8)
    (centered rightAlign : Bool) (fg : UInt32) (clip : Rect) (maxLines : Nat := 64) :
    BaseIO (Nat × Bool × Nat) := do
  let ns := FontAtlas.normalizeText s
  let wN := if s64Lt maxW 24 then 24 else maxW.toNat
  let (lines, trunc) := wrapText sizeIdx ns wN maxLines
  let lh := (FontAtlas.lineHeight sizeIdx).toNat
  let lhU := lh.toUInt64
  let mut cy := y
  let mut totalGlyphs : Nat := 0
  for ln in lines do
    let lw := ln.widthPx.toUInt64
    let lx : S64 :=
      if centered then
        if s64Gt maxW lw then x + (maxW - lw) / 2 else x
      else if rightAlign then
        if s64Gt maxW lw then x + (maxW - lw) else x
      else x
    let g ← drawTextSlice b ns ln.startByte ln.endByte lx cy sizeIdx fg clip
    totalGlyphs := totalGlyphs + g
    cy := cy + lhU
  let outH := (if lines.size == 0 then 1 else lines.size) * lh
  return (outH, trunc, totalGlyphs)

private def repeatBullets (n : Nat) : String := Id.run do
  let lim := if n > 48 then 48 else n
  let mut out : String := ""
  for _ in [:lim] do
    out := out.push (Char.ofNat 0x2022)
  return out

/-! ## Layout, Measurement & Recursive Rendering Engine -/

private def isHiddenMenuOrSwipe (w : WireNode) : Bool :=
  match w with
  | .button _ _ _ dec _ => dec.menu || (dec.swipe != "none" && dec.swipe != "")
  | _ => false

private def pickButtonFont (cfg : Config) (role : String) (label : String) (maxTextW : Nat) : UInt8 :=
  let pref : UInt8 :=
    if role == "primary" || role == "destructive" then
      if cfg.widthPx >= 1200 then FontAtlas.sizeHeading else FontAtlas.sizeBody
    else FontAtlas.sizeBody
  let wPref := (FontAtlas.measureText pref label).toNat
  if wPref <= maxTextW then pref
  else if pref > FontAtlas.sizeBody && (FontAtlas.measureText FontAtlas.sizeBody label).toNat <= maxTextW then
    FontAtlas.sizeBody
  else if pref > FontAtlas.sizeCaption then FontAtlas.sizeCaption
  else pref

private def buttonNaturalWidth (cfg : Config) (w : WireNode) (maxW : Nat) : Nat :=
  let calcW (label role : String) (dec : Decor) : Nat :=
    let sz := FontAtlas.sizeBody
    let tw := (FontAtlas.measureText sz label).toNat
    let symW := if dec.symbol.utf8ByteSize > 0 then pt cfg 20 else 0
    let chevW := if dec.chevron then pt cfg 16 else 0
    let padX := if role == "plain" then pt cfg 10 else pt cfg 16
    let minW := pt cfg 44
    let raw := tw + symW + chevW + padX * 2
    let clamped0 := if raw < minW then minW else raw
    if clamped0 > maxW then maxW else clamped0
  match w with
  | .button label role _ dec _ => calcW label role dec
  | .share label _ _ dec _ => calcW label "plain" dec
  | .link label _ dec _ => calcW label "plain" dec
  | _ => pt cfg 60

private def isControlChild (w : WireNode) : Bool :=
  match w with
  | .button .. | .share .. | .link .. => true
  | _ => false

private partial def naturalRowChildWidth (cfg : Config) (w : WireNode) (availW : Nat) : Nat :=
  match w with
  | .button .. | .share .. | .link .. => buttonNaturalWidth cfg w availW
  | .text s style cd _ =>
    let sz := styleToSize cfg style
    let tw := (FontAtlas.measureText sz s).toNat + (if cd.badge then pt cfg 22 else pt cfg 6)
    min availW (max (pt cfg 24) tw)
  | .icon .. => pt cfg 24
  | .progress label _ _ =>
    if label.utf8ByteSize == 0 then pt cfg 36 else min availW (pt cfg 140)
  | .row cs _ _ => Id.run do
    let gap := pt cfg 8
    let mut tot : Nat := 0
    let mut cnt : Nat := 0
    for c in cs do
      match c with
      | .spacer .. => continue
      | _ =>
        if isHiddenMenuOrSwipe c then continue
        let cw := naturalRowChildWidth cfg c availW
        tot := if cnt == 0 then cw else tot + gap + cw
        cnt := cnt + 1
    return min availW (max (pt cfg 24) tot)
  | _ => min availW (pt cfg 120)

private partial def measureWire (cfg : Config) (w : WireNode) (availW : Nat) : Nat := Id.run do
  match w with
  | .spacer .. | .toolbar .. | .sheet .. | .alert .. => return 0
  | .divider .. => return max 2 (pt cfg 1)
  | .text s style dec _ =>
    let sz := styleToSize cfg style
    let padX := if dec.badge then pt cfg 20 else 0
    let padY := if dec.badge then pt cfg 10 else 0
    let ns := FontAtlas.normalizeText s
    let (lines, _) := wrapText sz ns (if availW > padX then availW - padX else 24) 64
    let nl := max 1 lines.size
    return nl * (FontAtlas.lineHeight sz).toNat + padY
  | .button _ _ _ dec _ =>
    if dec.menu || (dec.swipe != "none" && dec.swipe != "") then return 0
    else return pt cfg 40
  | .share .. | .link .. => return pt cfg 40
  | .field .. => return pt cfg 42
  | .input kind label _ _ _ _ _ =>
    let isMulti := kind == "multiline" || kind == "letter"
    let boxH := if isMulti then pt cfg 82 else pt cfg 42
    let lblH := if label.utf8ByteSize > 0 then (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat + pt cfg 4 else 0
    return lblH + boxH
  | .toggle .. | .picker .. => return pt cfg 38
  | .stepper .. => return pt cfg 40
  | .labeled label value _ _ =>
    let sz := FontAtlas.sizeBody
    let lw := (FontAtlas.measureText sz label).toNat
    let minValW := pt cfg 70
    let maxVW := if availW > lw + pt cfg 16 + minValW then availW - lw - pt cfg 16 else minValW
    let ns := FontAtlas.normalizeText value
    let (lines, _) := if value.utf8ByteSize > 0 then wrapText sz ns maxVW 8 else (#[], false)
    let nl := max 1 lines.size
    return max (pt cfg 28) (nl * (FontAtlas.lineHeight sz).toNat + pt cfg 6)
  | .progress label _ _ =>
    if label.utf8ByteSize > 0 then return pt cfg 58 else return pt cfg 34
  | .icon .. => return pt cfg 28
  | .qr .. => return min availW (pt cfg 232)
  | .page .. => return pt cfg 130
  | .document .. => return (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat + pt cfg 8
  | .disclosure _ expanded cs _ _ =>
    let mut h := pt cfg 38
    if expanded then
      let subW := if availW > pt cfg 16 then availW - pt cfg 16 else availW
      for c in cs do
        let kh := measureWire cfg c subW
        if kh > 0 then h := h + pt cfg 8 + kh
    return h
  | .empty _ icon msg cs _ _ =>
    let mut h := if icon.utf8ByteSize > 0 then pt cfg 48 else pt cfg 16
    h := h + (FontAtlas.lineHeight FontAtlas.sizeHeading).toNat + pt cfg 8
    if msg.utf8ByteSize > 0 then
      let (lines, _) := wrapText FontAtlas.sizeBody (FontAtlas.normalizeText msg) (max 40 availW) 12
      h := h + (max 1 lines.size) * (FontAtlas.lineHeight FontAtlas.sizeBody).toNat + pt cfg 12
    for c in cs do
      let kh := measureWire cfg c availW
      if kh > 0 then h := h + pt cfg 10 + kh
    return h
  | .row cs _ _ =>
    let gap := pt cfg 8
    let mut visCount : Nat := 0
    let mut hasCol := false
    for c in cs do
      match c with
      | .spacer .. => continue
      | _ =>
        if isHiddenMenuOrSwipe c then continue
        match c with
        | .col .. | .list .. | .input .. | .field .. => hasCol := true
        | _ => pure ()
        visCount := visCount + 1
    if visCount == 0 then return 0
    else
      let totalGaps := gap * (if visCount > 0 then visCount - 1 else 0)
      let itemW := max (pt cfg 30) ((if availW > totalGaps then availW - totalGaps else availW) / visCount)
      let mut maxH := pt cfg 34
      for c in cs do
        match c with
        | .spacer .. => continue
        | _ =>
          if isHiddenMenuOrSwipe c then continue
          let cw :=
            match c with
            | .col .. | .list .. | .input .. | .field .. => if hasCol && availW > pt cfg 120 then availW - pt cfg 120 else itemW
            | _ => itemW
          let kh := measureWire cfg c cw
          if kh > maxH then maxH := kh
      return maxH
  | .col cs _ _ =>
    let gap := pt cfg 6
    let mut h : Nat := 0
    let mut first := true
    for c in cs do
      if isHiddenMenuOrSwipe c then continue
      let kh := measureWire cfg c availW
      if kh == 0 then continue
      h := if first then kh else h + gap + kh
      first := false
    return h
  | .list cs _ _ =>
    let gap := pt cfg 16
    let mut h : Nat := 0
    let mut first := true
    for c in cs do
      let kh := measureWire cfg c availW
      if kh == 0 then continue
      h := if first then kh else h + gap + kh
      first := false
    return h
  | .section hdr ftr cs _ _ =>
    let mut h : Nat := 0
    if hdr.utf8ByteSize > 0 then
      h := h + (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat + pt cfg 8
    let pad := pt cfg 14
    let innerW := max (pt cfg 40) (if availW > pad * 2 then availW - pad * 2 else availW)
    let gap := pt cfg 12
    let mut cardH := pad * 2
    let mut first := true
    for c in cs do
      if isHiddenMenuOrSwipe c then continue
      let kh := measureWire cfg c innerW
      if kh == 0 then continue
      cardH := if first then cardH + kh else cardH + gap + kh
      first := false
    h := h + cardH
    if ftr.utf8ByteSize > 0 then
      let fW := if availW > pt cfg 8 then availW - pt cfg 8 else availW
      let (lines, _) := wrapText FontAtlas.sizeCaption (FontAtlas.normalizeText ftr) fW 12
      h := h + pt cfg 6 + (max 1 lines.size) * (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat
    return h
  | .screen _ _ _ _ _ cs _ _ | .tabs _ _ _ cs _ _ | .split _ cs _ _ =>
    let mut h : Nat := 0
    for c in cs do
      h := h + measureWire cfg c availW
    return h

private partial def findModal (w : WireNode) (revPath : List Nat) : Option (WireNode × List Nat) :=
  match w with
  | .sheet _ _ _ _ cs _ _ =>
    Id.run do
      for i in [:cs.size] do
        match findModal cs[i]! (i :: revPath) with
        | some found => return some found
        | none => pure ()
      return some (w, revPath.reverse)
  | .alert .. => some (w, revPath.reverse)
  | .col cs .. | .row cs .. | .list cs .. | .section _ _ cs .. | .screen _ _ _ _ _ cs ..
  | .toolbar _ cs .. | .tabs _ _ _ cs .. | .split _ cs .. | .empty _ _ _ cs .. | .disclosure _ _ cs .. =>
    Id.run do
      for i in [:cs.size] do
        match findModal cs[i]! (i :: revPath) with
        | some found => return some found
        | none => pure ()
      return none
  | _ => none

private structure EmitEnv where
  wirePathRev : List Nat := []
  nodeId      : String := ""
  parentId    : String := ""
  inScroll    : Bool := false
  inModal      : Bool := false
  z            : S64 := 0
  bgArgb       : UInt32 := 0xFF0B1120
  clip         : Rect := {}
  suppressChev : Bool := false
  deriving Inhabited

private structure RenderAcc where
  nodes  : Array HitNode := #[]
  glyphs : Nat := 0
  deriving Inhabited

private def pushNode (acc : RenderAcc) (modalActive : Bool) (env : EmitEnv)
    (role label value : String) (frame : Rect)
    (fg bg : UInt32) (interactive isText enabled isPlaceholder focused truncated : Bool)
    (toggleOn : Bool := false) (tabIndex : Nat := 0)
    (optionCount optionSelected : Nat := 0)
    (stepperVal stepperLo stepperHi : Nat := 0)
    (minusRect plusRect : Rect := {}) : RenderAcc :=
  let effClip := Rect.intersect frame env.clip
  let clipped :=
    if env.inScroll then
      s64Lt frame.x env.clip.x || s64Gt (frame.x + frame.w) (env.clip.x + env.clip.w)
    else if s64Gt frame.w 0 && s64Gt frame.h 0 then
      s64Lt frame.x env.clip.x || s64Lt frame.y env.clip.y ||
      s64Gt (frame.x + frame.w) (env.clip.x + env.clip.w) ||
      s64Gt (frame.y + frame.h) (env.clip.y + env.clip.h)
    else false
  let node : HitNode :=
    { id := env.nodeId
      parentId := env.parentId
      role := role
      label := label
      value := value
      wirePath := env.wirePathRev.reverse
      frame := frame
      clip := effClip
      z := env.z
      enabled := enabled
      interactive := interactive
      isText := isText
      isPlaceholder := isPlaceholder
      obscured := modalActive && !env.inModal
      inModal := env.inModal
      inScroll := env.inScroll
      focused := focused
      truncated := truncated
      clipped := clipped
      fgArgb := fg
      bgArgb := bg
      toggleOn := toggleOn
      tabIndex := tabIndex
      optionCount := optionCount
      optionSelected := optionSelected
      stepperVal := stepperVal
      stepperLo := stepperLo
      stepperHi := stepperHi
      minusRect := minusRect
      plusRect := plusRect }
  { acc with nodes := acc.nodes.push node }

private def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && listEqNat xs ys
  | _, _ => false

private def isFocusedPath (focusPath : Option (List Nat)) (env : EmitEnv) : Bool :=
  match focusPath with
  | none => false
  | some fp => listEqNat fp env.wirePathRev.reverse

private def WireNode.getNodeId : WireNode → String
  | .text _ _ _ nid => nid
  | .col _ _ nid => nid
  | .row _ _ nid => nid
  | .button _ _ _ _ nid => nid
  | .field _ _ _ _ nid => nid
  | .toggle _ _ _ nid => nid
  | .divider _ nid => nid
  | .spacer _ nid => nid
  | .input _ _ _ _ _ _ nid => nid
  | .list _ _ nid => nid
  | .section _ _ _ _ nid => nid
  | .labeled _ _ _ nid => nid
  | .screen _ _ _ _ _ _ _ nid => nid
  | .toolbar _ _ _ nid => nid
  | .tabs _ _ _ _ _ nid => nid
  | .split _ _ _ nid => nid
  | .sheet _ _ _ _ _ _ nid => nid
  | .alert _ _ _ _ _ nid => nid
  | .picker _ _ _ _ nid => nid
  | .progress _ _ nid => nid
  | .icon _ _ nid => nid
  | .qr _ _ nid => nid
  | .share _ _ _ _ nid => nid
  | .link _ _ _ nid => nid
  | .page _ _ nid => nid
  | .document _ _ _ nid => nid
  | .empty _ _ _ _ _ nid => nid
  | .disclosure _ _ _ _ nid => nid
  | .stepper _ _ _ _ _ _ nid => nid

private partial def renderWireNode (b : Backend) (cfg : Config) (pal : Palette)
    (modalActive : Bool) (focusPath : Option (List Nat)) (env : EmitEnv)
    (w : WireNode) (x y : S64) (availW : Nat) (inCard : Bool) (acc : RenderAcc) :
    BaseIO (Nat × RenderAcc) := do
  let ownId := w.getNodeId
  let env :=
    if ownId.utf8ByteSize > 0 then
      { env with nodeId := ownId, parentId := if env.nodeId.utf8ByteSize > 0 then env.nodeId else env.parentId }
    else env
  let bg := if inCard then pal.card else env.bgArgb
  match w with
  | .spacer .. | .toolbar .. | .sheet .. | .alert .. =>
    return (0, acc)

  | .divider .. =>
    let h := max 2 (pt cfg 1)
    clipAndFill b x y availW.toUInt64 h.toUInt64 pal.divider env.clip
    return (h, acc)

  | .text s style dec _ =>
    let sz := styleToSize cfg style
    let padX := if dec.badge then pt cfg 10 else 0
    let padY := if dec.badge then pt cfg 5 else 0
    let ns := FontAtlas.normalizeText s
    let wrapW := if availW > padX * 2 then availW - padX * 2 else 24
    let (lines, trunc) := wrapText sz ns wrapW 64
    let nl := max 1 lines.size
    let lh := (FontAtlas.lineHeight sz).toNat
    let h := nl * lh + padY * 2
    let (tbg, fg) :=
      if dec.badge then badgeColors pal dec.tone
      else (bg, toneFg pal dec.tone pal.text)
    let mut bx := x
    let mut bw := availW
    if dec.badge then
      let mut maxLW : Nat := 0
      for ln in lines do
        if ln.widthPx > maxLW then maxLW := ln.widthPx
      bw := min availW (maxLW + padX * 2)
      if dec.centered && availW > bw then
        bx := x + ((availW - bw) / 2).toUInt64
      fillRoundedRect b bx y bw.toUInt64 h.toUInt64 (h / 2).toUInt64 tbg env.clip
    let innerBW := if bw > padX * 2 then bw - padX * 2 else bw
    let (_, _, g) ← drawTextWrapped b s (bx + padX.toUInt64) (y + padY.toUInt64)
      innerBW.toUInt64 sz (dec.centered || dec.badge) false fg env.clip 64
    let fr : Rect := ⟨bx, y, bw.toUInt64, h.toUInt64⟩
    let role := if dec.badge then "statusBadge" else "text"
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env role s s fr fg tbg false true true false false trunc
    return (h, acc1)

  | .button label role enabled dec _ =>
    if dec.menu || (dec.swipe != "none" && dec.swipe != "") then
      return (0, acc)
    let h := pt cfg 40
    let isFilled := role == "primary" || role == "destructive" || role == "secondary"
    let (fill, brd, brdW, fg, contrastBg) : UInt32 × UInt32 × S64 × UInt32 × UInt32 :=
      if !enabled then
        if isFilled then (pal.disabledBg, pal.border, 2, pal.disabledText, pal.disabledBg)
        else (0, 0, 0, pal.disabledText, bg)
      else if role == "primary" then (pal.primary, 0, 0, pal.primaryText, pal.primary)
      else if role == "destructive" then (pal.destructive, 0, 0, pal.destructiveText, pal.destructive)
      else if role == "secondary" then (pal.secondaryBtn, pal.secondaryBtnBorder, 2, pal.secondaryBtnText, pal.secondaryBtn)
      else if role == "cancel" then (0, 0, 0, pal.accent, bg)
      else (0, 0, 0, toneFg pal dec.tone pal.accent, bg)
    if isFilled then
      fillCard b x y availW.toUInt64 h.toUInt64 (pt cfg 10).toUInt64 brdW fill brd env.clip
    let symW := if dec.symbol.utf8ByteSize > 0 then pt cfg 18 else 0
    let showChev := dec.chevron && !env.suppressChev
    let chevW := if showChev then pt cfg 16 else 0
    let padX := pt cfg 8
    let maxTW := if availW > padX * 2 + symW + chevW then availW - padX * 2 - symW - chevW else 16
    let sz := pickButtonFont cfg role label maxTW
    let rawTW := (FontAtlas.measureText sz label).toNat
    let trunc := rawTW > maxTW
    let shown := if trunc then FontAtlas.truncateToWidth sz label maxTW.toUInt64 else label
    let shownW := (FontAtlas.measureText sz shown).toNat
    let tx0 : S64 :=
      if !isFilled && dec.chevron then x + symW.toUInt64
      else x + ((if availW > shownW + symW then (availW - shownW - symW) / 2 else 0) + symW).toUInt64
    let minTx := x + (if !isFilled && dec.chevron then symW else padX / 2 + symW).toUInt64
    let tx := if s64Lt tx0 minTx then minTx else tx0
    if dec.symbol.utf8ByteSize > 0 then
      drawIcon b dec.symbol (tx - (pt cfg 10).toUInt64) (y + (h / 2).toUInt64) (pt cfg 14).toUInt64 fg env.clip
    let lh := (FontAtlas.lineHeight sz).toNat
    let ty := y + (if h > lh then (h - lh) / 2 else 0).toUInt64
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let g ← drawTextLine b shown tx ty sz fg (Rect.intersect env.clip fr)
    if showChev then
      drawIcon b "chevron.right" (x + availW.toUInt64 - (pt cfg 10).toUInt64)
        (y + (h / 2).toUInt64) (pt cfg 12).toUInt64 pal.secondary env.clip
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "button" label "" fr fg contrastBg true false enabled false false trunc
    return (h, acc1)

  | .share label text _ dec _ =>
    let h := pt cfg 40
    let fg := toneFg pal dec.tone pal.accent
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let tw := (FontAtlas.measureText sz label).toNat
    let tx := x + (if availW > tw then (availW - tw) / 2 else 0).toUInt64
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let g ← drawTextLine b label tx (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz fg (Rect.intersect env.clip fr)
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "share" label text fr fg bg true false true false false false
    return (h, acc1)

  | .link label url dec _ =>
    let h := pt cfg 40
    let fg := toneFg pal dec.tone pal.accent
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let shown := FontAtlas.truncateToWidth sz label (if availW > 16 then (availW - 16).toUInt64 else availW.toUInt64)
    let g ← drawTextLine b shown (x + (pt cfg 4).toUInt64) (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz fg (Rect.intersect env.clip fr)
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "link" label url fr fg bg true false true false false false
    return (h, acc1)

  | .field ph val _ _ _ =>
    let h := pt cfg 42
    let focused := isFocusedPath focusPath env
    let brd := if focused then pal.accent else pal.border
    let brdW : S64 := if focused then 4 else 2
    fillCard b x y availW.toUInt64 h.toUInt64 (pt cfg 10).toUInt64 brdW pal.inputBg brd env.clip
    let showingPh := val.utf8ByteSize == 0 && ph.utf8ByteSize > 0
    let fg := if showingPh then pal.placeholder else pal.text
    let padX := pt cfg 12
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let maxW := if availW > padX * 2 then availW - padX * 2 else availW
    let shown := FontAtlas.truncateToWidth sz (if showingPh then ph else val) maxW.toUInt64
    let g ← drawTextLine b shown (x + padX.toUInt64) (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz fg (Rect.intersect env.clip fr)
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "field" ph val fr fg pal.inputBg true false true showingPh focused false
    return (h, acc1)

  | .input kind label ph val _ _ _ =>
    let isSec := kind == "secure"
    let isMulti := kind == "multiline" || kind == "letter"
    let lblH := if label.utf8ByteSize > 0 then (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat + pt cfg 4 else 0
    let boxH := if isMulti then pt cfg 82 else pt cfg 42
    let totalH := lblH + boxH
    let focused := isFocusedPath focusPath env
    let mut gAcc : Nat := 0
    if lblH > 0 then
      let g0 ← drawTextLine b label (x + (pt cfg 2).toUInt64) y FontAtlas.sizeCaption (if focused then pal.accent else pal.secondary) env.clip
      gAcc := gAcc + g0
    let by_ := y + lblH.toUInt64
    let brd := if focused then pal.accent else pal.border
    let brdW : S64 := if focused then 4 else 2
    fillCard b x by_ availW.toUInt64 boxH.toUInt64 (pt cfg 10).toUInt64 brdW pal.inputBg brd env.clip
    let showingPh := val.utf8ByteSize == 0 && ph.utf8ByteSize > 0
    let fg := if showingPh then pal.placeholder else pal.text
    let masked :=
      if isSec && !showingPh then repeatBullets val.length
      else if showingPh then ph else val
    let padX := pt cfg 12
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let fr : Rect := ⟨x, by_, availW.toUInt64, boxH.toUInt64⟩
    let maxW := if availW > padX * 2 then availW - padX * 2 else availW
    if isMulti then
      let (_, _, g1) ← drawTextWrapped b masked (x + padX.toUInt64) (by_ + (pt cfg 8).toUInt64)
        maxW.toUInt64 sz false false fg (Rect.intersect env.clip fr) 4
      gAcc := gAcc + g1
    else
      let shown := FontAtlas.truncateToWidth sz masked maxW.toUInt64
      let g1 ← drawTextLine b shown (x + padX.toUInt64) (by_ + (if boxH > lh then (boxH - lh) / 2 else 0).toUInt64) sz fg (Rect.intersect env.clip fr)
      gAcc := gAcc + g1
    let role := if isSec then "secureField" else if isMulti then "textArea" else "field"
    let a11yLbl := if label.utf8ByteSize > 0 then label else ph
    let nodeVal := if isSec then (if showingPh then "" else masked) else val
    let acc1 := pushNode { acc with glyphs := acc.glyphs + gAcc } modalActive env role a11yLbl nodeVal fr fg pal.inputBg true false true showingPh focused false
    return (totalH, acc1)

  | .toggle label on _ _ =>
    let h := pt cfg 38
    let swW := pt cfg 48
    let swH := pt cfg 28
    let swX := x + (if availW > swW then availW - swW else 0).toUInt64
    let swY := y + (if h > swH then (h - swH) / 2 else 0).toUInt64
    let lblMax := if availW > swW + pt cfg 12 then availW - swW - pt cfg 12 else 40
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let shown := FontAtlas.truncateToWidth sz label lblMax.toUInt64
    let g ← drawTextLine b shown x (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz pal.text env.clip
    let track := if on then pal.toggleOn else pal.toggleOff
    let tbrd := if on then 0 else pal.border
    fillCard b swX swY swW.toUInt64 swH.toUInt64 (swH / 2).toUInt64 (if on then 0 else 2) track tbrd env.clip
    let thumbR := (if swH / 2 > 5 then swH / 2 - 5 else 4).toUInt64
    let thumbCx :=
      if on then swX + swW.toUInt64 - (swH / 2).toUInt64
      else swX + (swH / 2).toUInt64
    fillCircle b thumbCx (swY + (swH / 2).toUInt64) thumbR pal.toggleThumb env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "toggle" label (if on then "1" else "0") fr pal.text bg true false true false false false (toggleOn := on)
    return (h, acc1)

  | .labeled label value dec _ =>
    let sz := FontAtlas.sizeBody
    let symW := if dec.symbol.utf8ByteSize > 0 then pt cfg 20 else 0
    let lw := (FontAtlas.measureText sz label).toNat
    let minValW := pt cfg 70
    let maxVW := if availW > symW + lw + pt cfg 14 + minValW then availW - symW - lw - pt cfg 14 else minValW
    let nsVal := FontAtlas.normalizeText value
    let (lines, trunc) := if value.utf8ByteSize > 0 then wrapText sz nsVal maxVW 8 else (#[], false)
    let nl := max 1 lines.size
    let lh := (FontAtlas.lineHeight sz).toNat
    let h := max (pt cfg 28) (nl * lh + pt cfg 6)
    let (vbg, vfg) := if dec.badge then badgeColors pal dec.tone else (bg, toneFg pal dec.tone pal.secondary)
    if dec.symbol.utf8ByteSize > 0 then
      drawIcon b dec.symbol (x + (pt cfg 8).toUInt64) (y + (h / 2).toUInt64) (pt cfg 15).toUInt64 pal.accent env.clip
    let mut gAcc : Nat := 0
    let lblBudget := if availW > symW + minValW + pt cfg 12 then availW - symW - minValW - pt cfg 12 else availW / 2
    let lblShown := FontAtlas.truncateToWidth sz label lblBudget.toUInt64
    let g0 ← drawTextLine b lblShown (x + symW.toUInt64) (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz pal.text env.clip
    gAcc := gAcc + g0
    if value.utf8ByteSize > 0 then
      if dec.badge then
        let rawW := (FontAtlas.measureText FontAtlas.sizeCaption value).toNat + pt cfg 16
        let bw := min maxVW rawW
        let bh := (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat + pt cfg 6
        let bx := x + (if availW > bw then availW - bw else 0).toUInt64
        let by_ := y + (if h > bh then (h - bh) / 2 else 0).toUInt64
        fillRoundedRect b bx by_ bw.toUInt64 bh.toUInt64 (bh / 2).toUInt64 vbg env.clip
        let bMax := if bw > pt cfg 12 then bw - pt cfg 12 else bw
        let g1 ← drawTextLine b (FontAtlas.truncateToWidth FontAtlas.sizeCaption value bMax.toUInt64)
          (bx + (pt cfg 8).toUInt64) (by_ + (pt cfg 3).toUInt64) FontAtlas.sizeCaption vfg env.clip
        gAcc := gAcc + g1
      else
        let vx := x + (if availW > maxVW then availW - maxVW else 0).toUInt64
        let (_, _, g1) ← drawTextWrapped b value vx (y + (if h > nl * lh then (h - nl * lh) / 2 else 0).toUInt64)
          maxVW.toUInt64 sz false true vfg env.clip 8
        gAcc := gAcc + g1
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + gAcc } modalActive env "labeled" label value fr vfg vbg false true true false false trunc
    return (h, acc1)

  | .picker label options sel _ _ =>
    let h := pt cfg 38
    let chosen := if hSel : sel < options.size then options[sel] else ""
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let cw := (FontAtlas.measureText sz chosen).toNat
    let rightW := cw + pt cfg 22
    let lblMax := if availW > rightW + pt cfg 12 then availW - rightW - pt cfg 12 else availW / 2
    let g0 ← drawTextLine b (FontAtlas.truncateToWidth sz label lblMax.toUInt64) x (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz pal.text env.clip
    let g1 ← drawTextLine b chosen (x + (if availW > rightW then availW - rightW else 0).toUInt64)
      (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz pal.accent env.clip
    drawIcon b "chevron.up.chevron.down" (x + availW.toUInt64 - (pt cfg 8).toUInt64)
      (y + (h / 2).toUInt64) (pt cfg 13).toUInt64 pal.accent env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g0 + g1 } modalActive env "picker" label chosen fr pal.accent bg true false true false false false
      (optionCount := options.size) (optionSelected := sel)
    return (h, acc1)

  | .stepper label detail val lo hi _ _ =>
    let h := pt cfg 40
    let valStr := if detail.utf8ByteSize > 0 then detail else Nat.repr val
    let pillW := pt cfg 88
    let pillH := pt cfg 32
    let px0 := x + (if availW > pillW then availW - pillW else 0).toUInt64
    let py0 := y + (if h > pillH then (h - pillH) / 2 else 0).toUInt64
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let vw := (FontAtlas.measureText sz valStr).toNat
    let lblMax := if availW > pillW + vw + pt cfg 20 then availW - pillW - vw - pt cfg 20 else availW / 2
    let g0 ← drawTextLine b (FontAtlas.truncateToWidth sz label lblMax.toUInt64) x (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz pal.text env.clip
    let g1 ← drawTextLine b valStr (px0 - vw.toUInt64 - (pt cfg 10).toUInt64) (y + (if h > lh then (h - lh) / 2 else 0).toUInt64) sz pal.secondary env.clip
    fillCard b px0 py0 pillW.toUInt64 pillH.toUInt64 (pt cfg 8).toUInt64 2 pal.secondaryBtn pal.secondaryBtnBorder env.clip
    clipAndFill b (px0 + (pillW / 2).toUInt64) (py0 + (pt cfg 5).toUInt64) 2 (pillH - pt cfg 10).toUInt64 pal.border env.clip
    let bsz := FontAtlas.sizeHeading
    let blh := (FontAtlas.lineHeight bsz).toNat
    let mw := (FontAtlas.measureText bsz "-").toNat
    let pw := (FontAtlas.measureText bsz "+").toNat
    let g2 ← drawTextLine b "-" (px0 + (pillW / 4).toUInt64 - (mw / 2).toUInt64) (py0 + (if pillH > blh then (pillH - blh) / 2 else 0).toUInt64) bsz pal.secondaryBtnText env.clip
    let g3 ← drawTextLine b "+" (px0 + (3 * pillW / 4).toUInt64 - (pw / 2).toUInt64) (py0 + (if pillH > blh then (pillH - blh) / 2 else 0).toUInt64) bsz pal.secondaryBtnText env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let mRect : Rect := ⟨px0, py0, (pillW / 2).toUInt64, pillH.toUInt64⟩
    let pRect : Rect := ⟨px0 + (pillW / 2).toUInt64, py0, (pillW - pillW / 2).toUInt64, pillH.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g0 + g1 + g2 + g3 } modalActive env "stepper" label valStr fr pal.secondaryBtnText pal.secondaryBtn true false true false false false
      (stepperVal := val) (stepperLo := lo) (stepperHi := hi) (minusRect := mRect) (plusRect := pRect)
    return (h, acc1)

  | .disclosure title expanded cs _ _ =>
    let hdrH := pt cfg 38
    let sz := FontAtlas.sizeBody
    let lh := (FontAtlas.lineHeight sz).toNat
    let lblMax := if availW > pt cfg 24 then availW - pt cfg 24 else availW
    let g ← drawTextLine b (FontAtlas.truncateToWidth sz title lblMax.toUInt64) x (y + (if hdrH > lh then (hdrH - lh) / 2 else 0).toUInt64) sz pal.text env.clip
    drawIcon b (if expanded then "chevron.down" else "chevron.right")
      (x + availW.toUInt64 - (pt cfg 10).toUInt64) (y + (hdrH / 2).toUInt64) (pt cfg 13).toUInt64 pal.accent env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, hdrH.toUInt64⟩
    let mut accCur := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "disclosure" title (if expanded then "expanded" else "collapsed") fr pal.text bg true false true false false false (toggleOn := expanded)
    let mut totalH := hdrH
    if expanded then
      let indent := pt cfg 16
      let subW := if availW > indent then availW - indent else availW
      for i in [:cs.size] do
        let ke : EmitEnv := { env with wirePathRev := i :: env.wirePathRev }
        let (kh, accNext) ← renderWireNode b cfg pal modalActive focusPath ke cs[i]! (x + indent.toUInt64) (y + (totalH + pt cfg 8).toUInt64) subW inCard accCur
        accCur := accNext
        if kh > 0 then totalH := totalH + pt cfg 8 + kh
    return (totalH, accCur)

  | .progress label _ _ =>
    let h := if label.utf8ByteSize > 0 then pt cfg 58 else pt cfg 34
    let barW := min availW (pt cfg 180)
    let barH := max 6 (pt cfg 6)
    let bx := x + ((availW - barW) / 2).toUInt64
    let by_ := y + (pt cfg 10).toUInt64
    fillRoundedRect b bx by_ barW.toUInt64 barH.toUInt64 (barH / 2).toUInt64 pal.elevated env.clip
    fillRoundedRect b bx by_ (barW / 2).toUInt64 barH.toUInt64 (barH / 2).toUInt64 pal.accent env.clip
    let mut gAcc : Nat := 0
    if label.utf8ByteSize > 0 then
      let sz := FontAtlas.sizeCaption
      let lw := (FontAtlas.measureText sz label).toNat
      let lx := x + (if availW > lw then (availW - lw) / 2 else 0).toUInt64
      gAcc ← drawTextLine b label lx (by_ + (barH + pt cfg 10).toUInt64) sz pal.secondary env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + gAcc } modalActive env "progress" label "" fr pal.secondary bg false false true false false false
    return (h, acc1)

  | .icon name dec _ =>
    let h := pt cfg 28
    let w := min availW (pt cfg 24)
    let fg := toneFg pal dec.tone pal.text
    drawIcon b name (x + (w / 2).toUInt64) (y + (h / 2).toUInt64) (pt cfg 20).toUInt64 fg env.clip
    let fr : Rect := ⟨x, y, w.toUInt64, h.toUInt64⟩
    let acc1 := pushNode acc modalActive env "icon" name "" fr fg bg false false true false false false
    return (h, acc1)

  | .qr text _ _ =>
    let sz := min availW (pt cfg 210)
    let qx := x + ((availW - sz) / 2).toUInt64
    drawQr b text qx y sz.toUInt64 env.clip
    let fr : Rect := ⟨qx, y, sz.toUInt64, sz.toUInt64⟩
    let acc1 := pushNode acc modalActive env "qr" "QR code" text fr 0xFF0F172A 0xFFFFFFFF false false true false false false
    return (sz, acc1)

  | .page path _ _ =>
    let h := pt cfg 130
    fillCard b x y availW.toUInt64 h.toUInt64 (pt cfg 12).toUInt64 2 pal.card pal.border env.clip
    let g ← drawTextLine b path (x + (pt cfg 14).toUInt64) (y + (pt cfg 14).toUInt64) FontAtlas.sizeBody pal.secondary env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "group" path path fr pal.secondary pal.card false true true false false false
    return (h, acc1)

  | .document _ _ _ _ =>
    let msg := "HTML message (tap Show as text)"
    let h := (FontAtlas.lineHeight FontAtlas.sizeCaption).toNat + pt cfg 8
    let g ← drawTextLine b msg x (y + (pt cfg 4).toUInt64) FontAtlas.sizeCaption pal.secondary env.clip
    let fr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
    let acc1 := pushNode { acc with glyphs := acc.glyphs + g } modalActive env "text" msg msg fr pal.secondary bg false true true false false false
    return (h, acc1)

  | .empty title iconName msg cs _ _ =>
    let mut curY := y
    let mut gAcc : Nat := 0
    if iconName.utf8ByteSize > 0 then
      drawIcon b iconName (x + (availW / 2).toUInt64) (curY + (pt cfg 22).toUInt64) (pt cfg 30).toUInt64 pal.secondary env.clip
      curY := curY + (pt cfg 48).toUInt64
    else
      curY := curY + (pt cfg 16).toUInt64
    let tsp := FontAtlas.sizeHeading
    let tw := (FontAtlas.measureText tsp title).toNat
    let g0 ← drawTextLine b title (x + (if availW > tw then (availW - tw) / 2 else 0).toUInt64) curY tsp pal.text env.clip
    gAcc := gAcc + g0
    curY := curY + ((FontAtlas.lineHeight tsp).toNat + pt cfg 8).toUInt64
    if msg.utf8ByteSize > 0 then
      let (mh, _, g1) ← drawTextWrapped b msg x curY availW.toUInt64 FontAtlas.sizeBody true false pal.secondary env.clip 12
      gAcc := gAcc + g1
      curY := curY + (mh + pt cfg 12).toUInt64
    let fr : Rect := ⟨x, y, availW.toUInt64, curY - y⟩
    let mut accCur := pushNode { acc with glyphs := acc.glyphs + gAcc } modalActive env "empty" title msg fr pal.text bg false true true false false false
    for i in [:cs.size] do
      let ke : EmitEnv := { env with wirePathRev := i :: env.wirePathRev }
      let (kh, accNext) ← renderWireNode b cfg pal modalActive focusPath ke cs[i]! x (curY + (pt cfg 10).toUInt64) availW false accCur
      accCur := accNext
      if kh > 0 then curY := curY + (pt cfg 10 + kh).toUInt64
    return (s64ToNat0 (curY - y), accCur)

  | .row cs dec _ =>
    let gap := pt cfg 8
    let n := cs.size
    let mut spacerCount : Nat := 0
    let mut visCount : Nat := 0
    let mut hasFlex := false
    let mut allControls := true
    let mut isSpacer : Array Bool := Array.replicate n false
    let mut isSkip : Array Bool := Array.replicate n false
    let mut chevBtnCount : Nat := 0
    let mut chevBtnIdx : Option Nat := none
    for i in [:n] do
      let c := cs[i]!
      match c with
      | .spacer .. =>
        isSpacer := isSpacer.set! i true
        spacerCount := spacerCount + 1
      | _ =>
        if isHiddenMenuOrSwipe c then
          isSkip := isSkip.set! i true
        else
          visCount := visCount + 1
          if !isControlChild c then allControls := false
          match c with
          | .col .. | .list .. | .input .. | .field .. => hasFlex := true
          | .button _ _ _ bdec _ =>
            if bdec.chevron then
              chevBtnCount := chevBtnCount + 1
              chevBtnIdx := some i
          | _ => pure ()
    if visCount == 0 then return (0, acc)
    let rowChevIdx : Option Nat := if chevBtnCount == 1 then chevBtnIdx else none
    let chevReserve : Nat := if rowChevIdx.isSome then pt cfg 18 else 0
    let layoutW : Nat := if availW > chevReserve then availW - chevReserve else availW

    let mut childW : Array Nat := Array.replicate n 0
    let mut childH : Array Nat := Array.replicate n 0
    let mut rowH : Nat := pt cfg 34
    if spacerCount == 0 && !hasFlex && allControls then
      let gaps := gap * (if visCount > 0 then visCount - 1 else 0)
      let availItems := if layoutW > gaps then layoutW - gaps else layoutW
      let eqW := max (pt cfg 22) (availItems / visCount)
      let rem := if availItems > eqW * visCount then availItems - eqW * visCount else 0
      let mut seen : Nat := 0
      for i in [:n] do
        if isSkip[i]! || isSpacer[i]! then continue
        let wI := eqW + (if seen < rem then 1 else 0)
        childW := childW.set! i wI
        seen := seen + 1
        let hI := measureWire cfg cs[i]! wI
        childH := childH.set! i hI
        if hI > rowH then rowH := hI
    else
      let totalGaps := gap * (if visCount > 0 then visCount - 1 else 0)
      let mut fixedTotal : Nat := 0
      let mut flexIdxs : Array Nat := #[]
      for i in [:n] do
        if isSkip[i]! || isSpacer[i]! then continue
        let c := cs[i]!
        match c with
        | .col .. | .list .. | .input .. | .field .. =>
          flexIdxs := flexIdxs.push i
        | _ =>
          let wRaw := naturalRowChildWidth cfg c layoutW
          let wI :=
            if rowChevIdx == some i && wRaw > pt cfg 16 then wRaw - pt cfg 16
            else wRaw
          childW := childW.set! i wI
          fixedTotal := fixedTotal + wI
      let mut leftover : S64 := layoutW.toUInt64 - totalGaps.toUInt64 - fixedTotal.toUInt64
      if flexIdxs.size > 0 then
        let fw : Nat := max (pt cfg 64) (if s64Gt leftover 0 then leftover.toNat / flexIdxs.size else pt cfg 64)
        for fi in flexIdxs do
          childW := childW.set! fi fw
        leftover := leftover - (fw * flexIdxs.size).toUInt64
      else if s64IsNeg leftover && visCount > 0 && fixedTotal > 0 then
        let availItems := max (pt cfg 24 * visCount) (if layoutW > totalGaps then layoutW - totalGaps else layoutW)
        for i in [:n] do
          if isSkip[i]! || isSpacer[i]! then continue
          let wI := max (pt cfg 20) ((childW[i]! * availItems) / fixedTotal)
          childW := childW.set! i wI
        leftover := 0
      for i in [:n] do
        if isSkip[i]! || isSpacer[i]! then continue
        let hI := measureWire cfg cs[i]! childW[i]!
        childH := childH.set! i hI
        if hI > rowH then rowH := hI
      if spacerCount > 0 && s64Gt leftover 0 then
        let sw := leftover.toNat / spacerCount
        for i in [:n] do
          if isSpacer[i]! then childW := childW.set! i sw

    let mut rowEnv := env
    if dec.selected then
      fillRoundedRect b (x - (pt cfg 4).toUInt64) (y - (pt cfg 2).toUInt64)
        (availW + pt cfg 8).toUInt64 (rowH + pt cfg 4).toUInt64 (pt cfg 8).toUInt64 pal.rowSel env.clip
      rowEnv := { env with bgArgb := pal.rowSel }
    let mut cx := x
    let mut prevVis := false
    let mut accCur := acc
    let mut chevNodeIdx : Option Nat := none
    for i in [:n] do
      if isSkip[i]! then continue
      if isSpacer[i]! then
        cx := cx + childW[i]!.toUInt64
        continue
      if prevVis then cx := cx + gap.toUInt64
      let cy := y + (if rowH > childH[i]! then (rowH - childH[i]!) / 2 else 0).toUInt64
      let isRowChev := rowChevIdx == some i
      if isRowChev then chevNodeIdx := some accCur.nodes.size
      let ke : EmitEnv := { rowEnv with wirePathRev := i :: rowEnv.wirePathRev, suppressChev := isRowChev }
      let (_, accNext) ← renderWireNode b cfg pal modalActive focusPath ke cs[i]! cx cy childW[i]! inCard accCur
      accCur := accNext
      cx := cx + childW[i]!.toUInt64
      prevVis := true
    if rowChevIdx.isSome then
      drawIcon b "chevron.right" (x + availW.toUInt64 - (pt cfg 10).toUInt64)
        (y + (rowH / 2).toUInt64) (pt cfg 12).toUInt64 pal.secondary env.clip
      if let some nIdx := chevNodeIdx then
        if nIdx < accCur.nodes.size then
          let fullRowFr : Rect := ⟨x, y, availW.toUInt64, rowH.toUInt64⟩
          let oldN := accCur.nodes[nIdx]!
          let newN : HitNode := { oldN with frame := fullRowFr, clip := Rect.intersect fullRowFr env.clip }
          accCur := { accCur with nodes := accCur.nodes.set! nIdx newN }
    return (rowH, accCur)

  | .col cs _ _ =>
    let gap := pt cfg 6
    let startNodes := acc.nodes.size
    let firstRowHasChev : Bool :=
      if inCard && cs.size >= 2 then
        match cs[0]! with
        | .row rcs _ _ =>
          let chevCnt := rcs.foldl (init := 0) fun cnt rc =>
            match rc with
            | .button _ _ _ bdec _ => if bdec.chevron then cnt + 1 else cnt
            | _ => cnt
          chevCnt == 1
        | _ => false
      else false
    let mut h : Nat := 0
    let mut first := true
    let mut accCur := acc
    for i in [:cs.size] do
      if isHiddenMenuOrSwipe cs[i]! then continue
      let oy := if first then y else y + (h + gap).toUInt64
      let ke : EmitEnv := { env with wirePathRev := i :: env.wirePathRev }
      let (kh, accNext) ← renderWireNode b cfg pal modalActive focusPath ke cs[i]! x oy availW inCard accCur
      accCur := accNext
      if kh == 0 then continue
      h := if first then kh else h + gap + kh
      first := false
    if firstRowHasChev && h > 0 then
      let mut intCnt : Nat := 0
      let mut soleIdx : Option Nat := none
      for idx in [startNodes:accCur.nodes.size] do
        let nd := accCur.nodes[idx]!
        if nd.interactive then
          intCnt := intCnt + 1
          soleIdx := some idx
      if intCnt == 1 then
        if let some idx := soleIdx then
          let fullColFr : Rect := ⟨x, y, availW.toUInt64, h.toUInt64⟩
          let oldN := accCur.nodes[idx]!
          let newN : HitNode := { oldN with frame := fullColFr, clip := Rect.intersect fullColFr env.clip }
          accCur := { accCur with nodes := accCur.nodes.set! idx newN }
    return (h, accCur)

  | .list cs _ _ =>
    let gap := pt cfg 16
    let mut h : Nat := 0
    let mut first := true
    let mut accCur := acc
    for i in [:cs.size] do
      let oy := if first then y else y + (h + gap).toUInt64
      let ke : EmitEnv := { env with wirePathRev := i :: env.wirePathRev }
      let (kh, accNext) ← renderWireNode b cfg pal modalActive focusPath ke cs[i]! x oy availW inCard accCur
      accCur := accNext
      if kh == 0 then continue
      h := if first then kh else h + gap + kh
      first := false
    return (h, accCur)

  | .section hdr ftr cs _ _ =>
    let mut curY := y
    let mut accCur := acc
    if hdr.utf8ByteSize > 0 then
      let sz := FontAtlas.sizeCaption
      let hh := (FontAtlas.lineHeight sz).toNat
      let hx := x + (pt cfg 4).toUInt64
      let g ← drawTextLine b hdr hx curY sz pal.secondary env.clip
      let hw := if availW > pt cfg 8 then availW - pt cfg 8 else availW
      let hfr : Rect := ⟨hx, curY, hw.toUInt64, hh.toUInt64⟩
      accCur := pushNode { accCur with glyphs := accCur.glyphs + g } modalActive env "sectionHeader" hdr "" hfr pal.secondary env.bgArgb false true true false false false
      curY := curY + (hh + pt cfg 8).toUInt64
    let pad := pt cfg 14
    let innerW := max (pt cfg 40) (if availW > pad * 2 then availW - pad * 2 else availW)
    let gap := pt cfg 12
    let mut cardH := pad * 2
    let mut firstM := true
    for c in cs do
      if isHiddenMenuOrSwipe c then continue
      let kh := measureWire cfg c innerW
      if kh == 0 then continue
      cardH := if firstM then cardH + kh else cardH + gap + kh
      firstM := false
    fillCard b x curY availW.toUInt64 cardH.toUInt64 (pt cfg 14).toUInt64 2 pal.card pal.border env.clip
    let cardEnv : EmitEnv := { env with bgArgb := pal.card }
    let mut cy := curY + pad.toUInt64
    let mut firstR := true
    for i in [:cs.size] do
      if isHiddenMenuOrSwipe cs[i]! then continue
      let ky := if firstR then cy else cy + gap.toUInt64
      let ke : EmitEnv := { cardEnv with wirePathRev := i :: cardEnv.wirePathRev }
      let (kh, accNext) ← renderWireNode b cfg pal modalActive focusPath ke cs[i]! (x + pad.toUInt64) ky innerW true accCur
      accCur := accNext
      if kh == 0 then continue
      cy := ky + kh.toUInt64
      firstR := false
    curY := curY + cardH.toUInt64
    if ftr.utf8ByteSize > 0 then
      curY := curY + (pt cfg 6).toUInt64
      let fW := if availW > pt cfg 8 then availW - pt cfg 8 else availW
      let (fh, ftrTrunc, g) ← drawTextWrapped b ftr (x + (pt cfg 4).toUInt64) curY fW.toUInt64 FontAtlas.sizeCaption false false pal.secondary env.clip 12
      let ffr : Rect := ⟨x + (pt cfg 4).toUInt64, curY, fW.toUInt64, fh.toUInt64⟩
      accCur := pushNode { accCur with glyphs := accCur.glyphs + g } modalActive env "sectionFooter" ftr "" ffr pal.secondary env.bgArgb false true true false false ftrTrunc
      curY := curY + fh.toUInt64
    return (s64ToNat0 (curY - y), accCur)

  | _ =>
    return (0, acc)

/-! ## Top-Level Screen, Tab Dock & Modal Sheet/Alert Chrome -/

private def renderScreenChrome (b : Backend) (cfg : Config) (pal : Palette)
    (st : RenderState) (modalActive : Bool) (scr : WireNode) (scrPath : List Nat)
    (topY botY : S64) (acc : RenderAcc) : BaseIO (RenderState × RenderAcc) := do
  match scr with
  | .screen title back _ largeTitle _ cs _ _ =>
    let W := cfg.widthPx.toUInt64
    let padX := pt cfg 16
    let navH := pt cfg (if largeTitle then 52 else 46)
    let navHU := navH.toUInt64
    let fullClip : Rect := ⟨0, topY, W, if s64Gt botY topY then botY - topY else 0⟩
    let senv : EmitEnv := { wirePathRev := scrPath.reverse, inScroll := false, inModal := false, z := 0, bgArgb := pal.navBg, clip := fullClip }
    clipAndFill b 0 topY W navHU pal.navBg fullClip
    let mut accCur := acc

    let mut titleX : S64 := padX.toUInt64
    if back then
      let bx := (pt cfg 8).toUInt64
      let bw := (pt cfg 78).toUInt64
      let bh := (navH - pt cfg 8).toUInt64
      let by_ := topY + (pt cfg 4).toUInt64
      let bfr : Rect := ⟨bx, by_, bw, bh⟩
      drawIcon b "chevron.left" (bx + (pt cfg 10).toUInt64) (by_ + bh / 2) (pt cfg 15).toUInt64 pal.accent fullClip
      let bsz := FontAtlas.sizeBody
      let blh := FontAtlas.lineHeight bsz
      let g ← drawTextLine b "Back" (bx + (pt cfg 22).toUInt64) (by_ + (if bh > blh then (bh - blh) / 2 else 0)) bsz pal.accent fullClip
      accCur := pushNode { accCur with glyphs := accCur.glyphs + g } modalActive senv "navBack" "Back" "" bfr pal.accent pal.navBg true false true false false false
      titleX := bx + bw + (pt cfg 8).toUInt64

    let mut trailX : S64 := W - padX.toUInt64
    for i in [:cs.size] do
      match cs[i]! with
      | .toolbar _ tcs _ _ =>
        let mut j := tcs.size
        while j > 0 do
          j := j - 1
          let tb := tcs[j]!
          match tb with
          | .button .. =>
            let bw := buttonNaturalWidth cfg tb (pt cfg 116)
            trailX := trailX - bw.toUInt64
            let tenv : EmitEnv := { senv with wirePathRev := j :: i :: senv.wirePathRev }
            let btnH := pt cfg 40
            let by_ := topY + (if navH > btnH then (navH - btnH) / 2 else 0).toUInt64
            let (_, accNext) ← renderWireNode b cfg pal modalActive st.focusPath tenv tb trailX by_ bw false accCur
            accCur := accNext
            trailX := trailX - (pt cfg 6).toUInt64
          | _ => pure ()
      | _ => pure ()

    let tsz := if largeTitle then FontAtlas.sizeTitle else FontAtlas.sizeHeading
    let tlh := FontAtlas.lineHeight tsz
    let tMaxW := s64Max (pt cfg 60).toUInt64 (if s64Gt trailX titleX then trailX - titleX else 0)
    let shownTitle := FontAtlas.truncateToWidth tsz title tMaxW
    let tW := s64Min tMaxW (FontAtlas.measureText tsz shownTitle + (pt cfg 4).toUInt64)
    let tfr : Rect := ⟨titleX, topY + (if navHU > tlh then (navHU - tlh) / 2 else 0), tW, tlh⟩
    let tClip := Rect.intersect fullClip ⟨titleX, topY, tMaxW, navHU⟩
    let tg ← drawTextLine b shownTitle tfr.x tfr.y tsz pal.text tClip
    accCur := pushNode { accCur with glyphs := accCur.glyphs + tg } modalActive senv "text" title title tfr pal.text pal.navBg false true true false false (shownTitle != FontAtlas.normalizeText title)
    clipAndFill b 0 (topY + navHU - 2) W 2 pal.divider fullClip

    let clipTop := topY + navHU + (pt cfg 4).toUInt64
    let scrollTop := topY + navHU + (pt cfg 14).toUInt64
    let scrollBot := botY - (pt cfg 8).toUInt64
    let contentW := max (pt cfg 120) (cfg.widthPx - padX * 2)
    let gap := pt cfg 12
    let mut totalH : Nat := 0
    let mut firstM := true
    for c in cs do
      match c with
      | .toolbar .. | .sheet .. | .alert .. => continue
      | _ =>
        let kh := measureWire cfg c contentW
        if kh == 0 then continue
        totalH := if firstM then kh else totalH + gap + kh
        firstM := false
    let clipViewH := if s64Gt scrollBot clipTop then scrollBot - clipTop else 1
    let viewH := if s64Gt scrollBot scrollTop then scrollBot - scrollTop else 1
    let totalHU := (totalH + pt cfg 16).toUInt64
    let maxScr := if totalHU > viewH then totalHU - viewH else 0
    let clampedScr := s64Clamp st.scrollY 0 maxScr

    let cenv : EmitEnv :=
      { wirePathRev := scrPath.reverse
        inScroll := true
        inModal := false
        z := 0
        bgArgb := pal.canvas
        clip := ⟨0, clipTop, W, clipViewH⟩ }
    let mut cy := scrollTop - clampedScr
    let mut firstR := true
    for i in [:cs.size] do
      let c := cs[i]!
      match c with
      | .toolbar .. | .sheet .. | .alert .. => continue
      | _ =>
        let ky := if firstR then cy else cy + gap.toUInt64
        let ke : EmitEnv := { cenv with wirePathRev := i :: cenv.wirePathRev }
        let (kh, accNext) ← renderWireNode b cfg pal modalActive st.focusPath ke c padX.toUInt64 ky contentW false accCur
        accCur := accNext
        if kh == 0 then continue
        cy := ky + kh.toUInt64
        firstR := false

    if s64Gt maxScr 0 && totalH > 0 then
      let trackW := (max 4 (pt cfg 3)).toUInt64
      let trackX := W - (pt cfg 5).toUInt64
      let thumbH := s64Max (pt cfg 28).toUInt64 ((clipViewH * clipViewH) / totalHU)
      let thumbY := clipTop + ((clipViewH - thumbH) * clampedScr) / maxScr
      fillRoundedRect b trackX thumbY trackW thumbH (trackW / 2) pal.border cenv.clip

    let st' : RenderState :=
      { st with
        scrollY := clampedScr
        maxScrollY := maxScr
        contentHeight := totalHU
        scrollTop := clipTop
        scrollBot := scrollBot }
    return (st', accCur)
  | _ => return (st, acc)

private def renderTabBar (b : Backend) (cfg : Config) (pal : Palette) (modalActive : Bool)
    (labels icons : Array String) (selected : Nat) (tpath : List Nat) (dockY dockH : S64)
    (acc : RenderAcc) : BaseIO RenderAcc := do
  let n := min labels.size 8
  if n == 0 then return acc
  let W := cfg.widthPx.toUInt64
  let marginX := (pt cfg 12).toUInt64
  let barW := W - marginX * 2
  let barFr : Rect := ⟨marginX, dockY, barW, dockH⟩
  let vp : Rect := ⟨0, 0, W, cfg.heightPx.toUInt64⟩
  fillCard b barFr.x barFr.y barFr.w barFr.h (pt cfg 20).toUInt64 2 pal.dockBg pal.border vp
  let benv : EmitEnv := { wirePathRev := tpath.reverse, inScroll := false, inModal := false, z := 20, bgArgb := pal.dockBg, clip := barFr }
  let itemW := (barW - (pt cfg 12).toUInt64) / n.toUInt64
  let tsz := FontAtlas.sizeCaption
  let lh := FontAtlas.lineHeight tsz
  let mut accCur := acc
  for i in [:n] do
    let lbl := labels[i]!
    let ico := if hI : i < icons.size then icons[i] else ""
    let sel := i == selected
    let ix := barFr.x + (pt cfg 6).toUInt64 + i.toUInt64 * itemW
    let ifr : Rect := ⟨ix, barFr.y + (pt cfg 4).toUInt64, itemW, dockH - (pt cfg 8).toUInt64⟩
    let bg := if sel then pal.dockPill else pal.dockBg
    let fg := if sel then pal.badgeTintFg else pal.secondary
    if sel then
      fillRoundedRect b (ifr.x + (pt cfg 2).toUInt64) ifr.y (ifr.w - (pt cfg 4).toUInt64) ifr.h (pt cfg 14).toUInt64 bg barFr
    drawIcon b ico (ix + itemW / 2) (ifr.y + (pt cfg 18).toUInt64) (pt cfg 20).toUInt64 fg barFr
    let lw := FontAtlas.measureText tsz lbl
    let lx := if itemW > lw then ix + (itemW - lw) / 2 else ix
    let g ← drawTextLine b lbl lx (ifr.y + ifr.h - lh - (pt cfg 4).toUInt64) tsz fg ifr
    accCur := pushNode { accCur with glyphs := accCur.glyphs + g } modalActive benv "tab" lbl (if sel then "1" else "0") ifr fg bg true false true false false false (tabIndex := i)
  return accCur

private def renderModalOverlay (b : Backend) (cfg : Config) (pal : Palette)
    (st : RenderState) (modal : WireNode) (mpath : List Nat)
    (topY botY : S64) (acc : RenderAcc) : BaseIO (RenderState × RenderAcc) := do
  let W := cfg.widthPx.toUInt64
  let safeH := if s64Gt botY topY then botY - topY else 0
  let safeClip : Rect := ⟨0, topY, W, safeH⟩
  clipAndBlend b 0 topY W safeH pal.scrimRgb pal.scrimAlpha safeClip

  let (isAlert, title, msg, dismissable, kids) : Bool × String × String × Bool × Array WireNode :=
    match modal with
    | .alert t m _ cs _ _ => (true, t, m, false, cs)
    | .sheet t _ dis _ cs _ _ => (false, t, "", dis, cs)
    | _ => (false, "", "", true, #[])

  let cardW := if isAlert then min (cfg.widthPx - pt cfg 48) (pt cfg 330) else cfg.widthPx - pt cfg 20
  let pad := pt cfg 18
  let gap := pt cfg 10
  let innerW := max (pt cfg 60) (cardW - pad * 2)
  let mut innerH : Nat := 0
  let mut firstM := true
  for c in kids do
    let kh := measureWire cfg c innerW
    if kh == 0 then continue
    innerH := if firstM then kh else innerH + gap + kh
    firstM := false

  let tsp := FontAtlas.sizeHeading
  let tlh := (FontAtlas.lineHeight tsp).toNat
  let csp := FontAtlas.sizeBody
  let clh := (FontAtlas.lineHeight csp).toNat
  let closeW := if !isAlert && dismissable then (FontAtlas.measureText csp "Close").toNat + pt cfg 22 else 0
  let closeH := if !isAlert && dismissable then max (pt cfg 32) (clh + pt cfg 10) else 0
  let hdrRowH := max tlh closeH
  let msgH :=
    if msg.utf8ByteSize > 0 then
      let (mlines, _) := wrapText FontAtlas.sizeBody (FontAtlas.normalizeText msg) innerW 8
      (max 1 mlines.size) * (FontAtlas.lineHeight FontAtlas.sizeBody).toNat + pt cfg 8
    else 0
  let divH := if !isAlert then pt cfg 8 else 0
  let hdrH := hdrRowH + pt cfg 6 + msgH + divH
  let availModalH := if safeH.toNat > pt cfg 32 then safeH.toNat - pt cfg 32 else safeH.toNat
  let maxCardH := max (pt cfg 140) availModalH
  let cardH := min maxCardH (pad * 2 + hdrH + innerH)
  let cardWU := cardW.toUInt64
  let cardHU := cardH.toUInt64
  let cardX := (W - cardWU) / 2
  let cardY :=
    if isAlert then topY + (if safeH > cardHU then (safeH - cardHU) / 2 else 0)
    else botY - cardHU - (pt cfg 10).toUInt64
  let mfr : Rect := ⟨cardX, cardY, cardWU, cardHU⟩
  fillCard b cardX cardY cardWU cardHU (pt cfg 18).toUInt64 2 pal.card pal.border safeClip

  let menv : EmitEnv := { wirePathRev := mpath.reverse, inScroll := false, inModal := true, z := 100, bgArgb := pal.card, clip := mfr }
  let mut accCur := acc
  let mut cy := cardY + pad.toUInt64
  let titleMaxW :=
    if !isAlert && dismissable && innerW > closeW + pt cfg 10 then innerW - closeW - pt cfg 10
    else innerW
  let shownTitle := FontAtlas.truncateToWidth tsp title titleMaxW.toUInt64
  let gTitle ← drawTextLine b shownTitle (cardX + pad.toUInt64) (cy + (if hdrRowH > tlh then (hdrRowH - tlh) / 2 else 0).toUInt64) tsp pal.text mfr
  accCur := { accCur with glyphs := accCur.glyphs + gTitle }

  if !isAlert && dismissable then
    let cfr : Rect := ⟨cardX + cardWU - pad.toUInt64 - closeW.toUInt64,
                       cy + (if hdrRowH > closeH then (hdrRowH - closeH) / 2 else 0).toUInt64,
                       closeW.toUInt64, closeH.toUInt64⟩
    fillCard b cfr.x cfr.y cfr.w cfr.h (pt cfg 10).toUInt64 2 pal.secondaryBtn pal.secondaryBtnBorder mfr
    let lw := FontAtlas.measureText csp "Close"
    let lx := if cfr.w > lw then cfr.x + (cfr.w - lw) / 2 else cfr.x
    let ly := if cfr.h > clh.toUInt64 then cfr.y + (cfr.h - clh.toUInt64) / 2 else cfr.y
    let gClose ← drawTextLine b "Close" lx ly csp pal.secondaryBtnText (Rect.intersect mfr cfr)
    accCur := pushNode { accCur with glyphs := accCur.glyphs + gClose } true menv "dismiss" "Close" "" cfr pal.secondaryBtnText pal.secondaryBtn true false true false false false

  cy := cy + (hdrRowH + pt cfg 6).toUInt64
  if msg.utf8ByteSize > 0 then
    let (mh, _, gMsg) ← drawTextWrapped b msg (cardX + pad.toUInt64) cy innerW.toUInt64 FontAtlas.sizeBody false false pal.secondary mfr 8
    accCur := { accCur with glyphs := accCur.glyphs + gMsg }
    cy := cy + (mh + pt cfg 8).toUInt64
  if !isAlert then
    clipAndFill b (cardX + pad.toUInt64) cy innerW.toUInt64 2 pal.divider mfr
    cy := cy + divH.toUInt64

  let bodyTop := cy
  let bodyBotCand := cardY + cardHU - pad.toUInt64
  let bodyBot := if s64Gt bodyBotCand (bodyTop + 1) then bodyBotCand else bodyTop + 1
  let viewH := if s64Gt bodyBot bodyTop then bodyBot - bodyTop else 1
  let innerHU := innerH.toUInt64
  let (mScr, mMaxScr) : S64 × S64 :=
    if !isAlert then
      let mx := if innerHU > viewH then innerHU - viewH else 0
      (s64Clamp st.modalScrollY 0 mx, mx)
    else (0, 0)
  cy := bodyTop - mScr
  let bodyEnv : EmitEnv :=
    { menv with
      inScroll := !isAlert
      clip := Rect.intersect mfr ⟨cardX, bodyTop, cardWU, viewH⟩ }
  let mut firstR := true
  for i in [:kids.size] do
    let ky := if firstR then cy else cy + gap.toUInt64
    let ke : EmitEnv := { bodyEnv with wirePathRev := i :: bodyEnv.wirePathRev }
    let (kh, accNext) ← renderWireNode b cfg pal true st.focusPath ke kids[i]! (cardX + pad.toUInt64) ky innerW true accCur
    accCur := accNext
    if kh == 0 then continue
    cy := ky + kh.toUInt64
    firstR := false

  if !isAlert && s64Gt mMaxScr 0 && innerH > 0 then
    let trackW := (max 4 (pt cfg 3)).toUInt64
    let trackX := cardX + cardWU - (pt cfg 7).toUInt64
    let thumbH := s64Max (pt cfg 24).toUInt64 ((viewH * viewH) / innerHU)
    let thumbY := bodyTop + ((viewH - thumbH) * mScr) / mMaxScr
    fillRoundedRect b trackX thumbY trackW thumbH (trackW / 2) pal.border bodyEnv.clip

  let st' : RenderState :=
    { st with
      modalActive := true
      modalScrollY := mScr
      modalMaxScrollY := mMaxScr
      modalScrollTop := if !isAlert then bodyTop else 0
      modalScrollBot := if !isAlert then bodyBot else 0 }
  return (st', accCur)

/-! ## Public Rendering, Scroll, Hit-Test & Audit API -/

/-- Render a parsed `WireNode` tree onto `b`, updating `RenderState` (hit nodes, scroll, glyphs). -/
def renderTree (b : Backend) (st0 : RenderState) (root : WireNode) : BaseIO RenderState := do
  let cfg := st0.cfg
  let pal := getPalette cfg.dark
  let W := cfg.widthPx
  let H := cfg.heightPx
  b.fillRect 0 0 W H pal.canvas

  let topY : S64 := (min cfg.safeTopPx H).toUInt64
  let botY : S64 := (if cfg.safeBottomPx > cfg.safeTopPx && cfg.safeBottomPx <= H then cfg.safeBottomPx else H).toUInt64

  let modalOpt := findModal root []
  let modalActive := modalOpt.isSome

  let mut curRoot := root
  let mut rootPath : List Nat := []
  let mut tabsInfo : Option (Array String × Array String × Nat × List Nat) := none
  let mut contentBot := botY
  let mut dockY : S64 := botY
  let dockH : S64 := (pt cfg 60).toUInt64

  match root with
  | .tabs labels icons sel cs _ _ =>
    tabsInfo := some (labels, icons, sel, [])
    dockY := botY - dockH - (pt cfg 8).toUInt64
    contentBot := dockY - (pt cfg 4).toUInt64
    if cs.size > 0 then
      curRoot := cs[0]!
      rootPath := [0]
  | .split shown cs _ _ =>
    if cs.size > 0 then
      let idx := min shown (cs.size - 1)
      curRoot := cs[idx]!
      rootPath := [idx]
  | _ => pure ()

  let mut st : RenderState := { st0 with lastTree := some root, modalActive := modalActive }
  let mut acc : RenderAcc := {}

  match curRoot with
  | .screen .. =>
    let (st1, acc1) ← renderScreenChrome b cfg pal st modalActive curRoot rootPath topY contentBot acc
    st := st1; acc := acc1
  | _ =>
    let padX := pt cfg 16
    let contentW := max (pt cfg 120) (W - padX * 2)
    let totalH := measureWire cfg curRoot contentW
    let rawView := if s64Gt contentBot (topY + (pt cfg 24).toUInt64) then contentBot - topY - (pt cfg 24).toUInt64 else 1
    let totalHU := totalH.toUInt64
    let maxScr := if totalHU > rawView then totalHU - rawView else 0
    let clampedScr := s64Clamp st.scrollY 0 maxScr
    let benv : EmitEnv :=
      { wirePathRev := rootPath.reverse
        inScroll := totalHU > rawView
        inModal := false
        z := 0
        bgArgb := pal.canvas
        clip := ⟨0, topY, W.toUInt64, if s64Gt contentBot topY then contentBot - topY else 0⟩ }
    let (_, acc1) ← renderWireNode b cfg pal modalActive st.focusPath benv curRoot padX.toUInt64 (topY + (pt cfg 12).toUInt64 - clampedScr) contentW false acc
    acc := acc1
    st := { st with scrollY := clampedScr, maxScrollY := maxScr, contentHeight := totalHU,
                    scrollTop := topY + (pt cfg 12).toUInt64, scrollBot := contentBot - (pt cfg 12).toUInt64 }

  if let some (labels, icons, sel, tpath) := tabsInfo then
    acc ← renderTabBar b cfg pal modalActive labels icons sel tpath dockY dockH acc

  match modalOpt with
  | some (mNode, mPath) =>
    let (stM, accM) ← renderModalOverlay b cfg pal st mNode mPath topY botY acc
    st := stM; acc := accM
  | none =>
    st := { st with modalActive := false, modalScrollY := 0, modalMaxScrollY := 0, modalScrollTop := 0, modalScrollBot := 0 }

  return { st with nodes := acc.nodes, glyphCount := acc.glyphs, frameId := st.frameId + 1 }

/-- Parse Wire JSON and render a full frame onto `b`. -/
def renderJson (b : Backend) (st : RenderState) (json : String) : BaseIO (Except String RenderState) := do
  match parseWireJson json with
  | .error e => return .error e
  | .ok tree =>
    let st' ← renderTree b st tree
    return .ok st'

/-- Re-render the most recently parsed tree (e.g. after scroll or focus update). -/
def rerender (b : Backend) (st : RenderState) : BaseIO RenderState := do
  match st.lastTree with
  | some tree => renderTree b st tree
  | none => return st

/-- Apply a vertical scroll delta (`deltaPx` is two's-complement `S64`: `+` scrolls down, `-` scrolls up). -/
def applyScroll (b : Backend) (st : RenderState) (deltaPx : S64) : BaseIO (RenderState × Bool) := do
  if st.modalActive then
    let next := s64Clamp (st.modalScrollY + deltaPx) 0 st.modalMaxScrollY
    if next != st.modalScrollY then
      let st' ← rerender b { st with modalScrollY := next }
      return (st', true)
    return (st, false)
  else
    let next := s64Clamp (st.scrollY + deltaPx) 0 st.maxScrollY
    if next != st.scrollY then
      let st' ← rerender b { st with scrollY := next }
      return (st', true)
    return (st, false)

/-- Scroll node `nodeIdx` into visible viewport and re-render if moved. -/
def scrollIntoView (b : Backend) (st : RenderState) (nodeIdx : Nat) : BaseIO (RenderState × Bool) := do
  if h : nodeIdx < st.nodes.size then
    let n := st.nodes[nodeIdx]
    if !n.inScroll then return (st, false)
    let pad := (pt st.cfg 8).toUInt64
    let (vTop, vBot) :=
      if n.inModal then (st.modalScrollTop + pad, st.modalScrollBot - pad)
      else (st.scrollTop + pad, st.scrollBot - pad)
    let delta : S64 :=
      if s64Lt n.frame.y vTop then n.frame.y - vTop
      else if s64Gt (n.frame.y + n.frame.h) vBot then (n.frame.y + n.frame.h) - vBot
      else 0
    if delta == 0 then return (st, false)
    applyScroll b st delta
  else return (st, false)

/-- Scroll currently focused input and on-screen keyboard (`OK` button) into view. -/
def scrollFocusedAndKbdIntoView (b : Backend) (st0 : RenderState) : BaseIO RenderState := do
  let mut st := st0
  let mut focusIdx : Option Nat := none
  for i in [:st.nodes.size] do
    if st.nodes[i]!.focused then
      focusIdx := some i
      break
  if let some fi := focusIdx then
    let (st1, _) ← scrollIntoView b st fi
    st := st1
  let mut kbdIdx : Option Nat := none
  for i in [:st.nodes.size] do
    let n := st.nodes[i]!
    if n.role == "button" && n.label == "OK" then
      kbdIdx := some i
      break
  if let some ki := kbdIdx then
    let (st2, _) ← scrollIntoView b st ki
    st := st2
  return st

/-- Hit-test physical pixel `(px, py)` against topmost visible enabled interactive node. -/
def hitTest (st : RenderState) (px py : S64) : Option Nat := Id.run do
  let mut best : Option Nat := none
  let mut bestZ : S64 := s64Neg 100000
  for i in [:st.nodes.size] do
    let n := st.nodes[i]!
    if !n.interactive || !n.enabled || n.obscured then continue
    let eff := Rect.intersect n.frame n.clip
    if !eff.contains px py then continue
    if s64Ge n.z bestZ then
      bestZ := n.z
      best := some i
  return best

/-- Decode a tap at `(px, py)` directly into a semantic `TapAction` for `LeanNative.Html.dispatch`. -/
def hitTestAction (st : RenderState) (px py : S64) : TapAction :=
  match hitTest st px py with
  | none => .none
  | some idx =>
    let n := st.nodes[idx]!
    if n.role == "field" || n.role == "input" || n.role == "secureField" || n.role == "textArea" then
      let isSec := n.role == "secureField"
      .openKeyboard n.wirePath (if isSec then "" else n.value) isSec
    else if n.role == "navBack" || n.role == "nav_back" || n.role == "dismiss" then
      .dismiss n.wirePath
    else if n.role == "toggle" || n.role == "switch" || n.role == "disclosure" then
      .toggle n.wirePath (!n.toggleOn)
    else if n.role == "tab" then
      .select n.wirePath n.tabIndex
    else if n.role == "picker" then
      let next := if n.optionCount > 0 then (n.optionSelected + 1) % n.optionCount else 0
      .select n.wirePath next
    else if n.role == "stepper" then
      if n.minusRect.contains px py then
        let next := if n.stepperVal > n.stepperLo then n.stepperVal - 1 else n.stepperLo
        .select n.wirePath next
      else if n.plusRect.contains px py then
        let next := if n.stepperVal < n.stepperHi then n.stepperVal + 1 else n.stepperHi
        .select n.wirePath next
      else .none
    else
      .click n.wirePath

/-! ## Pure-Integer WCAG 2.1 Visual Audit (Zero Floating Point) -/

private def srgbChanLin10000 (c : UInt32) : Nat :=
  let v := c.toNat
  if v <= 10 then (v * 304) / 1000
  else
    let num := v * v * v * 62 + v * v * 9800
    min 10000 (num / 165814)

/-- Integer WCAG 2.1 contrast ratio × 10 (e.g. `45` = `4.5:1`), zero floating point. -/
def contrastX10 (fg bg : UInt32) : Nat :=
  let lum (col : UInt32) : Nat :=
    let r := srgbChanLin10000 ((col >>> 16) &&& 0xFF)
    let g := srgbChanLin10000 ((col >>> 8) &&& 0xFF)
    let b := srgbChanLin10000 (col &&& 0xFF)
    (2126 * r + 7152 * g + 722 * b) / 10000
  let l1 := lum fg
  let l2 := lum bg
  let hi := max l1 l2
  let lo := min l1 l2
  ((hi + 500) * 10) / (lo + 500)

/-- Audit rendered frame for blankness, safe-area leaks, horizontal clipping, overlapping interactive nodes, and low WCAG contrast. -/
def auditVisual (st : RenderState) (minContrastX10 : Nat := 45) : Array AuditIssue := Id.run do
  let mut issues : Array AuditIssue := #[]
  let safeTop := st.cfg.safeTopPx.toUInt64
  let safeBot := st.cfg.safeBottomPx.toUInt64
  let fullRect : Rect := ⟨0, 0, st.cfg.widthPx.toUInt64, st.cfg.heightPx.toUInt64⟩
  if st.nodes.isEmpty || st.glyphCount == 0 then
    issues := issues.push ⟨"blankFrame", "framebuffer", "no rendered nodes or glyphs", fullRect⟩
    return issues
  for i in [:st.nodes.size] do
    let n := st.nodes[i]!
    if n.obscured then continue
    let eff := Rect.intersect n.frame n.clip
    if s64Le eff.w 0 || s64Le eff.h 0 then continue
    if s64Lt eff.y safeTop then
      issues := issues.push ⟨"clipped", if n.label.utf8ByteSize > 0 then n.label else n.role, "node enters top safe area", eff⟩
    if s64Gt (eff.y + eff.h) safeBot then
      issues := issues.push ⟨"clipped", if n.label.utf8ByteSize > 0 then n.label else n.role, "node enters bottom safe area", eff⟩
    if n.clipped then
      issues := issues.push ⟨"clipped", if n.label.utf8ByteSize > 0 then n.label else n.role, "node extends past clip bounds", n.frame⟩
    if n.enabled && !n.isPlaceholder && (n.isText || n.interactive) &&
       (n.label.utf8ByteSize > 0 || n.value.utf8ByteSize > 0) then
      let cx10 := contrastX10 n.fgArgb n.bgArgb
      if cx10 < minContrastX10 then
        issues := issues.push ⟨"lowContrast", if n.label.utf8ByteSize > 0 then n.label else n.role,
          "contrast " ++ Nat.repr (cx10 / 10) ++ "." ++ Nat.repr (cx10 % 10) ++ ":1 < min", eff⟩
  for i in [:st.nodes.size] do
    let a := st.nodes[i]!
    if a.obscured || !a.interactive then continue
    let ea := Rect.intersect a.frame a.clip
    if s64Le ea.w 0 || s64Le ea.h 0 then continue
    for j in [i + 1 : st.nodes.size] do
      let b := st.nodes[j]!
      if b.obscured || !b.interactive || b.z != a.z then continue
      let eb := Rect.intersect b.frame b.clip
      let ov := Rect.intersect ea eb
      if s64Gt ov.w 2 && s64Gt ov.h 2 then
        issues := issues.push ⟨"occluded", if a.label.utf8ByteSize > 0 then a.label else a.role,
          "overlaps interactive node " ++ (if b.label.utf8ByteSize > 0 then b.label else b.role), ov⟩
  return issues

/-! ## EL1 Framebuffer Submit & Live Hit-Tree Export (`sharedBase + 0x00160000`, `"SHT1"`) -/

def hitTreeShmOff   : UInt64 := 0x00160000
def hitTreeMagic    : UInt32 := 0x31544853 -- "SHT1" LE
def hitTreeMaxBytes : Nat    := 122880

private def htJsonEsc (s : String) : String := Id.run do
  let bs := s.toUTF8
  let lim := if bs.size > 240 then 240 else bs.size
  let mut out := ByteArray.emptyWithCapacity (lim + 16)
  for i in [:lim] do
    let c := bs.get! i
    if c == 34 || c == 92 then
      out := out.push 92 |>.push c
    else if c == 10 then
      out := out.push 92 |>.push 110
    else if c == 13 then
      out := out.push 92 |>.push 114
    else if c == 9 then
      out := out.push 92 |>.push 116
    else if c < 32 then
      out := out.push 32
    else
      out := out.push c
  return (String.fromUTF8? out).getD ""

private def htBool (b : Bool) : String := if b then "true" else "false"

private def htS64 (v : S64) : String :=
  if s64IsNeg v then "-" ++ Nat.repr (s64Neg v).toNat else Nat.repr v.toNat

def serializeHitTreeJson (st : RenderState) : String := Id.run do
  let scr := currentScrollY st
  let mut s := "{\"kind\":\"wire\",\"w\":" ++ Nat.repr st.cfg.widthPx ++
    ",\"h\":" ++ Nat.repr st.cfg.heightPx ++
    ",\"scrollY\":" ++ htS64 scr ++
    ",\"modal\":" ++ htBool st.modalActive ++
    ",\"glyphs\":" ++ Nat.repr st.glyphCount ++
    ",\"nodes\":["
  for i in [:st.nodes.size] do
    if s.utf8ByteSize > hitTreeMaxBytes - 4096 then break
    let n := st.nodes[i]!
    if i > 0 then s := s ++ ","
    let safeVal :=
      if n.role == "secureField" then
        if n.isPlaceholder then "" else repeatBullets n.value.length
      else n.value
    s := s ++ "{\"id\":\"" ++ htJsonEsc n.id ++
      "\",\"pid\":\"" ++ htJsonEsc n.parentId ++
      "\",\"role\":\"" ++ htJsonEsc n.role ++
      "\",\"label\":\"" ++ htJsonEsc n.label ++
      "\",\"value\":\"" ++ htJsonEsc safeVal ++
      "\",\"x\":" ++ htS64 n.frame.x ++
      ",\"y\":" ++ htS64 n.frame.y ++
      ",\"w\":" ++ htS64 n.frame.w ++
      ",\"h\":" ++ htS64 n.frame.h ++
      ",\"int\":" ++ htBool n.interactive ++
      ",\"en\":" ++ htBool n.enabled ++
      ",\"foc\":" ++ htBool n.focused ++
      ",\"tog\":" ++ htBool n.toggleOn ++
      ",\"clip\":" ++ htBool n.clipped ++
      ",\"trunc\":" ++ htBool n.truncated ++
      ",\"obs\":" ++ htBool n.obscured ++
      ",\"mod\":" ++ htBool n.inModal ++
      ",\"ph\":" ++ htBool n.isPlaceholder ++
      ",\"txt\":" ++ htBool n.isText ++ "}"
  s := s ++ "],\"issues\":["
  let issues := auditVisual st
  for i in [:issues.size] do
    if s.utf8ByteSize > hitTreeMaxBytes - 512 then break
    let iss := issues[i]!
    if i > 0 then s := s ++ ","
    s := s ++ "{\"kind\":\"" ++ htJsonEsc iss.kind ++
      "\",\"label\":\"" ++ htJsonEsc iss.label ++
      "\",\"detail\":\"" ++ htJsonEsc iss.detail ++ "\"}"
  return s ++ "]}"

def writeHitTreeShm (sharedBase : UInt64) (st : RenderState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let base := sharedBase + hitTreeShmOff
  let bs := (serializeHitTreeJson st).toUTF8
  let n := if bs.size > hitTreeMaxBytes then hitTreeMaxBytes else bs.size
  for i in [:n] do
    Hal.wr8 (base + 8 + i.toUInt64) (bs.get! i)
  Hal.wr32 (base + 4) n.toUInt32
  Hal.dmb
  Hal.wr32 base hitTreeMagic

/-- Publish rendered WireRender frame metadata to EL2 SHM and issue `HVC 5` (FB_SUBMIT) + `HVC 4` (EXIT). -/
def submitFrame (sharedBase fbPa fbBytes : UInt64) (st : RenderState)
    (fastMode actId retVal : UInt64) (renderOk : Bool := true) : BaseIO Unit := do
  if renderOk then
    writeHitTreeShm sharedBase st
  let fbHash ←
    if renderOk then
      if fastMode != 0 then Hal.fbHashFast64 fbPa fbBytes
      else Hal.fnv1a64 fbPa fbBytes
    else pure 0
  let vpOut : UInt64 := (st.cfg.widthPx.toUInt64 <<< 16) ||| st.cfg.heightPx.toUInt64
  let scr := currentScrollY st
  let scrU64 : UInt64 := if !s64IsNeg scr then scr else 0
  Hal.shmWr64 sharedBase 40 1
  Hal.shmWr64 sharedBase 41 (if renderOk then 0 else 1)
  Hal.shmWr64 sharedBase 42 st.nodes.size.toUInt64
  Hal.shmWr64 sharedBase 43 st.glyphCount.toUInt64
  Hal.shmWr64 sharedBase 44 fbPa
  Hal.shmWr64 sharedBase 45 fbBytes
  Hal.shmWr64 sharedBase 46 fastMode
  Hal.shmWr64 sharedBase 80 actId
  Hal.shmWr64 sharedBase 81 0
  Hal.shmWr64 sharedBase 82 0
  Hal.shmWr64 sharedBase 83 scrU64
  Hal.dmb
  if renderOk then
    let _ ← Hal.callHvc 5 fbHash st.cfg.safeTopPx.toUInt64 vpOut
  let _ ← Hal.callHvc 4 retVal 0 0

end WireRender
end SiloEl1
