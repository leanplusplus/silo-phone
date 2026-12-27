/-! Pure Lean 4 Zero-C ARM64 EL1 Native HAL, Bare Libc, Mini/Alloc Heap & Crash Logger
    for `WinnowEl1` (`winnow_el1.img`).

    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`).
    Zero C files, zero external libc, zero `leannative-journey-v2` C runtime. -/

set_option compiler.extract_closed false

namespace WinnowEl1.NativeHal

/-! ## Declarative Static Aligned `.bss`/`.data` Globals -/

-- Persistent empty `ByteArray` (`m_rc=0, m_cs_sz=0, m_other=1, m_tag=248 (LEAN_SARRAY_TAG), size=0, cap=0`)
-- Persistent empty `Array`     (`m_rc=0, m_cs_sz=0, m_other=0, m_tag=246 (LEAN_ARRAY_TAG),  size=0, cap=0`)
def __ls_aligned_globals : Array (String × Nat × Nat × Bool × Array UInt8) := #[
  ("g_winnow_init_magic",     8,   8, true,  #[]),
  ("g_winnow_shared_base",    8,   8, false, #[]),
  ("g_winnow_exit_requested", 8,   8, false, #[]),
  ("g_winnow_heap_start",     8,   8, false, #[]),
  ("g_winnow_heap_size",      8,   8, false, #[]),
  ("l_ByteArray_empty",       8,   8, true,  #[]),
  ("g_winnow_exc_buf",        256, 8, false, #[]),
  ("g_empty_bytearray_obj",   24,  8, true, #[
    0, 0, 0, 0, 0, 0, 1, 248,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  ]),
  ("g_empty_array_obj",       24,  8, true, #[
    0, 0, 0, 0, 0, 0, 0, 246,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  ])
]

/-! ## Generic `lean-silicon` Bare-Metal Intrinsics (`__ls_*`) -/

@[extern "__ls_vload_u8"]   private opaque hwVLoad8   (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_vload_u16"]  private opaque hwVLoad16  (pa off : UInt64) : BaseIO UInt16
@[extern "__ls_vload_u32"]  private opaque hwVLoad32  (pa off : UInt64) : BaseIO UInt32
@[extern "__ls_vload_u64"]  private opaque hwVLoad64  (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_vstore_u8"]  private opaque hwVStore8  (pa off : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "__ls_vstore_u16"] private opaque hwVStore16 (pa off : UInt64) (v : UInt16) : BaseIO Unit
@[extern "__ls_vstore_u32"] private opaque hwVStore32 (pa off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "__ls_vstore_u64"] private opaque hwVStore64 (pa off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_dmb"]        private opaque hwDmb      : BaseIO Unit
@[extern "__ls_dsb"]        private opaque hwDsb      : BaseIO Unit
@[extern "__ls_isb"]        private opaque hwIsb      : BaseIO Unit
@[extern "__ls_wfe"]        private opaque hwWfe      : BaseIO Unit
@[extern "__ls_trap"]       private opaque hwTrap     : BaseIO Unit
@[extern "__ls_msr"]        private opaque hwMsr      (sys15 : UInt16) (v : UInt64) : BaseIO Unit
@[extern "__ls_sym_addr"]   private opaque hwSymAddr  (sym : @& String) : BaseIO UInt64

@[inline] private def hwRd8  (pa : UInt64) : BaseIO UInt8  := hwVLoad8 pa 0
@[inline] private def hwRd16 (pa : UInt64) : BaseIO UInt16 := hwVLoad16 pa 0
@[inline] private def hwRd32 (pa : UInt64) : BaseIO UInt32 := hwVLoad32 pa 0
@[inline] private def hwRd64 (pa : UInt64) : BaseIO UInt64 := hwVLoad64 pa 0
@[inline] private def hwWr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := hwVStore8 pa 0 v
@[inline] private def hwWr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := hwVStore16 pa 0 v
@[inline] private def hwWr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := hwVStore32 pa 0 v
@[inline] private def hwWr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := hwVStore64 pa 0 v

/-! ## External Assembly, Mini/Alloc & Lean Host Entrypoints -/

@[extern "el1_call_hvc"]                      private opaque callHvc (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "mini_rt_malloc"]                    private opaque miniRtMalloc (sz : UInt64) : BaseIO UInt64
@[extern "mini_rt_free"]                      private opaque miniRtFree   (ptr : UInt64) : BaseIO Unit
@[extern "initialize_winnow__el1_WinnowHost"] private opaque initWinnowHost (builtin : UInt8) : IO Unit
@[extern "winnow_host_main"]                  private opaque callHostMain (secret shared guestBase guestLimit : UInt64) : BaseIO Unit

/-! ## 1. Strict-Alignment-Safe Bare Libc -/

private partial def memcpyWords (dst src count i : UInt64) : BaseIO UInt64 := do
  if i + 8 <= count then
    hwWr64 (dst + i) (← hwRd64 (src + i))
    memcpyWords dst src count (i + 8)
  else
    pure i

private partial def memcpyBytes (dst src count i : UInt64) : BaseIO Unit := do
  if i < count then
    hwWr8 (dst + i) (← hwRd8 (src + i))
    memcpyBytes dst src count (i + 1)

private partial def memcpyBack (dst src i : UInt64) : BaseIO Unit := do
  if i > 0 then
    let im1 := i - 1
    hwWr8 (dst + im1) (← hwRd8 (src + im1))
    memcpyBack dst src im1

@[export memcpy]
def bareMemcpy (dst src count : UInt64) : BaseIO UInt64 := do
  let i8 ←
    if ((dst ||| src) &&& 7) == 0 then memcpyWords dst src count 0
    else pure 0
  memcpyBytes dst src count i8
  pure dst

@[export memmove]
def bareMemmove (dst src count : UInt64) : BaseIO UInt64 := do
  if dst == src || count == 0 then return dst
  if dst < src || (dst - src >= count) then
    let _ ← bareMemcpy dst src count
  else
    memcpyBack dst src count
  pure dst

private partial def memsetWords (dst rep count i : UInt64) : BaseIO UInt64 := do
  if i + 8 <= count then
    hwWr64 (dst + i) rep
    memsetWords dst rep count (i + 8)
  else
    pure i

private partial def memsetBytes (dst : UInt64) (b : UInt8) (count i : UInt64) : BaseIO Unit := do
  if i < count then
    hwWr8 (dst + i) b
    memsetBytes dst b count (i + 1)

@[export memset]
def bareMemset (dst : UInt64) (byte : UInt32) (count : UInt64) : BaseIO UInt64 := do
  let b : UInt8 := byte.toUInt8
  let rep : UInt64 := b.toUInt64 * 0x0101010101010101
  let i8 ←
    if (dst &&& 7) == 0 then memsetWords dst rep count 0
    else pure 0
  memsetBytes dst b count i8
  pure dst

private partial def memcmpLoop (l r count i : UInt64) : BaseIO UInt32 := do
  if i < count then
    let bl ← hwRd8 (l + i)
    let br ← hwRd8 (r + i)
    if bl != br then
      pure (if bl < br then 0xFFFFFFFF else 1)
    else
      memcmpLoop l r count (i + 1)
  else
    pure 0

@[export memcmp]
def bareMemcmp (l r count : UInt64) : BaseIO UInt32 :=
  memcmpLoop l r count 0

private partial def strlenLoop (s i : UInt64) : BaseIO UInt64 := do
  if (← hwRd8 (s + i)) != 0 then strlenLoop s (i + 1) else pure i

@[export strlen]
def bareStrlen (s : UInt64) : BaseIO UInt64 :=
  strlenLoop s 0

/-! ## 2. Mini/Alloc Platform Heap (~20 MiB dynamic heap from `_el1_bss_end` to `guest_base + 0x01700000`) -/

@[export silo_plat_heap]
def siloPlatHeap (outSizePtr : UInt64) : BaseIO UInt64 := do
  let sz ← hwRd64 (← hwSymAddr "g_winnow_heap_size")
  let st ← hwRd64 (← hwSymAddr "g_winnow_heap_start")
  hwWr64 outSizePtr sz
  pure st

@[export rt_malloc]
def rtMalloc (sz : UInt64) : BaseIO UInt64 := miniRtMalloc sz

@[export rt_free]
def rtFree (ptr : UInt64) : BaseIO Unit :=
  if ptr == 0 then pure () else miniRtFree ptr

/-! ## 3. Bare-Metal Panic Traps & HVC Crash Logger -/

private partial def haltForever : BaseIO Unit := do
  hwMsr 0x5A11 0x3C0
  hwDsb
  hwIsb
  hwTrap
  hwWfe
  haltForever

private partial def cstrLenCap (s i lim : UInt64) : BaseIO UInt64 := do
  if i >= lim then pure i
  else if (← hwRd8 (s + i)) == 0 then pure i
  else cstrLenCap s (i + 1) lim

/-- Exit code that tells EL2 the app stopped on an error (`Core.lean` `guestPanicRc`) -/
private def panicExit : UInt64 := 0x494E4150 -- "PANI" LE

/-- Ends this run for good: the next entry is a cold start, never a tap in what is left in memory. -/
private def stopForGood : BaseIO Unit := do
  hwWr64 (← hwSymAddr "g_winnow_init_magic") 0
  let _ ← callHvc 4 panicExit 0 0
  haltForever

@[export rt_stop]
def rtStop (msg : UInt64) : BaseIO Unit := do
  if msg != 0 then
    let n ← cstrLenCap msg 0 120
    if n > 0 then
      hwDmb
      let _ ← callHvc 10 msg n 0
  stopForGood

/-- `lean_panic_fn` and `outOfBounds` receive the default value, not a text address: never log it. -/
@[export rt_stop_panic]
def rtStopPanic (defVal : UInt64) : BaseIO UInt64 := do rtStop 0; pure defVal

@[export lean_internal_panic]
def internalPanic (msg : UInt64) : BaseIO Unit := rtStop msg

@[export lean_internal_panic_out_of_memory]
def internalPanicOom : BaseIO Unit := rtStop 0

@[export lean_internal_panic_overflow]
def internalPanicOvf : BaseIO Unit := rtStop 0

@[export lean_internal_panic_unreachable]
def internalPanicUnreach : BaseIO UInt64 := do rtStop 0; pure 0

@[export lean_byte_array_get_panic]
def byteArrayGetPanic : BaseIO UInt8 := do stopForGood; pure 0

@[export lean_byte_array_set_panic]
def byteArraySetPanic (a : UInt64) : BaseIO UInt64 := do stopForGood; pure a

@[export lean_array_get_borrowed_panic]
def arrayGetBorrowedPanic (defVal : UInt64) : BaseIO UInt64 := do stopForGood; pure defVal

private def putBufByte (buf pos : UInt64) (b : UInt8) : BaseIO UInt64 := do
  if pos < 250 then
    hwWr8 (buf + pos) b
    pure (pos + 1)
  else
    pure pos

private partial def putHexLoop (buf pos v : UInt64) (shift : UInt64) (started : Bool) : BaseIO UInt64 := do
  let d := (v >>> shift) &&& 0xF
  let nowStarted := started || d != 0 || shift == 0
  let pos' ←
    if nowStarted then
      let ch : UInt8 := if d < 10 then (48 + d).toUInt8 else (87 + d).toUInt8
      putBufByte buf pos ch
    else
      pure pos
  if shift >= 4 then
    putHexLoop buf pos' v (shift - 4) nowStarted
  else
    pure pos'

private def putHex64 (buf pos v : UInt64) : BaseIO UInt64 := do
  let pos ← putBufByte buf pos 48 -- '0'
  let pos ← putBufByte buf pos 120 -- 'x'
  putHexLoop buf pos v 60 false

@[export winnow_el1_exc_panic]
def excPanic (esr elr far regs : UInt64) : BaseIO Unit := do
  let buf ← hwSymAddr "g_winnow_exc_buf"
  let base ← hwSymAddr "_el1_start"
  let lr ← hwRd64 (regs + 40)
  let x0 ← hwRd64 regs
  let x1 ← hwRd64 (regs + 8)
  -- "[WINNOW/EXC] e="
  let mut p : UInt64 := 0
  p ← putBufByte buf p 91  -- '['
  p ← putBufByte buf p 87  -- 'W'
  p ← putBufByte buf p 73  -- 'I'
  p ← putBufByte buf p 78  -- 'N'
  p ← putBufByte buf p 47  -- '/'
  p ← putBufByte buf p 69  -- 'E'
  p ← putBufByte buf p 88  -- 'X'
  p ← putBufByte buf p 67  -- 'C'
  p ← putBufByte buf p 93  -- ']'
  p ← putBufByte buf p 32  -- ' '
  p ← putHex64 buf p esr
  p ← putBufByte buf p 32
  p ← putHex64 buf p (if elr >= base then elr - base else elr)
  p ← putBufByte buf p 32
  p ← putHex64 buf p far
  p ← putBufByte buf p 32
  p ← putHex64 buf p (if lr >= base then lr - base else lr)
  p ← putBufByte buf p 32
  p ← putHex64 buf p x0
  p ← putBufByte buf p 32
  p ← putHex64 buf p x1
  p ← putBufByte buf p 10  -- '\n'
  hwDmb
  let _ ← callHvc 10 buf p 0
  stopForGood

/-! ## 4. Volatile SHM/FB Primitives, Fast Fill & Fast 64-Bit Hashes (`SiloEl1.Hal` ABI) -/

@[export el1_hal_rd8]  def halRd8  (pa : UInt64) : BaseIO UInt8  := hwRd8 pa
@[export el1_hal_rd16] def halRd16 (pa : UInt64) : BaseIO UInt16 := hwRd16 pa
@[export el1_hal_rd32] def halRd32 (pa : UInt64) : BaseIO UInt32 := hwRd32 pa
@[export el1_hal_rd64] def halRd64 (pa : UInt64) : BaseIO UInt64 := hwRd64 pa
@[export el1_hal_wr8]  def halWr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := hwWr8 pa v
@[export el1_hal_wr16] def halWr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := hwWr16 pa v
@[export el1_hal_wr32] def halWr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := hwWr32 pa v
@[export el1_hal_wr64] def halWr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := hwWr64 pa v
@[export el1_hal_dmb]  def halDmb  : BaseIO Unit := hwDmb

@[export el1_hal_memzero]
def halMemzero (pa len : UInt64) : BaseIO Unit := do
  let i8 ← if (pa &&& 7) == 0 then memsetWords pa 0 len 0 else pure 0
  memsetBytes pa 0 len i8

private partial def fillRowPair (p pair : UInt64) (rem : UInt64) : BaseIO Unit := do
  if rem >= 2 then
    hwWr64 p pair
    fillRowPair (p + 8) pair (rem - 2)
  else if rem == 1 then
    hwWr32 p pair.toUInt32

private partial def fillRectRows (rowPa strideBytes wPx hRem : UInt64) (col32 : UInt32) (pair : UInt64) : BaseIO Unit := do
  if hRem > 0 then
    if (rowPa &&& 7) == 0 then
      fillRowPair rowPa pair wPx
    else
      hwWr32 rowPa col32
      if wPx > 1 then
        fillRowPair (rowPa + 4) pair (wPx - 1)
    fillRectRows (rowPa + strideBytes) strideBytes wPx (hRem - 1) col32 pair

@[export el1_hal_fill_u32_rect]
def halFillU32Rect (fbPa strideBytes x y w h : UInt64) (col32 : UInt32) : BaseIO Unit := do
  if w == 0 || h == 0 then return ()
  let c64 := col32.toUInt64
  let pair := c64 ||| (c64 <<< 32)
  let rowPa := fbPa + y * strideBytes + (x <<< 2)
  fillRectRows rowPa strideBytes w h col32 pair

@[inline] private def blend4Pix (dst fg : UInt32) (a4 : UInt32) : UInt32 :=
  if a4 == 0 then dst
  else if a4 >= 15 then fg ||| (0xFF000000 : UInt32)
  else
    let inv := 15 - a4
    let dr := (dst >>> 16) &&& 0xFF
    let dg := (dst >>> 8) &&& 0xFF
    let db := dst &&& 0xFF
    let sr := (fg >>> 16) &&& 0xFF
    let sg := (fg >>> 8) &&& 0xFF
    let sb := fg &&& 0xFF
    let r := ((sr * a4 + dr * inv + 7) * 4369) >>> 16
    let g := ((sg * a4 + dg * inv + 7) * 4369) >>> 16
    let b := ((sb * a4 + db * inv + 7) * 4369) >>> 16
    (0xFF000000 : UInt32) ||| (r <<< 16) ||| (g <<< 8) ||| b

@[inline] private def blend8Pix (dst src : UInt32) (a8 : UInt32) : UInt32 :=
  if a8 == 0 then dst
  else if a8 >= 255 then src ||| (0xFF000000 : UInt32)
  else
    let inv := 255 - a8
    let dr := (dst >>> 16) &&& 0xFF
    let dg := (dst >>> 8) &&& 0xFF
    let db := dst &&& 0xFF
    let sr := (src >>> 16) &&& 0xFF
    let sg := (src >>> 8) &&& 0xFF
    let sb := src &&& 0xFF
    let r := ((sr * a8 + dr * inv + 128) * 257) >>> 16
    let g := ((sg * a8 + dg * inv + 128) * 257) >>> 16
    let b := ((sb * a8 + db * inv + 128) * 257) >>> 16
    (0xFF000000 : UInt32) ||| (r <<< 16) ||| (g <<< 8) ||| b

private partial def blendRowPixels (p : UInt64) (col32 a8 : UInt32) (rem : UInt64) : BaseIO Unit := do
  if rem > 0 then
    let dst ← hwRd32 p
    hwWr32 p (blend8Pix dst col32 a8)
    blendRowPixels (p + 4) col32 a8 (rem - 1)

private partial def blendRectRows (rowPa strideBytes wPx hRem : UInt64) (col32 a8 : UInt32) : BaseIO Unit := do
  if hRem > 0 then
    blendRowPixels rowPa col32 a8 wPx
    blendRectRows (rowPa + strideBytes) strideBytes wPx (hRem - 1) col32 a8

@[export el1_hal_blend_u32_rect]
def halBlendU32Rect (fbPa strideBytes x y w h : UInt64) (col32 : UInt32) (alpha : UInt8) : BaseIO Unit := do
  if w == 0 || h == 0 || alpha == 0 then return ()
  if alpha == 255 then
    halFillU32Rect fbPa strideBytes x y w h (col32 ||| (0xFF000000 : UInt32))
    return ()
  let rowPa := fbPa + y * strideBytes + (x <<< 2)
  blendRectRows rowPa strideBytes w h col32 alpha.toUInt32

private partial def blendGlyphOpaqueRun (fbPa strideBytes dstXBias dstYBias
    clipX0B clipY0B clipX1B clipY1B glyphW : UInt64) (fgSolid : UInt32)
    (gx gy rem : UInt64) : BaseIO (UInt64 × UInt64) := do
  if rem == 0 then return (gx, gy)
  let bx := dstXBias + gx
  let by_ := dstYBias + gy
  if bx >= clipX0B && bx < clipX1B && by_ >= clipY0B && by_ < clipY1B then
    let pa := fbPa + (by_ - (4096 : UInt64)) * strideBytes + ((bx - (4096 : UInt64)) <<< 2)
    hwWr32 pa fgSolid
  let gx1 := gx + 1
  if gx1 >= glyphW then
    blendGlyphOpaqueRun fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fgSolid 0 (gy + 1) (rem - 1)
  else
    blendGlyphOpaqueRun fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fgSolid gx1 gy (rem - 1)

private partial def blendGlyphLoop (fbPa strideBytes dstXBias dstYBias
    clipX0B clipY0B clipX1B clipY1B glyphW : UInt64) (fg fgSolid : UInt32)
    (atlas : String) (pos endPos : Nat) (gx gy : UInt64) : BaseIO Unit := do
  if pos >= endPos then return ()
  if h : pos < atlas.utf8ByteSize then
    let b := atlas.getUTF8Byte ⟨pos⟩ h
    if b >= 0x20 && b <= 0x4F then
      let run := (b - 0x1F).toUInt64
      let nextX := gx + run
      let (nx, ny) :=
        if nextX < glyphW then (nextX, gy)
        else (nextX % glyphW, gy + nextX / glyphW)
      blendGlyphLoop fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fg fgSolid atlas (pos + 1) endPos nx ny
    else if b >= 0x50 && b <= 0x6D then
      let run := (b - 0x4F).toUInt64
      let (nx, ny) ← blendGlyphOpaqueRun fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fgSolid gx gy run
      blendGlyphLoop fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fg fgSolid atlas (pos + 1) endPos nx ny
    else if b >= 0x6E && b <= 0x7D then
      let a4 := (b - 0x6E).toUInt32
      let bx := dstXBias + gx
      let by_ := dstYBias + gy
      if a4 > 0 && bx >= clipX0B && bx < clipX1B && by_ >= clipY0B && by_ < clipY1B then
        let pa := fbPa + (by_ - (4096 : UInt64)) * strideBytes + ((bx - (4096 : UInt64)) <<< 2)
        if a4 >= 15 then
          hwWr32 pa fgSolid
        else
          let dst ← hwRd32 pa
          hwWr32 pa (blend4Pix dst fg a4)
      let gx1 := gx + 1
      let (nx, ny) := if gx1 >= glyphW then (0, gy + 1) else (gx1, gy)
      blendGlyphLoop fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fg fgSolid atlas (pos + 1) endPos nx ny
    else
      blendGlyphLoop fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fg fgSolid atlas (pos + 1) endPos gx gy

@[export el1_hal_blend_glyph]
def halBlendGlyph (fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B : UInt64)
    (atlas : String) (dataOff dataLen glyphW : UInt64) (fg : UInt32) : BaseIO Unit := do
  if glyphW == 0 || dataLen == 0 then return ()
  let startPos := dataOff.toNat
  let endPos := startPos + dataLen.toNat
  let fgSolid := fg ||| (0xFF000000 : UInt32)
  blendGlyphLoop fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B glyphW fg fgSolid atlas startPos endPos 0 0

private partial def fnv1aLoop (pa len i h : UInt64) : BaseIO UInt64 := do
  if i + 8 <= len then
    let w ← hwRd64 (pa + i)
    let h := ((h ^^^ (w &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ ((w >>> 8) &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ ((w >>> 16) &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ ((w >>> 24) &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ ((w >>> 32) &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ ((w >>> 40) &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ ((w >>> 48) &&& 0xFF)) * 1099511628211)
    let h := ((h ^^^ (w >>> 56)) * 1099511628211)
    fnv1aLoop pa len (i + 8) h
  else if i < len then
    let b ← hwRd8 (pa + i)
    fnv1aLoop pa len (i + 1) ((h ^^^ b.toUInt64) * 1099511628211)
  else
    pure (if h == 0 then 1 else h)

@[export el1_hal_fnv1a64]
def halFnv1a64 (pa len : UInt64) : BaseIO UInt64 :=
  fnv1aLoop pa len 0 14695981039346656037

private partial def fbHashFastLoop (pa n step i h : UInt64) : BaseIO UInt64 := do
  if i < n then
    let w ← hwRd64 (pa + (i <<< 3))
    fbHashFastLoop pa n step (i + step) ((h ^^^ w) * 1099511628211)
  else
    pure (if h == 0 then 1 else h)

@[export el1_hal_fb_hash_fast64]
def halFbHashFast64 (pa lenBytes : UInt64) : BaseIO UInt64 := do
  let nwords := lenBytes >>> 3
  let step := if nwords > 16384 then nwords / 16384 else 1
  fbHashFastLoop pa nwords step 0 14695981039346656037

/-! ## 5. Winnow Runtime Global Accessors & Raw HVC Log Helper -/

@[export winnow_rt_get_shared_base]
def getSharedBase : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_winnow_shared_base")

@[export winnow_rt_set_exit_requested]
def setExitRequested (v : UInt8) : BaseIO Unit := do
  hwWr64 (← hwSymAddr "g_winnow_exit_requested") v.toUInt64

@[export winnow_rt_get_exit_requested]
def getExitRequested : BaseIO UInt8 := do
  let v ← hwRd64 (← hwSymAddr "g_winnow_exit_requested")
  pure v.toUInt8

@[export winnow_rt_set_init_magic]
def setInitMagic (v : UInt64) : BaseIO Unit := do
  hwWr64 (← hwSymAddr "g_winnow_init_magic") v

@[export winnow_rt_get_init_magic]
def getInitMagic : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_winnow_init_magic")

-- Borrowed Lean String object address -> HVC 10 console log (zero copies!)
-- Lean string layout: +0 hdr (8), +8 m_size (byte_len + 1), +16 m_capacity, +24 m_length, +32 m_data[]
@[export winnow_rt_log_str_ptr]
def logStrPtr (strPtr : UInt64) : BaseIO Unit := do
  if strPtr != 0 && (strPtr &&& 1) == 0 then
    let szWithNul ← hwRd64 (strPtr + 8)
    if szWithNul > 1 then
      hwDmb
      let _ ← callHvc 10 (strPtr + 32) (szWithNul - 1) 0

@[export l_Array_instInhabited___redArg]
def arrayInstInhabited : BaseIO UInt64 :=
  hwSymAddr "g_empty_array_obj"

/-! ## 6. EL1 Entry Trampoline (`el1_entry.S` -> `winnow_el1_main`) -/

@[export winnow_el1_main]
def winnowEl1Main (secret shared guestBase guestLimit : UInt64) : BaseIO Unit := do
  hwWr64 (← hwSymAddr "g_winnow_shared_base") shared
  hwWr64 (← hwSymAddr "g_winnow_exit_requested") 0

  let isWarm ←
    if shared != 0 then
      let flag ← hwRd64 (shared + 512)
      let mag  ← hwRd64 (← hwSymAddr "g_winnow_init_magic")
      pure (flag == 1 && mag == (0x57494E3130303031 : UInt64))
    else
      pure false

  if !isWarm then
    let bssEnd ← hwSymAddr "_el1_bss_end"
    let hStart := (bssEnd + 63) &&& (0xFFFFFFFFFFFFFFC0 : UInt64)
    let hEnd   := guestBase + (0x01700000 : UInt64)
    let hSize  := if hEnd > hStart then hEnd - hStart else 0
    hwWr64 (← hwSymAddr "g_winnow_heap_start") hStart
    hwWr64 (← hwSymAddr "g_winnow_heap_size") hSize
    -- Initialize `l_ByteArray_empty` global pointer before Lean module initializers run
    hwWr64 (← hwSymAddr "l_ByteArray_empty") (← hwSymAddr "g_empty_bytearray_obj")
    let _ ← (initWinnowHost 1).toBaseIO

  callHostMain secret shared guestBase guestLimit
  let _ ← callHvc 4 0 0 0
  haltForever

end WinnowEl1.NativeHal
