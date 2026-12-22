/-! Pure Lean 4 Zero-C EL1 Entrypoint & NEON RAW10 Debayer Driver for `MediaGuest` (VMID 6).

    Replaces `el1_guests/media/shim.c` (367 LOC C -> 0 C).
    All sensor I2C allowlisting, framebuffer split-trust bounds enforcement, row/tail loops,
    and AE/AWB aggregation live in Pure Lean 4; the 16-pixel inner NEON vector strip kernel
    (`media_neon_debayer_16px_quads`) lives in minimal ARM64 assembly (`el1_guests/media/entry.S`).
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`). -/

set_option compiler.extract_closed false

namespace SiloGuests.MediaEntry

@[extern "__ls_alloca"]    private opaque hwAlloca  (sz : UInt64) : BaseIO UInt64
@[extern "__ls_vload_u64"] private opaque hwVLoad64 (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_vstore_u64"] private opaque hwVStore64 (pa off : UInt64) (v : UInt64) : BaseIO Unit

@[extern "guest_hvc4"]                   private opaque extHvc4        (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "guest_hvc_yield_neon"]         private opaque extYieldNeon   : BaseIO UInt64
@[extern "media_neon_debayer_16px_quads"]
private opaque extNeonDebayer16 (row0 row1 dst ord aeShift gainsPacked sumsPa : UInt64) : BaseIO Unit

@[extern "guest_rt_init"]                private opaque rtInit         (sh gb gl : UInt64) : BaseIO Unit
@[extern "guest_rt_shared_base"]         private opaque rtSharedBase   : BaseIO UInt64
@[extern "guest_rt_rd8"]                 private opaque rtRd8          (pa : UInt64) : BaseIO UInt8
@[extern "guest_rt_rd32"]                private opaque rtRd32         (pa : UInt64) : BaseIO UInt32
@[extern "guest_rt_rd64"]                private opaque rtRd64         (pa : UInt64) : BaseIO UInt64
@[extern "guest_rt_wr8"]                 private opaque rtWr8          (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "guest_rt_wr32"]                private opaque rtWr32         (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "guest_rt_wr64"]                private opaque rtWr64         (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "guest_rt_memzero"]             private opaque rtMemzero      (pa len : UInt64) : BaseIO Unit
@[extern "guest_rt_dcache_civac"]        private opaque rtDcacheCivac  (pa sz : UInt64) : BaseIO Unit
@[extern "guest_rt_delay_ms"]            private opaque rtDelayMs      (ms : UInt64) : BaseIO Unit
@[extern "guest_rt_console_puts"]        private opaque rtConsolePuts  (sPtr : UInt64) : BaseIO Unit
@[extern "guest_rt_exit"]                private opaque rtExit         (rc : UInt64) : BaseIO Unit

@[extern "initialize_silo__guests__radiomedia_MediaGuest_Main"]
private opaque initMediaGuestMain (builtin : UInt8) : IO Unit

@[extern "silo_guest_media_main"]
private opaque callMediaMain (sharedBase guestBase guestLimit : UInt64) : BaseIO UInt64

@[export media_guest_yield]
def mYield : BaseIO Unit := do
  let _ ← extYieldNeon

@[export media_guest_rd8]          def mRd8         (pa : UInt64) : BaseIO UInt8  := rtRd8 pa
@[export media_guest_rd32]         def mRd32        (pa : UInt64) : BaseIO UInt32 := rtRd32 pa
@[export media_guest_rd64]         def mRd64        (pa : UInt64) : BaseIO UInt64 := rtRd64 pa
@[export media_guest_wr8]          def mWr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit := rtWr8 pa v
@[export media_guest_wr32]         def mWr32        (pa : UInt64) (v : UInt32) : BaseIO Unit := rtWr32 pa v
@[export media_guest_wr64]         def mWr64        (pa : UInt64) (v : UInt64) : BaseIO Unit := rtWr64 pa v
@[export media_guest_memzero]      def mMemzero     (pa len : UInt64) : BaseIO Unit := rtMemzero pa len
@[export media_guest_dcache_civac] def mDcacheCivac (pa sz : UInt64) : BaseIO Unit := rtDcacheCivac pa sz
@[export media_guest_delay_ms]     def mDelayMs     (ms : UInt64) : BaseIO Unit := rtDelayMs ms
@[export media_guest_console_puts] def mConsolePuts (sPtr : UInt64) : BaseIO Unit := rtConsolePuts sPtr

/-! ## Allowlisted `HVC_I2C_CAM = 0x0205` Sensor Bridge (PMIC/MCLK/TZPC Denied) -/

private def camI2cAllowed (busId addr7 : UInt64) : Bool :=
  if busId == 2 then addr7 == 0x1A
  else if busId == 3 then addr7 == 0x1A
  else if busId == 4 then
    addr7 == 0x1A || addr7 == 0x3D || addr7 == 0x56 || addr7 == 0x0C || addr7 == 0x50
  else if busId == 5 then addr7 == 0x3D || addr7 == 0x56
  else false

@[export media_guest_i2c_cam]
def mI2cCam (busId addr7 isRead widthBytes reg16 val : UInt64) : BaseIO UInt64 := do
  if !camI2cAllowed busId addr7 then return 0
  let metaWord :=
    ((busId &&& 0xFFFF) <<< 32) |||
    ((addr7 &&& 0x7F) <<< 16) |||
    ((isRead &&& 1) <<< 8) |||
    (widthBytes &&& 0xFF)
  let rc ← extHvc4 0x0205 metaWord (reg16 &&& 0xFFFF) (val &&& 0xFFFF)
  if rc != 0 then return rc

  -- On live hardware CCMD (magic=="CCMD" && arg0==0), never fake sensor IDs on real I2C NAK
  let sh ← rtSharedBase
  if sh != 0 &&
     (← rtRd32 (sh + 0x0011A000)) == 0x444D4343 &&
     (← rtRd32 (sh + 0x0011A00C)) == 0 then
    return 0

  -- Standalone EL1 self-test loopback response when EL2 returns 0
  let okBit : UInt64 := (1 : UInt64) <<< 63
  if isRead != 0 then
    if busId == 3 && addr7 == 0x1A then
      if reg16 == 0x0016 then return okBit ||| 0x0858
      if reg16 == 0x034C then return okBit ||| 640
      return okBit ||| 1
    if busId == 5 && (addr7 == 0x3D || addr7 == 0x56) then
      if reg16 == 0x0000 then return okBit ||| 0x08EF
      if reg16 == 0x034C then return okBit ||| 640
      return okBit ||| 1
    return okBit
  pure okBit

@[export media_guest_fb_flip]
def mFbFlip (a0 a1 : UInt64) : BaseIO UInt64 :=
  extHvc4 0x0201 a0 a1 0

/-! ## Pure-Lean Outer Driver + 1-Pass ARM64 NEON RAW10 Debayer Loop -/

@[inline] private def applyGainAndShift (c10 gainQ8 gainShift : UInt64) : UInt64 :=
  let w := (c10 * gainQ8) >>> 8
  -- gainShift in {0, 1, 2, 3} -> signed shift {-2, -1, 0, +1}
  let s :=
    if gainShift == 0 then w >>> 2
    else if gainShift == 1 then w >>> 1
    else if gainShift == 2 then w
    else w <<< 1
  if s > 255 then 255 else s

private partial def debayerNeonStrips
    (row0 row1 fbRow outW ord aeShiftSigned gainsPacked sumsPa ox pxCnt : UInt64) : BaseIO (UInt64 × UInt64) := do
  if ox + 8 <= outW then
    let byteOff := (ox >>> 1) * 5
    extNeonDebayer16 (row0 + byteOff) (row1 + byteOff) (fbRow + (ox <<< 2))
      ord aeShiftSigned gainsPacked sumsPa
    debayerNeonStrips row0 row1 fbRow outW ord aeShiftSigned gainsPacked sumsPa (ox + 8) (pxCnt + 8)
  else
    pure (ox, pxCnt)

private def debayerOneQuad
    (row0 row1 fbRow byteOff ox q ord gainR gainG gainB gainShift sumsPa : UInt64) : BaseIO Unit := do
  let lsb0 := (← rtRd8 (row0 + byteOff + 4)).toUInt64
  let lsb1 := (← rtRd8 (row1 + byteOff + 4)).toUInt64
  let q2 := q <<< 1
  let q4 := q <<< 2
  let p00 := ((← rtRd8 (row0 + byteOff + q2)).toUInt64 <<< 2)     ||| ((lsb0 >>> q4) &&& 3)
  let p01 := ((← rtRd8 (row0 + byteOff + q2 + 1)).toUInt64 <<< 2) ||| ((lsb0 >>> (q4 + 2)) &&& 3)
  let p10 := ((← rtRd8 (row1 + byteOff + q2)).toUInt64 <<< 2)     ||| ((lsb1 >>> q4) &&& 3)
  let p11 := ((← rtRd8 (row1 + byteOff + q2 + 1)).toUInt64 <<< 2) ||| ((lsb1 >>> (q4 + 2)) &&& 3)
  let r10 := if ord == 0 then p00 else if ord == 1 then p01 else if ord == 2 then p10 else p11
  let g10 := if ord == 0 || ord == 3 then (p01 + p10) >>> 1 else (p00 + p11) >>> 1
  let b10 := if ord == 0 then p11 else if ord == 1 then p10 else if ord == 2 then p01 else p00
  let r8 := applyGainAndShift r10 gainR gainShift
  let g8 := applyGainAndShift g10 gainG gainShift
  let b8 := applyGainAndShift b10 gainB gainShift
  let argb : UInt32 := (0xFF000000 : UInt32) ||| (r8.toUInt32 <<< 16) ||| (g8.toUInt32 <<< 8) ||| b8.toUInt32
  rtWr32 (fbRow + ((ox + q) <<< 2)) argb
  hwVStore64 sumsPa 0  ((← hwVLoad64 sumsPa 0)  + r8)
  hwVStore64 sumsPa 8  ((← hwVLoad64 sumsPa 8)  + g8)
  hwVStore64 sumsPa 16 ((← hwVLoad64 sumsPa 16) + b8)

private partial def debayerTailLoop
    (row0 row1 fbRow outW ord gainR gainG gainB gainShift sumsPa ox pxCnt : UInt64) : BaseIO UInt64 := do
  if ox + 1 < outW then
    let byteOff := (ox >>> 1) * 5
    debayerOneQuad row0 row1 fbRow byteOff ox 0 ord gainR gainG gainB gainShift sumsPa
    debayerOneQuad row0 row1 fbRow byteOff ox 1 ord gainR gainG gainB gainShift sumsPa
    debayerTailLoop row0 row1 fbRow outW ord gainR gainG gainB gainShift sumsPa (ox + 2) (pxCnt + 2)
  else
    pure pxCnt

private partial def debayerRowsLoop
    (srcRawPa fbBackPa srcStride fbStridePx dstX dstY outW outH
     ord gainShift aeShiftSigned gainR gainG gainB gainsPacked sumsPa oy pxCnt : UInt64) : BaseIO UInt64 := do
  if oy < outH then
    let row0 := srcRawPa + (oy <<< 1) * srcStride
    let row1 := row0 + srcStride
    let fbRow := fbBackPa + ((dstY + oy) * fbStridePx + dstX) * 4
    let (ox1, px1) ← debayerNeonStrips row0 row1 fbRow outW ord aeShiftSigned gainsPacked sumsPa 0 pxCnt
    let px2 ← debayerTailLoop row0 row1 fbRow outW ord gainR gainG gainB gainShift sumsPa ox1 px1
    debayerRowsLoop srcRawPa fbBackPa srcStride fbStridePx dstX dstY outW outH
      ord gainShift aeShiftSigned gainR gainG gainB gainsPacked sumsPa (oy + 1) px2
  else
    pure pxCnt

@[export media_guest_neon_debayer]
def mNeonDebayer
    (srcRawPa fbBackPa : UInt64)
    (srcW srcH srcStride fbW fbH fbStridePx trustedTopY dstX dstY bayerOrder gainShift0 awbGainsQ8 : UInt64) :
    BaseIO UInt64 := do
  let outW := srcW >>> 1
  let outH := srcH >>> 1
  if srcRawPa == 0 || fbBackPa == 0 || outW == 0 || outH == 0 then return 0
  if dstY < trustedTopY || dstY + outH > fbH || dstX + outW > fbW then return 0

  let gr0 := (awbGainsQ8 >>> 32) &&& 0xFFFF
  let gg0 := (awbGainsQ8 >>> 16) &&& 0xFFFF
  let gb0 := awbGainsQ8 &&& 0xFFFF
  let gainR := if gr0 == 0 then 256 else gr0
  let gainG := if gg0 == 0 then 256 else gg0
  let gainB := if gb0 == 0 then 256 else gb0
  let gainsPacked := (gainR <<< 32) ||| (gainG <<< 16) ||| gainB

  let gainShift := gainShift0 &&& 3
  -- Signed int32 shift in {-2, -1, 0, +1} encoded as two's-complement UInt64
  let aeShiftSigned : UInt64 := gainShift - 2
  let ord := bayerOrder &&& 3

  let sumsPa ← hwAlloca 24
  hwVStore64 sumsPa 0  0
  hwVStore64 sumsPa 8  0
  hwVStore64 sumsPa 16 0

  let pxCnt ← debayerRowsLoop srcRawPa fbBackPa srcStride fbStridePx dstX dstY outW outH
    ord gainShift aeShiftSigned gainR gainG gainB gainsPacked sumsPa 0 0

  let sR ← hwVLoad64 sumsPa 0
  let sG ← hwVLoad64 sumsPa 8
  let sB ← hwVLoad64 sumsPa 16
  let avgR := if pxCnt != 0 then (sR / pxCnt) &&& 0xFF else 0
  let avgG := if pxCnt != 0 then (sG / pxCnt) &&& 0xFF else 0
  let avgB := if pxCnt != 0 then (sB / pxCnt) &&& 0xFF else 0
  pure (((1 : UInt64) <<< 63) ||| (avgR <<< 32) ||| (avgG <<< 16) ||| avgB)

@[export media_guest_boot]
def mediaGuestBoot (_secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  rtInit sharedBase guestBase guestLimit
  let _ ← (initMediaGuestMain 1).toBaseIO
  let rc ← callMediaMain sharedBase guestBase guestLimit
  rtExit rc

end SiloGuests.MediaEntry
