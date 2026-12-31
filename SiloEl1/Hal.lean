import Init.System.Volatile
import Init.Data.MutByteSlice
import SiloPlatform.CapRing

/-! Pure Lean 4 EL1 Guest HAL, HVC/SMC ABI, CapBroker SPSC JSON Ring Client,
    SHM String/Format Helpers & Shared Boot Self-Test Suite. -/

namespace SiloEl1

namespace Hal

@[inline] def rd8  (pa : UInt64) : BaseIO UInt8  := Volatile.load8 pa
@[inline] def rd16 (pa : UInt64) : BaseIO UInt16 := Volatile.load16 pa
@[inline] def rd32 (pa : UInt64) : BaseIO UInt32 := Volatile.load32 pa
@[inline] def rd64 (pa : UInt64) : BaseIO UInt64 := Volatile.load64 pa

@[inline] def wr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := Volatile.store8 pa v
@[inline] def wr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := Volatile.store16 pa v
@[inline] def wr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := Volatile.store32 pa v
@[inline] def wr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := Volatile.store64 pa v

@[inline] def dmb : BaseIO Unit := Volatile.fence
@[extern "el1_hal_memzero"]        opaque memzero      (pa len : UInt64) : BaseIO Unit
@[extern "el1_hal_fill_u32_rect"]  opaque fillU32Rect  (fbPa strideBytes x y w h : UInt64) (col32 : UInt32) : BaseIO Unit
@[extern "el1_hal_blend_u32_rect"] opaque blendU32Rect (fbPa strideBytes x y w h : UInt64) (col32 : UInt32) (alpha : UInt8) : BaseIO Unit
@[extern "el1_hal_blend_glyph"]    opaque blendGlyph   (fbPa strideBytes dstXBias dstYBias clipX0B clipY0B clipX1B clipY1B : UInt64) (atlas : String) (dataOff dataLen glyphW : UInt64) (fg : UInt32) : BaseIO Unit
@[extern "el1_hal_fnv1a64"]        opaque fnv1a64      (pa len : UInt64) : BaseIO UInt64
@[extern "el1_hal_fb_hash_fast64"] opaque fbHashFast64 (pa lenBytes : UInt64) : BaseIO UInt64

@[extern "el1_call_hvc"]        opaque callHvc       (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "el1_call_smc"]        opaque callSmc       (fid : UInt64) : BaseIO UInt64
@[extern "el1_try_steal_ram"]   opaque tryStealRam   (addr : UInt64) : BaseIO UInt64
@[extern "el1_dcache_civac"]    opaque dcacheCivac   (addr len : UInt64) : BaseIO Unit
@[extern "el1_read_current_el"] opaque readCurrentEl : BaseIO UInt64

@[inline] def shmRd64 (sharedBase idx : UInt64) : BaseIO UInt64 :=
  rd64 (sharedBase + (idx <<< 3))

@[inline] def shmWr64 (sharedBase idx v : UInt64) : BaseIO Unit :=
  wr64 (sharedBase + (idx <<< 3)) v

/-! ## Raw Memory String / Buffer Helpers -/

def readFixedAscii (srcPa maxLen : UInt64) : BaseIO String := do
  let n := maxLen.toNat
  let mut actual : Nat := 0
  for i in [:n] do
    let b ← rd8 (srcPa + i.toUInt64)
    if b == 0 then break
    actual := i + 1
  let mut chars : List Char := []
  for i in [:actual] do
    let b ← rd8 (srcPa + (actual - 1 - i).toUInt64)
    let c := if b >= 0x20 && b <= 0x7E then Char.ofNat b.toNat else ' '
    chars := c :: chars
  return String.ofList chars

def readLenAscii (srcPa len maxLen : UInt64) : BaseIO String := do
  let n := if len > maxLen then maxLen.toNat else len.toNat
  let mut chars : List Char := []
  for i in [:n] do
    let b ← rd8 (srcPa + (n - 1 - i).toUInt64)
    let c := if b >= 0x20 && b <= 0x7E then Char.ofNat b.toNat else ' '
    chars := c :: chars
  return String.ofList chars

def copyMem (dstPa srcPa len : UInt64) : BaseIO Unit := do
  for i in [:len.toNat] do
    let b ← rd8 (srcPa + i.toUInt64)
    wr8 (dstPa + i.toUInt64) b

def zeroize (pa len : UInt64) : BaseIO Unit := do
  for i in [:len.toNat] do
    wr8 (pa + i.toUInt64) 0

def pushByteBuf (bufPa lenPa maxCap : UInt64) (ch : UInt8) : BaseIO Unit := do
  let cur ← rd8 lenPa
  if cur.toUInt64 < maxCap then
    wr8 (bufPa + cur.toUInt64) ch
    wr8 (bufPa + cur.toUInt64 + 1) 0
    wr8 lenPa (cur + 1)

def popByteBuf (bufPa lenPa : UInt64) : BaseIO Unit := do
  let cur ← rd8 lenPa
  if cur > 0 then
    let nxt := cur - 1
    wr8 (bufPa + nxt.toUInt64) 0
    wr8 lenPa nxt

def clearByteBuf (bufPa lenPa cap : UInt64) : BaseIO Unit := do
  wr8 lenPa 0
  zeroize bufPa cap

/-! ## Formatting Helpers (Zero-C, Zero-FP) -/

def truncAscii (s : String) (maxChars : Nat) : String := Id.run do
  let bs := s.toUTF8
  if bs.size <= maxChars then return s
  let take := if maxChars > 2 then maxChars - 2 else maxChars
  let mut chars : List Char := []
  if maxChars > 2 then
    chars := ['.', '.']
  for i in [:take] do
    let b := bs.get! (take - 1 - i)
    let c := if b >= 0x20 && b <= 0x7E then Char.ofNat b.toNat else ' '
    chars := c :: chars
  return String.ofList chars

def repeatChar (ch : Char) (n : Nat) : String := Id.run do
  let mut chars : List Char := []
  for _ in [:n] do
    chars := ch :: chars
  return String.ofList chars

def fmtU2 (v : Nat) : String :=
  let c := if v > 99 then 99 else v
  String.ofList [Char.ofNat (48 + c / 10), Char.ofNat (48 + c % 10)]

def fmtIpv4 (ipBe : UInt32) : String :=
  let a := ((ipBe >>> 24) &&& 0xFF).toNat
  let b := ((ipBe >>> 16) &&& 0xFF).toNat
  let c := ((ipBe >>> 8) &&& 0xFF).toNat
  let d := (ipBe &&& 0xFF).toNat
  Nat.repr a ++ "." ++ Nat.repr b ++ "." ++ Nat.repr c ++ "." ++ Nat.repr d

def fmtDialBcd (bcd : UInt64) (len : Nat) : String := Id.run do
  let n := if len > 15 then 15 else len
  if n == 0 then return "-"
  let mut chars : List Char := []
  for i in [:n] do
    let nib := ((bcd >>> (i.toUInt64 * 4)) &&& 0xF).toNat
    let ch :=
      if nib <= 9 then Char.ofNat (48 + nib)
      else if nib == 10 then '*'
      else if nib == 11 then '#'
      else '?'
    chars := ch :: chars
  return String.ofList chars

def fmtMmss (sec : Nat) : String :=
  let s := if sec > 5999 then 5999 else sec
  fmtU2 (s / 60) ++ ":" ++ fmtU2 (s % 60)

def fmtS2mpu (code : UInt64) : String :=
  if code == 1 then "CAGED 2MB"
  else if code == 2 then "OPEN"
  else "DENY"

def fmtNetSummary (cellUp wifiReady : Bool) (pingRtt httpStatus : UInt64) : String :=
  if httpStatus == 200 && cellUp then "HTTP 200 | LTE " ++ Nat.repr pingRtt.toNat ++ "ms"
  else if httpStatus == 200 then "HTTP 200"
  else if cellUp && pingRtt > 0 then "LTE Up | " ++ Nat.repr pingRtt.toNat ++ "ms"
  else if cellUp then "LTE Up"
  else if wifiReady then "Wi-Fi Ready"
  else "Idle"

/-! ## CapBroker SPSC JSON Ring Client (`HVC 0x0200`) -/

def capReqRingOff  : UInt64 := SiloPlatform.CapRing.capReqRingOff
def capRespRingOff : UInt64 := SiloPlatform.CapRing.capRespRingOff
def capRingMagic   : UInt32 := SiloPlatform.CapRing.ringMagic
def capRingSlots   : UInt64 := SiloPlatform.CapRing.ringSlots.toUInt64
def capSlotBytes   : UInt64 := SiloPlatform.CapRing.slotBytes.toUInt64
def capSlotMax     : UInt64 := SiloPlatform.CapRing.slotMaxPayload.toUInt64

def strContains (hay needle : String) : Bool := Id.run do
  let hb := hay.toUTF8
  let nb := needle.toUTF8
  if nb.size == 0 then return true
  if nb.size > hb.size then return false
  let lim := hb.size - nb.size + 1
  for i in [:lim] do
    let mut ok := true
    for j in [:nb.size] do
      if hb.get! (i + j) != nb.get! j then
        ok := false
        break
    if ok then return true
  return false

private def bytesToAsciiString (bs : @& ByteArray) : String := Id.run do
  let n := bs.size
  let mut chars : List Char := []
  for i in [:n] do
    let b := bs.get! (n - 1 - i)
    chars := Char.ofNat b.toNat :: chars
  return String.ofList chars

def capCall (sharedBase id : UInt64) (name argsJson : String) : BaseIO (Option String) := do
  let reqJson := "{\"id\":" ++ Nat.repr id.toNat ++ ",\"name\":\"" ++ name ++ "\",\"args\":" ++ argsJson ++ "}"
  match ← SiloPlatform.CapRing.callRpcBytes sharedBase id reqJson.toUTF8 2047 dcacheCivac (callHvc 0x0200 0 0 0) with
  | some respBytes => return some (bytesToAsciiString respBytes)
  | none           => return none

def capExpectContains (sharedBase id : UInt64) (name argsJson needle : String) : BaseIO Bool := do
  match ← capCall sharedBase id name argsJson with
  | some s => return strContains s needle
  | none   => return false

end Hal
end SiloEl1
