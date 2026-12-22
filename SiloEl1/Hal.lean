/-! Pure Lean 4 EL1 Guest HAL, HVC/SMC ABI, CapBroker SPSC JSON Ring Client,
    SHM String/Format Helpers & Shared Boot Self-Test Suite. -/

namespace SiloEl1

namespace Hal

@[extern "el1_hal_rd8"]  opaque rd8  (pa : UInt64) : BaseIO UInt8
@[extern "el1_hal_rd16"] opaque rd16 (pa : UInt64) : BaseIO UInt16
@[extern "el1_hal_rd32"] opaque rd32 (pa : UInt64) : BaseIO UInt32
@[extern "el1_hal_rd64"] opaque rd64 (pa : UInt64) : BaseIO UInt64

@[extern "el1_hal_wr8"]  opaque wr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "el1_hal_wr16"] opaque wr16 (pa : UInt64) (v : UInt16) : BaseIO Unit
@[extern "el1_hal_wr32"] opaque wr32 (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "el1_hal_wr64"] opaque wr64 (pa : UInt64) (v : UInt64) : BaseIO Unit

@[extern "el1_hal_dmb"]            opaque dmb          : BaseIO Unit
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

def capReqRingOff  : UInt64 := 0x00070000
def capRespRingOff : UInt64 := 0x000A0000
def capRingMagic   : UInt32 := 0x4A534E31 -- "JSN1"
def capRingSlots   : UInt64 := 8
def capSlotBytes   : UInt64 := 16384
def capSlotMax     : UInt64 := capSlotBytes - 64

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

private def writeAsciiBytes (dstPa : UInt64) (s : String) : BaseIO UInt64 := do
  let bs := s.toUTF8
  let n := bs.size
  for i in [:n] do
    wr8 (dstPa + i.toUInt64) (bs.get! i)
  return n.toUInt64

private def readAsciiString (srcPa len : UInt64) : BaseIO String := do
  let n := len.toNat
  let mut chars : List Char := []
  for i in [:n] do
    let b ← rd8 (srcPa + (n - 1 - i).toUInt64)
    chars := Char.ofNat b.toNat :: chars
  return String.ofList chars

def capCall (sharedBase id : UInt64) (name argsJson : String) : BaseIO (Option String) := do
  let reqBase := sharedBase + capReqRingOff
  let respBase := sharedBase + capRespRingOff
  dcacheCivac reqBase 192
  dcacheCivac respBase 192
  if (← rd32 (reqBase + 128)) != capRingMagic || (← rd32 (respBase + 128)) != capRingMagic then
    return none

  let reqJson := "{\"id\":" ++ Nat.repr id.toNat ++ ",\"name\":\"" ++ name ++ "\",\"args\":" ++ argsJson ++ "}"
  let h ← rd32 reqBase
  dmb
  let t ← rd32 (reqBase + 64)
  if (h - t) >= capRingSlots.toUInt32 then
    return none

  let slotIdx := (h.toUInt64) % capRingSlots
  let slotPa := reqBase + 4096 + slotIdx * capSlotBytes
  let plen ← writeAsciiBytes (slotPa + 64) reqJson
  wr32 slotPa plen.toUInt32
  wr32 (slotPa + 4) 0
  wr64 (slotPa + 8) id
  dmb
  wr32 reqBase (h + 1)
  dmb
  dcacheCivac slotPa (64 + plen)
  dcacheCivac reqBase 192

  let hvcOk ← callHvc 0x0200 0 0 0
  if hvcOk == 0 then return none

  dcacheCivac respBase 192
  let mut result : Option String := none
  for _ in [:8] do
    let rt ← rd32 (respBase + 64)
    dmb
    let rh ← rd32 respBase
    if rt == rh then break
    let rIdx := rt.toUInt64 % capRingSlots
    let rSlot := respBase + 4096 + rIdx * capSlotBytes
    dcacheCivac rSlot capSlotBytes
    let rLen := (← rd32 rSlot).toUInt64
    let rId ← rd64 (rSlot + 8)
    let clamped := if rLen > 2047 then 2047 else rLen
    let s ← readAsciiString (rSlot + 64) clamped
    dmb
    wr32 (respBase + 64) (rt + 1)
    dmb
    dcacheCivac respBase 192
    if rId == id then
      result := some s
      break
  return result

def capExpectContains (sharedBase id : UInt64) (name argsJson needle : String) : BaseIO Bool := do
  match ← capCall sharedBase id name argsJson with
  | some s => return strContains s needle
  | none   => return false

end Hal
end SiloEl1
