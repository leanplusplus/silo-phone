import Init.System.Volatile
import Init.Data.MutByteSlice

/-! # SiloPlatform.CapRing — Shared Zero-Copy `"JSN1"` Stage-2 CapBroker SPSC Ring Codec

Unifies the Stage-2 shared-memory CapBroker JSON SPSC ring layout (`cap_req_ring` @ `0x00070000`,
`cap_resp_ring` @ `0x000A0000`, `"JSN1"` magic `0x4A534E31`, `8 x 16 KiB` slots) across EL2
(`SiloEl2.CapBroker`) and all EL1 unikernels/guests (`SiloEl1.Hal`, `Common.ServiceAbi`,
`WinnowHvc`) over `Init.Data.MutByteSlice` and `Init.System.Volatile`.
-/

namespace SiloPlatform.CapRing

def capReqRingOff  : UInt64 := 0x00070000
def capRespRingOff : UInt64 := 0x000A0000

def ringMagic       : UInt32 := 0x4A534E31 -- "JSN1" LE
def ringSlots       : UInt32 := 8
def hdrBytes        : UInt64 := 4096
def hdrViewBytes    : UInt32 := 256
def slotBytes       : UInt32 := 16384
def slotHeaderBytes : UInt32 := 64
def slotMaxPayload  : UInt32 := 16320 -- slotBytes - slotHeaderBytes
def ringTotalBytes  : UInt64 := 0x00021000 -- 4096 + 8 * 16384

def ringHeadOff  : UInt32 := 0x00
def ringTailOff  : UInt32 := 0x40
def ringMagicOff : UInt32 := 0x80
def ringDropsOff : UInt32 := 0x84

def slotLenOff     : UInt32 := 0
def slotFlagsOff   : UInt32 := 4
def slotCapIdOff   : UInt32 := 8
def slotPayloadOff : UInt32 := 64

/-- Pure-scalar 16-byte `"JSN1"` slot metadata header (auto-unboxed by `compiler.unboxScalars`). -/
structure SlotHeader where
  capId : UInt64 := 0
  len   : UInt32 := 0
  flags : UInt32 := 0
  deriving DecidableEq, Inhabited

@[inline] def ringUsed (head tail : UInt32) : UInt32 :=
  head - tail

@[inline] def slotPa (ringPa : UInt64) (idx : UInt32) : UInt64 :=
  ringPa + hdrBytes + (idx % ringSlots).toUInt64 * slotBytes.toUInt64

@[inline] def hdrSlice (ringPa : UInt64) : MutByteSlice :=
  MutByteSlice.fromRawAddr ringPa hdrViewBytes

@[inline] def slotSlice (ringPa : UInt64) (idx : UInt32) : MutByteSlice :=
  MutByteSlice.fromRawAddr (slotPa ringPa idx) slotBytes

/-- Initializes the `"JSN1"` SPSC ring header fields at `ringPa` (caller zeroes `hdrBytes` if needed). -/
def initHeader (ringPa : UInt64)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) : BaseIO Unit := do
  if ringPa == 0 then return ()
  let hdr := hdrSlice ringPa
  hdr.setU32LE ringHeadOff 0
  hdr.setU32LE ringTailOff 0
  hdr.setU32LE ringMagicOff ringMagic
  hdr.setU32LE ringDropsOff 0
  Volatile.fence
  dcacheSync ringPa hdrBytes

/-- Reads `[srcOff .. srcOff + len)` from `src : MutByteSlice` into a `ByteArray`. -/
def readSliceBytes (src : MutByteSlice) (srcOff len : UInt32) : BaseIO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity len.toNat
  let mut i : UInt32 := 0
  while i < len do
    let b ← src.getU8 (srcOff + i)
    out := out.push b
    i := i + 1
  return out

/-- Writes `payload` into `dst : MutByteSlice` starting at byte offset `dstOff`. -/
def writeSliceBytes (dst : MutByteSlice) (dstOff : UInt32) (payload : @& ByteArray) : BaseIO UInt32 := do
  let n : UInt32 := payload.size.toUInt32
  let mut i : UInt32 := 0
  while i < n do
    dst.setU8 (dstOff + i) (payload.get! i.toNat)
    i := i + 1
  return n

/-- Checks whether `ringPa` currently holds a valid `"JSN1"` ring magic word. -/
def hasValidMagic (ringPa : UInt64)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) : BaseIO Bool := do
  if ringPa == 0 then return false
  dcacheSync ringPa 256
  let hdr := hdrSlice ringPa
  return (← hdr.getU32LE ringMagicOff) == ringMagic

/-- Pushes one `"JSN1"` slot `(capId, flags, payload)` into the SPSC ring at `ringPa`. -/
def pushBytes (ringPa : UInt64) (capId : UInt64) (flags : UInt32) (payload : @& ByteArray)
    (recordDrop : Bool := true)
    (dcacheCleanSlot : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ())
    (dcacheSyncHdr : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) : BaseIO Bool := do
  if ringPa == 0 || payload.size == 0 || payload.size > slotMaxPayload.toNat then
    return false
  dcacheSyncHdr ringPa 256
  let hdr := hdrSlice ringPa
  if (← hdr.getU32LE ringMagicOff) != ringMagic then
    return false
  let h ← hdr.getU32LE ringHeadOff
  Volatile.fence
  let t ← hdr.getU32LE ringTailOff
  if ringUsed h t >= ringSlots then
    if recordDrop then
      let drops ← hdr.getU32LE ringDropsOff
      hdr.setU32LE ringDropsOff (drops + 1)
      Volatile.fence
      dcacheSyncHdr (ringPa + ringDropsOff.toUInt64) 64
    return false
  let sPa := slotPa ringPa h
  let slot := MutByteSlice.fromRawAddr sPa slotBytes
  let plen ← writeSliceBytes slot slotPayloadOff payload
  slot.setU32LE slotLenOff plen
  slot.setU32LE slotFlagsOff flags
  slot.setU32LE slotCapIdOff capId.toUInt32
  slot.setU32LE (slotCapIdOff + 4) (capId >>> 32).toUInt32
  Volatile.fence
  dcacheCleanSlot sPa (slotPayloadOff.toUInt64 + plen.toUInt64)
  Volatile.fence
  hdr.setU32LE ringHeadOff (h + 1)
  Volatile.fence
  dcacheSyncHdr ringPa 192
  return true

/-- Pops the next raw slot from the `"JSN1"` SPSC ring at `ringPa`.
    Returns `none` only when the ring is empty or invalid; an empty-payload slot (`len == 0`)
    advances `tail` and returns `some ({ capId, len := 0, flags }, empty)`. -/
def popSlot (ringPa : UInt64) (maxLen : UInt32 := slotMaxPayload)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) :
    BaseIO (Option (SlotHeader × ByteArray)) := do
  if ringPa == 0 then return none
  dcacheSync ringPa 256
  let hdr := hdrSlice ringPa
  if (← hdr.getU32LE ringMagicOff) != ringMagic then return none
  let t ← hdr.getU32LE ringTailOff
  Volatile.fence
  let h ← hdr.getU32LE ringHeadOff
  let used := ringUsed h t
  if used == 0 || used > ringSlots then return none
  let sPa := slotPa ringPa t
  dcacheSync sPa 64
  let slot := MutByteSlice.fromRawAddr sPa slotBytes
  let rawLen ← slot.getU32LE slotLenOff
  let flags ← slot.getU32LE slotFlagsOff
  let idLo ← slot.getU32LE slotCapIdOff
  let idHi ← slot.getU32LE (slotCapIdOff + 4)
  let capId : UInt64 := idLo.toUInt64 ||| (idHi.toUInt64 <<< 32)
  let cap := if maxLen < slotMaxPayload then maxLen else slotMaxPayload
  let len := if rawLen > cap then cap else rawLen
  let payload ←
    if len == 0 then
      pure (ByteArray.emptyWithCapacity 0)
    else do
      dcacheSync (sPa + slotPayloadOff.toUInt64) len.toUInt64
      readSliceBytes slot slotPayloadOff len
  Volatile.fence
  hdr.setU32LE ringTailOff (t + 1)
  Volatile.fence
  dcacheSync ringPa 192
  return some ({ capId, len, flags }, payload)

/-- Pops one non-empty `"JSN1"` slot `(capId, flags, payload)` from `ringPa`
    (discarding any zero-length slot after advancing `tail`). -/
def popBytes (ringPa : UInt64) (maxLen : UInt32 := slotMaxPayload)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ()) :
    BaseIO (Option (UInt64 × UInt32 × ByteArray)) := do
  match ← popSlot ringPa maxLen dcacheSync with
  | none => return none
  | some (shdr, payload) =>
    if shdr.len == 0 then return none
    return some (shdr.capId, shdr.flags, payload)

/-- Synchronous EL1 CapBroker RPC helper: validates both `"JSN1"` rings, pushes `reqBytes` with
    request `id`, executes `kickHvc` (`HVC 0x0200`), and drains up to `8` response slots for `id`. -/
def callRpcBytes (sharedBase id : UInt64) (reqBytes : @& ByteArray)
    (maxRespLen : UInt32 := slotMaxPayload)
    (dcacheSync : UInt64 → UInt64 → BaseIO Unit := fun _ _ => pure ())
    (kickHvc : BaseIO UInt64) : BaseIO (Option ByteArray) := do
  if sharedBase == 0 then return none
  let reqBase := sharedBase + capReqRingOff
  let respBase := sharedBase + capRespRingOff
  if !(← hasValidMagic reqBase dcacheSync) || !(← hasValidMagic respBase dcacheSync) then
    return none
  let pushed ← pushBytes reqBase id 0 reqBytes (recordDrop := false) dcacheSync dcacheSync
  if !pushed then return none
  if (← kickHvc) == 0 then return none
  let mut tries : UInt32 := 0
  while tries < ringSlots do
    match ← popSlot respBase maxRespLen dcacheSync with
    | none => break
    | some (shdr, payload) =>
      if shdr.capId == id then
        return some payload
    tries := tries + 1
  return none

end SiloPlatform.CapRing
