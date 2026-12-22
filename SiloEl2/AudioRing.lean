import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Audio

/-! # SiloEl2.AudioRing — Lock-Free Stage-2 SPSC PCM Ring & Stream Handle Manager

Matches `framework/native/unikernel/ln_cap_abi.h` (`sharedBase` 2 MiB Stage-2 region):
  - `0x00060000` (`8 KiB`): Uplink SPSC PCM ring (`EL2 -> EL1`, `16` slots × `320 B`)
  - `0x00062000` (`8 KiB`): Downlink SPSC PCM ring (`EL1 -> EL2`, `16` slots × `320 B`)
  - `0x00064000` (`4 KiB`): Audio stream control & telemetry block (`ACTL`)

Features:
  - 64-byte cache-line-aligned `head` (`+0x00`) and `tail` (`+0x40`) indices with ARM64 `dmb ish`
    acquire/release ordering and `dc civac` / `dc cvac` maintenance
  - Wrap-around-safe 32-bit unsigned ring arithmetic (`ringUsed`, `ringFree`, `ringSlotIndex`)
    with kernel-checked `decide` and universal bounds proofs
  - Stream handle lifecycle (`openStream`, `setRoute`, `setGain`, `closeStream`) enforcing
    CS35L41 (`<= 0 dB`, `HPF_EN=1`) & TAS2572 (`<= tas25xxDigVolMax`) PA safety clamps
  - Callback hooks (`AudioHwHooks`) for `pumpUplink` / `pumpDownlink` ready for Wave 2 wiring
    into `Aoc.lean` and `Audio.lean` (zero edits to `Aoc.lean`/`Audio.lean` here!)
-/

namespace SiloEl2

namespace AudioRing

/-! ## 1. Stage-2 Shared-Memory ABI Constants (`ln_cap_abi.h`) -/

def audioUlRingOff      : UInt64 := 0x00060000
def audioDlRingOff      : UInt64 := 0x00062000
def audioCtrlOff        : UInt64 := 0x00064000
def audioRingRegionSize : UInt64 := 0x00002000 -- 8 KiB
def audioCtrlRegionSize : UInt64 := 0x00001000 -- 4 KiB

def audioRingMagic      : UInt32 := 0x41554431 -- "AUD1"
def audioCtrlMagic      : UInt32 := 0x4143544C -- "ACTL"

def audioRingSlots      : UInt32 := 16
def audioSlotBytes      : UInt32 := 320        -- 160 × Int16 LE PCM samples @ 8 kHz (20 ms)
def audioFrameSamples   : UInt32 := 160

-- 64B cache-line-aligned SPSC ring header offsets
def audioHeadOff        : UInt64 := 0x00       -- cache line 0 (64 B)
def audioTailOff        : UInt64 := 0x40       -- cache line 1 (64 B)
def audioMetaOff        : UInt64 := 0x80       -- cache line 2: magic, slots, slot_bytes, drops
def audioDataOff        : UInt64 := 0xC0       -- 16 * 320 = 5120 B (0x1400 B), ends at 0x14C0

-- Control block offsets at `sharedBase + audioCtrlOff`
def ctrlOffMagic        : UInt64 := 0x00
def ctrlOffState        : UInt64 := 0x04
def ctrlOffHandle       : UInt64 := 0x08
def ctrlOffDirection    : UInt64 := 0x0C
def ctrlOffSampleRate   : UInt64 := 0x10
def ctrlOffChannels     : UInt64 := 0x14
def ctrlOffFrameSamples : UInt64 := 0x18
def ctrlOffRoute        : UInt64 := 0x1C
def ctrlOffGainQ8       : UInt64 := 0x20
def ctrlOffUlFrames     : UInt64 := 0x24
def ctrlOffDlFrames     : UInt64 := 0x28
def ctrlOffRsvd         : UInt64 := 0x2C

/-- Freestanding two's-complement signed 32-bit integer (zero `Int`/`Int32` runtime symbols). -/
structure S32 where
  raw : UInt32
  deriving Repr, Inhabited

instance : BEq S32 where
  beq a b := a.raw == b.raw

@[inline] def S32.ofPos (v : UInt32) : S32 := ⟨v⟩
@[inline] def S32.ofNeg (mag : UInt32) : S32 := ⟨(0 : UInt32) - mag⟩
@[inline] def S32.isNeg (x : S32) : Bool := (x.raw &&& 0x80000000) != 0
@[inline] def S32.le (a b : S32) : Bool := (a.raw ^^^ 0x80000000) <= (b.raw ^^^ 0x80000000)
@[inline] def S32.lt (a b : S32) : Bool := (a.raw ^^^ 0x80000000) < (b.raw ^^^ 0x80000000)
@[inline] def S32.absU32 (x : S32) : UInt32 := if x.isNeg then (0 : UInt32) - x.raw else x.raw

-- PA Gain / Volume Safety Bounds (milli-dB: [-102125, 0], strictly <= 0 dB!)
def minGainMb           : S32 := S32.ofNeg 102125
def maxSafeGainMb       : S32 := S32.ofPos 0

/-! ## 2. Pure Ring Index Arithmetic, Bounds Validation & PA Safety Clamps -/

@[inline] def ringUsed (head tail : UInt32) : UInt32 :=
  head - tail

@[inline] def ringFree (head tail slots : UInt32) : UInt32 :=
  let u := ringUsed head tail
  if u >= slots then 0 else slots - u

@[inline] def ringCanPush (head tail slots : UInt32) : Bool :=
  slots > 0 && ringUsed head tail < slots

@[inline] def ringCanPop (head tail slots : UInt32) : Bool :=
  slots > 0 && head != tail && ringUsed head tail <= slots

@[inline] def ringSlotIndex (idx slots : UInt32) : UInt32 :=
  if slots == 0 then 0 else idx % slots

@[inline] def ringSlotOffset (idx slots slotBytes : UInt32) : UInt64 :=
  audioDataOff + (ringSlotIndex idx slots).toUInt64 * slotBytes.toUInt64

@[inline] def isValidRingSlotOffset (off : UInt64) : Bool :=
  off >= audioDataOff && off + audioSlotBytes.toUInt64 <= audioRingRegionSize

@[inline] def clampGainMb (gainMb : S32) : S32 :=
  if S32.lt gainMb minGainMb then minGainMb
  else if S32.lt maxSafeGainMb gainMb then maxSafeGainMb
  else gainMb

/-- Converts milli-dB gain (clamped to `[-102125, 0]`) into a verified safe CS35L41
    `AMP_DIG_VOL_CTRL` (`0x6000`) register value (`HPF_EN=1`, `<= 0 dB`). -/
def gainMbToCs35VolCode (gainMb : S32) : UInt64 :=
  let g := clampGainMb gainMb
  if S32.le g minGainMb then
    Audio.cs35AmpDigVolMute
  else if S32.le maxSafeGainMb g then
    Audio.cs35AmpDigVol0dB
  else
    let negMb := (S32.absU32 g).toUInt64
    let steps := negMb / 125
    let clampedSteps := if steps == 0 then 1 else if steps > 817 then 817 else steps
    let pcm := (2048 - clampedSteps) &&& 0x7FF
    (0x00008000 : UInt64) ||| (pcm <<< 3)

/-- Converts milli-dB gain (clamped to `[-102125, 0]`) into a verified safe `TAS2572`
    32-bit DSP volume word (`<= tas25xxDigVolMax`). -/
def gainMbToTas25xxDigVol (gainMb : S32) : UInt64 :=
  let g := clampGainMb gainMb
  if S32.le g minGainMb then Audio.tas25xxDigVolMute
  else if S32.le g (S32.ofNeg 24000) then 0x00800000
  else if S32.le g (S32.ofNeg 12000) then Audio.tas25xxDigVolCall
  else if S32.le g (S32.ofNeg 6000)  then 0x04000000
  else Audio.tas25xxDigVolMax

/-- Encodes clamped milli-dB gain as signed Q8 dB (`UInt32` two's complement). -/
def gainMbToQ8 (gainMb : S32) : UInt32 :=
  let g := clampGainMb gainMb
  if !g.isNeg then
    ((g.raw.toUInt64 * 256) / 1000).toUInt32
  else
    let mag := ((S32.absU32 g).toUInt64 * 256) / 1000
    (0 : UInt32) - mag.toUInt32

/-! ### Kernel-Checked Wrap-Around, Bounds & PA Clamp Proofs -/

theorem audio_ring_wrap_and_bounds_verified :
    -- Region & cache-line geometry
    audioDataOff + audioRingSlots.toUInt64 * audioSlotBytes.toUInt64 <= audioRingRegionSize ∧
    audioHeadOff + 64 <= audioTailOff ∧
    audioTailOff + 64 <= audioMetaOff ∧
    audioMetaOff + 64 <= audioDataOff ∧
    -- Wrap-around across UInt32.max (0xFFFFFFFF -> 0)
    ringUsed 0x00000002 0xFFFFFFFC = 6 ∧
    ringFree 0x00000002 0xFFFFFFFC 16 = 10 ∧
    ringCanPush 0x00000002 0xFFFFFFFC 16 = true ∧
    ringCanPop 0x00000002 0xFFFFFFFC 16 = true ∧
    ringSlotIndex 0xFFFFFFFF 16 = 15 ∧
    ringSlotIndex 0x00000000 16 = 0 ∧
    -- Full / empty / corrupted-index guards
    ringUsed 0x00000010 0x00000000 = 16 ∧
    ringCanPush 0x00000010 0x00000000 16 = false ∧
    ringCanPop 0x00000005 0x00000005 16 = false ∧
    ringCanPop 0x00000020 0x00000000 16 = false ∧
    -- Exact slot offsets stay strictly inside 8 KiB ring region
    ringSlotOffset 0 16 320 = 0xC0 ∧
    ringSlotOffset 15 16 320 = 0x1380 ∧
    isValidRingSlotOffset (ringSlotOffset 0 16 320) = true ∧
    isValidRingSlotOffset (ringSlotOffset 15 16 320) = true ∧
    isValidRingSlotOffset 0x1F00 = false := by
  decide

theorem audio_ring_slot_index_lt (idx : UInt32) :
    ringSlotIndex idx 16 < 16 := by
  unfold ringSlotIndex
  simp
  exact Nat.mod_lt idx.toNat (by decide)

theorem audio_ring_slot_offset_in_bounds (idx : UInt32) :
    isValidRingSlotOffset (ringSlotOffset idx 16 320) = true := by
  have hlt : ringSlotIndex idx 16 < 16 := audio_ring_slot_index_lt idx
  have check16 : ∀ k : Fin 16,
      isValidRingSlotOffset (audioDataOff + (UInt32.ofNat k.val).toUInt64 * audioSlotBytes.toUInt64) = true := by
    decide
  have hfin := check16 ⟨(ringSlotIndex idx 16).toNat, hlt⟩
  have hcast : UInt32.ofNat (ringSlotIndex idx 16).toNat = ringSlotIndex idx 16 :=
    UInt32.ofNat_toNat
  unfold ringSlotOffset
  change isValidRingSlotOffset (audioDataOff + (ringSlotIndex idx 16).toUInt64 * audioSlotBytes.toUInt64) = true
  rw [← hcast]
  exact hfin

theorem audio_pa_gain_clamps_verified :
    Audio.isSafeCs35VolCode (gainMbToCs35VolCode (S32.ofPos 0)) = true ∧
    Audio.isSafeCs35VolCode (gainMbToCs35VolCode (S32.ofNeg 6000)) = true ∧
    Audio.isSafeCs35VolCode (gainMbToCs35VolCode (S32.ofNeg 12000)) = true ∧
    Audio.isSafeCs35VolCode (gainMbToCs35VolCode (S32.ofNeg 24000)) = true ∧
    Audio.isSafeCs35VolCode (gainMbToCs35VolCode (S32.ofNeg 102125)) = true ∧
    Audio.isSafeCs35VolCode (gainMbToCs35VolCode (S32.ofPos 6000)) = true ∧
    gainMbToCs35VolCode (S32.ofPos 6000) = Audio.cs35AmpDigVol0dB ∧
    gainMbToCs35VolCode (S32.ofNeg 12000) = Audio.cs35AmpDigVolNeg12dB ∧
    Audio.isSafeTas25xxGain 0x12 (gainMbToTas25xxDigVol (S32.ofPos 6000)) = true ∧
    Audio.isSafeTas25xxGain 0x12 (gainMbToTas25xxDigVol (S32.ofNeg 12000)) = true ∧
    Audio.isSafeTas25xxGain 0x12 (gainMbToTas25xxDigVol (S32.ofNeg 102125)) = true := by
  decide

/-! ## 3. Stream Handle, Route, Error & Wave-2 Hardware Callback Types -/

inductive AudioDirection where
  | playback | capture | duplex
  deriving Repr, Inhabited

def AudioDirection.toUInt32 : AudioDirection → UInt32
  | .playback => 0
  | .capture  => 1
  | .duplex   => 2

instance : BEq AudioDirection where
  beq a b := a.toUInt32 == b.toUInt32

inductive AudioRoute where
  | earpiece | speaker | headset | bluetooth
  deriving Repr, Inhabited

def AudioRoute.toUInt32 : AudioRoute → UInt32
  | .earpiece  => 0
  | .speaker   => 1
  | .headset   => 2
  | .bluetooth => 3

instance : BEq AudioRoute where
  beq a b := a.toUInt32 == b.toUInt32

structure AudioHandle where
  handle    : UInt32
  ringOff   : UInt64
  slotBytes : UInt32
  slots     : UInt32
  deriving Repr, BEq, Inhabited

inductive AudioErrorKind where
  | invalidArg | busy | closed | unsupported | safetyClamp | hwFailed
  deriving Repr, Inhabited

def AudioErrorKind.toUInt32 : AudioErrorKind → UInt32
  | .invalidArg  => 0
  | .busy        => 1
  | .closed      => 2
  | .unsupported => 3
  | .safetyClamp => 4
  | .hwFailed    => 5

instance : BEq AudioErrorKind where
  beq a b := a.toUInt32 == b.toUInt32

structure AudioError where
  kind : AudioErrorKind
  msg  : String
  deriving Repr, BEq, Inhabited

/-- Wave-2 integration callbacks (`silo-broker` populates with `Aoc` + `Audio` calls).
    Defaults are safe no-ops for QEMU / unit tests. -/
structure AudioHwHooks where
  onPrepare       : AudioDirection → UInt32 → BaseIO Bool := fun _ _ => pure true
  onTeardown      : BaseIO Unit := pure ()
  onSetRoute      : AudioRoute → BaseIO Bool := fun _ => pure true
  onSetGain       : UInt64 → UInt64 → BaseIO Bool := fun _ _ => pure true
  onReadUplink    : UInt64 → UInt32 → BaseIO UInt32 := fun _ _ => pure 0
  onWriteDownlink : UInt64 → UInt32 → BaseIO Bool := fun _ _ => pure true

private structure AudioStreamState where
  isOpen       : Bool := false
  handle       : UInt32 := 0
  nextHandle   : UInt32 := 1
  direction    : AudioDirection := .duplex
  sampleRate   : UInt32 := 8000
  channels     : UInt32 := 1
  frameSamples : UInt32 := 160
  route        : AudioRoute := .earpiece
  gainMb       : S32 := S32.ofNeg 12000
  ulFrames     : UInt32 := 0
  dlFrames     : UInt32 := 0
  deriving Inhabited

initialize audioStreamRef : IO.Ref AudioStreamState ← IO.mkRef {}

def isStreamOpen : BaseIO Bool := do
  return (← audioStreamRef.get).isOpen

/-! ## 4. Lock-Free SPSC PCM Ring Primitives (`dmb ish` + D-Cache Clean/Invalidate) -/

private def initOneRing (ringPa : UInt64) : BaseIO Unit := do
  Hal.memzero ringPa audioRingRegionSize
  Hal.wr32 (ringPa + audioHeadOff) 0
  Hal.wr32 (ringPa + audioTailOff) 0
  Hal.wr32 (ringPa + audioMetaOff + 0) audioRingMagic
  Hal.wr32 (ringPa + audioMetaOff + 4) audioRingSlots
  Hal.wr32 (ringPa + audioMetaOff + 8) audioSlotBytes
  Hal.wr32 (ringPa + audioMetaOff + 12) 0
  Hal.dmb
  Hal.dcacheCivac ringPa audioRingRegionSize

/-- Initializes both UL (`0x60000`) and DL (`0x62000`) SPSC PCM rings and the control block (`0x64000`). -/
def initRings (sharedBase : UInt64) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  initOneRing (sharedBase + audioUlRingOff)
  initOneRing (sharedBase + audioDlRingOff)
  Hal.memzero (sharedBase + audioCtrlOff) audioCtrlRegionSize
  Hal.wr32 (sharedBase + audioCtrlOff + ctrlOffMagic) audioCtrlMagic
  Hal.dmb
  Hal.dcacheCivac (sharedBase + audioCtrlOff) 128

private def writeSlotFromPa (slotPa srcPa lenBytes : UInt64) : BaseIO Unit := do
  let n := if lenBytes <= audioSlotBytes.toUInt64 then lenBytes else audioSlotBytes.toUInt64
  if (srcPa &&& 7) == 0 && (slotPa &&& 7) == 0 && n == 320 then
    for i in [:40] do
      let off := i.toUInt64 * 8
      Hal.wr64 (slotPa + off) (← Hal.rd64 (srcPa + off))
  else
    Hal.memmove slotPa srcPa n
    if n < 320 then
      Hal.memzero (slotPa + n) (320 - n)

private def readSlotToPa (slotPa dstPa : UInt64) : BaseIO Unit := do
  if (dstPa &&& 7) == 0 && (slotPa &&& 7) == 0 then
    for i in [:40] do
      let off := i.toUInt64 * 8
      Hal.wr64 (dstPa + off) (← Hal.rd64 (slotPa + off))
  else
    Hal.memmove dstPa slotPa 320

/-- Producer push of one 320-byte PCM slot from physical address `srcPa` into `ringPa`. -/
def pushSlotFromPa (ringPa srcPa lenBytes : UInt64) : BaseIO Bool := do
  if ringPa == 0 || srcPa == 0 || lenBytes == 0 || lenBytes > audioSlotBytes.toUInt64 then
    return false
  Hal.dcacheCivac (ringPa + audioTailOff) 64
  let h ← Hal.rd32 (ringPa + audioHeadOff)
  Hal.dmb
  let t ← Hal.rd32 (ringPa + audioTailOff)
  if !ringCanPush h t audioRingSlots then
    let drops ← Hal.rd32 (ringPa + audioMetaOff + 12)
    Hal.wr32 (ringPa + audioMetaOff + 12) (drops + 1)
    Hal.dmb
    Hal.dcacheCivac (ringPa + audioMetaOff) 64
    return false
  let slotOff := ringSlotOffset h audioRingSlots audioSlotBytes
  if !isValidRingSlotOffset slotOff then return false
  let slotPa := ringPa + slotOff
  writeSlotFromPa slotPa srcPa lenBytes
  Hal.dcacheClean slotPa audioSlotBytes.toUInt64
  Hal.dmb
  Hal.wr32 (ringPa + audioHeadOff) (h + 1)
  Hal.dmb
  Hal.dcacheCivac (ringPa + audioHeadOff) 64
  return true

/-- Producer push of one `ByteArray` PCM frame (`1..320` B) into `ringPa`. -/
def pushSlotBytes (ringPa : UInt64) (pcm : @& ByteArray) : BaseIO Bool := do
  if ringPa == 0 || pcm.size == 0 || pcm.size > audioSlotBytes.toNat then return false
  Hal.dcacheCivac (ringPa + audioTailOff) 64
  let h ← Hal.rd32 (ringPa + audioHeadOff)
  Hal.dmb
  let t ← Hal.rd32 (ringPa + audioTailOff)
  if !ringCanPush h t audioRingSlots then
    let drops ← Hal.rd32 (ringPa + audioMetaOff + 12)
    Hal.wr32 (ringPa + audioMetaOff + 12) (drops + 1)
    Hal.dmb
    Hal.dcacheCivac (ringPa + audioMetaOff) 64
    return false
  let slotOff := ringSlotOffset h audioRingSlots audioSlotBytes
  if !isValidRingSlotOffset slotOff then return false
  let slotPa := ringPa + slotOff
  Hal.writeBytes slotPa pcm 0 pcm.size.toUInt32
  if pcm.size < audioSlotBytes.toNat then
    Hal.memzero (slotPa + pcm.size.toUInt64) (audioSlotBytes.toNat - pcm.size).toUInt64
  Hal.dcacheClean slotPa audioSlotBytes.toUInt64
  Hal.dmb
  Hal.wr32 (ringPa + audioHeadOff) (h + 1)
  Hal.dmb
  Hal.dcacheCivac (ringPa + audioHeadOff) 64
  return true

/-- Consumer pop of one 320-byte PCM slot from `ringPa` into physical address `dstPa`. -/
def popSlotToPa (ringPa dstPa : UInt64) : BaseIO Bool := do
  if ringPa == 0 || dstPa == 0 then return false
  Hal.dcacheCivac (ringPa + audioHeadOff) 64
  let t ← Hal.rd32 (ringPa + audioTailOff)
  Hal.dmb
  let h ← Hal.rd32 (ringPa + audioHeadOff)
  if !ringCanPop h t audioRingSlots then return false
  let slotOff := ringSlotOffset t audioRingSlots audioSlotBytes
  if !isValidRingSlotOffset slotOff then return false
  let slotPa := ringPa + slotOff
  Hal.dcacheCivac slotPa audioSlotBytes.toUInt64
  readSlotToPa slotPa dstPa
  Hal.dmb
  Hal.wr32 (ringPa + audioTailOff) (t + 1)
  Hal.dmb
  Hal.dcacheCivac (ringPa + audioTailOff) 64
  return true

/-- Consumer pop of one 320-byte PCM slot from `ringPa` as a `ByteArray`. -/
def popSlotBytes (ringPa : UInt64) : BaseIO (Option ByteArray) := do
  if ringPa == 0 then return none
  Hal.dcacheCivac (ringPa + audioHeadOff) 64
  let t ← Hal.rd32 (ringPa + audioTailOff)
  Hal.dmb
  let h ← Hal.rd32 (ringPa + audioHeadOff)
  if !ringCanPop h t audioRingSlots then return none
  let slotOff := ringSlotOffset t audioRingSlots audioSlotBytes
  if !isValidRingSlotOffset slotOff then return none
  let slotPa := ringPa + slotOff
  Hal.dcacheCivac slotPa audioSlotBytes.toUInt64
  let ba ← Hal.readBytes slotPa audioSlotBytes
  Hal.dmb
  Hal.wr32 (ringPa + audioTailOff) (t + 1)
  Hal.dmb
  Hal.dcacheCivac (ringPa + audioTailOff) 64
  return some ba

/-! ## 5. Stream Handle Manager (`openStream`, `setRoute`, `setGain`, `closeStream`) -/

private def syncCtrlBlock (sharedBase : UInt64) (st : AudioStreamState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let base := sharedBase + audioCtrlOff
  Hal.wr32 (base + ctrlOffMagic) audioCtrlMagic
  Hal.wr32 (base + ctrlOffState) (if st.isOpen then 1 else 0)
  Hal.wr32 (base + ctrlOffHandle) st.handle
  Hal.wr32 (base + ctrlOffDirection) st.direction.toUInt32
  Hal.wr32 (base + ctrlOffSampleRate) st.sampleRate
  Hal.wr32 (base + ctrlOffChannels) st.channels
  Hal.wr32 (base + ctrlOffFrameSamples) st.frameSamples
  Hal.wr32 (base + ctrlOffRoute) st.route.toUInt32
  Hal.wr32 (base + ctrlOffGainQ8) (gainMbToQ8 st.gainMb)
  Hal.wr32 (base + ctrlOffUlFrames) st.ulFrames
  Hal.wr32 (base + ctrlOffDlFrames) st.dlFrames
  Hal.dmb
  Hal.dcacheCivac base 64

/-- Opens an SPSC PCM stream (`16` slots × `320 B` UL/DL) in Stage-2 shared memory.
    Currently validates 16-bit mono 8 kHz 20 ms frames (`frameSamples = 160`, `channels = 1`). -/
def openStream (sharedBase : UInt64) (direction : AudioDirection)
    (sampleRate channels frameSamples : UInt32) (hooks : AudioHwHooks := {}) :
    BaseIO (Except AudioError AudioHandle) := do
  if sharedBase == 0 then
    return .error { kind := .invalidArg, msg := "no shared memory base" }
  if sampleRate != 8000 && sampleRate != 16000 && sampleRate != 48000 then
    return .error { kind := .invalidArg, msg := "unsupported sampleRate" }
  if channels != 1 || frameSamples != audioFrameSamples then
    return .error { kind := .invalidArg, msg := "expected mono 160-sample 320B slot" }
  let cur ← audioStreamRef.get
  if cur.isOpen then
    return .error { kind := .busy, msg := "audio stream already open" }
  initRings sharedBase
  let prepOk ← hooks.onPrepare direction sampleRate
  if !prepOk then
    return .error { kind := .hwFailed, msg := "audio hardware prepare failed" }
  let h := if cur.nextHandle == 0 then 1 else cur.nextHandle
  let nextSt : AudioStreamState := {
    isOpen := true
    handle := h
    nextHandle := if h == 0xFFFFFFFF then 1 else h + 1
    direction := direction
    sampleRate := sampleRate
    channels := channels
    frameSamples := frameSamples
    route := .earpiece
    gainMb := S32.ofNeg 12000
    ulFrames := 0
    dlFrames := 0
  }
  audioStreamRef.set nextSt
  syncCtrlBlock sharedBase nextSt
  let ringOff := match direction with
    | .playback => audioDlRingOff
    | .capture  => audioUlRingOff
    | .duplex   => audioUlRingOff
  return .ok {
    handle := h
    ringOff := ringOff
    slotBytes := audioSlotBytes
    slots := audioRingSlots
  }

/-- Updates audio output route (`earpiece`, `speaker`, `headset`, `bluetooth`) for active handle. -/
def setRoute (sharedBase : UInt64) (handle : UInt32) (route : AudioRoute)
    (hooks : AudioHwHooks := {}) : BaseIO (Except AudioError Unit) := do
  let cur ← audioStreamRef.get
  if !cur.isOpen || cur.handle != handle then
    return .error { kind := .closed, msg := "invalid or closed audio handle" }
  let ok ← hooks.onSetRoute route
  if !ok then
    return .error { kind := .hwFailed, msg := "audio route switch failed" }
  let nextSt := { cur with route := route }
  audioStreamRef.set nextSt
  syncCtrlBlock sharedBase nextSt
  return .ok ()

/-- Sets PA gain in milli-dB, enforcing strict CS35L41 (`<= 0 dB`, `HPF_EN=1`) & TAS2572
    (`<= tas25xxDigVolMax`) safety clamps. Returns the clamped gain in milli-dB. -/
def setGain (sharedBase : UInt64) (handle : UInt32) (gainMb : S32)
    (hooks : AudioHwHooks := {}) : BaseIO (Except AudioError S32) := do
  let cur ← audioStreamRef.get
  if !cur.isOpen || cur.handle != handle then
    return .error { kind := .closed, msg := "invalid or closed audio handle" }
  let clamped := clampGainMb gainMb
  let cs35Vol := gainMbToCs35VolCode clamped
  let tasVol  := gainMbToTas25xxDigVol clamped
  if !Audio.isSafeCs35VolCode cs35Vol || !Audio.isSafeTas25xxGain 0x12 tasVol then
    return .error { kind := .safetyClamp, msg := "PA gain safety check failed" }
  let ok ← hooks.onSetGain cs35Vol tasVol
  if !ok then
    return .error { kind := .hwFailed, msg := "PA gain hardware apply failed" }
  let nextSt := { cur with gainMb := clamped }
  audioStreamRef.set nextSt
  syncCtrlBlock sharedBase nextSt
  return .ok clamped

/-- Closes active stream handle, zeroes Stage-2 PCM rings, and invokes hardware teardown. -/
def closeStream (sharedBase : UInt64) (handle : UInt32)
    (hooks : AudioHwHooks := {}) : BaseIO (Except AudioError Unit) := do
  let cur ← audioStreamRef.get
  if !cur.isOpen || cur.handle != handle then
    return .error { kind := .closed, msg := "invalid or closed audio handle" }
  hooks.onTeardown
  let nextSt := { cur with isOpen := false, handle := 0 }
  audioStreamRef.set nextSt
  initRings sharedBase
  syncCtrlBlock sharedBase nextSt
  return .ok ()

/-! ## 6. Wave-2 `pumpUplink` / `pumpDownlink` Hooks (Ready to Replace `HVC 6` Stub) -/

/-- Pumps up to `maxFrames` uplink (mic) PCM frames from `hooks.onReadUplink` into the Stage-2
    UL SPSC ring (`sharedBase + 0x60000`). Uses `stagingPa` (320 B aligned buffer) as bounce PA. -/
def pumpUplink (sharedBase stagingPa : UInt64) (hooks : AudioHwHooks := {})
    (maxFrames : Nat := 4) : BaseIO UInt32 := do
  if sharedBase == 0 || stagingPa == 0 then return 0
  let cur ← audioStreamRef.get
  if !cur.isOpen || cur.direction == .playback then return 0
  let ringPa := sharedBase + audioUlRingOff
  let mut pushed : UInt32 := 0
  for _ in [:maxFrames] do
    let got ← hooks.onReadUplink stagingPa audioSlotBytes
    if got == 0 || got > audioSlotBytes then break
    let ok ← pushSlotFromPa ringPa stagingPa got.toUInt64
    if !ok then break
    pushed := pushed + 1
  if pushed > 0 then
    let stNow ← audioStreamRef.get
    let nextSt := { stNow with ulFrames := stNow.ulFrames + pushed }
    audioStreamRef.set nextSt
    syncCtrlBlock sharedBase nextSt
  return pushed

/-- Pumps up to `maxFrames` downlink (speaker) PCM frames from the Stage-2 DL SPSC ring
    (`sharedBase + 0x62000`) into `hooks.onWriteDownlink`. -/
def pumpDownlink (sharedBase stagingPa : UInt64) (hooks : AudioHwHooks := {})
    (maxFrames : Nat := 4) : BaseIO UInt32 := do
  if sharedBase == 0 || stagingPa == 0 then return 0
  let cur ← audioStreamRef.get
  if !cur.isOpen || cur.direction == .capture then return 0
  let ringPa := sharedBase + audioDlRingOff
  let mut popped : UInt32 := 0
  for _ in [:maxFrames] do
    let hasFrame ← popSlotToPa ringPa stagingPa
    if !hasFrame then break
    let ok ← hooks.onWriteDownlink stagingPa audioSlotBytes
    if !ok then break
    popped := popped + 1
  if popped > 0 then
    let stNow ← audioStreamRef.get
    let nextSt := { stNow with dlFrames := stNow.dlFrames + popped }
    audioStreamRef.set nextSt
    syncCtrlBlock sharedBase nextSt
  return popped

/-! ## 7. Self-Test (Wrap-Around, Bounds, PA Safety Clamps, SPSC Push/Pop) -/

def selfTestAudioRing (sharedBase scratchBase : UInt64) : BaseIO Bool := do
  if sharedBase == 0 then return false
  let mut ok := true

  -- 1. Open duplex stream
  let h ← match ← openStream sharedBase .duplex 8000 1 160 with
    | .ok handle => pure handle
    | .error _ =>
      ok := false
      pure { handle := 0, ringOff := 0, slotBytes := 0, slots := 0 }
  ok := ok && h.ringOff == audioUlRingOff && h.slotBytes == 320 && h.slots == 16

  -- 2. Test 32-bit wrap-around across 0xFFFFFFFA -> 0x00000004 in shared memory
  let ulPa := sharedBase + audioUlRingOff
  Hal.wr32 (ulPa + audioHeadOff) 0xFFFFFFFA
  Hal.wr32 (ulPa + audioTailOff) 0xFFFFFFFA
  Hal.dmb
  Hal.dcacheCivac ulPa 128

  let mut frame := ByteArray.emptyWithCapacity 320
  for i in [:320] do
    frame := frame.push (i % 251).toUInt8

  for seq in [:16] do
    let fMod := frame.set! 0 seq.toUInt8
    let p ← pushSlotBytes ulPa fMod
    ok := ok && p
  -- 17th push must fail cleanly and increment drops
  let fullReject ← pushSlotBytes ulPa frame
  let dropsAfter ← Hal.rd32 (ulPa + audioMetaOff + 12)
  let hWrapped ← Hal.rd32 (ulPa + audioHeadOff)
  ok := ok && !fullReject && dropsAfter == 1 && hWrapped == 0x0000000A

  -- Pop all 16 frames across the wrap boundary and verify payload integrity
  for seq in [:16] do
    match ← popSlotBytes ulPa with
    | some got =>
      ok := ok && got.size == 320 && got.get! 0 == seq.toUInt8 && got.get! 319 == (319 % 251).toUInt8
    | none =>
      ok := false
  let emptyPop ← popSlotBytes ulPa
  let tWrapped ← Hal.rd32 (ulPa + audioTailOff)
  ok := ok && emptyPop.isNone && tWrapped == 0x0000000A

  -- 3. Untrusted EL1 index corruption test (head - tail > 16 must fail closed)
  Hal.wr32 (ulPa + audioHeadOff) 0x00000100
  Hal.wr32 (ulPa + audioTailOff) 0x00000000
  Hal.dmb
  Hal.dcacheCivac ulPa 128
  let corruptPop ← popSlotBytes ulPa
  ok := ok && corruptPop.isNone
  Hal.wr32 (ulPa + audioHeadOff) 0
  Hal.wr32 (ulPa + audioTailOff) 0
  Hal.dmb
  Hal.dcacheCivac ulPa 128

  -- 4. Route & PA max gain safety clamps (+12 dB clamped to 0 dB)
  let rtOk ← match ← setRoute sharedBase h.handle .speaker with
    | .ok () => pure true
    | .error _ => pure false
  let gainClamped ← match ← setGain sharedBase h.handle (S32.ofPos 12000) with
    | .ok g => pure (g == S32.ofPos 0)
    | .error _ => pure false
  let gainNeg12 ← match ← setGain sharedBase h.handle (S32.ofNeg 12000) with
    | .ok g => pure (g == S32.ofNeg 12000)
    | .error _ => pure false
  ok := ok && rtOk && gainClamped && gainNeg12

  -- 5. Pump uplink/downlink hooks
  let stagingPa := scratchBase + 0x7800
  let dlPa := sharedBase + audioDlRingOff
  let dlPushed ← pushSlotBytes dlPa frame
  let dlPumped ← pumpDownlink sharedBase stagingPa {
    onWriteDownlink := fun pa len => do
      let b0 ← Hal.rd8 pa
      return len == 320 && b0 == 0
  }
  let ulPumped ← pumpUplink sharedBase stagingPa {
    onReadUplink := fun pa len => do
      Hal.wr8 pa 0x5A
      return len
  } 2
  ok := ok && dlPushed && dlPumped == 1 && ulPumped == 2

  -- 6. Close stream
  let clsOk ← match ← closeStream sharedBase h.handle with
    | .ok () => pure true
    | .error _ => pure false
  let postCls ← closeStream sharedBase h.handle
  let clsDenied := match postCls with | .error _ => true | .ok _ => false
  ok := ok && clsOk && clsDenied

  Console.puts scratchBase "QEMU AudioRing  : "
  if ok then Console.println scratchBase "PASS (SPSC-16x320B/wrap/PA-clamp)"
  else Console.println scratchBase "FAIL"
  return ok

end AudioRing

end SiloEl2
