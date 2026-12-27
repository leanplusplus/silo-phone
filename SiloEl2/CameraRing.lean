import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.CameraCsis

/-! # SiloEl2.CameraRing — Ping-Pong RAW10 Camera Buffer Handle Manager & Privacy Indicator

Matches `framework/native/unikernel/ln_cap_abi.h` (`sharedBase + 0x00068000` metadata block):
  - Manages double-buffered (`buf0` / `buf1`) RAW10 DMA buffers strictly inside the
    `S2MPU_ISPFE` window (`0x84600000`, default `6 MiB` or `8 MiB`, validated by
    `CameraCsis.isValidCamDmaCage` & `CameraCsis.camDmaPageProt`).
  - Exposes `listSensors`, `openStream`, `acquireFrame`, `releaseFrame`, `captureStill`,
    `closeStream`, plus `notifyWdmaFrameReady` for EL2 CSIS LOCH WDMA polling/IRQs.
  - Tracks EL2 active-camera state for the trusted privacy indicator strictly inside
    `y < Oled.trustedTopY` (`152`), preventing EL1 from spoofing or hiding camera status.
  - Wave-2 callback hooks (`CameraHwHooks`) allow `silo-broker` to wire `Camera.lean` /
    `CameraCsis.lean` with zero edits to `Camera.lean` here.
-/

namespace SiloEl2

namespace CameraRing

/-! ## 1. Stage-2 Metadata ABI & `S2MPU_ISPFE` Ping-Pong Constants -/

def camMetaOff         : UInt64 := 0x00068000 -- 4 KiB metadata block in sharedBase
def camMetaRegionSize  : UInt64 := 0x00001000
def camMetaMagic       : UInt32 := 0x43414D31 -- "CAM1"

-- Metadata block field offsets (`sharedBase + camMetaOff + ...`)
def metaOffMagic       : UInt64 := 0x00 -- UInt32
def metaOffActive      : UInt64 := 0x04 -- UInt32 (1 = camera streaming, EL2 privacy truth)
def metaOffHandle      : UInt64 := 0x08 -- UInt32
def metaOffSensorId    : UInt64 := 0x0C -- UInt32 (0=rear-main, 1=front, 2=rear-uw)
def metaOffWidth       : UInt64 := 0x10 -- UInt32
def metaOffHeight      : UInt64 := 0x14 -- UInt32
def metaOffFormat      : UInt64 := 0x18 -- UInt32 (0=RAW10)
def metaOffStride      : UInt64 := 0x1C -- UInt32
def metaOffBytesPerFrm : UInt64 := 0x20 -- UInt32
def metaOffReadyIdx    : UInt64 := 0x24 -- UInt32 (0 or 1, 0xFFFFFFFF = none)
def metaOffAcqMask     : UInt64 := 0x28 -- UInt32 (bit 0 = buf0 acquired, bit 1 = buf1 acquired)
def metaOffWdmaIdx     : UInt64 := 0x2C -- UInt32 (0 or 1 = current WDMA target buffer)
def metaOffBuf0Off     : UInt64 := 0x30 -- UInt64 (offset from dmaBase)
def metaOffBuf1Off     : UInt64 := 0x38 -- UInt64 (offset from dmaBase)
def metaOffSeq         : UInt64 := 0x40 -- UInt64
def metaOffTsMs        : UInt64 := 0x48 -- UInt64
def metaOffDmaBase     : UInt64 := 0x50 -- UInt64
def metaOffDmaSize     : UInt64 := 0x58 -- UInt64

def camDmaBaseDefault  : UInt64 := 0x84600000
def camDmaSizeDefault  : UInt64 := 0x00600000 -- 6 MiB (`0x84600000..0x84C00000`, fits 2×1080p RAW10)
def camDmaSize8M       : UInt64 := 0x00800000 -- 8 MiB (`0x84600000..0x84E00000`)
def camBuf1DefaultOff  : UInt64 := 0x00300000 -- 3 MiB boundary inside 6/8 MiB S2MPU_ISPFE window

def noReadyIdx         : UInt32 := 0xFFFFFFFF
def fmtRaw10Code       : UInt32 := 0

-- Trusted privacy indicator geometry strictly in `y < Oled.trustedTopY` (`152`)
def privacyBadgeY      : UInt32 := 24
def privacyBadgeH      : UInt32 := 40
def privacyBadgeW      : UInt32 := 168

/-! ## 2. Pure Ping-Pong Layout, Index Transitions & Privacy Bounds Proofs -/

@[inline] def alignUp4K (n : UInt64) : UInt64 :=
  (n + 0xFFF) &&& 0xFFFFFFFFFFFFF000

@[inline] def raw10BytesPerFrame (width height : UInt32) : UInt64 :=
  let stride := CameraCsis.raw10Stride32 width.toUInt64
  stride * height.toUInt64

@[inline] def pingPongOther (idx : UInt32) : UInt32 :=
  if idx == 0 then 1 else 0

@[inline] def isBufAcquired (mask idx : UInt32) : Bool :=
  idx < 2 && ((mask >>> idx) &&& 1) != 0

@[inline] def setBufAcquired (mask idx : UInt32) : UInt32 :=
  if idx < 2 then mask ||| ((1 : UInt32) <<< idx) else mask

@[inline] def clearBufAcquired (mask idx : UInt32) : UInt32 :=
  if idx < 2 then mask &&& (0xFFFFFFFF ^^^ ((1 : UInt32) <<< idx)) else mask

def chooseWdmaTarget (readyIdx acquiredMask curWdmaIdx : UInt32) : UInt32 :=
  let pref := if readyIdx < 2 then pingPongOther readyIdx else curWdmaIdx &&& 1
  if !isBufAcquired acquiredMask pref then pref
  else
    let alt := pingPongOther pref
    if !isBufAcquired acquiredMask alt then alt
    else curWdmaIdx &&& 1

/-- Computes disjoint `(buf0Off, buf1Off)` inside `S2MPU_ISPFE` window `[dmaBase, dmaBase + dmaSize)`.
    Returns `none` if the S2MPU cage is invalid or cannot hold two disjoint `bytesPerFrame` buffers. -/
def computePingPongLayout (dmaBase dmaSize bytesPerFrame : UInt64) : Option (UInt64 × UInt64) :=
  if !CameraCsis.isValidCamDmaCage dmaBase dmaSize then none
  else if bytesPerFrame == 0 then none
  else
    let buf0Off : UInt64 := 0
    let buf1Off : UInt64 :=
      if dmaSize >= 0x00600000 && bytesPerFrame <= camBuf1DefaultOff then
        camBuf1DefaultOff
      else
        alignUp4K bytesPerFrame
    if buf1Off < bytesPerFrame then none
    else if buf1Off + bytesPerFrame < buf1Off then none
    else if buf1Off + bytesPerFrame > dmaSize then none
    else some (buf0Off, buf1Off)

def isValidPingPongBuffer (dmaBase dmaSize bufOff bytesPerFrame : UInt64) : Bool :=
  CameraCsis.isValidCamDmaCage dmaBase dmaSize &&
  bytesPerFrame > 0 &&
  bufOff + bytesPerFrame >= bufOff &&
  bufOff + bytesPerFrame <= dmaSize &&
  CameraCsis.camDmaPageProt dmaBase dmaSize (dmaBase + bufOff) == 3 &&
  CameraCsis.camDmaPageProt dmaBase dmaSize (dmaBase + bufOff + bytesPerFrame - 1) == 3

theorem cam_pingpong_s2mpu_and_privacy_verified :
    -- 1080p RAW10: stride 2400, 2592000 B/frame
    CameraCsis.raw10Stride32 1920 = 2400 ∧
    raw10BytesPerFrame 1920 1080 = 2592000 ∧
    -- 1080p ping-pong FAILS in 4 MiB, SUCCEEDS in 6 MiB and 8 MiB S2MPU_ISPFE windows
    computePingPongLayout camDmaBaseDefault 0x00400000 2592000 = none ∧
    computePingPongLayout camDmaBaseDefault camDmaSizeDefault 2592000 = some (0, 0x00300000) ∧
    computePingPongLayout camDmaBaseDefault camDmaSize8M 2592000 = some (0, 0x00300000) ∧
    -- 640x480 RAW10 fits in 4 MiB, 6 MiB, and 8 MiB
    raw10BytesPerFrame 640 480 = 384000 ∧
    computePingPongLayout camDmaBaseDefault 0x00400000 384000 = some (0, 0x0005E000) ∧
    -- S2MPU permissions verified on both buf0 and buf1 endpoints
    isValidPingPongBuffer camDmaBaseDefault camDmaSizeDefault 0 2592000 = true ∧
    isValidPingPongBuffer camDmaBaseDefault camDmaSizeDefault 0x00300000 2592000 = true ∧
    -- Rejects EL2 RAM / Wi-Fi / OLED FB DMA cages
    computePingPongLayout CameraCsis.siloEl2RamStart camDmaSizeDefault 2592000 = none ∧
    computePingPongLayout CameraCsis.wifiDmaStart camDmaSizeDefault 2592000 = none ∧
    -- Ping-pong acquire/release/target math
    pingPongOther 0 = 1 ∧
    pingPongOther 1 = 0 ∧
    isBufAcquired (setBufAcquired 0 0) 0 = true ∧
    isBufAcquired (setBufAcquired 0 0) 1 = false ∧
    clearBufAcquired (setBufAcquired 0 1) 1 = 0 ∧
    chooseWdmaTarget 0 1 0 = 1 ∧
    chooseWdmaTarget 1 2 1 = 0 ∧
    -- Privacy indicator stays strictly inside EL2 trusted top band (y < trustedTopY = 152)
    privacyBadgeY + privacyBadgeH <= Oled.trustedTopY ∧
    Oled.isSplitTrustBandAllowed privacyBadgeY.toUInt64 = false ∧
    Oled.isSplitTrustBandAllowed (privacyBadgeY + privacyBadgeH - 1).toUInt64 = false := by
  decide

/-! ## 3. Sensor Catalog, Handle Types & Wave-2 Hardware Callbacks -/

structure SensorInfo where
  sensorId  : String
  sel       : UInt32
  name      : String
  facing    : String
  maxWidth  : UInt32
  maxHeight : UInt32
  format    : String
  deriving Repr, BEq, Inhabited

structure CameraHandle where
  handle        : UInt32
  buf0Off       : UInt64
  buf1Off       : UInt64
  stride        : UInt32
  bytesPerFrame : UInt32
  deriving Repr, BEq, Inhabited

structure AcquiredFrame where
  bufIdx        : UInt32
  seq           : UInt64
  tsMs          : UInt64
  bufPa         : UInt64
  bufOff        : UInt64
  bytesPerFrame : UInt32
  deriving Repr, BEq, Inhabited

structure StillFrame where
  bufIdx : UInt32
  seq    : UInt64
  tsMs   : UInt64
  dataPa : UInt64
  bytes  : UInt64
  width  : UInt32
  height : UInt32
  format : String
  deriving Repr, BEq, Inhabited

structure PrivacyIndicatorState where
  active          : Bool
  sensorId        : String
  sensorSel       : UInt32
  trustedBandTopY : UInt32
  deriving Repr, BEq, Inhabited

inductive CameraErrorKind where
  | invalidArg | busy | closed | noFrame | cageError | hwFailed
  deriving Repr, Inhabited

def CameraErrorKind.toUInt32 : CameraErrorKind → UInt32
  | .invalidArg => 0
  | .busy       => 1
  | .closed     => 2
  | .noFrame    => 3
  | .cageError  => 4
  | .hwFailed   => 5

instance : BEq CameraErrorKind where
  beq a b := a.toUInt32 == b.toUInt32

structure CameraError where
  kind : CameraErrorKind
  msg  : String
  deriving Repr, BEq, Inhabited

/-- Wave-2 hardware hooks (`silo-broker` populates with `Camera`/`CameraCsis`/`Oled` calls). -/
structure CameraHwHooks where
  onStart          : UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → BaseIO Bool := fun _ _ _ _ _ => pure true
  onStop           : BaseIO Unit := pure ()
  onPollFrame      : UInt32 → BaseIO (Option (UInt32 × UInt64)) := fun _ => pure none
  onRearmWdma      : UInt32 → UInt64 → BaseIO Bool := fun _ _ => pure true
  onCaptureStill   : UInt64 → UInt32 → UInt32 → BaseIO (Option (UInt64 × UInt64)) := fun rawPa w h => pure (some (rawPa, raw10BytesPerFrame w h))
  onPrivacyChanged : Bool → UInt32 → BaseIO Unit := fun _ _ => pure ()

private structure CamRingState where
  active        : Bool := false
  handle        : UInt32 := 0
  nextHandle    : UInt32 := 1
  sensorId      : String := ""
  sensorSel     : UInt32 := 2
  width         : UInt32 := 1920
  height        : UInt32 := 1080
  stride        : UInt32 := 2400
  bytesPerFrame : UInt32 := 2592000
  dmaBase       : UInt64 := camDmaBaseDefault
  dmaSize       : UInt64 := camDmaSizeDefault
  buf0Off       : UInt64 := 0
  buf1Off       : UInt64 := camBuf1DefaultOff
  readyIdx      : UInt32 := noReadyIdx
  acquiredMask  : UInt32 := 0
  wdmaWriteIdx  : UInt32 := 0
  seq           : UInt64 := 0
  tsMs          : UInt64 := 0
  deriving Inhabited

initialize camRingStateRef : IO.Ref CamRingState ← IO.mkRef {}

/-- Returns `(sensorSel, dmaBase, buf0Off, buf1Off, width, height)` for hardware WDMA hooks. -/
def getActiveWdmaParams : BaseIO (UInt32 × UInt64 × UInt64 × UInt64 × UInt32 × UInt32) := do
  let st ← camRingStateRef.get
  return (st.sensorSel, st.dmaBase, st.buf0Off, st.buf1Off, st.width, st.height)

def getFrameSeq : BaseIO UInt64 := do
  return (← camRingStateRef.get).seq

/-- Lists supported camera sensors for `komodo` (`!isStallion`) or `stallion` (`isStallion`). -/
def listSensors (isStallion : Bool) : List SensorInfo :=
  if isStallion then
    [ { sensorId := "rear-main", sel := 0, name := "S5KGN8 48MP", facing := "back",  maxWidth := 1920, maxHeight := 1080, format := "raw10" }
    , { sensorId := "front",     sel := 1, name := "IMX712 13MP", facing := "front", maxWidth := 1920, maxHeight := 1080, format := "raw10" }
    , { sensorId := "rear-uw",   sel := 2, name := "IMX712 13MP", facing := "back",  maxWidth := 1920, maxHeight := 1080, format := "raw10" } ]
  else
    [ { sensorId := "rear-main", sel := 0, name := "S5KGNK 50MP", facing := "back",  maxWidth := 1920, maxHeight := 1080, format := "raw10" }
    , { sensorId := "front",     sel := 1, name := "IMX858 42MP", facing := "front", maxWidth := 1920, maxHeight := 1080, format := "raw10" }
    , { sensorId := "rear-uw",   sel := 2, name := "IMX858 48MP", facing := "back",  maxWidth := 1920, maxHeight := 1080, format := "raw10" } ]

private def resolveSensor (isStallion : Bool) (sensorId : String) : Option SensorInfo :=
  (listSensors isStallion).find? fun s => s.sensorId == sensorId

/-! ## 4. Stage-2 Metadata Sync & EL2 Trusted Privacy Indicator -/

private def syncCamMeta (sharedBase : UInt64) (st : CamRingState) : BaseIO Unit := do
  if sharedBase == 0 then return ()
  let base := sharedBase + camMetaOff
  Hal.wr32 (base + metaOffMagic) camMetaMagic
  Hal.wr32 (base + metaOffActive) (if st.active then 1 else 0)
  Hal.wr32 (base + metaOffHandle) st.handle
  Hal.wr32 (base + metaOffSensorId) st.sensorSel
  Hal.wr32 (base + metaOffWidth) st.width
  Hal.wr32 (base + metaOffHeight) st.height
  Hal.wr32 (base + metaOffFormat) fmtRaw10Code
  Hal.wr32 (base + metaOffStride) st.stride
  Hal.wr32 (base + metaOffBytesPerFrm) st.bytesPerFrame
  Hal.wr32 (base + metaOffReadyIdx) st.readyIdx
  Hal.wr32 (base + metaOffAcqMask) st.acquiredMask
  Hal.wr32 (base + metaOffWdmaIdx) st.wdmaWriteIdx
  Hal.wr64 (base + metaOffBuf0Off) st.buf0Off
  Hal.wr64 (base + metaOffBuf1Off) st.buf1Off
  Hal.wr64 (base + metaOffSeq) st.seq
  Hal.wr64 (base + metaOffTsMs) st.tsMs
  Hal.wr64 (base + metaOffDmaBase) st.dmaBase
  Hal.wr64 (base + metaOffDmaSize) st.dmaSize
  Hal.dmb
  Hal.dcacheCivac base 128

/-- Returns `true` iff EL2 currently owns an active camera stream. -/
def isCameraPrivacyActive : BaseIO Bool := do
  return (← camRingStateRef.get).active

/-- Returns full EL2 camera privacy indicator state for trusted top-bar rendering (`y < 152`). -/
def getPrivacyIndicator : BaseIO PrivacyIndicatorState := do
  let st ← camRingStateRef.get
  return {
    active := st.active
    sensorId := st.sensorId
    sensorSel := st.sensorSel
    trustedBandTopY := Oled.trustedTopY
  }

/-- Renders or clears the EL2 trusted camera privacy indicator strictly inside `y < Oled.trustedTopY` (`152`). -/
def drawTrustedPrivacyIndicator (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if fb.fbBase == 0 || fb.width < privacyBadgeW + 48 || fb.height < Oled.trustedTopY || (← Oled.vaultIsUp) then
    return ()
  let st ← camRingStateRef.get
  let badgeX := fb.width - privacyBadgeW - 24
  if st.active then
    let bg : UInt32 := 0xFF064E3B
    Oled.fillRect fb badgeX privacyBadgeY privacyBadgeW privacyBadgeH bg
    Oled.fillRect fb (badgeX + 12) (privacyBadgeY + 12) 16 16 Oled.colGreen
    Oled.drawString fb (badgeX + 38) (privacyBadgeY + 12) 2 "CAM ON" Oled.colWhite bg
  else
    Oled.fillRect fb badgeX privacyBadgeY privacyBadgeW privacyBadgeH Oled.colBarBg
  Oled.flushRows fb.fbBase fb.stride privacyBadgeY privacyBadgeH

/-! ## 5. Ping-Pong Stream Handle Manager (`openStream`, `acquireFrame`, `releaseFrame`, `captureStill`, `closeStream`) -/

/-- Opens a ping-pong RAW10 camera stream over `buf0`/`buf1` inside the `S2MPU_ISPFE` DMA cage
    and activates the EL2 trusted privacy state (`y < trustedTopY`). -/
def openStream (sharedBase : UInt64) (isStallion : Bool) (sensorId : String)
    (width height : UInt32) (format : String := "raw10")
    (dmaBase : UInt64 := camDmaBaseDefault) (dmaSize : UInt64 := camDmaSizeDefault)
    (hooks : CameraHwHooks := {}) : BaseIO (Except CameraError CameraHandle) := do
  if sharedBase == 0 then
    return .error { kind := .invalidArg, msg := "no shared memory base" }
  if format != "raw10" && format != "RAW10" then
    return .error { kind := .invalidArg, msg := "only raw10 format supported" }
  let validGeom := (width == 1920 && height == 1080) || (width == 640 && height == 480)
  if !validGeom then
    return .error { kind := .invalidArg, msg := "unsupported camera geometry" }
  let some sInfo := resolveSensor isStallion sensorId
    | return .error { kind := .invalidArg, msg := "unknown sensorId" }
  let cur ← camRingStateRef.get
  if cur.active then
    return .error { kind := .busy, msg := "camera stream already active" }
  let stride := CameraCsis.raw10Stride32 width.toUInt64
  let bpf := raw10BytesPerFrame width height
  let some (b0Off, b1Off) := computePingPongLayout dmaBase dmaSize bpf
    | return .error { kind := .cageError, msg := "invalid S2MPU_ISPFE ping-pong cage" }
  if !isValidPingPongBuffer dmaBase dmaSize b0Off bpf ||
     !isValidPingPongBuffer dmaBase dmaSize b1Off bpf then
    return .error { kind := .cageError, msg := "S2MPU_ISPFE buffer bounds rejected" }
  let b0Pa := dmaBase + b0Off
  let b1Pa := dmaBase + b1Off
  let started ← hooks.onStart sInfo.sel width height b0Pa b1Pa
  if !started then
    return .error { kind := .hwFailed, msg := "camera pipeline start failed" }
  let h := if cur.nextHandle == 0 then 1 else cur.nextHandle
  let nextSt : CamRingState := {
    active := true
    handle := h
    nextHandle := if h == 0xFFFFFFFF then 1 else h + 1
    sensorId := sInfo.sensorId
    sensorSel := sInfo.sel
    width := width
    height := height
    stride := stride.toUInt32
    bytesPerFrame := bpf.toUInt32
    dmaBase := dmaBase
    dmaSize := dmaSize
    buf0Off := b0Off
    buf1Off := b1Off
    readyIdx := noReadyIdx
    acquiredMask := 0
    wdmaWriteIdx := 0
    seq := 0
    tsMs := 0
  }
  camRingStateRef.set nextSt
  syncCamMeta sharedBase nextSt
  hooks.onPrivacyChanged true sInfo.sel
  return .ok {
    handle := h
    buf0Off := b0Off
    buf1Off := b1Off
    stride := stride.toUInt32
    bytesPerFrame := bpf.toUInt32
  }

/-- Publishes a completed RAW10 ping-pong frame (`bufIdx ∈ {0, 1}`) from EL2 CSIS WDMA.
    Drops update if `bufIdx` is currently locked by an un-released consumer acquire. -/
def notifyWdmaFrameReady (sharedBase : UInt64) (bufIdx : UInt32) (tsMs : UInt64) : BaseIO Bool := do
  let cur ← camRingStateRef.get
  if !cur.active || bufIdx >= 2 then return false
  if isBufAcquired cur.acquiredMask bufIdx then
    return false
  let nextSeq := cur.seq + 1
  let nextWdma := chooseWdmaTarget bufIdx cur.acquiredMask cur.wdmaWriteIdx
  let nextSt := {
    cur with
    readyIdx := bufIdx
    wdmaWriteIdx := nextWdma
    seq := nextSeq
    tsMs := tsMs
  }
  camRingStateRef.set nextSt
  syncCamMeta sharedBase nextSt
  return true

/-- Acquires the latest ready ping-pong RAW10 buffer (`0` or `1`) and flips WDMA to the other buffer. -/
def acquireFrame (sharedBase : UInt64) (handle : UInt32)
    (hooks : CameraHwHooks := {}) : BaseIO (Except CameraError AcquiredFrame) := do
  let cur0 ← camRingStateRef.get
  if !cur0.active || cur0.handle != handle then
    return .error { kind := .closed, msg := "invalid or closed camera handle" }
  match ← hooks.onPollFrame cur0.wdmaWriteIdx with
  | some (doneIdx, ts) =>
    let _ ← notifyWdmaFrameReady sharedBase doneIdx ts
  | none => pure ()
  let cur ← camRingStateRef.get
  let idx := cur.readyIdx
  if idx >= 2 then
    return .error { kind := .noFrame, msg := "no ready camera frame" }
  if isBufAcquired cur.acquiredMask idx then
    return .error { kind := .busy, msg := "ready frame buffer already acquired" }
  let bufOff := if idx == 0 then cur.buf0Off else cur.buf1Off
  if !isValidPingPongBuffer cur.dmaBase cur.dmaSize bufOff cur.bytesPerFrame.toUInt64 then
    return .error { kind := .cageError, msg := "acquired buffer outside S2MPU_ISPFE cage" }
  let bufPa := cur.dmaBase + bufOff
  let nextMask := setBufAcquired cur.acquiredMask idx
  let nextWdma := chooseWdmaTarget idx nextMask cur.wdmaWriteIdx
  let nextWdmaOff := if nextWdma == 0 then cur.buf0Off else cur.buf1Off
  let _ ← hooks.onRearmWdma nextWdma (cur.dmaBase + nextWdmaOff)
  let nextSt := {
    cur with
    acquiredMask := nextMask
    wdmaWriteIdx := nextWdma
  }
  camRingStateRef.set nextSt
  syncCamMeta sharedBase nextSt
  return .ok {
    bufIdx := idx
    seq := cur.seq
    tsMs := cur.tsMs
    bufPa := bufPa
    bufOff := bufOff
    bytesPerFrame := cur.bytesPerFrame
  }

/-- Releases a previously acquired ping-pong buffer (`bufIdx ∈ {0, 1}`), allowing WDMA reuse. -/
def releaseFrame (sharedBase : UInt64) (handle bufIdx : UInt32)
    (hooks : CameraHwHooks := {}) : BaseIO (Except CameraError Unit) := do
  let cur ← camRingStateRef.get
  if !cur.active || cur.handle != handle then
    return .error { kind := .closed, msg := "invalid or closed camera handle" }
  if bufIdx >= 2 then
    return .error { kind := .invalidArg, msg := "invalid ping-pong bufIdx" }
  if !isBufAcquired cur.acquiredMask bufIdx then
    return .error { kind := .invalidArg, msg := "buffer not currently acquired" }
  let nextMask := clearBufAcquired cur.acquiredMask bufIdx
  let nextWdma := chooseWdmaTarget cur.readyIdx nextMask cur.wdmaWriteIdx
  let nextWdmaOff := if nextWdma == 0 then cur.buf0Off else cur.buf1Off
  let _ ← hooks.onRearmWdma nextWdma (cur.dmaBase + nextWdmaOff)
  let nextSt := {
    cur with
    acquiredMask := nextMask
    wdmaWriteIdx := nextWdma
  }
  camRingStateRef.set nextSt
  syncCamMeta sharedBase nextSt
  return .ok ()

/-- Captures a still frame from the latest ready RAW10 ping-pong buffer (locking & releasing safely). -/
def captureStill (sharedBase : UInt64) (handle : UInt32)
    (hooks : CameraHwHooks := {}) : BaseIO (Except CameraError StillFrame) := do
  let frame ← match ← acquireFrame sharedBase handle hooks with
    | .ok f => pure f
    | .error e => return .error e
  let cur ← camRingStateRef.get
  let capRes ← hooks.onCaptureStill frame.bufPa cur.width cur.height
  let _ ← releaseFrame sharedBase handle frame.bufIdx hooks
  match capRes with
  | some (outPa, outBytes) =>
    return .ok {
      bufIdx := frame.bufIdx
      seq := frame.seq
      tsMs := frame.tsMs
      dataPa := outPa
      bytes := outBytes
      width := cur.width
      height := cur.height
      format := "raw10"
    }
  | none =>
    return .error { kind := .hwFailed, msg := "still capture failed" }

/-- Closes active camera stream, clears ping-pong state, and turns off the EL2 privacy indicator. -/
def closeStream (sharedBase : UInt64) (handle : UInt32)
    (hooks : CameraHwHooks := {}) : BaseIO (Except CameraError Unit) := do
  let cur ← camRingStateRef.get
  if !cur.active || cur.handle != handle then
    return .error { kind := .closed, msg := "invalid or closed camera handle" }
  hooks.onStop
  let prevSel := cur.sensorSel
  let nextSt : CamRingState := {
    cur with
    active := false
    handle := 0
    readyIdx := noReadyIdx
    acquiredMask := 0
    wdmaWriteIdx := 0
  }
  camRingStateRef.set nextSt
  syncCamMeta sharedBase nextSt
  hooks.onPrivacyChanged false prevSel
  return .ok ()

/-! ## 6. Self-Test (QEMU & Host) -/

def selfTestCameraRing (sharedBase scratchBase : UInt64) : BaseIO Bool := do
  if sharedBase == 0 then return false
  let mut ok := true

  -- 1. Sensor catalog & invalid S2MPU cage checks
  let komodoSensors := listSensors false
  let stallionSensors := listSensors true
  ok := ok && komodoSensors.length == 3 && stallionSensors.length == 3
  let badCage ← openStream sharedBase false "rear-uw" 1920 1080 "raw10" camDmaBaseDefault 0x00400000
  let badCageRejected := match badCage with | .error e => e.kind == .cageError | .ok _ => false
  ok := ok && badCageRejected

  -- 2. Open valid 1080p RAW10 ping-pong stream in 6 MiB S2MPU_ISPFE window + check privacy indicator
  let h ← match ← openStream sharedBase false "rear-uw" 1920 1080 "raw10" camDmaBaseDefault camDmaSizeDefault with
    | .ok handle => pure handle
    | .error _ =>
      ok := false
      pure { handle := 0, buf0Off := 0, buf1Off := 0, stride := 0, bytesPerFrame := 0 }
  ok := ok && h.buf0Off == 0 && h.buf1Off == 0x00300000 && h.stride == 2400 && h.bytesPerFrame == 2592000
  ok := ok && (← isCameraPrivacyActive)
  let priv ← getPrivacyIndicator
  ok := ok && priv.active && priv.sensorId == "rear-uw" && priv.trustedBandTopY == Oled.trustedTopY
  let metaActive ← Hal.rd32 (sharedBase + camMetaOff + metaOffActive)
  let metaMagic  ← Hal.rd32 (sharedBase + camMetaOff + metaOffMagic)
  ok := ok && metaMagic == camMetaMagic && metaActive == 1

  -- 3. Ping-pong frame acquisition, WDMA flip, and release
  let pub0 ← notifyWdmaFrameReady sharedBase 0 1000
  let acq0 ← match ← acquireFrame sharedBase h.handle with
    | .ok f => pure (f.bufIdx == 0 && f.seq == 1 && f.bufOff == 0 && f.bytesPerFrame == 2592000)
    | .error _ => pure false
  let stMid ← camRingStateRef.get
  -- While buf0 is acquired, WDMA target must point to buf1, and publishing buf0 must be rejected
  let dropLocked ← notifyWdmaFrameReady sharedBase 0 1010
  let pub1 ← notifyWdmaFrameReady sharedBase 1 1033
  let acq1 ← match ← acquireFrame sharedBase h.handle with
    | .ok f => pure (f.bufIdx == 1 && f.seq == 2 && f.bufOff == 0x00300000)
    | .error _ => pure false
  let rel0 ← match ← releaseFrame sharedBase h.handle 0 with | .ok () => pure true | .error _ => pure false
  let rel1 ← match ← releaseFrame sharedBase h.handle 1 with | .ok () => pure true | .error _ => pure false
  -- Invalid bufIdx >= 2 must fail cleanly
  let relBad ← match ← releaseFrame sharedBase h.handle 2 with | .error _ => pure true | .ok _ => pure false
  ok := ok && pub0 && acq0 && stMid.wdmaWriteIdx == 1 && !dropLocked && pub1 && acq1 && rel0 && rel1 && relBad

  -- 4. Still capture from latest ready ping-pong buffer (buf1)
  let stillOk ← match ← captureStill sharedBase h.handle with
    | .ok s => pure (s.bufIdx == 1 && s.dataPa == camDmaBaseDefault + 0x00300000 && s.bytes == 2592000)
    | .error _ => pure false
  ok := ok && stillOk

  -- 5. Close stream and verify privacy state & shared metadata reset
  let clsOk ← match ← closeStream sharedBase h.handle with | .ok () => pure true | .error _ => pure false
  let postCls ← isCameraPrivacyActive
  let metaAfter ← Hal.rd32 (sharedBase + camMetaOff + metaOffActive)
  ok := ok && clsOk && !postCls && metaAfter == 0

  Console.puts scratchBase "QEMU CameraRing : "
  if ok then Console.println scratchBase "PASS (pingpong-S2MPU/privacy<152)"
  else Console.println scratchBase "FAIL"
  return ok

end CameraRing

end SiloEl2
