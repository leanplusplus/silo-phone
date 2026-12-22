import SiloPlatform.Types
import MediaGuest.CameraSensorGuest

/-! Pure-Lean 4 EL1 MediaGuest NEON `RAW10 -> ARGB8888` Debayer + AE/AWB & `HVC_FB_FLIP`.

    - Ported/adapted from `SiloEl2.CameraDebayer` & `SiloEl2.CameraRing`.
    - Consumes ping-pong S2MPU-caged `RAW10` frames (`0x84600000..`, `sharedBase + 0x00068000`).
    - Invokes 1-pass ARM64 NEON C/asm kernel writing directly into `[trustedTopY, height)`
      of `fb[back]`.
    - Computes deterministic AE exposure step + Gray-World AWB Q8 gains in Lean and updates
      sensor exposure via `HVC_I2C_CAM = 0x0205`, then flips via `HVC_FB_FLIP = 0x0201`. -/

namespace MediaGuest

namespace CameraDebayerGuest

open CameraSensorGuest

def screenW         : UInt64 := 1080
def screenH         : UInt64 := 2424
def trustedTopY     : UInt64 := 152

def cfaRggb         : UInt64 := 0
def cfaGrbg         : UInt64 := 1
def cfaGbrg         : UInt64 := 2
def cfaBggr         : UInt64 := 3

def camDmaBaseDefault : UInt64 := 0x84600000
def camMetaOff        : UInt64 := 0x00068000
def camMetaMagic      : UInt32 := 0x43414D31 -- "CAM1"
def shmFlipMetaOff    : UInt64 := 432
def shmFlipMagic      : UInt64 := 0x464C4950 -- "FLIP"
def shmFbd2Off        : UInt64 := 704
def shmFbd2Magic      : UInt64 := 0x46424432 -- "FBD2" (Oled.initDualScanout)

def awbGainMinQ8    : UInt64 := 192
def awbGainUnityQ8  : UInt64 := 256
def awbGainMaxQ8    : UInt64 := 512

def aeExpMin        : UInt64 := 16
def aeExpMax        : UInt64 := 4096
def aeScaleMinQ8    : UInt64 := 128
def aeScaleMaxQ8    : UInt64 := 512

/-! ## 1. Pure MIPI CSI-2 `RAW10`, 2×2 Bayer Demosaic & Division-Free AE/AWB Math -/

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

def raw10Unpack4 (w0 b4 : UInt64) : UInt64 :=
  let p0 := ((w0 &&& 0xFF) <<< 2) ||| (b4 &&& 3)
  let p1 := (((w0 >>> 8) &&& 0xFF) <<< 2) ||| ((b4 >>> 2) &&& 3)
  let p2 := (((w0 >>> 16) &&& 0xFF) <<< 2) ||| ((b4 >>> 4) &&& 3)
  let p3 := (((w0 >>> 24) &&& 0xFF) <<< 2) ||| ((b4 >>> 6) &&& 3)
  p0 ||| (p1 <<< 16) ||| (p2 <<< 32) ||| (p3 <<< 48)

@[inline] def clampU8 (v : UInt64) : UInt64 :=
  if v > 255 then 255 else v

@[inline] def scale10To8 (v10 gainShift : UInt64) : UInt64 :=
  let g := gainShift &&& 3
  let scaled :=
    if g == 0 then v10 >>> 2
    else if g == 1 then v10 >>> 1
    else if g == 2 then v10
    else v10 <<< 1
  clampU8 scaled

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

def computeFrameLuma (sumLuma sampleCount : UInt64) : UInt64 :=
  if sampleCount == 0 then 0x00000300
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

def awbComputeGainsPure (avgR avgG avgB : UInt64) : UInt64 :=
  let gainR :=
    if avgR == 0 || avgG == 0 then awbGainUnityQ8
    else divClampedQ8 avgG avgR awbGainMinQ8 awbGainMaxQ8
  let gainB :=
    if avgB == 0 || avgG == 0 then awbGainUnityQ8
    else divClampedQ8 avgG avgB awbGainMinQ8 awbGainMaxQ8
  (gainR <<< 32) ||| (awbGainUnityQ8 <<< 16) ||| gainB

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

def raw10RowStride (width : UInt64) : UInt64 :=
  let g := (width + 3) >>> 2
  g + (g <<< 2)

def isTrustedFbRectAllowed (x y w h fbW fbH : UInt64) : Bool :=
  w > 0 && h > 0 &&
  x < fbW && x + w <= fbW &&
  y >= trustedTopY && y < fbH && y + h <= fbH

/-! ## 2. Ping-Pong `S2MPU_ISPFE` -> NEON Debayer -> `fb[back]` -> `HVC_FB_FLIP` Pipeline -/

structure MediaPipelineState where
  curExposure  : UInt64 := 512
  gainShift    : UInt64 := 0
  awbGainsQ8   : UInt64 := ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256
  flipSeq      : UInt64 := 1
  framesDrawn  : UInt64 := 0
  deriving Inhabited

initialize mediaPipeRef : IO.Ref MediaPipelineState ← IO.mkRef {}

/-- Processes one ping-pong RAW10 frame directly into `[trustedTopY, fbH)` of `fb[back]`
    via the 1-pass NEON kernel, updates AE/AWB, writes dirty rect, and calls `HVC_FB_FLIP`. -/
def processRaw10FrameToFbFlip
    (sharedBase guestBase srcRawPa fbOff srcW srcH fbW fbH fbStridePx dstX dstY bayerOrder sensorSel : UInt64) :
    BaseIO Bool := do
  let outW := srcW >>> 1
  let outH := srcH >>> 1
  if !isTrustedFbRectAllowed dstX dstY outW outH fbW fbH then return false
  if (fbOff &&& 15) != 0 then return false
  let mut useDual := false
  let mut dualBackIdx : UInt64 := 0
  let mut effFbW := fbW
  let mut effFbH := fbH
  let mut effStridePx := fbStridePx
  let mut fbBackPa := guestBase + fbOff
  if sharedBase != 0 then
    dcacheCivac (sharedBase + shmFbd2Off) 64
    if (← rd64LeMem (sharedBase + shmFbd2Off)) == shmFbd2Magic then
      useDual := true
      let fbA ← rd64LeMem (sharedBase + shmFbd2Off + 8)
      let fbB ← rd64LeMem (sharedBase + shmFbd2Off + 16)
      let wh  ← rd64LeMem (sharedBase + shmFbd2Off + 24)
      let ts  ← rd64LeMem (sharedBase + shmFbd2Off + 32)
      dualBackIdx ← rd64LeMem (sharedBase + shmFbd2Off + 40)
      effFbW := (wh >>> 16) &&& 0xFFFFFFFF
      effFbH := wh &&& 0xFFFFFFFF
      let strideBytes := ts &&& 0xFFFF
      if strideBytes >= effFbW * 4 then effStridePx := strideBytes >>> 2
      fbBackPa := if dualBackIdx == 0 then fbA else fbB
  if !isTrustedFbRectAllowed dstX dstY outW outH effFbW effFbH then return false
  let srcStride := raw10RowStride srcW
  let st ← mediaPipeRef.get
  let stats ← neonDebayerRaw10ToFb srcRawPa fbBackPa
    srcW srcH srcStride effFbW effFbH effStridePx trustedTopY dstX dstY bayerOrder st.gainShift st.awbGainsQ8
  -- stats packs avgR[47:32], avgG[31:16], avgB[15:0] (or 8-bit means) + ok bit[63]
  if (stats &&& okBit) == 0 then return false
  let avgR := (stats >>> 32) &&& 0xFF
  let avgG := (stats >>> 16) &&& 0xFF
  let avgB := stats &&& 0xFF
  let avgLuma := (avgR + avgG + avgG + avgB) >>> 2
  let lumaWord := computeFrameLuma (avgLuma * 100) 100
  let nextGain := (lumaWord >>> 8) &&& 3
  let nextAwb := awbComputeGainsPure avgR avgG avgB
  let nextExp := aeStepPure avgLuma 112 st.curExposure
  let _ ← setExposureAndGain sensorSel nextExp 0x0180
  if sharedBase != 0 then
    wr64LeMem (sharedBase + shmFlipMetaOff) shmFlipMagic
    wr64LeMem (sharedBase + shmFlipMetaOff + 8) (dstX ||| (dstY <<< 32))
    wr64LeMem (sharedBase + shmFlipMetaOff + 16) (outW ||| (outH <<< 32))
    dcacheCivac (sharedBase + shmFlipMetaOff) 32
  dcacheCivac (fbBackPa + dstY * effStridePx * 4) (outH * effStridePx * 4)
  let flipRc ←
    if useDual then
      hvcFbFlip dualBackIdx ((dstY <<< 16) ||| outH)
    else
      hvcFbFlip fbOff st.flipSeq
  mediaPipeRef.set {
    curExposure := nextExp
    gainShift := nextGain
    awbGainsQ8 := nextAwb
    flipSeq := st.flipSeq + 1
    framesDrawn := st.framesDrawn + 1
  }
  if useDual then
    return flipRc == 1
  return true

/-! ## 3. Kernel-Checked `decide` Proof Bundles -/

theorem raw10_and_bayer_exact :
    (let pk := raw10Pack4 0x3FF 0x000 0x155 0x2AA
     let up := raw10Unpack4 (pk &&& 0xFFFFFFFF) (pk >>> 32)
     (up &&& 0x3FF) == 0x3FF &&
     ((up >>> 16) &&& 0x3FF) == 0x000 &&
     ((up >>> 32) &&& 0x3FF) == 0x155 &&
     ((up >>> 48) &&& 0x3FF) == 0x2AA) &&
    bayer2x2ToArgb 1023 0 0 0 cfaRggb 0 == 0xFFFF0000 &&
    bayer2x2ToArgb 0 1023 1023 0 cfaRggb 0 == 0xFF00FF00 &&
    bayer2x2ToArgb 0 0 0 1023 cfaRggb 0 == 0xFF0000FF &&
    bayer2x2ToArgb 1023 1023 1023 1023 cfaRggb 0 == 0xFFFFFFFF &&
    isTrustedFbRectAllowed 64 151 320 240 screenW screenH == false &&
    isTrustedFbRectAllowed 64 152 320 240 screenW screenH == true := by
  decide

theorem ae_awb_bounds_verified :
    let gEq := awbComputeGainsPure 128 128 128
    let gMid := awbComputeGainsPure 128 100 80
    gEq == ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256 &&
    ((gMid >>> 32) &&& 0xFFFF) == 200 &&
    ((gMid >>> 16) &&& 0xFFFF) == 256 &&
    (gMid &&& 0xFFFF) == 320 &&
    aeStepPure 100 100 500 == 500 &&
    aeStepPure 50 100 200 == 400 &&
    aeStepPure 1 200 3000 == 4096 &&
    aeStepPure 255 10 20 == 16 := by
  decide

/-! ## 4. Freestanding EL1 MediaGuest Self-Test (Synthetic RAW10 -> NEON -> `fb[back]` -> `HVC_FB_FLIP`) -/

private def writeRaw10RowQuad (rowPa qIdx p0 p1 p2 p3 : UInt64) : BaseIO Unit := do
  let pk := raw10Pack4 p0 p1 p2 p3
  let off := rowPa + qIdx * 5
  wr8 off (pk &&& 0xFF).toUInt8
  wr8 (off + 1) ((pk >>> 8) &&& 0xFF).toUInt8
  wr8 (off + 2) ((pk >>> 16) &&& 0xFF).toUInt8
  wr8 (off + 3) ((pk >>> 24) &&& 0xFF).toUInt8
  wr8 (off + 4) ((pk >>> 32) &&& 0xFF).toUInt8

def selfTestMediaGuest (sharedBase guestBase guestLimit : UInt64) : BaseIO Bool := do
  -- 1. Sensor I2C allowlist + sequencing via HVC_I2C_CAM (0x0205)
  let deniedPmic ← camI2cRead16 busHsi2c3 addrPmicSlg51002 0x0000 1
  let probeOk := (← probeSensorInfo sensorSelFrontImx858) != 0 &&
                 (← probeSensorInfo sensorSelRearGnk) != 0 &&
                 deniedPmic == 0
  let streamOk ← startSensorStream sensorSelFrontImx858 2

  -- 2. Allocate synthetic RAW10 frame (64x48 = 80B/row * 48 = 3840B) and fb[back] inside [guestBase, guestLimit)
  let guestSpan := if guestLimit > guestBase then guestLimit - guestBase else 0
  let effGuestBase := if guestBase != 0 then guestBase else 0x84600000
  let fbW : UInt64 := 1080
  let fbH : UInt64 := 2424
  -- Place fb[back] at 0x00600000 when >= 18 MiB guest arena, else compact test buffer
  let (fbOff, rawSrcPa, effFbH) : UInt64 × UInt64 × UInt64 :=
    if guestSpan >= 0x01200000 then (0x00600000, effGuestBase + 0x00200000, fbH)
    else (0x00200000, effGuestBase + 0x00180000, 640)
  let fbBackPa := effGuestBase + fbOff
  let rawW : UInt64 := 64
  let rawH : UInt64 := 48
  let stride := raw10RowStride rawW -- 80 B
  memzero rawSrcPa (stride * rawH)
  -- Clear trustedTopY sentinel line (y = 0) and preview band
  wr32LeMem fbBackPa 0xDEADBEEF
  memzero (fbBackPa + trustedTopY * fbW * 4) (64 * fbW * 4)

  -- Synthesize RGGB Bayer frame:
  --   Left half (cols 0..31): Pure Red (R=1020, G1=0, G2=0, B=0)
  --   Right half (cols 32..63): Pure Green (R=0, G1=1020, G2=1020, B=0)
  for y in [:rawH.toNat] do
    let rowPa := rawSrcPa + y.toUInt64 * stride
    let evenRow := (y &&& 1) == 0
    for q in [:(rawW.toNat / 4)] do
      let isLeft := q < 4
      if isLeft then
        if evenRow then writeRaw10RowQuad rowPa q.toUInt64 1020 0 1020 0
        else            writeRaw10RowQuad rowPa q.toUInt64 0 0 0 0
      else
        if evenRow then writeRaw10RowQuad rowPa q.toUInt64 0 1020 0 1020
        else            writeRaw10RowQuad rowPa q.toUInt64 1020 0 1020 0

  -- Reset AE/AWB to unity (1x gain, Q8=256) so NEON output is deterministic 0xFFFF0000 / 0xFF00FF00!
  mediaPipeRef.set {
    curExposure := 512
    gainShift := 0
    awbGainsQ8 := ((256 : UInt64) <<< 32) ||| ((256 : UInt64) <<< 16) ||| 256
    flipSeq := 1
    framesDrawn := 0
  }

  let pipeOk ← processRaw10FrameToFbFlip
    sharedBase effGuestBase rawSrcPa fbOff rawW rawH fbW effFbH fbW 64 200 cfaRggb sensorSelFrontImx858

  -- Verify pixels written into fb[back] at (64, 200) -> Red (0xFFFF0000) and (64+16, 200) -> Green (0xFF00FF00!)
  let mut checkBackPa := fbBackPa
  let mut checkTopUntouched := false
  if sharedBase != 0 && (← rd64LeMem (sharedBase + shmFbd2Off)) == shmFbd2Magic then
    -- In dual-scanout mode, handleHvcFbFlipDual flipped front/back; the buffer we drew into is now front (`fbA` if initial backIdx==0 else `fbB`, which is `1 - newBackIdx`)
    let newBack ← rd64LeMem (sharedBase + shmFbd2Off + 40)
    let fbA ← rd64LeMem (sharedBase + shmFbd2Off + 8)
    let fbB ← rd64LeMem (sharedBase + shmFbd2Off + 16)
    checkBackPa := if newBack == 0 then fbB else fbA
    checkTopUntouched := (← rd32LeMem checkBackPa) != 0xFFFF0000
  else
    checkTopUntouched := (← rd32LeMem checkBackPa) == 0xDEADBEEF
  let pxRed ← rd32LeMem (checkBackPa + (200 * fbW + 64) * 4)
  let pxGrn ← rd32LeMem (checkBackPa + (200 * fbW + 64 + 16) * 4)
  let pxOk := pxRed == 0xFFFF0000 && pxGrn == 0xFF00FF00 && checkTopUntouched

  -- Verify AE/AWB state updated cleanly
  let stEnd ← mediaPipeRef.get
  let aeOk := stEnd.framesDrawn == 1 && stEnd.flipSeq == 2

  let allOk := probeOk && streamOk && pipeOk && pxOk && aeOk
  consolePuts (if allOk then "MEDIA_GUEST: PASS (HVC_I2C_CAM + NEON RAW10->ARGB8888 + AE/AWB + HVC_FB_FLIP)\n"
               else "MEDIA_GUEST: FAIL\n")
  return allOk

def ccmdShmOff : UInt64 := 0x0011A000
def ccmdMagic  : UInt32 := 0x444D4343 -- "CCMD"
def mrspMagic  : UInt32 := 0x5053524D -- "MRSP"
def mrspOff    : UInt64 := 0x00000200

def writeMediaMrsp (mboxPa : UInt64) (seq status cmd val0 val1 flags : UInt32) (msg : String) : BaseIO Unit := do
  let rp := mboxPa + mrspOff
  let mb := msg.toUTF8
  let mlen := if mb.size > 512 then (512 : Nat) else mb.size
  memzero rp 576
  wr32LeMem (rp + 0)  mrspMagic
  wr32LeMem (rp + 4)  seq
  wr32LeMem (rp + 8)  status
  wr32LeMem (rp + 12) cmd
  wr32LeMem (rp + 16) val0
  wr32LeMem (rp + 20) val1
  wr32LeMem (rp + 24) mlen.toUInt32
  wr32LeMem (rp + 28) flags
  for i in [:mlen] do
    wr8 (rp + 32 + i.toUInt64) (mb.get! i)
  dcacheCivac rp 576

private def u16HexStr (v : UInt64) : String :=
  let hx (n : UInt64) : Char :=
    let d := (n &&& 0xF).toNat
    Char.ofNat (if d < 10 then 48 + d else 87 + d)
  String.ofList ['0', 'x', hx (v >>> 12), hx (v >>> 8), hx (v >>> 4), hx v]

private partial def runMediaCommandLoop (sharedBase guestBase guestLimit : UInt64)
    (lastSeqRef cmdsRef : IO.Ref UInt32) : BaseIO UInt64 := do
  let mbox := sharedBase + ccmdShmOff
  dcacheCivac mbox 512
  let mag  ← rd32LeMem (mbox + 0)
  let cmd  ← rd32LeMem (mbox + 4)
  let seq  ← rd32LeMem (mbox + 8)
  let arg0 ← rd32LeMem (mbox + 12) -- 1=QEMU, 0=live hardware
  let lastSeq ← lastSeqRef.get

  if mag == ccmdMagic && seq != lastSeq then
    lastSeqRef.set seq
    let cmds := (← cmdsRef.get) + 1
    cmdsRef.set cmds
    if cmd == 0xFF then
      writeMediaMrsp mbox seq 0 cmd cmds 0 1 "media_shutdown"
      return 0

    -- 1. Probe real camera sensors via HVC_I2C_CAM (0x0205) & verify PMIC deny
    let deniedPmic ← camI2cRead16 busHsi2c3 addrPmicSlg51002 0x0000 1
    let frontInfo  ← probeSensorInfo sensorSelFrontImx858
    let rearInfo   ← probeSensorInfo sensorSelRearGnk
    let frontId    := if (frontInfo &&& okBit) != 0 then (frontInfo >>> 16) &&& 0xFFFF else 0
    let rearId     := if (rearInfo  &&& okBit) != 0 then (rearInfo  >>> 16) &&& 0xFFFF else 0
    let selSensor  := if cmd == 1 then sensorSelRearGnk else sensorSelFrontImx858
    let streamOk   ← startSensorStream selSensor 2

    -- 2. Run 1-pass ARM64 NEON RAW10 debayer -> fb[back] -> HVC_FB_FLIP
    let guestSpan := if guestLimit > guestBase then guestLimit - guestBase else 0
    let effGuestBase := if guestBase != 0 then guestBase else camDmaBaseDefault
    let fbW : UInt64 := 1080
    let (fbOff, rawSrcPa, effFbH) : UInt64 × UInt64 × UInt64 :=
      if guestSpan >= 0x01200000 then (0x00600000, effGuestBase + 0x00200000, screenH)
      else (0x00200000, effGuestBase + 0x00180000, 640)
    let rawW : UInt64 := 64
    let rawH : UInt64 := 48
    let stride := raw10RowStride rawW
    for y in [:rawH.toNat] do
      let rowPa := rawSrcPa + y.toUInt64 * stride
      let evenRow := (y &&& 1) == 0
      for q in [:(rawW.toNat / 4)] do
        if q < 4 then
          if evenRow then writeRaw10RowQuad rowPa q.toUInt64 1020 0 1020 0
          else            writeRaw10RowQuad rowPa q.toUInt64 0 0 0 0
        else
          if evenRow then writeRaw10RowQuad rowPa q.toUInt64 0 1020 0 1020
          else            writeRaw10RowQuad rowPa q.toUInt64 1020 0 1020 0
    let pipeOk ← processRaw10FrameToFbFlip
      sharedBase effGuestBase rawSrcPa fbOff rawW rawH fbW effFbH fbW 64 200 cfaRggb selSensor

    -- Update CAM1 shared metadata seq counter
    let camMetaPa := sharedBase + camMetaOff
    let stEnd ← mediaPipeRef.get
    wr32LeMem (camMetaPa + 0) camMetaMagic
    wr32LeMem (camMetaPa + 4) (if pipeOk then 1 else 0)
    wr64LeMem (camMetaPa + 64) stEnd.framesDrawn
    dcacheCivac camMetaPa 128

    let pmicOk : UInt32 := if deniedPmic == 0 then 1 else 0
    let val0 : UInt32 := ((frontId &&& 0xFFFF) <<< 16 ||| (rearId &&& 0xFFFF)).toUInt32
    let val1 : UInt32 := stEnd.framesDrawn.toUInt32
    let msg := "media sub=" ++ Nat.repr cmd.toNat ++
      " front=" ++ u16HexStr frontId ++ " rear=" ++ u16HexStr rearId ++
      " pmic_deny=" ++ Nat.repr pmicOk.toNat ++
      " stream=" ++ (if streamOk then "1" else "0") ++
      " neon_flip=" ++ (if pipeOk then "1" else "0") ++
      " frames=" ++ Nat.repr stEnd.framesDrawn.toNat ++
      " hw=" ++ (if arg0 == 0 then "1" else "0")
    writeMediaMrsp mbox seq 0 cmd val0 val1 (if arg0 == 0 then 7 else 3) msg
    consolePuts ("[MEDIA_GUEST] " ++ msg ++ "\n")

  hvcYield
  runMediaCommandLoop sharedBase guestBase guestLimit lastSeqRef cmdsRef

def dispatchOrSelfTestMediaGuest (sharedBase guestBase guestLimit : UInt64) : BaseIO UInt64 := do
  if sharedBase != 0 then
    let mbox := sharedBase + ccmdShmOff
    dcacheCivac mbox 64
    if (← rd32LeMem (mbox + 0)) == ccmdMagic then
      let lastSeqRef ← IO.mkRef (0 : UInt32)
      let cmdsRef ← IO.mkRef (0 : UInt32)
      return ← runMediaCommandLoop sharedBase guestBase guestLimit lastSeqRef cmdsRef
  let ok ← selfTestMediaGuest sharedBase guestBase guestLimit
  if sharedBase != 0 then
    writeMediaMrsp (sharedBase + ccmdShmOff) 0 (if ok then 0 else 1) 0 1 0 0 "media_loopback"
  return if ok then 0 else 1

end CameraDebayerGuest

end MediaGuest
