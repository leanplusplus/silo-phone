import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.CameraHw
import SiloEl2.CameraSensor
import SiloEl2.CameraCsis
import SiloEl2.CameraDebayer

/-! Pure Lean 4 Bare-Metal Camera Viewfinder, Live 1080p RAW10 Debayer & USB Frame Capture. -/

namespace SiloEl2

namespace Camera

def camSmptPa     : UInt64 := 0x844C0000 -- 8 KiB SMPT table for S2MPU_ISPFE (8 KiB-aligned)
def camDmaBase    : UInt64 := CameraCsis.camBuf0Base -- Ping buffer 0: 0x84600000..0x849FFFFF
def camBuf1Base   : UInt64 := CameraCsis.camBuf1Base -- Pong buffer 1: 0x84A00000..0x84DFFFFF
def camDmaWinSize : UInt64 := CameraCsis.camDefaultDmaSize -- 8 MiB S2MPU_ISPFE window (0x84600000..0x84E00000)
def camDumpRgbPa  : UInt64 := 0x84500000 -- 256 KiB RGB24 snapshot staging (0x84500000..0x8453FFFF, disjoint from ISPFE/Trusty)
def camRaw10Bytes : UInt64 := 2592000    -- 1920 * 1080 * 5 / 4

initialize viewOpenRef    : IO.Ref Bool   ← IO.mkRef false
initialize isStallionRef  : IO.Ref Bool   ← IO.mkRef false
initialize liveOnRef      : IO.Ref Bool   ← IO.mkRef false
initialize sensorSelRef   : IO.Ref UInt32 ← IO.mkRef 2      -- 2=Rear UW IMX858, 1=Front IMX858
initialize patFlagsRef    : IO.Ref UInt32 ← IO.mkRef 0xB0   -- 0xB0=Live 1080p C-PHY, 0xB2=ColorBar
initialize csisPortRef    : IO.Ref UInt32 ← IO.mkRef 1      -- 1=CSIS1 (Rear UW), 6=CSIS6 (Front)
initialize s2mpuArmedRef  : IO.Ref Bool   ← IO.mkRef false
initialize shotsRef       : IO.Ref UInt32 ← IO.mkRef 0
initialize lastSnapSelRef : IO.Ref UInt32 ← IO.mkRef 0
initialize snapBannerUntilMsRef : IO.Ref UInt64 ← IO.mkRef 0
initialize frameCntRef    : IO.Ref UInt32 ← IO.mkRef 0
initialize fpsEstRef      : IO.Ref UInt32 ← IO.mkRef 0
initialize fpsAccRef      : IO.Ref UInt32 ← IO.mkRef 0
initialize fpsT0MsRef     : IO.Ref UInt64 ← IO.mkRef 0
initialize pspanRef       : IO.Ref UInt32 ← IO.mkRef 128
initialize lastNzRef      : IO.Ref Bool   ← IO.mkRef false
initialize lastDiagRef    : IO.Ref String ← IO.mkRef "CAM IDLE"
initialize writeBufIdxRef : IO.Ref UInt32 ← IO.mkRef 0
initialize readyBufIdxRef : IO.Ref UInt32 ← IO.mkRef 0
initialize qemuSimRef     : IO.Ref Bool   ← IO.mkRef false

def setQemuSim (v : Bool) : BaseIO Unit :=
  qemuSimRef.set v

@[inline] private def bufPaFor (idx : UInt32) : UInt64 :=
  if (idx &&& 1) == 0 then camDmaBase else camBuf1Base

private def pollAndFlipWdma (port : UInt32) : BaseIO UInt64 := do
  let curWrite ← writeBufIdxRef.get
  let nextWrite : UInt32 := curWrite ^^^ 1
  let wd ← CameraCsis.camCsisWdmaFlipPoll port (bufPaFor nextWrite)
  let dmaDone := ((wd >>> 56) &&& 0x18) != 0 -- LOCH_DMA_DONE (0x08) | LOCH_FRAME_DONE (0x10)
  if dmaDone then
    readyBufIdxRef.set curWrite
    writeBufIdxRef.set nextWrite
  return wd

def isViewfinderOpen : BaseIO Bool := viewOpenRef.get

def getSnapUiStatus : BaseIO (UInt32 × UInt32) := do
  return (← shotsRef.get, ← lastSnapSelRef.get)

initialize awbRRef    : IO.Ref UInt64 ← IO.mkRef 4096
initialize awbGRef    : IO.Ref UInt64 ← IO.mkRef 4096
initialize awbBRef    : IO.Ref UInt64 ← IO.mkRef 4096
initialize greenD00Ref : IO.Ref Bool  ← IO.mkRef false

def nextSensorSel (isStallion : Bool) (cur : UInt32) : UInt32 :=
  if isStallion then
    if cur == 1 then 2 else 1
  else
    if cur == 2 then 1 else 2

private def csisModeSel (port patFlags : UInt32) : UInt32 :=
  let isCphy := (patFlags &&& 0x10) != 0
  let is2l   := (patFlags &&& 0x40) != 0
  let isLow  := (patFlags &&& 0x80) != 0
  let band : UInt32 :=
    if isCphy then (if isLow then 0x60 else 0x20)
    else if isLow then (if is2l then 0x50 else 0x40)
    else (if is2l then 0x30 else 0x10)
  band + (port &&& 0xF)

private def portForSel (sel : UInt32) : UInt32 :=
  if sel == 1 then 6
  else if sel == 2 then 1
  else 0

private def armS2mpu : BaseIO UInt64 := do
  if ← s2mpuArmedRef.get then return 0x200000002
  let gb := camDmaBase >>> 30
  for w in [:2048] do
    let word := CameraCsis.buildCamDmaSmptWord gb w.toUInt64 camDmaBase camDmaWinSize
    Hal.wr32 (camSmptPa + w.toUInt64 * 4) word
  Hal.dcacheClean camSmptPa 8192
  let res ← CameraCsis.camCsisS2mpuCage camDmaBase camDmaWinSize camSmptPa 1
  if (res >>> 32) == 2 then
    s2mpuArmedRef.set true
  return res

private def clearDmaFrame : BaseIO Unit := do
  Hal.memzero camDmaBase camRaw10Bytes
  Hal.dcacheCivac camDmaBase camRaw10Bytes
  Hal.memzero camBuf1Base camRaw10Bytes
  Hal.dcacheCivac camBuf1Base camRaw10Bytes

private partial def waitForFirstFrame (port : UInt32) (fuel : UInt32) : BaseIO (UInt64 × UInt64) := do
  if fuel == 0 then
    let pf ← CameraCsis.camCsisPollFrame port
    let wd ← pollAndFlipWdma port
    return (pf, wd)
  let pf ← CameraCsis.camCsisPollFrame port
  let wd ← pollAndFlipWdma port
  let fcnt := ((pf >>> 8) &&& 0xFF)
  let dmaDone := (wd >>> 59) &&& 1
  if dmaDone != 0 || (fcnt >= 2 && fuel <= 6) then
    return (pf, wd)
  Hal.delayMs 15
  waitForFirstFrame port (fuel - 1)

def startPipeline (isStallion : Bool) (sel patFlags : UInt32) : BaseIO String := do
  isStallionRef.set isStallion
  Oled.setCameraPrivacyBadge true
  if ← qemuSimRef.get then
    sensorSelRef.set sel
    patFlagsRef.set patFlags
    csisPortRef.set (portForSel sel)
    liveOnRef.set true
    lastNzRef.set true
    frameCntRef.set 0
    fpsEstRef.set 30
    let msg := "CAM UP (QEMU SIM): sel=" ++ Nat.repr sel.toNat ++ "\n"
    lastDiagRef.set msg
    return msg
  CameraCsis.camCsisQemuRef.set false
  let port := portForSel sel
  let (pmicR, slgR, sensR, uwR) ←
    if isStallion then
      let p ← CameraHw.acpmEnableRailsStallion
      let s ← if sel == 0 then CameraHw.slg51002InitStallionAll else CameraHw.slg51002InitStallion
      let f ← if sel == 0 then CameraHw.probeSensorsStallionAll else CameraHw.probeSensorsStallion
      if sel == 0 then
        let _ ← CameraSensor.enableMclk 0
      let _ ← CameraSensor.enableMclk 1
      let _ ← CameraSensor.enableMclk 2
      pure (p, s, f, f)
    else
      let p ← CameraHw.acpmEnableRails
      let s ← CameraHw.slg51002Init
      let f ← CameraHw.probeSensors
      let u ← CameraHw.probeUw
      let _ ← CameraSensor.enableMclk 0
      let _ ← CameraSensor.enableMclk 1
      let _ ← CameraSensor.enableMclk 2
      pure (p, s, f, u)
  let ponR ← CameraCsis.camCsisPowerOn
  let s2R  ← armS2mpu
  clearDmaFrame
  writeBufIdxRef.set 0
  readyBufIdxRef.set 0
  let csisMode : UInt32 := if isStallion then 0x80 + (port &&& 0xF) else csisModeSel port patFlags
  let csisR ← CameraCsis.camCsisInit csisMode 1920 1080 camDmaBase
  let wdmaR ← CameraCsis.camCsisWdmaArm port 1920 1080 camDmaBase
  let strmR ←
    if isStallion then
      if sel == 0 then CameraSensor.startS5kGn8Stream1080p patFlags
      else CameraSensor.startImx712Stream1080p sel (patFlags &&& 0x0F)
    else CameraSensor.startStream sel patFlags
  sensorSelRef.set sel
  patFlagsRef.set patFlags
  csisPortRef.set port
  liveOnRef.set true
  frameCntRef.set 0
  fpsEstRef.set 0
  fpsAccRef.set 0
  fpsT0MsRef.set (← Hal.timeMs)
  let (pfR, wdR) ← waitForFirstFrame port 12
  let mipiR ← CameraSensor.dumpMipiRegsFor isStallion sel
  let summary :=
    "CAM UP: board=" ++ (if isStallion then "stallion" else "komodo") ++
    " sel=" ++ Nat.repr sel.toNat ++
    " port=" ++ Nat.repr port.toNat ++
    " slg=" ++ Console.hex64Str slgR ++
    " sens=" ++ Console.hex64Str sensR ++
    " uw=" ++ Console.hex64Str uwR ++
    " pon=" ++ Console.hex64Str ponR ++
    " s2=" ++ Console.hex64Str s2R ++
    " csis=" ++ Console.hex64Str csisR ++
    " wdma=" ++ Console.hex64Str wdmaR ++
    " strm=" ++ Console.hex64Str strmR ++
    " pf=" ++ Console.hex64Str pfR ++
    " wd=" ++ Console.hex64Str wdR ++
    " mipi=" ++ Console.hex64Str mipiR ++
    " pmic=" ++ Console.hex64Str pmicR ++ "\n"
  lastDiagRef.set summary
  return summary

def stopPipeline : BaseIO Unit := do
  Oled.setCameraPrivacyBadge false
  if ← qemuSimRef.get then
    liveOnRef.set false
    return ()
  if ← liveOnRef.get then
    let isStal ← isStallionRef.get
    if !isStal || (← sensorSelRef.get) == 0 then
      let _ ← CameraSensor.stopStreamFor isStal 0
    let _ ← CameraSensor.stopStream 1
    let _ ← CameraSensor.stopStream 2
    let _ ← CameraCsis.camCsisPowerOff
    CameraHw.powerOff
    liveOnRef.set false
    s2mpuArmedRef.set false

-- Compute coarse histogram p98 span + raw 10-bit stats (`min, max, mean*100, std*100, nz, tot`)
private def analyzeRaw10Stats (scratchBase : UInt64) :
    BaseIO (Bool × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := do
  let rawPa := bufPaFor (← readyBufIdxRef.get)
  Hal.dcacheCivac rawPa camRaw10Bytes
  let histPa := scratchBase + 0x7000
  Hal.memzero histPa 256 -- 64 * 4 B bins
  let mut mn : UInt32 := 1023
  let mut mx : UInt32 := 0
  let mut sum : UInt64 := 0
  let mut nz : UInt32 := 0
  let mut tot : UInt32 := 0
  -- Sample 57 x 76 = 4,332 raw pixels across 1920x1080 using aligned UInt64 loads
  for rIdx in [:57] do
    let sy : UInt64 := ((rIdx.toUInt64 * 1080) / 57) &&& (~~~(1 : UInt64))
    let rowPa := rawPa + sy * 2400
    for cIdx in [:76] do
      let sx : UInt64 := cIdx.toUInt64 * 24 + 48
      let boff := (sx >>> 2) * 5
      let u0 ← CameraDebayer.raw10ReadQuartet64 (rowPa + boff)
      let v0 := (u0 &&& 0x3FF).toUInt32
      tot := tot + 1
      if v0 != 0 then
        nz := nz + 1
        let bin := (v0 >>> 4) &&& 0x3F
        let bPa := histPa + bin.toUInt64 * 4
        Hal.wr32 bPa ((← Hal.rd32 bPa) + 1)
      if v0 < mn then mn := v0
      if v0 > mx then mx := v0
      sum := sum + v0.toUInt64
  if nz == 0 then
    return (false, 0, 0, 0, 0, 0, tot, 128)
  -- Second pass for MAD-based stddev estimate * 100 (overflow-safe)
  let mean100 : UInt32 := ((sum * 100) / tot.toUInt64).toUInt32
  let mean := (sum / tot.toUInt64).toUInt32
  let mut absSum : UInt64 := 0
  for rIdx in [:57] do
    let sy : UInt64 := ((rIdx.toUInt64 * 1080) / 57) &&& (~~~(1 : UInt64))
    let rowPa := rawPa + sy * 2400
    for cIdx in [:76] do
      let sx : UInt64 := cIdx.toUInt64 * 24 + 48
      let boff := (sx >>> 2) * 5
      let u0 ← CameraDebayer.raw10ReadQuartet64 (rowPa + boff)
      let v0 := (u0 &&& 0x3FF).toUInt32
      let diff := if v0 >= mean then v0 - mean else mean - v0
      absSum := absSum + diff.toUInt64
  let std100 : UInt32 := (((absSum * 125) / tot.toUInt64)).toUInt32 -- ~1.25 * MAD ≈ sigma * 100
  -- p98 histogram span
  let target : UInt32 := (nz * 98) / 100
  let mut acc : UInt32 := 0
  let mut p98 : UInt32 := 176
  for bi in [:64] do
    acc := acc + (← Hal.rd32 (histPa + bi.toUInt64 * 4))
    if acc >= target then
      p98 := bi.toUInt32 * 16 + 16
      break
  let mut pspan : UInt32 := if p98 > 64 then p98 - 64 else 64
  if pspan < 64 then pspan := 64
  if pspan > 960 then pspan := 960
  let hasVar := mx > mn
  return (hasVar, mn, mx, mean100, std100, nz, tot, pspan)

-- Single-pass viewfinder stats + auto-CFA green-diagonal + Gray-World AWB Q12 multipliers
private def analyzeRaw10Viewfinder (scratchBase : UInt64) (colorbar : Bool) :
    BaseIO (Bool × UInt32 × UInt64 × UInt64 × UInt64 × Bool) := do
  let rawPa := bufPaFor (← readyBufIdxRef.get)
  Hal.dcacheCivac rawPa camRaw10Bytes
  let histPa := scratchBase + 0x7000
  Hal.memzero histPa 256
  let mut mn : UInt32 := 1023
  let mut mx : UInt32 := 0
  let mut nz : UInt32 := 0
  let mut s00 : UInt64 := 0
  let mut s01 : UInt64 := 0
  let mut s10 : UInt64 := 0
  let mut s11 : UInt64 := 0
  let ped : UInt64 := if colorbar then 0 else 64
  for rIdx in [:36] do
    let sy : UInt64 := ((rIdx.toUInt64 * 1070) / 36) &&& (~~~(1 : UInt64))
    let row0 := rawPa + sy * 2400
    let row1 := row0 + 2400
    for cIdx in [:48] do
      let sx : UInt64 := (cIdx.toUInt64 * 36 + 64) &&& (~~~(3 : UInt64))
      let boff := (sx >>> 2) * 5
      let u0 ← CameraDebayer.raw10ReadQuartet64 (row0 + boff)
      let u1 ← CameraDebayer.raw10ReadQuartet64 (row1 + boff)
      let p00 := u0 &&& 0x3FF
      let p01 := (u0 >>> 16) &&& 0x3FF
      let p10 := u1 &&& 0x3FF
      let p11 := (u1 >>> 16) &&& 0x3FF
      let v0 := p00.toUInt32
      if v0 != 0 then
        nz := nz + 1
        let bin := (v0 >>> 4) &&& 0x3F
        let bPa := histPa + bin.toUInt64 * 4
        Hal.wr32 bPa ((← Hal.rd32 bPa) + 1)
      if v0 < mn then mn := v0
      if v0 > mx then mx := v0
      s00 := s00 + (if p00 > ped then p00 - ped else 0)
      s01 := s01 + (if p01 > ped then p01 - ped else 0)
      s10 := s10 + (if p10 > ped then p10 - ped else 0)
      s11 := s11 + (if p11 > ped then p11 - ped else 0)
  if nz == 0 || mx <= mn then
    return (false, 128, 8192, 8192, 8192, false)
  let target : UInt32 := (nz * 98) / 100
  let mut acc : UInt32 := 0
  let mut p98 : UInt32 := 176
  for bi in [:64] do
    acc := acc + (← Hal.rd32 (histPa + bi.toUInt64 * 4))
    if acc >= target then
      p98 := bi.toUInt32 * 16 + 16
      break
  let mut pspan : UInt32 := if p98 > 64 then p98 - 64 else 64
  if pspan < 64 then pspan := 64
  if pspan > 960 then pspan := 960
  let span64 : UInt64 := pspan.toUInt64
  let baseQ12 : UInt64 := ((255 : UInt64) <<< 12) / span64
  if colorbar then
    return (true, pspan, baseQ12, baseQ12, baseQ12, false)
  -- Auto-detect Green diagonal: in Bayer sensors, G0+G1 has higher sensitivity & tighter match than R+B
  let greenDiag00 := (s00 + s11) > (s01 + s10)
  let (sumR, sumG, sumB) :=
    if greenDiag00 then (s01, (s00 + s11) >>> 1, s10)
    else (s00, (s01 + s10) >>> 1, s11)
  let clampWb := fun (num den : UInt64) =>
    if den == 0 || num == 0 then (256 : UInt64)
    else
      let q := (num <<< 8) / den
      if q < 192 then 192 else if q > 448 then 448 else q
  let rWbQ8 := clampWb sumG sumR
  let bWbQ8 := clampWb sumG sumB
  let rMulQ12 := (baseQ12 * rWbQ8) >>> 8
  let bMulQ12 := (baseQ12 * bWbQ8) >>> 8
  return (true, pspan, rMulQ12, baseQ12, bMulQ12, greenDiag00)

private def vpRect (fb : @& Hal.FbSurface) : (UInt32 × UInt32 × UInt32 × UInt32) :=
  let scale4 := fb.width >= 1216 + 64
  let vpW : UInt32 := if scale4 then 1216 else 912
  let vpH : UInt32 := if scale4 then 912 else 684
  let vpX : UInt32 := if fb.width >= vpW then (fb.width - vpW) / 2 else 0
  let topFloor : UInt32 := Oled.trustedTopY + 148
  let botCeil  : UInt32 := if fb.height > 280 then fb.height - 280 else topFloor + vpH
  let vpY : UInt32 :=
    if botCeil > topFloor + vpH then
      topFloor + ((botCeil - topFloor - vpH) * 2) / 5
    else topFloor
  (vpX, vpY, vpW, vpH)

-- Renders 1080p RAW10 from ready ping-pong buffer via scalar ARM64 AWB `CameraDebayer.debayerRaw10ViewportColor`
private def debayer1080pFrame
    (fb : @& Hal.FbSurface) (dstX dstY : UInt32) (isFront colorbar dumpRgb : Bool) (pspan : UInt32)
    (cfgPa : UInt64 := 0) : BaseIO Unit := do
  let rawPa := bufPaFor (← readyBufIdxRef.get)
  let rM ← awbRRef.get
  let gM ← awbGRef.get
  let bM ← awbBRef.get
  let gd ← greenD00Ref.get
  if gM != 0 && !colorbar then
    CameraDebayer.debayerRaw10ViewportColor rawPa fb dstX dstY isFront colorbar dumpRgb camDumpRgbPa rM gM bM gd cfgPa
  else
    let span64 : UInt64 := if pspan == 0 then 1 else pspan.toUInt64
    let gMul : UInt64 := ((255 : UInt64) <<< 12) / span64
    CameraDebayer.debayerRaw10ViewportColor rawPa fb dstX dstY isFront colorbar dumpRgb camDumpRgbPa gMul gMul gMul false cfgPa

private def drawButtonBox (fb : @& Hal.FbSurface) (x y w h : UInt32) (title : String) (fill border fg : UInt32) : BaseIO Unit := do
  Oled.fillRect fb x y w h border
  Oled.fillRect fb (x + 4) (y + 4) (w - 8) (h - 8) fill
  let tlen := title.toUTF8.size.toUInt32
  let tx := if w > tlen * 24 then x + (w - tlen * 24) / 2 else x + 12
  let ty := if h > 24 then y + (h - 24) / 2 else y + 12
  Oled.drawString fb tx ty 3 title fg fill

private def drawChrome (fb : @& Hal.FbSurface) (hasLive : Bool) : BaseIO Unit := do
  let sel ← sensorSelRef.get
  let pat ← patFlagsRef.get
  let port ← csisPortRef.get
  let fps ← fpsEstRef.get
  let shots ← shotsRef.get
  let snapSel ← lastSnapSelRef.get
  let snapUntil ← snapBannerUntilMsRef.get
  let now ← Hal.timeMs
  let isStal ← isStallionRef.get
  let w := fb.width
  let topY := Oled.trustedTopY + 12
  Oled.fillRect fb 24 topY (w - 48) 120 Oled.colCardBg
  let sensorName :=
    if isStal then (if sel == 0 then "S5KGN8" else "IMX712")
    else (if sel == 0 then "S5KGNK" else "IMX858")
  let lensStr :=
    if sel == 1 then "FRONT " ++ sensorName ++ " 1080P"
    else if sel == 2 then "REAR UW " ++ sensorName ++ " 1080P"
    else "REAR MAIN " ++ sensorName ++ " 1080P"
  let isSim ← qemuSimRef.get
  let modeStr := if (pat &&& 2) != 0 then "COLORBAR" else if isSim then "SIM" else "LIVE"
  let liveCol := if hasLive then Oled.colGreen else Oled.colAmber
  Oled.drawString fb 48 (topY + 20) 3 lensStr Oled.colWhite Oled.colCardBg
  if shots > 0 && now < snapUntil then
    let sTag := if snapSel == 1 then "FRONT" else if snapSel == 2 then "UW" else "MAIN"
    Oled.drawString fb 48 (topY + 68) 2
      ("SAVED #" ++ Nat.repr shots.toNat ++ " (" ++ sTag ++ " 304x228 RGB24 IN RAM)")
      Oled.colGreen Oled.colCardBg
  else
    Oled.drawString fb 48 (topY + 68) 2
      ("CSIS" ++ Nat.repr port.toNat ++ " | " ++ modeStr ++ " | FPS=" ++ Nat.repr fps.toNat ++ " | SHOTS=" ++ Nat.repr shots.toNat)
      liveCol Oled.colCardBg

  let btnY : UInt32 := fb.height - 240
  let btnH : UInt32 := 140
  let pad : UInt32 := 24
  let bw : UInt32 := (w - pad * 5) / 4
  Oled.fillRect fb 0 (btnY - 24) w 264 Oled.colBlack
  drawButtonBox fb pad btnY bw btnH "FLIP" Oled.colCardBg Oled.colCyan Oled.colWhite
  drawButtonBox fb (pad * 2 + bw) btnY bw btnH "SNAP" Oled.colGreen Oled.colWhite Oled.colBlack
  drawButtonBox fb (pad * 3 + bw * 2) btnY bw btnH (if (pat &&& 2) != 0 then "LIVE" else "BARS") Oled.colCardBg Oled.colAmber Oled.colWhite
  drawButtonBox fb (pad * 4 + bw * 3) btnY bw btnH "EXIT" 0xFF7F1D1D Oled.colRed Oled.colWhite
  Oled.flushRows fb.fbBase fb.stride topY (fb.height - topY)

private def simBarColor (idx : Nat) : UInt32 :=
  match idx % 7 with
  | 0 => 0xFF1E293B
  | 1 => 0xFF0EA5E9
  | 2 => 0xFF10B981
  | 3 => 0xFFF59E0B
  | 4 => 0xFFEF4444
  | 5 => 0xFF8B5CF6
  | _ => 0xFF334155

private def drawSimViewport (fb : @& Hal.FbSurface) (vx vy vw vh sel pat : UInt32) : BaseIO Unit := do
  let stripeW := if vw >= 7 then vw / 7 else 1
  for i in [:7] do
    let sx := vx + i.toUInt32 * stripeW
    let sw := if i == 6 then (vx + vw - sx) else stripeW
    let c := simBarColor (i + sel.toNat + (if (pat &&& 2) != 0 then 2 else 0))
    Oled.fillRect fb sx vy sw vh c
  let tag := if sel == 1 then "FRONT SIM 1080P" else if sel == 2 then "REAR UW SIM 1080P" else "REAR MAIN SIM 1080P"
  Oled.fillRect fb (vx + 24) (vy + vh / 2 - 36) (vw - 48) 72 0xFF0F172A
  Oled.drawString fb (vx + 48) (vy + vh / 2 - 12) 3 tag Oled.colCyan 0xFF0F172A
  Oled.flushRows fb.fbBase fb.stride vy vh

def tickViewfinder (fb : @& Hal.FbSurface) (_isStallion : Bool) (scratchBase : UInt64) : BaseIO Unit := do
  if !(← viewOpenRef.get) || !(← liveOnRef.get) then return ()
  if ← qemuSimRef.get then
    let (vpX, vpY, vpW, vpH) := vpRect fb
    drawSimViewport fb vpX vpY vpW vpH (← sensorSelRef.get) (← patFlagsRef.get)
    lastNzRef.set true
    drawChrome fb true
    return ()
  let port ← csisPortRef.get
  let _ ← CameraCsis.camCsisPollFrame port
  let wd ← pollAndFlipWdma port
  let fcnt0 ← frameCntRef.get
  let newDma := ((wd >>> 59) &&& 1) != 0
  if fcnt0 >= 3 && !newDma then
    return ()
  let sel ← sensorSelRef.get
  let pat ← patFlagsRef.get
  let isBars := (pat &&& 2) != 0
  let (hasVar, pspan, rM, gM, bM, gd) ← analyzeRaw10Viewfinder scratchBase isBars
  lastNzRef.set hasVar
  pspanRef.set pspan
  awbRRef.set rM
  awbGRef.set gM
  awbBRef.set bM
  greenD00Ref.set gd
  let (vpX, vpY, vpW, vpH) := vpRect fb
  if hasVar then
    debayer1080pFrame fb vpX vpY (sel == 1) isBars false pspan (scratchBase + 0x7180)
    Oled.flushRows fb.fbBase fb.stride vpY vpH
  else
    Oled.fillRect fb vpX vpY vpW vpH 0xFF0B1220
    let msgX := if vpW > 600 then vpX + (vpW - 600) / 2 else vpX + 16
    Oled.drawString fb msgX (vpY + vpH / 2) 3 "WAITING FOR MIPI FRAME..." Oled.colMuted 0xFF0B1220
    Oled.flushRows fb.fbBase fb.stride vpY vpH
  let fcnt := (← frameCntRef.get) + 1
  frameCntRef.set fcnt
  let now ← Hal.timeMs
  let t0 ← fpsT0MsRef.get
  if hasVar then
    let acc := (← fpsAccRef.get) + 1
    fpsAccRef.set acc
    let dt := if now >= t0 then now - t0 else 0
    if dt >= 1000 then
      fpsEstRef.set acc
      fpsAccRef.set 0
      fpsT0MsRef.set now
      drawChrome fb true
    else if (← fpsEstRef.get) == 0 && dt >= 250 && acc >= 2 then
      let est := (acc.toUInt64 * 1000) / dt
      fpsEstRef.set (if est > 60 then 60 else if est == 0 then 1 else est.toUInt32)
      drawChrome fb true
    else if fcnt == 1 then
      drawChrome fb true
  else if fcnt == 1 then
    drawChrome fb false
  let snapUntil ← snapBannerUntilMsRef.get
  if snapUntil != 0 && now >= snapUntil then
    snapBannerUntilMsRef.set 0
    drawChrome fb hasVar

def enterViewfinder (fb : @& Hal.FbSurface) (isStallion : Bool) (scratchBase : UInt64) : BaseIO String := do
  isStallionRef.set isStallion
  viewOpenRef.set true
  Oled.setCameraPrivacyBadge true
  Oled.fillRect fb 0 Oled.trustedTopY fb.width (fb.height - Oled.trustedTopY) Oled.colBlack
  let (vpX, vpY, vpW, vpH) := vpRect fb
  if vpX >= 4 && vpY >= 4 then
    Oled.fillRect fb (vpX - 4) (vpY - 4) (vpW + 8) (vpH + 8) 0xFF283A5A
    Oled.fillRect fb vpX vpY vpW vpH 0xFF0B1220
  drawChrome fb false
  let msg ← startPipeline isStallion (← sensorSelRef.get) (← patFlagsRef.get)
  tickViewfinder fb isStallion scratchBase
  return msg

def handleViewfinderTap (fb : @& Hal.FbSurface) (isStallion : Bool) (scratchBase : UInt64) (x y : UInt32) : BaseIO Bool := do
  if !(← viewOpenRef.get) then return false
  let btnY : UInt32 := fb.height - 240
  let btnH : UInt32 := 140
  if y < btnY || y > btnY + btnH then return false
  let w := fb.width
  let pad : UInt32 := 24
  let bw : UInt32 := (w - pad * 5) / 4
  let bIdx : UInt32 :=
    if x >= pad && x < pad + bw then 0
    else if x >= pad * 2 + bw && x < pad * 2 + bw * 2 then 1
    else if x >= pad * 3 + bw * 2 && x < pad * 3 + bw * 3 then 2
    else if x >= pad * 4 + bw * 3 && x < pad * 4 + bw * 4 then 3
    else 0xFF
  if bIdx == 0 then -- FLIP (stallion: Main S5KGN8 -> Front IMX712 -> Rear UW IMX712; komodo: Rear UW <-> Front)
    stopPipeline
    let nextSel := nextSensorSel isStallion (← sensorSelRef.get)
    let _ ← startPipeline isStallion nextSel (← patFlagsRef.get)
    drawChrome fb (← lastNzRef.get)
    return false
  else if bIdx == 1 then -- SNAPSHOT / SHUTTER
    let curSel ← sensorSelRef.get
    shotsRef.set ((← shotsRef.get) + 1)
    lastSnapSelRef.set curSel
    let now ← Hal.timeMs
    snapBannerUntilMsRef.set (now + 2500)
    let (vpX, vpY, vpW, vpH) := vpRect fb
    if ← qemuSimRef.get then
      drawSimViewport fb vpX vpY vpW vpH curSel (← patFlagsRef.get)
      drawChrome fb true
      return false
    debayer1080pFrame fb vpX vpY (curSel == 1) (((← patFlagsRef.get) &&& 2) != 0) true (← pspanRef.get) (scratchBase + 0x7180)
    Oled.fillRect fb vpX vpY vpW 10 Oled.colWhite
    Oled.fillRect fb vpX (vpY + vpH - 10) vpW 10 Oled.colWhite
    Oled.fillRect fb vpX vpY 10 vpH Oled.colWhite
    Oled.fillRect fb (vpX + vpW - 10) vpY 10 vpH Oled.colWhite
    Oled.flushRows fb.fbBase fb.stride vpY vpH
    Hal.delayMs 35
    debayer1080pFrame fb vpX vpY (curSel == 1) (((← patFlagsRef.get) &&& 2) != 0) false (← pspanRef.get) (scratchBase + 0x7180)
    Oled.flushRows fb.fbBase fb.stride vpY vpH
    drawChrome fb (← lastNzRef.get)
    return false
  else if bIdx == 2 then -- LIVE <-> COLORBARS
    let curPat ← patFlagsRef.get
    let nextPat : UInt32 := curPat ^^^ 2
    patFlagsRef.set nextPat
    let patMode : UInt32 := if (nextPat &&& 2) != 0 then 2 else 0
    if ← qemuSimRef.get then
      let (vpX, vpY, vpW, vpH) := vpRect fb
      drawSimViewport fb vpX vpY vpW vpH (← sensorSelRef.get) nextPat
      drawChrome fb true
      return false
    let curSel ← sensorSelRef.get
    let _ ←
      if isStallion then CameraSensor.setPatternStallion curSel patMode
      else if curSel == 1 || curSel == 2 then CameraSensor.setPattern8 curSel patMode
      else CameraSensor.setPattern curSel patMode
    drawChrome fb (← lastNzRef.get)
    return false
  else if bIdx == 3 then -- EXIT
    stopPipeline
    viewOpenRef.set false
    Oled.fillRect fb 0 Oled.trustedTopY fb.width (fb.height - Oled.trustedTopY) Oled.colBlack
    return true -- caller re-renders EL1 FB UI
  return false

def usbDiagAndCaptureStats (isStallion : Bool) (scratchBase : UInt64) (faults : UInt64) : BaseIO String := do
  if isStallion then
    let rep ← CameraHw.probeStallionSensors
    let s1 ← startPipeline true 1 0x00
    let (v1, mn1, mx1, m1, sd1, nz1, t1, _) ← analyzeRaw10Stats scratchBase
    let pf1 ← CameraCsis.camCsisPollFrame 6
    let wd1 ← CameraCsis.camCsisWdmaStatus 6
    stopPipeline
    let s2 ← startPipeline true 2 0x00
    let (v2, mn2, mx2, m2, sd2, nz2, t2, _) ← analyzeRaw10Stats scratchBase
    let pf2 ← CameraCsis.camCsisPollFrame 1
    let wd2 ← CameraCsis.camCsisWdmaStatus 1
    stopPipeline
    return rep ++
      "  " ++ s1 ++
      "  FRONT_1080P: var=" ++ (if v1 then "1" else "0") ++
      " min=" ++ Nat.repr mn1.toNat ++ " max=" ++ Nat.repr mx1.toNat ++
      " mean_x100=" ++ Nat.repr m1.toNat ++ " std_x100=" ++ Nat.repr sd1.toNat ++
      " nz=" ++ Nat.repr nz1.toNat ++ "/" ++ Nat.repr t1.toNat ++
      " pf=" ++ Console.hex64Str pf1 ++ " wd=" ++ Console.hex64Str wd1 ++ "\n" ++
      "  " ++ s2 ++
      "  UW_1080P:    var=" ++ (if v2 then "1" else "0") ++
      " min=" ++ Nat.repr mn2.toNat ++ " max=" ++ Nat.repr mx2.toNat ++
      " mean_x100=" ++ Nat.repr m2.toNat ++ " std_x100=" ++ Nat.repr sd2.toNat ++
      " nz=" ++ Nat.repr nz2.toNat ++ "/" ++ Nat.repr t2.toNat ++
      " pf=" ++ Console.hex64Str pf2 ++ " wd=" ++ Console.hex64Str wd2 ++
      " faults=" ++ Nat.repr faults.toNat ++ "\n"
  let wasLive ← liveOnRef.get
  let s ←
    if !wasLive then
      startPipeline isStallion (← sensorSelRef.get) (← patFlagsRef.get)
    else
      pure ""
  let (hasVar, mn, mx, mean100, std100, nz, tot, pspan) ← analyzeRaw10Stats scratchBase
  let pf ← CameraCsis.camCsisPollFrame (← csisPortRef.get)
  let wd ← CameraCsis.camCsisWdmaStatus (← csisPortRef.get)
  if !wasLive && !(← viewOpenRef.get) then
    stopPipeline
  return s ++
    "CAM STATS: sel=" ++ Nat.repr (← sensorSelRef.get).toNat ++
    " port=" ++ Nat.repr (← csisPortRef.get).toNat ++
    " hasVar=" ++ (if hasVar then "1" else "0") ++
    " min=" ++ Nat.repr mn.toNat ++
    " max=" ++ Nat.repr mx.toNat ++
    " mean_x100=" ++ Nat.repr mean100.toNat ++
    " std_x100=" ++ Nat.repr std100.toNat ++
    " nz=" ++ Nat.repr nz.toNat ++ "/" ++ Nat.repr tot.toNat ++
    " pspan=" ++ Nat.repr pspan.toNat ++
    " pf=" ++ Console.hex64Str pf ++
    " wd=" ++ Console.hex64Str wd ++
    " faults=" ++ Nat.repr faults.toNat ++ "\n"

def usbCaptureRgb24Frame (fb : @& Hal.FbSurface) (isStallion : Bool) (scratchBase faults : UInt64) (subcmd : UInt8) :
    BaseIO (String × Option (UInt64 × UInt64)) := do
  if subcmd == 2 || subcmd == 3 then
    let targetSel : UInt32 := if subcmd == 3 then 1 else 2
    stopPipeline
    sensorSelRef.set targetSel
    let msg ← enterViewfinder fb isStallion scratchBase
    return (msg, none)
  if subcmd == 4 then
    stopPipeline
    let nextSel := nextSensorSel isStallion (← sensorSelRef.get)
    let msg ← startPipeline isStallion nextSel (← patFlagsRef.get)
    if ← viewOpenRef.get then drawChrome fb (← lastNzRef.get)
    return (msg, none)
  if subcmd == 5 then
    stopPipeline
    viewOpenRef.set false
    return ("CAM EXIT: powered off\n", none)
  if subcmd == 0x10 then
    let rep ← CameraHw.probeStallionSensors
    let regs ← CameraSensor.probeS5kGn8Regs
    return (rep ++ regs, none)
  if subcmd == 0x11 || subcmd == 0x12 || subcmd == 0x13 then
    stopPipeline
    let _ ← CameraHw.acpmEnableRailsStallion
    let _ ← CameraHw.slg51002InitStallionAll
    let _ ← CameraHw.probeSensorsStallionAll
    let _ ← CameraSensor.enableMclk 0
    let _ ← CameraCsis.camCsisPowerOn
    let _ ← armS2mpu
    let gFact ← CameraSensor.startS5kGn8FactoryStream 2
    Hal.delayMs 30
    let msg ←
      if subcmd == 0x11 then do
        let d03 ← CameraCsis.camCsisScanAll9 0
        pure ("GN8_FACT strm=" ++ Console.hex64Str gFact ++ " dphy03=" ++ Console.hex64Str d03 ++ "\n")
      else if subcmd == 0x12 then do
        let d47 ← CameraCsis.camCsisScanAll9 4
        let d8  ← CameraCsis.camCsisScanAll9 8
        pure ("GN8_FACT strm=" ++ Console.hex64Str gFact ++
          " dphy47=" ++ Console.hex64Str d47 ++ " dphy8=" ++ Console.hex64Str d8 ++ "\n")
      else do
        let c03 ← CameraCsis.camCsisScanAll9Cphy 0
        let c47 ← CameraCsis.camCsisScanAll9Cphy 4
        let c8  ← CameraCsis.camCsisScanAll9Cphy 8
        pure ("GN8_FACT strm=" ++ Console.hex64Str gFact ++
          " cphy=(" ++ Console.hex64Str c03 ++ "," ++ Console.hex64Str c47 ++ "," ++ Console.hex64Str c8 ++ ")\n")
    let _ ← CameraSensor.stopStreamFor isStallion 0
    let _ ← CameraCsis.camCsisPowerOff
    return (msg, none)
  if subcmd == 0x14 then
    stopPipeline
    let s0 ← startPipeline isStallion 0 0x02
    let (v0, mn0, mx0, m0, sd0, nz0, t0, _) ← analyzeRaw10Stats scratchBase
    let pf0 ← CameraCsis.camCsisPollFrame 0
    let wd0 ← CameraCsis.camCsisWdmaStatus 0
    let dg0 ← CameraCsis.camCsisDiagPort 0
    stopPipeline
    return (s0 ++
      "MAIN_1080P: var=" ++ (if v0 then "1" else "0") ++
      " min=" ++ Nat.repr mn0.toNat ++ " max=" ++ Nat.repr mx0.toNat ++
      " mean_x100=" ++ Nat.repr m0.toNat ++ " std_x100=" ++ Nat.repr sd0.toNat ++
      " nz=" ++ Nat.repr nz0.toNat ++ "/" ++ Nat.repr t0.toNat ++
      " pf=" ++ Console.hex64Str pf0 ++ " wd=" ++ Console.hex64Str wd0 ++
      " dg=" ++ Console.hex64Str dg0 ++ " faults=" ++ Nat.repr faults.toNat ++ "\n", none)
  if subcmd == 0x15 then
    stopPipeline
    let s0 ← startPipeline isStallion 0 0x02
    let mut swpOut := s0
    for idx in [:6] do
      let hs : UInt32 := 12 + idx.toUInt32 * 4
      let d ← CameraCsis.camCsisDphySetSettle 0 hs 1 1920 1080
      let _ ← CameraCsis.camCsisWdmaArm 0 1920 1080 camDmaBase
      Hal.delayMs 50
      let w ← CameraCsis.camCsisWdmaStatus 0
      let (_, _, _, _, _, nzs, _, _) ← analyzeRaw10Stats scratchBase
      swpOut := swpOut ++ "  GN8_SWP hs=" ++ Nat.repr hs.toNat ++
        " diag=" ++ Console.hex64Str d ++ " wd=" ++ Console.hex64Str w ++
        " nz=" ++ Nat.repr nzs.toNat ++ "/4332\n"
    stopPipeline
    return (swpOut, none)

  let sel : UInt32 := if subcmd == 7 then 0 else if subcmd == 1 then 1 else 2
  let pat ← patFlagsRef.get
  if !(← liveOnRef.get) || (← sensorSelRef.get) != sel then
    stopPipeline
    let _ ← startPipeline isStallion sel pat
  let port ← csisPortRef.get
  let _ ← CameraCsis.camCsisPollFrame port
  let _ ← pollAndFlipWdma port
  let (hasVar, mn, mx, mean100, std100, nz, tot, pspan) ← analyzeRaw10Stats scratchBase
  let (vpX, vpY, _, vpH) := vpRect fb
  debayer1080pFrame fb vpX vpY (sel == 1) ((pat &&& 2) != 0) true pspan (scratchBase + 0x7180)
  if ← viewOpenRef.get then
    Oled.flushRows fb.fbBase fb.stride vpY vpH
    drawChrome fb hasVar
  else
    stopPipeline
  let rgbBytes : UInt64 := 304 * 228 * 3
  let hdr :=
    "CAM FRAME: ok=" ++ (if hasVar && nz > 0 then "1" else "0") ++
    " sel=" ++ Nat.repr sel.toNat ++
    " port=" ++ Nat.repr port.toNat ++
    " w=304 h=228 fmt=RGB24 bytes=" ++ Nat.repr rgbBytes.toNat ++
    " min=" ++ Nat.repr mn.toNat ++
    " max=" ++ Nat.repr mx.toNat ++
    " mean_x100=" ++ Nat.repr mean100.toNat ++
    " std_x100=" ++ Nat.repr std100.toNat ++
    " nz=" ++ Nat.repr nz.toNat ++ "/" ++ Nat.repr tot.toNat ++
    " faults=" ++ Nat.repr faults.toNat ++ "\n<DATA>"
  return (hdr, some (camDumpRgbPa, rgbBytes))

end Camera

end SiloEl2
