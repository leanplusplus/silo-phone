import SiloEl1.Hal
import SiloEl1.Fb
import SiloEl1.SelfTest

/-! Pure Lean 4 Zero-C Silo Phone App (`dev.silo.phone` -> `phone_el1.img`, tag `SPHONE01`). -/

namespace SiloEl1
namespace Phone

private def actToggleRoute  : UInt64 := 37

private def renderPhone (s : Fb.Surface) (flags dialBcd pack70 pack71 : UInt64) : BaseIO Unit := do
  let cellUp    := ((flags >>> 4) &&& 1) != 0
  let wifiReady := ((flags >>> 5) &&& 1) != 0
  let aocReady  := ((flags >>> 6) &&& 1) != 0
  let sipOk     := ((flags >>> 7) &&& 1) != 0
  let inCall    := ((flags >>> 8) &&& 1) != 0
  let callState := (flags >>> 9) &&& 0x7
  let route     := (flags >>> 13) &&& 1
  let aimsReg   := ((flags >>> 14) &&& 1) != 0
  let imsPdnUp  := ((flags >>> 15) &&& 1) != 0
  let dialLen   := (pack70 &&& 0xFF).toNat
  let elapsed   := ((pack70 >>> 8) &&& 0xFFFF).toNat
  let callErr   := (pack70 >>> 24) &&& 0x7
  let rtpPkts   := (pack71 >>> 32) &&& 0xFFFFFFFF

  let useVolte := route == 1 || (!wifiReady && aimsReg)
  let dialStr := Hal.fmtDialBcd dialBcd dialLen
  let lenStr := Hal.fmtU2 (if dialLen > 15 then 15 else dialLen) ++ "/15"

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 24
  let innerW : UInt64 := cardW - btnPad * 2
  let rowH : UInt64 := if s.height >= 2600 then 84 else 72
  let keyH : UInt64 := if s.height >= 2600 then 148 else 124
  let keyGap : UInt64 := 18
  let hdrScale : UInt64 := 3
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2
  let lblScale : UInt64 := if s.width >= 1200 then 4 else 3

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s

  let mut y ← Fb.drawHeaderBar s padX "Phone" true "ZERO-C EL1"

  -- Section 1: Dialer / Live Call Status
  Fb.drawText s (padX + 8) y hdrScale "Dialer" Fb.colMuted
  y := y + 8 * hdrScale + 18

  let routeLbl :=
    if route == 1 then "Route: 5G VoLTE (AIMS)"
    else if !wifiReady && cellUp then "Route: 5G LTE SIP/RTP"
    else "Route: WI-FI 7 SIP/RTP"
  let activeOrIncoming := inCall || callState == 5

  if activeOrIncoming then
    let stStr :=
      if callState == 5 then "Incoming Call"
      else if callState == 1 then "Dialing"
      else if callState == 2 then "Ringing"
      else "Active Call"
    let callBtnH : UInt64 := if s.height >= 2600 then 116 else 98
    let secH := btnPad * 2 + 86 + rowH * 4 + 24 + callBtnH
    Fb.drawCard s padX y cardW secH 28 Fb.colCardBg Fb.colCardBorder
    let mut ry := y + btnPad
    Fb.drawButton s (padX + btnPad) ry innerW 76 routeLbl 0 actToggleRoute 0 rowScale
    ry := ry + 86
    Fb.drawLabeledRow s padX ry cardW rowH "Caller" dialStr Fb.colWhite rowScale
    ry := ry + rowH
    Fb.drawDivider s (padX + 20) ry (cardW - 40)
    Fb.drawLabeledRow s padX ry cardW rowH "Status" stStr Fb.colCyan rowScale
    ry := ry + rowH
    Fb.drawDivider s (padX + 20) ry (cardW - 40)
    Fb.drawLabeledRow s padX ry cardW rowH "Elapsed" (Hal.fmtMmss elapsed) Fb.colGreen rowScale
    ry := ry + rowH
    Fb.drawDivider s (padX + 20) ry (cardW - 40)
    if useVolte then
      let vAudStr := if aocReady then "5G VoLTE (AoC)" else "5G VoLTE (AIMS)"
      Fb.drawLabeledRow s padX ry cardW rowH "Voice" vAudStr Fb.colGreen rowScale
    else
      Fb.drawLabeledRow s padX ry cardW rowH "RTP" (Nat.repr rtpPkts.toNat ++ " pkts") Fb.colWhite rowScale
    ry := ry + rowH + 20
    if callState == 5 then
      let halfW := (innerW - keyGap) / 2
      Fb.drawButton s (padX + btnPad) ry halfW callBtnH "ANSWER" 1 19 0 lblScale
      Fb.drawButton s (padX + btnPad + halfW + keyGap) ry halfW callBtnH "DECLINE" 2 20 0 lblScale
    else
      Fb.drawButton s (padX + btnPad) ry innerW callBtnH "END CALL" 2 20 0 lblScale
    y := y + secH + 14
  else
    let dialBoxH : UInt64 := if s.height >= 2600 then 104 else 88
    let secH := btnPad * 2 + 86 + dialBoxH + rowH * 2 + 16
    Fb.drawCard s padX y cardW secH 28 Fb.colCardBg Fb.colCardBorder
    let mut ry := y + btnPad
    Fb.drawButton s (padX + btnPad) ry innerW 76 routeLbl 0 actToggleRoute 0 rowScale
    ry := ry + 86
    Fb.drawCard s (padX + btnPad) ry innerW dialBoxH 18 Fb.colInputBg Fb.colCardBorder
    Fb.drawTextCentered s (padX + btnPad) ry innerW dialBoxH (if s.width >= 1200 then 5 else 4) dialStr Fb.colWhite
    ry := ry + dialBoxH + 12
    Fb.drawLabeledRow s padX ry cardW rowH "Length" lenStr Fb.colMuted rowScale
    ry := ry + rowH
    Fb.drawDivider s (padX + 20) ry (cardW - 40)
    if route == 1 || (!wifiReady && (aimsReg || imsPdnUp)) then
      let volteStatStr :=
        if callErr == 1 then "Cellular Offline"
        else if callErr == 5 then "VoLTE Dial Failed"
        else if aimsReg then "VoLTE REG OK (Fi)"
        else if cellUp || imsPdnUp then "IMS Connecting..."
        else "Cellular Offline"
      let volteStatCol :=
        if callErr != 0 then Fb.colBtnDestBdr
        else if aimsReg then Fb.colGreen
        else if cellUp || imsPdnUp then Fb.colAmber
        else Fb.colMuted
      Fb.drawLabeledRow s padX ry cardW rowH "VoLTE" volteStatStr volteStatCol rowScale
    else
      let sipStatStr :=
        if callErr == 1 then "No Network (Connect Wi-Fi/5G)"
        else if callErr == 2 then "SIP Trunk Unconfigured"
        else if callErr == 3 then "SIP Gateway Unreachable"
        else if callErr == 4 then "SIP Invite TX Failed"
        else if sipOk && !wifiReady && cellUp then "LTE SIP REG OK"
        else if sipOk then "SIP REG OK"
        else "Standby"
      let sipStatCol :=
        if callErr != 0 then Fb.colBtnDestBdr
        else if sipOk then Fb.colGreen
        else Fb.colAmber
      Fb.drawLabeledRow s padX ry cardW rowH "SIP Status" sipStatStr sipStatCol rowScale
    y := y + secH + 14

  let footer :=
    if useVolte then
      if aocReady then "5G VoLTE (AIMS) AoC cellular voice ready" else "5G VoLTE (AIMS) hardware-isolated voice"
    else
      if aocReady then "AoC PCMU 8K voice channel ready" else "Hardware-isolated voice channel"
  Fb.drawText s (padX + 8) y 2 footer Fb.colSubtle
  y := y + 16 + 32

  -- Section 2: Keypad (3x4 grid)
  Fb.drawText s (padX + 8) y hdrScale "Keypad" Fb.colMuted
  y := y + 8 * hdrScale + 18
  let kCardH := btnPad * 2 + keyH * 4 + keyGap * 3
  Fb.drawCard s padX y cardW kCardH 28 Fb.colCardBg Fb.colCardBorder
  let kw := (innerW - keyGap * 2) / 3
  let kx0 := padX + btnPad
  let kx1 := kx0 + kw + keyGap
  let kx2 := kx1 + kw + keyGap
  let mut ky := y + btnPad
  let keyScale : UInt64 := if s.width >= 1200 then 5 else 4

  -- Row 1: 1 2 3
  Fb.drawButton s kx0 ky kw keyH "1" 0 8 1 keyScale
  Fb.drawButton s kx1 ky kw keyH "2" 0 8 2 keyScale
  Fb.drawButton s kx2 ky kw keyH "3" 0 8 3 keyScale
  ky := ky + keyH + keyGap
  -- Row 2: 4 5 6
  Fb.drawButton s kx0 ky kw keyH "4" 0 8 4 keyScale
  Fb.drawButton s kx1 ky kw keyH "5" 0 8 5 keyScale
  Fb.drawButton s kx2 ky kw keyH "6" 0 8 6 keyScale
  ky := ky + keyH + keyGap
  -- Row 3: 7 8 9
  Fb.drawButton s kx0 ky kw keyH "7" 0 8 7 keyScale
  Fb.drawButton s kx1 ky kw keyH "8" 0 8 8 keyScale
  Fb.drawButton s kx2 ky kw keyH "9" 0 8 9 keyScale
  ky := ky + keyH + keyGap
  -- Row 4: DEL 0 CALL
  let canDial := dialLen > 0 && !inCall && callState != 5
  Fb.drawButton s kx0 ky kw keyH "DEL" (if canDial then 0 else 3) 9 0 lblScale
  Fb.drawButton s kx1 ky kw keyH "0" 0 8 0 keyScale
  Fb.drawButton s kx2 ky kw keyH "CALL" (if canDial then 1 else 3) 10 0 lblScale
  Fb.setContentBottom s (y + kCardH + 40)

private def runInteractive (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let evType  ← Hal.shmRd64 sharedBase 65
  let evX     ← Hal.shmRd64 sharedBase 66
  let evY     ← Hal.shmRd64 sharedBase 67
  let flags   ← Hal.shmRd64 sharedBase 68
  let dialBcd ← Hal.shmRd64 sharedBase 69
  let pack70  ← Hal.shmRd64 sharedBase 70
  let pack71  ← Hal.shmRd64 sharedBase 71
  let (w, h)  ← Fb.readViewport sharedBase

  let mut scrollY ← Fb.getScroll guestBase
  if evType == 2 then
    scrollY ← Fb.applyScrollDelta guestBase h evX
  else if evType == 4 then
    scrollY := 0
    Fb.setScroll guestBase 0

  let s := Fb.mkSurface guestBase w h scrollY
  if s.fbPa + s.fbBytes > guestLimit then
    let _ ← Hal.callHvc 4 0 0 0
    return ()

  let mut actId : UInt64 := 0
  let mut actArg : UInt64 := 0
  if evType == 1 then
    let (a, b) ← Fb.hitTest s evX evY
    if a == Fb.actBackLocal then
      actId := 27
    else
      actId := a
      actArg := b
  else if evType == 3 && evX > 0 then
    let klen := if evX > 32 then 32 else evX.toNat
    let inCall := ((flags >>> 8) &&& 1) != 0
    let callState := (flags >>> 9) &&& 0x7
    let dialLen := (pack70 &&& 0xFF).toNat
    let mut dCnt : UInt64 := 0
    let mut dBcd : UInt64 := 0
    let maxAdd : UInt64 := if dialLen < 15 then (15 - dialLen).toUInt64 else 0
    for i in [:klen] do
      let b ← Hal.rd8 (sharedBase + 73 * 8 + i.toUInt64)
      if b >= 0x30 && b <= 0x39 then
        if dCnt < maxAdd then
          dBcd := (dBcd <<< 4) ||| (b - 0x30).toUInt64
          dCnt := dCnt + 1
    if dCnt == 1 then
      actId := 8
      actArg := dBcd &&& 0xF
    else if dCnt > 1 then
      actId := 36
      actArg := (dCnt <<< 60) ||| (dBcd &&& 0x0FFFFFFFFFFFFFFF)
    else
      let k0 ← Hal.rd8 (sharedBase + 73 * 8)
      if k0 == 0x08 || k0 == 0x7F then
        if dialLen > 0 && !inCall && callState != 5 then actId := 9
      else if k0 == 0x0D || k0 == 0x0A then
        if callState == 5 then actId := 19
        else if dialLen > 0 && !inCall then actId := 10
      else if k0 == 0x1B then
        actId := 27

  if (evType == 1 || evType == 3) && actId != 0 then
    Fb.submitActionOnly sharedBase s 1 actId actArg
    return ()

  renderPhone s flags dialBcd pack70 pack71
  Fb.submitInteractiveFrame sharedBase s 1 actId actArg

private def testCaps (sharedBase : UInt64) : BaseIO Bool := do
  let mut ok ← Hal.capExpectContains sharedBase 101 "clock.now" "{}" "\"monoMs\":"
  ok := ok && (← Hal.capExpectContains sharedBase 102 "ble.state" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 103 "http.get" "{\"url\":\"https://example.org/\"}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 104 "keychain.get" "{\"key\":\"fb_test\"}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 105 "key.create" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 106 "camera.list" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 107 "cloudkit.save" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 108 "push.register" "{}" "\"kind\":\"denied\"")
  return ok

@[export silo_el1_app_main]
def appMain (secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  if (← Hal.shmRd64 sharedBase 64) == 1 then
    runInteractive sharedBase guestBase guestLimit
  else
    SelfTest.runAll secretAddr sharedBase guestBase guestLimit testCaps (fun s => renderPhone s 0 0 0 0)

end Phone
end SiloEl1
