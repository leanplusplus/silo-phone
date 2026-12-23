import SiloEl1.Hal
import SiloEl1.Fb
import SiloEl1.SelfTest

/-! Pure Lean 4 Zero-C Silo Home Launcher (`dev.silo.launcher` -> `pixel_el1_fb.img`). -/

namespace SiloEl1
namespace Launcher

private def renderLauncher (s : Fb.Surface) (flags pack71 : UInt64) : BaseIO Unit := do
  let lockdown := (flags &&& 1) != 0
  let airplane := ((flags >>> 1) &&& 1) != 0
  let wifiRdy  := ((flags >>> 5) &&& 1) != 0
  let sipOk    := ((flags >>> 7) &&& 1) != 0
  let inCall   := ((flags >>> 8) &&& 1) != 0
  let callSt   := (flags >>> 9) &&& 0x7
  let unread   := (flags >>> 16) &&& 0xFF
  let camShots := pack71 &&& 0xFFF

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let btnPad : UInt64 := 28
  let btnW : UInt64 := cardW - btnPad * 2
  let btnH : UInt64 := if s.height >= 2600 then 124 else 104
  let btnGap : UInt64 := 22
  let hdrScale : UInt64 := 3
  let lblScale : UInt64 := if s.width >= 1200 then 4 else 3
  let ftrScale : UInt64 := 2

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s

  let mut y ← Fb.drawHeaderBar s padX "Silo" false "ZERO-C LEAN-SILICON EL1"

  -- Section 1: Communications (Phone, Beeper)
  Fb.drawText s (padX + 8) y hdrScale "Communications" Fb.colMuted
  y := y + 8 * hdrScale + 18
  let sec1H := btnPad * 2 + btnH * 2 + btnGap
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let phoneLbl :=
    if callSt == 5 then "Phone - Incoming"
    else if inCall then "Phone - Active Call"
    else if sipOk then "Phone - SIP OK"
    else "Phone"
  let phoneStyle : UInt8 := if callSt == 5 || inCall then 1 else 0
  Fb.drawButton s (padX + btnPad) (y + btnPad) btnW btnH phoneLbl phoneStyle 29 0 lblScale
  let beeperLbl :=
    if unread > 0 then "Beeper (" ++ Nat.repr unread.toNat ++ ")"
    else "Beeper"
  let beeperStyle : UInt8 := if unread > 0 then 1 else 0
  Fb.drawButton s (padX + btnPad) (y + btnPad + btnH + btnGap) btnW btnH beeperLbl beeperStyle 30 0 lblScale
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y ftrScale "Isolated voice & messaging apps" Fb.colSubtle
  y := y + 8 * ftrScale + 36

  -- Section 2: Encrypted Apps (MailVault, Winnow)
  Fb.drawText s (padX + 8) y hdrScale "Encrypted Apps" Fb.colMuted
  y := y + 8 * hdrScale + 18
  let sec2H := btnPad * 2 + btnH * 2 + btnGap
  Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
  Fb.drawButton s (padX + btnPad) (y + btnPad) btnW btnH "MailVault" 1 28 0 lblScale
  Fb.drawButton s (padX + btnPad) (y + btnPad + btnH + btnGap) btnW btnH "Winnow" 1 26 0 lblScale
  y := y + sec2H + 14
  Fb.drawText s (padX + 8) y ftrScale "Standalone P-256 & Signet EL1 enclaves" Fb.colSubtle
  y := y + 8 * ftrScale + 36

  -- Section 3: Device & System (Camera, Vault, Settings)
  Fb.drawText s (padX + 8) y hdrScale "Device & System" Fb.colMuted
  y := y + 8 * hdrScale + 18
  let sec3H := btnPad * 2 + btnH * 3 + btnGap * 2
  Fb.drawCard s padX y cardW sec3H 28 Fb.colCardBg Fb.colCardBorder
  let camLbl :=
    if camShots > 0 then "Camera (" ++ Nat.repr camShots.toNat ++ " shots)"
    else "Camera"
  let vaultLbl := if lockdown then "Vault - Shield OK" else "Vault - Standard"
  let setLbl :=
    if airplane then "Settings - Airplane"
    else if wifiRdy then "Settings - Wi-Fi OK"
    else "Settings"
  Fb.drawButton s (padX + btnPad) (y + btnPad) btnW btnH camLbl 0 11 2 lblScale
  Fb.drawButton s (padX + btnPad) (y + btnPad + btnH + btnGap) btnW btnH vaultLbl 0 31 0 lblScale
  Fb.drawButton s (padX + btnPad) (y + btnPad + (btnH + btnGap) * 2) btnW btnH setLbl 0 32 0 lblScale
  y := y + sec3H + 14
  Fb.drawText s (padX + 8) y ftrScale "Each app runs in a RAM-wiped, manifest-gated EL1 cage" Fb.colSubtle
  Fb.setContentBottom s (y + 40)

private def runInteractive (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let evType ← Hal.shmRd64 sharedBase 65
  let evX    ← Hal.shmRd64 sharedBase 66
  let evY    ← Hal.shmRd64 sharedBase 67
  let flags  ← Hal.shmRd64 sharedBase 68
  let pack71 ← Hal.shmRd64 sharedBase 71
  let (w, h) ← Fb.readViewport sharedBase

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
    actId := a
    actArg := b

  if (evType == 1 || evType == 3) && actId != 0 then
    Fb.submitActionOnly sharedBase s 0 actId actArg
    return ()

  renderLauncher s flags pack71
  Fb.submitInteractiveFrame sharedBase s 0 actId actArg

private def testCaps (sharedBase : UInt64) : BaseIO Bool := do
  let mut ok ← Hal.capExpectContains sharedBase 101 "clock.now" "{}" "\"monoMs\":"
  ok := ok && (← Hal.capExpectContains sharedBase 102 "random.bytes" "{\"count\":16}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 103 "keychain.get" "{\"key\":\"fb_test\"}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 104 "key.create" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 105 "ble.state" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 106 "http.get" "{\"url\":\"https://example.org/\"}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 107 "audio.open" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 108 "camera.list" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 109 "cloudkit.save" "{}" "\"kind\":\"denied\"")
  ok := ok && (← Hal.capExpectContains sharedBase 110 "push.register" "{}" "\"kind\":\"denied\"")
  return ok

@[export silo_el1_app_main]
def appMain (secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  if (← Hal.shmRd64 sharedBase 64) == 1 then
    runInteractive sharedBase guestBase guestLimit
  else
    SelfTest.runAll secretAddr sharedBase guestBase guestLimit testCaps (fun s => renderLauncher s 0 0)

end Launcher
end SiloEl1
