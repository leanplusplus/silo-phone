import SiloEl1.Hal
import SiloEl1.Fb
import SiloEl1.SelfTest

/-! Pure Lean 4 Zero-C Silo Vault App (`dev.silo.vault` -> `vault_el1.img`, tag `SVAULT01`). -/

namespace SiloEl1
namespace Vault

private def renderVault (s : Fb.Surface) (flags pack70 : UInt64) : BaseIO Unit := do
  let lockdown := (flags &&& 1) != 0
  let s2Modem := (pack70 >>> 32) &&& 0xF
  let s2Wifi  := (pack70 >>> 36) &&& 0xF
  let s2Cam   := (pack70 >>> 40) &&& 0xF
  let s2Usb   := (pack70 >>> 44) &&& 0xF
  let s2Disp  := (pack70 >>> 48) &&& 0xF

  let gates : Array UInt64 := #[s2Modem, s2Wifi, s2Cam, s2Usb, s2Disp]
  let mut nDeny : Nat := 0
  let mut nCaged : Nat := 0
  for g in gates do
    if g == 0 then nDeny := nDeny + 1
    else if g == 1 then nCaged := nCaged + 1
  let gateSum := Nat.repr nDeny ++ " Locked / " ++ Nat.repr nCaged ++ " Caged"

  let padX : UInt64 := if s.width >= 1200 then 48 else 36
  let cardW : UInt64 := s.width - padX * 2
  let rowH : UInt64 := if s.height >= 2600 then 88 else 76
  let btnPad : UInt64 := 28
  let btnW : UInt64 := cardW - btnPad * 2
  let btnH : UInt64 := if s.height >= 2600 then 124 else 106
  let hdrScale : UInt64 := 3
  let rowScale : UInt64 := if s.width >= 1200 then 3 else 2
  let lblScale : UInt64 := if s.width >= 1200 then 4 else 3

  Fb.clearCanvas s Fb.colBg
  Fb.resetHitTable s

  let mut y ← Fb.drawHeaderBar s padX "Vault" true "ZERO-C EL1"

  -- Section 1: Security & Key Vault
  Fb.drawText s (padX + 8) y hdrScale "Security & Key Vault" Fb.colMuted
  y := y + 8 * hdrScale + 18
  let sec1H := rowH * 6 + 32
  Fb.drawCard s padX y cardW sec1H 28 Fb.colCardBg Fb.colCardBorder
  let mut ry := y + 16
  Fb.drawLabeledRow s padX ry cardW rowH "Shield"
    (if lockdown then "Lockdown OK (Enforced)" else "Standard")
    (if lockdown then Fb.colGreen else Fb.colWhite) rowScale
  ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40)
  Fb.drawLabeledRow s padX ry cardW rowH "Key Store" "EL2 VaultStore + KeyMint" Fb.colWhite rowScale
  ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40)
  Fb.drawLabeledRow s padX ry cardW rowH "BFU / PIN Gate" "Armed (Zeroized on Lock)" Fb.colCyan rowScale
  ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40)
  Fb.drawLabeledRow s padX ry cardW rowH "EL1 Cage" "64 MiB Stage-2 Disjoint" Fb.colWhite rowScale
  ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40)
  Fb.drawLabeledRow s padX ry cardW rowH "App Isolation" "Manifest + RAM Wipe" Fb.colWhite rowScale
  ry := ry + rowH
  Fb.drawDivider s (padX + 20) ry (cardW - 40)
  Fb.drawLabeledRow s padX ry cardW rowH "S2MPU Summary" gateSum Fb.colCyan rowScale
  y := y + sec1H + 14
  Fb.drawText s (padX + 8) y 2 "Keys & session secrets never enter EL1; details in Settings" Fb.colSubtle
  y := y + 16 + 40

  -- Section 2: Session
  Fb.drawText s (padX + 8) y hdrScale "Session" Fb.colMuted
  y := y + 8 * hdrScale + 18
  let sec2H := btnPad * 2 + btnH
  Fb.drawCard s padX y cardW sec2H 28 Fb.colCardBg Fb.colCardBorder
  Fb.drawButton s (padX + btnPad) (y + btnPad) btnW btnH "Lock Device" 2 12 0 lblScale
  y := y + sec2H + 14
  Fb.drawText s (padX + 8) y 2 "Zero active session and return to BFU Lock" Fb.colSubtle
  Fb.setContentBottom s (y + 40)

private def runInteractive (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  let evType ← Hal.shmRd64 sharedBase 65
  let evX    ← Hal.shmRd64 sharedBase 66
  let evY    ← Hal.shmRd64 sharedBase 67
  let flags  ← Hal.shmRd64 sharedBase 68
  let pack70 ← Hal.shmRd64 sharedBase 70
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
    if a == Fb.actBackLocal then
      actId := 27
    else
      actId := a
      actArg := b
  else if evType == 3 && evX > 0 then
    let k0 ← Hal.rd8 (sharedBase + 73 * 8)
    if k0 == 0x1B then
      actId := 27

  if (evType == 1 || evType == 3) && actId != 0 then
    Fb.submitActionOnly sharedBase s 3 actId actArg
    return ()

  renderVault s flags pack70
  Fb.submitInteractiveFrame sharedBase s 3 actId actArg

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
  return ok

@[export silo_el1_app_main]
def appMain (secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  if (← Hal.shmRd64 sharedBase 64) == 1 then
    runInteractive sharedBase guestBase guestLimit
  else
    SelfTest.runAll secretAddr sharedBase guestBase guestLimit testCaps (fun s => renderVault s 0 0)

end Vault
end SiloEl1
