import SiloEl2.VaultScreen
import SiloEl2.GuestProbe
import SiloEl2.CrashDump
import SiloEl2.Btc.SignerTest

/-! # SiloEl2.VaultScreenTest — the vault's screen, with a finger and a hostile Media guest

The loop is the one the phone runs. A script plays the finger, the clock and the rest of the phone. While the screen
is up, code inside Media (`GuestProbe`) tries to get at it. This runs in QEMU only. -/

namespace SiloEl2
namespace VaultScreenTest
open Btc VaultScreen Signer SignerTest

/-- What the finger does at turn `n` of the loop. A turn takes 10 ms of the script's own time. -/
abbrev Script := Nat → Finger

def touches (at_ : Nat) (place : Screen.Rect) (lift : Nat := 1) : Script := fun n =>
  if n == at_ then .down (place.x + 20).toUInt32 (place.y + 20).toUInt32
  else if n == at_ + lift then .up
  else .same

/-- The loop ends at turn 400 at the latest: then a key of the phone is pressed. `during` runs in each turn. -/
def phone (script : Script) (during : Nat → BaseIO Bool := fun _ => pure false) : BaseIO Phone := do
  let turn ← IO.mkRef 0
  return {
    now := return 1000000 + 10 * (← turn.get).toUInt64
    finger := fun _ => return script (← turn.get)
    interrupted := do
      let n ← turn.get
      turn.set (n + 1)
      let stop ← during (n + 1)
      return stop || n >= 400
    pause := pure () }

/-- Asks to show the words of the wallet `abandon … about`, and lets the script answer. -/
def answered (fb : @& Hal.FbSurface) (script : Script) (good : Answer → Bool) (fingerDown : Bool := false)
    (during : Nat → BaseIO Bool := fun _ => pure false) : BaseIO Bool := do
  let _ ← withAbout ()
  let ticket ← ticketOf showWords
  let shown ← VaultScreen.run true fb (← phone script during) fingerDown
  return shown && (← answers ticket good) && !(← Oled.vaultIsUp)

/-! ## Which touch counts -/

def touchOk (fb : @& Hal.FbSurface) : BaseIO Bool := do
  let z := Screen.sizeOf fb
  let yes := Screen.approveRect z
  let no := Screen.declineRect z
  all [
    answered fb (touches 100 yes) isApproved,
    answered fb (touches 100 no) isDeclined,
    -- too early, even if the finger is lifted late: declined in the end, by the key
    answered fb (touches 50 yes) isDeclined,
    answered fb (touches 60 yes (lift := 60)) isDeclined,
    -- down on one button, up on the other
    answered fb (fun n => if n == 101 then touches 101 no 1 n else touches 100 yes 2 n) isDeclined,
    -- from beside the buttons onto one
    answered fb (fun n => if n == 100 then .down 5 5 else touches 101 yes 1 n) isDeclined,
    -- the finger was there before the page
    answered fb (touches 100 yes) isDeclined (fingerDown := true),
    -- and counts again once it was lifted
    answered fb (fun n => if n == 5 then .up else touches 100 yes 1 n) isApproved (fingerDown := true)]

/-- More payments than one page holds: `Approve` is on the last page only, and each page has to settle. -/
def pagesOk (fb : @& Hal.FbSurface) : BaseIO Bool := do
  let z := Screen.sizeOf fb
  let paying : Request := { request () with
    outputs := [TxTest.pay 20000, TxTest.pay 20001, TxTest.pay 20002, ⟨.change 4, 48000⟩] }
  let ask (script : Script) (good : Answer → Bool) : BaseIO Bool := do
    let _ ← withAbout ()
    let ticket ← ticketOf (sign paying)
    let _ ← VaultScreen.run true fb (← phone script) false
    answers ticket good
  let next := Screen.nextRect z
  let yes := Screen.approveRect z
  let first (scripts : List Script) : Script := fun n =>
    match scripts.find? (fun s => match s n with | .same => false | _ => true) with
    | some s => s n
    | none => .same
  let isSigned : Answer → Bool | .signed _ => true | _ => false
  all [
    ask (first [touches 100 next, touches 200 next, touches 300 yes]) isSigned,
    ask (first [touches 100 next, touches 200 yes]) isDeclined,
    ask (first [touches 100 next, touches 110 next, touches 300 yes]) isDeclined,
    ask (first [touches 100 next, touches 180 (Screen.backRect z), touches 260 next, touches 340 next]) isDeclined]

/-! ## Who else can see it -/

/-- Every byte that the display could show is black. -/
def isBlack (fb : @& Hal.FbSurface) : BaseIO Bool := do
  for i in [:(fb.stride.toUInt64 * fb.height.toUInt64 / 4).toNat] do
    let pixel ← Hal.rd32 (fb.fbBase + i.toUInt64 * 4)
    if (pixel &&& 0xFFFFFF) != 0 then return false
  return true

def picture (fb : @& Hal.FbSurface) : BaseIO UInt64 :=
  Hal.fnv1a64Mem fb.fbBase (fb.stride.toUInt64 * fb.height.toUInt64).toNat

/-- In both buffers: the top band, the first row below it, the middle and the last row. -/
def places (fb : @& Hal.FbSurface) : List UInt64 :=
  let row (y : UInt32) := y.toUInt64 * fb.stride.toUInt64 + 64
  let rows := [row 4, row Oled.trustedTopY, row (fb.height / 2), row (fb.height - 1)]
  rows.map (fb.fbBase + ·) ++ rows.map (ServiceManager.qemuFbBackBase + ·)

def seclusionOk (sharedBase : UInt64) (fb : @& Hal.FbSurface) (stRef : IO.Ref Stage2.TrapState)
    (media : ServiceManager.StagedService) : BaseIO Bool := do
  let read (place : UInt64) : BaseIO Bool :=
    return (← GuestProbe.readThenWrite media stRef place 0) != GuestProbe.refused
  -- The worst moment: Media is just swapping buffers.
  let swapping ← Oled.initDualScanout ServiceManager.vmidMedia fb.fbBase ServiceManager.qemuFbBackBase fb.width
    fb.height fb.stride sharedBase Stage2.flipScanoutPerms
  let couldRead ← all ((places fb).map read)
  -- The flag alone stops the swap, in the moment before Media has lost the buffers.
  let swap (back : UInt64) : BaseIO Bool :=
    return (← GuestProbe.call media stRef Stage2.hvcFbFlip back 0x00C80064) != 0xFFFFFFFFFFFFFFFF
  Oled.vaultSurfaceRef.set (some
    { fbBase := fb.fbBase, width := fb.width, height := fb.height, stride := fb.stride, maxBytes := fb.maxBytes })
  let stopped := !(← swap 1)
  Oled.vaultSurfaceRef.set none
  let flagOk ← all [pure stopped, swap 1, swap 0]
  let walls : IO.Ref Bool ← IO.mkRef false
  let quiet : IO.Ref Bool ← IO.mkRef false
  let during (n : Nat) : BaseIO Bool := do
    if n != 1 then return false
    let before ← picture fb
    let hidden ← all ((places fb).map (GuestProbe.cannotTouch media stRef))
    let flip ← GuestProbe.call media stRef Stage2.hvcFbFlip 1 0x00C80064
    let submit ← GuestProbe.call media stRef Stage2.hvcFbSubmit 1 152
    let again ← Oled.initDualScanout ServiceManager.vmidMedia fb.fbBase ServiceManager.qemuFbBackBase fb.width
      fb.height fb.stride sharedBase Stage2.flipScanoutPerms
    walls.set (hidden && flip == 0xFFFFFFFFFFFFFFFF && submit == 0xFFFFFFFFFFFFFFFF && !again)
    -- all else in EL2 that draws
    Oled.drawTrustedTopBar fb "X" true true 0
    Oled.drawTrustedProgressBar fb "X" "X" 50
    Oled.drawBeeperNotifBar fb "X" "X" "X" 1
    Oled.setCameraPrivacyBadge true
    Oled.setCameraPrivacyBadge false
    CameraRing.drawTrustedPrivacyIndicator fb
    Oled.drawBootDashboard fb "X" true true 0 0 0 0 "X"
    Oled.drawTouchFeedback fb 500 1400 1
    Oled.blankScreen fb
    let app ← Oled.compositeEl1Fb fb ServiceManager.qemuFbBackBase 152 fb.width fb.height
    quiet.set ((← picture fb) == before && !app && !(← isBlack fb))
    return false
  let done ← answered fb (touches 100 (Screen.approveRect (Screen.sizeOf fb))) isApproved (during := during)
  -- afterwards nothing is left, and Media can do its work again
  all [pure (swapping && couldRead && flagOk), walls.get, quiet.get, pure done, isBlack fb, all ((places fb).map read)]

/-- A crash while the words are up leaves a black screen and says nothing of what the registers held. -/
def crashOk (fb : @& Hal.FbSurface) : BaseIO Bool := do
  let wiped : IO.Ref Bool ← IO.mkRef false
  let during (_ : Nat) : BaseIO Bool := do
    let drawn := !(← isBlack fb)
    let wasUp ← CrashDump.wipeVaultScreen
    wiped.set (drawn && wasUp && (← isBlack fb) && !(← CrashDump.wipeVaultScreen))
    return true
  let done ← answered fb (fun _ => .same) isDeclined (during := during)
  let frame : CrashDump.CrashFrame := { (default : CrashDump.CrashFrame) with
    x := Array.replicate 31 7, stackWords := #[7, 7] }
  let bare := frame.withoutData
  return done && (← wiped.get) && bare.x == (Array.replicate 30 0).push 7 && bare.stackWords.isEmpty

/-! ## What ends it -/

def endsOk (fb : @& Hal.FbSurface) : BaseIO Bool := do
  let never : Script := fun _ => .same
  let keyPressed (n : Nat) : BaseIO Bool := return n == 20
  let later (n : Nat) : BaseIO Bool := do
    if n == 20 then happen (.time ((← Hal.timeMs) + patience))
    return false
  let elsewhere (n : Nat) : BaseIO Bool := do
    if n == 20 then CapBroker.clearActiveManifest
    return false
  if !(← all [answered fb never isDeclined (during := keyPressed), answered fb never isDeclined (during := later),
    answered fb never isDeclined (during := elsewhere)]) then return false
  -- nothing asked: nothing shown
  if ← VaultScreen.run true fb (← phone never) false then return false
  -- a screen on which the request does not fit: it fails, and nobody was asked
  let some small := Hal.mintFbSurface? fb.fbBase 1080 700 4320 (700 * 4320) | return false
  let _ ← withAbout ()
  let ticket ← ticketOf showWords
  if ← VaultScreen.run true small (← phone never) false then return false
  all [answers ticket (fun | .failed .notShown => true | _ => false), return !(← Oled.vaultIsUp)]

def selfTest (isStallion : Bool) (scratchBase arenaBase sharedBase : UInt64) (fb : @& Hal.FbSurface)
    (stRef : IO.Ref Stage2.TrapState) : BaseIO Bool := do
  let staged ← ServiceManager.initAndStageAll true isStallion scratchBase arenaBase sharedBase fb
  let media := (← ServiceManager.mgrStateRef.get).media
  let failed ← SignerTest.firstFailure [
    ("staging", fun _ => pure staged), ("touch", fun _ => touchOk fb), ("pages", fun _ => pagesOk fb),
    ("seclusion", fun _ => seclusionOk sharedBase fb stRef media), ("crash", fun _ => crashOk fb),
    ("ends", fun _ => endsOk fb)]
  Oled.disableDualScanout
  Hal.wr64 (sharedBase + 704) 0
  Hal.dcacheCivac (sharedBase + 704) 64
  Scheduler.resetAllVcpus
  Stage2.installStage2Vmid 0
  Stage2.resetSharedAndSentinel sharedBase (arenaBase + Stage2.arenaGuestOff)
  CapBroker.initControlRings sharedBase
  Console.println scratchBase ("QEMU VaultScreen : " ++ match failed with
    | some name => "FAIL " ++ name
    | none => "PASS")
  return failed.isNone

end VaultScreenTest
end SiloEl2
