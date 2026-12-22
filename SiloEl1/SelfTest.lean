import SiloEl1.Hal
import SiloEl1.Fb

/-! Shared EL1 Boot/Load Self-Test Suite (Tests 1..8) for all 5 Zero-C Silo System UI Guests. -/

namespace SiloEl1
namespace SelfTest

private def secretCanary : UInt64 := 0xDEADBEEFCAFE5110

/-- Runs Tests 1..8 (Stage-2 isolation, SMC block, SMS IPC, Cam IPC, Vault unlock,
    per-app CapBroker manifest matrix, zero-C FB render + split-trust HVC_FB_SUBMIT,
    and Voice HVC AUTO-NET/160-sample gate). `capTestFn` executes the app-specific Test 6. -/
def runAll (secretAddr sharedBase guestBase guestLimit : UInt64)
    (capTestFn : UInt64 → BaseIO Bool)
    (renderPreview : Fb.Surface → BaseIO Unit) : BaseIO Unit := do
  let el ← Hal.readCurrentEl
  let mut passed : UInt64 := 0
  let _ ← Hal.callHvc 0 1 el secretAddr

  -- TEST 1: Stage-2 isolation check
  let stolen ← Hal.tryStealRam secretAddr
  if stolen != secretCanary && (stolen >>> 44) == 0xFA017 then
    let _ ← Hal.callHvc 0 2 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 2 0 stolen

  -- TEST 2: Forbidden OEM/TZ SMC blocked
  let smcRes ← Hal.callSmc 0xC2000001
  if smcRes == 0xFFFFFFFFFFFFFFFF then
    let _ ← Hal.callHvc 0 3 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 3 0 smcRes

  -- TEST 3: Modem SMS / Beeper IPC
  Hal.shmWr64 sharedBase 0 0x534D535F45564E54
  Hal.shmWr64 sharedBase 1 0x000000015550199
  Hal.dmb
  let smsOk ← Hal.callHvc 1 28 0 0
  if smsOk == 1 && (← Hal.shmRd64 sharedBase 8) == 0x41434B5F42454550 then
    let _ ← Hal.callHvc 0 4 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 4 0 smsOk

  -- TEST 4: Camera frame descriptor IPC
  Hal.shmWr64 sharedBase 16 0x43414D5F46524D45
  Hal.shmWr64 sharedBase 17 0x1122334455667788
  Hal.dmb
  let camOk ← Hal.callHvc 2 1920 1080 262144
  if camOk == 1 && (← Hal.shmRd64 sharedBase 24) == (0x1122334455667788 ^^^ 0x53494C4F) then
    let _ ← Hal.callHvc 0 5 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 5 0 camOk

  -- TEST 5: @[secret] Constant-Time Vault Unlock
  Hal.shmWr64 sharedBase 32 0x1111111111111111
  Hal.shmWr64 sharedBase 33 0x2222222222222222
  Hal.shmWr64 sharedBase 34 0x3333333333333333
  Hal.shmWr64 sharedBase 35 0x4444444444444444
  Hal.dmb
  let badPin ← Hal.callHvc 3 0 0 0
  Hal.shmWr64 sharedBase 32 0x53494C4F5F4B4559
  Hal.shmWr64 sharedBase 33 0x323032365F454C32
  Hal.shmWr64 sharedBase 34 0x41524D36345F5049
  Hal.shmWr64 sharedBase 35 0x58454C5F50524F21
  Hal.dmb
  let goodPin ← Hal.callHvc 3 0 0 0
  if badPin == 0 && goodPin == 1 then
    let _ ← Hal.callHvc 0 6 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 6 0 ((badPin <<< 32) ||| goodPin)

  -- TEST 6: Per-app least-privilege CapBroker SPSC JSON ring matrix
  let ok6 ← capTestFn sharedBase
  if ok6 then
    let _ ← Hal.callHvc 0 7 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 7 0 0

  -- TEST 7: Zero-C Pure-Lean Framebuffer render + split-trust HVC_FB_SUBMIT gate
  let s := Fb.mkSurface guestBase 1080 2424 0
  if s.fbPa + s.fbBytes <= guestLimit then
    Hal.memzero s.fbPa s.fbBytes
    renderPreview s
    let fbHash ← Hal.fnv1a64 s.fbPa s.fbBytes
    let vp : UInt64 := ((1080 : UInt64) <<< 16) ||| 2424
    let badFb ← Hal.callHvc 5 fbHash 40 vp
    let hitCnt ← Fb.getHitCount s
    Hal.shmWr64 sharedBase 40 1
    Hal.shmWr64 sharedBase 41 0
    Hal.shmWr64 sharedBase 42 hitCnt
    Hal.shmWr64 sharedBase 43 96
    Hal.shmWr64 sharedBase 44 s.fbPa
    Hal.shmWr64 sharedBase 45 s.fbBytes
    Hal.shmWr64 sharedBase 46 0
    Hal.dmb
    let goodFb ← Hal.callHvc 5 fbHash s.safeTop vp
    if badFb == 0xFFFFFFFFFFFFFFFF && goodFb == 1 then
      let _ ← Hal.callHvc 0 8 1 goodFb
      passed := passed + 1
    else
      let _ ← Hal.callHvc 0 8 0 goodFb
  else
    let _ ← Hal.callHvc 0 8 0 guestLimit

  -- TEST 8: Voice HVC AUTO-NET ordering & <= 160-sample PCMU frame gate
  Hal.shmWr64 sharedBase 48 0x564F49505F50434D
  Hal.shmWr64 sharedBase 49 0xA1B2C3D455667788
  Hal.shmWr64 sharedBase 50 0
  Hal.shmWr64 sharedBase 51 0
  Hal.shmWr64 sharedBase 52 0
  Hal.dmb
  let vPreNet ← Hal.callHvc 6 160 0 2
  Hal.shmWr64 sharedBase 51 1
  Hal.dmb
  let vOver ← Hal.callHvc 6 512 0 2
  let vOk ← Hal.callHvc 6 160 0 2
  if vPreNet == 0xFFFFFFFFFFFFFFFF && vOver == 0xFFFFFFFFFFFFFFFF && vOk == 1 &&
     (← Hal.shmRd64 sharedBase 52) == (0xA1B2C3D455667788 ^^^ 0x564F4950) then
    let _ ← Hal.callHvc 0 9 1 0
    passed := passed + 1
  else
    let _ ← Hal.callHvc 0 9 0 vOk

  let _ ← Hal.callHvc 4 passed 0 0

end SelfTest
end SiloEl1
