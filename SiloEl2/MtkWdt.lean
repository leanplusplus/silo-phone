import SiloEl2.Hal
import SiloEl2.Console

/-! # SiloEl2.MtkWdt — Pure Lean 4 MediaTek MT7988A TOPRGU Hardware Watchdog Driver

Drives the MT7988A TOPRGU watchdog (`0x1001C000`, verified against Linux `drivers/watchdog/mtk_wdt.c`):
- `WDT_MODE` (`+0x00`): write key `0x22000000`, `BIT(0) = WDT_MODE_EN`
- `WDT_LENGTH` (`+0x04`): write key `0x08`, timeout in `[15:5]` (`(sec << 6) << 5` for 32 kHz / 512-tick units, clamped `2..31s`)
- `WDT_RESTART` (`+0x08`): reload key `0x1971`
- `WDT_SWRST` (`+0x14`): immediate hardware reset key `0x1209`

Used by `OtaLifecycle` to guarantee automatic 3-strike hardware rollback if a newly upgraded
A/B slot hangs or fails health checks. -/

namespace SiloEl2

namespace MtkWdt

/-! ## 1. Verified MT7988A TOPRGU Register Offsets & Keys (`drivers/watchdog/mtk_wdt.c`) -/

def wdtBasePa     : UInt64 := 0x1001C000
def regWdtMode    : UInt64 := 0x0000
def regWdtLength  : UInt64 := 0x0004
def regWdtRestart : UInt64 := 0x0008
def regWdtSwrst   : UInt64 := 0x0014

def wdtModeEn     : UInt32 := (1 : UInt32) <<< 0
def wdtModeIrqEn  : UInt32 := (1 : UInt32) <<< 3
def wdtModeDualEn : UInt32 := (1 : UInt32) <<< 6
def wdtModeKey    : UInt32 := 0x22000000

def wdtLengthKey  : UInt32 := 0x00000008
def wdtRestartKey : UInt32 := 0x00001971
def wdtSwrstKey   : UInt32 := 0x00001209

def wdtMinTimeout : UInt32 := 2
def wdtMaxTimeout : UInt32 := 31

/-! ## 2. Pure Register Encoders & Runtime State -/

/-- Encodes `WDT_LENGTH` (`+0x04`) for `timeoutSec` (clamped to `2..31` seconds).
    1 tick = 512 cycles of 32 kHz clock (15.625 ms); `sec * 64 = sec << 6` shifted into `[15:5]`. -/
@[inline] def encodeWdtLength (timeoutSec : UInt32) : UInt32 :=
  let clamped := if timeoutSec < wdtMinTimeout then wdtMinTimeout
                 else if timeoutSec > wdtMaxTimeout then wdtMaxTimeout
                 else timeoutSec
  ((clamped <<< 6) <<< 5) ||| wdtLengthKey

/-- Encodes `WDT_MODE` (`+0x00`) preserving non-IRQ/non-dual bits and adding `WDT_MODE_KEY`. -/
@[inline] def encodeWdtMode (cur : UInt32) (enable : Bool) : UInt32 :=
  let base := cur &&& (~~~(wdtModeEn ||| wdtModeIrqEn ||| wdtModeDualEn))
  let withEn := if enable then base ||| wdtModeEn else base
  withEn ||| wdtModeKey

structure WdtState where
  armed      : Bool   := false
  timeoutSec : UInt32 := 30
  petCount   : UInt64 := 0
  lastPetMs  : UInt64 := 0
  deriving BEq, Repr, Inhabited

initialize wdtStateRef : IO.Ref WdtState ← IO.mkRef {}

def getState : BaseIO WdtState := wdtStateRef.get

def isArmed : BaseIO Bool := do
  return (← wdtStateRef.get).armed

/-! ## 3. Hardware Control API -/

/-- Arms the MT7988A TOPRGU hardware watchdog for `timeoutSec` seconds (`2..31s`) and reloads it. -/
def armWdt (isQemuVirt : Bool) (timeoutSec : UInt32) : BaseIO Unit := do
  let clamped := if timeoutSec < wdtMinTimeout then wdtMinTimeout
                 else if timeoutSec > wdtMaxTimeout then wdtMaxTimeout
                 else timeoutSec
  if !isQemuVirt then
    let cur ← Hal.probeRd32 (wdtBasePa + regWdtMode)
    if cur != 0xDEADFA17 then
      Hal.wr32 (wdtBasePa + regWdtLength) (encodeWdtLength clamped)
      Hal.wr32 (wdtBasePa + regWdtRestart) wdtRestartKey
      Hal.wr32 (wdtBasePa + regWdtMode) (encodeWdtMode cur true)
      Hal.dmb
  let now ← Hal.timeMs
  let st ← wdtStateRef.get
  wdtStateRef.set { st with armed := true, timeoutSec := clamped, lastPetMs := now }

/-- Pets (reloads) the MT7988A TOPRGU hardware watchdog counter (`WDT_RESTART = 0x1971`). -/
def petWdt (isQemuVirt : Bool) : BaseIO Unit := do
  if !isQemuVirt then
    Hal.wr32 (wdtBasePa + regWdtRestart) wdtRestartKey
    Hal.dmb
  let now ← Hal.timeMs
  let st ← wdtStateRef.get
  wdtStateRef.set { st with petCount := st.petCount + 1, lastPetMs := now }

/-- Disables the MT7988A TOPRGU hardware watchdog (`WDT_MODE` EN=0 with `WDT_MODE_KEY`). -/
def disableWdt (isQemuVirt : Bool) : BaseIO Unit := do
  if !isQemuVirt then
    let cur ← Hal.probeRd32 (wdtBasePa + regWdtMode)
    if cur != 0xDEADFA17 then
      Hal.wr32 (wdtBasePa + regWdtMode) (encodeWdtMode cur false)
      Hal.dmb
  let st ← wdtStateRef.get
  wdtStateRef.set { st with armed := false }

/-- Triggers an immediate TOPRGU software-watchdog system reset (`WDT_SWRST = 0x1209`). -/
def triggerReset (isQemuVirt : Bool) : BaseIO Unit := do
  if !isQemuVirt then
    Hal.wr32 (wdtBasePa + regWdtSwrst) wdtSwrstKey
    Hal.dmb

/-- Encodes `WDT_LENGTH` (`+0x04`) in raw 15.625 ms ticks (`1..2047`) with `WDT_LENGTH_KEY`. -/
@[inline] def encodeWdtLengthTicks (ticks : UInt32) : UInt32 :=
  let clamped := if ticks == 0 then 1 else if ticks > 2047 then 2047 else ticks
  (clamped <<< 5) ||| wdtLengthKey

/-- Triggers a full MT7988A TOPRGU hardware watchdog reset (same path that cleanly resets PCIe/BE14
    back to `14c3:7990`), with `WDT_SWRST` and PSCI `SYSTEM_RESET` fallbacks. On QEMU, calls PSCI. -/
def triggerHwReset (isQemuVirt : Bool) : BaseIO Unit := do
  if isQemuVirt then
    let _ ← Hal.psciCall 0x84000009 0 0 0 0
    return ()
  let cur ← Hal.probeRd32 (wdtBasePa + regWdtMode)
  let baseMode := if cur != 0xDEADFA17 then cur else 0
  -- 1. Arm genuine 1-tick (~15.6 ms) TOPRGU hardware WDT expiry (identical to natural WDT reset)
  Hal.wr32 (wdtBasePa + regWdtLength) (encodeWdtLengthTicks 1)
  Hal.wr32 (wdtBasePa + regWdtRestart) wdtRestartKey
  Hal.wr32 (wdtBasePa + regWdtMode) (encodeWdtMode baseMode true)
  Hal.dmb
  Hal.delayMs 100
  -- 2. Fallback: explicit TOPRGU WDT_SWRST (0x1209)
  Hal.wr32 (wdtBasePa + regWdtSwrst) wdtSwrstKey
  Hal.dmb
  Hal.delayMs 50
  -- 3. Final fallback: PSCI SYSTEM_RESET
  let _ ← Hal.psciCall 0x84000009 0 0 0 0
  return ()

/-! ## 4. QEMU Self-Test -/

def selfTestMtkWdt (scratchBase : UInt64) : BaseIO Bool := do
  -- Verify register encodings against Linux mtk_wdt.c formulas
  let len30Ok := encodeWdtLength 30 == (((30 : UInt32) <<< 11) ||| 0x08)
  let lenClampOk := encodeWdtLength 0 == (((2 : UInt32) <<< 11) ||| 0x08) &&
                    encodeWdtLength 99 == (((31 : UInt32) <<< 11) ||| 0x08)
  let modeEnOk := encodeWdtMode 0x00000048 true == (0x22000001 : UInt32)
  let modeDisOk := encodeWdtMode 0x00000001 false == (0x22000000 : UInt32)
  let tick1Ok := encodeWdtLengthTicks 1 == (0x00000028 : UInt32)

  -- Verify arm -> pet -> disable state transitions in QEMU mode
  disableWdt true
  let s0 ← isArmed
  armWdt true 30
  let s1 ← isArmed
  let p0 := (← getState).petCount
  petWdt true
  let p1 := (← getState).petCount
  disableWdt true
  let s2 ← isArmed

  let ok := len30Ok && lenClampOk && modeEnOk && modeDisOk && tick1Ok && !s0 && s1 && (p1 == p0 + 1) && !s2
  Console.puts scratchBase "BPI-R4 MtkWdt     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end MtkWdt

end SiloEl2
