import SiloX86.Hal
import SiloX86.Pci

/-! # SiloX86.Watchdog — Intel Atom C3558 (Denverton) iTCO v4 Hardware Watchdog

Programs the Denverton SoC iTCO v4 watchdog behind SMBus `00:1F.4` (`8086:19DF`)
with a ~60 s timeout (`100` ticks × `0.6 s`). Safely disables/no-ops on QEMU or
any non-Denverton platform, and gates unmasking `TCO_TMR_HALT` behind a live
`TCO_RLD` readback check so misconfigured hardware can never reboot-loop. -/

namespace SiloX86

namespace Watchdog

def dnvSmbusBus  : UInt8  := 0x00
def dnvSmbusDev  : UInt8  := 0x1F
def dnvSmbusFunc : UInt8  := 0x04
def dnvSmbusVid  : UInt16 := 0x8086
def dnvSmbusDid  : UInt16 := 0x19DF

def pciTcoBaseOff : UInt16 := 0x50
def pciTcoCtlOff  : UInt16 := 0x54
def tcoCtlEnBit   : UInt32 := 0x00000100

def regTcoRld     : UInt16 := 0x00
def regTco1Sts    : UInt16 := 0x04
def regTco2Sts    : UInt16 := 0x06
def regTco1Cnt    : UInt16 := 0x08
def regTcov2Tmr   : UInt16 := 0x12

def tco1StsTimeout    : UInt16 := 0x0008
def tco2StsSecondTo   : UInt16 := 0x0002
def tco1CntNoReboot   : UInt16 := 0x0001
def tco1CntTmrHalt    : UInt16 := 0x0800
def defaultTimeoutTicks : UInt16 := 100 -- ~60 s at 0.6 s/tick (iTCO v4)

structure WdtState where
  supported       : Bool   := false
  active          : Bool   := false
  noRebootCleared : Bool   := false
  tcoBase         : UInt16 := 0
  timeoutTicks    : UInt16 := 0
  petCount        : UInt64 := 0
  lastErr         : String := "uninitialized"
  deriving Inhabited

initialize wdtRef : IO.Ref WdtState ← IO.mkRef {}

@[inline] def decodeTcoBase (raw : UInt16) : UInt16 :=
  raw &&& 0xFFE0

@[inline] def tcoBaseValid (base : UInt16) (tcoCtl : UInt32) : Bool :=
  base != 0 && base != 0xFFE0 && (tcoCtl &&& tcoCtlEnBit) != 0

@[inline] def rldCountValid (cur : UInt16) : Bool :=
  cur > 0 && cur <= 120

def getStatus : BaseIO WdtState := wdtRef.get

def init (isQemu : Bool) : BaseIO Unit := do
  if isQemu then
    wdtRef.set { lastErr := "qemu_skip" }
    return ()
  let vid ← Pci.cfgRd16 dnvSmbusBus dnvSmbusDev dnvSmbusFunc 0x00
  let did ← Pci.cfgRd16 dnvSmbusBus dnvSmbusDev dnvSmbusFunc 0x02
  if vid != dnvSmbusVid || did != dnvSmbusDid then
    wdtRef.set { lastErr := "unsupported_chipset:" ++ Hal.hexU16 vid ++ ":" ++ Hal.hexU16 did }
    return ()
  let rawBase ← Pci.cfgRd16 dnvSmbusBus dnvSmbusDev dnvSmbusFunc pciTcoBaseOff
  let tcoCtl  ← Pci.cfgRd32 dnvSmbusBus dnvSmbusDev dnvSmbusFunc pciTcoCtlOff
  let base := decodeTcoBase rawBase
  if !tcoBaseValid base tcoCtl then
    wdtRef.set { tcoBase := base, lastErr := "tco_disabled_or_invalid" }
    return ()

  -- Halt first while configuring timer & clearing stale status bits
  let cnt0 ← Hal.in16 (base + regTco1Cnt)
  Hal.out16 (base + regTco1Cnt) (cnt0 ||| tco1CntTmrHalt)
  Hal.out16 (base + regTco1Sts) tco1StsTimeout
  Hal.out16 (base + regTco2Sts) tco2StsSecondTo

  -- Program ~60 s timeout (100 ticks x 0.6 s), reload, and verify live countdown readback
  Hal.out16 (base + regTcov2Tmr) defaultTimeoutTicks
  Hal.out16 (base + regTcoRld) 1
  let cur := (← Hal.in16 (base + regTcoRld)) &&& 0x3FF
  if !rldCountValid cur then
    wdtRef.set { supported := true, active := false, tcoBase := base, timeoutTicks := cur,
                 lastErr := "rld_readback_invalid:" ++ Nat.repr cur.toNat }
    Hal.serialPrintln ("[WDT] iTCO v4 readback invalid cur=" ++ Nat.repr cur.toNat ++ " (staying halted)")
    return ()

  -- Clear TCO_TMR_HALT and attempt to clear TCO_NO_REBOOT (read back honestly)
  let cnt1 := (← Hal.in16 (base + regTco1Cnt)) &&& (~~~(tco1CntTmrHalt ||| tco1CntNoReboot))
  Hal.out16 (base + regTco1Cnt) cnt1
  Hal.out16 (base + regTcoRld) 1
  let cntAfter ← Hal.in16 (base + regTco1Cnt)
  let halted := (cntAfter &&& tco1CntTmrHalt) != 0
  let noRebootClr := (cntAfter &&& tco1CntNoReboot) == 0
  wdtRef.set {
    supported := true
    active := !halted
    noRebootCleared := noRebootClr
    tcoBase := base
    timeoutTicks := defaultTimeoutTicks
    petCount := 1
    lastErr := if halted then "halt_stuck" else "ok" }
  Hal.serialPrintln ("[WDT] iTCO v4 base=0x" ++ Hal.hexU16 base ++
    " active=" ++ (if !halted then "1" else "0") ++
    " no_reboot_cleared=" ++ (if noRebootClr then "1" else "0") ++
    " ticks=" ++ Nat.repr defaultTimeoutTicks.toNat)

def pet : BaseIO Unit := do
  let st ← wdtRef.get
  if st.active && st.tcoBase != 0 then
    Hal.out16 (st.tcoBase + regTcoRld) 1
    wdtRef.set { st with petCount := st.petCount + 1 }

def setEnabled (on : Bool) : BaseIO String := do
  let st ← wdtRef.get
  if !st.supported || st.tcoBase == 0 then
    return "WDT ERR unsupported (" ++ st.lastErr ++ ")\n"
  let cnt ← Hal.in16 (st.tcoBase + regTco1Cnt)
  if on then
    Hal.out16 (st.tcoBase + regTco1Sts) tco1StsTimeout
    Hal.out16 (st.tcoBase + regTco2Sts) tco2StsSecondTo
    Hal.out16 (st.tcoBase + regTcov2Tmr) defaultTimeoutTicks
    Hal.out16 (st.tcoBase + regTcoRld) 1
    Hal.out16 (st.tcoBase + regTco1Cnt) (cnt &&& (~~~(tco1CntTmrHalt ||| tco1CntNoReboot)))
    Hal.out16 (st.tcoBase + regTcoRld) 1
    let cntAfter ← Hal.in16 (st.tcoBase + regTco1Cnt)
    let active := (cntAfter &&& tco1CntTmrHalt) == 0
    let noRebootClr := (cntAfter &&& tco1CntNoReboot) == 0
    wdtRef.set { st with active := active, noRebootCleared := noRebootClr,
                         timeoutTicks := defaultTimeoutTicks, lastErr := if active then "ok" else "halt_stuck" }
    return "WDT ON OK active=" ++ (if active then "1" else "0") ++
      " no_reboot_cleared=" ++ (if noRebootClr then "1" else "0") ++
      " base=0x" ++ Hal.hexU16 st.tcoBase ++ "\n"
  else
    Hal.out16 (st.tcoBase + regTco1Cnt) (cnt ||| tco1CntTmrHalt)
    wdtRef.set { st with active := false, lastErr := "manual_off" }
    return "WDT OFF OK base=0x" ++ Hal.hexU16 st.tcoBase ++ "\n"

def formatStatus : BaseIO String := do
  let st ← wdtRef.get
  return "WDT supported=" ++ (if st.supported then "1" else "0") ++
    " active=" ++ (if st.active then "1" else "0") ++
    " no_reboot_cleared=" ++ (if st.noRebootCleared then "1" else "0") ++
    " base=0x" ++ Hal.hexU16 st.tcoBase ++
    " ticks=" ++ Nat.repr st.timeoutTicks.toNat ++
    " pets=" ++ Nat.repr st.petCount.toNat ++
    " status=" ++ st.lastErr ++ "\n"

def selfTestWatchdog : BaseIO Bool := do
  let ok :=
    decodeTcoBase 0x0401 == 0x0400 &&
    decodeTcoBase 0xFFFF == 0xFFE0 &&
    tcoBaseValid 0x0400 0x00000100 &&
    !tcoBaseValid 0x0400 0x00000000 &&
    !tcoBaseValid 0x0000 0x00000100 &&
    !tcoBaseValid 0xFFE0 0x00000100 &&
    rldCountValid 100 &&
    !rldCountValid 0 &&
    !rldCountValid 200
  Hal.serialPuts "X86 Watchdog      : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end Watchdog

end SiloX86
