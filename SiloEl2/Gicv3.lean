import SiloEl2.Hal
import SiloEl2.Console

/-! Pure Lean 4 ARM GICv3 + Virtual Interface (`ICH_LR*`) + `CNTHP` EL2 Timer Driver.

Supports QEMU `virt,gic-version=3` (`GICD=0x08000000`, `GICR=0x080A0000`, stride `0x20000`)
and Tensor G4 / Exynos (`GICD=0x10400000`, `GICR=0x10440000`).
Secondary redistributors (`GICR`) are initialized strictly on the target core after
`PSCI_CPU_ON` so powered-off cores are never probed from Core 0.
-/

namespace SiloEl2

namespace Gicv3

def qemuGicdBase   : UInt64 := 0x08000000
def qemuGicrBase   : UInt64 := 0x080A0000
def qemuGicrStride : UInt64 := 0x00020000

def exynosGicdBase   : UInt64 := 0x10400000
def exynosGicrBase   : UInt64 := 0x10440000
def exynosGicrStride : UInt64 := 0x00020000

def mt7988GicdBase   : UInt64 := 0x0C000000
def mt7988GicrBase   : UInt64 := 0x0C080000
def mt7988GicrStride : UInt64 := 0x00020000

def ppiCnthp   : UInt32 := 26 -- EL2 Non-secure Physical Timer
def ppiCntv    : UInt32 := 27 -- EL1 Virtual Timer
def sgiIpiWake : UInt32 := 0  -- SMP scheduler wakeup SGI

-- GICD register offsets
private def gicdCtlr       : UInt64 := 0x0000
private def gicdTyper      : UInt64 := 0x0004
private def gicdIidr       : UInt64 := 0x0008
private def gicdIgroupr0   : UInt64 := 0x0080
private def gicdIsenabler0 : UInt64 := 0x0100
private def gicdIcenabler0 : UInt64 := 0x0180
private def gicdIpriorityr : UInt64 := 0x0400
private def gicdIcfgr      : UInt64 := 0x0C00
private def gicdIrouter    : UInt64 := 0x6000

-- GICR RD_base register offsets
private def gicrIidr       : UInt64 := 0x0004
private def gicrTyper      : UInt64 := 0x0008
private def gicrWaker      : UInt64 := 0x0014

-- GICR SGI_base (`+0x10000`) register offsets
private def gicrSgiBase    : UInt64 := 0x10000
private def gicrIgroupr0   : UInt64 := gicrSgiBase + 0x0080
private def gicrIsenabler0 : UInt64 := gicrSgiBase + 0x0100
private def gicrIcenabler0 : UInt64 := gicrSgiBase + 0x0180
private def gicrIcpendr0   : UInt64 := gicrSgiBase + 0x0280
private def gicrIpriorityr : UInt64 := gicrSgiBase + 0x0400
private def gicrIcfgr0     : UInt64 := gicrSgiBase + 0x0C00
private def gicrIcfgr1     : UInt64 := gicrSgiBase + 0x0C04
private def gicrIgrpmodr0  : UInt64 := gicrSgiBase + 0x0D00

initialize gicReadyRef : IO.Ref Bool ← IO.mkRef false
initialize gicdBaseRef : IO.Ref UInt64 ← IO.mkRef 0
initialize gicrBaseRef : IO.Ref UInt64 ← IO.mkRef 0
initialize cpu0MpidrRef : IO.Ref UInt64 ← IO.mkRef 0
initialize cpu1MpidrRef : IO.Ref UInt64 ← IO.mkRef 0
initialize cpu2MpidrRef : IO.Ref UInt64 ← IO.mkRef 0
initialize cpu3MpidrRef : IO.Ref UInt64 ← IO.mkRef 0
initialize cpu1MpidrValidRef : IO.Ref Bool ← IO.mkRef false
initialize cpu2MpidrValidRef : IO.Ref Bool ← IO.mkRef false
initialize cpu3MpidrValidRef : IO.Ref Bool ← IO.mkRef false

def getCpuMpidr (cpu : UInt64) : BaseIO UInt64 :=
  match cpu &&& 3 with
  | 0 => cpu0MpidrRef.get
  | 1 => cpu1MpidrRef.get
  | 2 => cpu2MpidrRef.get
  | _ => cpu3MpidrRef.get

def getCpuMpidrValid (cpu : UInt64) : BaseIO Bool :=
  match cpu &&& 3 with
  | 0 => pure true
  | 1 => cpu1MpidrValidRef.get
  | 2 => cpu2MpidrValidRef.get
  | _ => cpu3MpidrValidRef.get

private def setCpuMpidr (cpu mpidr : UInt64) : BaseIO Unit :=
  match cpu &&& 3 with
  | 0 => cpu0MpidrRef.set mpidr
  | 1 => do cpu1MpidrRef.set mpidr; cpu1MpidrValidRef.set true
  | 2 => do cpu2MpidrRef.set mpidr; cpu2MpidrValidRef.set true
  | _ => do cpu3MpidrRef.set mpidr; cpu3MpidrValidRef.set true

def getCpu1Mpidr : BaseIO UInt64 := cpu1MpidrRef.get

def isReady : BaseIO Bool := gicReadyRef.get

/-- Returns `true` if `ID_AA64PFR0_EL1.GIC` [27:24] indicates GICv3/v4 system register support. -/
def hasGicv3Sysregs : BaseIO Bool := do
  let pfr0 ← Hal.pfr0
  return ((pfr0 >>> 24) &&& 0xF) != 0

private def waitGicdRwp (gicd : UInt64) : BaseIO Unit := do
  for _ in [:200000] do
    let ctl ← Hal.rd32 (gicd + gicdCtlr)
    if (ctl &&& 0x80000000) == 0 then return ()

private def mpidrAff32 (mpidr : UInt64) : UInt32 :=
  let aff0 := (mpidr &&& 0xFF).toUInt32
  let aff1 := ((mpidr >>> 8) &&& 0xFF).toUInt32
  let aff2 := ((mpidr >>> 16) &&& 0xFF).toUInt32
  let aff3 := ((mpidr >>> 32) &&& 0xFF).toUInt32
  aff0 ||| (aff1 <<< 8) ||| (aff2 <<< 16) ||| (aff3 <<< 24)

/-- Initializes GICD for Non-Secure Group 1 interrupts with Affinity Routing (`ARE_NS`). -/
def initDistributor (gicd : UInt64) : BaseIO Bool := do
  let iidr ← Hal.probeRd32 (gicd + gicdIidr)
  if iidr == 0xDEADFA17 || iidr == 0 then return false
  let typer ← Hal.rd32 (gicd + gicdTyper)
  let itLines := ((typer &&& 0x1F) + 1) * 32
  let maxIntid := if itLines > 1020 then 1020 else itLines
  let words := (maxIntid + 31) / 32

  -- Disable before reconfiguring
  Hal.wr32 (gicd + gicdCtlr) 0
  waitGicdRwp gicd

  -- Set all SPIs (bank 1..) to Group 1 Non-Secure and disabled initially
  for w in [1:words.toNat] do
    let off := w.toUInt64 * 4
    Hal.wr32 (gicd + gicdIgroupr0 + off) 0xFFFFFFFF
    Hal.wr32 (gicd + gicdIcenabler0 + off) 0xFFFFFFFF

  -- Enable Affinity Routing (ARE_NS bit 4) + Group 1 NS (EnableGrp1NS bit 1)
  Hal.wr32 (gicd + gicdCtlr) (((1 : UInt32) <<< 4) ||| ((1 : UInt32) <<< 1))
  waitGicdRwp gicd
  return true

/-- Finds the `GICR` redistributor base matching the calling core's `MPIDR_EL1` affinity. -/
def findRedistForCurrentCpu (gicrBase gicrStride : UInt64) (maxCpus : UInt32 := 16) : BaseIO (Option UInt64) := do
  let wantAff := mpidrAff32 (← Hal.mpidr)
  let mut cur := gicrBase
  for _ in [:maxCpus.toNat] do
    let iidr ← Hal.probeRd32 (cur + gicrIidr)
    if iidr == 0xDEADFA17 || iidr == 0 then
      return none
    let typerLo ← Hal.rd32 (cur + gicrTyper)
    let typerHi ← Hal.rd32 (cur + gicrTyper + 4)
    if typerHi == wantAff then
      return some cur
    if (typerLo &&& 0x10) != 0 then -- Last bit (bit 4)
      return none
    let step := if (typerLo &&& 0x02) != 0 then gicrStride * 2 else gicrStride -- VLPIS (GICv4)
    cur := cur + step
  return none

/-- Wakes and configures SGI/PPIs (`SGI 0` IPI + `PPI 26` CNTHP) on the calling core's `GICR`. -/
def initRedistForCurrentCpu (gicrCpu : UInt64) : BaseIO Bool := do
  let waker ← Hal.probeRd32 (gicrCpu + gicrWaker)
  if waker == 0xDEADFA17 then return false
  -- Clear ProcessorSleep (bit 1)
  Hal.wr32 (gicrCpu + gicrWaker) (waker &&& (~~~(2 : UInt32)))
  for _ in [:200000] do
    let w ← Hal.rd32 (gicrCpu + gicrWaker)
    if (w &&& 4) == 0 then break -- ChildrenAsleep == 0

  -- Group 1 Non-Secure for SGIs 0..15 and PPIs 16..31
  Hal.wr32 (gicrCpu + gicrIgroupr0) 0xFFFFFFFF
  Hal.wr32 (gicrCpu + gicrIgrpmodr0) 0x00000000
  Hal.wr32 (gicrCpu + gicrIcenabler0) 0xFFFFFFFF
  Hal.wr32 (gicrCpu + gicrIcpendr0) 0xFFFFFFFF

  -- Set high priority 0x20 for SGIs and PPIs (beats ICC_PMR_EL1=0xF0 even under NS priority shift)
  for i in [:8] do
    Hal.wr32 (gicrCpu + gicrIpriorityr + i.toUInt64 * 4) 0x20202020

  -- Enable SGI 0 (IPI wakeup) and PPI 26 (CNTHP EL2 physical timer)
  let enMask : UInt32 := ((1 : UInt32) <<< sgiIpiWake) ||| ((1 : UInt32) <<< ppiCnthp)
  Hal.wr32 (gicrCpu + gicrIsenabler0) enMask
  Hal.dmb
  return true

/-- Enables GICv3 CPU system-register interface (`ICC_*`) and Virtual CPU interface (`ICH_*`) on the calling core. -/
def initCpuAndVirtualInterface : BaseIO Unit := do
  -- Enable SRE at EL2 (Enable | DIB | DFB | SRE = 0xF) and EL1 (SRE = 1)
  let sre2 ← Hal.rdIccSre2
  Hal.wrIccSre2 (sre2 ||| 0xF)
  Hal.wrIccSre1 0x1
  Hal.wrIccPmr1 0xFF
  Hal.wrIccBpr1 0x0
  Hal.wrIccCtlr1 0x0
  Hal.wrIccIgrpen1 0x1
  -- Enable Virtual GICv3 CPU interface (ICH_HCR_EL2.En = 1) and allow Group 1 virtual IRQs (VENG1=1, VPMR=0xFF)
  Hal.wrIchHcr 0x1
  Hal.wrIchVmcr ((0xFF : UInt64) <<< 24 ||| 0x2)
  let hcr ← Hal.rdHcr
  Hal.wrHcr (hcr ||| ((1 : UInt64) <<< 4))

/-- Initializes GICv3 on Core 0 (GICD + Core 0 GICR + Core 0 ICC/ICH). -/
def initPrimary (isQemuVirt : Bool) (isBpiR4 : Bool := false) : BaseIO Bool := do
  if !(← hasGicv3Sysregs) then return false
  let (gicd, gicr, stride) :=
    if isQemuVirt then (qemuGicdBase, qemuGicrBase, qemuGicrStride)
    else if isBpiR4 then (mt7988GicdBase, mt7988GicrBase, mt7988GicrStride)
    else (exynosGicdBase, exynosGicrBase, exynosGicrStride)
  if !(← initDistributor gicd) then return false
  let some gicr0 ← findRedistForCurrentCpu gicr stride 16 | return false
  if !(← initRedistForCurrentCpu gicr0) then return false
  initCpuAndVirtualInterface
  cpu0MpidrRef.set (← Hal.mpidr)
  gicdBaseRef.set gicd
  gicrBaseRef.set gicr
  gicReadyRef.set true
  return true

/-- Initializes GICv3 on a secondary core (strictly touches ONLY its own `GICR` + `ICC_*`/`ICH_*`). -/
def initSecondary (isQemuVirt : Bool) (isBpiR4 : Bool := false) : BaseIO Bool := do
  if !(← hasGicv3Sysregs) then return false
  let mut gicr ← gicrBaseRef.get
  let stride :=
    if isQemuVirt then qemuGicrStride
    else if isBpiR4 then mt7988GicrStride
    else exynosGicrStride
  if gicr == 0 then
    gicr :=
      if isQemuVirt then qemuGicrBase
      else if isBpiR4 then mt7988GicrBase
      else exynosGicrBase
  let some gicrCpu ← findRedistForCurrentCpu gicr stride 16 | return false
  if !(← initRedistForCurrentCpu gicrCpu) then return false
  initCpuAndVirtualInterface
  let cpu := (← Hal.cpuId) &&& 3
  setCpuMpidr cpu (← Hal.mpidr)
  return true

/-- Injects a software Group-1 virtual IRQ into EL1 via `ICH_LRn_EL2` (`lrIdx` in `0..3`).
    Encoded as: `State = 0b01 (Pending)` | `Group = 1` | `HW = 0` | `Priority` | `vINTID`. -/
def injectVirtualIrq (lrIdx vIntid : UInt64) (prio : UInt64 := 0x80) : BaseIO Bool := do
  let vtr ← Hal.rdIchVtr
  let numLrs := (vtr &&& 0x1F) + 1
  if lrIdx >= numLrs || lrIdx >= 4 then return false
  let lrVal : UInt64 :=
    ((1 : UInt64) <<< 62) ||| -- State = Pending (0b01)
    ((1 : UInt64) <<< 60) ||| -- Group 1
    ((prio &&& 0xFF) <<< 48) |||
    (vIntid &&& 0xFFFFFFFF)
  match lrIdx with
  | 0 => Hal.wrIchLr0 lrVal
  | 1 => Hal.wrIchLr1 lrVal
  | 2 => Hal.wrIchLr2 lrVal
  | _ => Hal.wrIchLr3 lrVal
  return true

def readVirtualLr (lrIdx : UInt64) : BaseIO UInt64 :=
  match lrIdx with
  | 0 => Hal.rdIchLr0
  | 1 => Hal.rdIchLr1
  | 2 => Hal.rdIchLr2
  | _ => Hal.rdIchLr3

private def encodeSgi1rFromMpidr (mp sgiBits : UInt64) : UInt64 :=
  let aff0 := mp &&& 0xF
  let aff1 := (mp >>> 8) &&& 0xFF
  let aff2 := (mp >>> 16) &&& 0xFF
  let aff3 := (mp >>> 32) &&& 0xFF
  (aff3 <<< 48) ||| (aff2 <<< 32) ||| sgiBits ||| (aff1 <<< 16) ||| ((1 : UInt64) <<< aff0)

/-- Sends a Group-1 Non-Secure SGI (`sgiId` 0..15) to `targetCpu` (`0..3`), encoding
    the target core's real `MPIDR_EL1` affinity (`Aff3/Aff2/Aff1/Aff0`) so both QEMU (`0..3`)
    and Tensor G4 (`0x000..0x300`) receive wake SGIs reliably. -/
def sendSgi (targetCpu sgiId : UInt64) : BaseIO Unit := do
  if !(← isReady) then return ()
  let cpu := targetCpu &&& 3
  let sgiBits : UInt64 := (sgiId &&& 0xF) <<< 24
  let sgi1r : UInt64 ←
    if ← getCpuMpidrValid cpu then
      let mp ← getCpuMpidr cpu
      pure (encodeSgi1rFromMpidr mp sgiBits)
    else
      pure (sgiBits ||| ((1 : UInt64) <<< cpu))
  Hal.wrIccSgi1r sgi1r

/-- Arms the EL2 physical timer (`CNTHP`) to fire PPI 26 after `ticks` counter ticks. -/
def armCnthpTicks (ticks : UInt64) : BaseIO Unit := do
  let clamped : UInt64 := if ticks == 0 then 1 else if ticks > 0x7FFFFFFF then 0x7FFFFFFF else ticks
  Hal.wrCnthpTval clamped
  Hal.wrCnthpCtl 0x1 -- ENABLE=1, IMASK=0

/-- Arms the EL2 physical timer (`CNTHP`) for `ms` milliseconds. -/
def armCnthpMs (ms : UInt64) : BaseIO Unit := do
  let frq ← Hal.cntfrq
  let ticks := (frq * ms) / 1000
  armCnthpTicks (if ticks == 0 then 1 else ticks)

/-- Masks and disables the EL2 physical timer (`CNTHP`). -/
def disarmCnthp : BaseIO Unit :=
  Hal.wrCnthpCtl 0x2 -- ENABLE=0, IMASK=1

/-- Sleeps the calling core using `CNTHP` + `WFI` (zero busy-spin!) for `ticks` ticks. -/
def sleepCnthpTicks (ticks : UInt64) : BaseIO Unit := do
  if ticks == 0 then return ()
  let cpu ← Hal.cpuId
  let t0 ← Hal.cntpct
  armCnthpTicks ticks
  for _ in [:256] do
    let now ← Hal.cntpct
    if now - t0 >= ticks then break
    Hal.wfiWait
    if (← Hal.currIrqFired cpu) != 0 then break
  disarmCnthp

def selfTestGicv3 (scratchBase : UInt64) (isQemuVirt : Bool) : BaseIO Bool := do
  let ready ← if ← isReady then pure true else initPrimary isQemuVirt
  if !ready then
    Console.println scratchBase "QEMU Gicv3/CNTHP: SKIP (no GICv3)"
    return true
  let cpu ← Hal.cpuId
  Hal.resetTimerIrqCount cpu
  let frq ← Hal.cntfrq
  let ticks := (frq * 5) / 1000
  let t0 ← Hal.cntpct
  sleepCnthpTicks ticks
  let t1 ← Hal.cntpct
  let cnt ← Hal.timerIrqCount cpu
  let ok := cnt >= 1 && (t1 - t0) >= ticks / 2
  Console.puts scratchBase "QEMU Gicv3/CNTHP: "
  Console.println scratchBase (if ok then "PASS (GICv3 + CNTHP WFI)" else "FAIL")
  return ok

/-! ## CNTHP_EL2 + GICv3 PPI 26 Wake-up Timer & PSCI CPU_SUSPEND (`0xC4000001`)

Pure Lean 4 port of `el2_gic_find_self_gicr`, `el2_gic_cnthp_selfcheck`,
`el2_gic_timer_prepare`, `el2_gic_timer_restore`, `el2_probe_psci_suspend_feat`,
`wfiTimerWait`, `psciSuspendWait`, and `gicv3DiagWord`. -/

private def gicPpiMask     : UInt32 := (1 : UInt32) <<< ppiCnthp
private def probeFault     : UInt32 := 0xDEADFA17
private def psciFeaturesId : UInt64 := 0x8400000A
private def psciSuspendId  : UInt64 := 0xC4000001

private structure TimerIdleState where
  wfiVerified    : UInt64 := 0 -- 0=untested, 1=verified, 0xFFFFFFFFFFFFFFFF=unavailable (-1)
  wfiNeedGicdEn  : Bool   := false
  wfiCount       : UInt64 := 0
  wfiLastDiag    : UInt64 := 0
  psciCount      : UInt64 := 0
  psciLastRet    : UInt64 := 0
  psciLastParam  : UInt64 := 0
  psciFeatCached : UInt64 := 0xFFFFFFFFFFFFFFFF
  psciFeatProbed : Bool   := false
  gicrFoundPa    : UInt64 := 0
  deriving Inhabited

private structure GicTimerSave where
  gicdBase     : UInt64 := 0
  gicrBase     : UInt64 := 0
  sgiBase      : UInt64 := 0
  origGicdCtlr : UInt32 := 0
  gicdModified : Bool   := false
  origIgroup0  : UInt32 := 0
  origIgmod0   : UInt32 := 0
  igmodValid   : Bool   := false
  origIprioW   : UInt32 := 0
  origIsen0    : UInt32 := 0
  origPmr      : UInt64 := 0
  origIgrp1    : UInt64 := 0
  origCnthpCtl : UInt64 := 0
  origHcrEl2   : UInt64 := 0
  origDaif     : UInt64 := 0
  hcrModified  : Bool   := false
  deriving Inhabited

initialize timerIdleStateRef : IO.Ref TimerIdleState ← IO.mkRef {}

/-- Fault-tolerant `GICR` discovery matching the calling core's `MPIDR_EL1` affinity
    (verifies `GICR_PIDR2` arch 3..4 and caches the discovered redistributor PA). -/
def findSelfGicr (gicrStart : UInt64) : BaseIO UInt64 := do
  let cached := (← timerIdleStateRef.get).gicrFoundPa
  if cached != 0 then return cached
  let myAff := mpidrAff32 (← Hal.mpidr)
  let mut base := gicrStart
  for _ in [:16] do
    let pidr2 ← Hal.probeRd32 (base + 0xFFE8)
    if pidr2 == probeFault then return 0
    let arch := (pidr2 >>> 4) &&& 0xF
    if arch < 3 || arch > 4 then return 0
    let typerLo ← Hal.probeRd32 (base + 0x0008)
    let typerHi ← Hal.probeRd32 (base + 0x000C)
    if typerLo == probeFault || typerHi == probeFault then return 0
    if typerHi == myAff then
      let found := base
      timerIdleStateRef.modify fun s => { s with gicrFoundPa := found }
      return found
    if (typerLo &&& ((1 : UInt32) <<< 4)) != 0 then break -- Last bit
    let step : UInt64 := if (typerLo &&& ((1 : UInt32) <<< 1)) != 0 then 0x00040000 else qemuGicrStride
    base := base + step
  return 0

/-- One-shot hardware self-check verifying `CNTHP_EL2` (`PPI 26`) asserts `ISTATUS`
    and reaches `ICC_HPPIR1_EL1`. Returns `(hppir, istat, ispend)`. -/
private def cnthpSelfCheck (sgiBase : UInt64) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let now ← Hal.cntpct
  Hal.wrCnthpCval (now + 1)
  Hal.wrCnthpCtl 1
  Hal.dsbIsb
  let mut istat : UInt32 := 0
  for _ in [:4096] do
    if ((← Hal.rdCnthpCtl) &&& 4) != 0 then
      istat := 1
      break
  let mut hppir : UInt32 := 0x3FF
  let mut ispend : UInt32 := 0
  if istat != 0 then
    for _ in [:512] do
      hppir := ((← Hal.rdIccHppir1) &&& 0xFFFFFF).toUInt32
      ispend ← Hal.probeRd32 (sgiBase + 0x0200)
      if hppir == ppiCnthp then break
  Hal.wrCnthpCtl 0
  let _ ← Hal.probeWr32 (sgiBase + 0x0280) gicPpiMask
  return (hppir, istat, ispend)

/-- Saves GICv3/CNTHP/HCR/DAIF state, routes ONLY `PPI 26` (`CNTHP_EL2`) to wake EL2 WFI/PSCI,
    and performs a one-time `cnthpSelfCheck` before ever sleeping. -/
private def gicTimerPrepare (isQemu : Bool) : BaseIO (UInt64 × GicTimerSave) := do
  let gicdBase := if isQemu then qemuGicdBase else exynosGicdBase
  let gicrStart := if isQemu then qemuGicrBase else exynosGicrBase
  let emptySv : GicTimerSave := { gicdBase }

  let gicdCtlr ← Hal.probeRd32 (gicdBase + 0x0000)
  if gicdCtlr == probeFault then return (0x12, emptySv)

  let gicr ← findSelfGicr gicrStart
  if gicr == 0 then return (0x10, emptySv)
  let sgiBase := gicr + 0x10000

  let waker ← Hal.probeRd32 (gicr + 0x0014)
  if waker == probeFault then return (0x13, emptySv)
  if (waker &&& 2) != 0 then
    if (← Hal.probeWr32 (gicr + 0x0014) (waker &&& (~~~(2 : UInt32)))) != 0 then
      return (0x13, emptySv)
    let mut woke := false
    for _ in [:10000] do
      let w ← Hal.probeRd32 (gicr + 0x0014)
      if w == probeFault then return (0x13, emptySv)
      if (w &&& 4) == 0 then
        woke := true
        break
    if !woke then return (0x13, emptySv)

  let sre0 ← Hal.rdIccSre2
  Hal.wrIccSre2 (sre0 ||| 1)
  let sre ← Hal.rdIccSre2
  if (sre &&& 1) == 0 then return (0x14, emptySv)

  let origCnthpCtl ← Hal.rdCnthpCtl
  let origPmr ← Hal.rdIccPmr1
  let origIgrp1 ← Hal.rdIccIgrpen1

  let origIgroup0 ← Hal.probeRd32 (sgiBase + 0x0080)
  let origIprioW ← Hal.probeRd32 (sgiBase + 0x0418)
  let origIsen0 ← Hal.probeRd32 (sgiBase + 0x0100)
  if origIgroup0 == probeFault || origIprioW == probeFault || origIsen0 == probeFault then
    return (0x15, emptySv)
  let igmod ← Hal.probeRd32 (sgiBase + 0x0D00)
  let igmodValid := igmod != probeFault
  let origIgmod0 : UInt32 := if igmodValid then igmod else 0

  Hal.wrCnthpCtl 0
  -- Mask stale ABL PPIs/SGIs during sleep window so ONLY PPI 26 (CNTHP_EL2) can wake WFI/PSCI
  let otherEn := origIsen0 &&& (~~~gicPpiMask)
  if otherEn != 0 then
    let _ ← Hal.probeWr32 (sgiBase + 0x0180) otherEn
  -- Configure PPI 26 as Non-secure Group 1, priority 0x20, enabled
  let _ ← Hal.probeWr32 (sgiBase + 0x0080) (origIgroup0 ||| gicPpiMask)
  if igmodValid && (origIgmod0 &&& gicPpiMask) != 0 then
    let _ ← Hal.probeWr32 (sgiBase + 0x0D00) (origIgmod0 &&& (~~~gicPpiMask))
  let newPrio : UInt32 := (origIprioW &&& 0xFF00FFFF) ||| 0x00200000
  let _ ← Hal.probeWr32 (sgiBase + 0x0418) newPrio
  let _ ← Hal.probeWr32 (sgiBase + 0x0280) gicPpiMask -- clear stale pending
  let _ ← Hal.probeWr32 (sgiBase + 0x0100) gicPpiMask -- enable PPI 26

  let mut gicdModified := false
  if (← timerIdleStateRef.get).wfiNeedGicdEn && (gicdCtlr &&& 0x2) == 0 then
    if (← Hal.probeWr32 (gicdBase + 0x0000) (gicdCtlr ||| 0x2)) == 0 then
      gicdModified := true

  Hal.wrIccPmr1 0xFF
  Hal.wrIccIgrpen1 1
  -- Keep DAIF.I/F masked and set HCR_EL2.IMO=1 so physical Group 1 NS IRQs wake EL2 WFI cleanly
  let origDaif ← Hal.rdDaif
  Hal.wrDaif (origDaif ||| 0xC0)
  let origHcrEl2 ← Hal.rdHcr
  let mut hcrModified := false
  if (origHcrEl2 &&& ((1 : UInt64) <<< 4)) == 0 then
    Hal.wrHcr (origHcrEl2 ||| ((1 : UInt64) <<< 4))
    hcrModified := true
  Hal.dsbIsb

  if (← timerIdleStateRef.get).wfiVerified == 0 then
    let (h0, s0, p0) ← cnthpSelfCheck sgiBase
    let mut hppir := h0
    let mut istat := s0
    let mut ispend := p0
    if istat != 0 && hppir != ppiCnthp && (gicdCtlr &&& 0x2) == 0 then
      if (← Hal.probeWr32 (gicdBase + 0x0000) (gicdCtlr ||| 0x2)) == 0 then
        gicdModified := true
        Hal.dsbIsb
        let (h1, s1, p1) ← cnthpSelfCheck sgiBase
        hppir := h1
        istat := s1
        ispend := p1
        if istat != 0 && hppir == ppiCnthp then
          timerIdleStateRef.modify fun st => { st with wfiNeedGicdEn := true }
    let gdNow ← Hal.probeRd32 (gicdBase + 0x0000)
    let d0 : UInt64 := hppir.toUInt64 &&& (0xFFFF : UInt64)
    let d1 : UInt64 := ((ispend >>> ppiCnthp) &&& (1 : UInt32)).toUInt64 <<< 16
    let d2 : UInt64 := istat.toUInt64 <<< 17
    let d3 : UInt64 := (gdNow.toUInt64 &&& (0xFF : UInt64)) <<< 24
    let d4 : UInt64 := (gicdCtlr.toUInt64 &&& (0xFF : UInt64)) <<< 32
    let diag : UInt64 := d0 ||| d1 ||| d2 ||| d3 ||| d4
    let ver : UInt64 := if istat != 0 && hppir == ppiCnthp then 1 else 0xFFFFFFFFFFFFFFFF
    timerIdleStateRef.modify fun st => { st with wfiLastDiag := diag, wfiVerified := ver }

  let sv : GicTimerSave := {
    gicdBase, gicrBase := gicr, sgiBase, origGicdCtlr := gicdCtlr, gicdModified,
    origIgroup0, origIgmod0, igmodValid, origIprioW, origIsen0,
    origPmr, origIgrp1, origCnthpCtl, origHcrEl2, origDaif, hcrModified
  }
  if (← timerIdleStateRef.get).wfiVerified == 0xFFFFFFFFFFFFFFFF then
    return (0x20, sv)
  return (0, sv)

/-- Restores GICv3/CNTHP/HCR/DAIF state saved by `gicTimerPrepare`. -/
private def gicTimerRestore (sv : GicTimerSave) : BaseIO Unit := do
  Hal.wrCnthpCtl sv.origCnthpCtl
  if sv.sgiBase != 0 then
    let _ ← Hal.probeWr32 (sv.sgiBase + 0x0280) gicPpiMask
    if (sv.origIsen0 &&& gicPpiMask) == 0 then
      let _ ← Hal.probeWr32 (sv.sgiBase + 0x0180) gicPpiMask
    let _ ← Hal.probeWr32 (sv.sgiBase + 0x0418) sv.origIprioW
    let _ ← Hal.probeWr32 (sv.sgiBase + 0x0080) sv.origIgroup0
    if sv.igmodValid && (sv.origIgmod0 &&& gicPpiMask) != 0 then
      let _ ← Hal.probeWr32 (sv.sgiBase + 0x0D00) sv.origIgmod0
    let otherEn := sv.origIsen0 &&& (~~~gicPpiMask)
    if otherEn != 0 then
      let _ ← Hal.probeWr32 (sv.sgiBase + 0x0100) otherEn
  Hal.wrIccIgrpen1 sv.origIgrp1
  Hal.wrIccPmr1 sv.origPmr
  if sv.hcrModified then
    Hal.wrHcr sv.origHcrEl2
  if sv.origDaif != 0 then
    Hal.wrDaif sv.origDaif
  if sv.gicdModified then
    let _ ← Hal.probeWr32 (sv.gicdBase + 0x0000) sv.origGicdCtlr
  Hal.dsbIsb

/-- Cached probe of `PSCI_FEATURES(CPU_SUSPEND)` (`0x8400000A`, `0xC4000001`). -/
def probePsciSuspendFeat : BaseIO UInt64 := do
  let st ← timerIdleStateRef.get
  if !st.psciFeatProbed then
    let feat ← Hal.psciCall psciFeaturesId psciSuspendId 0 0 0
    timerIdleStateRef.modify fun s => { s with psciFeatCached := feat, psciFeatProbed := true }
    return feat
  return st.psciFeatCached

/-- Low-power `CNTHP_EL2` + `WFI`/`WFIT` timed idle wait with verified GICv3 wake route. -/
def wfiTimerWait (isQemu : Bool) (ticks : UInt64) : BaseIO UInt64 := do
  Hal.wdtDisarm
  if ticks == 0 then return 0
  let (rc, sv) ← gicTimerPrepare isQemu
  if rc != 0 then
    if sv.sgiBase != 0 then gicTimerRestore sv
    return rc
  let hasWfxt := ((← Hal.readIsar2) &&& 0xF) >= 2
  let rawMargin := (← Hal.cntfrq) / 100
  let margin : UInt64 := if rawMargin == 0 then 245760 else rawMargin
  let start ← Hal.cntpct
  let deadline := start + ticks
  for _ in [:16] do
    let now ← Hal.cntpct
    if now - start >= ticks then break
    let rem := ticks - (now - start)
    Hal.wrCnthpCval deadline
    Hal.wrCnthpCtl 1
    let smpOn := (← Hal.smpIsEnabled) != 0
    if hasWfxt then
      let vnow ← Hal.rdCntvct
      let vdl := vnow + rem + margin
      if smpOn then Hal.hypUnlock
      if vdl >= vnow then
        Hal.wfitOnce vdl
      else
        Hal.wfiOnce
      if smpOn then Hal.hypLock
    else
      if smpOn then Hal.hypUnlock
      Hal.wfiOnce
      if smpOn then Hal.hypLock
    Hal.wrCnthpCtl 0
    let _ ← Hal.probeWr32 (sv.sgiBase + 0x0280) gicPpiMask
    timerIdleStateRef.modify fun s => { s with wfiCount := s.wfiCount + 1 }
  gicTimerRestore sv
  let elapsed := (← Hal.cntpct) - start
  if elapsed < ticks then Hal.wfetWait (ticks - elapsed)
  return 0

/-- Low-power `PSCI_CPU_SUSPEND` (`0xC4000001`) with explicit `power_state` (`psciParam`)
    and verified `CNTHP_EL2` wake timer. Pass `psciParam = 0` for shallow retention or a
    real FDT `arm,psci-suspend-param` value for CPD/SICD deep standby. -/
def psciSuspendWaitWithParam (isQemu : Bool) (ticks psciParam : UInt64) : BaseIO UInt64 := do
  Hal.wdtDisarm
  if ticks == 0 then return 0
  let feat ← probePsciSuspendFeat
  if (feat &&& ((1 : UInt64) <<< 63)) != 0 then return 0x30
  let (rc, sv) ← gicTimerPrepare isQemu
  if rc != 0 then
    if sv.sgiBase != 0 then gicTimerRestore sv
    return 0x31
  let start ← Hal.cntpct
  let deadline := start + ticks
  let mut ret : UInt64 := 0
  for _ in [:4] do
    let now ← Hal.cntpct
    if now - start >= ticks then break
    Hal.wrCnthpCval deadline
    Hal.wrCnthpCtl 1
    Hal.dsbIsb
    let smpOn := (← Hal.smpIsEnabled) != 0
    if smpOn then Hal.hypUnlock
    ret ← Hal.psciCall psciSuspendId psciParam 0 0 0
    if smpOn then Hal.hypLock
    Hal.wrCnthpCtl 0
    let _ ← Hal.probeWr32 (sv.sgiBase + 0x0280) gicPpiMask
    let curRet := ret
    timerIdleStateRef.modify fun s =>
      { s with psciLastRet := curRet, psciLastParam := psciParam, psciCount := s.psciCount + 1 }
    if ret != 0 then break
  gicTimerRestore sv
  if ret != 0 then return 0x32
  let elapsed := (← Hal.cntpct) - start
  if elapsed < ticks then Hal.wfetWait (ticks - elapsed)
  return 0

/-- Low-power `PSCI_CPU_SUSPEND` (`0xC4000001`, retention standby) with verified `CNTHP_EL2` wake timer. -/
def psciSuspendWait (isQemu : Bool) (ticks : UInt64) : BaseIO UInt64 :=
  psciSuspendWaitWithParam isQemu ticks 0

/-- Read-only GICv3 / CNTHP / PSCI CPU-idle diagnostic word (`idx` `0..18`). -/
def gicv3DiagWord (isQemu : Bool) (idx : UInt32) : BaseIO UInt64 := do
  let gicd := if isQemu then qemuGicdBase else exynosGicdBase
  let gicrStart := if isQemu then qemuGicrBase else exynosGicrBase
  let st ← timerIdleStateRef.get
  let gicr := if st.gicrFoundPa != 0 then st.gicrFoundPa else gicrStart
  match idx with
  | 0  => return (← Hal.probeRd32 (gicd + 0x0000)).toUInt64
  | 1  => return (← Hal.probeRd32 (gicd + 0x0004)).toUInt64
  | 2  => return (← Hal.probeRd32 (gicr + 0x0008)).toUInt64
  | 3  => return (← Hal.probeRd32 (gicr + 0x0014)).toUInt64
  | 4  => return (← Hal.probeRd32 (gicr + 0xFFE8)).toUInt64
  | 5  => return (← Hal.probeRd32 (gicr + 0x10080)).toUInt64
  | 6  => return (← Hal.probeRd32 (gicr + 0x10100)).toUInt64
  | 7  => Hal.readIccSreEl2
  | 8  =>
    if ((← Hal.readIccSreEl2) &&& 1) != 0 then Hal.rdIccPmr1 else return probeFault.toUInt64
  | 9  =>
    if ((← Hal.readIccSreEl2) &&& 1) != 0 then Hal.rdIccIgrpen1 else return probeFault.toUInt64
  | 10 =>
    if ((← Hal.readIccSreEl2) &&& 1) != 0 then Hal.rdIccHppir1 else return probeFault.toUInt64
  | 11 => return st.wfiVerified
  | 12 => return st.wfiLastDiag
  | 13 => return st.wfiCount
  | 14 => probePsciSuspendFeat
  | 15 => return st.psciLastRet
  | 16 => return st.psciCount
  | 17 => return st.gicrFoundPa
  | 18 => return st.psciLastParam
  | _  => return 0

end Gicv3

end SiloEl2
