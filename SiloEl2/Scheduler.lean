import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Stage2
import SiloEl2.Gicv3

/-! Pure Lean 4 Preemptive SMP vCPU Scheduler (`el2_vcpu_ctx[8]`) with `CPTR_EL2`
    FP/NEON Gating, `PSCI_CPU_ON` Secondary Core Bring-Up, & `CNTHP` Time-Slicing. -/

namespace SiloEl2

namespace Scheduler

def maxVcpus     : Nat    := 8
def invalidSlot  : UInt64 := 0xFFFFFFFFFFFFFFFF
def shutdownSlot : UInt64 := 0xFFFFFFFFFFFFFFFE

-- Byte offsets inside `struct el2_vcpu_ctx` (`el2/el2_hal.c` & `pixel_boot.S`)
private def offElr        : UInt64 := 0x0F8
private def offSpsr       : UInt64 := 0x100
private def offSpEl1      : UInt64 := 0x108
private def offCptr       : UInt64 := 0x110
private def offVttbr      : UInt64 := 0x118
private def offVmid       : UInt64 := 0x120
private def offCpacr      : UInt64 := 0x128
private def offSctlr1     : UInt64 := 0x130
private def offHcr        : UInt64 := 0x138
private def offSpEl0      : UInt64 := 0x140
private def offTpidr1     : UInt64 := 0x148
private def offState      : UInt64 := 0x150
private def offCoreId     : UInt64 := 0x158
private def offWakeTick   : UInt64 := 0x160
private def offExitCode   : UInt64 := 0x168
private def offTicksRun   : UInt64 := 0x170
private def offEnableNeon : UInt64 := 0x178
private def offVbar1      : UInt64 := 0x180
private def offElr1       : UInt64 := 0x188
private def offSpsr1      : UInt64 := 0x190
private def offTpidr0     : UInt64 := 0x1A8
private def offIchLr0     : UInt64 := 0x1B0
private def offIchVmcr    : UInt64 := 0x1B8

def stateFree    : UInt64 := 0
def stateReady   : UInt64 := 1
def stateRunning : UInt64 := 2
def stateBlocked : UInt64 := 3
def stateExited  : UInt64 := 4

def defaultSctlrEl1 : UInt64 := 0x30D01804
def defaultHcrEl2   : UInt64 := 0x8008101B -- RW | TSC | DC | IMO | FMO | SWIO | VM
def spsrEl1hIrqOn   : UInt64 := 0x345      -- EL1h, D=1 A=1 I=0 F=1 (preemptible + virtual IRQ)
def spsrEl1hIrqOff  : UInt64 := 0x3C5      -- EL1h, DAIF masked

def psciCpuOn64Fid : UInt64 := 0xC4000003

structure VcpuConfig where
  vmid       : UInt64
  entry      : UInt64
  spEl1      : UInt64
  a0         : UInt64 := 0
  a1         : UInt64 := 0
  a2         : UInt64 := 0
  a3         : UInt64 := 0
  enableNeon : Bool   := false
  unmaskIrq  : Bool   := true
  deriving Inhabited

structure VcpuStats where
  state      : UInt64 := 0
  vmid       : UInt64 := 0
  cptrEl2    : UInt64 := 0
  cpacrEl1   : UInt64 := 0
  exitCode   : UInt64 := 0
  ticksRun   : UInt64 := 0
  enableNeon : Bool   := false
  deriving Inhabited

private structure VirqSlots where
  v0 : UInt64 := 0
  v1 : UInt64 := 0
  v2 : UInt64 := 0
  v3 : UInt64 := 0
  v4 : UInt64 := 0
  v5 : UInt64 := 0
  v6 : UInt64 := 0
  v7 : UInt64 := 0
  deriving Inhabited

initialize isQemuRef           : IO.Ref Bool ← IO.mkRef true
initialize schedBatchActiveRef : IO.Ref Bool ← IO.mkRef false
initialize schedShutdownSecRef : IO.Ref Bool ← IO.mkRef false
initialize currVcpu0Ref        : IO.Ref UInt64 ← IO.mkRef invalidSlot
initialize currVcpu1Ref        : IO.Ref UInt64 ← IO.mkRef invalidSlot
initialize rrCursorRef         : IO.Ref UInt64 ← IO.mkRef 0
initialize quantumTicksRef     : IO.Ref UInt64 ← IO.mkRef 50000
initialize pendingVirqRef      : IO.Ref VirqSlots ← IO.mkRef {}

private def getCurrVcpu (cpu : UInt64) : BaseIO UInt64 :=
  if (cpu &&& 1) == 0 then currVcpu0Ref.get else currVcpu1Ref.get

private def setCurrVcpu (cpu slot : UInt64) : BaseIO Unit :=
  if (cpu &&& 1) == 0 then currVcpu0Ref.set slot else currVcpu1Ref.set slot

private def getVirqSlot (s : VirqSlots) (slot : UInt64) : UInt64 :=
  match slot &&& 7 with
  | 0 => s.v0 | 1 => s.v1 | 2 => s.v2 | 3 => s.v3
  | 4 => s.v4 | 5 => s.v5 | 6 => s.v6 | _ => s.v7

private def setVirqSlot (s : VirqSlots) (slot val : UInt64) : VirqSlots :=
  match slot &&& 7 with
  | 0 => { s with v0 := val } | 1 => { s with v1 := val }
  | 2 => { s with v2 := val } | 3 => { s with v3 := val }
  | 4 => { s with v4 := val } | 5 => { s with v5 := val }
  | 6 => { s with v6 := val } | _ => { s with v7 := val }

private def ctxBase (slot : UInt64) : BaseIO UInt64 := do
  let base ← Hal.vcpuCtxPa
  let stride ← Hal.vcpuCtxStride
  return base + (slot &&& 7) * stride

def resetAllVcpus : BaseIO Unit := do
  let base ← Hal.vcpuCtxPa
  let stride ← Hal.vcpuCtxStride
  Hal.memzero base (maxVcpus.toUInt64 * stride)
  currVcpu0Ref.set invalidSlot
  currVcpu1Ref.set invalidSlot
  rrCursorRef.set 0
  pendingVirqRef.set {}

def createVcpu (slot : UInt64) (cfg : VcpuConfig) : BaseIO Bool := do
  if slot >= maxVcpus.toUInt64 || cfg.vmid >= Stage2.maxVmids.toUInt64 then return false
  let p ← ctxBase slot
  let stride ← Hal.vcpuCtxStride
  Hal.memzero p stride
  let vttbr ← Stage2.vttbrForVmid cfg.vmid
  let cptr  : UInt64 := if cfg.enableNeon then 0 else 0x80000400 -- TCPAC | TFP traps EL1 FP/SIMD to EL2
  let cpacr : UInt64 := (3 : UInt64) <<< 20
  -- Boot EL1 with PSTATE.I=1 until guest installs VBAR_EL1; HCR_EL2.IMO=1 still preempts via CNTHP!
  let spsr  : UInt64 := if cfg.unmaskIrq then spsrEl1hIrqOff else spsrEl1hIrqOff
  Hal.wr64 (p + 0)  cfg.a0
  Hal.wr64 (p + 8)  cfg.a1
  Hal.wr64 (p + 16) cfg.a2
  Hal.wr64 (p + 24) cfg.a3
  Hal.wr64 (p + offElr)   cfg.entry
  Hal.wr64 (p + offSpsr)  spsr
  Hal.wr64 (p + offSpEl1) cfg.spEl1
  Hal.wr64 (p + offCptr)  cptr
  Hal.wr64 (p + offVttbr) vttbr
  Hal.wr64 (p + offVmid)  cfg.vmid
  Hal.wr64 (p + offCpacr) cpacr
  Hal.wr64 (p + offSctlr1) defaultSctlrEl1
  Hal.wr64 (p + offHcr)   defaultHcrEl2
  Hal.wr64 (p + offState) stateReady
  Hal.wr64 (p + offCoreId) invalidSlot
  Hal.wr64 (p + offEnableNeon) (if cfg.enableNeon then 1 else 0)
  let gicOn ← Gicv3.isReady
  Hal.wr64 (p + offIchLr0)  0
  Hal.wr64 (p + offIchVmcr) (if gicOn then (((0xFF : UInt64) <<< 24) ||| 0x2) else 0)
  pendingVirqRef.set (setVirqSlot (← pendingVirqRef.get) slot 0)
  return true

def queueVirtualIrq (slot vIntid : UInt64) : BaseIO Unit := do
  if slot >= maxVcpus.toUInt64 then return ()
  let p ← ctxBase slot
  let lrVal : UInt64 :=
    if vIntid == 0 then 0
    else ((1 : UInt64) <<< 62) ||| ((1 : UInt64) <<< 60) ||| ((0x80 : UInt64) <<< 48) ||| (vIntid &&& 0xFFFFFFFF)
  Hal.wr64 (p + offIchLr0) lrVal
  Hal.wr64 (p + offIchVmcr) (((0xFF : UInt64) <<< 24) ||| 0x2)
  pendingVirqRef.set (setVirqSlot (← pendingVirqRef.get) slot 0)

def getVcpuStats (slot : UInt64) : BaseIO VcpuStats := do
  if slot >= maxVcpus.toUInt64 then return {}
  let p ← ctxBase slot
  return {
    state := ← Hal.rd64 (p + offState)
    vmid := ← Hal.rd64 (p + offVmid)
    cptrEl2 := ← Hal.rd64 (p + offCptr)
    cpacrEl1 := ← Hal.rd64 (p + offCpacr)
    exitCode := ← Hal.rd64 (p + offExitCode)
    ticksRun := ← Hal.rd64 (p + offTicksRun)
    enableNeon := (← Hal.rd64 (p + offEnableNeon)) != 0
  }

private def flushPendingVirqOnCurrentCore (slot : UInt64) : BaseIO Unit := do
  let pv ← pendingVirqRef.get
  let vIntid := getVirqSlot pv slot
  if vIntid != 0 then
    pendingVirqRef.set (setVirqSlot pv slot 0)
    let _ ← Gicv3.injectVirtualIrq 0 vIntid 0x80

private def contextSaveFromTf (slot tfPa : UInt64) : BaseIO Unit := do
  let p ← ctxBase slot
  for i in [:34] do
    let off := i.toUInt64 * 8
    Hal.wr64 (p + off) (← Hal.rd64 (tfPa + off))
  Hal.wr64 (p + offSpEl0)  (← Hal.rdSpEl0)
  Hal.wr64 (p + offTpidr1) (← Hal.rdTpidr1)
  Hal.wr64 (p + offVbar1)  (← Hal.rdVbar1)
  Hal.wr64 (p + offElr1)   (← Hal.rdElr1)
  Hal.wr64 (p + offSpsr1)  (← Hal.rdSpsr1)
  Hal.wr64 (p + offTpidr0) (← Hal.rdTpidr0)
  if ← Gicv3.isReady then
    Hal.wr64 (p + offIchLr0)  (← Hal.rdIchLr0)
    Hal.wr64 (p + offIchVmcr) (← Hal.rdIchVmcr)

/-- Saves a single vCPU's full EL1/EL2 trap frame + system registers into `el2_vcpu_ctx[slot]`
    so `ServiceManager.stepServiceVcpu` can cleanly resume a yielded service guest. -/
def saveVcpuFromTf (slot tfPa : UInt64) : BaseIO Unit := do
  if slot >= maxVcpus.toUInt64 then return ()
  contextSaveFromTf slot tfPa
  let p ← ctxBase slot
  Hal.wr64 (p + offState) stateReady
  Hal.wr64 (p + offCoreId) invalidSlot

private def contextRestoreToTf (slot tfPa : UInt64) : BaseIO Unit := do
  let p ← ctxBase slot
  for i in [:34] do
    let off := i.toUInt64 * 8
    Hal.wr64 (tfPa + off) (← Hal.rd64 (p + off))
  Hal.wrCptr   (← Hal.rd64 (p + offCptr))
  Hal.wrVttbr  (← Hal.rd64 (p + offVttbr))
  Hal.wrCpacr  (← Hal.rd64 (p + offCpacr))
  Hal.wrSctlr1 (← Hal.rd64 (p + offSctlr1))
  Hal.wrHcr    (← Hal.rd64 (p + offHcr))
  Hal.wrSpEl0  (← Hal.rd64 (p + offSpEl0))
  Hal.wrTpidr1 (← Hal.rd64 (p + offTpidr1))
  Hal.wrVbar1  (← Hal.rd64 (p + offVbar1))
  Hal.wrElr1   (← Hal.rd64 (p + offElr1))
  Hal.wrSpsr1  (← Hal.rd64 (p + offSpsr1))
  Hal.wrTpidr0 (← Hal.rd64 (p + offTpidr0))
  if ← Gicv3.isReady then
    Hal.wrIchVmcr (← Hal.rd64 (p + offIchVmcr))
    Hal.wrIchLr0  (← Hal.rd64 (p + offIchLr0))
  flushPendingVirqOnCurrentCore slot

private def wakeExpiredBlocked : BaseIO Unit := do
  let now ← Hal.cntpct
  for i in [:maxVcpus] do
    let p ← ctxBase i.toUInt64
    if (← Hal.rd64 (p + offState)) == stateBlocked then
      let wt ← Hal.rd64 (p + offWakeTick)
      if wt != 0 && now >= wt then
        Hal.wr64 (p + offWakeTick) 0
        Hal.wr64 (p + offState) stateReady

private def pickNextReady (excludeSlot : UInt64 := invalidSlot) : BaseIO (Option UInt64) := do
  let start := (← rrCursorRef.get).toNat
  for k in [:maxVcpus] do
    let idx := ((start + k) % maxVcpus).toUInt64
    if idx != excludeSlot then
      let p ← ctxBase idx
      if (← Hal.rd64 (p + offState)) == stateReady then
        rrCursorRef.set (((idx.toNat + 1) % maxVcpus).toUInt64)
        return some idx
  return none

private def allVcpusDone : BaseIO Bool := do
  for i in [:maxVcpus] do
    let p ← ctxBase i.toUInt64
    let st ← Hal.rd64 (p + offState)
    if st == stateReady || st == stateRunning || st == stateBlocked then
      return false
  return true

/-- Brings Core 1 online via `PSCI_CPU_ON_64` (`el2_secondary_entry -> el2_secondary_main`)
    and enables the EL2 SMP spinlock (`el2_hyp_lock` / `el2_hyp_unlock`). -/
def startSecondaryCore (isQemuVirt : Bool) : BaseIO Bool := do
  isQemuRef.set isQemuVirt
  let _ ← if ← Gicv3.isReady then pure true else Gicv3.initPrimary isQemuVirt
  if (← Hal.cpuOnline 1) != 0 then
    Hal.smpSetEnabled 1
    return true
  Hal.smpSetEnabled 1
  let entryPa ← Hal.secondaryEntryPa
  let mut rc ← Hal.psciCall psciCpuOn64Fid 1 entryPa 1 0
  if rc != 0 && rc != 0xFFFFFFFFFFFFFFFC then
    rc ← Hal.psciCall psciCpuOn64Fid 0x100 entryPa 1 0
  if rc != 0 && rc != 0xFFFFFFFFFFFFFFFC then
    return false
  Hal.hypUnlock
  let mut online := false
  for _ in [:500000] do
    if (← Hal.cpuOnline 1) != 0 then
      online := true
      break
    Hal.dmb
  Hal.hypLock
  return online

@[export silo_el2_secondary_init]
def onSecondaryInit (_cpuId : UInt64) : BaseIO Unit := do
  let isQemu ← isQemuRef.get
  let _ ← Gicv3.initSecondary isQemu

@[export silo_el2_secondary_schedule]
def onSecondarySchedule (cpuId : UInt64) : BaseIO UInt64 := do
  if ← schedShutdownSecRef.get then return shutdownSlot
  if !(← schedBatchActiveRef.get) then return invalidSlot
  wakeExpiredBlocked
  match ← pickNextReady with
  | none => return invalidSlot
  | some slot =>
    let p ← ctxBase slot
    Hal.wr64 (p + offState) stateRunning
    Hal.wr64 (p + offCoreId) cpuId
    setCurrVcpu cpuId slot
    flushPendingVirqOnCurrentCore slot
    Gicv3.armCnthpTicks (← quantumTicksRef.get)
    return slot

@[export silo_el2_lean_irq]
def onLowerIrq (tfPa intid : UInt64) : BaseIO Unit := do
  if intid != Gicv3.ppiCnthp.toUInt64 then return ()
  if !(← schedBatchActiveRef.get) then
    Gicv3.disarmCnthp
    return ()
  wakeExpiredBlocked
  let cpu ← Hal.cpuId
  let curSlot ← getCurrVcpu cpu
  if curSlot < maxVcpus.toUInt64 then
    let p ← ctxBase curSlot
    let ticks ← Hal.rd64 (p + offTicksRun)
    Hal.wr64 (p + offTicksRun) (ticks + 1)
    match ← pickNextReady curSlot with
    | some nextSlot =>
      contextSaveFromTf curSlot tfPa
      Hal.wr64 (p + offState) stateReady
      Hal.wr64 (p + offCoreId) invalidSlot
      let np ← ctxBase nextSlot
      Hal.wr64 (np + offState) stateRunning
      Hal.wr64 (np + offCoreId) cpu
      setCurrVcpu cpu nextSlot
      contextRestoreToTf nextSlot tfPa
    | none =>
      flushPendingVirqOnCurrentCore curSlot
  Gicv3.armCnthpTicks (← quantumTicksRef.get)

private def wakeBlockedVmid (targetVmid cpu : UInt64) : BaseIO UInt64 := do
  let mut woke : UInt64 := 0
  for i in [:maxVcpus] do
    let p ← ctxBase i.toUInt64
    if (← Hal.rd64 (p + offState)) == stateBlocked && (← Hal.rd64 (p + offVmid)) == targetVmid then
      Hal.wr64 (p + offState) stateReady
      Hal.wr64 (p + offWakeTick) 0
      woke := woke + 1
  if woke > 0 then
    Gicv3.sendSgi (if (cpu &&& 1) == 0 then 1 else 0) Gicv3.sgiIpiWake.toUInt64
  return woke

def wakeVmid (targetVmid : UInt64) : BaseIO UInt64 := do
  if !(← schedBatchActiveRef.get) then return 0
  let cpu ← Hal.cpuId
  wakeBlockedVmid targetVmid cpu

private def schedTrapHook (tfPa op a0 : UInt64) : BaseIO Bool := do
  if !(← schedBatchActiveRef.get) then return false
  let cpu ← Hal.cpuId
  let curSlot ← getCurrVcpu cpu
  if curSlot >= maxVcpus.toUInt64 then return false
  let curP ← ctxBase curSlot

  if op == Stage2.hvcIpcNotify then
    if a0 < Stage2.maxVmids.toUInt64 then
      let _ ← wakeBlockedVmid a0 cpu
    return false

  if op == Stage2.hvcYield then
    Hal.wr64 tfPa 1
    contextSaveFromTf curSlot tfPa
    if a0 > 0 then
      let frq ← Hal.cntfrq
      let ticks := (frq * a0) / 1000
      let now ← Hal.cntpct
      Hal.wr64 (curP + offWakeTick) (now + (if ticks == 0 then 1 else ticks))
      Hal.wr64 (curP + offState) stateBlocked
    else
      Hal.wr64 (curP + offState) stateReady
    Hal.wr64 (curP + offCoreId) invalidSlot
    match ← pickNextReady (if a0 > 0 then curSlot else invalidSlot) with
    | some nextSlot =>
      let np ← ctxBase nextSlot
      Hal.wr64 (np + offState) stateRunning
      Hal.wr64 (np + offCoreId) cpu
      setCurrVcpu cpu nextSlot
      contextRestoreToTf nextSlot tfPa
      Gicv3.armCnthpTicks (← quantumTicksRef.get)
      return true
    | none =>
      if a0 == 0 then
        Hal.wr64 (curP + offState) stateRunning
        Hal.wr64 (curP + offCoreId) cpu
        flushPendingVirqOnCurrentCore curSlot
        Gicv3.armCnthpTicks (← quantumTicksRef.get)
        return true
      setCurrVcpu cpu invalidSlot
      Gicv3.disarmCnthp
      Hal.returnVcpu 0
      return true

  if op == Stage2.hvcExit then
    contextSaveFromTf curSlot tfPa
    Hal.wr64 (curP + offState) stateExited
    Hal.wr64 (curP + offExitCode) a0
    Hal.wr64 (curP + offCoreId) invalidSlot
    match ← pickNextReady with
    | some nextSlot =>
      let np ← ctxBase nextSlot
      Hal.wr64 (np + offState) stateRunning
      Hal.wr64 (np + offCoreId) cpu
      setCurrVcpu cpu nextSlot
      contextRestoreToTf nextSlot tfPa
      Gicv3.armCnthpTicks (← quantumTicksRef.get)
      return true
    | none =>
      setCurrVcpu cpu invalidSlot
      Gicv3.disarmCnthp
      if (cpu &&& 1) != 0 then
        Gicv3.sendSgi 0 Gicv3.sgiIpiWake.toUInt64
      Hal.returnVcpu a0
      return true

  return false

/-- Schedules all `ready` vCPUs in `el2_vcpu_ctx[0..7]` concurrently across Core 0 and Core 1
    with `CNTHP` preemptive time-slicing until every vCPU exits (or `maxWaitMs` expires). -/
def runSmpBatch (isQemuVirt : Bool) (quantumMs : UInt64 := 2) (maxWaitMs : UInt64 := 2000) : BaseIO Bool := do
  let secOk ← startSecondaryCore isQemuVirt
  if !secOk then return false
  let frq ← Hal.cntfrq
  let qTicks := (frq * (if quantumMs == 0 then 1 else quantumMs)) / 1000
  quantumTicksRef.set (if qTicks == 0 then 1000 else qTicks)
  Stage2.setSchedTrapHook (some schedTrapHook)
  schedBatchActiveRef.set true

  Gicv3.sendSgi 1 Gicv3.sgiIpiWake.toUInt64

  let deadline := (← Hal.cntpct) + (frq * maxWaitMs) / 1000
  let mut completed := false
  for _ in [:4096] do
    wakeExpiredBlocked
    if ← allVcpusDone then
      completed := true
      break
    if (← Hal.cntpct) >= deadline then
      break
    match ← pickNextReady with
    | some slot =>
      let p ← ctxBase slot
      Hal.wr64 (p + offState) stateRunning
      Hal.wr64 (p + offCoreId) 0
      setCurrVcpu 0 slot
      flushPendingVirqOnCurrentCore slot
      Gicv3.armCnthpTicks (← quantumTicksRef.get)
      let rc ← Hal.callVcpu slot
      Gicv3.disarmCnthp
      let rem ← getCurrVcpu 0
      if rem < maxVcpus.toUInt64 then
        let rp ← ctxBase rem
        if (← Hal.rd64 (rp + offState)) == stateRunning then
          Hal.wr64 (rp + offState) stateExited
          Hal.wr64 (rp + offExitCode) rc
      setCurrVcpu 0 invalidSlot
    | none =>
      Gicv3.sleepCnthpTicks (qTicks / 2)

  Gicv3.disarmCnthp
  schedBatchActiveRef.set false
  Stage2.setSchedTrapHook none
  return completed

end Scheduler

end SiloEl2
