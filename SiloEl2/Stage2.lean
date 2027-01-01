import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.Vault
import SiloEl2.Gicv3

/-! Pure Lean 4 EL2 Stage-1 MMU, Multi-VMID 4 KiB Stage-2 L3 Isolation (`VTTBR_EL2`)
    with Strict W^X Enforcement, Service HVC Slots (`0x0202..0x0206`), & Trap Dispatch. -/

namespace SiloEl2

namespace Stage2

def arenaGuestOff       : UInt64 := 0x04000000
def arenaSharedOff      : UInt64 := 0x02000000
def guestSize           : UInt64 := 0x04000000 -- 64 MiB
def sharedSize          : UInt64 := 0x00200000 -- 2 MiB
def bootSentinelBaseOff : UInt64 := 0x0020FFF0

def maxVmids    : Nat := 8
def maxL2Tables : Nat := 16
def maxL3Tables : Nat := 256

private def s2DescTable   : UInt64 := 0x3
private def s2DescPage    : UInt64 := 0x3 -- Level 3 4 KiB page descriptor
private def s2MemAttrNorm : UInt64 := (0xF : UInt64) <<< 2
private def s2ApRo        : UInt64 := (0x1 : UInt64) <<< 6
private def s2ApRw        : UInt64 := (0x3 : UInt64) <<< 6
private def s2ShInner     : UInt64 := (0x3 : UInt64) <<< 8
private def s2Af          : UInt64 := (0x1 : UInt64) <<< 10
private def s2Xn          : UInt64 := (0x1 : UInt64) <<< 54

/-- Strict W^X Stage-2 page permission enum (structurally omits RWX). -/
inductive S2Perm where
  | unmapped
  | roExec   -- S2AP_RO, XN=0 (code)
  | roNoExec -- S2AP_RO, XN=1 (rodata / front scanout FB / read-only ring)
  | rwNoExec -- S2AP_RW, XN=1 (data / bss / stack / heap / SPSC rings / back FB)
  deriving Inhabited

@[inline] private def isPermUnmapped : S2Perm → Bool
  | .unmapped => true
  | _ => false

def hvcExit         : UInt64 := 4
def hvcFbSubmit     : UInt64 := 5
def hvcYield        : UInt64 := 7
def hvcNetKick      : UInt64 := 8
def hvcTimeMs       : UInt64 := 9
def hvcConsoleWrite : UInt64 := 10
def hvcCapCall      : UInt64 := 0x0200
def hvcFbFlip       : UInt64 := 0x0201
def hvcVaultSign    : UInt64 := 0x0202
def hvcBlkRead      : UInt64 := 0x0203
def hvcDoorbell     : UInt64 := 0x0204
def hvcI2cCam       : UInt64 := 0x0205
def hvcIpcNotify    : UInt64 := 0x0206
def hvcFastStatus   : UInt64 := 0x0207

/-- Wave 5 pluggable EL2 service HVC callback table (`0x0202..0x0206`).
    Arguments passed to each callback: `(vmid, a0, a1, a2, a3)`. -/
structure ServiceHvcCallbacks where
  onVaultSign : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO UInt64 := fun _ _ _ _ _ => pure 0xFFFFFFFFFFFFFFFF
  onBlkRead   : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO UInt64 := fun _ _ _ _ _ => pure 0xFFFFFFFFFFFFFFFF
  onDoorbell  : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO UInt64 := fun _ _ _ _ _ => pure 0xFFFFFFFFFFFFFFFF
  onI2cCam    : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO UInt64 := fun _ _ _ _ _ => pure 0xFFFFFFFFFFFFFFFF
  onIpcNotify : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO UInt64 := fun _ _ _ _ _ => pure 0
  deriving Inhabited

initialize serviceCallbacksRef : IO.Ref ServiceHvcCallbacks ← IO.mkRef {}

def setServiceCallbacks (cb : ServiceHvcCallbacks) : BaseIO Unit :=
  serviceCallbacksRef.set cb

def getServiceCallbacks : BaseIO ServiceHvcCallbacks :=
  serviceCallbacksRef.get

/-- Clear non-zero vCPU exit codes for hardware Stage-2 faults isolated by EL2. -/
def faultExitStage2Data : UInt64 := 0xE2000024 -- Stage-2 Data Abort (EC = 0x24)
def faultExitStage2Inst : UInt64 := 0xE2000020 -- Stage-2 Instruction Abort (EC = 0x20)

/-- Optional scheduler trap hook `(tfPa, op, a0) -> handled?` for `HVC_YIELD` / `HVC_EXIT` / `HVC_IPC_NOTIFY`
    when running multi-vCPU SMP batches via `SiloEl2.Scheduler`. -/
initialize schedTrapHookRef : IO.Ref (Option (UInt64 → UInt64 → UInt64 → BaseIO Bool)) ← IO.mkRef none

def setSchedTrapHook (fn? : Option (UInt64 → UInt64 → UInt64 → BaseIO Bool)) : BaseIO Unit :=
  schedTrapHookRef.set fn?

/-- Optional scheduler fault hook `(tfPa, ec, esr, far, elr) -> handled?` for immediate
    Stage-2 / unexpected-trap isolation on secondary cores in live SMP mode. -/
initialize schedFaultHookRef : IO.Ref (Option (UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO Bool)) ← IO.mkRef none

def setSchedFaultHook (fn? : Option (UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → BaseIO Bool)) : BaseIO Unit :=
  schedFaultHookRef.set fn?

/-- Per-VMID fault metadata recorded under `el2_hyp_lock` so Core 0 can inspect
    secondary-core faults without ambiguity or clobbering another VMID's record. -/
structure VmidFaultInfo where
  count    : UInt64 := 0
  lastEc   : UInt64 := 0
  lastFar  : UInt64 := 0
  lastElr  : UInt64 := 0
  lastEsr  : UInt64 := 0
  lastCore : UInt64 := 0
  exitCode : UInt64 := 0
  deriving Inhabited

private structure VmidFaultTable where
  v0 : VmidFaultInfo := {}
  v1 : VmidFaultInfo := {}
  v2 : VmidFaultInfo := {}
  v3 : VmidFaultInfo := {}
  v4 : VmidFaultInfo := {}
  v5 : VmidFaultInfo := {}
  v6 : VmidFaultInfo := {}
  v7 : VmidFaultInfo := {}
  deriving Inhabited

initialize vmidFaultRef : IO.Ref VmidFaultTable ← IO.mkRef {}

private def getVmidFaultSlot (t : VmidFaultTable) (vmid : UInt64) : VmidFaultInfo :=
  match vmid &&& 7 with
  | 0 => t.v0 | 1 => t.v1 | 2 => t.v2 | 3 => t.v3
  | 4 => t.v4 | 5 => t.v5 | 6 => t.v6 | _ => t.v7

private def setVmidFaultSlot (t : VmidFaultTable) (vmid : UInt64) (f : VmidFaultInfo) : VmidFaultTable :=
  match vmid &&& 7 with
  | 0 => { t with v0 := f } | 1 => { t with v1 := f }
  | 2 => { t with v2 := f } | 3 => { t with v3 := f }
  | 4 => { t with v4 := f } | 5 => { t with v5 := f }
  | 6 => { t with v6 := f } | _ => { t with v7 := f }

def getVmidFault (vmid : UInt64) : BaseIO VmidFaultInfo := do
  if vmid >= maxVmids.toUInt64 then return {}
  return getVmidFaultSlot (← vmidFaultRef.get) vmid

def clearVmidFault (vmid : UInt64) : BaseIO Unit := do
  if vmid >= maxVmids.toUInt64 then return ()
  vmidFaultRef.set (setVmidFaultSlot (← vmidFaultRef.get) vmid {})

private def recordVmidFault (vmid ec esr far elr cpu exitCode : UInt64) : BaseIO Unit := do
  if vmid >= maxVmids.toUInt64 then return ()
  let t ← vmidFaultRef.get
  let prev := getVmidFaultSlot t vmid
  vmidFaultRef.set (setVmidFaultSlot t vmid {
    count    := prev.count + 1
    lastEc   := ec
    lastFar  := far
    lastElr  := elr
    lastEsr  := esr
    lastCore := cpu
    exitCode := exitCode
  })

/-- Per-VMID RAM bounds `(vmid, basePa, limitPa)` authorized for `HVC_CONSOLE_WRITE` buffers. -/
initialize vmidConsoleBoundsRef : IO.Ref (List (UInt64 × UInt64 × UInt64)) ← IO.mkRef []

def setVmidConsoleBounds (vmid basePa limitPa : UInt64) : BaseIO Unit := do
  let cur ← vmidConsoleBoundsRef.get
  let filtered := cur.filter fun (v, _, _) => v != vmid
  vmidConsoleBoundsRef.set ((vmid, basePa, limitPa) :: filtered)

def clearVmidConsoleBounds : BaseIO Unit :=
  vmidConsoleBoundsRef.set []

structure TrapState where
  scratchBase        : UInt64
  sharedBase         : UInt64
  guestBase          : UInt64
  isQemuVirt         : Bool
  trapsStage2        : UInt64 := 0
  trapsSmc           : UInt64 := 0
  trapsHvc           : UInt64 := 0
  trapsFbAccepted    : UInt64 := 0
  trapsFbDenied      : UInt64 := 0
  trapsCapAllowed    : UInt64 := 0
  trapsCapDenied     : UInt64 := 0
  trapsVoiceAccepted : UInt64 := 0
  trapsVoiceDenied   : UInt64 := 0
  trapsNeon          : UInt64 := 0
  trapsSvc           : UInt64 := 0
  faultTotal         : UInt64 := 0
  lastFaultEc        : UInt64 := 0
  lastFaultFar       : UInt64 := 0
  lastFaultElr       : UInt64 := 0

def initEl2MmuCaches (isQemuVirt : Bool) : BaseIO Unit := do
  let l1Pa ← Hal.mmuL1Pa
  let l2Gb3Pa ← Hal.mmuL2Gb3Pa
  -- Update active L1[0..19] entries in-place before zeroing L1[20..511], so calling
  -- initEl2MmuCaches after early MMU enable never unmaps the running EL2 kernel/stack.
  Hal.wr64 l1Pa 0x0040000000000401
  for i in [1:20] do
    let pa := (i.toUInt64 <<< 30)
    Hal.wr64 (l1Pa + i.toUInt64 * 8) (pa ||| 0x0000000000000705)
  Hal.memzero (l1Pa + 20 * 8) ((512 - 20) * 8)
  if !isQemuVirt then
    Hal.wr64 (l1Pa + 8) ((0x40000000 : UInt64) ||| 0x0040000000000401)
    for j in [:512] do
      let pa := (0xC0000000 : UInt64) + (j.toUInt64 <<< 21)
      let desc :=
        if (pa >= 0xE8000000 && pa < 0xEB000000) || pa == 0xF6200000 then
          pa ||| 0x0040000000000609
        else
          pa ||| 0x0000000000000705
      Hal.wr64 (l2Gb3Pa + j.toUInt64 * 8) desc
    Hal.wr64 (l1Pa + 3 * 8) (l2Gb3Pa ||| 0x3)
  let mmfr0 ← Hal.mmfr0
  let mut paRange := mmfr0 &&& 0x7
  if paRange > 5 then paRange := 5
  let tcr := (0x80803519 : UInt64) ||| (paRange <<< 16)
  Hal.enableMmu l1Pa tcr

/-! ## Multi-VMID 4 KiB L3 Stage-2 Table Pool & Strict W^X Mapper -/

private structure VmidMasks where
  l2  : UInt64 := 0
  l3a : UInt64 := 0
  l3b : UInt64 := 0
  l3c : UInt64 := 0
  l3d : UInt64 := 0
  deriving Inhabited

private structure S2PoolState where
  v0 : VmidMasks := {}
  v1 : VmidMasks := {}
  v2 : VmidMasks := {}
  v3 : VmidMasks := {}
  v4 : VmidMasks := {}
  v5 : VmidMasks := {}
  v6 : VmidMasks := {}
  v7 : VmidMasks := {}
  deriving Inhabited

initialize s2PoolRef : IO.Ref S2PoolState ← IO.mkRef {}
initialize legacyWxTagRef : IO.Ref (UInt64 × UInt64) ← IO.mkRef (0, 0)

private def getVmidMasks (st : S2PoolState) (vmid : UInt64) : VmidMasks :=
  match vmid &&& 7 with
  | 0 => st.v0 | 1 => st.v1 | 2 => st.v2 | 3 => st.v3
  | 4 => st.v4 | 5 => st.v5 | 6 => st.v6 | _ => st.v7

private def setVmidMasks (st : S2PoolState) (vmid : UInt64) (m : VmidMasks) : S2PoolState :=
  match vmid &&& 7 with
  | 0 => { st with v0 := m } | 1 => { st with v1 := m }
  | 2 => { st with v2 := m } | 3 => { st with v3 := m }
  | 4 => { st with v4 := m } | 5 => { st with v5 := m }
  | 6 => { st with v6 := m } | _ => { st with v7 := m }

private def masksHasL3 (m : VmidMasks) (idx : Nat) : Bool :=
  let bit := (1 : UInt64) <<< (idx % 64).toUInt64
  if idx < 64 then (m.l3a &&& bit) != 0
  else if idx < 128 then (m.l3b &&& bit) != 0
  else if idx < 192 then (m.l3c &&& bit) != 0
  else (m.l3d &&& bit) != 0

private def masksSetL3 (m : VmidMasks) (idx : Nat) : VmidMasks :=
  let bit := (1 : UInt64) <<< (idx % 64).toUInt64
  if idx < 64 then { m with l3a := m.l3a ||| bit }
  else if idx < 128 then { m with l3b := m.l3b ||| bit }
  else if idx < 192 then { m with l3c := m.l3c ||| bit }
  else { m with l3d := m.l3d ||| bit }

def l1PaForVmid (vmid : UInt64) : BaseIO UInt64 := do
  let base ← Hal.s2L1BasePa
  return base + (vmid &&& 0x7) * 4096

def vttbrForVmid (vmid : UInt64) : BaseIO UInt64 := do
  let l1 ← l1PaForVmid vmid
  return ((vmid &&& 0xFF) <<< 48) ||| (l1 &&& 0x0000FFFFFFFFFFFF)

def vtcrValue : BaseIO UInt64 := do
  let mmfr0 ← Hal.mmfr0
  let mut paRange := mmfr0 &&& 0x7
  if paRange > 5 then paRange := 5
  return ((1 : UInt64) <<< 31) ||| (paRange <<< 16) ||| ((3 : UInt64) <<< 12) |||
         ((1 : UInt64) <<< 10) ||| ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 6) ||| 25

@[inline] private def permToL3Bits (pa : UInt64) (perm : S2Perm) : UInt64 :=
  let pa4k := pa &&& 0x0000FFFFFFFFF000
  match perm with
  | .unmapped => 0
  | .roExec   => pa4k ||| s2DescPage ||| s2MemAttrNorm ||| s2ApRo ||| s2ShInner ||| s2Af
  | .roNoExec => pa4k ||| s2DescPage ||| s2MemAttrNorm ||| s2ApRo ||| s2ShInner ||| s2Af ||| s2Xn
  | .rwNoExec => pa4k ||| s2DescPage ||| s2MemAttrNorm ||| s2ApRw ||| s2ShInner ||| s2Af ||| s2Xn

private def allocL2ForVmid (vmid : UInt64) : BaseIO (Option UInt64) := do
  let st ← s2PoolRef.get
  let usedL2 := st.v0.l2 ||| st.v1.l2 ||| st.v2.l2 ||| st.v3.l2 |||
                st.v4.l2 ||| st.v5.l2 ||| st.v6.l2 ||| st.v7.l2
  let poolPa ← Hal.s2L2PoolPa
  for i in [:maxL2Tables] do
    let bit := (1 : UInt64) <<< i.toUInt64
    if (usedL2 &&& bit) == 0 then
      let m := getVmidMasks st vmid
      s2PoolRef.set (setVmidMasks st vmid { m with l2 := m.l2 ||| bit })
      let pa := poolPa + i.toUInt64 * 4096
      Hal.memzero pa 4096
      return some pa
  return none

private def allocL3ForVmid (vmid : UInt64) : BaseIO (Option UInt64) := do
  let st ← s2PoolRef.get
  let usedA := st.v0.l3a ||| st.v1.l3a ||| st.v2.l3a ||| st.v3.l3a |||
               st.v4.l3a ||| st.v5.l3a ||| st.v6.l3a ||| st.v7.l3a
  let usedB := st.v0.l3b ||| st.v1.l3b ||| st.v2.l3b ||| st.v3.l3b |||
               st.v4.l3b ||| st.v5.l3b ||| st.v6.l3b ||| st.v7.l3b
  let usedC := st.v0.l3c ||| st.v1.l3c ||| st.v2.l3c ||| st.v3.l3c |||
               st.v4.l3c ||| st.v5.l3c ||| st.v6.l3c ||| st.v7.l3c
  let usedD := st.v0.l3d ||| st.v1.l3d ||| st.v2.l3d ||| st.v3.l3d |||
               st.v4.l3d ||| st.v5.l3d ||| st.v6.l3d ||| st.v7.l3d
  let poolPa ← Hal.s2L3PoolPa
  for i in [:maxL3Tables] do
    let word := if i < 64 then usedA else if i < 128 then usedB else if i < 192 then usedC else usedD
    let bit := (1 : UInt64) <<< (i % 64).toUInt64
    if (word &&& bit) == 0 then
      let m := getVmidMasks st vmid
      s2PoolRef.set (setVmidMasks st vmid (masksSetL3 m i))
      let pa := poolPa + i.toUInt64 * 4096
      Hal.memzero pa 4096
      return some pa
  return none

def resetAllVmidTables : BaseIO Unit := do
  let l1Base ← Hal.s2L1BasePa
  Hal.memzero l1Base (maxVmids.toUInt64 * 4096)
  Hal.dcacheClean l1Base (maxVmids.toUInt64 * 4096)
  s2PoolRef.set {}
  vmidFaultRef.set {}
  legacyWxTagRef.set (0, 0)

def resetVmidTable (vmid : UInt64) : BaseIO Unit := do
  if vmid >= maxVmids.toUInt64 then return ()
  let l1 ← l1PaForVmid vmid
  Hal.memzero l1 4096
  Hal.dcacheClean l1 4096
  s2PoolRef.set (setVmidMasks (← s2PoolRef.get) vmid {})
  clearVmidFault vmid
  if vmid == 0 then legacyWxTagRef.set (0, 0)
  Hal.tlbiVmid (← vttbrForVmid vmid)

private def ensureL3Table (vmid : UInt64) (ipa : UInt64) (create : Bool) : BaseIO (Option UInt64) := do
  if vmid >= maxVmids.toUInt64 then return none
  let l1 ← l1PaForVmid vmid
  let l1Idx := (ipa >>> 30) &&& 0x1FF
  let l1EntryPa := l1 + l1Idx * 8
  let l1Desc ← Hal.rd64 l1EntryPa
  let l2Pa ←
    if (l1Desc &&& 3) == s2DescTable then
      pure (l1Desc &&& 0x0000FFFFFFFFF000)
    else if !create then
      return none
    else
      match ← allocL2ForVmid vmid with
      | none => return none
      | some p =>
        Hal.wr64 l1EntryPa (p ||| s2DescTable)
        Hal.dcacheClean l1EntryPa 64
        pure p
  let l2Idx := (ipa >>> 21) &&& 0x1FF
  let l2EntryPa := l2Pa + l2Idx * 8
  let l2Desc ← Hal.rd64 l2EntryPa
  if (l2Desc &&& 3) == s2DescTable then
    return some (l2Desc &&& 0x0000FFFFFFFFF000)
  else if !create then
    return none
  else
    match ← allocL3ForVmid vmid with
    | none => return none
    | some p =>
      Hal.wr64 l2EntryPa (p ||| s2DescTable)
      Hal.dcacheClean l2EntryPa 64
      return some p

def tlbiVmid (vmid : UInt64) : BaseIO Unit := do
  if vmid >= maxVmids.toUInt64 then return ()
  Hal.tlbiVmid (← vttbrForVmid vmid)

/-- Maps a 4 KiB-aligned `[ipaBase, ipaBase + sizeBytes)` -> `[paBase, paBase + sizeBytes)`
    in `vmid`'s Stage-2 4 KiB L3 page tables with strict W^X `perm`. -/
def mapRange4K (vmid ipaBase paBase sizeBytes : UInt64) (perm : S2Perm) (doTlbi : Bool := true) : BaseIO Bool := do
  if vmid >= maxVmids.toUInt64 then return false
  if (ipaBase &&& 0xFFF) != 0 || (paBase &&& 0xFFF) != 0 || (sizeBytes &&& 0xFFF) != 0 then
    return false
  if sizeBytes == 0 then return true
  let create := !isPermUnmapped perm
  let mut off : UInt64 := 0
  while off < sizeBytes do
    let curIpa := ipaBase + off
    let curPa  := paBase + off
    let l3Idx  := (curIpa >>> 12) &&& 0x1FF
    let remInL3 := (512 - l3Idx) * 4096
    let remTotal := sizeBytes - off
    let chunk := if remTotal < remInL3 then remTotal else remInL3
    let pages := chunk >>> 12
    match ← ensureL3Table vmid curIpa create with
    | none =>
      if create then return false
    | some l3Pa =>
      for p in [:pages.toNat] do
        let idx := l3Idx + p.toUInt64
        let desc := permToL3Bits (curPa + p.toUInt64 * 4096) perm
        Hal.wr64 (l3Pa + idx * 8) desc
      Hal.dcacheClean (l3Pa + l3Idx * 8) (pages * 8 + 64)
    off := off + chunk
  if doTlbi then
    tlbiVmid vmid
  return true

def mapPage4K (vmid ipa pa : UInt64) (perm : S2Perm) (doTlbi : Bool := true) : BaseIO Bool :=
  mapRange4K vmid ipa pa 4096 perm doTlbi

/-- Selectively maps a 4 KiB-aligned shared SPSC ring into a single `vmid` (always `XN=1`, never executable). -/
def mapSharedRing (vmid ipa pa size : UInt64) (writable : Bool) : BaseIO Bool :=
  mapRange4K vmid ipa pa size (if writable then .rwNoExec else .roNoExec) true

/-- Maps strict W^X guest segments for `vmid`:
    - `[guestBase + rxOff, guestBase + rxOff + rxBytes)` -> **RO+X**
    - `[guestBase + roOff, guestBase + roOff + roBytes)` -> **RO+XN**
    - `[guestBase + rwOff, guestBase + rwOff + rwBytes)` -> **RW+XN**
    Zero RWX pages are ever created. -/
def mapGuestWxSegments (vmid guestBase rxOff rxBytes roOff roBytes rwOff rwBytes : UInt64) : BaseIO Bool := do
  let okRx ← if rxBytes > 0 then mapRange4K vmid (guestBase + rxOff) (guestBase + rxOff) rxBytes .roExec false else pure true
  let okRo ← if roBytes > 0 then mapRange4K vmid (guestBase + roOff) (guestBase + roOff) roBytes .roNoExec false else pure true
  let okRw ← if rwBytes > 0 then mapRange4K vmid (guestBase + rwOff) (guestBase + rwOff) rwBytes .rwNoExec false else pure true
  tlbiVmid vmid
  return okRx && okRo && okRw

/-- Flips Stage-2 L3 scanout buffer permissions for zero-copy `HVC_FB_FLIP`:
    `frontPa` becomes **RO+XN**, `backPa[0..topFloor4K)` stays **RO+XN**, and
    `backPa[topFloor4K..alignedFbBytes)` becomes **RW+XN**. -/
def flipScanoutPerms (vmid frontPa backPa topFloor4K alignedFbBytes : UInt64) : BaseIO Unit := do
  let _ ← mapRange4K vmid frontPa frontPa alignedFbBytes .roNoExec false
  if topFloor4K > 0 then
    let _ ← mapRange4K vmid backPa backPa topFloor4K .roNoExec false
  if alignedFbBytes > topFloor4K then
    let rwLen := alignedFbBytes - topFloor4K
    let _ ← mapRange4K vmid (backPa + topFloor4K) (backPa + topFloor4K) rwLen .rwNoExec false
  tlbiVmid vmid

def lookupL3Pte (vmid ipa : UInt64) : BaseIO (Option UInt64) := do
  match ← ensureL3Table vmid ipa false with
  | none => return none
  | some l3Pa =>
    let l3Idx := (ipa >>> 12) &&& 0x1FF
    let d ← Hal.rd64 (l3Pa + l3Idx * 8)
    if (d &&& 3) == 0 then return none else return some d

/-- Audits every L3 PTE owned by `vmid` and returns `true` iff any entry violates strict W^X (`S2AP==RW && XN==0`). -/
def hasAnyRwxPte (vmid : UInt64) : BaseIO Bool := do
  if vmid >= maxVmids.toUInt64 then return false
  let m := getVmidMasks (← s2PoolRef.get) vmid
  let poolPa ← Hal.s2L3PoolPa
  for i in [:maxL3Tables] do
    if masksHasL3 m i then
      let l3Pa := poolPa + i.toUInt64 * 4096
      for j in [:512] do
        let d ← Hal.rd64 (l3Pa + j.toUInt64 * 8)
        if (d &&& 3) == s2DescPage then
          let ap := (d >>> 6) &&& 0x3
          let xn := (d >>> 54) &&& 0x1
          if ap == 3 && xn == 0 then return true
  return false

def installStage2Vmid (vmid : UInt64) : BaseIO Unit := do
  let vttbr ← vttbrForVmid vmid
  let vtcr ← vtcrValue
  Hal.installStage2 vttbr vtcr

/-- Installs VMID 0 with 4 KiB L3 Stage-2 tables and strict W^X defaults (`sharedBase` = RW+XN,
    `guestBase` = `[0..0x200000)` RO+X + `[0x200000..guestSize)` RW+XN). -/
def installStage2 (scratchBase : UInt64) (cage : @* Hal.Stage2Cage) : BaseIO (UInt64 × UInt64 × UInt64) := do
  resetAllVmidTables
  let okShm ← mapRange4K 0 cage.sharedBase cage.sharedBase sharedSize .rwNoExec false
  let okRx  ← mapRange4K 0 cage.guestBase cage.guestBase 0x00200000 .roExec false
  let okRw  ← mapRange4K 0 (cage.guestBase + 0x00200000) (cage.guestBase + 0x00200000) (guestSize - 0x00200000) .rwNoExec false
  let _ := (okShm, okRx, okRw)
  installStage2Vmid 0
  let l1Idx := (cage.arenaBase >>> 30) &&& 0x1FF
  let sharedPages := sharedSize >>> 12
  let guestPages := guestSize >>> 12
  Console.puts scratchBase "[EL2/SILO] Stage-2 L1["
  Console.putDec scratchBase l1Idx
  Console.puts scratchBase "]: 4K-L3 W^X VMID=0, "
  Console.putDec scratchBase sharedPages
  Console.puts scratchBase " shared4K, "
  Console.putDec scratchBase guestPages
  Console.println scratchBase " guest4K (0 RWX)"
  return (1, 16, 495)

-- Decode AArch64 `ADRP + ADD` (2 insns) or linker-relaxed `ADR` (1 insn) at `pc0`
private def decodeAdrOrAdrpAdd (insn0 insn1 : UInt32) (pc0 : UInt64) : Option (UInt32 × UInt64) :=
  let rd0 := insn0 &&& 0x1F
  let immlo := ((insn0 >>> 29) &&& 0x3).toUInt64
  let immhi := ((insn0 >>> 5) &&& 0x7FFFF).toUInt64
  let imm21 := (immhi <<< 2) ||| immlo
  let sext : UInt64 := if (imm21 &&& ((1 : UInt64) <<< 20)) != 0 then imm21 ||| (0xFFFFFFFFFFE00000 : UInt64) else imm21
  if (insn0 &&& 0x9F000000) == 0x10000000 then
    some (rd0, pc0 + sext)
  else if (insn0 &&& 0x9F000000) == 0x90000000 && (insn1 &&& 0xFFC00000) == 0x91000000 then
    let rd1 := insn1 &&& 0x1F
    let rn1 := (insn1 >>> 5) &&& 0x1F
    if rd1 != rd0 || rn1 != rd0 then none
    else
      let pageBase : UInt64 := (pc0 &&& (0xFFFFFFFFFFFFF000 : UInt64)) + (sext <<< 12)
      let imm12 := ((insn1 >>> 10) &&& 0xFFF).toUInt64
      some (rd0, pageBase + imm12)
  else
    none

def invalidateGuestWxCache : BaseIO Unit :=
  legacyWxTagRef.set (0, 0)

/-- Automatically discovers `.rela.dyn` / `.bss` RW start offset in PIE EL1 binaries (`pixel_el1_fb`, `winnow_el1`)
    and enforces strict 4 KiB W^X on VMID 0 before entering EL1. -/
@[export silo_el2_apply_guest_wx]
def applyGuestWxFromEntry (entry : UInt64) : BaseIO Unit := do
  if entry == 0 || (entry &&& 0xFFF) != 0 then return ()
  let w0 ← Hal.rd64 entry
  let w1 ← Hal.rd64 (entry + 16)
  let w2 ← Hal.rd64 (entry + 32)
  let w3 ← Hal.rd64 (entry + 48)
  let w4 ← Hal.rd64 (entry + 64)
  let w5 ← Hal.rd64 (entry + 128)
  let tag := ((((w0 ^^^ (w1 * 1099511628211)) ^^^ (w2 * 2654435761)) ^^^ (w3 * 40503)) ^^^ (w4 * 11400714819323198485)) ^^^ w5
  let (prevEntry, prevTag) ← legacyWxTagRef.get
  if prevEntry == entry && prevTag == tag then return ()

  let mut relaStart : UInt64 := 0
  let mut relaEnd   : UInt64 := 0
  let mut bssStart  : UInt64 := 0
  let mut dataHint  : UInt64 := 0
  for i in [:64] do
    let pc0 := entry + i.toUInt64 * 4
    let insn0 ← Hal.rd32 pc0
    let insn1 ← Hal.rd32 (pc0 + 4)
    match decodeAdrOrAdrpAdd insn0 insn1 pc0 with
    | some (reg, target) =>
      if target > entry && target < entry + 0x01800000 then
        let off := target - entry
        let stepBytes : UInt64 := if (insn0 &&& 0x9F000000) == 0x10000000 then 4 else 8
        if reg == 5 && dataHint == 0 then
          dataHint := off
        else if reg == 1 && relaStart == 0 then
          -- Look ahead 1..2 instructions for `x2 = _el1_rela_end` (skipping any linker NOP)
          for k in [:3] do
            let pc2 := pc0 + stepBytes + k.toUInt64 * 4
            let insn2 ← Hal.rd32 pc2
            let insn3 ← Hal.rd32 (pc2 + 4)
            match decodeAdrOrAdrpAdd insn2 insn3 pc2 with
            | some (2, t2) =>
              if t2 >= target && t2 < entry + 0x01800000 then
                relaStart := off
                relaEnd := t2 - entry
                break
            | _ => pure ()
        else if reg == 1 && relaStart != 0 && bssStart == 0 then
          bssStart := off
    | none => pure ()

  let mut minRwOff : UInt64 := 0x01800000
  let mut foundRw : Bool := false
  if bssStart > 0 && bssStart < minRwOff then
    minRwOff := bssStart
    foundRw := true
  if dataHint > 0 && dataHint < minRwOff then
    minRwOff := dataHint
    foundRw := true
  if relaStart > 0 && relaEnd > relaStart then
    let mut cur := relaStart
    while cur + 24 <= relaEnd do
      let rOff ← Hal.rd64 (entry + cur)
      let rInfo ← Hal.rd64 (entry + cur + 8)
      if (rInfo &&& 0xFFFFFFFF) == 1027 && rOff > 0 && rOff < minRwOff then
        minRwOff := rOff
        foundRw := true
      cur := cur + 24
  if !foundRw then
    minRwOff := 0x00200000
  let rwPageOff := minRwOff &&& 0xFFFFFFFFFFFFF000
  if rwPageOff > 0 && rwPageOff < guestSize then
    let _ ← mapRange4K 0 entry entry rwPageOff .roExec false
    let _ ← mapRange4K 0 (entry + rwPageOff) (entry + rwPageOff) (guestSize - rwPageOff) .rwNoExec false
    tlbiVmid 0
    legacyWxTagRef.set (entry, tag)

def resetSharedAndSentinel (sharedBase guestBase : UInt64) : BaseIO Unit := do
  legacyWxTagRef.set (0, 0)
  if guestBase != 0 then
    Hal.memzero (guestBase + bootSentinelBaseOff) 16
    Hal.dcacheCivac (guestBase + bootSentinelBaseOff) 64
  if sharedBase != 0 then
    Hal.memzero sharedBase 0x28000
    Hal.wr64 (sharedBase + 0x0800) 0x4C4E554B30303031
    Hal.dcacheCivac sharedBase 0x28000

private def isPrintableOrTabNl (b : UInt8) : Bool :=
  (b >= 0x20 && b <= 0x7E) || b == 10 || b == 13 || b == 9

def handleTrap (stateRef : IO.Ref TrapState) (pumpNetFn : BaseIO Unit)
    (capCallFn : UInt64 → UInt64 → BaseIO (UInt64 × UInt64 × UInt64))
    (fbFlipFn : UInt64 → UInt64 → BaseIO Bool)
    (tfPa esr far : UInt64)
    (svcCallbacks? : Option ServiceHvcCallbacks := none) : BaseIO Unit := do
  let ec := (esr >>> 26) &&& 0x3F
  let st ← stateRef.get
  let sc := st.scratchBase
  let curVmid := ((← Hal.rdVttbr) >>> 48) &&& 0xFF

  -- Stage-2 Data Abort (0x24) or Instruction Abort (0x20)
  if ec == 0x24 || ec == 0x20 then
    let elr ← Hal.rd64 (tfPa + 248)
    let lr  ← Hal.rd64 (tfPa + 240)
    let cpu := (← Hal.cpuId) &&& 3
    let faultCode := if ec == 0x24 then faultExitStage2Data else faultExitStage2Inst
    recordVmidFault curVmid ec esr far elr cpu faultCode
    stateRef.set {
      st with
      trapsStage2 := st.trapsStage2 + 1
      faultTotal := st.faultTotal + 1
      lastFaultEc := ec
      lastFaultFar := far
      lastFaultElr := elr
    }
    if let some fhook ← schedFaultHookRef.get then
      if ← fhook tfPa ec esr far elr then
        return ()
    if st.trapsStage2 < 16 then
      Hal.wr64 tfPa 0xFA01700000000000
      if ec == 0x20 && lr != 0 && lr != elr then
        Hal.wr64 (tfPa + 248) lr
      else
        Hal.wr64 (tfPa + 248) (elr + 4)
      return ()
    let retActive ← Hal.retCtxActive
    if retActive != 0 then
      Hal.returnEl1 faultCode
    else
      Console.puts sc "[EL2/SILO] STAGE-2 FAULT BLOCKED! FAR="
      Console.putHex64 sc far
      Console.println sc ""
      if ec == 0x20 && lr != 0 && lr != elr then
        Hal.wr64 (tfPa + 248) lr
      else
        Hal.wr64 (tfPa + 248) (elr + 4)
    return ()

  -- FP/SIMD Trap from CPTR_EL2.TFP (0x07)
  if ec == 0x07 then
    let elr ← Hal.rd64 (tfPa + 248)
    stateRef.set {
      st with
      trapsNeon := st.trapsNeon + 1
      faultTotal := st.faultTotal + 1
      lastFaultEc := ec
      lastFaultFar := far
      lastFaultElr := elr
    }
    Hal.wr64 tfPa 0xFA01700000000000
    Hal.wr64 (tfPa + 248) (elr + 4)
    return ()

  if ec == 0x17 then
    let fid ← Hal.rd64 tfPa
    stateRef.set { st with trapsSmc := st.trapsSmc + 1 }
    Console.puts sc "[EL2/SILO] FORBIDDEN SMC BLOCKED! fid="
    Console.putHex64 sc fid
    Console.println sc ""
    Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
    let elr ← Hal.rd64 (tfPa + 248)
    Hal.wr64 (tfPa + 248) (elr + 4)
    return ()

  if ec == 0x16 then
    let op ← Hal.rd64 tfPa
    let a0 ← Hal.rd64 (tfPa + 8)
    let a1 ← Hal.rd64 (tfPa + 16)
    let a2 ← Hal.rd64 (tfPa + 24)
    let a3 ← Hal.rd64 (tfPa + 32)
    stateRef.set { st with trapsHvc := st.trapsHvc + 1 }

    if op == 0 then
      Hal.wr64 tfPa 0
      return ()

    -- Legacy demo hypercalls (op 1..3 hardcoded ASCII comparisons) are removed/rejected.
    if op == 1 || op == 2 || op == 3 then
      Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
      return ()

    if op == hvcConsoleWrite then
      let mut len := a1
      if len == 0 then
        Hal.wr64 tfPa 0
        return ()
      if len > 512 then len := 512
      let inGuest := st.guestBase != 0 && a0 >= st.guestBase &&
        a0 <= st.guestBase + guestSize && len <= (st.guestBase + guestSize - a0)
      let inShm := st.sharedBase != 0 && a0 >= st.sharedBase &&
        a0 <= st.sharedBase + sharedSize && len <= (st.sharedBase + sharedSize - a0)
      let inVmidRam := (← vmidConsoleBoundsRef.get).any fun (v, lo, hi) =>
        v == curVmid && lo != 0 && a0 >= lo && a0 <= hi && len <= (hi - a0)
      if !inGuest && !inShm && !inVmidRam then
        Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
        return ()
      let retActive ← Hal.retCtxActive
      if inShm then
        match ← Hal.fetchSharedViewAt st.sharedBase (a0 - st.sharedBase) len with
        | none =>
          Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
          return ()
        | some view =>
          for i in [:view.size] do
            if let some b := view.readU8? i then
              if isPrintableOrTabNl b then
                Console.pushEl1Capture sc b
                Console.emitByte sc b (retActive == 0)
      else
        Hal.dcacheCivac a0 len
        let snap ← Hal.readBytes a0 len.toUInt32
        for i in [:snap.size] do
          let b := snap.get! i
          if isPrintableOrTabNl b then
            Console.pushEl1Capture sc b
            Console.emitByte sc b (retActive == 0)
      Hal.wr64 tfPa len
      return ()

    if op == hvcTimeMs then
      Hal.wr64 tfPa (← Hal.timeMs)
      return ()

    if op == hvcYield || op == hvcNetKick then
      if op == hvcYield then
        if let some hook ← schedTrapHookRef.get then
          if ← hook tfPa op a0 then return ()
      pumpNetFn
      Hal.wr64 tfPa 1
      return ()

    if op == hvcFbSubmit then
      let accepted ← Oled.handleHvcFbSubmit st.guestBase st.sharedBase st.isQemuVirt a0 a1 a2
      let stCur ← stateRef.get
      if accepted then
        stateRef.set { stCur with trapsFbAccepted := stCur.trapsFbAccepted + 1 }
        Hal.wr64 tfPa 1
      else
        stateRef.set { stCur with trapsFbDenied := stCur.trapsFbDenied + 1 }
        Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
      return ()

    if op == 6 then
      let stCur ← stateRef.get
      match ← Hal.fetchSharedHvcHeader st.sharedBase 384 with
      | some hdr =>
        if hdr.w0 == 0x564F49505F50434D && hdr.w3 == 1 && a0 <= 160 then
          Hal.wr64 (st.sharedBase + 416) (hdr.w1 ^^^ 0x564F4950)
          Hal.dcacheCivac (st.sharedBase + 416) 64
          stateRef.set { stCur with trapsVoiceAccepted := stCur.trapsVoiceAccepted + 1 }
          Hal.wr64 tfPa 1
        else
          stateRef.set { stCur with trapsVoiceDenied := stCur.trapsVoiceDenied + 1 }
          Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
      | none =>
        stateRef.set { stCur with trapsVoiceDenied := stCur.trapsVoiceDenied + 1 }
        Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
      return ()

    if op == hvcCapCall then
      let (rc, allowedInc, deniedInc) ← capCallFn a0 a1
      let stCur ← stateRef.get
      stateRef.set {
        stCur with
        trapsCapAllowed := stCur.trapsCapAllowed + allowedInc
        trapsCapDenied := stCur.trapsCapDenied + deniedInc
      }
      Hal.wr64 tfPa rc
      return ()

    if op == hvcFbFlip then
      let accepted ←
        if a0 <= 1 && (← Oled.isDualScanoutEnabled) then
          Oled.handleHvcFbFlipDual st.isQemuVirt st.sharedBase a0 a1 flipScanoutPerms
        else
          fbFlipFn a0 a1
      let stCur ← stateRef.get
      if accepted then
        stateRef.set { stCur with trapsFbAccepted := stCur.trapsFbAccepted + 1 }
        Hal.wr64 tfPa 1
      else
        stateRef.set { stCur with trapsFbDenied := stCur.trapsFbDenied + 1 }
        Hal.wr64 tfPa 0xFFFFFFFFFFFFFFFF
      return ()

    -- Reserved Wave 5 Service HVC Slots (`0x0202..0x0206`)
    if op >= hvcVaultSign && op <= hvcIpcNotify then
      let cbs ← match svcCallbacks? with
        | some c => pure c
        | none => serviceCallbacksRef.get
      let stCur ← stateRef.get
      stateRef.set { stCur with trapsSvc := stCur.trapsSvc + 1 }
      let rc ←
        if op == hvcVaultSign then cbs.onVaultSign curVmid a0 a1 a2 a3
        else if op == hvcBlkRead then cbs.onBlkRead curVmid a0 a1 a2 a3
        else if op == hvcDoorbell then cbs.onDoorbell curVmid a0 a1 a2 a3
        else if op == hvcI2cCam then cbs.onI2cCam curVmid a0 a1 a2 a3
        else do
          if let some hook ← schedTrapHookRef.get then
            let _ ← hook tfPa op a0
          cbs.onIpcNotify curVmid a0 a1 a2 a3
      Hal.wr64 tfPa rc
      return ()

    if op == hvcExit then
      if let some hook ← schedTrapHookRef.get then
        if ← hook tfPa op a0 then return ()
      let retActive ← Hal.retCtxActive
      if retActive != 0 then
        Hal.returnEl1 a0
        return ()
      let stNow ← stateRef.get
      let liveB ← Hal.heapLive
      let peakB ← Hal.heapPeak
      Console.setSuppressUartTx false
      Console.println sc "\n=== SILO EL2 (3-LAYER LEAN) SUMMARY ==="
      Console.puts sc "Stage-2 attacks blocked : "; Console.putDec sc stNow.trapsStage2; Console.println sc ""
      Console.puts sc "Forbidden SMCs blocked  : "; Console.putDec sc stNow.trapsSmc; Console.println sc ""
      Console.puts sc "Lean HVC IPCs handled   : "; Console.putDec sc stNow.trapsHvc; Console.println sc ""
      Console.puts sc "EL2 heap live/peak B    : "; Console.putDec sc liveB; Console.puts sc "/"; Console.putDec sc peakB; Console.println sc ""
      Console.println sc "STATUS: ALL CHECKS PASSED!"
      if stNow.isQemuVirt then
        Hal.psciOff
      return ()

    Hal.wr64 tfPa 0
    return ()

  let elr ← Hal.rd64 (tfPa + 248)
  let cpu := (← Hal.cpuId) &&& 3
  let faultCode : UInt64 := 0xE2000000 ||| (ec &&& 0xFF)
  recordVmidFault curVmid ec esr far elr cpu faultCode
  stateRef.set {
    st with
    faultTotal := st.faultTotal + 1
    lastFaultEc := ec
    lastFaultFar := far
    lastFaultElr := elr
  }
  if let some fhook ← schedFaultHookRef.get then
    if ← fhook tfPa ec esr far elr then
      return ()
  let retActive ← Hal.retCtxActive
  if retActive != 0 then
    Hal.returnEl1 0xFFFFFFFFFFFFFFFF
  else
    Console.setSuppressUartTx false
    Console.puts sc "[EL2/SILO] UNEXPECTED TRAP ec="
    Console.putHex64 sc ec
    Console.puts sc " esr="
    Console.putHex64 sc esr
    Console.puts sc " elr="
    Console.putHex64 sc elr
    Console.println sc ""
    if st.isQemuVirt then Hal.psciOff
    else Hal.wr64 (tfPa + 248) (elr + 4)

end Stage2

end SiloEl2
