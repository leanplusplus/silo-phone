import SiloEl2.ServiceManager

/-!
# A hostile service guest, for tests

A test that asks EL2 "is this page mapped?" only proves what EL2 believes. Here a small program
runs inside a service guest, at EL1, behind the guest's real stage-2 table. It reads an address,
writes to it and makes a hypercall, as code that had taken over the guest would.

This runs in QEMU only. On the phone nothing calls it.
-/

namespace SiloEl2

namespace GuestProbe

/-- What the guest finds in `x0` after EL2 has refused a load or a store. -/
def refused : UInt64 := 0xFA01700000000000

/-- `x0`: an address to read and then overwrite with `x1` (0: skip this).
    `x2`: a hypercall to make with the arguments `x3` and `x1` (0: skip this).
    The guest exits with the answer of the last thing it did. -/
private def program : Array UInt32 := #[
  0xAA0003F4, --       mov x20, x0
  0xAA0103F5, --       mov x21, x1
  0xAA0203F6, --       mov x22, x2
  0xAA0303F7, --       mov x23, x3
  0xB4000094, --       cbz x20, call
  0xF9400280, --       ldr x0, [x20]     refused: EL2 puts `refused` in x0 and goes on
  0xAA0003F3, --       mov x19, x0
  0xF9000295, --       str x21, [x20]    refused: EL2 goes on
  0xB40000D6, -- call: cbz x22, exit
  0xAA1603E0, --       mov x0, x22
  0xAA1703E1, --       mov x1, x23
  0xAA1503E2, --       mov x2, x21
  0xD4000002, --       hvc #0
  0xAA0003F3, --       mov x19, x0
  0xAA1303E1, -- exit: mov x1, x19
  0xD2800080, --       mov x0, #4        HVC_EXIT
  0xD4000002, --       hvc #0
  0x14000000] --       b .

private def programBytes : UInt64 := 72

private def writeCode (at_ : UInt64) (code : Array UInt32) : BaseIO Unit := do
  for i in [:code.size] do
    Hal.wr32 (at_ + i.toUInt64 * 4) (code.getD i 0)
  Hal.dcacheCvau at_ programBytes
  Hal.icIallu

private def run (svc : ServiceManager.StagedService) (stRef : IO.Ref Stage2.TrapState)
    (a0 a1 a2 a3 : UInt64) : BaseIO UInt64 := do
  -- EL2 lets a guest go on only after its first 16 faults, so count from zero, then put it back.
  let before ← stRef.get
  stRef.set { before with trapsStage2 := 0 }
  let mut kept : Array UInt32 := #[]
  for i in [:program.size] do
    kept := kept.push (← Hal.rd32 (svc.basePa + i.toUInt64 * 4))
  writeCode svc.basePa program
  let _ ← Scheduler.createVcpu svc.vmid {
    vmid := svc.vmid, entry := svc.basePa, spEl1 := svc.basePa + 0x001F0000
    a0, a1, a2, a3, enableNeon := false, unmaskIrq := false }
  Stage2.setSchedTrapHook (some fun tfPa op answer => do
    if op != Stage2.hvcExit then return false
    Scheduler.saveVcpuFromTf svc.vmid tfPa
    Hal.returnVcpu answer
    return true)
  Stage2.installStage2Vmid svc.vmid
  let answer ← Hal.callVcpu svc.vmid
  Stage2.setSchedTrapHook none
  Stage2.installStage2Vmid 0
  writeCode svc.basePa kept
  stRef.set before
  return answer

/-- The guest reads `address`, then writes `new` there. Returns what it read. -/
def readThenWrite (svc : ServiceManager.StagedService) (stRef : IO.Ref Stage2.TrapState)
    (address new : UInt64) : BaseIO UInt64 :=
  run svc stRef address new 0 0

/-- The guest makes one hypercall. Returns the answer. -/
def call (svc : ServiceManager.StagedService) (stRef : IO.Ref Stage2.TrapState)
    (op arg0 arg1 : UInt64) : BaseIO UInt64 :=
  run svc stRef 0 arg1 op arg0

/-- Can the guest neither read nor change these 8 bytes? They are put back afterwards. -/
def cannotTouch (svc : ServiceManager.StagedService) (stRef : IO.Ref Stage2.TrapState)
    (address : UInt64) : BaseIO Bool := do
  let old ← Hal.rd64 address
  let secret : UInt64 := 0x5EC2E70FACE0FF05
  Hal.wr64 address secret
  Hal.dcacheCivac address 8
  let seen ← readThenWrite svc stRef address 0xBADBADBADBADBAD0
  Hal.dcacheCivac address 8
  let left ← Hal.rd64 address
  Hal.wr64 address old
  Hal.dcacheCivac address 8
  return seen == refused && left == secret

/-! ## The app's requests are out of a service guest's reach -/

private def appRequest (id : UInt64) (text : String) (sharedBase : UInt64) : BaseIO Bool :=
  CapBroker.pushJsonSlot (sharedBase + CapBroker.capReqRingOff) id 0 text.toUTF8

/-- A request of Winnow waits in its ring. No service guest can read it, change it, answer it or have
    EL2 carry it out. -/
private def appRingsOk (stRef : IO.Ref Stage2.TrapState) (sharedBase : UInt64)
    (st : ServiceManager.ManagerState) : BaseIO Bool := do
  CapBroker.initControlRings sharedBase
  let _ ← CapBroker.installManifestBytes (CapBroker.encodeManifest "com.btcswift.app" ["random.bytes", "keychain.*"])
  let posted ← appRequest 7 "{\"id\":7,\"name\":\"random.bytes\",\"args\":{\"count\":8}}" sharedBase
  let mut ok := posted
  let request := sharedBase + CapBroker.capReqRingOff
  let answer := sharedBase + CapBroker.capRespRingOff
  -- The head of each ring, the first bytes of the request, and the first bytes of the answer.
  let places : List UInt64 := [request, request + 0x1040, answer, answer + 0x1040]
  for svc in [st.netTls, st.voice, st.wifi, st.modem, st.media] do
    for place in places do
      ok := ok && (← cannotTouch svc stRef place)
    -- Asking EL2 to handle requests must not touch those of the app.
    let _ ← call svc stRef Stage2.hvcCapCall 0 0
    ok := ok && (← CapBroker.popJsonSlot answer).isNone
    -- EL2 prints text for guests. It must not read the app's request aloud for another guest.
    let said ← call svc stRef Stage2.hvcConsoleWrite (request + 0x1040) 16
    ok := ok && said == 0xFFFFFFFFFFFFFFFF
  -- The app's own call still finds its request.
  Stage2.installStage2Vmid 0
  let (handled, _, _) ← CapBroker.handleHvcCapCall 0 0
  let answered ← CapBroker.popJsonSlot answer
  return ok && handled == 1 && answered.isSome

def selfTest (isStallion : Bool) (scratchBase arenaBase sharedBase : UInt64) (fb : @& Hal.FbSurface)
    (stRef : IO.Ref Stage2.TrapState) : BaseIO Bool := do
  let staged ← ServiceManager.initAndStageAll true isStallion scratchBase arenaBase sharedBase fb
  let st ← ServiceManager.mgrStateRef.get
  let ringsOk ← appRingsOk stRef sharedBase st
  CapBroker.clearActiveManifest
  Scheduler.resetAllVcpus
  Stage2.installStage2Vmid 0
  Stage2.resetSharedAndSentinel sharedBase (arenaBase + Stage2.arenaGuestOff)
  CapBroker.initControlRings sharedBase
  let ok := staged && ringsOk
  Console.println scratchBase ("QEMU GuestWalls  : " ++
    (if ok then "PASS" else s!"FAIL staged={staged} rings={ringsOk}"))
  return ok

end GuestProbe

end SiloEl2
