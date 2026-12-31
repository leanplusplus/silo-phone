import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Mt7996
import SiloEl2.MtkWdt
import SiloEl2.MtkMsdc
import SiloEl2.UbootEnv
import Secp.Sha256
import SecpCt.Keys

/-! # SiloEl2.OtaLifecycle — Production A/B Upgrade State Machine, Health-Gated Auto-Commit & Rollback

Coordinates bare-metal A/B eMMC upgrades on Banana Pi BPI-R4:
- **Redundant `UbootEnv` (`LBA 8192` / `LBA 8704`)**: tracks `silo_active_slot`, `silo_pending_slot`,
  `silo_upgrade_pending`, `silo_bootcount`, `silo_min_rev`, and `silo_rollback_reason`.
- **Hardware Watchdog (`MtkWdt`, TOPRGU `0x1001C000`)**: armed for 30s at boot, petted while healthy;
  if an unverified pending upgrade fails `UpgradeHealthPolicy` past `rollbackGraceMs`, writes rollback
  state and resets into the previous healthy slot.
- **Composable `UpgradeHealthPolicy`**: supports gating auto-commit on Ethernet (`requireEth`),
  authenticated `:5112` management reachability (`requireMgmtReachable`), WAN carrier (`requireWan`),
  and BE14 Wi-Fi 7 readiness (`requireWifi7`).
- **Zero-OOM Streaming Verification**: uses `Mt7996.sha256PhysMem` (64 B peak) + `SecpCt.verify` +
  FIT magic (`0xD00DFEED`) check + `MtkMsdc.writeBytes` + `MtkMsdc.verifySha256` readback check. -/

namespace SiloEl2

namespace OtaLifecycle

def defaultWdtTimeoutSec : UInt32 := 30

structure UpgradeHealthPolicy where
  requireEth           : Bool   := true
  requireMgmtReachable : Bool   := false
  requireWan           : Bool   := false
  requireWifi7         : Bool   := false
  commitDelayMs        : UInt64 := 30000
  rollbackGraceMs      : UInt64 := 90000
  deriving BEq, Repr, Inhabited

structure LifecycleState where
  initialized        : Bool := false
  slot               : UbootEnv.SlotState := {}
  runningSlot        : String := "A"
  policy             : UpgradeHealthPolicy := {}
  bootMs             : UInt64 := 0
  healthySinceMs     : Option UInt64 := none
  mgmtContactSeen    : Bool := false
  rolledBackThisBoot : Bool := false
  rollbackTriggered  : Bool := false
  lastApplySlot      : String := ""
  lastApplyLen       : UInt32 := 0
  deriving Inhabited

initialize lifecycleStateRef : IO.Ref LifecycleState ← IO.mkRef {}

def getState : BaseIO LifecycleState := lifecycleStateRef.get

@[inline] def inactiveSlotOf (s : String) : String :=
  if s == "B" then "A" else "B"

@[inline] def slotLba (s : String) : UInt32 :=
  if s == "B" then MtkMsdc.lbaSlotB else MtkMsdc.lbaSlotA

/-- Records that an authenticated `:5112` management client has reached this boot. -/
def noteMgmtContact : BaseIO Unit := do
  let st ← lifecycleStateRef.get
  if !st.mgmtContactSeen then
    lifecycleStateRef.set { st with mgmtContactSeen := true }

def upgradeStateLabel (st : LifecycleState) : String :=
  if st.slot.upgradePending then "PENDING"
  else if st.rolledBackThisBoot || st.slot.rollbackReason != "" then "ROLLED_BACK"
  else "COMMITTED"

def policySatisfied (pol : UpgradeHealthPolicy) (ethOk mgmtSeen wanOk wifiOk : Bool) : Bool :=
  (!pol.requireEth || ethOk) &&
  (!pol.requireMgmtReachable || mgmtSeen) &&
  (!pol.requireWan || wanOk) &&
  (!pol.requireWifi7 || wifiOk)

private def failureReason (pol : UpgradeHealthPolicy) (ethOk mgmtSeen wanOk wifiOk : Bool) : String :=
  if pol.requireEth && !ethOk then "HEALTH_ETH"
  else if pol.requireMgmtReachable && !mgmtSeen then "HEALTH_MGMT"
  else if pol.requireWan && !wanOk then "HEALTH_WAN"
  else if pol.requireWifi7 && !wifiOk then "HEALTH_WIFI7"
  else "HEALTH_FAIL"

/-- Compact one-line summary of active `UpgradeHealthPolicy` for Router UI / logs. -/
def policySummary : BaseIO String := do
  let p := (← lifecycleStateRef.get).policy
  return "ETH:" ++ (if p.requireEth then "1" else "0") ++
    " MGMT:" ++ (if p.requireMgmtReachable then "1" else "0") ++
    " WAN:" ++ (if p.requireWan then "1" else "0") ++
    " WIFI7:" ++ (if p.requireWifi7 then "1" else "0")

/-- Initializes A/B upgrade lifecycle at boot: reads redundant `UbootEnv` and arms `MtkWdt` (30s). -/
def bootInit (isQemuVirt : Bool) : BaseIO Unit := do
  let prev ← lifecycleStateRef.get
  let slotSt ← UbootEnv.readSlotState isQemuVirt
  let running := if slotSt.upgradePending then slotSt.pendingSlot else slotSt.activeSlot
  let nowMs ← Hal.timeMs
  MtkWdt.armWdt isQemuVirt defaultWdtTimeoutSec
  lifecycleStateRef.set {
    initialized := true
    slot := slotSt
    runningSlot := running
    policy := prev.policy
    bootMs := nowMs
    healthySinceMs := none
    mgmtContactSeen := false
    rolledBackThisBoot := slotSt.rollbackReason != ""
    rollbackTriggered := false
    lastApplySlot := prev.lastApplySlot
    lastApplyLen := prev.lastApplyLen
  }

/-- Checks for big-endian FDT/FIT magic `0xD00DFEED` at physical address `pa`. -/
def hasFitMagic (pa : UInt64) : BaseIO Bool := do
  let b0 ← Hal.rd8 (pa + 0)
  let b1 ← Hal.rd8 (pa + 1)
  let b2 ← Hal.rd8 (pa + 2)
  let b3 ← Hal.rd8 (pa + 3)
  return b0 == 0xD0 && b1 == 0x0D && b2 == 0xFE && b3 == 0xED

/-- Applies a staged OTA FIT image at `srcPa` (`len` bytes, BIP-340 `sig64`) to the inactive eMMC slot:
    1. Streaming 64B-peak `Mt7996.sha256PhysMem` + `SecpCt.verify`
    2. FIT magic `0xD00DFEED` check
    3. `MtkMsdc.writeBytes` to inactive slot (`Slot A` LBA 131072 or `Slot B` LBA 24576)
    4. `MtkMsdc.verifySha256` readback verification
    5. Atomic redundant `UbootEnv` flip (`silo_upgrade_pending=1`, `silo_bootcount=0`). -/
def applyStagedOta (isQemuVirt : Bool) (srcPa : UInt64) (len : UInt32)
    (sig64 : @& ByteArray) (pubkey : @& ByteArray) : BaseIO String := do
  if len < 64 || len > MtkMsdc.slotMaxBytes then
    return "OTA APPLY ERR len"
  if sig64.size != 64 || pubkey.size != 32 then
    return "OTA APPLY ERR sig"
  if !(← hasFitMagic srcPa) then
    return "OTA APPLY ERR fit_magic"

  MtkWdt.petWdt isQemuVirt
  let digest ← Mt7996.sha256PhysMem srcPa len
  if !SecpCt.verify sig64 digest pubkey then
    return "OTA APPLY ERR sig"

  let st ← lifecycleStateRef.get
  let curSlot := if st.runningSlot == "B" then "B" else "A"
  let targetSlot := inactiveSlotOf curSlot
  let targetLba := slotLba targetSlot

  MtkWdt.petWdt isQemuVirt
  let wrOk ← MtkMsdc.writeBytes isQemuVirt targetLba srcPa len
  if !wrOk then
    return "OTA APPLY ERR emmc_write"

  MtkWdt.petWdt isQemuVirt
  let rdOk ← MtkMsdc.verifySha256 isQemuVirt targetLba len digest
  if !rdOk then
    return "OTA APPLY ERR emmc_verify"

  let nextSlot : UbootEnv.SlotState := {
    st.slot with
    activeSlot := curSlot
    pendingSlot := targetSlot
    upgradePending := true
    bootCount := 0
    rollbackReason := ""
  }
  let envOk ← UbootEnv.writeSlotState isQemuVirt nextSlot
  if !envOk then
    return "OTA APPLY ERR ubootenv"

  lifecycleStateRef.set { st with
    slot := nextSlot
    lastApplySlot := targetSlot
    lastApplyLen := len }
  return "OTA APPLY OK slot=" ++ targetSlot ++ " len=" ++ Nat.repr len.toNat

/-- Commits the currently running slot as permanently active (`silo_upgrade_pending=0`). -/
def manualCommit (isQemuVirt : Bool) : BaseIO String := do
  let st ← lifecycleStateRef.get
  let curSlot := if st.runningSlot == "B" then "B" else "A"
  let nextSlot : UbootEnv.SlotState := {
    st.slot with
    activeSlot := curSlot
    pendingSlot := inactiveSlotOf curSlot
    upgradePending := false
    bootCount := 0
    rollbackReason := ""
  }
  let ok ← UbootEnv.writeSlotState isQemuVirt nextSlot
  if !ok then
    return "OTA COMMIT ERR ubootenv"
  lifecycleStateRef.set { st with
    slot := nextSlot
    runningSlot := curSlot
    healthySinceMs := none
    rolledBackThisBoot := false
    rollbackTriggered := false }
  return "OTA COMMIT OK slot=" ++ curSlot

/-- Rolls back redundant `UbootEnv` to the previous healthy slot (`silo_upgrade_pending=0`). -/
def manualRollback (isQemuVirt : Bool) (reason : String := "MANUAL") : BaseIO String := do
  let st ← lifecycleStateRef.get
  let targetSlot :=
    if st.slot.upgradePending then st.slot.activeSlot
    else inactiveSlotOf st.runningSlot
  let nextSlot : UbootEnv.SlotState := {
    st.slot with
    activeSlot := targetSlot
    pendingSlot := inactiveSlotOf targetSlot
    upgradePending := false
    bootCount := 0
    rollbackReason := reason
  }
  let ok ← UbootEnv.writeSlotState isQemuVirt nextSlot
  if !ok then
    return "OTA ROLLBACK ERR ubootenv"
  lifecycleStateRef.set { st with
    slot := nextSlot
    healthySinceMs := none
    rolledBackThisBoot := true
    rollbackTriggered := true }
  return "OTA ROLLBACK OK slot=" ++ targetSlot

/-- Periodic health tick: pets `MtkWdt` while healthy, auto-commits a pending upgrade once
    `UpgradeHealthPolicy` holds for `commitDelayMs`, or triggers automatic rollback if unhealthy
    past `rollbackGraceMs`. -/
def tickHealthAndCommit (isQemuVirt : Bool) (ethOk mgmtSeen wanOk wifiOk : Bool)
    (nowMsOpt : Option UInt64 := none) : BaseIO Unit := do
  let st ← lifecycleStateRef.get
  if !st.initialized then return ()
  let nowMs ← match nowMsOpt with | some t => pure t | none => Hal.timeMs
  let mgmtOk := mgmtSeen || st.mgmtContactSeen
  let healthy := policySatisfied st.policy ethOk mgmtOk wanOk wifiOk

  if !st.slot.upgradePending then
    if !st.policy.requireEth || ethOk then
      MtkWdt.petWdt isQemuVirt
    return ()

  if healthy then
    MtkWdt.petWdt isQemuVirt
    match st.healthySinceMs with
    | none =>
      lifecycleStateRef.set { st with healthySinceMs := some nowMs }
    | some sinceMs =>
      if nowMs >= sinceMs + st.policy.commitDelayMs then
        let _ ← manualCommit isQemuVirt
        pure ()
  else
    if nowMs >= st.bootMs + st.policy.rollbackGraceMs then
      let why := failureReason st.policy ethOk mgmtOk wanOk wifiOk
      let _ ← manualRollback isQemuVirt why
      -- Stop petting WDT and trigger hardware reset on real silicon to return to previous slot
      if !isQemuVirt then
        MtkWdt.triggerReset false
    else
      if st.healthySinceMs.isSome then
        lifecycleStateRef.set { st with healthySinceMs := none }
      MtkWdt.petWdt isQemuVirt

/-- Updates `UpgradeHealthPolicy` flags (`mgmt`, `wan`, `wifi7`). -/
def setPolicy (mgmt? wan? wifi7? : Option Bool) : BaseIO String := do
  let st ← lifecycleStateRef.get
  let p := st.policy
  let p' : UpgradeHealthPolicy := {
    p with
    requireMgmtReachable := mgmt?.getD p.requireMgmtReachable
    requireWan := wan?.getD p.requireWan
    requireWifi7 := wifi7?.getD p.requireWifi7
  }
  lifecycleStateRef.set { st with policy := p' }
  return "OTA POLICY OK eth=" ++ (if p'.requireEth then "1" else "0") ++
    " mgmt=" ++ (if p'.requireMgmtReachable then "1" else "0") ++
    " wan=" ++ (if p'.requireWan then "1" else "0") ++
    " wifi7=" ++ (if p'.requireWifi7 then "1" else "0")

/-- JSON status string for `:5112` `OS` command. -/
def statusJson (otaReady : Bool := false) (otaLen : UInt32 := 0) : BaseIO String := do
  let st ← lifecycleStateRef.get
  let wdtArmed ← MtkWdt.isArmed
  let p := st.policy
  let inactive := inactiveSlotOf st.runningSlot
  return "{\"slot\":\"" ++ st.runningSlot ++
    "\",\"inactive_slot\":\"" ++ inactive ++
    "\",\"pending_slot\":\"" ++ st.slot.pendingSlot ++
    "\",\"upgrade_state\":\"" ++ upgradeStateLabel st ++
    "\",\"upgrade_pending\":" ++ (if st.slot.upgradePending then "true" else "false") ++
    ",\"boot_count\":" ++ Nat.repr st.slot.bootCount.toNat ++
    ",\"min_rev\":" ++ Nat.repr st.slot.minRev.toNat ++
    ",\"wdt_armed\":" ++ (if wdtArmed then "true" else "false") ++
    ",\"rollback_reason\":\"" ++ st.slot.rollbackReason ++
    "\",\"ota_ready\":" ++ (if otaReady then "true" else "false") ++
    ",\"ota_len\":" ++ Nat.repr otaLen.toNat ++
    ",\"policy\":{\"eth\":" ++ (if p.requireEth then "true" else "false") ++
    ",\"mgmt\":" ++ (if p.requireMgmtReachable then "true" else "false") ++
    ",\"wan\":" ++ (if p.requireWan then "true" else "false") ++
    ",\"wifi7\":" ++ (if p.requireWifi7 then "true" else "false") ++
    ",\"commit_delay_ms\":" ++ Nat.repr p.commitDelayMs.toNat ++
    ",\"rollback_grace_ms\":" ++ Nat.repr p.rollbackGraceMs.toNat ++ "}}\n"

/-! ## Self-Test: Full A -> B Upgrade + Health-Gated Auto-Commit + Mgmt-Unreachable Auto-Rollback -/

def selfTestOtaLifecycle (scratchBase : UInt64) : BaseIO Bool := do
  MtkMsdc.resetSimStore
  lifecycleStateRef.set {}

  -- Seed initial committed Slot A env in simulated eMMC
  let initSlot : UbootEnv.SlotState := {
    activeSlot := "A", pendingSlot := "B", upgradePending := false,
    bootCount := 0, minRev := 1, rollbackReason := "" }
  let seedOk ← UbootEnv.writeSlotState true initSlot
  bootInit true
  let st0 ← getState
  let initOk := seedOk && st0.runningSlot == "A" && upgradeStateLabel st0 == "COMMITTED" && (← MtkWdt.isArmed)

  -- Ephemeral BIP-340 test keypair + valid 1024B FIT image staged at 0x56000000
  let testSk := Secp.Sha256.hash "silo-ota-lifecycle-sk".toUTF8
  let testPk := match (SecpCt.scalar? testSk).bind (fun d => (SecpCt.publicPoint d).map SecpCt.Affine.xBytes) with
    | some pk => pk
    | none => ByteArray.empty
  let stagePa : UInt64 := 0x56000000
  let imgLen : UInt32 := 1024
  let mut fitImg := ByteArray.emptyWithCapacity imgLen.toNat
  fitImg := (((fitImg.push 0xD0).push 0x0D).push 0xFE).push 0xED
  for i in [4:imgLen.toNat] do
    fitImg := fitImg.push ((i * 37 + 13) &&& 0xFF).toUInt8
  for i in [:fitImg.size] do
    Hal.wr8 (stagePa + i.toUInt64) (fitImg.get! i)
  let digest := Secp.Sha256.hash fitImg
  let aux := Secp.Sha256.hash "silo-ota-aux".toUTF8
  let some sig := SecpCt.signVerified testSk digest aux | return false

  -- 1. Apply A -> B upgrade (writes Slot B + readback SHA-256 + atomic redundant UbootEnv flip)
  let applyResp ← applyStagedOta true stagePa imgLen sig testPk
  let applyOk := applyResp == "OTA APPLY OK slot=B len=1024"

  -- 2. Simulate reboot onto Slot B + health-gated auto-commit
  bootInit true
  let stB0 ← getState
  let bootBOk := stB0.runningSlot == "B" && stB0.slot.upgradePending && upgradeStateLabel stB0 == "PENDING"
  let t0 := stB0.bootMs
  tickHealthAndCommit true true false false false (some (t0 + 1000))
  let stillPending := (← getState).slot.upgradePending
  tickHealthAndCommit true true false false false (some (t0 + 1000 + stB0.policy.commitDelayMs + 10))
  let stBCommitted ← getState
  let autoCommitOk := bootBOk && stillPending &&
    !stBCommitted.slot.upgradePending &&
    stBCommitted.slot.activeSlot == "B" &&
    upgradeStateLabel stBCommitted == "COMMITTED"

  -- 3. Enable requireMgmtReachable=true, apply B -> A, boot Slot A with mgmt unreachable -> auto-rollback!
  let _ ← setPolicy (some true) none none
  let applyA ← applyStagedOta true stagePa imgLen sig testPk
  bootInit true
  let stA0 ← getState
  let bootAOk := applyA == "OTA APPLY OK slot=A len=1024" && stA0.runningSlot == "A" && stA0.slot.upgradePending
  let tA := stA0.bootMs
  -- Within grace window: still pending
  tickHealthAndCommit true true false false false (some (tA + 10000))
  let gracePending := (← getState).slot.upgradePending
  -- Past rollbackGraceMs with mgmtSeen=false: auto-rolls back to Slot B!
  tickHealthAndCommit true true false false false (some (tA + stA0.policy.rollbackGraceMs + 100))
  let stRolled ← getState
  let envAfter ← UbootEnv.readSlotState true
  let autoRollbackOk := bootAOk && gracePending &&
    stRolled.rollbackTriggered &&
    !envAfter.upgradePending &&
    envAfter.activeSlot == "B" &&
    envAfter.rollbackReason == "HEALTH_MGMT" &&
    upgradeStateLabel stRolled == "ROLLED_BACK"

  -- Restore clean state
  MtkMsdc.resetSimStore
  MtkWdt.disableWdt true
  lifecycleStateRef.set {}

  let ok := initOk && applyOk && autoCommitOk && autoRollbackOk
  Console.puts scratchBase "BPI-R4 OtaLifecycle: "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end OtaLifecycle

end SiloEl2
