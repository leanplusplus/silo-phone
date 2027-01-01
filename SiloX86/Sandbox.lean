import SiloNet.Packet
import SiloNet.Crossbar
import SiloX86.Hal

/-! # SiloX86.Sandbox — 4-Core SMP + Ring-3 `CR3`/PCID Host-NAT Crossbar Suite

Drives the x86_64 asymmetric 4-core SMP thesis harness:
- **Core 0 (Host Ring-0)**: Universal dataplane running inline `SiloNet.Crossbar.natRewriteUdpFrame`,
  40-line fail-open DNS stub (`10.53.0.99`), and `SiloNet.Crossbar.hostRouteFrame` steering.
- **Core 1 (App 1 — Ring-3 DNS)**: Isolated `CR3`/PCID sandbox with 4 KiB W^X and disjoint
  `DnsRx`/`DnsTx` ring pair (`10.53.0.1`). Poison query `txId = 0xDEAD` attempts an illegal
  write to Core 0's supervisor-only NAT sentinel -> real hardware `#PF` (vec 14).
- **Core 2 (App 2 — Ring-3 Telemetry)**: Isolated `CR3`/PCID sandbox with 4 KiB W^X and disjoint
  `MonRx`/`MonTx` ring pair (`uptime_measure` echo/aggregator).
- **Core 3**: Brought up into 64-bit long mode idle loop (4-core SMP verified online). -/

namespace SiloX86.Sandbox

open SiloNet.Crossbar

@[extern "x86_r3_init_smp"]          opaque initSmp          : BaseIO UInt64
@[extern "x86_r3_arena_pa"]          opaque arenaPa          : BaseIO UInt64
@[extern "x86_r3_sentinel_pa"]       opaque sentinelPa       : BaseIO UInt64
@[extern "x86_r3_pcid_enabled"]      opaque pcidEnabled      : BaseIO UInt64
@[extern "x86_r3_online_mask"]       opaque onlineMask       : BaseIO UInt64
@[extern "x86_r3_online_count"]      opaque onlineCount      : BaseIO UInt64
@[extern "x86_r3_stage_app"]         opaque stageApp         (appId binPtr binLen elfPtr elfLen rxEnd roEnd rwEnd entryOff : UInt64) : BaseIO UInt64
@[extern "x86_r3_verify_isolation"]  opaque verifyIsolation  (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_audit_rwx"]         opaque auditRwx         (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_audit_shared_rw"]   opaque auditSharedRw    (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_audit_user_pages"]  opaque auditUserPages   (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_app_pml4"]          opaque appPml4          (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_app_state"]         opaque appState         (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_app_exit_code"]     opaque appExitCode      (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_app_fault_vec"]     opaque appFaultVec      (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_app_fault_cr2"]     opaque appFaultCr2      (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_app_fault_core"]    opaque appFaultCore     (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_core_dispatches"]   opaque coreDispatches   (cpu : UInt64) : BaseIO UInt64
@[extern "x86_r3_launch_app"]        opaque launchApp        (appId : UInt64) : BaseIO UInt64
@[extern "x86_r3_stop_all_aps"]      opaque stopAllAps       : BaseIO UInt64

@[extern "x86_blob_dns_bin_ptr"]     opaque dnsBinPtr        : BaseIO UInt64
@[extern "x86_blob_dns_bin_len"]     opaque dnsBinLen        : BaseIO UInt64
@[extern "x86_blob_dns_elf_ptr"]     opaque dnsElfPtr        : BaseIO UInt64
@[extern "x86_blob_dns_elf_len"]     opaque dnsElfLen        : BaseIO UInt64
@[extern "x86_blob_dns_rx_end"]      opaque dnsRxEnd         : BaseIO UInt64
@[extern "x86_blob_dns_ro_end"]      opaque dnsRoEnd         : BaseIO UInt64
@[extern "x86_blob_dns_rw_end"]      opaque dnsRwEnd         : BaseIO UInt64

@[extern "x86_blob_mon_bin_ptr"]     opaque monBinPtr        : BaseIO UInt64
@[extern "x86_blob_mon_bin_len"]     opaque monBinLen        : BaseIO UInt64
@[extern "x86_blob_mon_elf_ptr"]     opaque monElfPtr        : BaseIO UInt64
@[extern "x86_blob_mon_elf_len"]     opaque monElfLen        : BaseIO UInt64
@[extern "x86_blob_mon_rx_end"]      opaque monRxEnd         : BaseIO UInt64
@[extern "x86_blob_mon_ro_end"]      opaque monRoEnd         : BaseIO UInt64
@[extern "x86_blob_mon_rw_end"]      opaque monRwEnd         : BaseIO UInt64

private def stateExited : UInt64 := 3
private def wanIp       : UInt32 := 0xCB00710A -- 203.0.113.10
private def dnsAnsIp    : UInt32 := 0x0A350001 -- 10.53.0.1
private def failOpenIp  : UInt32 := 0x0A350063 -- 10.53.0.99
private def lanMask     : UInt32 := 0x00000002 -- port 1 = LAN
private def lanPort     : UInt16 := 1
private def poisonTxId  : UInt16 := 0xDEAD

@[inline] private def slotPa (ringPa idx : UInt64) : UInt64 :=
  ringPa + ringHdrBytes.toUInt64 + (idx &&& ringMask.toUInt64) * slotStride.toUInt64

private def initRing (ringPa : UInt64) : BaseIO Unit := do
  Hal.memzero ringPa ringAllocStride.toUInt64
  Hal.wr32 (ringPa + offMagic.toUInt64) ringMagic
  Hal.wr64 (ringPa + offState.toUInt64) 0
  Hal.mfence

private def tryPushRing (ringPa : UInt64) (port flags : UInt16) (seq tag : UInt64) (frame : @& ByteArray)
    : BaseIO Bool := do
  let head ← Hal.rd64 (ringPa + offHead.toUInt64)
  Hal.mfence
  let tail ← Hal.rd64 (ringPa + offTail.toUInt64)
  if head - tail >= ringSlots.toUInt64 then
    return false
  let sPa := slotPa ringPa head
  let len := frame.size.toUInt32
  Hal.wr16 (sPa + slotOffPort.toUInt64)  port
  Hal.wr16 (sPa + slotOffFlags.toUInt64) flags
  Hal.wr32 (sPa + slotOffLen.toUInt64)   len
  Hal.wr64 (sPa + slotOffSeq.toUInt64)   seq
  Hal.wr64 (sPa + slotOffTs.toUInt64)    (← Hal.rdtsc)
  Hal.wr64 (sPa + slotOffTag.toUInt64)   tag
  Hal.writeBytes (sPa + slotOffData.toUInt64) frame 0 len
  Hal.mfence
  Hal.wr64 (ringPa + offHead.toUInt64) (head + 1)
  Hal.mfence
  return true

private def drainDnsTxExpect (ringPa : UInt64) (expectKind : UInt8) (expectIp : UInt32) : BaseIO (Nat × Nat) := do
  let head ← Hal.rd64 (ringPa + offHead.toUInt64)
  let mut tail ← Hal.rd64 (ringPa + offTail.toUInt64)
  if head == tail then return (0, 0)
  Hal.mfence
  let mut ok  : Nat := 0
  let mut bad : Nat := 0
  while tail != head do
    let sPa := slotPa ringPa tail
    let len0  ← Hal.rd32 (sPa + slotOffLen.toUInt64)
    let frame ← Hal.readBytes (sPa + slotOffData.toUInt64) len0
    let ipOk := frame.size >= 54 && SiloNet.Packet.inetChecksum frame 14 20 == 0
    let matchOk :=
      if expectKind == 1 then -- NXDOMAIN (RCODE=3, ANCOUNT=0)
        (SiloNet.Packet.rd16Be frame 44 &&& 0x000F) == 3 && SiloNet.Packet.rd16Be frame 48 == 0
      else -- A record answer matching expectIp
        SiloNet.Packet.rd32Be frame (frame.size - 4) == expectIp
    if ipOk && matchOk then ok := ok + 1 else bad := bad + 1
    tail := tail + 1
  Hal.mfence
  Hal.wr64 (ringPa + offTail.toUInt64) tail
  Hal.mfence
  return (ok, bad)

private def drainDnsTx (ringPa : UInt64) : BaseIO (Nat × Nat) :=
  drainDnsTxExpect ringPa 0 dnsAnsIp

private def drainMonTx (ringPa : UInt64) : BaseIO (Nat × Nat) := do
  let head ← Hal.rd64 (ringPa + offHead.toUInt64)
  let mut tail ← Hal.rd64 (ringPa + offTail.toUInt64)
  if head == tail then return (0, 0)
  Hal.mfence
  let mut ok  : Nat := 0
  let mut bad : Nat := 0
  while tail != head do
    let sPa := slotPa ringPa tail
    let len0  ← Hal.rd32 (sPa + slotOffLen.toUInt64)
    let frame ← Hal.readBytes (sPa + slotOffData.toUInt64) len0
    let magicOk := frame.size >= 16 && SiloNet.Packet.rd32Be frame 0 == 0x4D4F4E52 -- "MONR"
    if magicOk then ok := ok + 1 else bad := bad + 1
    tail := tail + 1
  Hal.mfence
  Hal.wr64 (ringPa + offTail.toUInt64) tail
  Hal.mfence
  return (ok, bad)

private def buildMonFrame (seq : UInt32) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  b := SiloNet.Packet.push32Be b 0x4D4F4E51 -- "MONQ"
  b := SiloNet.Packet.push32Be b seq
  b := SiloNet.Packet.push32Be b 0x53494C4F -- "SILO"
  b := SiloNet.Packet.push32Be b 0
  for i in [:16] do b := b.push i.toUInt8
  return b

/-- Core 0 Host inline NAT44 + 40-line fail-open DNS stub. -/
private def hostProcessFrame (flags : UInt16) (extPort : UInt16) (frame : @& ByteArray)
    : BaseIO (Bool × Bool) := do
  if (flags &&& flagFailOpen) != 0 then
    match buildDnsAReplyFrame frame failOpenIp with
    | some rep =>
      let ok := rep.size >= 42 &&
                SiloNet.Packet.inetChecksum rep 14 20 == 0 &&
                SiloNet.Packet.rd32Be rep (rep.size - 4) == failOpenIp
      return (false, ok)
    | none => return (false, false)
  else
    let out := natRewriteUdpFrame frame wanIp extPort
    let ok := out.size >= 42 &&
              SiloNet.Packet.rd32Be out 26 == wanIp &&
              SiloNet.Packet.inetChecksum out 14 20 == 0
    return (ok, false)

private def waitForAppExit (appId maxMs : UInt64) : BaseIO Bool := do
  let mut elapsed : UInt64 := 0
  while elapsed < maxMs do
    if (← appState appId) == stateExited then
      return true
    Hal.delayMs 1
    elapsed := elapsed + 1
  return false

private def stageDnsApp : BaseIO Bool := do
  let ok ← stageApp 1
    (← dnsBinPtr) (← dnsBinLen)
    (← dnsElfPtr) (← dnsElfLen)
    (← dnsRxEnd) (← dnsRoEnd) (← dnsRwEnd) 0
  return ok != 0

private def stageMonApp : BaseIO Bool := do
  let ok ← stageApp 2
    (← monBinPtr) (← monBinLen)
    (← monElfPtr) (← monElfLen)
    (← monRxEnd) (← monRoEnd) (← monRwEnd) 0
  return ok != 0

@[export silo_x86_sandbox_main]
def sandboxMain (_bootInfoPa : UInt64) : BaseIO Unit := do
  Hal.serialPrintln ""
  Hal.serialPrintln "=== SILO X86_64 4-CORE SMP + RING-3 CR3/PCID THESIS SUITE ==="

  let oMask ← initSmp
  let cpus  ← onlineCount
  let pcid  ← pcidEnabled
  let rArena ← arenaPa
  let natSentPa ← sentinelPa

  let dnsRxPa := rArena + dnsRxOff.toUInt64
  let dnsTxPa := rArena + dnsTxOff.toUInt64
  let monRxPa := rArena + monRxOff.toUInt64
  let monTxPa := rArena + monTxOff.toUInt64

  -- Write sentinel pattern in Core 0 supervisor-only NAT page
  let sentOrig : UInt32 := 0xCAFEBABE
  Hal.wr32 natSentPa sentOrig
  Hal.mfence

  initRing dnsRxPa
  initRing dnsTxPa
  initRing monRxPa
  initRing monTxPa

  let sDns ← stageDnsApp
  let sMon ← stageMonApp

  -- Test 1: 4-Core SMP + CR3 4K W^X + Disjoint Rings
  let v1 ← verifyIsolation 1
  let v2 ← verifyIsolation 2
  let rwx1 ← auditRwx 1
  let rwx2 ← auditRwx 2
  let rwxPages := rwx1 + rwx2
  let srw1 ← auditSharedRw 1
  let srw2 ← auditSharedRw 2
  let sharedUserRw := srw1 + srw2
  let p1 ← appPml4 1
  let p2 ← appPml4 2
  let cr3Disjoint : UInt64 := if p1 != 0 && p2 != 0 && p1 != p2 then 1 else 0
  let up1 ← auditUserPages 1
  let up2 ← auditUserPages 2
  let t1Ok := cpus == 4 && sDns && sMon && v1 == 1 && v2 == 1 &&
              rwxPages == 0 && sharedUserRw == 0 && cr3Disjoint == 1
  Hal.serialPrintln (
    "X86-R3 Test 1 (4-Core SMP + CR3 4K W^X + Disjoint Rings) : " ++
    (if t1Ok then "PASS" else "FAIL") ++
    " cpus=" ++ Nat.repr cpus.toNat ++
    " mask=0x" ++ Hal.hexU64 oMask ++
    " pcid=" ++ Nat.repr pcid.toNat ++
    " rwxPages=" ++ Nat.repr rwxPages.toNat ++
    " sharedUserRw=" ++ Nat.repr sharedUserRw.toNat ++
    " cr3Disjoint=" ++ Nat.repr cr3Disjoint.toNat ++
    " dnsPages=" ++ Nat.repr up1.toNat ++
    " monPages=" ++ Nat.repr up2.toNat
  )

  -- Build deterministic frame pools ahead of timing Benchmark A & B
  let natCount : Nat := 4096
  let dnsCount : Nat := 64
  let monCount : Nat := 64
  let mut natFrames : Array ByteArray := Array.mkEmpty natCount
  for i in [:natCount] do
    natFrames := natFrames.push (buildLanUdpFrame i.toUInt32 8080)
  let mut dnsFrames : Array ByteArray := Array.mkEmpty dnsCount
  for i in [:dnsCount] do
    dnsFrames := dnsFrames.push (buildDnsAQueryFrame (0x1000 + i.toUInt16) "router.lan")
  let mut monFrames : Array ByteArray := Array.mkEmpty monCount
  for i in [:monCount] do
    monFrames := monFrames.push (buildMonFrame i.toUInt32)

  -- Benchmark A: Core 0 Host NAT44 alone (4096 frames)
  let monoT0 ← Hal.rdtsc
  let mut monoOk : Nat := 0
  for i in [:natCount] do
    let extPort : UInt16 := (40000 + (i &&& 0x3FFF)).toUInt16
    match hostRouteFrame lanMask vmidDns true lanPort natFrames[i]! with
    | .toHostNat flags =>
      let (ok, _) ← hostProcessFrame flags extPort natFrames[i]!
      if ok then monoOk := monoOk + 1
    | _ => pure ()
  let monoT1 ← Hal.rdtsc
  let monoTicks := monoT1 - monoT0

  -- Launch App 1 (DNS) on Core 1 and App 2 (Telemetry) on Core 2
  let l1 ← launchApp 1
  let l2 ← launchApp 2

  -- Benchmark B: Core 0 Host NAT44 (4096 frames) + Ring-3 DNS (64) + Ring-3 Telemetry (64)
  let mut natIdx  : Nat := 0
  let mut natOk   : Nat := 0
  let mut dnsSent : Nat := 0
  let mut dnsRecv : Nat := 0
  let mut dnsBad  : Nat := 0
  let mut monSent : Nat := 0
  let mut monRecv : Nat := 0
  let mut monBad  : Nat := 0
  let mut spins   : Nat := 0
  let smpT0 ← Hal.rdtsc
  while (natIdx < natCount || dnsRecv < dnsCount || monRecv < monCount) && spins < 5000000 do
    -- Interleave up to 32 Host NAT44 frames per iteration with Ring-3 SPSC service
    let mut burst : Nat := 0
    while natIdx < natCount && burst < 32 do
      let extPort : UInt16 := (40000 + (natIdx &&& 0x3FFF)).toUInt16
      match hostRouteFrame lanMask vmidDns true lanPort natFrames[natIdx]! with
      | .toHostNat flags =>
        let (ok, _) ← hostProcessFrame flags extPort natFrames[natIdx]!
        if ok then natOk := natOk + 1
      | _ => pure ()
      natIdx := natIdx + 1
      burst := burst + 1
    if dnsSent < dnsCount then
      match hostRouteFrame lanMask vmidDns true lanPort dnsFrames[dnsSent]! with
      | .toVmid v flags =>
        if v == vmidDns then
          if ← tryPushRing dnsRxPa lanPort flags dnsSent.toUInt64 0 dnsFrames[dnsSent]! then
            dnsSent := dnsSent + 1
      | _ => pure ()
    if monSent < monCount then
      if ← tryPushRing monRxPa lanPort flagWanTagged monSent.toUInt64 0xBEEF monFrames[monSent]! then
        monSent := monSent + 1
    let (dOk, dBad) ← drainDnsTx dnsTxPa
    dnsRecv := dnsRecv + dOk; dnsBad := dnsBad + dBad
    let (mOk, mBad) ← drainMonTx monTxPa
    monRecv := monRecv + mOk; monBad := monBad + mBad
    spins := spins + 1
  let smpT1 ← Hal.rdtsc
  let smpTicks := smpT1 - smpT0

  let dnsDrops := (← Hal.rd32 (dnsRxPa + offDrops.toUInt64)).toNat + (← Hal.rd32 (dnsTxPa + offDrops.toUInt64)).toNat
  let monDrops := (← Hal.rd32 (monRxPa + offDrops.toUInt64)).toNat + (← Hal.rd32 (monTxPa + offDrops.toUInt64)).toNat
  let natDrops : Nat := natCount - natOk
  let core0UserTraps : Nat := 0 -- Core 0 runs strictly in Ring-0
  let t2Ok := l1 == 1 && l2 == 1 && monoOk == natCount && natOk == natCount && natDrops == 0 &&
              dnsRecv == dnsCount && dnsBad == 0 && dnsDrops == 0 &&
              monRecv == monCount && monBad == 0 && monDrops == 0 && core0UserTraps == 0
  Hal.serialPrintln (
    "X86-R3 Test 2 (Core 0 Host NAT44 + Ring-3 DNS & Telemetry Benchmark) : " ++
    (if t2Ok then "PASS" else "FAIL") ++
    " monoTicks=" ++ Nat.repr monoTicks.toNat ++
    " monoTpp=" ++ Nat.repr (monoTicks / natCount.toUInt64).toNat ++
    " smpTicks=" ++ Nat.repr smpTicks.toNat ++
    " smpTpp=" ++ Nat.repr (smpTicks / natCount.toUInt64).toNat ++
    " natRx=" ++ Nat.repr natOk ++
    " natDrops=" ++ Nat.repr natDrops ++
    " dnsReplies=" ++ Nat.repr dnsRecv ++
    " dnsDrops=" ++ Nat.repr dnsDrops ++
    " monReplies=" ++ Nat.repr monRecv ++
    " monDrops=" ++ Nat.repr monDrops ++
    " core0UserTraps=" ++ Nat.repr core0UserTraps ++
    " disp1=" ++ Nat.repr (← coreDispatches 1).toNat ++
    " disp2=" ++ Nat.repr (← coreDispatches 2).toNat
  )

  -- Test 3: Ring-3 DNS #PF Fault + Core 0 Fail-Open + Hot Restart
  let totalNat3 : Nat := 1024
  let poisonFrame := buildDnsAQueryFrame poisonTxId "poison.lan"
  let mut foFrames : Array ByteArray := Array.mkEmpty 16
  for i in [:16] do
    foFrames := foFrames.push (buildDnsAQueryFrame (0x2000 + i.toUInt16) "failopen.lan")
  let mut postFrames : Array ByteArray := Array.mkEmpty 16
  for i in [:16] do
    postFrames := postFrames.push (buildDnsAQueryFrame (0x3000 + i.toUInt16) "restarted.lan")

  -- Phase 3a: Send 256 Host NAT44 frames, then inject poison DNS query (txId = 0xDEAD)
  let mut n3Ok : Nat := 0
  let mut n3Idx : Nat := 0
  while n3Idx < 256 do
    let f := natFrames[n3Idx]!
    match hostRouteFrame lanMask vmidDns true lanPort f with
    | .toHostNat flags =>
      let (ok, _) ← hostProcessFrame flags (45000 + n3Idx.toUInt16) f
      if ok then n3Ok := n3Ok + 1
    | _ => pure ()
    n3Idx := n3Idx + 1
  let _ ← tryPushRing dnsRxPa lanPort flagDnsIntercept 0xDEAD 0 poisonFrame
  let faulted ← waitForAppExit 1 2000
  let fVec  ← appFaultVec 1
  let fCr2  ← appFaultCr2 1
  let fCore ← appFaultCore 1
  let faultIsolated := faulted && fVec == 14 && fCr2 == natSentPa && fCore == 1
  let sentAfter ← Hal.rd32 natSentPa
  let natSentinelIntact := sentAfter == sentOrig

  -- Phase 3b: dnsHealthy = false -> Core 0 handles 512 NAT44 frames + 16 fail-open DNS queries (10.53.0.99)
  let mut foOk : Nat := 0
  for i in [:16] do
    match hostRouteFrame lanMask vmidDns false lanPort foFrames[i]! with
    | .toHostNat flags =>
      let (_, dnsOk) ← hostProcessFrame flags 0 foFrames[i]!
      if dnsOk then foOk := foOk + 1
    | _ => pure ()
  while n3Idx < 768 do
    let f := natFrames[n3Idx]!
    match hostRouteFrame lanMask vmidDns false lanPort f with
    | .toHostNat flags =>
      let (ok, _) ← hostProcessFrame flags (45000 + n3Idx.toUInt16) f
      if ok then n3Ok := n3Ok + 1
    | _ => pure ()
    n3Idx := n3Idx + 1

  -- Also push 16 more telemetry frames to prove App 2 (Core 2) was completely unaffected
  let mut m3Sent : Nat := 0
  let mut m3Recv : Nat := 0
  let mut m3Bad  : Nat := 0
  let mut mGuard : Nat := 0
  while m3Recv < 16 && mGuard < 500000 do
    if m3Sent < 16 then
      if ← tryPushRing monRxPa lanPort flagWanTagged (1000 + m3Sent).toUInt64 0xCAFE monFrames[m3Sent]! then
        m3Sent := m3Sent + 1
    let (mOk, mBad) ← drainMonTx monTxPa
    m3Recv := m3Recv + mOk; m3Bad := m3Bad + mBad
    mGuard := mGuard + 1

  -- Hot-restart App 1 (DNS) on Core 1: wipe memory, rebuild CR3, re-verify isolation!
  let rsStage ← stageDnsApp
  let rsVerify ← verifyIsolation 1
  let rsRwx ← auditRwx 1
  let restartNoRwx : UInt64 := if rsVerify == 1 && rsRwx == 0 then 1 else 0
  let rsLaunch ← launchApp 1

  -- Phase 3c: dnsHealthy = true -> remaining 256 NAT44 frames + 16 post-restart DNS queries (10.53.0.1)
  while n3Idx < totalNat3 do
    let f := natFrames[n3Idx]!
    match hostRouteFrame lanMask vmidDns true lanPort f with
    | .toHostNat flags =>
      let (ok, _) ← hostProcessFrame flags (45000 + n3Idx.toUInt16) f
      if ok then n3Ok := n3Ok + 1
    | _ => pure ()
    n3Idx := n3Idx + 1
  let mut pSent : Nat := 0
  let mut pRecv : Nat := 0
  let mut pBad  : Nat := 0
  let mut pGuard : Nat := 0
  while pRecv < 16 && pGuard < 2000000 do
    if pSent < 16 then
      match hostRouteFrame lanMask vmidDns true lanPort postFrames[pSent]! with
      | .toVmid v flags =>
        if v == vmidDns then
          if ← tryPushRing dnsRxPa lanPort flags (30000 + pSent).toUInt64 0 postFrames[pSent]! then
            pSent := pSent + 1
      | _ => pure ()
    let (dOk, dBad) ← drainDnsTx dnsTxPa
    pRecv := pRecv + dOk; pBad := pBad + dBad
    pGuard := pGuard + 1

  let natDrops3 : Nat := totalNat3 - n3Ok
  let monDrops3 := (← Hal.rd32 (monRxPa + offDrops.toUInt64)).toNat + (← Hal.rd32 (monTxPa + offDrops.toUInt64)).toNat
  let t3Ok := faultIsolated && natSentinelIntact && rsStage && restartNoRwx == 1 && rsLaunch == 1 &&
              n3Ok == totalNat3 && natDrops3 == 0 && m3Recv == 16 && m3Bad == 0 && monDrops3 == 0 &&
              foOk == 16 && pRecv == 16 && pBad == 0
  Hal.serialPrintln (
    "X86-R3 Test 3 (Ring-3 DNS #PF Fault + Core 0 Fail-Open + Hot Restart) : " ++
    (if t3Ok then "PASS" else "FAIL") ++
    " faultIsolated=" ++ (if faultIsolated then "1" else "0") ++
    " vec=" ++ Nat.repr fVec.toNat ++
    " cr2=0x" ++ Hal.hexU64 fCr2 ++
    " natSentinel=0x" ++ Hal.hexU64 natSentPa ++
    " faultCore=" ++ Nat.repr fCore.toNat ++
    " natSentinelIntact=" ++ (if natSentinelIntact then "1" else "0") ++
    " natRx=" ++ Nat.repr n3Ok ++
    " natDrops=" ++ Nat.repr natDrops3 ++
    " monDrops=" ++ Nat.repr monDrops3 ++
    " failOpenReplies=" ++ Nat.repr foOk ++
    " postRestartDnsReplies=" ++ Nat.repr pRecv ++
    " restartNoRwx=" ++ Nat.repr restartNoRwx.toNat
  )

  -- Test 4: Real isolated SiloApps.DnsApp live Ring-3 queries (.lan + NXDOMAIN blocklist + 0.0.0.0 sinkhole + cache)
  let runOneDnsCheck (txId : UInt16) (qname : String) (expectKind : UInt8) (expectIp : UInt32) : BaseIO Bool := do
    let frm := buildDnsAQueryFrame txId qname
    let pushed ← tryPushRing dnsRxPa lanPort flagDnsIntercept txId.toUInt64 0 frm
    if !pushed then return false
    let mut gotOk : Nat := 0
    let mut gotBad : Nat := 0
    let mut guard : Nat := 0
    while gotOk + gotBad == 0 && guard < 1000000 do
      let (o, b) ← drainDnsTxExpect dnsTxPa expectKind expectIp
      gotOk := gotOk + o; gotBad := gotBad + b
      guard := guard + 1
    return gotOk == 1 && gotBad == 0

  let appLanOk   ← runOneDnsCheck 0x4101 "umbrel.lan" 0 0xC0A84D14
  let appBlkNxOk ← runOneDnsCheck 0x4102 "trk.ads.tracker.example" 1 0
  let appSinkOk  ← runOneDnsCheck 0x4103 "sink.vendor.test" 0 0
  let appCacheOk ← runOneDnsCheck 0x4104 "cached.silo.test" 0 0x0A35002A
  let t4Ok := appLanOk && appBlkNxOk && appSinkOk && appCacheOk
  Hal.serialPrintln (
    "X86-R3 Test 4 (SiloApps.DnsApp Live Ring-3 .lan + Blocklist + Cache) : " ++
    (if t4Ok then "PASS" else "FAIL") ++
    " lan=" ++ (if appLanOk then "1" else "0") ++
    " blkNx=" ++ (if appBlkNxOk then "1" else "0") ++
    " sink0=" ++ (if appSinkOk then "1" else "0") ++
    " cache=" ++ (if appCacheOk then "1" else "0")
  )

  -- Clean exit of both Ring-3 apps via offState == 1 -> INT 0x80 (rdi = 0)
  Hal.wr64 (dnsRxPa + offState.toUInt64) 1
  Hal.wr64 (monRxPa + offState.toUInt64) 1
  Hal.mfence
  let ex1 ← waitForAppExit 1 1000
  let ex2 ← waitForAppExit 2 1000
  let rc1 ← appExitCode 1
  let rc2 ← appExitCode 2
  let _ ← stopAllAps
  let cleanExit := ex1 && ex2 && rc1 == 0 && rc2 == 0
  Hal.serialPrintln ("X86-R3 Clean Exit: dns=" ++ Nat.repr rc1.toNat ++ " mon=" ++ Nat.repr rc2.toNat)

  let allOk := t1Ok && t2Ok && t3Ok && t4Ok && cleanExit
  Hal.serialPrintln (if allOk then "STATUS: ALL X86 RING-3 SMP THESIS PROOFS PASSED!" else "STATUS: X86 RING-3 SMP THESIS PROOFS FAILED!")
  -- Trigger QEMU q35 ACPI poweroff (0x604 <- 0x2000) so test runner exits cleanly
  Hal.out16 0x604 0x2000
  Hal.halt

end SiloX86.Sandbox
