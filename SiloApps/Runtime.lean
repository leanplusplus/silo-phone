import SiloNet.Crossbar
import SiloNet.ManifestV2
import SiloNet.WhirZkp
import SiloNet.TripleRatchetZkp
import SiloApps.Manifests
import SiloApps.DnsApp
import SiloApps.UptimeApp
import SiloApps.RatchetApp

/-! # SiloApps.Runtime — Shared Production App Admission, Hot-Restart & Fail-Open Stub

Unified pure Core 0 runtime coordinator shared by:
- **Netgate 6100 (`SiloX86`)**
- **Banana Pi BPI-R4 (`SiloBpiR4`)**

Enforces:
1. `ManifestV2.verifyAppAdmission` for `silo.net.dns`, `silo.net.uptime`, and
   `silo.crypto.triple_ratchet_zkp` (`WhirZkp.verifyManifestProof`).
2. Crash-window auto-revert & hot-restart (`hotSwapped -> bundled -> revertedFailOpen`).
3. Compact **Core 0 fail-open DNS stub** (`core0FailOpenDnsReply`) when `DnsApp` is unavailable
   or reverted after repeated crashes.
4. Read-only `UptimeApp` telemetry snapshot ingestion & advisory failover hint export.

Zero `BaseIO`, zero MMIO, zero `unsafe`, zero `partial`, zero `extern`, zero `sorry`. -/

namespace SiloApps

namespace Runtime

open SiloNet.ManifestV2
open SiloNet.Crossbar

/-- Default Core 0 policy bitmasks per isolated production app. -/
def dnsPolicyCaps : UInt64 :=
  CAP_NET_DNS_BIND

def uptimePolicyCaps : UInt64 :=
  CAP_NET_TELEMETRY_READ |||
  CAP_NET_WAN_PROBE_TAG |||
  CAP_NET_FAILOVER_HINT |||
  CAP_NET_HTTP_INGEST

def ratchetPolicyCaps : UInt64 :=
  CAP_CRYPTO_WHIR_VERIFIED

/-- Admission & rollback state for a single isolated app slot. -/
structure AppSlotState where
  manifest     : ManifestV2
  admitted     : Bool             := false
  grantedCaps  : UInt64           := 0
  rollback     : AppRollbackState := {}
  restartCount : UInt32           := 0
  deriving Inhabited

/-- Unified pure runtime state for Core 0's production isolated apps. -/
structure ProdAppRuntime where
  coreAbi      : UInt32                 := coreAbiV2
  failOpenIp   : UInt32                 := 0xC0A84D01 -- 192.168.77.1
  failOpenHits : UInt64                 := 0
  dnsSlot      : AppSlotState           := { manifest := SiloApps.dnsManifest }
  uptimeSlot   : AppSlotState           := { manifest := SiloApps.uptimeManifest }
  ratchetSlot  : AppSlotState           := { manifest := SiloApps.ratchetManifest }
  dnsState     : DnsApp.DnsAppState     := {}
  uptimeState  : UptimeApp.UptimeAppState := {}
  ratchetState : Option RatchetApp.RatchetAppState := none
  lastHint     : UptimeApp.AdvisoryFailoverHint := { action := .none }
  deriving Inhabited

private def admitSlot (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (rootCommitment : ByteArray := zeroSha256)
    (proof? : Option SiloNet.WhirZkp.WhirProof := none) : AppSlotState :=
  match verifyAppAdmission m coreAbi policyCaps rootCommitment proof? with
  | none =>
    { manifest := m
      admitted := false
      grantedCaps := 0
      rollback := { initRollbackState m .revertedFailOpen true with hasBundledFallback := true } }
  | some caps =>
    { manifest := m
      admitted := true
      grantedCaps := caps
      rollback := initRollbackState m .bundled true }

private def defaultDnsState (gwIp : UInt32) : DnsApp.DnsAppState :=
  { leases := #[
      { hostname := "silo", ip := gwIp, expiresMs := 0, active := true },
      { hostname := "router", ip := gwIp, expiresMs := 0, active := true }
    ] }

/-- Initialize all 3 production isolated apps through Core 0 `ManifestV2.verifyAppAdmission`.
    `RatchetApp` requires a real WHIR PQ ZKP manifest proof and fails closed if missing/invalid. -/
def initProdRuntime (collectorId : String) (gwIp : UInt32) (gitSha8 : UInt64 := 0)
    (coreAbi : UInt32 := coreAbiV2) : ProdAppRuntime :=
  let dnsM := SiloApps.dnsManifest zeroSha256 gitSha8
  let upM  := SiloApps.uptimeManifest zeroSha256 gitSha8
  let dnsS := admitSlot dnsM coreAbi dnsPolicyCaps
  let upS  := admitSlot upM coreAbi uptimePolicyCaps
  -- Prove & verify RatchetApp manifest admission through Core 0 WhirZkp.verifyManifestProof
  let rPoly := RatchetApp.makeWitnessPoly 1
  let rRoot := SiloNet.WhirZkp.commitPolynomial SiloNet.WhirZkp.defaultPolicyParams rPoly
  let rM := RatchetApp.manifest rRoot gitSha8
  let rStmt := toPolicyStatement rM coreAbi rRoot
  let rProof := SiloNet.WhirZkp.proveManifestProof rStmt rPoly SiloNet.WhirZkp.defaultPolicyParams
  let initSec := Secp.Sha256.hash ("silo-prod-ratchet:" ++ collectorId).toUTF8
  let dh0 := Secp.Sha256.hash ("silo-prod-dh0:" ++ collectorId).toUTF8
  let ratchetOpt := RatchetApp.admitApp rM coreAbi ratchetPolicyCaps rRoot (some rProof) initSec dh0
  let ratchetS : AppSlotState :=
    match ratchetOpt with
    | some rs =>
      { manifest := rM
        admitted := rs.admitted
        grantedCaps := rs.grantedCaps
        rollback := initRollbackState rM .bundled true }
    | none =>
      { manifest := rM
        admitted := false
        grantedCaps := 0
        rollback := initRollbackState rM .revertedFailOpen true }
  { coreAbi := coreAbi
    failOpenIp := gwIp
    failOpenHits := 0
    dnsSlot := dnsS
    uptimeSlot := upS
    ratchetSlot := ratchetS
    dnsState := defaultDnsState gwIp
    uptimeState := { collectorId := collectorId }
    ratchetState := ratchetOpt
    lastHint := { action := .none } }

/-- Core 0 40-line fail-open DNS stub: answers UDP/53 A queries with `rt.failOpenIp`
    whenever `DnsApp` is not admitted or has reverted to `.revertedFailOpen`. -/
def core0FailOpenDnsReply (rt : ProdAppRuntime) (reqFrame : @& ByteArray)
    : (ProdAppRuntime × Option ByteArray) :=
  match buildDnsAReplyFrame reqFrame rt.failOpenIp with
  | some rep => ({ rt with failOpenHits := rt.failOpenHits + 1 }, some rep)
  | none => (rt, none)

/-- Dispatch a LAN DNS frame to `SiloApps.DnsApp` when healthy, or Core 0's fail-open stub otherwise. -/
def handleDnsFrame (rt : ProdAppRuntime) (reqFrame : @& ByteArray) (nowMs : UInt64)
    : (ProdAppRuntime × Option ByteArray × Bool) :=
  if !rt.dnsSlot.admitted || shouldFailOpen rt.dnsSlot.rollback then
    let (rt', rep?) := core0FailOpenDnsReply rt reqFrame
    (rt', rep?, true)
  else
    let (st', outcome) := DnsApp.handleCrossbarFrame rt.dnsState reqFrame nowMs
    match outcome with
    | .replyFrame rep => ({ rt with dnsState := st' }, some rep, false)
    | _ => ({ rt with dnsState := st' }, none, false)

/-- Record a crash for `dns` and trigger crash-window auto-revert / hot-restart if threshold hit. -/
def recordDnsCrash (rt : ProdAppRuntime) (nowSec : UInt64) : ProdAppRuntime :=
  let rb' := recordCrash rt.dnsSlot.rollback nowSec
  let didRevert := rb'.mode != rt.dnsSlot.rollback.mode
  let dnsState' := if rb'.mode == .bundled && didRevert then defaultDnsState rt.failOpenIp else rt.dnsState
  let restarts' := if didRevert then rt.dnsSlot.restartCount + 1 else rt.dnsSlot.restartCount
  { rt with
    dnsSlot := { rt.dnsSlot with rollback := rb', restartCount := restarts' }
    dnsState := dnsState' }

/-- Explicitly hot-restart `DnsApp` back into `.bundled` with a clean crash window. -/
def hotRestartDns (rt : ProdAppRuntime) (nowSec : UInt64) : ProdAppRuntime :=
  let rb' := { initRollbackState rt.dnsSlot.manifest .bundled true with windowStartSec := nowSec }
  { rt with
    dnsSlot := { rt.dnsSlot with
      admitted := true
      rollback := rb'
      restartCount := rt.dnsSlot.restartCount + 1 }
    dnsState := defaultDnsState rt.failOpenIp }

/-- Mark `DnsApp` as running a hot-swapped image (eligible for auto-revert on crash storm). -/
def beginDnsHotSwap (rt : ProdAppRuntime) (nowSec : UInt64) : ProdAppRuntime :=
  { rt with dnsSlot := { rt.dnsSlot with rollback := beginHotSwap rt.dnsSlot.rollback nowSec } }

/-- Feed a read-only WAN NIC snapshot into isolated `SiloApps.UptimeApp` and refresh failover hint. -/
def ingestWanSnapshot (rt : ProdAppRuntime) (snap : UptimeApp.NicSnapshot) (nowMs : UInt64)
    : ProdAppRuntime :=
  if !rt.uptimeSlot.admitted || shouldFailOpen rt.uptimeSlot.rollback then rt
  else
    let up' := UptimeApp.ingestNicSnapshot rt.uptimeState snap
    let hint := UptimeApp.evaluateAdvisoryFailover up' nowMs
    { rt with uptimeState := up', lastHint := hint }

/-- Update read-only DHCP lease count / local `.lan` hostnames from Core 0. -/
def syncDnsLease (rt : ProdAppRuntime) (hostname : String) (ip : UInt32) : ProdAppRuntime :=
  let next := rt.dnsState.leases.filter (fun l => l.hostname != hostname)
    |>.push { hostname := hostname, ip := ip, expiresMs := 0, active := true }
  { rt with dnsState := DnsApp.applyLeaseSnapshot rt.dnsState next }

private def modeLabel : AppRollbackMode → String
  | .bundled => "bundled"
  | .hotSwapped => "hot"
  | .revertedFailOpen => "failopen"

private def hintLabel (a : UptimeApp.FailoverHintAction) : String :=
  a.toString

private def slotSummary (s : AppSlotState) : String :=
  (if s.admitted then "ADMIT" else "DENY") ++ "(" ++ modeLabel s.rollback.mode ++ ")"

/-- Compact single-line boot/status summary (safe for serial/UART and `:5112` `'J'`). -/
def statusSummaryLine (rt : ProdAppRuntime) : String :=
  "apps=v" ++ Nat.repr rt.coreAbi.toNat ++
  " dns=" ++ slotSummary rt.dnsSlot ++
  " uptime=" ++ slotSummary rt.uptimeSlot ++
  " ratchet=" ++ slotSummary rt.ratchetSlot ++
  " fail_open=" ++ Nat.repr rt.failOpenHits.toNat ++
  " hint=" ++ hintLabel rt.lastHint.action

/-- Compact JSON object string for `NetControl.statusJson` (`"apps":{...}`). -/
def statusJsonObject (rt : ProdAppRuntime) : String :=
  "{\"abi\":" ++ Nat.repr rt.coreAbi.toNat ++
  ",\"dns\":{\"admitted\":" ++ (if rt.dnsSlot.admitted then "true" else "false") ++
    ",\"mode\":\"" ++ modeLabel rt.dnsSlot.rollback.mode ++ "\"" ++
    ",\"restarts\":" ++ Nat.repr rt.dnsSlot.restartCount.toNat ++
    ",\"hits\":" ++ Nat.repr rt.dnsState.stats.hits.toNat ++
    ",\"local_lan\":" ++ Nat.repr rt.dnsState.stats.localLan.toNat ++ "}" ++
  ",\"uptime\":{\"admitted\":" ++ (if rt.uptimeSlot.admitted then "true" else "false") ++
    ",\"mode\":\"" ++ modeLabel rt.uptimeSlot.rollback.mode ++ "\"" ++
    ",\"hint\":\"" ++ hintLabel rt.lastHint.action ++ "\"}" ++
  ",\"ratchet\":{\"admitted\":" ++ (if rt.ratchetSlot.admitted then "true" else "false") ++
    ",\"mode\":\"" ++ modeLabel rt.ratchetSlot.rollback.mode ++ "\"" ++
    ",\"epoch\":" ++ (match rt.ratchetState with | some rs => Nat.repr rs.epochState.epochCounter.toNat | none => "0") ++ "}" ++
  ",\"fail_open_hits\":" ++ Nat.repr rt.failOpenHits.toNat ++ "}"

/-- End-to-end self-test for production admission, crash-window auto-revert, fail-open DNS stub,
    hot-restart recovery, and `UptimeApp` snapshot -> advisory failover hint. -/
def selfTest : Bool := Id.run do
  let gwIp : UInt32 := 0xC0A84D01
  let rt0 := initProdRuntime "silo-selftest" gwIp 0x0000000000000001
  if !rt0.dnsSlot.admitted || !rt0.uptimeSlot.admitted || !rt0.ratchetSlot.admitted then
    return false
  -- 1. Healthy DNS query served by DnsApp (not fail-open stub)
  let q := buildDnsAQueryFrame 0x4101 "silo.lan"
  let (rt1, rep1?, fo1) := handleDnsFrame rt0 q 1000
  let dnsHealthyOk := !fo1 && match rep1? with
    | some rep => SiloNet.Packet.inetChecksum rep 14 20 == 0 && SiloNet.Packet.rd32Be rep (rep.size - 4) == gwIp
    | none => false
  -- 2. Crash storm: hotSwapped -> bundled (3 crashes in 60s) -> revertedFailOpen (3 more)
  let rtHot := beginDnsHotSwap rt1 100
  let rtBund := recordDnsCrash (recordDnsCrash (recordDnsCrash rtHot 105) 115) 125
  let rtFo := recordDnsCrash (recordDnsCrash (recordDnsCrash rtBund 200) 210) 220
  let (rtAfterFo, repFo?, fo2) := handleDnsFrame rtFo q 230000
  let foOk :=
    rtBund.dnsSlot.rollback.mode == .bundled &&
    rtFo.dnsSlot.rollback.mode == .revertedFailOpen &&
    fo2 && rtAfterFo.failOpenHits == 1 &&
    (match repFo? with
      | some rep => SiloNet.Packet.rd32Be rep (rep.size - 4) == gwIp
      | none => false)
  -- 3. Hot-restart recovers DnsApp out of fail-open stub
  let rtRec := hotRestartDns rtAfterFo 250
  let (_, repRec?, fo3) := handleDnsFrame rtRec q 251000
  let recOk := !fo3 && repRec?.isSome && rtRec.dnsSlot.rollback.mode == .bundled && rtRec.dnsSlot.restartCount >= 2
  -- 4. UptimeApp snapshot ingest
  let rtUp := ingestWanSnapshot rtRec {
    portIdx := 0, wanName := "wan0", device := "eth0", linkUp := true, speedMbps := 1000,
    rxBytes := 1024, txBytes := 512, isActiveWan := true, nowMs := 5000 } 5000
  let upOk := rtUp.uptimeSlot.admitted && rtUp.uptimeState.wans.size >= 1
  return dnsHealthyOk && foOk && recOk && upOk

end Runtime

end SiloApps
