import Secp.Sha256
import SiloNet.Packet
import SiloNet.ManifestV2

/-! # SiloApps.UptimeApp — Isolated `silo.net.uptime` v1.0.0 Telemetry & Health App

Hardware-agnostic, pure Lean 4 telemetry & WAN quality monitor designed to run isolated on
Cores 1–3 (ARM64 EL1 Stage-2 or x86_64 Ring-3 `CR3`/PCID) over `SiloNet.Crossbar` SPSC rings,
replacing `SiloX86/WanProbe.lean` and the Route10 shell daemon out of Core 0.

Features:
- Consumes read-only Core 0 NIC/WAN/DHCP snapshots + BPI-R4 AP station summaries.
- Exact rolling per-WAN metrics matching `uptime_measure`: RX/TX kbps deltas, 16-sample rolling
  ICMP loss % / min-RTT / jitter / RTT inflation (bloat) / stall duration, DNS & HTTP
  `/generate_204` probe state machine, and idle-gated bandwidth micro-burst eligibility.
- Interactivity classification (`smooth` / `noticeable` / `rough` / `stalled` / `offline`).
- Read-only **advisory failover hints** emitted back to Core 0 (zero direct NIC/NAT write access).
- RFC 2104 HMAC-SHA256 signing matching Cloudflare `ph4.fralex.art` (`X-Collector-*` canonical
  format) + canonical telemetry JSON & read-only LAN presence JSON (Umbrel / Home Assistant).
- Strict TCB boundary: ZERO `BaseIO`, ZERO MMIO, ZERO `unsafe`, ZERO `partial`, ZERO `extern`. -/

namespace SiloApps

namespace UptimeApp

open SiloNet.Packet
open SiloNet.ManifestV2

def maxWans         : Nat    := 8
def icmpWindowSize  : Nat    := 16
def sha256BlockSize : Nat    := 64

/-- Canonical `SILO_MANIFEST` v2 declaration for `silo.net.uptime` v1.0.0. -/
def manifest (imageSha256 : ByteArray := zeroSha256) (gitSha8 : UInt64 := 0) : ManifestV2 := {
  appId := "silo.net.uptime"
  appVerMajor := 1
  appVerMinor := 0
  appVerPatch := 0
  gitSha8 := gitSha8
  minCoreAbi := coreAbiV2
  maxCoreAbi := coreAbiV2
  capMask64 :=
    CAP_NET_TELEMETRY_READ |||
    CAP_NET_WAN_PROBE_TAG |||
    CAP_NET_FAILOVER_HINT |||
    CAP_NET_HTTP_INGEST
  imageSha256 := imageSha256
  zkpProofOff := 0
  zkpProofLen := 0
  maxCrashWindowSec := 60
  maxCrashesBeforeRevert := 3
}

/-! ## 1. Read-Only Snapshot Input Types & Policy -/

/-- Read-only per-WAN NIC/DHCP snapshot delivered from Core 0 via SPSC / `CapBroker`. -/
structure NicSnapshot where
  portIdx     : Nat    := 0
  wanName     : String := "wan0"
  device      : String := "igc0"
  linkUp      : Bool   := false
  speedMbps   : UInt32 := 1000
  rxBytes     : UInt64 := 0
  txBytes     : UInt64 := 0
  rxErrors    : UInt64 := 0
  txErrors    : UInt64 := 0
  wanIp       : UInt32 := 0
  gatewayIp   : UInt32 := 0
  externalIp  : UInt32 := 0
  routeMetric : UInt32 := 10
  uptimeSec   : UInt64 := 0
  isActiveWan : Bool   := false
  nowMs       : UInt64 := 0
  deriving Repr, BEq, Inhabited

/-- Read-only DHCP lease summary delivered from Core 0. -/
structure DhcpLeaseSummary where
  mac      : ByteArray := ByteArray.empty
  ip       : UInt32    := 0
  hostname : String    := ""
  active   : Bool      := true
  deriving Inhabited

/-- Read-only BPI-R4 AP wireless station summary. -/
structure ApStationSummary where
  apName       : String    := ""
  ssid         : String    := ""
  band         : String    := "5GHz"
  mac          : ByteArray := ByteArray.empty
  ip           : UInt32    := 0
  hostname     : String    := ""
  rssiDbm      : Int32     := (0xFFFFFFC4 : UInt32).toInt32 -- -60 dBm (bitwise constant, zero lean_int32_neg)
  txRateMbps   : UInt32    := 866
  connectedSec : UInt32    := 0
  deriving Inhabited

structure UptimePolicy where
  idleGateKbps     : UInt32 := 2000
  minBwKbps        : UInt32 := 10000
  maxRttInflateMs  : UInt32 := 150
  maxLossPct       : UInt32 := 5
  bwIntervalSec    : UInt32 := 60
  dnsIntervalMs    : UInt64 := 6000
  httpIntervalMs   : UInt64 := 9000
  icmpIntervalMs   : UInt32 := 500
  deriving Repr, BEq, Inhabited

/-! ## 2. Rolling 16-Sample ICMP, Rate, Probe & Interactivity State -/

structure IcmpSample where
  valid : Bool   := false
  ok    : Bool   := false
  rttMs : UInt32 := 0
  deriving Repr, BEq, Inhabited

inductive InteractivityClass where
  | smooth
  | noticeable
  | rough
  | stalled
  | offline
  deriving Repr, BEq, DecidableEq, Inhabited

def InteractivityClass.toString : InteractivityClass → String
  | .smooth     => "smooth"
  | .noticeable => "noticeable"
  | .rough      => "rough"
  | .stalled    => "stalled"
  | .offline    => "offline"

inductive FailoverHintAction where
  | none
  | preferBackup
  | urgentFailover
  deriving Repr, BEq, DecidableEq, Inhabited

def FailoverHintAction.toString : FailoverHintAction → String
  | .none           => "none"
  | .preferBackup   => "prefer_backup"
  | .urgentFailover => "urgent_failover"

/-- Pure advisory failover hint sent from `silo.net.uptime` to Core 0 (zero direct NIC/NAT writes). -/
structure AdvisoryFailoverHint where
  sourceWan       : String             := ""
  recommendedWan? : Option String      := none
  action          : FailoverHintAction := .none
  reason          : String             := "ok"
  interactivity   : InteractivityClass := .smooth
  score           : UInt32             := 100
  timestampMs     : UInt64             := 0
  deriving Repr, BEq, Inhabited

structure WanMetricsState where
  configured        : Bool              := false
  portIdx           : Nat               := 0
  wanName           : String            := ""
  device            : String            := ""
  linkUp            : Bool              := false
  speedMbps         : UInt32            := 0
  wanIp             : UInt32            := 0
  gatewayIp         : UInt32            := 0
  externalIp        : UInt32            := 0
  routeMetric       : UInt32            := 10
  uptimeSec         : UInt64            := 0
  isActiveWan       : Bool              := false
  -- Live RX/TX byte-rate sampling
  prevRxBytes       : UInt64            := 0
  prevTxBytes       : UInt64            := 0
  lastRateMs        : UInt64            := 0
  rxKbps            : UInt32            := 0
  txKbps            : UInt32            := 0
  rxErrors          : UInt64            := 0
  txErrors          : UInt64            := 0
  -- Rolling 16-sample ICMP window
  icmpRing          : Array IcmpSample  := Array.replicate icmpWindowSize {}
  icmpCursor        : Nat               := 0
  icmpSamples       : UInt8             := 0
  icmpLossPct       : UInt8             := 0
  minRttMs          : UInt32            := 0
  lastRttMs         : UInt32            := 0
  jitterMs          : UInt32            := 0
  rttInflateMs      : UInt32            := 0
  longestLossStreak : UInt32            := 0
  longestStallMs    : UInt32            := 0
  pingOk            : Bool              := false
  -- Active DNS probe state
  dnsOk             : Bool              := false
  dnsRttMs          : UInt32            := 0
  dnsConsecFail     : UInt32            := 0
  lastDnsMs         : UInt64            := 0
  -- Active HTTP /generate_204 dual-target probe state
  httpTarget0Ok     : Bool              := false
  httpTarget1Ok     : Bool              := false
  httpOk            : Bool              := false
  httpStatus        : UInt16            := 0
  httpTtfbMs        : UInt32            := 0
  httpSamples       : UInt32            := 0
  httpFailures      : UInt32            := 0
  httpConsecFail    : UInt32            := 0
  lastHttpMs        : UInt64            := 0
  -- Idle-gated bandwidth micro-burst state
  bwDownKbps        : UInt32            := 0
  bwSamples         : UInt32            := 0
  lastBwMs          : UInt64            := 0
  bwSkippedBusy     : Bool              := false
  deriving Inhabited

structure UptimeAppState where
  collectorId : String                 := "silo-router-01"
  policy      : UptimePolicy           := {}
  wans        : Array WanMetricsState  := Array.replicate maxWans {}
  leases      : Array DhcpLeaseSummary := #[]
  stations    : Array ApStationSummary := #[]
  deriving Inhabited

/-! ## 3. Pure HTTP 204 Parser, Idle-Gate & Rolling Metrics Calculators -/

/-- Pure HTTP/1.x status code parser: `"HTTP/1.x NNN ..."` -> `some NNN`. -/
def parseHttpStatusCode (pay : @& ByteArray) : Option UInt16 := Id.run do
  if pay.size < 12 then return none
  if byteAt pay 0 != 0x48 || byteAt pay 1 != 0x54 || byteAt pay 2 != 0x54 ||
     byteAt pay 3 != 0x50 || byteAt pay 4 != 0x2F then
    return none
  let mut i := 5
  while i < pay.size && byteAt pay i != 0x20 do
    i := i + 1
  if i + 4 > pay.size then return none
  i := i + 1
  let d0 := byteAt pay i
  let d1 := byteAt pay (i + 1)
  let d2 := byteAt pay (i + 2)
  if d0 < 0x30 || d0 > 0x39 || d1 < 0x30 || d1 > 0x39 || d2 < 0x30 || d2 > 0x39 then
    return none
  let code := (d0 - 0x30).toNat * 100 + (d1 - 0x30).toNat * 10 + (d2 - 0x30).toNat
  return some code.toUInt16

/-- Returns `true` when an active WAN bandwidth micro-burst is permitted under the idle gate.
    Active WAN bursts require `rxKbps + txKbps <= idleGateKbps` unless `forced = true`;
    standby WANs are always eligible so backup link capacity stays measured without hurting live traffic. -/
@[inline] def isBwBurstEligible (isActiveWan : Bool) (rxKbps txKbps idleGateKbps : UInt32)
    (forced : Bool := false) : Bool :=
  forced || !isActiveWan || (rxKbps + txKbps) <= idleGateKbps

/-- Computes downstream throughput in kbps from `(bodyBytes, elapsedMs)`. -/
@[inline] def computeBwKbps (bodyBytes : UInt32) (elapsedMs : UInt64) : UInt32 :=
  let denom : UInt64 := if elapsedMs == 0 then 1 else elapsedMs
  ((bodyBytes.toUInt64 * 8) / denom).toUInt32

/-- Updates a WAN's live RX/TX kbps deltas and link metadata from a Core 0 `NicSnapshot`. -/
def ingestNicSnapshot (st : UptimeAppState) (snap : NicSnapshot) : UptimeAppState := Id.run do
  if snap.portIdx >= st.wans.size then return st
  let w0 := st.wans[snap.portIdx]!
  let (rxKbps, txKbps, prevRx, prevTx, lastMs) :=
    if !w0.configured || w0.lastRateMs == 0 then
      (0, 0, snap.rxBytes, snap.txBytes, snap.nowMs)
    else if snap.nowMs >= w0.lastRateMs + 1000 then
      let dt := snap.nowMs - w0.lastRateMs
      let dRx := if snap.rxBytes >= w0.prevRxBytes then snap.rxBytes - w0.prevRxBytes else 0
      let dTx := if snap.txBytes >= w0.prevTxBytes then snap.txBytes - w0.prevTxBytes else 0
      (((dRx * 8) / dt).toUInt32, ((dTx * 8) / dt).toUInt32, snap.rxBytes, snap.txBytes, snap.nowMs)
    else
      (w0.rxKbps, w0.txKbps, w0.prevRxBytes, w0.prevTxBytes, w0.lastRateMs)
  let w1 : WanMetricsState := { w0 with
    configured := true
    portIdx := snap.portIdx
    wanName := snap.wanName
    device := snap.device
    linkUp := snap.linkUp
    speedMbps := snap.speedMbps
    wanIp := snap.wanIp
    gatewayIp := snap.gatewayIp
    externalIp := snap.externalIp
    routeMetric := snap.routeMetric
    uptimeSec := snap.uptimeSec
    isActiveWan := snap.isActiveWan
    prevRxBytes := prevRx
    prevTxBytes := prevTx
    lastRateMs := lastMs
    rxKbps := rxKbps
    txKbps := txKbps
    rxErrors := snap.rxErrors
    txErrors := snap.txErrors
  }
  return { st with wans := st.wans.set! snap.portIdx w1 }

/-- Recomputes loss %, baseline min-RTT, mean consecutive jitter, RTT inflation, and longest stall
    across the chronological 16-sample rolling ICMP window. -/
private def recomputeIcmpWindow (w : WanMetricsState) (icmpIntervalMs : UInt32) : WanMetricsState := Id.run do
  let count := w.icmpSamples.toNat
  if count == 0 then return w
  let oldest := (w.icmpCursor + icmpWindowSize - count) % icmpWindowSize
  let mut missed : Nat := 0
  let mut minRtt : UInt32 := 0
  let mut lastOkRtt : UInt32 := 0
  let mut anyOk := false
  let mut prevOk := false
  let mut prevRtt : UInt32 := 0
  let mut jitterSum : UInt64 := 0
  let mut jitterPairs : UInt64 := 0
  let mut curStreak : UInt32 := 0
  let mut maxStreak : UInt32 := 0
  for k in [:count] do
    let idx := (oldest + k) % icmpWindowSize
    let s := w.icmpRing[idx]!
    if s.valid && s.ok then
      let r := if s.rttMs == 0 then 1 else s.rttMs
      if minRtt == 0 || r < minRtt then minRtt := r
      lastOkRtt := r
      anyOk := true
      if prevOk then
        let diff := if r >= prevRtt then r - prevRtt else prevRtt - r
        jitterSum := jitterSum + diff.toUInt64
        jitterPairs := jitterPairs + 1
      prevOk := true
      prevRtt := r
      curStreak := 0
    else
      missed := missed + 1
      prevOk := false
      curStreak := curStreak + 1
      if curStreak > maxStreak then maxStreak := curStreak
  let lossPct := (missed * 100) / count
  let jitter := if jitterPairs == 0 then 0 else (jitterSum / jitterPairs).toUInt32
  let infl := if anyOk && lastOkRtt > minRtt then lastOkRtt - minRtt else 0
  return { w with
    icmpLossPct := lossPct.toUInt8
    minRttMs := minRtt
    lastRttMs := if anyOk then lastOkRtt else w.lastRttMs
    jitterMs := jitter
    rttInflateMs := infl
    longestLossStreak := maxStreak
    longestStallMs := maxStreak * icmpIntervalMs
    pingOk := anyOk
  }

/-- Records one ICMP probe outcome into the rolling 16-sample window for `portIdx`. -/
def recordIcmpSample (st : UptimeAppState) (portIdx : Nat) (ok : Bool) (rttMs : UInt32) : UptimeAppState := Id.run do
  if portIdx >= st.wans.size then return st
  let w := st.wans[portIdx]!
  let ring := if w.icmpRing.size < icmpWindowSize then Array.replicate icmpWindowSize {} else w.icmpRing
  let slot := w.icmpCursor % icmpWindowSize
  let ring' := ring.set! slot { valid := true, ok := ok, rttMs := rttMs }
  let samples' := if w.icmpSamples < icmpWindowSize.toUInt8 then w.icmpSamples + 1 else icmpWindowSize.toUInt8
  let w1 := { w with
    icmpRing := ring'
    icmpCursor := (slot + 1) % icmpWindowSize
    icmpSamples := samples'
  }
  let w2 := recomputeIcmpWindow w1 st.policy.icmpIntervalMs
  return { st with wans := st.wans.set! portIdx w2 }

/-- Records an active DNS probe result for `portIdx`. -/
def recordDnsProbe (st : UptimeAppState) (portIdx : Nat) (ok : Bool) (rttMs : UInt32)
    (nowMs : UInt64) : UptimeAppState := Id.run do
  if portIdx >= st.wans.size then return st
  let w := st.wans[portIdx]!
  let w' := { w with
    dnsOk := ok
    dnsRttMs := if ok then rttMs else w.dnsRttMs
    dnsConsecFail := if ok then 0 else w.dnsConsecFail + 1
    lastDnsMs := nowMs
  }
  return { st with wans := st.wans.set! portIdx w' }

/-- Records an active HTTP `/generate_204` probe response (strictly requiring status `204`). -/
def recordHttp204Probe (st : UptimeAppState) (portIdx : Nat) (targetIdx : UInt8)
    (httpResp : @& ByteArray) (ttfbMs : UInt32) (nowMs : UInt64) : UptimeAppState := Id.run do
  if portIdx >= st.wans.size then return st
  let w := st.wans[portIdx]!
  let code := (parseHttpStatusCode httpResp).getD 0
  let ok := code == 204
  let t0 := if targetIdx == 0 then ok else w.httpTarget0Ok
  let t1 := if targetIdx == 1 then ok else w.httpTarget1Ok
  let anyOk := t0 || t1
  let w' := { w with
    httpTarget0Ok := t0
    httpTarget1Ok := t1
    httpOk := anyOk
    httpStatus := code
    httpTtfbMs := if ok then ttfbMs else w.httpTtfbMs
    httpSamples := w.httpSamples + 1
    httpFailures := if ok then w.httpFailures else w.httpFailures + 1
    httpConsecFail := if ok then 0 else if !anyOk then w.httpConsecFail + 1 else w.httpConsecFail
    lastHttpMs := nowMs
  }
  return { st with wans := st.wans.set! portIdx w' }

/-- Evaluates idle-gate eligibility and records a bandwidth micro-burst or skip for `portIdx`. -/
def recordBwBurst (st : UptimeAppState) (portIdx : Nat) (bodyBytes : UInt32) (elapsedMs : UInt64)
    (nowMs : UInt64) (forced : Bool := false) : (UptimeAppState × Bool) := Id.run do
  if portIdx >= st.wans.size then return (st, false)
  let w := st.wans[portIdx]!
  if !isBwBurstEligible w.isActiveWan w.rxKbps w.txKbps st.policy.idleGateKbps forced then
    let w' := { w with bwSkippedBusy := true, lastBwMs := nowMs }
    return ({ st with wans := st.wans.set! portIdx w' }, false)
  let kbps := computeBwKbps bodyBytes elapsedMs
  let w' := { w with
    bwDownKbps := kbps
    bwSamples := w.bwSamples + 1
    lastBwMs := nowMs
    bwSkippedBusy := false
  }
  return ({ st with wans := st.wans.set! portIdx w' }, true)

/-- Replaces read-only DHCP lease & BPI-R4 AP station summaries. -/
def updatePresenceSnapshots (st : UptimeAppState) (leases : Array DhcpLeaseSummary)
    (stations : Array ApStationSummary) : UptimeAppState :=
  { st with leases := leases, stations := stations }

/-! ## 4. Interactivity Classification & Read-Only Advisory Failover Hints -/

/-- Computes the `uptime_measure` interactivity score (`0..100`) and class
    (`smooth`, `noticeable`, `rough`, `stalled`, `offline`). -/
def classifyWan (w : @& WanMetricsState) : (InteractivityClass × UInt32) :=
  if !w.linkUp || (!w.pingOk && !w.httpOk) then
    (.offline, 0)
  else
    let bloatPen : Nat :=
      if w.rttInflateMs > 150 then (w.rttInflateMs.toNat - 150) / 10 else 0
    let jitterPen : Nat :=
      if w.jitterMs > 30 then (w.jitterMs.toNat - 30) / 2 else 0
    let httpPen : Nat :=
      if w.httpSamples > 0 then (w.httpFailures.toNat * 30) / w.httpSamples.toNat else 0
    let totalPen : Nat := w.icmpLossPct.toNat + bloatPen + jitterPen + httpPen
    let score : UInt32 :=
      if totalPen >= 100 then 0 else (100 - totalPen).toUInt32
    if w.longestStallMs >= 1000 || (w.httpSamples > 0 && w.httpFailures == w.httpSamples) then
      (.stalled, score)
    else if score < 70 then
      (.rough, score)
    else if score < 95 then
      (.noticeable, score)
    else
      (.smooth, score)

/-- Checks policy degradation thresholds for a single WAN (`(degraded, reason)`). -/
def evaluatePolicyDegrade (w : @& WanMetricsState) (pol : @& UptimePolicy) : (Bool × String) :=
  if !w.linkUp then (true, "link_down")
  else if !w.pingOk && !w.httpOk then (true, "offline")
  else if w.icmpSamples >= 4 && w.icmpLossPct.toUInt32 > pol.maxLossPct then (true, "loss")
  else if w.minRttMs > 0 && w.rttInflateMs > pol.maxRttInflateMs then (true, "rtt_bloat")
  else if w.dnsConsecFail >= 2 then (true, "dns_fail")
  else if w.httpConsecFail >= 2 then (true, "http_fail")
  else if w.bwSamples > 0 && pol.minBwKbps > 0 && w.bwDownKbps < pol.minBwKbps then (true, "bw_low")
  else (false, "ok")

private def isHealthyBackup (cls : InteractivityClass) : Bool :=
  cls == .smooth || cls == .noticeable

/-- Emits a pure read-only **advisory failover hint** for Core 0.
    Never mutates NIC, NAT44, or routing state directly. -/
def evaluateAdvisoryFailover (st : @& UptimeAppState) (nowMs : UInt64) : AdvisoryFailoverHint := Id.run do
  let mut activeIdx? : Option Nat := none
  for i in [:st.wans.size] do
    let w := st.wans[i]!
    if w.configured && w.isActiveWan then
      activeIdx? := some i
  match activeIdx? with
  | none =>
    return { action := .none, reason := "no_active_wan", timestampMs := nowMs }
  | some aIdx =>
    let active := st.wans[aIdx]!
    let (aCls, aScore) := classifyWan active
    let (polDeg, polReason) := evaluatePolicyDegrade active st.policy
    -- Find best healthy standby WAN (highest score, tie-break lowest routeMetric)
    let mut bestBackup? : Option (String × UInt32 × UInt32) := none
    for i in [:st.wans.size] do
      if i != aIdx then
        let cand := st.wans[i]!
        if cand.configured && cand.linkUp then
          let (cCls, cScore) := classifyWan cand
          if isHealthyBackup cCls then
            match bestBackup? with
            | none => bestBackup? := some (cand.wanName, cScore, cand.routeMetric)
            | some (_, bScore, bMetric) =>
              if cScore > bScore || (cScore == bScore && cand.routeMetric < bMetric) then
                bestBackup? := some (cand.wanName, cScore, cand.routeMetric)
    let recWan? := bestBackup?.map (·.1)
    if aCls == .offline || aCls == .stalled then
      return {
        sourceWan := active.wanName
        recommendedWan? := recWan?
        action := .urgentFailover
        reason := if polDeg then polReason else aCls.toString
        interactivity := aCls
        score := aScore
        timestampMs := nowMs
      }
    else if aCls == .rough || polDeg then
      return {
        sourceWan := active.wanName
        recommendedWan? := recWan?
        action := if recWan?.isSome then .preferBackup else .none
        reason := if polDeg then polReason else "rough"
        interactivity := aCls
        score := aScore
        timestampMs := nowMs
      }
    else
      return {
        sourceWan := active.wanName
        recommendedWan? := none
        action := .none
        reason := "ok"
        interactivity := aCls
        score := aScore
        timestampMs := nowMs
      }

/-! ## 5. RFC 2104 HMAC-SHA256 & `ph4.fralex.art` Signed Ingest Envelope -/

private def hexDigitLower (v : UInt8) : Char :=
  if v < 10 then Char.ofNat (48 + v.toNat) else Char.ofNat (97 + (v.toNat - 10))

def bytesToHexLower (b : @& ByteArray) : String := Id.run do
  let mut chars : List Char := []
  for i in [:b.size] do
    let x := byteAt b i
    chars := hexDigitLower (x >>> 4) :: chars
    chars := hexDigitLower (x &&& 0x0F) :: chars
  return String.ofList chars.reverse

/-- Pure RFC 2104 HMAC-SHA256 built directly on `Secp.Sha256.hash`. -/
def hmacSha256 (key msg : @& ByteArray) : ByteArray := Id.run do
  let k0 := if key.size > sha256BlockSize then Secp.Sha256.hash key else key
  let mut ipad := ByteArray.emptyWithCapacity (sha256BlockSize + msg.size)
  let mut opad := ByteArray.emptyWithCapacity (sha256BlockSize + 32)
  for i in [:sha256BlockSize] do
    let kb := if i < k0.size then byteAt k0 i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5C)
  for i in [:msg.size] do
    ipad := ipad.push (byteAt msg i)
  let inner := Secp.Sha256.hash ipad
  for i in [:inner.size] do
    opad := opad.push (byteAt inner i)
  return Secp.Sha256.hash opad

/-- Signed Cloudflare `ph4.fralex.art` ingest request envelope (`X-Collector-*` headers + body). -/
structure IngestEnvelope where
  endpointPath     : String
  collectorId      : String
  timestampSec     : UInt64
  nonce            : String
  contentType      : String
  payloadSha256Hex : String
  signatureHex     : String
  body             : String
  deriving Repr, BEq, Inhabited

/-- Builds the canonical `ph4.fralex.art` signing string:
    `POST\n<endpointPath>\n<timestampSec>\n<nonce>\n<payloadSha256Hex>`. -/
def buildCanonicalSignString (endpointPath : String) (timestampSec : UInt64)
    (nonce payloadSha256Hex : String) : String :=
  "POST\n" ++ endpointPath ++ "\n" ++ Nat.repr timestampSec.toNat ++ "\n" ++ nonce ++ "\n" ++ payloadSha256Hex

/-- Signs a JSON/CSV ingest payload for Cloudflare `ph4.fralex.art` using HMAC-SHA256. -/
def signIngestPayload (secret : @& ByteArray) (collectorId endpointPath nonce : String)
    (timestampSec : UInt64) (body : String) (contentType : String := "application/json")
    : IngestEnvelope :=
  let payloadDigest := bytesToHexLower (Secp.Sha256.hash body.toUTF8)
  let canonical := buildCanonicalSignString endpointPath timestampSec nonce payloadDigest
  let sigHex := bytesToHexLower (hmacSha256 secret canonical.toUTF8)
  { endpointPath := endpointPath
    collectorId := collectorId
    timestampSec := timestampSec
    nonce := nonce
    contentType := contentType
    payloadSha256Hex := payloadDigest
    signatureHex := sigHex
    body := body }

/-- Verifies an `IngestEnvelope` against `secret` in constant time (`Packet.bytesEq`). -/
def verifyIngestEnvelope (secret : @& ByteArray) (env : @& IngestEnvelope) : Bool :=
  let expectedDigest := bytesToHexLower (Secp.Sha256.hash env.body.toUTF8)
  if !bytesEq expectedDigest.toUTF8 env.payloadSha256Hex.toUTF8 then false
  else
    let canonical := buildCanonicalSignString env.endpointPath env.timestampSec env.nonce expectedDigest
    let expectedSig := bytesToHexLower (hmacSha256 secret canonical.toUTF8)
    bytesEq expectedSig.toUTF8 env.signatureHex.toUTF8

/-! ## 6. Canonical Telemetry JSON & Read-Only LAN Presence JSON Builders -/

private def jsonEscape (s : String) : String := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity raw.size
  for i in [:raw.size] do
    let b := byteAt raw i
    if b == 0x22 then -- '"'
      out := (out.push 0x5C).push 0x22
    else if b == 0x5C then -- '\'
      out := (out.push 0x5C).push 0x5C
    else if b == 0x0A then
      out := (out.push 0x5C).push 0x6E
    else if b == 0x0D then
      out := (out.push 0x5C).push 0x72
    else if b == 0x09 then
      out := (out.push 0x5C).push 0x74
    else if b >= 0x20 then
      out := out.push b
  return (String.fromUTF8? out).getD ""

private def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonInt (x : Int32) : String :=
  let u := x.toUInt32
  if (u &&& 0x80000000) != 0 then "-" ++ Nat.repr ((0 - u).toNat)
  else Nat.repr u.toNat

/-- Formats a canonical JSON telemetry snapshot of all monitored WANs + advisory failover hint. -/
def formatTelemetryJson (st : @& UptimeAppState) (epochSec : UInt64) : String := Id.run do
  let nowMs := epochSec * 1000
  let hint := evaluateAdvisoryFailover st nowMs
  let mut wansJson := ""
  let mut first := true
  for i in [:st.wans.size] do
    let w := st.wans[i]!
    if w.configured then
      if !first then wansJson := wansJson ++ ","
      first := false
      let (cls, score) := classifyWan w
      let bwElig := isBwBurstEligible w.isActiveWan w.rxKbps w.txKbps st.policy.idleGateKbps false
      wansJson := wansJson ++
        "{\"wan\":" ++ jsonStr w.wanName ++
        ",\"device\":" ++ jsonStr w.device ++
        ",\"active\":" ++ jsonBool w.isActiveWan ++
        ",\"link_up\":" ++ jsonBool w.linkUp ++
        ",\"speed_mbps\":" ++ Nat.repr w.speedMbps.toNat ++
        ",\"wan_ip\":" ++ jsonStr (ipv4Str w.wanIp) ++
        ",\"external_ip\":" ++ jsonStr (ipv4Str w.externalIp) ++
        ",\"rx_kbps\":" ++ Nat.repr w.rxKbps.toNat ++
        ",\"tx_kbps\":" ++ Nat.repr w.txKbps.toNat ++
        ",\"loss_pct\":" ++ Nat.repr w.icmpLossPct.toNat ++
        ",\"min_rtt_ms\":" ++ Nat.repr w.minRttMs.toNat ++
        ",\"jitter_ms\":" ++ Nat.repr w.jitterMs.toNat ++
        ",\"rtt_inflate_ms\":" ++ Nat.repr w.rttInflateMs.toNat ++
        ",\"stall_ms\":" ++ Nat.repr w.longestStallMs.toNat ++
        ",\"dns_ok\":" ++ jsonBool w.dnsOk ++
        ",\"http_ok\":" ++ jsonBool w.httpOk ++
        ",\"bw_down_kbps\":" ++ Nat.repr w.bwDownKbps.toNat ++
        ",\"bw_eligible\":" ++ jsonBool bwElig ++
        ",\"interactive_score\":" ++ Nat.repr score.toNat ++
        ",\"interactive_class\":" ++ jsonStr cls.toString ++ "}"
  let recJson := match hint.recommendedWan? with
    | some r => jsonStr r
    | none => "null"
  return "{\"schema\":\"silo.uptime.v1\"" ++
    ",\"collector\":" ++ jsonStr st.collectorId ++
    ",\"epoch\":" ++ Nat.repr epochSec.toNat ++
    ",\"advisory_failover\":{\"action\":" ++ jsonStr hint.action.toString ++
    ",\"source_wan\":" ++ jsonStr hint.sourceWan ++
    ",\"recommended_wan\":" ++ recJson ++
    ",\"reason\":" ++ jsonStr hint.reason ++
    ",\"score\":" ++ Nat.repr hint.score.toNat ++ "}" ++
    ",\"wans\":[" ++ wansJson ++ "]}"

/-- Formats read-only LAN presence JSON for Umbrel / Home Assistant from DHCP leases & BPI-R4 AP stations. -/
def formatLanPresenceJson (st : @& UptimeAppState) (epochSec : UInt64) : String := Id.run do
  let mut leasesJson := ""
  for i in [:st.leases.size] do
    let l := st.leases[i]!
    if i > 0 then leasesJson := leasesJson ++ ","
    leasesJson := leasesJson ++
      "{\"mac\":" ++ jsonStr (macStr l.mac) ++
      ",\"ip\":" ++ jsonStr (ipv4Str l.ip) ++
      ",\"hostname\":" ++ jsonStr l.hostname ++
      ",\"active\":" ++ jsonBool l.active ++ "}"
  let mut staJson := ""
  for i in [:st.stations.size] do
    let s := st.stations[i]!
    if i > 0 then staJson := staJson ++ ","
    staJson := staJson ++
      "{\"ap\":" ++ jsonStr s.apName ++
      ",\"ssid\":" ++ jsonStr s.ssid ++
      ",\"band\":" ++ jsonStr s.band ++
      ",\"mac\":" ++ jsonStr (macStr s.mac) ++
      ",\"ip\":" ++ jsonStr (ipv4Str s.ip) ++
      ",\"hostname\":" ++ jsonStr s.hostname ++
      ",\"rssi_dbm\":" ++ jsonInt s.rssiDbm ++
      ",\"tx_rate_mbps\":" ++ Nat.repr s.txRateMbps.toNat ++
      ",\"connected_sec\":" ++ Nat.repr s.connectedSec.toNat ++ "}"
  return "{\"schema\":\"silo.lan_presence.v1\"" ++
    ",\"read_only\":true" ++
    ",\"collector\":" ++ jsonStr st.collectorId ++
    ",\"epoch\":" ++ Nat.repr epochSec.toNat ++
    ",\"leases\":[" ++ leasesJson ++ "]" ++
    ",\"stations\":[" ++ staJson ++ "]}"

/-! ## 7. Deterministic Self-Test -/

def selfTest : Bool := Id.run do
  -- 1. RFC 4231 HMAC-SHA256 Test Case 2 (key = "Jefe", data = "what do ya want for nothing?")
  let rfc4231Tc2 := bytesToHexLower (hmacSha256 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8)
  let hmacVecOk :=
    rfc4231Tc2 == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"

  -- 2. Multi-WAN snapshot ingestion + RX/TX kbps delta computation
  let mut st : UptimeAppState := { collectorId := "netgate6100-home" }
  st := ingestNicSnapshot st {
    portIdx := 0, wanName := "wan1", device := "ix0", linkUp := true, speedMbps := 1000,
    rxBytes := 100000, txBytes := 50000, wanIp := 0xCB00710A, externalIp := 0xCB00710A,
    routeMetric := 10, isActiveWan := true, nowMs := 1000
  }
  st := ingestNicSnapshot st {
    portIdx := 0, wanName := "wan1", device := "ix0", linkUp := true, speedMbps := 1000,
    rxBytes := 600000, txBytes := 150000, wanIp := 0xCB00710A, externalIp := 0xCB00710A,
    routeMetric := 10, isActiveWan := true, nowMs := 2000
  }
  st := ingestNicSnapshot st {
    portIdx := 1, wanName := "wan2", device := "ix1", linkUp := true, speedMbps := 500,
    rxBytes := 20000, txBytes := 10000, wanIp := 0xC633640A, externalIp := 0xC633640A,
    routeMetric := 20, isActiveWan := false, nowMs := 2000
  }
  -- wan1: dRx = 500,000 B in 1000 ms -> 4000 kbps; dTx = 100,000 B -> 800 kbps (total 4800 > 2000 idleGate!)
  let rateOk := st.wans[0]!.rxKbps == 4000 && st.wans[0]!.txKbps == 800

  -- 3. Idle-gate enforcement: active WAN busy (4800 > 2000) skipped; standby WAN allowed; forced allowed
  let (st1, ranBusy) := recordBwBurst st 0 131072 50 3000 false
  let (st2, ranStandby) := recordBwBurst st1 1 131072 50 3000 false
  let (st3, ranForced) := recordBwBurst st2 0 131072 50 3500 true
  let gateOk := !ranBusy && st1.wans[0]!.bwSkippedBusy && ranStandby && ranForced &&
    st2.wans[1]!.bwDownKbps == 20971 &&
    isBwBurstEligible true 500 200 2000 false &&
    !isBwBurstEligible true 1500 600 2000 false

  -- 4. Healthy smooth WANs -> advisory failover = .none
  let http204 := "HTTP/1.1 204 No Content\r\n\r\n".toUTF8
  let http302 := "HTTP/1.1 302 Found\r\nLocation: http://portal\r\n\r\n".toUTF8
  let mut stH := st3
  for _ in [:4] do
    stH := recordIcmpSample stH 0 true 12
    stH := recordIcmpSample stH 1 true 18
  stH := recordDnsProbe stH 0 true 8 4000
  stH := recordDnsProbe stH 1 true 11 4000
  stH := recordHttp204Probe stH 0 0 http204 25 4000
  stH := recordHttp204Probe stH 1 0 http204 30 4000
  let (cls0Smooth, score0Smooth) := classifyWan stH.wans[0]!
  let hintHealthy := evaluateAdvisoryFailover stH 4500
  let smoothOk := cls0Smooth == .smooth && score0Smooth == 100 && hintHealthy.action == .none

  -- 5. Impairment classes: noticeable, rough, stalled, offline + advisory failover hints
  -- 5a. Noticeable: 1 miss out of 16 (6% loss -> score 94 -> noticeable)
  let mut stNot := stH
  for _ in [:11] do stNot := recordIcmpSample stNot 0 true 12
  stNot := recordIcmpSample stNot 0 false 0
  let (clsNot, _) := classifyWan stNot.wans[0]!

  -- 5b. Rough: high jitter + bloat + loss -> prefers backup wan2
  let mut stRough := stH
  stRough := recordIcmpSample stRough 0 true 10
  stRough := recordIcmpSample stRough 0 true 250
  stRough := recordIcmpSample stRough 0 false 0
  stRough := recordIcmpSample stRough 0 true 20
  stRough := recordIcmpSample stRough 0 false 0
  stRough := recordHttp204Probe stRough 0 0 http302 90 5000 -- captive portal rejected!
  let (clsRough, _) := classifyWan stRough.wans[0]!
  let hintRough := evaluateAdvisoryFailover stRough 5500

  -- 5c. Stalled: 2 consecutive missed pings (2 * 500ms = 1000ms stall) -> urgentFailover to wan2
  let mut stStall := stH
  stStall := recordIcmpSample stStall 0 false 0
  stStall := recordIcmpSample stStall 0 false 0
  let (clsStall, _) := classifyWan stStall.wans[0]!
  let hintStall := evaluateAdvisoryFailover stStall 6000

  -- 5d. Offline: linkDown on wan1 -> urgentFailover to wan2
  let stOff := ingestNicSnapshot stH {
    portIdx := 0, wanName := "wan1", device := "ix0", linkUp := false, speedMbps := 0,
    rxBytes := 600000, txBytes := 150000, routeMetric := 10, isActiveWan := true, nowMs := 7000
  }
  let (clsOff, scoreOff) := classifyWan stOff.wans[0]!
  let hintOff := evaluateAdvisoryFailover stOff 7500

  let classOk :=
    clsNot == .noticeable &&
    clsRough == .rough && hintRough.action == .preferBackup && hintRough.recommendedWan? == some "wan2" &&
    clsStall == .stalled && hintStall.action == .urgentFailover && hintStall.recommendedWan? == some "wan2" &&
    clsOff == .offline && scoreOff == 0 && hintOff.action == .urgentFailover && hintOff.recommendedWan? == some "wan2"

  -- 6. JSON telemetry & LAN presence + HMAC-SHA256 ingest envelope signing & tamper rejection
  let stPres := updatePresenceSnapshots stStall
    #[{ mac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0x11, 0x22, 0x33], ip := 0xC0A84D14, hostname := "umbrel", active := true }]
    #[{ apName := "bpi-r4-living", ssid := "SiloHome", band := "6GHz",
        mac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0x11, 0x22, 0x33], ip := 0xC0A84D14,
        hostname := "umbrel", rssiDbm := (0xFFFFFFD0 : UInt32).toInt32, txRateMbps := 2402, connectedSec := 3600 }] -- -48 dBm
  let teleJson := formatTelemetryJson stPres 1767225600
  let presJson := formatLanPresenceJson stPres 1767225600
  let secret := "silo-test-ingest-secret-key".toUTF8
  let env := signIngestPayload secret stPres.collectorId "/ingest/uptime" "0123456789abcdef0123456789abcdef" 1767225600 teleJson
  let envTamperedBody := { env with body := env.body ++ " " }
  let envTamperedTs := { env with timestampSec := env.timestampSec + 1 }
  let ingestOk :=
    verifyIngestEnvelope secret env &&
    !verifyIngestEnvelope secret envTamperedBody &&
    !verifyIngestEnvelope secret envTamperedTs &&
    !verifyIngestEnvelope "wrong-secret".toUTF8 env &&
    teleJson.length > 100 && presJson.length > 80 &&
    checkAbiCompat coreAbiV2 manifest

  return hmacVecOk && rateOk && gateOk && smoothOk && classOk && ingestOk

end UptimeApp

end SiloApps
