import SiloX86.Hal
import SiloX86.IntelNic
import SiloX86.DnsProxy

/-! # SiloX86.WanProbe — Multi-Layer WAN Health, Idle-Gated Bandwidth Micro-Bursts & Client Hints

Implements non-interfering per-WAN monitoring with fixed-capacity state (8 ports, zero heap growth):
- Exact rolling **live RX/TX kbps** on every port (updated every 1 s from `IntelNic` byte deltas).
- **Rolling 16-probe ICMP window** for packet loss %, baseline min-RTT, and RTT inflation (bloat).
- **Active UDP/53 DNS A-query probe** (`53100+idx`) resolving `cp.cloudflare.com`,
  `connectivitycheck.gstatic.com`, and `speed.cloudflare.com`.
- **Active TCP + HTTP/1.1 `GET /generate_204` probe** (`53200+idx`) across 2 diverse targets
  requiring exact HTTP `204` (catches captive portals & TCP blackholes).
- **Idle-gated 128 KiB HTTP micro-burst** (`53300+idx`) measuring downstream throughput `bwDownKbps`
  while strictly skipping active WAN downloads whenever live load > `idleGateKbps`.
- **Passive inline TCP SYN distress detection** + **60 s authenticated client hints**. -/

namespace SiloX86

namespace WanProbe

def dnsProbePortBase  : UInt16 := 53100
def httpProbePortBase : UInt16 := 53200
def bwProbePortBase   : UInt16 := 53300

def defaultCfHttpIp   : UInt32 := 0x01010101 -- 1.1.1.1 (cp.cloudflare.com fallback)
def defaultGoogHttpIp : UInt32 := 0x8EFA502E -- 142.250.80.46 (connectivitycheck.gstatic.com fallback)
def defaultCfSpeedIp  : UInt32 := 0x681224D6 -- 104.18.36.214 (speed.cloudflare.com fallback)

/-! ## 1. Pure Policy & Byte Helpers -/

structure HealthPolicy where
  dnsPrimaryIp    : UInt32 := 0x01010101 -- 1.1.1.1
  dnsSecondaryIp  : UInt32 := 0x08080808 -- 8.8.8.8
  dnsUseWanIsp    : Bool   := false
  probeTarget2Ip  : UInt32 := 0x08080808 -- 8.8.8.8
  httpProbeIp     : UInt32 := 0          -- 0 = dual Cloudflare + Google
  bwProbeIp       : UInt32 := 0          -- 0 = speed.cloudflare.com
  minBwKbps       : UInt32 := 10000      -- 10 Mbps
  maxRttInflateMs : UInt32 := 150
  maxLossPct      : UInt32 := 5
  idleGateKbps    : UInt32 := 2000       -- 2 Mbps
  bwIntervalSec   : UInt32 := 60
  bwChunkKiB      : UInt32 := 128
  degradeFailover : Bool   := true
  deriving Inhabited

@[inline] private def rd16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 > b.size then 0
  else ((b.get! off).toUInt16 <<< 8) ||| (b.get! (off + 1)).toUInt16

@[inline] private def rd32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else ((b.get! off).toUInt32 <<< 24) ||| ((b.get! (off + 1)).toUInt32 <<< 16) |||
       ((b.get! (off + 2)).toUInt32 <<< 8) ||| (b.get! (off + 3)).toUInt32

private def push16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push (v &&& 0xFF).toUInt8

private def push32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

private def sliceBytes (b : @& ByteArray) (off len : Nat) : ByteArray := Id.run do
  let n := if off >= b.size then 0 else min len (b.size - off)
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (b.get! (off + i))
  return out

private def inetChecksum (b : @& ByteArray) (off len : Nat) : UInt16 := Id.run do
  let mut sum : UInt32 := 0
  let mut i := off
  let stop := min b.size (off + len)
  while i + 1 < stop do
    sum := sum + (((b.get! i).toUInt32 <<< 8) ||| (b.get! (i + 1)).toUInt32)
    i := i + 2
  if i < stop then
    sum := sum + ((b.get! i).toUInt32 <<< 8)
  while (sum >>> 16) != 0 do
    sum := (sum &&& (0xFFFF : UInt32)) + (sum >>> 16)
  return ((~~~sum) &&& (0xFFFF : UInt32)).toUInt16

private def tcpChecksum (srcIp dstIp : UInt32) (tcpSeg : @& ByteArray) : UInt16 := Id.run do
  let mut pseudo := ByteArray.emptyWithCapacity (12 + tcpSeg.size)
  pseudo := push32Be pseudo srcIp
  pseudo := push32Be pseudo dstIp
  pseudo := (pseudo.push 0).push 6
  pseudo := push16Be pseudo tcpSeg.size.toUInt16
  for i in [:tcpSeg.size] do
    pseudo := pseudo.push (tcpSeg.get! i)
  return inetChecksum pseudo 0 pseudo.size

private def buildTcpEth (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (seq ack : UInt32) (flags : UInt8)
    (payload : @& ByteArray) : ByteArray := Id.run do
  let mut tcp := ByteArray.emptyWithCapacity (20 + payload.size)
  tcp := push16Be tcp srcPort
  tcp := push16Be tcp dstPort
  tcp := push32Be tcp seq
  tcp := push32Be tcp ack
  tcp := (tcp.push 0x50).push flags
  tcp := push16Be tcp 65535
  tcp := push16Be tcp 0
  tcp := push16Be tcp 0
  for i in [:payload.size] do tcp := tcp.push (payload.get! i)
  let tCsum := tcpChecksum srcIp dstIp tcp
  let mut ipHdr := ByteArray.emptyWithCapacity 20
  ipHdr := (ipHdr.push 0x45).push 0x00
  ipHdr := push16Be ipHdr (20 + tcp.size).toUInt16
  ipHdr := push16Be ipHdr 0x6104
  ipHdr := push16Be ipHdr 0x4000
  ipHdr := (ipHdr.push 64).push 6
  ipHdr := push16Be ipHdr 0
  ipHdr := push32Be ipHdr srcIp
  ipHdr := push32Be ipHdr dstIp
  let iCsum := inetChecksum ipHdr 0 20
  let mut out := ByteArray.emptyWithCapacity (14 + 20 + tcp.size)
  for i in [:6] do out := out.push (if i < dstMac.size then dstMac.get! i else 0xFF)
  for i in [:6] do out := out.push (if i < srcMac.size then srcMac.get! i else 0x02)
  out := push16Be out 0x0800
  for i in [:10] do out := out.push (ipHdr.get! i)
  out := push16Be out iCsum
  for i in [12:20] do out := out.push (ipHdr.get! i)
  for i in [:16] do out := out.push (tcp.get! i)
  out := push16Be out tCsum
  for i in [18:tcp.size] do out := out.push (tcp.get! i)
  return out

/-- Pure HTTP/1.x status code parser: parses `"HTTP/1.x NNN"` -> `some NNN`. -/
def parseHttpStatusCode (pay : @& ByteArray) : Option UInt16 := Id.run do
  if pay.size < 12 then return none
  if pay.get! 0 != 0x48 || pay.get! 1 != 0x54 || pay.get! 2 != 0x54 ||
     pay.get! 3 != 0x50 || pay.get! 4 != 0x2F then -- "HTTP/"
    return none
  let mut i := 5
  while i < pay.size && pay.get! i != 0x20 do i := i + 1
  if i + 4 > pay.size then return none
  i := i + 1
  let d0 := pay.get! i
  let d1 := pay.get! (i + 1)
  let d2 := pay.get! (i + 2)
  if d0 < 0x30 || d0 > 0x39 || d1 < 0x30 || d1 > 0x39 || d2 < 0x30 || d2 > 0x39 then
    return none
  let code := (d0 - 0x30).toNat * 100 + (d1 - 0x30).toNat * 10 + (d2 - 0x30).toNat
  return some code.toUInt16

/-- Finds offset immediately after `"\r\n\r\n"` in an HTTP response buffer. -/
private def findHeaderEnd (pay : @& ByteArray) : Nat := Id.run do
  if pay.size < 4 then return 0
  for i in [:pay.size - 3] do
    if pay.get! i == 13 && pay.get! (i + 1) == 10 &&
       pay.get! (i + 2) == 13 && pay.get! (i + 3) == 10 then
      return i + 4
  return 0

/-! ## 2. Per-Port Live Bandwidth & Multi-Layer Probe State -/

structure PortProbeState where
  -- Live byte-rate sampling
  prevRxBytes        : UInt64 := 0
  prevTxBytes        : UInt64 := 0
  lastRateMs         : UInt64 := 0
  rxKbps             : UInt32 := 0
  txKbps             : UInt32 := 0
  -- Rolling 16-probe ICMP window
  icmpHist           : UInt16 := 0
  icmpSamples        : UInt8  := 0
  icmpLossPct        : UInt8  := 0
  minRttMs           : UInt32 := 0
  lastRttMs          : UInt32 := 0
  rttInflateMs       : UInt32 := 0
  -- Active UDP/53 DNS probe
  dnsTxId            : UInt16 := 0x5100
  dnsPhase           : UInt8  := 0
  dnsSentMs          : UInt64 := 0
  dnsPending         : Bool   := false
  dnsOk              : Bool   := false
  dnsRttMs           : UInt32 := 0
  dnsConsecFail      : UInt32 := 0
  lastDnsTxMs        : UInt64 := 0
  cfHttpIp           : UInt32 := defaultCfHttpIp
  googHttpIp         : UInt32 := defaultGoogHttpIp
  cfSpeedIp          : UInt32 := defaultCfSpeedIp
  -- Active TCP/HTTP GET /generate_204 probe
  httpPhase          : UInt8  := 0 -- 0=idle, 1=synSent, 2=waitResp
  httpTargetIdx      : UInt8  := 0
  httpRemoteIp       : UInt32 := 0
  httpSeq            : UInt32 := 0x72000001
  httpAck            : UInt32 := 0
  httpStartMs        : UInt64 := 0
  httpTtfbMs         : UInt32 := 0
  httpStatus         : UInt16 := 0
  httpTarget0Ok      : Bool   := false
  httpTarget1Ok      : Bool   := false
  httpOk             : Bool   := false
  httpConsecFail     : UInt32 := 0
  lastHttpTxMs       : UInt64 := 0
  -- Idle-gated 128 KiB HTTP BW micro-burst
  bwPhase            : UInt8  := 0 -- 0=idle, 1=synSent, 2=streaming
  bwRemoteIp         : UInt32 := 0
  bwSeq              : UInt32 := 0x73000001
  bwAck              : UInt32 := 0
  bwStartMs          : UInt64 := 0
  bwFirstByteMs      : UInt64 := 0
  bwHeaderSeen       : Bool   := false
  bwBytesRx          : UInt32 := 0
  bwTargetBytes      : UInt32 := 131072
  bwDownKbps         : UInt32 := 0
  bwLastMs           : UInt64 := 0
  bwSamples          : UInt32 := 0
  bwSkippedBusy      : Bool   := false
  bwForceRequested   : Bool   := false
  lastBwTryMs        : UInt64 := 0
  -- Passive inline TCP SYN distress
  synWindowMs        : UInt64 := 0
  outSyns            : UInt32 := 0
  inSynAcks          : UInt32 := 0
  fastProbeRequested : Bool   := false
  -- Authenticated client hint (60 s TTL)
  hintState          : UInt8  := 0 -- 0=none, 1=degraded, 2=down
  hintExpMs          : UInt64 := 0
  hintReason         : String := ""
  deriving Inhabited

initialize probesRef : IO.Ref (Array PortProbeState) ←
  IO.mkRef (Array.replicate IntelNic.maxPorts {})

def getPortProbe (portIdx : Nat) : BaseIO PortProbeState := do
  let arr ← probesRef.get
  if portIdx < arr.size then return arr[portIdx]! else return {}

def resetPortProbe (portIdx : Nat) : BaseIO Unit := do
  let arr ← probesRef.get
  if portIdx < arr.size then
    let old := arr[portIdx]!
    probesRef.set (arr.set! portIdx {
      prevRxBytes := old.prevRxBytes
      prevTxBytes := old.prevTxBytes
      lastRateMs  := old.lastRateMs
      rxKbps      := old.rxKbps
      txKbps      := old.txKbps })

def requestBwProbe (portIdx : Nat) : BaseIO Unit := do
  let arr ← probesRef.get
  if portIdx < arr.size then
    let p := arr[portIdx]!
    probesRef.set (arr.set! portIdx { p with bwForceRequested := true })

def setClientHint (portIdx : Nat) (state : UInt8) (reason : String) (nowMs : UInt64) : BaseIO Unit := do
  let arr ← probesRef.get
  if portIdx < arr.size then
    let p := arr[portIdx]!
    let exp := if state == 0 then 0 else nowMs + 60000
    probesRef.set (arr.set! portIdx { p with
      hintState := state
      hintExpMs := exp
      hintReason := if state == 0 then "" else reason
      fastProbeRequested := state != 0 })

def noteLanSyn (wanPort : Nat) (nowMs : UInt64) : BaseIO Unit := do
  let arr ← probesRef.get
  if wanPort < arr.size then
    let p := arr[wanPort]!
    let resetWin := p.synWindowMs == 0 || nowMs >= p.synWindowMs + 5000
    let outS := if resetWin then 1 else p.outSyns + 1
    let inSA := if resetWin then 0 else p.inSynAcks
    let winMs := if resetWin then nowMs else p.synWindowMs
    let trigger := outS >= 6 && inSA == 0
    probesRef.set (arr.set! wanPort { p with
      synWindowMs := winMs
      outSyns := outS
      inSynAcks := inSA
      fastProbeRequested := p.fastProbeRequested || trigger })

def noteWanSynAck (wanPort : Nat) : BaseIO Unit := do
  let arr ← probesRef.get
  if wanPort < arr.size then
    let p := arr[wanPort]!
    probesRef.set (arr.set! wanPort { p with inSynAcks := p.inSynAcks + 1 })

def noteFastProbe (wanPort : Nat) : BaseIO Unit := do
  let arr ← probesRef.get
  if wanPort < arr.size then
    let p := arr[wanPort]!
    probesRef.set (arr.set! wanPort { p with fastProbeRequested := true })

/-! ## 3. Pure Health, Loss, Idle-Gate & Throughput Evaluators -/

/-- Updates the rolling 16-probe ICMP loss % and baseline min-RTT / inflation. -/
def recordIcmpOutcomePure (p : PortProbeState) (ok : Bool) (rttMs : UInt32) : PortProbeState := Id.run do
  let hist := (p.icmpHist <<< 1) ||| (if ok then 1 else 0)
  let samples := if p.icmpSamples < 16 then p.icmpSamples + 1 else 16
  let mut missed : Nat := 0
  for i in [:samples.toNat] do
    if ((hist >>> i.toUInt16) &&& 1) == 0 then
      missed := missed + 1
  let lossPct := if samples == 0 then 0 else (missed * 100) / samples.toNat
  let minR :=
    if !ok then p.minRttMs
    else
      let r := if rttMs == 0 then 1 else rttMs
      if p.minRttMs == 0 || r < p.minRttMs then r else p.minRttMs
  let lastR := if ok then rttMs else p.lastRttMs
  let infl := if ok && lastR > minR then lastR - minR else if ok then 0 else p.rttInflateMs
  return { p with
    icmpHist := hist
    icmpSamples := samples
    icmpLossPct := lossPct.toUInt8
    minRttMs := minR
    lastRttMs := lastR
    rttInflateMs := infl }

def recordIcmpOutcome (portIdx : Nat) (ok : Bool) (rttMs : UInt32) : BaseIO Unit := do
  let arr ← probesRef.get
  if portIdx < arr.size then
    probesRef.set (arr.set! portIdx (recordIcmpOutcomePure arr[portIdx]! ok rttMs))

/-- Returns `true` when active bandwidth download must be skipped to avoid interfering with live runs. -/
@[inline] def shouldSkipActiveBw (isActiveWan : Bool) (rxKbps txKbps idleGateKbps : UInt32)
    (forced : Bool) : Bool :=
  !forced && isActiveWan && (rxKbps + txKbps) > idleGateKbps

/-- Computes downstream throughput in kbps from `(bodyBytes, elapsedMs)`. -/
@[inline] def computeBwKbps (bodyBytes : UInt32) (elapsedMs : UInt64) : UInt32 :=
  let denom : UInt64 := if elapsedMs == 0 then 1 else elapsedMs
  ((bodyBytes.toUInt64 * 8) / denom).toUInt32

/-- Pure 4-tier degradation check (`(isDegraded, reason)`). -/
def evaluateWanDegrade (p : @& PortProbeState) (pol : @& HealthPolicy)
    (isQemu : Bool) (nowMs : UInt64) : (Bool × String) :=
  let hintActive := p.hintState != 0 && p.hintExpMs > nowMs
  if hintActive then
    (true, if p.hintReason.isEmpty then "client_hint" else p.hintReason)
  else if !pol.degradeFailover || isQemu then
    (false, "ok")
  else if p.icmpSamples >= 4 && p.icmpLossPct.toUInt32 > pol.maxLossPct then
    (true, "loss")
  else if p.minRttMs > 0 && p.rttInflateMs > pol.maxRttInflateMs then
    (true, "rtt_bloat")
  else if p.dnsConsecFail >= 2 then
    (true, "dns_fail")
  else if p.httpConsecFail >= 2 then
    (true, "http_fail")
  else if p.bwSamples > 0 && pol.minBwKbps > 0 && p.bwDownKbps < pol.minBwKbps then
    (true, "bw_low")
  else
    (false, "ok")

def hintName (h : UInt8) (expMs nowMs : UInt64) : String :=
  if h == 0 || expMs <= nowMs then "none"
  else if h == 1 then "degraded"
  else "down"

/-! ## 4. Active Probe Senders & Inbound Frame Handler -/

private def sendHttp204Syn (portIdx : Nat) (myMac gwMac : @& ByteArray) (wanIp : UInt32)
    (p : PortProbeState) (nowMs : UInt64) : BaseIO PortProbeState := do
  let remoteIp :=
    if p.httpTargetIdx == 0 then p.cfHttpIp else p.googHttpIp
  let srcP : UInt16 := httpProbePortBase + portIdx.toUInt16
  let seq := p.httpSeq + 0x100
  let syn := buildTcpEth myMac gwMac wanIp remoteIp srcP 80 seq 0 0x02 ByteArray.empty
  let _ ← IntelNic.txFrame portIdx syn
  return { p with
    httpPhase := 1
    httpRemoteIp := remoteIp
    httpSeq := seq + 1
    httpAck := 0
    httpStartMs := nowMs
    lastHttpTxMs := nowMs }

private def sendBwSyn (portIdx : Nat) (myMac gwMac : @& ByteArray) (wanIp : UInt32)
    (p : PortProbeState) (pol : @& HealthPolicy) (nowMs : UInt64) : BaseIO PortProbeState := do
  let remoteIp := if pol.bwProbeIp != 0 then pol.bwProbeIp else p.cfSpeedIp
  let chunk := (if pol.bwChunkKiB == 0 then 128 else min pol.bwChunkKiB 512) * 1024
  let srcP : UInt16 := bwProbePortBase + portIdx.toUInt16
  let seq := p.bwSeq + 0x100
  let syn := buildTcpEth myMac gwMac wanIp remoteIp srcP 80 seq 0 0x02 ByteArray.empty
  let _ ← IntelNic.txFrame portIdx syn
  return { p with
    bwPhase := 1
    bwRemoteIp := remoteIp
    bwSeq := seq + 1
    bwAck := 0
    bwStartMs := nowMs
    bwFirstByteMs := 0
    bwHeaderSeen := false
    bwBytesRx := 0
    bwTargetBytes := chunk
    bwSkippedBusy := false
    bwForceRequested := false
    lastBwTryMs := nowMs }

private def sendDnsProbe (portIdx : Nat) (myMac gwMac : @& ByteArray) (wanIp dnsIp : UInt32)
    (p : PortProbeState) (nowMs : UInt64) : BaseIO PortProbeState := do
  let labels : Array String :=
    if p.dnsPhase == 0 then #["cp", "cloudflare", "com"]
    else if p.dnsPhase == 1 then #["connectivitycheck", "gstatic", "com"]
    else #["speed", "cloudflare", "com"]
  let txId := p.dnsTxId + 1
  let query := DnsProxy.buildDnsQueryA txId labels
  let srcP : UInt16 := dnsProbePortBase + portIdx.toUInt16
  let pkt := DnsProxy.buildUdpEthFrame myMac gwMac wanIp dnsIp srcP 53 query
  let _ ← IntelNic.txFrame portIdx pkt
  return { p with
    dnsTxId := txId
    dnsSentMs := nowMs
    dnsPending := true
    lastDnsTxMs := nowMs }

private def finishBwBurst (portIdx : Nat) (myMac gwMac : @& ByteArray) (wanIp : UInt32)
    (p : PortProbeState) (nowMs : UInt64) (sendRst : Bool) : BaseIO PortProbeState := do
  if sendRst then
    let srcP : UInt16 := bwProbePortBase + portIdx.toUInt16
    let rst := buildTcpEth myMac gwMac wanIp p.bwRemoteIp srcP 80 p.bwSeq p.bwAck 0x14 ByteArray.empty
    let _ ← IntelNic.txFrame portIdx rst
  let elapsed :=
    if p.bwFirstByteMs > 0 && nowMs >= p.bwFirstByteMs then nowMs - p.bwFirstByteMs
    else if nowMs >= p.bwStartMs then nowMs - p.bwStartMs
    else 1
  let okSample := p.bwBytesRx >= 1024
  let kbps := if okSample then computeBwKbps p.bwBytesRx elapsed else p.bwDownKbps
  return { p with
    bwPhase := 0
    bwDownKbps := kbps
    bwLastMs := if okSample then nowMs else p.bwLastMs
    bwSamples := if okSample then p.bwSamples + 1 else p.bwSamples }

/-- Handles WAN probe replies (UDP `53100+idx`, TCP `53200+idx`, TCP `53300+idx`).
    Passively notes inbound TCP SYN-ACKs without consuming normal NAT traffic. -/
def handleWanProbeFrame (portIdx : Nat) (myMac : @& ByteArray) (wanIp : UInt32)
    (gwMac : @& ByteArray) (frame : @& ByteArray) (nowMs : UInt64) : BaseIO Bool := do
  if portIdx >= IntelNic.maxPorts || frame.size < 14 + 20 + 8 then return false
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.size < 14 + ihl + 8 then return false
  let proto := frame.get! 23
  let l4Off := 14 + ihl
  let srcP := rd16Be frame l4Off
  let dstP := rd16Be frame (l4Off + 2)

  -- 1. Active DNS probe reply (UDP 53 -> 53100+portIdx)
  if proto == 17 && srcP == 53 && dstP == dnsProbePortBase + portIdx.toUInt16 then
    let arr ← probesRef.get
    let p := arr[portIdx]!
    if p.dnsPending then
      let ipTotal := (rd16Be frame 16).toNat
      let ipEnd := min frame.size (14 + ipTotal)
      let dnsOff := l4Off + 8
      if ipEnd > dnsOff + 12 then
        let dns := sliceBytes frame dnsOff (ipEnd - dnsOff)
        match DnsProxy.parseDnsReplyFirstA dns p.dnsTxId with
        | some (ip, _) =>
          let rtt := if nowMs >= p.dnsSentMs then (nowMs - p.dnsSentMs).toUInt32 else 0
          let p1 := { p with
            dnsPending := false
            dnsOk := true
            dnsRttMs := rtt
            dnsConsecFail := 0
            cfHttpIp := if p.dnsPhase == 0 && ip != 0 then ip else p.cfHttpIp
            googHttpIp := if p.dnsPhase == 1 && ip != 0 then ip else p.googHttpIp
            cfSpeedIp := if p.dnsPhase == 2 && ip != 0 then ip else p.cfSpeedIp
            dnsPhase := if p.dnsPhase >= 2 then 0 else p.dnsPhase + 1 }
          probesRef.set (arr.set! portIdx p1)
        | none => pure ()
    return true

  if proto != 6 || frame.size < l4Off + 20 then return false
  let flags := frame.get! (l4Off + 13)

  -- Passive TCP SYN-ACK observation for normal client NAT flows
  if dstP >= 40000 && dstP < 48192 && (flags &&& 0x12) == 0x12 then
    let arr ← probesRef.get
    let p := arr[portIdx]!
    probesRef.set (arr.set! portIdx { p with inSynAcks := p.inSynAcks + 1 })
    return false

  let ipTotal := (rd16Be frame 16).toNat
  let ipEnd := min frame.size (14 + ipTotal)
  let tcpHdrLen := ((frame.get! (l4Off + 12) >>> 4) &&& 0x0F).toNat * 4
  let payOff := l4Off + tcpHdrLen
  let payLen := if ipEnd > payOff then ipEnd - payOff else 0
  let rSeq := rd32Be frame (l4Off + 4)

  -- 2. Active HTTP 204 probe (TCP 80 -> 53200+portIdx)
  if dstP == httpProbePortBase + portIdx.toUInt16 then
    let arr ← probesRef.get
    let mut p := arr[portIdx]!
    let localP := httpProbePortBase + portIdx.toUInt16
    if (flags &&& 0x04) != 0 then
      p := { p with httpPhase := 0, httpConsecFail := p.httpConsecFail + 1 }
      probesRef.set (arr.set! portIdx p)
      return true
    if p.httpPhase == 1 && (flags &&& 0x12) == 0x12 then
      let ack := rSeq + 1
      let host := if p.httpTargetIdx == 0 then "cp.cloudflare.com" else "connectivitycheck.gstatic.com"
      let req := ("GET /generate_204 HTTP/1.1\r\nHost: " ++ host ++ "\r\nConnection: close\r\n\r\n").toUTF8
      let pkt := buildTcpEth myMac gwMac wanIp p.httpRemoteIp localP 80 p.httpSeq ack 0x18 req
      let _ ← IntelNic.txFrame portIdx pkt
      p := { p with httpPhase := 2, httpSeq := p.httpSeq + req.size.toUInt32, httpAck := ack }
      probesRef.set (arr.set! portIdx p)
      return true
    if p.httpPhase == 2 && payLen > 0 then
      let pay := sliceBytes frame payOff payLen
      let ack := rSeq + payLen.toUInt32
      let rst := buildTcpEth myMac gwMac wanIp p.httpRemoteIp localP 80 p.httpSeq ack 0x14 ByteArray.empty
      let _ ← IntelNic.txFrame portIdx rst
      let ttfb := if nowMs >= p.httpStartMs then (nowMs - p.httpStartMs).toUInt32 else 0
      let stCode := (parseHttpStatusCode pay).getD 0
      let targetOk := stCode == 204
      let t0 := if p.httpTargetIdx == 0 then targetOk else p.httpTarget0Ok
      let t1 := if p.httpTargetIdx == 1 then targetOk else p.httpTarget1Ok
      let anyOk := t0 || t1
      p := { p with
        httpPhase := 0
        httpAck := ack
        httpTtfbMs := ttfb
        httpStatus := stCode
        httpTarget0Ok := t0
        httpTarget1Ok := t1
        httpOk := anyOk
        httpConsecFail := if targetOk then 0 else if !anyOk then p.httpConsecFail + 1 else p.httpConsecFail
        httpTargetIdx := if p.httpTargetIdx == 0 then 1 else 0 }
      probesRef.set (arr.set! portIdx p)
      return true
    return true

  -- 3. Active idle-gated 128 KiB BW micro-burst (TCP 80 -> 53300+portIdx)
  if dstP == bwProbePortBase + portIdx.toUInt16 then
    let arr ← probesRef.get
    let mut p := arr[portIdx]!
    let localP := bwProbePortBase + portIdx.toUInt16
    if (flags &&& 0x04) != 0 then
      p := { p with bwPhase := 0 }
      probesRef.set (arr.set! portIdx p)
      return true
    if p.bwPhase == 1 && (flags &&& 0x12) == 0x12 then
      let ack := rSeq + 1
      let req := ("GET /__down?bytes=" ++ Nat.repr p.bwTargetBytes.toNat ++
        " HTTP/1.1\r\nHost: speed.cloudflare.com\r\nConnection: close\r\n\r\n").toUTF8
      let pkt := buildTcpEth myMac gwMac wanIp p.bwRemoteIp localP 80 p.bwSeq ack 0x18 req
      let _ ← IntelNic.txFrame portIdx pkt
      p := { p with bwPhase := 2, bwSeq := p.bwSeq + req.size.toUInt32, bwAck := ack }
      probesRef.set (arr.set! portIdx p)
      return true
    if p.bwPhase == 2 then
      if payLen > 0 then
        let newAck := rSeq + payLen.toUInt32
        let mut addBytes := payLen
        let mut hdrSeen := p.bwHeaderSeen
        let mut fbMs := p.bwFirstByteMs
        if !hdrSeen then
          let pay := sliceBytes frame payOff payLen
          let hdrEnd := findHeaderEnd pay
          if hdrEnd > 0 then
            hdrSeen := true
            addBytes := payLen - hdrEnd
            fbMs := nowMs
          else
            addBytes := 0
        let totalRx := p.bwBytesRx + addBytes.toUInt32
        p := { p with bwAck := newAck, bwHeaderSeen := hdrSeen, bwFirstByteMs := fbMs, bwBytesRx := totalRx }
        let fin := (flags &&& 0x01) != 0
        if totalRx >= p.bwTargetBytes || fin then
          p ← finishBwBurst portIdx myMac gwMac wanIp p nowMs (!fin)
        else
          let ackPkt := buildTcpEth myMac gwMac wanIp p.bwRemoteIp localP 80 p.bwSeq newAck 0x10 ByteArray.empty
          let _ ← IntelNic.txFrame portIdx ackPkt
        probesRef.set (arr.set! portIdx p)
      else if (flags &&& 0x01) != 0 then
        p ← finishBwBurst portIdx myMac gwMac wanIp p nowMs false
        probesRef.set (arr.set! portIdx p)
    return true

  return false

/-- Periodic 1 s port byte-rate sampler + active DNS/HTTP/BW probe scheduler. -/
def tickRatesAndProbes (activeWan? : Option Nat) (wanReady : Nat → Bool)
    (wanParams : Nat → (UInt32 × ByteArray × ByteArray × UInt32))
    (isQemu : Bool) (pol : @& HealthPolicy) (nowMs : UInt64) : BaseIO Unit := do
  let ps ← IntelNic.getPorts
  let mut arr ← probesRef.get
  for i in [:min ps.size IntelNic.maxPorts] do
    let nic := ps[i]!
    let mut p := arr[i]!
    -- 1. Update live RX/TX kbps every >= 1 s on every port
    if p.lastRateMs == 0 then
      p := { p with prevRxBytes := nic.rxBytes, prevTxBytes := nic.txBytes, lastRateMs := nowMs }
    else if nowMs >= p.lastRateMs + 1000 then
      let dt := nowMs - p.lastRateMs
      let dRx := if nic.rxBytes >= p.prevRxBytes then nic.rxBytes - p.prevRxBytes else 0
      let dTx := if nic.txBytes >= p.prevTxBytes then nic.txBytes - p.prevTxBytes else 0
      p := { p with
        prevRxBytes := nic.rxBytes
        prevTxBytes := nic.txBytes
        lastRateMs := nowMs
        rxKbps := ((dRx * 8) / dt).toUInt32
        txKbps := ((dTx * 8) / dt).toUInt32 }

    -- Expire old client hint
    if p.hintState != 0 && nowMs >= p.hintExpMs then
      p := { p with hintState := 0, hintExpMs := 0, hintReason := "" }

    -- Skip active external L7 probes on isolated QEMU unless forced
    if wanReady i && (!isQemu || p.bwForceRequested) then
      let (wanIp, myMac, gwMac, ispDns) := wanParams i
      let isAct := match activeWan? with | some a => a == i | none => false
      let dnsUp := if pol.dnsUseWanIsp && ispDns != 0 then ispDns else pol.dnsPrimaryIp

      -- 2. DNS probe timeout + schedule (every 6 s or fastProbe)
      if p.dnsPending && nowMs >= p.dnsSentMs + 2500 then
        p := { p with dnsPending := false, dnsOk := false, dnsConsecFail := p.dnsConsecFail + 1 }
      if !p.dnsPending && (p.fastProbeRequested || p.lastDnsTxMs == 0 || nowMs >= p.lastDnsTxMs + 6000) then
        if dnsUp != 0 && gwMac.size >= 6 then
          p ← sendDnsProbe i myMac gwMac wanIp dnsUp p nowMs

      -- 3. HTTP 204 probe timeout + schedule (every 9 s or fastProbe)
      if p.httpPhase != 0 && nowMs >= p.httpStartMs + 3000 then
        let t0 := if p.httpTargetIdx == 0 then false else p.httpTarget0Ok
        let t1 := if p.httpTargetIdx == 1 then false else p.httpTarget1Ok
        p := { p with
          httpPhase := 0
          httpTarget0Ok := t0
          httpTarget1Ok := t1
          httpOk := t0 || t1
          httpConsecFail := p.httpConsecFail + 1
          httpTargetIdx := if p.httpTargetIdx == 0 then 1 else 0 }
      if p.httpPhase == 0 && (p.fastProbeRequested || p.lastHttpTxMs == 0 || nowMs >= p.lastHttpTxMs + 9000) then
        if gwMac.size >= 6 then
          p ← sendHttp204Syn i myMac gwMac wanIp p nowMs
          p := { p with fastProbeRequested := false }

      -- 4. Idle-gated 128 KiB HTTP BW micro-burst (every bwIntervalSec or forced)
      if p.bwPhase != 0 && nowMs >= p.bwStartMs + 5000 then
        p ← finishBwBurst i myMac gwMac wanIp p nowMs true
      let bwIntMs := (if pol.bwIntervalSec < 15 then 15 else pol.bwIntervalSec).toUInt64 * 1000
      let bwDue := p.bwForceRequested || p.lastBwTryMs == 0 || nowMs >= p.lastBwTryMs + bwIntMs
      if p.bwPhase == 0 && bwDue && gwMac.size >= 6 then
        if shouldSkipActiveBw isAct p.rxKbps p.txKbps pol.idleGateKbps p.bwForceRequested then
          p := { p with bwSkippedBusy := true, lastBwTryMs := nowMs }
        else
          p ← sendBwSyn i myMac gwMac wanIp p pol nowMs

    arr := arr.set! i p
  probesRef.set arr

/-! ## 5. Deterministic Self-Test -/

def selfTestWanProbe : BaseIO Bool := do
  -- 1. HTTP 204 vs 302 captive portal parser
  let ok204 := parseHttpStatusCode "HTTP/1.1 204 No Content\r\n\r\n".toUTF8 == some 204
  let ok302 := parseHttpStatusCode "HTTP/1.1 302 Found\r\nLocation: http://portal\r\n\r\n".toUTF8 == some 302
  let badHttp := (parseHttpStatusCode "GARBAGE".toUTF8).isNone

  -- 2. Rolling 16-probe loss % & RTT inflation
  let mut p0 : PortProbeState := {}
  p0 := recordIcmpOutcomePure p0 true 10
  p0 := recordIcmpOutcomePure p0 true 12
  p0 := recordIcmpOutcomePure p0 true 200
  p0 := recordIcmpOutcomePure p0 false 0
  let statsOk := p0.icmpSamples == 4 && p0.icmpLossPct == 25 && p0.minRttMs == 10 && p0.rttInflateMs == 190

  -- 3. Idle gate suppression
  let skipBusy := shouldSkipActiveBw true 3000 500 2000 false
  let allowIdle := !shouldSkipActiveBw true 500 200 2000 false
  let allowStandby := !shouldSkipActiveBw false 9000 9000 2000 false
  let allowForced := !shouldSkipActiveBw true 9000 9000 2000 true
  let gateOk := skipBusy && allowIdle && allowStandby && allowForced

  -- 4. Degradation evaluator + BW calculation
  let pol : HealthPolicy := {}
  let degLoss := evaluateWanDegrade p0 pol false 1000
  let pBloat := { ({} : PortProbeState) with minRttMs := 10, rttInflateMs := 180 }
  let degBloat := evaluateWanDegrade pBloat pol false 1000
  let pLowBw := { ({} : PortProbeState) with bwSamples := 1, bwDownKbps := 5000 }
  let degBw := evaluateWanDegrade pLowBw pol false 1000
  let pHttpFail := { ({} : PortProbeState) with httpConsecFail := 2 }
  let degHttp := evaluateWanDegrade pHttpFail pol false 1000
  let qemuExempt := !(evaluateWanDegrade pLowBw pol true 1000).1
  let evalOk := degLoss.1 && degLoss.2 == "loss" &&
    degBloat.1 && degBloat.2 == "rtt_bloat" &&
    degBw.1 && degBw.2 == "bw_low" &&
    degHttp.1 && degHttp.2 == "http_fail" &&
    qemuExempt
  let bwOk := computeBwKbps 131072 100 == 10485

  let ok := ok204 && ok302 && badHttp && statsOk && gateOk && evalOk && bwOk
  Hal.serialPuts "X86 WanProbe      : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end WanProbe

end SiloX86
