import SiloNet.Packet

/-! # SiloNet.Crossbar — Pure Zero-Copy SPSC Packet Crossbar Specification & Helpers

Hardware-agnostic, pure Lean 4 specification for the cache-line-isolated SPSC
packet crossbar shared across ARM64 EL2 (`SiloEl2`), EL1 guest Apps
(`SiloMirage`), and x86_64 VT-x/EPT (`SiloX86`).

Strict TCB boundary:
- ZERO `BaseIO`, ZERO MMIO, ZERO `unsafe`, ZERO `partial`, ZERO `extern`.
- ZERO imports from `SiloEl2` or `SiloX86`.
- Crossbar classification (`classifyL2UdpDstPort`) inspects only fixed-offset
  Ethernet EtherType, IPv4 IHL, protocol byte, and UDP destination port —
  zero DNS/TCP/DHCP/NAT/TLS parsing. -/

namespace SiloNet

namespace Crossbar

/-! ## 1. Cache-Line-Isolated SPSC Ring ABI Constants -/

/-- Ring magic ASCII `"SXBR"` (`0x53584252`). -/
def ringMagic : UInt32 := 0x53584252

/-- Number of packet slots per ring (power of 2). -/
def ringSlots : Nat := 64
/-- Index mask `ringSlots - 1`. -/
def ringMask : Nat := 63

/-- Header page size (4 KiB page-aligned so slot data starts on a fresh page). -/
def ringHdrBytes : Nat := 4096
/-- Stride per slot in bytes (32 B metadata + up to 1536 B frame + pad). -/
def slotStride : Nat := 2048
/-- Slot metadata header size in bytes. -/
def slotHdrBytes : Nat := 32
/-- Maximum Ethernet frame length carried in a slot. -/
def maxFrameBytes : Nat := 1536

/-- Used span of a single ring: `4096 + 64 * 2048 = 0x21000` (135,168 B). -/
def ringTotalBytes : Nat := 0x21000
/-- Allocation stride per ring including guard pages (`0x24000`, 4 KiB-aligned). -/
def ringAllocStride : Nat := 0x24000
/-- Allocation size of an RX/TX ring pair for one VMID (`0x048000`). -/
def vmidRingPairBytes : Nat := 0x048000

/-- Architectural cache-line size (bytes) used to eliminate false sharing. -/
def cacheLineBytes : Nat := 64
/-- Stage-2 / EPT page size (bytes). -/
def pageBytes : Nat := 4096

/-! ### Header Cache-Line Split -/
/-- Producer write index (64-bit monotonic), cache line 0. -/
def offHead  : Nat := 0x00
/-- Consumer read index (64-bit monotonic), cache line 1. -/
def offTail  : Nat := 0x40
/-- Ring magic (`ringMagic`, `UInt32`), cache line 2. -/
def offMagic : Nat := 0x80
/-- Drop counter (`UInt32`), cache line 2. -/
def offDrops : Nat := 0x84
/-- Total packet counter (`UInt64`), cache line 2. -/
def offPkts  : Nat := 0x88
/-- Total byte counter (`UInt64`), cache line 2. -/
def offBytes : Nat := 0x90
/-- Control/shutdown state (`UInt64`: 0 = running, 1 = stop requested), cache line 2. -/
def offState : Nat := 0x98

/-! ### Per-VMID Disjoint Physical Ring Offsets (relative to `ringArenaBase`) -/
def vmidNat  : Nat := 2
def natRxOff : Nat := 0x000000
def natTxOff : Nat := 0x024000

def vmidDns  : Nat := 4
def dnsRxOff : Nat := 0x048000
def dnsTxOff : Nat := 0x06C000

def vmidMon  : Nat := 6
def monRxOff : Nat := 0x090000
def monTxOff : Nat := 0x0B4000

/-- Total size of the three VMID ring pairs (`NAT`, `DNS`, `MON`). -/
def ringArenaTotalBytes : Nat := 0x0D8000

/-! ### Slot Metadata Offsets (32 B) -/
/-- Physical/logical port ID (`UInt16`). -/
def slotOffPort  : Nat := 0
/-- Per-frame steering/metadata flags (`UInt16`). -/
def slotOffFlags : Nat := 2
/-- Frame byte length (`UInt32`). -/
def slotOffLen   : Nat := 4
/-- Monotonic sequence number (`UInt64`). -/
def slotOffSeq   : Nat := 8
/-- Hardware timestamp (`UInt64`, e.g. `CNTPCT_EL0` / TSC). -/
def slotOffTs    : Nat := 16
/-- Opaque per-WAN / flow tag (`UInt64`). -/
def slotOffTag   : Nat := 24
/-- Start of frame bytes inside the slot. -/
def slotOffData  : Nat := 32

/-! ### Slot Flags -/
/-- Frame is a fail-open LAN UDP/53 packet steered to NAT stub because DNS App is unhealthy. -/
def flagFailOpen     : UInt16 := 1
/-- Frame is a LAN UDP/53 packet intercepted for the DNS App. -/
def flagDnsIntercept : UInt16 := 2
/-- Frame carries an explicit WAN tag (e.g. `uptime_measure` per-WAN active probe). -/
def flagWanTagged    : UInt16 := 4

/-- Byte address of slot `idx` within a ring rooted at `base`. -/
def slotAddr (base : Nat) (idx : Nat) : Nat :=
  base + ringHdrBytes + (idx % ringSlots) * slotStride

/-! ## 2. Pure Bounded SPSC Ring Model -/

/-- Pure FIFO model of a single-producer, single-consumer bounded ring. -/
structure RingModel (α : Type) where
  cap  : Nat
  head : Nat := 0
  tail : Nat := 0
  buf  : List α := []
  deriving Repr, BEq

namespace RingModel

def empty (cap : Nat) : RingModel α :=
  { cap, head := 0, tail := 0, buf := [] }

def count (r : RingModel α) : Nat :=
  r.buf.length

def isEmpty (r : RingModel α) : Bool :=
  r.buf.isEmpty

def isFull (r : RingModel α) : Bool :=
  r.buf.length ≥ r.cap

def push (r : RingModel α) (x : α) : RingModel α :=
  if r.buf.length < r.cap then
    { r with head := r.head + 1, buf := r.buf ++ [x] }
  else
    r

def pop (r : RingModel α) : Option (α × RingModel α) :=
  match r.buf with
  | [] => none
  | x :: xs => some (x, { r with tail := r.tail + 1, buf := xs })

end RingModel

/-! ## 3. Capability Grants & Minimal Crossbar Classifier / Router -/

/-- Hypervisor port grant bound to a single guest VMID. -/
structure PortGrant where
  vmid : Nat
  allowRxPortMask : UInt32
  allowTxPortMask : UInt32
  interceptLanUdpPort : Option UInt16 := none
  allowWanTag : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Crossbar steering decision for an ingress frame. -/
inductive RouteDecision where
  | toHostNat (flags : UInt16)
  | toVmid (vmid : Nat) (flags : UInt16)
  | drop
  deriving Repr, BEq, DecidableEq

/-- Minimal fixed-offset classifier returning `(ethType, ipProto, udpDstPort)`
    for IPv4 Ethernet frames with strict bounds checks. For non-UDP IPv4 frames
    `udpDstPort` is `0`. Performs zero DNS/TCP/DHCP/NAT/TLS parsing. -/
def classifyL2UdpDstPort (frame : @& ByteArray) : Option (UInt16 × UInt8 × UInt16) :=
  if frame.size < 34 then none
  else
    let ethType := Packet.rd16Be frame 12
    if ethType != 0x0800 then none
    else
      let verIhl := Packet.byteAt frame 14
      if (verIhl >>> 4) != 4 then none
      else
        let ihlWords := (verIhl &&& 0x0F).toNat
        if ihlWords < 5 then none
        else
          let ihlBytes := ihlWords * 4
          if frame.size < 14 + ihlBytes then none
          else
            let proto := Packet.byteAt frame 23
            if proto == 17 then
              let udpOff := 14 + ihlBytes
              if frame.size < udpOff + 8 then none
              else
                let dstPort := Packet.rd16Be frame (udpOff + 2)
                some (ethType, proto, dstPort)
            else
              some (ethType, proto, 0)

/-- Checks whether `port` is included in a 32-bit port bitmask without wrap-around. -/
@[inline] def portInMask (mask : UInt32) (port : UInt16) : Bool :=
  port.toNat < 32 && ((mask &&& ((1 : UInt32) <<< port.toUInt32)) != 0)

/-- Crossbar RX steering policy (legacy guest-NAT variant):
    - LAN UDP/53 steers to `dnsVmid` with `flagDnsIntercept` when `dnsHealthy = true`.
    - LAN UDP/53 fails open to `natVmid` with `flagFailOpen` when `dnsHealthy = false`.
    - All other traffic steers to `natVmid` with flags `0`. -/
def routeFrame (lanPortMask : UInt32) (natVmid dnsVmid : Nat) (dnsHealthy : Bool)
    (inPort : UInt16) (frame : @& ByteArray) : RouteDecision :=
  if portInMask lanPortMask inPort then
    match classifyL2UdpDstPort frame with
    | some (0x0800, 17, 53) =>
      if dnsHealthy then .toVmid dnsVmid flagDnsIntercept
      else .toVmid natVmid flagFailOpen
    | _ => .toVmid natVmid 0
  else
    .toVmid natVmid 0

/-- Host-owned NAT44 crossbar RX steering policy (zero cross-core hop on fast path):
    - LAN UDP/53 steers to `dnsVmid` with `flagDnsIntercept` when `dnsHealthy = true`.
    - LAN UDP/53 fails open to Host Core 0's 40-line fallback DNS stub (`.toHostNat flagFailOpen`)
      when `dnsHealthy = false`.
    - All other traffic stays inline on Host Core 0 NAT44 (`.toHostNat 0`). -/
def hostRouteFrame (lanPortMask : UInt32) (dnsVmid : Nat) (dnsHealthy : Bool)
    (inPort : UInt16) (frame : @& ByteArray) : RouteDecision :=
  if portInMask lanPortMask inPort then
    match classifyL2UdpDstPort frame with
    | some (0x0800, 17, 53) =>
      if dnsHealthy then .toVmid dnsVmid flagDnsIntercept
      else .toHostNat flagFailOpen
    | _ => .toHostNat 0
  else
    .toHostNat 0

/-- Enforces a guest's TX port grant bitmask. -/
def canTx (grant : PortGrant) (outPort : UInt16) : Bool :=
  portInMask grant.allowTxPortMask outPort

/-! ## 4. Shared Pure Packet Helpers (Baseline & EL1 Guests) -/

/-- Folds a 32-bit ones'-complement accumulator down to a 16-bit negated checksum. -/
@[inline] private def foldOnesComp (s : UInt32) : UInt16 :=
  let s1 := (s &&& (0xFFFF : UInt32)) + (s >>> 16)
  let s2 := (s1 &&& (0xFFFF : UInt32)) + (s1 >>> 16)
  ((~~~s2) &&& (0xFFFF : UInt32)).toUInt16

/-- RFC 1624 incremental checksum update for a single 16-bit field change. -/
def rfc1624Update16 (oldCsum oldVal newVal : UInt16) : UInt16 :=
  let hcInv := ((~~~oldCsum) &&& (0xFFFF : UInt16)).toUInt32
  let mInv  := ((~~~oldVal) &&& (0xFFFF : UInt16)).toUInt32
  foldOnesComp (hcInv + mInv + newVal.toUInt32)

/-- RFC 1624 incremental checksum update for a 32-bit IPv4 field change. -/
def rfc1624Update32 (oldCsum : UInt16) (oldVal newVal : UInt32) : UInt16 :=
  let hcInv := ((~~~oldCsum) &&& (0xFFFF : UInt16)).toUInt32
  let oldHi := ((~~~(oldVal >>> 16)) &&& (0xFFFF : UInt32))
  let oldLo := ((~~~oldVal) &&& (0xFFFF : UInt32))
  let newHi := (newVal >>> 16) &&& (0xFFFF : UInt32)
  let newLo := newVal &&& (0xFFFF : UInt32)
  foldOnesComp (hcInv + oldHi + oldLo + newHi + newLo)

/-- RFC 768 UDP checksum over `udpSeg` with IPv4 pseudo-header. -/
def udpChecksum (srcIp dstIp : UInt32) (udpSeg : @& ByteArray) : UInt16 :=
  let pseudo : UInt32 :=
    ((srcIp >>> 16) &&& (0xFFFF : UInt32)) + (srcIp &&& (0xFFFF : UInt32)) +
    ((dstIp >>> 16) &&& (0xFFFF : UInt32)) + (dstIp &&& (0xFFFF : UInt32)) +
    (17 : UInt32) + udpSeg.size.toUInt32
  Packet.inetChecksum udpSeg 0 udpSeg.size pseudo

/-- Bounds-checked, panic-free byte update (in-place when `b` is uniquely owned). -/
@[inline] private def setByte (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else b

/-- Rewrites IPv4 source IP and UDP source port with incremental RFC 1624
    IPv4 header checksum update (and UDP checksum update when non-zero).
    Returns `frame` unchanged if it is not a valid bounded IPv4/UDP frame. -/
def natRewriteUdpFrame (frame : @& ByteArray) (wanIp : UInt32) (extPort : UInt16) : ByteArray :=
  if frame.size < 42 || Packet.rd16Be frame 12 != 0x0800 then frame
  else
    let verIhl := Packet.byteAt frame 14
    let ihlWords := (verIhl &&& 0x0F).toNat
    let ihlBytes := ihlWords * 4
    let udpOff := 14 + ihlBytes
    if (verIhl >>> 4) != 4 || ihlWords < 5 || Packet.byteAt frame 23 != 17 ||
       frame.size < udpOff + 8 then
      frame
    else
      let oldIp := Packet.rd32Be frame 26
      let oldIpCsum := Packet.rd16Be frame 24
      let newIpCsum := rfc1624Update32 oldIpCsum oldIp wanIp
      let oldPort := Packet.rd16Be frame udpOff
      let oldUdpCsum := Packet.rd16Be frame (udpOff + 6)
      let newUdpCsum :=
        if oldUdpCsum == 0 then 0
        else
          let afterIp := rfc1624Update32 oldUdpCsum oldIp wanIp
          let updated := rfc1624Update16 afterIp oldPort extPort
          -- RFC 768: 0x0000 means "no checksum"; represent computed zero as 0xFFFF.
          if updated == 0 then 0xFFFF else updated
      let out := frame
      let out := setByte out 24 (newIpCsum >>> 8).toUInt8
      let out := setByte out 25 (newIpCsum &&& 0xFF).toUInt8
      let out := setByte out 26 (wanIp >>> 24).toUInt8
      let out := setByte out 27 ((wanIp >>> 16) &&& 0xFF).toUInt8
      let out := setByte out 28 ((wanIp >>> 8) &&& 0xFF).toUInt8
      let out := setByte out 29 (wanIp &&& 0xFF).toUInt8
      let out := setByte out udpOff (extPort >>> 8).toUInt8
      let out := setByte out (udpOff + 1) (extPort &&& 0xFF).toUInt8
      let out := setByte out (udpOff + 6) (newUdpCsum >>> 8).toUInt8
      setByte out (udpOff + 7) (newUdpCsum &&& 0xFF).toUInt8

/-- Wraps a UDP payload into an Ethernet + IPv4 + UDP frame with valid checksums. -/
private def buildUdpEthFrame (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (payload : @& ByteArray) (ipId : UInt16 := 0x5342) : ByteArray := Id.run do
  let udpLen : UInt16 := (8 + payload.size).toUInt16
  let mut udp := ByteArray.emptyWithCapacity (8 + payload.size)
  udp := Packet.push16Be udp srcPort
  udp := Packet.push16Be udp dstPort
  udp := Packet.push16Be udp udpLen
  udp := Packet.push16Be udp 0
  for i in [:payload.size] do udp := udp.push (Packet.byteAt payload i)
  let rawCsum := udpChecksum srcIp dstIp udp
  let csum : UInt16 := if rawCsum == 0 then 0xFFFF else rawCsum
  let udpFixed := setByte (setByte udp 6 (csum >>> 8).toUInt8) 7 (csum &&& 0xFF).toUInt8
  return Packet.buildIpv4EthFrame srcMac dstMac srcIp dstIp 17 udpFixed ipId

private def testLanSrcMac : ByteArray := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01]
private def testLanDstMac : ByteArray := ByteArray.mk #[0x02, 0x53, 0x49, 0x4C, 0x4F, 0x01]
private def testLanSrcIp  : UInt32 := 0xC0A84D0A -- 192.168.77.10
private def testLanGwIp   : UInt32 := 0xC0A84D01 -- 192.168.77.1
private def testExtDstIp  : UInt32 := 0x01010101 -- 1.1.1.1

/-- Builds a deterministic 58-byte LAN Ethernet/IPv4/UDP test frame carrying `seq`. -/
def buildLanUdpFrame (seq : UInt32) (dstPort : UInt16) : ByteArray := Id.run do
  let mut payload := ByteArray.emptyWithCapacity 16
  payload := Packet.push32Be payload seq
  payload := Packet.push32Be payload 0x53494C4F -- "SILO"
  payload := Packet.push32Be payload (seq ^^^ 0xA5A5A5A5)
  payload := Packet.push32Be payload 0
  let srcPort : UInt16 := (10000 + (seq &&& 0x7FFF)).toUInt16
  return buildUdpEthFrame testLanSrcMac testLanDstMac testLanSrcIp testExtDstIp
    srcPort dstPort payload (seq &&& 0xFFFF).toUInt16

/-- Encodes a dotted domain name into DNS wire-format labels terminated by `0x00`. -/
private def encodeDnsName (qname : String) : ByteArray := Id.run do
  let raw := qname.toUTF8
  let mut out := ByteArray.emptyWithCapacity (raw.size + 2)
  let mut start : Nat := 0
  let mut i : Nat := 0
  while i <= raw.size do
    let isSep := if i == raw.size then true else Packet.byteAt raw i == 0x2E
    if isSep then
      let labelLen := i - start
      if labelLen > 0 && labelLen <= 63 then
        out := out.push labelLen.toUInt8
        for j in [:labelLen] do
          out := out.push (Packet.byteAt raw (start + j))
      start := i + 1
    i := i + 1
  out := out.push 0
  return out

/-- Builds a deterministic LAN Ethernet/IPv4/UDP DNS A-query frame for `qname`. -/
def buildDnsAQueryFrame (txId : UInt16) (qname : String) : ByteArray := Id.run do
  let nameWire := encodeDnsName qname
  let mut dns := ByteArray.emptyWithCapacity (12 + nameWire.size + 4)
  dns := Packet.push16Be dns txId
  dns := Packet.push16Be dns 0x0100 -- standard query, RD=1
  dns := Packet.push16Be dns 1      -- QDCOUNT = 1
  dns := Packet.push16Be dns 0      -- ANCOUNT = 0
  dns := Packet.push16Be dns 0      -- NSCOUNT = 0
  dns := Packet.push16Be dns 0      -- ARCOUNT = 0
  for i in [:nameWire.size] do dns := dns.push (Packet.byteAt nameWire i)
  dns := Packet.push16Be dns 1      -- QTYPE = A
  dns := Packet.push16Be dns 1      -- QCLASS = IN
  return buildUdpEthFrame testLanSrcMac testLanDstMac testLanSrcIp testLanGwIp
    53000 53 dns txId

/-- Walks an uncompressed DNS QNAME with bounded fuel, returning the offset just past `0x00`. -/
private def walkQnameEnd (frame : @& ByteArray) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if pos ≥ frame.size then none
    else
      let labelLen := (Packet.byteAt frame pos).toNat
      if labelLen == 0 then
        some (pos + 1)
      else if labelLen ≥ 64 || pos + 1 + labelLen > frame.size then
        none
      else
        walkQnameEnd frame (pos + 1 + labelLen) fuel

/-- Constructs a valid DNS A-record reply frame answering `reqFrame` with `answerIp`.
    Swaps Ethernet MACs, IPv4 addresses, and UDP ports and recomputes checksums. -/
def buildDnsAReplyFrame (reqFrame : @& ByteArray) (answerIp : UInt32) : Option ByteArray :=
  match classifyL2UdpDstPort reqFrame with
  | some (0x0800, 17, _) =>
    let ihlBytes := ((Packet.byteAt reqFrame 14 &&& 0x0F).toNat) * 4
    let udpOff := 14 + ihlBytes
    let dnsOff := udpOff + 8
    let qOff := dnsOff + 12
    if reqFrame.size < qOff + 5 then none
    else
      match walkQnameEnd reqFrame qOff 128 with
      | none => none
      | some afterName =>
        let qEnd := afterName + 4
        if qEnd > reqFrame.size then none
        else Id.run do
          let txId := Packet.rd16Be reqFrame dnsOff
          let srcMac := Packet.sliceBytes reqFrame 6 6
          let dstMac := Packet.sliceBytes reqFrame 0 6
          let srcIp := Packet.rd32Be reqFrame 26
          let dstIp := Packet.rd32Be reqFrame 30
          let srcPort := Packet.rd16Be reqFrame udpOff
          let dstPort := Packet.rd16Be reqFrame (udpOff + 2)
          let qLen := qEnd - qOff
          let mut dns := ByteArray.emptyWithCapacity (12 + qLen + 16)
          dns := Packet.push16Be dns txId
          dns := Packet.push16Be dns 0x8180 -- QR=1, RD=1, RA=1, NOERROR
          dns := Packet.push16Be dns 1      -- QDCOUNT = 1
          dns := Packet.push16Be dns 1      -- ANCOUNT = 1
          dns := Packet.push16Be dns 0      -- NSCOUNT = 0
          dns := Packet.push16Be dns 0      -- ARCOUNT = 0
          for i in [:qLen] do dns := dns.push (Packet.byteAt reqFrame (qOff + i))
          -- Answer RR: pointer to QNAME at offset 12, type A, class IN, TTL 60s, IPv4 RDATA
          dns := Packet.push16Be dns 0xC00C
          dns := Packet.push16Be dns 1
          dns := Packet.push16Be dns 1
          dns := Packet.push32Be dns 60
          dns := Packet.push16Be dns 4
          dns := Packet.push32Be dns answerIp
          return some (buildUdpEthFrame dstMac srcMac dstIp srcIp dstPort srcPort dns txId)
  | _ => none

/-! ## 5. Pure Self-Test -/

def selfTest : Bool := Id.run do
  let lanMask : UInt32 := 0x00000002 -- port 1 = LAN
  let wanPort : UInt16 := 0
  let lanPort : UInt16 := 1
  let wanIp : UInt32 := 0xCB00710A -- 203.0.113.10
  let extPort : UInt16 := 41234

  -- 1. Ring geometry & cache-line separation sanity
  let geomOk :=
    ringHdrBytes + ringSlots * slotStride == ringTotalBytes &&
    offTail - offHead >= cacheLineBytes &&
    natTxOff == natRxOff + ringAllocStride &&
    dnsRxOff == natRxOff + vmidRingPairBytes &&
    monRxOff == dnsRxOff + vmidRingPairBytes

  -- 2. Pure RingModel FIFO & capacity
  let r0 : RingModel Nat := RingModel.empty 2
  let r1 := (r0.push 10).push 20
  let r2 := r1.push 30 -- dropped (full)
  let ringOk :=
    r0.isEmpty && r1.isFull && r2.count == 2 &&
    match r2.pop with
    | some (10, r3) =>
      match r3.pop with
      | some (20, r4) => r4.isEmpty && r4.pop.isNone
      | _ => false
    | _ => false

  -- 3. NAT rewrite & RFC 1624 checksum verification (IPv4 + UDP)
  let udpFrm := buildLanUdpFrame 7 8080
  let natFrm := natRewriteUdpFrame udpFrm wanIp extPort
  let natOk :=
    udpFrm.size == 58 &&
    natFrm.size == 58 &&
    Packet.rd32Be natFrm 26 == wanIp &&
    Packet.rd16Be natFrm 34 == extPort &&
    Packet.inetChecksum natFrm 14 20 == 0 &&
    udpChecksum wanIp (Packet.rd32Be natFrm 30) (Packet.sliceBytes natFrm 34 24) == 0

  -- 4. Classifier & steering (healthy DNS, fail-open DNS, non-DNS, WAN port)
  let dnsQ := buildDnsAQueryFrame 0x1234 "router.lan"
  let routeOk :=
    classifyL2UdpDstPort udpFrm == some (0x0800, 17, 8080) &&
    classifyL2UdpDstPort dnsQ == some (0x0800, 17, 53) &&
    classifyL2UdpDstPort (Packet.zeros 10) == none &&
    routeFrame lanMask vmidNat vmidDns true lanPort dnsQ == .toVmid vmidDns flagDnsIntercept &&
    routeFrame lanMask vmidNat vmidDns false lanPort dnsQ == .toVmid vmidNat flagFailOpen &&
    routeFrame lanMask vmidNat vmidDns true lanPort udpFrm == .toVmid vmidNat 0 &&
    routeFrame lanMask vmidNat vmidDns true wanPort dnsQ == .toVmid vmidNat 0 &&
    hostRouteFrame lanMask vmidDns true lanPort dnsQ == .toVmid vmidDns flagDnsIntercept &&
    hostRouteFrame lanMask vmidDns false lanPort dnsQ == .toHostNat flagFailOpen &&
    hostRouteFrame lanMask vmidDns true lanPort udpFrm == .toHostNat 0 &&
    hostRouteFrame lanMask vmidDns true wanPort dnsQ == .toHostNat 0

  -- 5. DNS A-reply builder & port grant enforcement
  let ansIp : UInt32 := 0x0A350001 -- 10.53.0.1
  let dnsRepOk := match buildDnsAReplyFrame dnsQ ansIp with
    | some rep =>
      let dnsOff := 42
      Packet.inetChecksum rep 14 20 == 0 &&
      Packet.rd16Be rep 34 == 53 &&
      Packet.rd16Be rep 36 == 53000 &&
      Packet.rd32Be rep 26 == testLanGwIp &&
      Packet.rd32Be rep 30 == testLanSrcIp &&
      Packet.rd16Be rep dnsOff == 0x1234 &&
      Packet.rd16Be rep (dnsOff + 2) == 0x8180 &&
      Packet.rd16Be rep (dnsOff + 6) == 1 &&
      Packet.rd32Be rep (rep.size - 4) == ansIp
    | none => false

  let grant : PortGrant := {
    vmid := vmidNat
    allowRxPortMask := 0x00000003
    allowTxPortMask := 0x00000001
  }
  let grantOk := canTx grant 0 && !canTx grant 1 && !canTx grant 32

  return geomOk && ringOk && natOk && routeOk && dnsRepOk && grantOk

end Crossbar

end SiloNet
