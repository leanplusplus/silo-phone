import Init.Data.MutByteSlice
import SiloX86.Hal
import SiloX86.Pci
import SiloX86.IntelNic
import SiloX86.Nat44
import SiloX86.DnsProxy
import SiloX86.WanProbe

/-! # SiloX86.Router — Pure-Lean 4 Multi-WAN Failover & LAN NAT44/DHCPv4 Gateway

Implements a full L3 router for the Netgate 6100 (and 2-port QEMU dual-`igb` harness):
- **All WAN ports fail over automatically** (`OPT1(10G) > OPT2(10G) > WAN1(1G) > WAN2(1G)` on
  Netgate 6100, `Port 0` on 2-port QEMU): each linked WAN port runs an independent DHCPv4 client
  (or static config), resolves its gateway MAC via ARP, and sends periodic ICMP Echo health probes.
  Link loss or 3 missed probes triggers immediate failover and flushes the live NAT44 table;
  higher-priority WAN recovery preempts back after 3 consecutive successful probes.
- **All LAN ports (`LAN1`–`LAN4`, ports `4..7`) are switched together and NAT44'd** behind
  `192.168.77.1/24` (configurable) with a built-in DHCPv4 server (`192.168.77.100..250`),
  LAN ARP cache, stateful TCP/UDP/ICMP NAT44, and a stateful WAN-ingress firewall. -/

namespace SiloX86

namespace Router

def defaultLanIp      : UInt32 := 0xC0A84D01 -- 192.168.77.1
def defaultLanMask    : UInt32 := 0xFFFFFF00 -- /24
def defaultFallbackDns : UInt32 := 0x01010101 -- 1.1.1.1
def defaultHwProbeIp  : UInt32 := 0x01010101 -- 1.1.1.1
def defaultHwWanMask  : UInt32 := 0x00000007 -- Ports 0..2 (WAN1, WAN2, OPT1)
def defaultHwLanMask  : UInt32 := 0x000000F8 -- Ports 3..7 (OPT2 10G LAN + LAN1..LAN4)
def defaultHwWanPrio  : Array Nat := #[2, 0, 1] -- OPT1(10G) > WAN1(1G) > WAN2(1G)
def qemuWanMask       : UInt32 := 0x00000001 -- Port 0
def qemuLanMask       : UInt32 := 0x00000002 -- Port 1
def qemuWanPrio       : Array Nat := #[0]
def mgmtPort          : UInt16 := 5112
def sfp10gIp          : UInt32 := 0xC0A802D9 -- 192.168.2.217
def defaultMgmtIp     : UInt32 := 0xC0A802D8 -- 192.168.2.216
def maxLanArpEntries  : Nat    := 64
def maxDhcpLeases     : Nat    := 64
def defaultLeaseSec   : UInt32 := 3600
def probeIdBase       : UInt16 := 0x6100

/-! ## 1. Pure Byte, Checksum & IPv4 Parsing Helpers -/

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

private def macEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size < 6 || b.size < 6 then return false
  for i in [:6] do
    if a.get! i != b.get! i then return false
  return true

private def inetChecksum (b : @& ByteArray) (off len : Nat) : UInt16 := Id.run do
  let mut sum : UInt32 := 0
  let mut i := off
  let stop := min b.size (off + len)
  while i + 1 < stop do
    let w := ((b.get! i).toUInt32 <<< 8) ||| (b.get! (i + 1)).toUInt32
    sum := sum + w
    i := i + 2
  if i < stop then
    sum := sum + ((b.get! i).toUInt32 <<< 8)
  while (sum >>> 16) != 0 do
    sum := (sum &&& (0xFFFF : UInt32)) + (sum >>> 16)
  return ((~~~sum) &&& (0xFFFF : UInt32)).toUInt16

def ipv4Str (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

def parseIpv4Str (s : String) : Option UInt32 := Id.run do
  let bs := s.toUTF8
  let mut i := 0
  let mut octs : Array UInt32 := #[]
  while i < bs.size && bs.get! i == 0x20 do i := i + 1
  for o in [:4] do
    let start := i
    let mut v : Nat := 0
    while i < bs.size && bs.get! i >= 0x30 && bs.get! i <= 0x39 do
      v := v * 10 + (bs.get! i - 0x30).toNat
      i := i + 1
    if i == start || v > 255 then return none
    octs := octs.push v.toUInt32
    if o < 3 then
      if i >= bs.size || bs.get! i != 0x2E then return none -- '.'
      i := i + 1
  if octs.size != 4 then return none
  return some ((octs[0]! <<< 24) ||| (octs[1]! <<< 16) ||| (octs[2]! <<< 8) ||| octs[3]!)

private def padRight (s : String) (w : Nat) : String := Id.run do
  let mut out := s
  let mut n := s.length
  while n < w do
    out := out ++ " "
    n := n + 1
  return out

private def bcastMac : ByteArray := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-! ## 2. Frame Builders (ARP, IPv4, UDP, ICMP Echo, DHCPv4) -/

private def buildIpv4Eth (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32) (proto : UInt8)
    (payload : @& ByteArray) : ByteArray := Id.run do
  let totalLen : UInt16 := (20 + payload.size).toUInt16
  let mut ipHdr := ByteArray.emptyWithCapacity 20
  ipHdr := (ipHdr.push 0x45).push 0x00
  ipHdr := push16Be ipHdr totalLen
  ipHdr := push16Be ipHdr 0x6101
  ipHdr := push16Be ipHdr 0x4000
  ipHdr := (ipHdr.push 64).push proto
  ipHdr := push16Be ipHdr 0
  ipHdr := push32Be ipHdr srcIp
  ipHdr := push32Be ipHdr dstIp
  let csum := inetChecksum ipHdr 0 20
  let mut out := ByteArray.emptyWithCapacity (14 + 20 + payload.size)
  for i in [:6] do out := out.push (if i < dstMac.size then dstMac.get! i else 0xFF)
  for i in [:6] do out := out.push (if i < srcMac.size then srcMac.get! i else 0x02)
  out := push16Be out 0x0800
  for i in [:10] do out := out.push (ipHdr.get! i)
  out := push16Be out csum
  for i in [12:20] do out := out.push (ipHdr.get! i)
  for i in [:payload.size] do out := out.push (payload.get! i)
  return out

private def buildUdpEth (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (payload : @& ByteArray) : ByteArray := Id.run do
  let udpLen : UInt16 := (8 + payload.size).toUInt16
  let mut udp := ByteArray.emptyWithCapacity (8 + payload.size)
  udp := push16Be udp srcPort
  udp := push16Be udp dstPort
  udp := push16Be udp udpLen
  udp := push16Be udp 0 -- UDP checksum optional in IPv4 (RFC 768)
  for i in [:payload.size] do udp := udp.push (payload.get! i)
  return buildIpv4Eth srcMac dstMac srcIp dstIp 17 udp

private def buildArpReq (srcMac : @& ByteArray) (srcIp targetIp : UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 42
  for _ in [:6] do out := out.push 0xFF
  for i in [:6] do out := out.push (if i < srcMac.size then srcMac.get! i else 0x02)
  out := push16Be out 0x0806
  out := push16Be out 0x0001
  out := push16Be out 0x0800
  out := (out.push 6).push 4
  out := push16Be out 1
  for i in [:6] do out := out.push (if i < srcMac.size then srcMac.get! i else 0x02)
  out := push32Be out srcIp
  for _ in [:6] do out := out.push 0
  out := push32Be out targetIp
  return out

private def buildArpReply (myIp : UInt32) (myMac : @& ByteArray) (frame : @& ByteArray) : Option ByteArray :=
  if frame.size < 42 then none
  else if rd16Be frame 12 != 0x0806 || rd16Be frame 20 != 1 || rd32Be frame 38 != myIp then none
  else Id.run do
    let mut out := ByteArray.emptyWithCapacity 42
    for i in [:6] do out := out.push (frame.get! (22 + i))
    for i in [:6] do out := out.push (myMac.get! i)
    out := push16Be out 0x0806
    out := push16Be out 0x0001
    out := push16Be out 0x0800
    out := (out.push 6).push 4
    out := push16Be out 2
    for i in [:6] do out := out.push (myMac.get! i)
    out := push32Be out myIp
    for i in [:6] do out := out.push (frame.get! (22 + i))
    for i in [:4] do out := out.push (frame.get! (28 + i))
    return some out

private def buildIcmpEchoReq (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32)
    (id seq : UInt16) : ByteArray := Id.run do
  let mut icmp := ByteArray.emptyWithCapacity 16
  icmp := (icmp.push 8).push 0
  icmp := push16Be icmp 0
  icmp := push16Be icmp id
  icmp := push16Be icmp seq
  icmp := push32Be icmp 0x53494C4F -- "SILO"
  icmp := push32Be icmp 0x36313030 -- "6100"
  let csum := inetChecksum icmp 0 icmp.size
  let mut fixed := ByteArray.emptyWithCapacity icmp.size
  fixed := (fixed.push 8).push 0
  fixed := push16Be fixed csum
  for i in [4:icmp.size] do fixed := fixed.push (icmp.get! i)
  return buildIpv4Eth srcMac dstMac srcIp dstIp 1 fixed

private def buildIcmpEchoReply (myIp : UInt32) (myMac : @& ByteArray) (frame : @& ByteArray) : Option ByteArray :=
  if frame.size < 42 || rd16Be frame 12 != 0x0800 then none
  else
    let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
    let proto := frame.get! 23
    let dstIp := rd32Be frame 30
    if ihl < 20 || proto != 1 || dstIp != myIp || frame.size < 14 + ihl + 8 then none
    else
      let icmpOff := 14 + ihl
      if frame.get! icmpOff != 8 then none
      else Id.run do
        let ipTotal := (rd16Be frame 16).toNat
        let icmpLen := min (frame.size - icmpOff) (if ipTotal > ihl then ipTotal - ihl else 0)
        if icmpLen < 8 then return none
        let mut icmp := ByteArray.emptyWithCapacity icmpLen
        icmp := (icmp.push 0).push 0
        icmp := push16Be icmp 0
        for i in [4:icmpLen] do icmp := icmp.push (frame.get! (icmpOff + i))
        let csum := inetChecksum icmp 0 icmpLen
        let mut fixed := ByteArray.emptyWithCapacity icmpLen
        fixed := (fixed.push 0).push 0
        fixed := push16Be fixed csum
        for i in [4:icmpLen] do fixed := fixed.push (icmp.get! i)
        let srcMac := sliceBytes frame 6 6
        let srcIp  := rd32Be frame 26
        return some (buildIpv4Eth myMac srcMac myIp srcIp 1 fixed)

/-! ## 3. DHCPv4 Packet Builders & Parsers (Client + Server) -/

/-- Builds a DHCPv4 client `DISCOVER` (`msgType=1`) or `REQUEST` (`msgType=3`) Ethernet frame. -/
def buildDhcpClientFrame (mac : @& ByteArray) (xid : UInt32) (msgType : UInt8)
    (reqIp serverIp : UInt32 := 0) : ByteArray := Id.run do
  let mut p := ByteArray.emptyWithCapacity 300
  p := (((p.push 1).push 1).push 6).push 0 -- BOOTREQUEST, Eth, 6B, hops=0
  p := push32Be p xid
  p := push16Be p 0       -- secs
  p := push16Be p 0x8000  -- BROADCAST flag so replies arrive even before IP bound
  p := push32Be p 0       -- ciaddr
  p := push32Be p 0       -- yiaddr
  p := push32Be p 0       -- siaddr
  p := push32Be p 0       -- giaddr
  for i in [:6] do p := p.push (if i < mac.size then mac.get! i else 0x02)
  for _ in [:10] do p := p.push 0  -- chaddr pad
  for _ in [:192] do p := p.push 0 -- sname + file
  -- Magic cookie 99.130.83.99
  p := (((p.push 99).push 130).push 83).push 99
  -- Option 53: DHCP Message Type
  p := ((p.push 53).push 1).push msgType
  if msgType == 3 && reqIp != 0 then
    p := (p.push 50).push 4
    p := push32Be p reqIp
    if serverIp != 0 then
      p := (p.push 54).push 4
      p := push32Be p serverIp
  -- Option 55: Parameter Request List (mask, router, DNS, lease)
  p := (((((p.push 55).push 4).push 1).push 3).push 6).push 51
  p := p.push 255 -- END
  while p.size < 300 do p := p.push 0
  return buildUdpEth mac bcastMac 0 0xFFFFFFFF 68 67 p

structure DhcpReplyInfo where
  msgType  : UInt8  := 0
  yiaddr   : UInt32 := 0
  netmask  : UInt32 := 0xFFFFFF00
  gwIp     : UInt32 := 0
  dnsIp    : UInt32 := 0
  leaseSec : UInt32 := defaultLeaseSec
  serverId : UInt32 := 0
  deriving BEq, Inhabited

/-- Parses a DHCPv4 server reply (`OFFER`/`ACK`/`NAK`) for `(expectMac, expectXid)`. -/
def parseDhcpReply (frame : @& ByteArray) (expectMac : @& ByteArray) (expectXid : UInt32)
    : Option DhcpReplyInfo := Id.run do
  if frame.size < 14 + 20 + 8 + 240 || rd16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.get! 23 != 17 then return none
  let udpOff := 14 + ihl
  if frame.size < udpOff + 8 + 240 then return none
  if rd16Be frame udpOff != 67 || rd16Be frame (udpOff + 2) != 68 then return none
  let bootp := udpOff + 8
  if frame.get! bootp != 2 then return none -- BOOTREPLY
  if rd32Be frame (bootp + 4) != expectXid then return none
  if !macEq (sliceBytes frame (bootp + 28) 6) expectMac then return none
  if frame.get! (bootp + 236) != 99 || frame.get! (bootp + 237) != 130 ||
     frame.get! (bootp + 238) != 83 || frame.get! (bootp + 239) != 99 then
    return none
  let yiaddr := rd32Be frame (bootp + 16)
  let siaddr := rd32Be frame (bootp + 20)
  let srcIp  := rd32Be frame 26
  let mut info : DhcpReplyInfo := {
    yiaddr := yiaddr
    serverId := if siaddr != 0 then siaddr else srcIp }
  let mut pos := bootp + 240
  while pos < frame.size do
    let opt := frame.get! pos
    if opt == 255 then break
    if opt == 0 then
      pos := pos + 1
    else
      if pos + 2 > frame.size then break
      let olen := (frame.get! (pos + 1)).toNat
      if pos + 2 + olen > frame.size then break
      let vOff := pos + 2
      if opt == 53 && olen >= 1 then
        info := { info with msgType := frame.get! vOff }
      else if opt == 1 && olen >= 4 then
        info := { info with netmask := rd32Be frame vOff }
      else if opt == 3 && olen >= 4 then
        info := { info with gwIp := rd32Be frame vOff }
      else if opt == 6 && olen >= 4 then
        info := { info with dnsIp := rd32Be frame vOff }
      else if opt == 51 && olen >= 4 then
        info := { info with leaseSec := rd32Be frame vOff }
      else if opt == 54 && olen >= 4 then
        info := { info with serverId := rd32Be frame vOff }
      pos := pos + 2 + olen
  if info.gwIp == 0 then
    info := { info with gwIp := info.serverId }
  if info.dnsIp == 0 then
    info := { info with dnsIp := defaultFallbackDns }
  if info.leaseSec < 60 then
    info := { info with leaseSec := defaultLeaseSec }
  if info.msgType == 0 then return none
  return some info

structure DhcpClientReq where
  xid       : UInt32
  chaddr    : ByteArray
  msgType   : UInt8
  reqIp     : UInt32
  deriving Inhabited

/-- Parses a LAN client DHCPv4 `DISCOVER` (`1`) or `REQUEST` (`3`) frame on UDP `68 -> 67`. -/
def parseDhcpClientReq (frame : @& ByteArray) : Option DhcpClientReq := Id.run do
  if frame.size < 14 + 20 + 8 + 240 || rd16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.get! 23 != 17 then return none
  let udpOff := 14 + ihl
  if frame.size < udpOff + 8 + 240 then return none
  if rd16Be frame udpOff != 68 || rd16Be frame (udpOff + 2) != 67 then return none
  let bootp := udpOff + 8
  if frame.get! bootp != 1 then return none -- BOOTREQUEST
  if frame.get! (bootp + 236) != 99 || frame.get! (bootp + 237) != 130 ||
     frame.get! (bootp + 238) != 83 || frame.get! (bootp + 239) != 99 then
    return none
  let xid := rd32Be frame (bootp + 4)
  let ciaddr := rd32Be frame (bootp + 12)
  let chaddr := sliceBytes frame (bootp + 28) 6
  let mut msgType : UInt8 := 0
  let mut reqIp : UInt32 := ciaddr
  let mut pos := bootp + 240
  while pos < frame.size do
    let opt := frame.get! pos
    if opt == 255 then break
    if opt == 0 then
      pos := pos + 1
    else
      if pos + 2 > frame.size then break
      let olen := (frame.get! (pos + 1)).toNat
      if pos + 2 + olen > frame.size then break
      let vOff := pos + 2
      if opt == 53 && olen >= 1 then
        msgType := frame.get! vOff
      else if opt == 50 && olen >= 4 then
        reqIp := rd32Be frame vOff
      pos := pos + 2 + olen
  if msgType != 1 && msgType != 3 then return none
  return some { xid := xid, chaddr := chaddr, msgType := msgType, reqIp := reqIp }

/-- Builds a LAN DHCPv4 server `OFFER` (`replyType=2`) or `ACK` (`replyType=5`) Ethernet frame. -/
def buildDhcpServerReply (myMac : @& ByteArray) (lanIp lanMask dnsIp : UInt32)
    (req : @& DhcpClientReq) (assignedIp : UInt32) (replyType : UInt8) : ByteArray := Id.run do
  let mut p := ByteArray.emptyWithCapacity 300
  p := (((p.push 2).push 1).push 6).push 0 -- BOOTREPLY, Eth, 6B, hops=0
  p := push32Be p req.xid
  p := push16Be p 0
  p := push16Be p 0x8000  -- BROADCAST flag so client receives pre-IP
  p := push32Be p 0       -- ciaddr
  p := push32Be p assignedIp
  p := push32Be p lanIp   -- siaddr
  p := push32Be p 0       -- giaddr
  for i in [:6] do p := p.push (if i < req.chaddr.size then req.chaddr.get! i else 0)
  for _ in [:10] do p := p.push 0
  for _ in [:192] do p := p.push 0
  p := (((p.push 99).push 130).push 83).push 99
  p := ((p.push 53).push 1).push replyType
  p := (p.push 54).push 4; p := push32Be p lanIp
  p := (p.push 51).push 4; p := push32Be p defaultLeaseSec
  p := (p.push 1).push 4;  p := push32Be p lanMask
  p := (p.push 3).push 4;  p := push32Be p lanIp
  p := (p.push 6).push 4;  p := push32Be p (if dnsIp != 0 then dnsIp else defaultFallbackDns)
  p := p.push 255
  while p.size < 300 do p := p.push 0
  return buildUdpEth myMac bcastMac lanIp 0xFFFFFFFF 67 68 p

/-! ## 4. Multi-WAN Failover & LAN Router State -/

structure WanState where
  enabled         : Bool      := false
  dhcpMode        : Bool      := true
  dhcpBound       : Bool      := false
  dhcpOfferIp     : UInt32    := 0
  dhcpServerIp    : UInt32    := 0
  dhcpXid         : UInt32    := 0
  lastDhcpTxMs    : UInt64    := 0
  leaseSec        : UInt32    := 0
  leaseStartMs    : UInt64    := 0
  ip              : UInt32    := 0
  netmask         : UInt32    := 0
  gwIp            : UInt32    := 0
  dnsIp           : UInt32    := 0
  gwMac           : ByteArray := ByteArray.empty
  gwMacValid      : Bool      := false
  lastArpTxMs     : UInt64    := 0
  probeOk         : Bool      := false
  probeConsecOk   : UInt32    := 0
  probeConsecFail : UInt32    := 0
  lastProbeTxMs   : UInt64    := 0
  lastProbeRxMs   : UInt64    := 0
  probeSeq        : UInt16    := 0
  rttUs           : UInt32    := 0
  deriving Inhabited

structure LanArpEntry where
  ip      : UInt32    := 0
  mac     : ByteArray := ByteArray.empty
  portIdx : Nat       := 0
  lastMs  : UInt64    := 0
  deriving Inhabited

structure LanLease where
  mac       : ByteArray := ByteArray.empty
  ip        : UInt32    := 0
  portIdx   : Nat       := 0
  expiresMs : UInt64    := 0
  deriving Inhabited

structure RouterState where
  enabled            : Bool              := false
  isQemu             : Bool              := false
  allowWanMgmt       : Bool              := true
  wanMask            : UInt32            := defaultHwWanMask
  lanMask            : UInt32            := defaultHwLanMask
  wanPrio            : Array Nat         := defaultHwWanPrio
  activeWan          : Option Nat        := none
  lanIp              : UInt32            := defaultLanIp
  lanNetmask         : UInt32            := defaultLanMask
  probeTargetIp      : UInt32            := defaultHwProbeIp
  wans               : Array WanState    := Array.replicate IntelNic.maxPorts {}
  lanArp             : Array LanArpEntry := #[]
  leases             : Array LanLease    := #[]
  failoverCount      : UInt64            := 0
  lastFailoverMs     : UInt64            := 0
  lastFailoverReason : String            := "none"
  natOutPkts         : UInt64            := 0
  natInPkts          : UInt64            := 0
  natFlows           : UInt64            := 0
  fwDrops            : UInt64            := 0
  noWanDrops         : UInt64            := 0
  lanSwitchPkts      : UInt64            := 0
  dhcpOffers         : UInt64            := 0
  dhcpAcks           : UInt64            := 0
  sfpModes           : Array UInt8       := Array.replicate IntelNic.maxPorts 0xFF
  nvramLoaded        : Bool              := false
  policy             : WanProbe.HealthPolicy := {}
  deriving Inhabited

initialize routerRef : IO.Ref RouterState ← IO.mkRef {}

def getState : BaseIO RouterState := routerRef.get
def isEnabled : BaseIO Bool := return (← routerRef.get).enabled

@[inline] def isWanPort (st : @& RouterState) (portIdx : Nat) : Bool :=
  portIdx < IntelNic.maxPorts && (st.wanMask &&& ((1 : UInt32) <<< portIdx.toUInt32)) != 0

@[inline] def isLanPort (st : @& RouterState) (portIdx : Nat) : Bool :=
  portIdx < IntelNic.maxPorts && (st.lanMask &&& ((1 : UInt32) <<< portIdx.toUInt32)) != 0

/-- 4-tier WAN health: `3=HEALTHY`, `2=DEGRADED`, `1=GW_OK`, `0=DOWN`. -/
@[inline] def wanTier4 (w : @& WanState) (linkUp degraded : Bool) : UInt8 :=
  if !w.enabled || !linkUp || w.ip == 0 || w.gwIp == 0 || !w.gwMacValid then 0
  else if w.probeOk && !degraded then 3
  else if w.probeOk && degraded then 2
  else 1

@[inline] def wanTier (w : @& WanState) (linkUp : Bool) : UInt8 :=
  wanTier4 w linkUp false

private def optNatEq (a b : Option Nat) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

private def prioRank (wanPrio : @& Array Nat) (portIdx : Nat) : Nat := Id.run do
  for i in [:wanPrio.size] do
    if wanPrio[i]! == portIdx then return i
  return 999

/-- Pure 4-tier multi-WAN failover selector (`HEALTHY=3 > DEGRADED=2 > GW_OK=1 > DOWN=0`)
    with 3-probe preemption hysteresis. Returns `(nextActiveWan, reason)`. -/
def chooseActiveWanPure4 (wans : @& Array WanState) (links : @& Array Bool)
    (degraded : @& Array Bool) (wanPrio : @& Array Nat) (curActive : Option Nat)
    : (Option Nat × String) := Id.run do
  let mut bestT3 : Option Nat := none
  let mut bestT2 : Option Nat := none
  let mut bestT1 : Option Nat := none
  for i in [:wanPrio.size] do
    let p := wanPrio[i]!
    if p < wans.size && p < links.size then
      let deg := if p < degraded.size then degraded[p]! else false
      let tier := wanTier4 wans[p]! links[p]! deg
      if tier == 3 && bestT3.isNone then bestT3 := some p
      if tier >= 2 && bestT2.isNone then bestT2 := some p
      if tier >= 1 && bestT1.isNone then bestT1 := some p

  match curActive with
  | some cur =>
    let curLink := if cur < links.size then links[cur]! else false
    let curDeg := if cur < degraded.size then degraded[cur]! else false
    let curTier := if cur < wans.size then wanTier4 wans[cur]! curLink curDeg else 0
    if curTier == 3 then
      match bestT3 with
      | some cand =>
        if cand != cur && prioRank wanPrio cand < prioRank wanPrio cur &&
           wans[cand]!.probeConsecOk >= 3 then
          return (some cand, "preempt_primary")
        else
          return (some cur, "stay")
      | none => return (some cur, "stay")
    else
      let dropReason :=
        if !curLink then "link_down"
        else if curDeg && curTier == 2 then "wan_degraded"
        else if cur < wans.size && wans[cur]!.probeConsecFail >= 3 then "probe_timeout"
        else "wan_degraded"
      match bestT3 with
      | some cand => return (some cand, if cand == cur then "stay" else dropReason)
      | none =>
        match bestT2 with
        | some cand =>
          if curTier == 2 then
            return (some cur, "stay")
          else
            return (some cand, if cand == cur then "stay" else dropReason)
        | none =>
          match bestT1 with
          | some cand => return (some cand, if cand == cur then "stay" else dropReason)
          | none => return (none, "all_wan_down")
  | none =>
    match bestT3 with
    | some cand => return (some cand, "healthy")
    | none =>
      match bestT2 with
      | some cand => return (some cand, "degraded")
      | none =>
        match bestT1 with
        | some cand => return (some cand, "gw_ok")
        | none => return (none, "none")

def chooseActiveWanPure (wans : @& Array WanState) (links : @& Array Bool)
    (wanPrio : @& Array Nat) (curActive : Option Nat) : (Option Nat × String) :=
  chooseActiveWanPure4 wans links (Array.replicate IntelNic.maxPorts false) wanPrio curActive

private def push32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8).push
    ((v >>> 16) &&& 0xFF).toUInt8).push ((v >>> 24) &&& 0xFF).toUInt8

private def rd32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else (b.get! off).toUInt32 ||| ((b.get! (off + 1)).toUInt32 <<< 8) |||
       ((b.get! (off + 2)).toUInt32 <<< 16) ||| ((b.get! (off + 3)).toUInt32 <<< 24)

def cfgRecordBytesV1 : Nat := 192
def cfgRecordBytes   : Nat := 240

private def fnv1a32 (b : @& ByteArray) (len : Nat) : UInt32 := Id.run do
  let mut h : UInt32 := 0x811C9DC5
  let n := min len b.size
  for i in [:n] do
    h := h ^^^ (b.get! i).toUInt32
    h := h * 0x01000193
  return h

def sfpModeName (m : UInt8) : String :=
  if m == 0 then "da"
  else if m == 1 then "sr"
  else if m == 2 then "lr"
  else if m == 3 then "1g"
  else if m == 4 then "auto"
  else if m == 5 then "2g5"
  else if m == 6 then "sgmii"
  else "auto"

def parseSfpModeStr (s : String) : Option UInt8 :=
  if s == "da" then some 0
  else if s == "sr" then some 1
  else if s == "lr" then some 2
  else if s == "1g" then some 3
  else if s == "an" || s == "auto" then some 4
  else if s == "2g5" then some 5
  else if s == "sgmii" then some 6
  else none

private def makeInitialWans (wanMask : UInt32) : Array WanState := Id.run do
  let mut arr := Array.replicate IntelNic.maxPorts ({} : WanState)
  for i in [:IntelNic.maxPorts] do
    let en := (wanMask &&& ((1 : UInt32) <<< i.toUInt32)) != 0
    arr := arr.set! i {
      enabled := en
      dhcpMode := true
      dhcpXid := 0x61001000 + i.toUInt32 * 0x101 }
  return arr

def encodeConfig (st : @& RouterState) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity cfgRecordBytes
  -- 0..3: "SRT2"
  b := (((b.push 0x53).push 0x52).push 0x54).push 0x32
  -- 4: version = 2
  b := b.push 2
  -- 5: flags (bit 0 = enabled, bit 1 = allowWanMgmt)
  let flags : UInt8 := (if st.enabled then 1 else 0) ||| (if st.allowWanMgmt then 2 else 0)
  b := b.push flags
  -- 6: wanPrioLen, 7: reserved
  let prioLen := min st.wanPrio.size IntelNic.maxPorts
  b := (b.push prioLen.toUInt8).push 0
  -- 8..27: masks + lanIp + lanNetmask + probeTargetIp
  b := push32Le b st.wanMask
  b := push32Le b st.lanMask
  b := push32Le b st.lanIp
  b := push32Le b st.lanNetmask
  b := push32Le b st.probeTargetIp
  -- 28..35: wanPrio[0..7]
  for i in [:IntelNic.maxPorts] do
    let v : UInt8 := if i < st.wanPrio.size then st.wanPrio[i]!.toUInt8 else 0xFF
    b := b.push v
  -- 36..43: sfpModes[0..7]
  for i in [:IntelNic.maxPorts] do
    let v : UInt8 := if i < st.sfpModes.size then st.sfpModes[i]! else 0xFF
    b := b.push v
  -- 44..187: 8 * 18B per-WAN config
  for i in [:IntelNic.maxPorts] do
    let w := if i < st.wans.size then st.wans[i]! else ({} : WanState)
    let wFlags : UInt8 := if w.dhcpMode then 1 else 0
    b := (b.push wFlags).push 0
    if !w.dhcpMode then
      b := push32Le b w.ip
      b := push32Le b w.netmask
      b := push32Le b w.gwIp
      b := push32Le b w.dnsIp
    else
      b := push32Le b 0
      b := push32Le b 0
      b := push32Le b 0
      b := push32Le b 0
  -- 188..235: HealthPolicy (48 bytes)
  let pol := st.policy
  let pFlags : UInt8 :=
    (if pol.dnsUseWanIsp then 1 else 0) |||
    (if pol.degradeFailover then 2 else 0)
  b := (((b.push pFlags).push 0).push 0).push 0 -- 188..191
  b := push32Le b pol.dnsPrimaryIp               -- 192..195
  b := push32Le b pol.dnsSecondaryIp             -- 196..199
  b := push32Le b pol.probeTarget2Ip             -- 200..203
  b := push32Le b pol.httpProbeIp                -- 204..207
  b := push32Le b pol.bwProbeIp                  -- 208..211
  b := push32Le b pol.minBwKbps                  -- 212..215
  b := push32Le b pol.maxRttInflateMs            -- 216..219
  b := push32Le b pol.maxLossPct                 -- 220..223
  b := push32Le b pol.idleGateKbps               -- 224..227
  b := push32Le b pol.bwIntervalSec              -- 228..231
  b := push32Le b pol.bwChunkKiB                 -- 232..235
  -- 236..239: FNV-1a checksum over 0..235
  let csum := fnv1a32 b 236
  b := push32Le b csum
  return b

def decodeConfig (raw : @& ByteArray) (portCount : Nat) : Option RouterState := Id.run do
  let isV1 := raw.size == cfgRecordBytesV1 &&
    raw.get! 0 == 0x53 && raw.get! 1 == 0x52 && raw.get! 2 == 0x54 && raw.get! 3 == 0x31 && raw.get! 4 == 1
  let isV2 := raw.size == cfgRecordBytes &&
    raw.get! 0 == 0x53 && raw.get! 1 == 0x52 && raw.get! 2 == 0x54 && raw.get! 3 == 0x32 && raw.get! 4 == 2
  if !isV1 && !isV2 then return none
  let csumOff := if isV2 then 236 else 188
  let expectCsum := rd32Le raw csumOff
  if fnv1a32 raw csumOff != expectCsum then return none
  let maxP := min portCount IntelNic.maxPorts
  let flags := raw.get! 5
  let en := (flags &&& 1) != 0
  let allowMgmt := (flags &&& 2) != 0
  let prioLen := min (raw.get! 6).toNat IntelNic.maxPorts
  let wanMask := rd32Le raw 8
  let lanMask := rd32Le raw 12
  let lanIp := rd32Le raw 16
  let lanNetmask := rd32Le raw 20
  let probeTargetIp := rd32Le raw 24
  if (wanMask &&& lanMask) != 0 then return none
  if lanIp == 0 || lanNetmask == 0 then return none
  let validMask : UInt32 := if maxP >= 32 then 0xFFFFFFFF else (((1 : UInt32) <<< maxP.toUInt32) - 1)
  if (wanMask &&& (~~~validMask)) != 0 || (lanMask &&& (~~~validMask)) != 0 then return none
  let mut prio : Array Nat := #[]
  let containsNat (arr : @& Array Nat) (x : Nat) : Bool := Id.run do
    for j in [:arr.size] do
      if arr[j]! == x then return true
    return false
  for i in [:prioLen] do
    let p := (raw.get! (28 + i)).toNat
    if p < maxP && (wanMask &&& ((1 : UInt32) <<< p.toUInt32)) != 0 && !containsNat prio p then
      prio := prio.push p
  for p in [:maxP] do
    if (wanMask &&& ((1 : UInt32) <<< p.toUInt32)) != 0 && !containsNat prio p then
      prio := prio.push p
  let mut sfpModes := Array.replicate IntelNic.maxPorts (0xFF : UInt8)
  for i in [:IntelNic.maxPorts] do
    let m := raw.get! (36 + i)
    if m <= 6 then sfpModes := sfpModes.set! i m
  let mut wans := Array.replicate IntelNic.maxPorts ({} : WanState)
  for i in [:IntelNic.maxPorts] do
    let off := 44 + i * 18
    let wFlags := raw.get! off
    let isDhcp := (wFlags &&& 1) != 0
    let wEn := i < maxP && (wanMask &&& ((1 : UInt32) <<< i.toUInt32)) != 0
    let ip := rd32Le raw (off + 2)
    let mask := rd32Le raw (off + 6)
    let gw := rd32Le raw (off + 10)
    let dns := rd32Le raw (off + 14)
    wans := wans.set! i {
      enabled := wEn
      dhcpMode := isDhcp
      dhcpXid := 0x61001000 + i.toUInt32 * 0x101
      ip := if !isDhcp then ip else 0
      netmask := if !isDhcp then (if mask != 0 then mask else 0xFFFFFF00) else 0
      gwIp := if !isDhcp then gw else 0
      dnsIp := if !isDhcp then (if dns != 0 then dns else defaultFallbackDns) else 0 }
  let pol : WanProbe.HealthPolicy :=
    if isV2 then
      let pFlags := raw.get! 188
      let d1 := rd32Le raw 192
      let d2 := rd32Le raw 196
      let bwInt := rd32Le raw 228
      let chunk := rd32Le raw 232
      { dnsUseWanIsp := (pFlags &&& 1) != 0
        degradeFailover := (pFlags &&& 2) != 0
        dnsPrimaryIp := if d1 != 0 then d1 else 0x01010101
        dnsSecondaryIp := if d2 != 0 then d2 else 0x08080808
        probeTarget2Ip := rd32Le raw 200
        httpProbeIp := rd32Le raw 204
        bwProbeIp := rd32Le raw 208
        minBwKbps := rd32Le raw 212
        maxRttInflateMs := rd32Le raw 216
        maxLossPct := rd32Le raw 220
        idleGateKbps := rd32Le raw 224
        bwIntervalSec := if bwInt >= 15 then bwInt else 60
        bwChunkKiB := if chunk >= 16 && chunk <= 512 then chunk else 128 }
    else
      {}
  return some {
    enabled := en
    allowWanMgmt := allowMgmt
    wanMask := wanMask
    lanMask := lanMask
    wanPrio := prio
    activeWan := none
    lanIp := lanIp
    lanNetmask := lanNetmask
    probeTargetIp := probeTargetIp
    wans := wans
    sfpModes := sfpModes
    nvramLoaded := true
    policy := pol }

private def nvramSuffix (rc : UInt64) : String :=
  if rc == 0 then "nvram=ok" else "nvram=err:" ++ Nat.repr rc.toNat

def saveConfigNvram : BaseIO UInt64 := do
  let st ← routerRef.get
  let raw := encodeConfig st
  Hal.uefiWriteRouterCfg raw

private def makeDefaultState (isQemu : Bool) (portCount : Nat) : RouterState :=
  let hw8 := !isQemu && portCount >= 8
  let wMask := if hw8 then defaultHwWanMask else qemuWanMask
  let lMask := if hw8 then defaultHwLanMask else qemuLanMask
  let wPrio := if hw8 then defaultHwWanPrio else qemuWanPrio
  let pIp   := if hw8 then defaultHwProbeIp else 0
  { enabled := hw8
    isQemu := isQemu
    allowWanMgmt := true
    wanMask := wMask
    lanMask := lMask
    wanPrio := wPrio
    activeWan := none
    lanIp := defaultLanIp
    lanNetmask := defaultLanMask
    probeTargetIp := pIp
    wans := makeInitialWans wMask
    sfpModes := Array.replicate IntelNic.maxPorts 0xFF
    nvramLoaded := false }

/-- Initializes the Multi-WAN + LAN NAT44 router.
    Loads persisted `SiloRouterCfg` from UEFI NVRAM when valid; otherwise applies defaults:
    - On physical Netgate 6100 (8 ports): enables `ROUTER ON` at boot with
      `OPT1(2) > WAN1(0) > WAN2(1)` failover and `OPT2(3)+LAN1..LAN4(4..7)` NAT44 on `192.168.77.1/24`.
    - On QEMU 2-port `igb`: configures Port 0 WAN + Port 1 LAN, left disabled until `ROUTER ON`. -/
def init (isQemu : Bool) : BaseIO Unit := do
  let ps ← IntelNic.getPorts
  let dmaBase ← Hal.dmaBase
  Nat44.flushLiveNatTable dmaBase
  let defSt := makeDefaultState isQemu ps.size
  let raw ← Hal.uefiReadRouterCfg
  match decodeConfig raw ps.size with
  | some loaded =>
    routerRef.set { loaded with isQemu := isQemu, nvramLoaded := true }
    Hal.serialPrintln ("[ROUTER] loaded SiloRouterCfg from UEFI NVRAM (mode=" ++
      (if loaded.enabled then "ROUTER" else "BRIDGE") ++
      " wan_mask=0x" ++ Hal.hexU32 loaded.wanMask ++
      " lan_mask=0x" ++ Hal.hexU32 loaded.lanMask ++ ")")
    for i in [:min ps.size IntelNic.maxPorts] do
      let m := loaded.sfpModes[i]!
      if ps[i]!.nic.family == .ixgbe && m <= 6 then
        let _ ← IntelNic.ixgbeSetupSfi i m.toUInt32
  | none =>
    routerRef.set defSt

private def applyWanSelection (nowMs : UInt64) : BaseIO Unit := do
  let st ← routerRef.get
  let ps ← IntelNic.getPorts
  let mut links := Array.replicate IntelNic.maxPorts false
  let mut degs := Array.replicate IntelNic.maxPorts false
  for i in [:min ps.size IntelNic.maxPorts] do
    links := links.set! i (ps[i]!.initialized && ps[i]!.linkUp)
    let pr ← WanProbe.getPortProbe i
    let (isDeg, _) := WanProbe.evaluateWanDegrade pr st.policy st.isQemu nowMs
    degs := degs.set! i isDeg
  let (nextWan, reason) := chooseActiveWanPure4 st.wans links degs st.wanPrio st.activeWan
  if !optNatEq nextWan st.activeWan then
    let dmaBase ← Hal.dmaBase
    Nat44.flushLiveNatTable dmaBase
    DnsProxy.resetPending
    let newFailovers := if st.activeWan.isSome then st.failoverCount + 1 else st.failoverCount
    routerRef.set { st with
      activeWan := nextWan
      failoverCount := newFailovers
      lastFailoverMs := nowMs
      lastFailoverReason := reason }
    let fromStr := match st.activeWan with | some p => Nat.repr p | none => "none"
    let toStr   := match nextWan with | some p => Nat.repr p | none => "none"
    Hal.serialPrintln ("[ROUTER] active WAN: " ++ fromStr ++ " -> " ++ toStr ++ " (" ++ reason ++ ")")

/-! ## 5. LAN ARP Table & DHCPv4 Lease Allocator -/

private def upsertLanArp (ip : UInt32) (mac : @& ByteArray) (portIdx : Nat) (nowMs : UInt64) : BaseIO Unit := do
  if ip == 0 || mac.size < 6 || (mac.get! 0 &&& 1) != 0 then return ()
  let st ← routerRef.get
  let mut arr := st.lanArp
  for i in [:arr.size] do
    if arr[i]!.ip == ip then
      arr := arr.set! i { ip := ip, mac := mac, portIdx := portIdx, lastMs := nowMs }
      routerRef.set { st with lanArp := arr }
      return ()
  if arr.size < maxLanArpEntries then
    arr := arr.push { ip := ip, mac := mac, portIdx := portIdx, lastMs := nowMs }
  else
    let mut oldIdx : Nat := 0
    let mut oldMs : UInt64 := arr[0]!.lastMs
    for i in [1:arr.size] do
      if arr[i]!.lastMs < oldMs then
        oldMs := arr[i]!.lastMs
        oldIdx := i
    arr := arr.set! oldIdx { ip := ip, mac := mac, portIdx := portIdx, lastMs := nowMs }
  routerRef.set { st with lanArp := arr }

def lookupLanClient (ip : UInt32) : BaseIO (Option (Nat × ByteArray)) := do
  let st ← routerRef.get
  for i in [:st.lanArp.size] do
    let e := st.lanArp[i]!
    if e.ip == ip then
      return some (e.portIdx, e.mac)
  return none

private def allocateLanLease (mac : @& ByteArray) (reqIp : UInt32) (portIdx : Nat)
    (nowMs : UInt64) : BaseIO (Option UInt32) := do
  let st ← routerRef.get
  let net := st.lanIp &&& st.lanNetmask
  let poolMin := net ||| 100
  let poolMax := net ||| 250
  let expMs := nowMs + defaultLeaseSec.toUInt64 * 1000
  -- 1. Reuse existing lease for this MAC
  for i in [:st.leases.size] do
    let l := st.leases[i]!
    if macEq l.mac mac then
      let leases' := st.leases.set! i { l with portIdx := portIdx, expiresMs := expMs }
      routerRef.set { st with leases := leases' }
      return some l.ip
  -- 2. Honor requested IP if in pool and unclaimed
  let isClaimed (cand : UInt32) : Bool := Id.run do
    for i in [:st.leases.size] do
      let l := st.leases[i]!
      if l.ip == cand && l.expiresMs > nowMs then return true
    return false
  let mut chosen : UInt32 := 0
  if reqIp >= poolMin && reqIp <= poolMax && !isClaimed reqIp then
    chosen := reqIp
  else
    let mut c := poolMin
    while c <= poolMax do
      if !isClaimed c then
        chosen := c
        break
      c := c + 1
  if chosen == 0 then return none
  let entry : LanLease := { mac := mac, ip := chosen, portIdx := portIdx, expiresMs := expMs }
  let mut leases := st.leases
  if leases.size < maxDhcpLeases then
    leases := leases.push entry
  else
    let mut replIdx : Nat := 0
    for i in [:leases.size] do
      if leases[i]!.expiresMs <= nowMs then
        replIdx := i
        break
    leases := leases.set! replIdx entry
  routerRef.set { st with leases := leases }
  return some chosen

private def activeWanDns : BaseIO UInt32 := do
  let st ← routerRef.get
  match st.activeWan with
  | some p =>
    if p < st.wans.size && st.wans[p]!.dnsIp != 0 then return st.wans[p]!.dnsIp
    else return defaultFallbackDns
  | none => return defaultFallbackDns

/-! ## 6. Periodic WAN DHCP Client, Gateway ARP & Health-Probe Tick -/

def tick : BaseIO Unit := do
  let st0 ← routerRef.get
  if !st0.enabled then return ()
  let nowMs ← Hal.timeMs
  let ps ← IntelNic.getPorts
  let mut changed := false
  for pIdx in [:min ps.size IntelNic.maxPorts] do
    let st ← routerRef.get
    let w := st.wans[pIdx]!
    if w.enabled then
      let nic := ps[pIdx]!
      let up := nic.initialized && nic.linkUp
      if !up then
        if w.dhcpBound || w.gwMacValid || w.probeOk || (w.dhcpMode && w.ip != 0) then
          let w' :=
            if w.dhcpMode then
              { w with
                dhcpBound := false, dhcpOfferIp := 0, dhcpServerIp := 0
                ip := 0, netmask := 0, gwIp := 0, dnsIp := 0
                gwMac := ByteArray.empty, gwMacValid := false
                probeOk := false, probeConsecOk := 0, probeConsecFail := 0 }
            else
              { w with
                gwMac := ByteArray.empty, gwMacValid := false
                probeOk := false, probeConsecOk := 0, probeConsecFail := 0 }
          routerRef.set { st with wans := st.wans.set! pIdx w' }
          changed := true
      else
        -- Link UP: 1) DHCP client if dhcpMode and unbound or renewal due
        let renewDue := w.dhcpBound && w.leaseSec > 0 && nowMs >= w.leaseStartMs + w.leaseSec.toUInt64 * 500
        if w.dhcpMode && (!w.dhcpBound || renewDue) then
          if w.lastDhcpTxMs == 0 || nowMs - w.lastDhcpTxMs >= 3000 then
            let xid := if w.dhcpXid == 0 then 0x61001000 + pIdx.toUInt32 * 0x101 else w.dhcpXid
            let frame :=
              if renewDue && w.ip != 0 then
                buildDhcpClientFrame nic.mac xid 3 w.ip w.dhcpServerIp
              else
                buildDhcpClientFrame nic.mac xid 1 0 0
            let _ ← IntelNic.txFrame pIdx frame
            let st1 ← routerRef.get
            let w1 := st1.wans[pIdx]!
            routerRef.set { st1 with wans := st1.wans.set! pIdx { w1 with dhcpXid := xid, lastDhcpTxMs := nowMs } }
        -- 2) Gateway ARP resolution when IP + GW are known
        let st2 ← routerRef.get
        let w2 := st2.wans[pIdx]!
        if w2.ip != 0 && w2.gwIp != 0 && !w2.gwMacValid then
          if w2.lastArpTxMs == 0 || nowMs - w2.lastArpTxMs >= 2000 then
            let arp := buildArpReq nic.mac w2.ip w2.gwIp
            let _ ← IntelNic.txFrame pIdx arp
            let st3 ← routerRef.get
            let w3 := st3.wans[pIdx]!
            routerRef.set { st3 with wans := st3.wans.set! pIdx { w3 with lastArpTxMs := nowMs } }
        -- 3) Periodic ICMP Echo health probe when gateway MAC is resolved
        let st4 ← routerRef.get
        let w4 := st4.wans[pIdx]!
        if w4.ip != 0 && w4.gwIp != 0 && w4.gwMacValid then
          if w4.lastProbeTxMs == 0 || nowMs - w4.lastProbeTxMs >= 3000 then
            let missed := w4.lastProbeTxMs > 0 && w4.lastProbeRxMs < w4.lastProbeTxMs
            if missed then
              WanProbe.recordIcmpOutcome pIdx false 0
            let fails := if missed then w4.probeConsecFail + 1 else w4.probeConsecFail
            let okConsec := if missed then 0 else w4.probeConsecOk
            let pOk := if fails >= 3 then false else w4.probeOk
            if pOk != w4.probeOk then changed := true
            let seq := w4.probeSeq + 1
            let target := if st4.probeTargetIp != 0 then st4.probeTargetIp else w4.gwIp
            let probe := buildIcmpEchoReq nic.mac w4.gwMac w4.ip target (probeIdBase + pIdx.toUInt16) seq
            let _ ← IntelNic.txFrame pIdx probe
            let st5 ← routerRef.get
            let w5 := st5.wans[pIdx]!
            routerRef.set { st5 with wans := st5.wans.set! pIdx { w5 with
              probeConsecFail := fails
              probeConsecOk := okConsec
              probeOk := pOk
              probeSeq := seq
              lastProbeTxMs := nowMs } }
  let _ := changed
  -- 4) Expire pending DNS proxy queries; >=2 consec timeouts triggers immediate active WAN re-probe
  let dnsConsecTo ← DnsProxy.expirePending nowMs
  let stA ← routerRef.get
  if dnsConsecTo >= 2 then
    if let some aw := stA.activeWan then
      WanProbe.noteFastProbe aw
  -- 5) Live port byte rates + active DNS/HTTP-204/idle-gated BW probes
  let wanReady (i : Nat) : Bool :=
    if i < ps.size && i < stA.wans.size then
      let w := stA.wans[i]!
      w.enabled && ps[i]!.initialized && ps[i]!.linkUp && w.ip != 0 && w.gwMacValid
    else false
  let wanParams (i : Nat) : (UInt32 × ByteArray × ByteArray × UInt32) :=
    if i < ps.size && i < stA.wans.size then
      let w := stA.wans[i]!
      (w.ip, ps[i]!.mac, w.gwMac, w.dnsIp)
    else (0, ByteArray.empty, ByteArray.empty, 0)
  WanProbe.tickRatesAndProbes stA.activeWan wanReady wanParams stA.isQemu stA.policy nowMs
  applyWanSelection nowMs

/-! ## 7. Live Packet Plane (WAN Failover Ingress + LAN NAT44 Egress) -/

private def getPortMac (portIdx : Nat) : BaseIO ByteArray := do
  match ← IntelNic.getPort? portIdx with
  | some p => pure p.mac
  | none => pure (ByteArray.mk #[0x02, 0x51, 0x61, 0x00, 0x00, portIdx.toUInt8])

private def portIsSfp10g (portIdx : Nat) : BaseIO Bool := do
  match ← IntelNic.getPort? portIdx with
  | some p => return p.nic.deviceId == 0x15C4
  | none => return false

/-- Processes one received frame when `Router` mode is active.
    Returns `true` if the router consumed/forwarded/dropped the frame, or `false` if
    `NetControl` should handle it as local BIP-340 `:5112` management traffic. -/
def handleFrame (portIdx : Nat) (myMac : @& ByteArray) (frame : @& ByteArray)
    (mgmtIp : UInt32) : BaseIO Bool := do
  let st ← routerRef.get
  if !st.enabled || frame.size < 14 then return false
  let nowMs ← Hal.timeMs
  let ethType := rd16Be frame 12

  -- ========================== WAN PORT INGRESS ==========================
  if isWanPort st portIdx then
    let w := st.wans[portIdx]!
    let isSfp := (← portIsSfp10g portIdx) && mgmtIp == defaultMgmtIp

    -- 1. ARP on WAN: learn gateway MAC from ARP reply; answer ARP requests for WAN IP / mgmt IP
    if ethType == 0x0806 && frame.size >= 42 then
      let oper := rd16Be frame 20
      let spa := rd32Be frame 28
      let tpa := rd32Be frame 38
      if oper == 2 && w.gwIp != 0 && spa == w.gwIp then
        let sha := sliceBytes frame 22 6
        let st1 ← routerRef.get
        let w1 := st1.wans[portIdx]!
        let wasValid := w1.gwMacValid
        routerRef.set { st1 with wans := st1.wans.set! portIdx { w1 with gwMac := sha, gwMacValid := true } }
        if !wasValid then
          -- Kick an immediate health probe as soon as gateway MAC resolves
          let target := if st1.probeTargetIp != 0 then st1.probeTargetIp else w1.gwIp
          let seq := w1.probeSeq + 1
          let probe := buildIcmpEchoReq myMac sha w1.ip target (probeIdBase + portIdx.toUInt16) seq
          let _ ← IntelNic.txFrame portIdx probe
          let st2 ← routerRef.get
          let w2 := st2.wans[portIdx]!
          routerRef.set { st2 with wans := st2.wans.set! portIdx { w2 with probeSeq := seq, lastProbeTxMs := nowMs } }
          applyWanSelection nowMs
        return true
      if oper == 1 then
        if st.allowWanMgmt && (tpa == mgmtIp || (isSfp && tpa == sfp10gIp)) then
          return false -- let NetControl reply for management IP
        if w.ip != 0 && tpa == w.ip then
          if let some rep := buildArpReply w.ip myMac frame then
            let _ ← IntelNic.txFrame portIdx rep
          return true
      return true

    if ethType != 0x0800 || frame.size < 34 then
      return true

    let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
    if ihl < 20 || frame.size < 14 + ihl + 8 then return true
    let proto := frame.get! 23
    let dstIp := rd32Be frame 30
    let l4Off := 14 + ihl

    -- 2. DHCPv4 client reply (UDP 67 -> 68)
    if proto == 17 && rd16Be frame l4Off == 67 && rd16Be frame (l4Off + 2) == 68 then
      if w.dhcpMode then
        match parseDhcpReply frame myMac w.dhcpXid with
        | some info =>
          if info.msgType == 2 && info.yiaddr != 0 then -- DHCPOFFER -> send DHCPREQUEST
            let req := buildDhcpClientFrame myMac w.dhcpXid 3 info.yiaddr info.serverId
            let _ ← IntelNic.txFrame portIdx req
            let st1 ← routerRef.get
            let w1 := st1.wans[portIdx]!
            routerRef.set { st1 with wans := st1.wans.set! portIdx { w1 with
              dhcpOfferIp := info.yiaddr, dhcpServerIp := info.serverId, lastDhcpTxMs := nowMs } }
          else if info.msgType == 5 && info.yiaddr != 0 then -- DHCPACK -> bind WAN + ARP gateway
            let st1 ← routerRef.get
            let w1 := st1.wans[portIdx]!
            let gwChanged := w1.gwIp != info.gwIp || !w1.gwMacValid
            routerRef.set { st1 with wans := st1.wans.set! portIdx { w1 with
              dhcpBound := true
              ip := info.yiaddr
              netmask := info.netmask
              gwIp := info.gwIp
              dnsIp := info.dnsIp
              dhcpServerIp := info.serverId
              leaseSec := info.leaseSec
              leaseStartMs := nowMs
              gwMacValid := if gwChanged then false else w1.gwMacValid } }
            if info.gwIp != 0 then
              let arp := buildArpReq myMac info.yiaddr info.gwIp
              let _ ← IntelNic.txFrame portIdx arp
              let st2 ← routerRef.get
              let w2 := st2.wans[portIdx]!
              routerRef.set { st2 with wans := st2.wans.set! portIdx { w2 with lastArpTxMs := nowMs } }
            Hal.serialPrintln ("[ROUTER] WAN port " ++ Nat.repr portIdx ++
              " DHCP bound ip=" ++ ipv4Str info.yiaddr ++ " gw=" ++ ipv4Str info.gwIp ++
              " dns=" ++ ipv4Str info.dnsIp)
        | none => pure ()
      return true

    -- 3. WAN health probe ICMP Echo Reply (`type == 0, id == 0x6100 + portIdx`)
    if proto == 1 && frame.get! l4Off == 0 && rd16Be frame (l4Off + 4) == (probeIdBase + portIdx.toUInt16) then
      let st1 ← routerRef.get
      let w1 := st1.wans[portIdx]!
      let rttMs := if nowMs >= w1.lastProbeTxMs then nowMs - w1.lastProbeTxMs else 0
      WanProbe.recordIcmpOutcome portIdx true rttMs.toUInt32
      routerRef.set { st1 with wans := st1.wans.set! portIdx { w1 with
        probeOk := true
        probeConsecFail := 0
        probeConsecOk := w1.probeConsecOk + 1
        lastProbeRxMs := nowMs
        rttUs := (rttMs * 1000).toUInt32 } }
      applyWanSelection nowMs
      return true

    -- 3b. Local DNS forwarder upstream reply (`UDP 53 -> 53000..53063`)
    if proto == 17 && (← DnsProxy.handleWanReply portIdx frame st.lanIp getPortMac nowMs) then
      return true

    -- 3c. Active WAN DNS/HTTP-204/BW probes + passive TCP SYN-ACK observation
    if w.ip != 0 && dstIp == w.ip then
      if ← WanProbe.handleWanProbeFrame portIdx myMac w.ip w.gwMac frame nowMs then
        applyWanSelection nowMs
        return true

    -- 4. Allow BIP-340 `:5112` management & ICMP Echo Request on management IP when allowWanMgmt is on
    if st.allowWanMgmt && (dstIp == mgmtIp || (isSfp && dstIp == sfp10gIp)) then
      if proto == 6 && frame.size >= l4Off + 20 && rd16Be frame (l4Off + 2) == mgmtPort then
        return false
      if proto == 1 && frame.get! l4Off == 8 then
        return false

    -- 5. Reverse NAT44 + Stateful Firewall for return WAN -> LAN traffic
    if w.ip != 0 && dstIp == w.ip then
      let dmaBase ← Hal.dmaBase
      let tblPa := Nat44.liveTablePa dmaBase
      match ← Nat44.natInboundFrame tblPa frame portIdx w.ip lookupLanClient getPortMac nowMs with
      | some (outLanPort, lanFrame) =>
        let _ ← IntelNic.txFrame outLanPort lanFrame
        let st1 ← routerRef.get
        routerRef.set { st1 with natInPkts := st1.natInPkts + 1 }
        return true
      | none =>
        let st1 ← routerRef.get
        routerRef.set { st1 with fwDrops := st1.fwDrops + 1 }
        return true

    -- Drop unsolicited WAN traffic
    let st1 ← routerRef.get
    routerRef.set { st1 with fwDrops := st1.fwDrops + 1 }
    return true

  -- ========================== LAN PORT INGRESS ==========================
  if isLanPort st portIdx then
    let srcMac := sliceBytes frame 6 6
    let dmaBase ← Hal.dmaBase
    IntelNic.fdbLearnMac48 dmaBase (IntelNic.mac48OfBytes frame 6) portIdx

    -- 1. ARP on LAN: learn client (IP, MAC, port), reply for lanIp, else L2-switch within LAN ports
    if ethType == 0x0806 && frame.size >= 42 then
      let spa := rd32Be frame 28
      let tpa := rd32Be frame 38
      if spa != 0 then
        upsertLanArp spa (sliceBytes frame 22 6) portIdx nowMs
      if rd16Be frame 20 == 1 && tpa == st.lanIp then
        if let some rep := buildArpReply st.lanIp myMac frame then
          let _ ← IntelNic.txFrame portIdx rep
        return true
      let (sp, _) ← IntelNic.bridgeSlowFrame portIdx st.lanMask frame
      if sp > 0 then
        let st1 ← routerRef.get
        routerRef.set { st1 with lanSwitchPkts := st1.lanSwitchPkts + sp }
      return true

    -- Non-IPv4 frames stay strictly within LAN switch domain
    if ethType != 0x0800 || frame.size < 34 then
      let (sp, _) ← IntelNic.bridgeSlowFrame portIdx st.lanMask frame
      if sp > 0 then
        let st1 ← routerRef.get
        routerRef.set { st1 with lanSwitchPkts := st1.lanSwitchPkts + sp }
      return true

    let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
    if ihl < 20 || frame.size < 14 + ihl + 8 then return true
    let proto := frame.get! 23
    let srcIp := rd32Be frame 26
    let dstIp := rd32Be frame 30
    let l4Off := 14 + ihl

    if srcIp != 0 then
      upsertLanArp srcIp srcMac portIdx nowMs

    -- 2. LAN DHCPv4 Server (UDP 68 -> 67)
    if proto == 17 && rd16Be frame l4Off == 68 && rd16Be frame (l4Off + 2) == 67 then
      match parseDhcpClientReq frame with
      | some req =>
        match ← allocateLanLease req.chaddr req.reqIp portIdx nowMs with
        | some ip =>
          upsertLanArp ip req.chaddr portIdx nowMs
          -- Advertise router LAN IP as DHCP Option 6 so DNS switches instantaneously on failover
          let replyType : UInt8 := if req.msgType == 1 then 2 else 5 -- OFFER / ACK
          let rep := buildDhcpServerReply myMac st.lanIp st.lanNetmask st.lanIp req ip replyType
          let _ ← IntelNic.txFrame portIdx rep
          let st1 ← routerRef.get
          routerRef.set { st1 with
            dhcpOffers := st1.dhcpOffers + (if replyType == 2 then 1 else 0)
            dhcpAcks := st1.dhcpAcks + (if replyType == 5 then 1 else 0) }
        | none => pure ()
      | none => pure ()
      return true

    -- 3. Traffic addressed to LAN gateway IP (`192.168.77.1`)
    if dstIp == st.lanIp then
      if proto == 1 && frame.get! l4Off == 8 then
        if let some rep := buildIcmpEchoReply st.lanIp myMac frame then
          let _ ← IntelNic.txFrame portIdx rep
        return true
      if proto == 17 && rd16Be frame (l4Off + 2) == 53 then
        let (wanSrcMac, wanGwMac, wanIp, up1, up2) ← match st.activeWan with
          | some aw =>
            let w := st.wans[aw]!
            let wMac ← getPortMac aw
            let ispDns := if w.dnsIp != 0 then w.dnsIp else defaultFallbackDns
            if st.policy.dnsUseWanIsp then
              pure (wMac, w.gwMac, w.ip, ispDns, st.policy.dnsSecondaryIp)
            else
              pure (wMac, w.gwMac, w.ip, st.policy.dnsPrimaryIp, st.policy.dnsSecondaryIp)
          | none => pure (ByteArray.empty, ByteArray.empty, 0, 0, 0)
        let _ ← DnsProxy.handleLanQuery portIdx myMac st.lanIp frame st.activeWan wanSrcMac wanGwMac wanIp up1 up2 nowMs
        return true
      if proto == 6 && frame.size >= l4Off + 20 && rd16Be frame (l4Off + 2) == mgmtPort then
        return false -- allow BIP-340 `:5112` management from LAN!
      return true

    -- 4. Intra-LAN subnet, broadcast, or multicast: switch strictly within LAN ports (`lanMask`)
    let lanNet := st.lanIp &&& st.lanNetmask
    let isBcast := dstIp == 0xFFFFFFFF || (dstIp &&& st.lanNetmask) == lanNet || (dstIp >>> 28) >= 14
    if isBcast then
      let (sp, _) ← IntelNic.bridgeSlowFrame portIdx st.lanMask frame
      if sp > 0 then
        let st1 ← routerRef.get
        routerRef.set { st1 with lanSwitchPkts := st1.lanSwitchPkts + sp }
      return true

    -- 5. Routed LAN -> WAN outbound NAT44 via currently active WAN port
    match st.activeWan with
    | none =>
      let st1 ← routerRef.get
      routerRef.set { st1 with noWanDrops := st1.noWanDrops + 1 }
      return true
    | some wanIdx =>
      let w := st.wans[wanIdx]!
      if !w.enabled || w.ip == 0 || !w.gwMacValid then
        let st1 ← routerRef.get
        routerRef.set { st1 with noWanDrops := st1.noWanDrops + 1 }
        return true
      let wanSrcMac ← getPortMac wanIdx
      -- Observe outbound LAN TCP SYNs for passive distress fast-trigger
      if proto == 6 && frame.size >= l4Off + 14 && (frame.get! (l4Off + 13) &&& 0x12) == 0x02 then
        WanProbe.noteLanSyn wanIdx nowMs
      let tblPa := Nat44.liveTablePa dmaBase
      match ← Nat44.natOutboundFrame tblPa frame portIdx wanIdx wanSrcMac w.gwMac w.ip nowMs with
      | some (wanFrame, isNew) =>
        let _ ← IntelNic.txFrame wanIdx wanFrame
        let st1 ← routerRef.get
        routerRef.set { st1 with
          natOutPkts := st1.natOutPkts + 1
          natFlows := st1.natFlows + (if isNew then 1 else 0) }
        return true
      | none =>
        return true

  -- Disabled port (role=off): drop all frames so nothing leaks or responds
  return true

/-! ## 7b. Zero-Copy Live `ROUTER ON` Fast Path (`MutByteSlice` + `@* DmaBuf`, Scalar-Only Loops) -/

/-- Off-loop zero-copy TX swap for intra-LAN unicast forwarding so `Array PortState`
    never enters the tight per-packet loop. -/
private def txSwapToPortImmediate (dstPort : Nat) (rxSlotPa rdPa : UInt64)
    (pktLen : UInt32) : BaseIO Bool := do
  let ps ← IntelNic.portsRef.get
  if hd : dstPort < ps.size then
    let d := ps[dstPort]
    if !d.initialized || !d.linkUp then
      let srcBuf ← Nat44.takeRxSlot rxSlotPa
      Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      return false
    let mask := IntelNic.ringEntries - 1
    let dBar := d.nic.bar0Pa
    let dTdhR := dBar + IntelNic.tdhOff d.nic.family
    let dTdtR := dBar + IntelNic.tdtOff d.nic.family
    let txTail := d.txTail &&& mask
    let nextTail := (txTail + 1) &&& mask
    let mut tdh := d.txCachedTdh &&& mask
    if nextTail == tdh then
      for _ in [:200] do
        tdh := (← Hal.rd32 dTdhR) &&& mask
        if nextTail != tdh then break
        Hal.pause
    let tdPa := IntelNic.txRingPa d.dmaBase dstPort + txTail.toUInt64 * IntelNic.descStride
    let mut wb ← Hal.rd32 (tdPa + 12)
    if (wb &&& 0x1) == 0 then
      for _ in [:200] do
        wb ← Hal.rd32 (tdPa + 12)
        if (wb &&& 0x1) != 0 then break
        Hal.pause
    let srcBuf ← Nat44.takeRxSlot rxSlotPa
    if nextTail == tdh || (wb &&& 0x1) == 0 then
      Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      IntelNic.portsRef.set (ps.set dstPort { d with txCachedTdh := tdh, txDrops := d.txDrops + 1 } hd)
      return false
    let txSlotPa := IntelNic.txSlotBufPa d.dmaBase dstPort txTail.toNat
    let replBuf ← Nat44.swapTxSlot txSlotPa tdPa pktLen srcBuf
    Nat44.refillRxSlot rxSlotPa rdPa replBuf
    Hal.mfence
    Hal.wr32 dTdtR nextTail
    IntelNic.portsRef.set (ps.set dstPort { d with
      txTail := nextTail
      txCachedTdh := tdh
      txPkts := d.txPkts + 1
      txBytes := d.txBytes + pktLen.toUInt64 } hd)
    return true
  let srcBuf ← Nat44.takeRxSlot rxSlotPa
  Nat44.refillRxSlot rxSlotPa rdPa srcBuf
  return false

/-- Off-loop zero-copy reverse NAT44 + TX swap for secondary LAN ports (`outLanPort != primLan`). -/
private def txSwapInboundToPort (outLanPort : Nat) (rxSlotPa rdPa : UInt64) (rawLen pktLen : UInt32)
    (proto : UInt8) (oldTtlWord : UInt16) (wanIp origSrcIp : UInt32)
    (natPort origSrcPort : UInt16) (clientMac48 : UInt64) : BaseIO Bool := do
  let ps ← IntelNic.portsRef.get
  if hl : outLanPort < ps.size then
    let d := ps[outLanPort]
    if !d.initialized || !d.linkUp then
      let srcBuf ← Nat44.takeRxSlot rxSlotPa
      Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      return false
    let mask := IntelNic.ringEntries - 1
    let dBar := d.nic.bar0Pa
    let dTdhR := dBar + IntelNic.tdhOff d.nic.family
    let dTdtR := dBar + IntelNic.tdtOff d.nic.family
    let txTail := d.txTail &&& mask
    let nextTail := (txTail + 1) &&& mask
    let mut tdh := d.txCachedTdh &&& mask
    if nextTail == tdh then
      for _ in [:200] do
        tdh := (← Hal.rd32 dTdhR) &&& mask
        if nextTail != tdh then break
        Hal.pause
    let tdPa := IntelNic.txRingPa d.dmaBase outLanPort + txTail.toUInt64 * IntelNic.descStride
    let mut wb ← Hal.rd32 (tdPa + 12)
    if (wb &&& 0x1) == 0 then
      for _ in [:200] do
        wb ← Hal.rd32 (tdPa + 12)
        if (wb &&& 0x1) != 0 then break
        Hal.pause
    let srcBuf ← Nat44.takeRxSlot rxSlotPa
    if nextTail == tdh || (wb &&& 0x1) == 0 then
      Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      IntelNic.portsRef.set (ps.set outLanPort { d with txCachedTdh := tdh, txDrops := d.txDrops + 1 } hl)
      return false
    let pktSlice := srcBuf.asSlice pktLen
    if rawLen < 60 then
      pktSlice.zeroRange rawLen (60 - rawLen)
    Nat44.applyInboundNatDma pktSlice proto oldTtlWord wanIp origSrcIp natPort origSrcPort clientMac48
    Nat44.wrMacSlice pktSlice 6 (Nat44.packMacLo d.mac) (Nat44.packMacHi d.mac)
    let txSlotPa := IntelNic.txSlotBufPa d.dmaBase outLanPort txTail.toNat
    let replBuf ← Nat44.swapTxSlot txSlotPa tdPa pktLen srcBuf
    Nat44.refillRxSlot rxSlotPa rdPa replBuf
    Hal.mfence
    Hal.wr32 dTdtR nextTail
    IntelNic.portsRef.set (ps.set outLanPort { d with
      txTail := nextTail
      txCachedTdh := tdh
      txPkts := d.txPkts + 1
      txBytes := d.txBytes + pktLen.toUInt64 } hl)
    return true
  let srcBuf ← Nat44.takeRxSlot rxSlotPa
  Nat44.refillRxSlot rxSlotPa rdPa srcBuf
  return false

/-- Pass 1 of `pollFastPath`: active LAN port (scalar-only loop state, zero `Array PortState` in loop).
    Returns unboxed `(totalPkts, totalBytes, natOutDelta, natFlowDelta, lanSwDelta)`. -/
private def pollLanPortFast (srcPort : Nat)
    (dmaBase tblPa nowMs : UInt64) (actLanMask lanIp lanNetmask lanNet : UInt32)
    (wanIdx : Nat) (wanReady : Bool) (wanIp wanSrcLo : UInt32) (wanSrcHi : UInt16)
    (gwDstLo : UInt32) (gwDstHi : UInt16) (burstLim : Nat)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let ps ← IntelNic.portsRef.get
  if hs : srcPort < ps.size then
    let s := ps[srcPort]
    if !s.initialized || !s.linkUp then return (0, 0, 0, 0, 0)
    let mask := IntelNic.ringEntries - 1
    let sBar := s.nic.bar0Pa
    let sRdtR := sBar + IntelNic.rdtOff s.nic.family
    let sRBase := IntelNic.rxRingPa dmaBase srcPort
    let sRxSlotBase := IntelNic.rxSlotBufPa dmaBase srcPort 0
    -- Hoist active WAN TX ring scalars once before the loop
    let (wValid, wTBase, wTxSlotBase, wTdhR, wTdtR, wTailInit, wTdhInit) :
        (Bool × UInt64 × UInt64 × UInt64 × UInt64 × UInt32 × UInt32) :=
      if wanReady then
        if hw : wanIdx < ps.size then
          let w := ps[wanIdx]
          if w.initialized && w.linkUp then
            (true,
             IntelNic.txRingPa dmaBase wanIdx,
             IntelNic.txSlotBufPa dmaBase wanIdx 0,
             w.nic.bar0Pa + IntelNic.tdhOff w.nic.family,
             w.nic.bar0Pa + IntelNic.tdtOff w.nic.family,
             w.txTail &&& mask,
             w.txCachedTdh &&& mask)
          else (false, 0, 0, 0, 0, 0, 0)
        else (false, 0, 0, 0, 0, 0, 0)
      else (false, 0, 0, 0, 0, 0, 0)

    let mut rxCur := s.rxCur &&& mask
    let mut rxDrained : UInt64 := 0
    let mut rxBytesAcc : UInt64 := 0
    let mut lastRdt : UInt32 := 0
    let mut wTxTail := wTailInit
    let mut wTdh := wTdhInit
    let mut wBatchTx : UInt32 := 0
    let mut wTxPkts : UInt64 := 0
    let mut wTxBytes : UInt64 := 0
    let mut wTxDrops : UInt64 := 0
    let mut totalPkts : UInt64 := 0
    let mut totalBytes : UInt64 := 0
    let mut natOutDelta : UInt64 := 0
    let mut natFlowDelta : UInt64 := 0
    let mut lanSwDelta : UInt64 := 0

    for _ in [:burstLim] do
      let rdPa := sRBase + rxCur.toUInt64 * IntelNic.descStride
      let status ← Hal.rd32 (rdPa + 8)
      if (status &&& 0x1) == 0 then break
      let rawLen := (← Hal.rd32 (rdPa + 12)) &&& 0xFFFF
      if rawLen < 42 || rawLen > 1536 then break
      let rxSlotPa := sRxSlotBase + rxCur.toUInt64 * 8
      let peekPa ← Hal.rd64 rxSlotPa
      let peek := MutByteSlice.fromRawAddr peekPa rawLen
      let ethType ← peek.getU16BE 12
      if ethType != 0x0800 then break
      let verIhl ← peek.getU8 14
      if verIhl != 0x45 then break
      let fragOff ← peek.getU16BE 20
      if (fragOff &&& 0x3FFF) != 0 then break
      let proto ← peek.getU8 23
      let dstIp ← peek.getU32BE 30
      if dstIp == lanIp || dstIp == 0xFFFFFFFF || (dstIp >>> 28) >= 14 then break
      if proto == 17 then
        let sp ← peek.getU16BE 34
        let dp ← peek.getU16BE 36
        if sp == 68 && dp == 67 then break -- LAN DHCP client request
      let pktLen := if rawLen < 60 then 60 else rawLen
      if (dstIp &&& lanNetmask) == lanNet then
        -- Intra-LAN unicast zero-copy FDB switch (off-loop helper keeps loop 100% scalar)
        let sa48 ← IntelNic.readMac48Pa (peekPa + 6)
        let da48 ← IntelNic.readMac48Pa peekPa
        IntelNic.fdbLearnMac48 dmaBase sa48 srcPort
        let outMask ← IntelNic.fdbLookupDestMask dmaBase da48 actLanMask srcPort
        if rawLen >= 60 && outMask != 0 && (outMask &&& (outMask - 1)) == 0 then
          let dstPort := IntelNic.singleBitPort outMask
          if dstPort != srcPort && (!wValid || dstPort != wanIdx) then
            if ← txSwapToPortImmediate dstPort rxSlotPa rdPa pktLen then
              lanSwDelta := lanSwDelta + 1
              totalPkts := totalPkts + 1
              totalBytes := totalBytes + pktLen.toUInt64
          else break
        else break
      else
        -- Routed LAN -> WAN outbound NAT44 (100% scalar fast path)
        if !wValid || (proto != 6 && proto != 17 && proto != 1) then break
        if proto == 6 && rawLen < 54 then break
        if proto == 1 && (← peek.getU8 34) != 8 then break
        let sa48 ← IntelNic.readMac48Pa (peekPa + 6)
        IntelNic.fdbLearnMac48 dmaBase sa48 srcPort
        let nextTail := (wTxTail + 1) &&& mask
        if nextTail == wTdh then
          if wBatchTx > 0 then
            Hal.mfence
            Hal.wr32 wTdtR wTxTail
            wBatchTx := 0
          for _ in [:200] do
            wTdh := (← Hal.rd32 wTdhR) &&& mask
            if nextTail != wTdh then break
            Hal.pause
        let tdPa := wTBase + wTxTail.toUInt64 * IntelNic.descStride
        let mut wb ← Hal.rd32 (tdPa + 12)
        if (wb &&& 0x1) == 0 then
          if wBatchTx > 0 then
            Hal.mfence
            Hal.wr32 wTdtR wTxTail
            wBatchTx := 0
          for _ in [:200] do
            wb ← Hal.rd32 (tdPa + 12)
            if (wb &&& 0x1) != 0 then break
            Hal.pause
        let srcBuf ← Nat44.takeRxSlot rxSlotPa
        if nextTail == wTdh || (wb &&& 0x1) == 0 then
          wTxDrops := wTxDrops + 1
          Nat44.refillRxSlot rxSlotPa rdPa srcBuf
        else
          let pktSlice := srcBuf.asSlice pktLen
          if rawLen < 60 then
            pktSlice.zeroRange rawLen (60 - rawLen)
          if proto == 6 && ((← pktSlice.getU8 47) &&& 0x12) == 0x02 then
            WanProbe.noteLanSyn wanIdx nowMs
          let (ok, isNew) ←
            Nat44.natOutboundDma tblPa pktSlice srcPort wanIdx wanSrcLo wanSrcHi gwDstLo gwDstHi wanIp nowMs
          if ok then
            if isNew then natFlowDelta := natFlowDelta + 1
            let txSlotPa := wTxSlotBase + wTxTail.toUInt64 * 8
            let replBuf ← Nat44.swapTxSlot txSlotPa tdPa pktLen srcBuf
            Nat44.refillRxSlot rxSlotPa rdPa replBuf
            wTxTail := nextTail
            wTxPkts := wTxPkts + 1
            wTxBytes := wTxBytes + pktLen.toUInt64
            natOutDelta := natOutDelta + 1
            totalPkts := totalPkts + 1
            totalBytes := totalBytes + pktLen.toUInt64
            wBatchTx := wBatchTx + 1
            if wBatchTx >= 32 then
              Hal.mfence
              Hal.wr32 wTdtR wTxTail
              wBatchTx := 0
          else
            Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      rxBytesAcc := rxBytesAcc + pktLen.toUInt64
      lastRdt := rxCur
      rxCur := (rxCur + 1) &&& mask
      rxDrained := rxDrained + 1

    if rxDrained > 0 || wBatchTx > 0 then
      Hal.mfence
      if rxDrained > 0 then
        Hal.wr32 sRdtR lastRdt
      if wBatchTx > 0 then
        Hal.wr32 wTdtR wTxTail
      IntelNic.portsRef.modify fun arr =>
        let a1 :=
          if h1 : srcPort < arr.size then
            let p := arr[srcPort]
            arr.set srcPort { p with
              rxCur := rxCur
              rxPkts := p.rxPkts + rxDrained
              rxBytes := p.rxBytes + rxBytesAcc } h1
          else arr
        if wValid && (wTxPkts > 0 || wTxDrops > 0) then
          if h2 : wanIdx < a1.size then
            let w := a1[wanIdx]
            a1.set wanIdx { w with
              txTail := wTxTail
              txCachedTdh := wTdh
              txPkts := w.txPkts + wTxPkts
              txBytes := w.txBytes + wTxBytes
              txDrops := w.txDrops + wTxDrops } h2
          else a1
        else a1
    return (totalPkts, totalBytes, natOutDelta, natFlowDelta, lanSwDelta)
  return (0, 0, 0, 0, 0)

/-- Pass 2 of `pollFastPath`: active WAN port (scalar-only loop state, zero `Array PortState` in loop).
    Returns unboxed `(totalPkts, totalBytes, natInDelta, fwDropDelta)`. -/
private def pollWanPortFast (wanIdx : Nat)
    (dmaBase tblPa nowMs : UInt64) (actLanMask wanIp : UInt32) (burstLim : Nat)
    : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  let ps ← IntelNic.portsRef.get
  let primLan := IntelNic.singleBitPort actLanMask
  if hw : wanIdx < ps.size then
    let wPort := ps[wanIdx]
    if !wPort.initialized || !wPort.linkUp then return (0, 0, 0, 0)
    let mask := IntelNic.ringEntries - 1
    let wBar := wPort.nic.bar0Pa
    let wRdtR := wBar + IntelNic.rdtOff wPort.nic.family
    let wRBase := IntelNic.rxRingPa dmaBase wanIdx
    let wRxSlotBase := IntelNic.rxSlotBufPa dmaBase wanIdx 0
    let natEnd : UInt16 := Nat44.natPortBase + Nat44.liveTableSlots.toUInt16
    -- Hoist primary LAN port TX ring scalars once before the loop
    let (lValid, lTBase, lTxSlotBase, lTdhR, lTdtR, lMacLo, lMacHi, lTailInit, lTdhInit) :
        (Bool × UInt64 × UInt64 × UInt64 × UInt64 × UInt32 × UInt16 × UInt32 × UInt32) :=
      if hl : primLan < ps.size then
        let l := ps[primLan]
        if l.initialized && l.linkUp && primLan != wanIdx then
          (true,
           IntelNic.txRingPa dmaBase primLan,
           IntelNic.txSlotBufPa dmaBase primLan 0,
           l.nic.bar0Pa + IntelNic.tdhOff l.nic.family,
           l.nic.bar0Pa + IntelNic.tdtOff l.nic.family,
           Nat44.packMacLo l.mac,
           Nat44.packMacHi l.mac,
           l.txTail &&& mask,
           l.txCachedTdh &&& mask)
        else (false, 0, 0, 0, 0, 0, 0, 0, 0)
      else (false, 0, 0, 0, 0, 0, 0, 0, 0)

    let mut rxCur := wPort.rxCur &&& mask
    let mut rxDrained : UInt64 := 0
    let mut rxBytesAcc : UInt64 := 0
    let mut lastRdt : UInt32 := 0
    let mut lTxTail := lTailInit
    let mut lTdh := lTdhInit
    let mut lBatchTx : UInt32 := 0
    let mut lTxPkts : UInt64 := 0
    let mut lTxBytes : UInt64 := 0
    let mut lTxDrops : UInt64 := 0
    let mut totalPkts : UInt64 := 0
    let mut totalBytes : UInt64 := 0
    let mut natInDelta : UInt64 := 0
    let mut fwDropDelta : UInt64 := 0

    for _ in [:burstLim] do
      let rdPa := wRBase + rxCur.toUInt64 * IntelNic.descStride
      let status ← Hal.rd32 (rdPa + 8)
      if (status &&& 0x1) == 0 then break
      let rawLen := (← Hal.rd32 (rdPa + 12)) &&& 0xFFFF
      if rawLen < 42 || rawLen > 1536 then break
      let rxSlotPa := wRxSlotBase + rxCur.toUInt64 * 8
      let peekPa ← Hal.rd64 rxSlotPa
      let peek := MutByteSlice.fromRawAddr peekPa rawLen
      let ethType ← peek.getU16BE 12
      if ethType != 0x0800 then break
      let verIhl ← peek.getU8 14
      if verIhl != 0x45 then break
      let fragOff ← peek.getU16BE 20
      if (fragOff &&& 0x3FFF) != 0 then break
      let oldTtlWord ← peek.getU16BE 22
      let ttl := (oldTtlWord >>> 8).toUInt8
      if ttl <= 1 then break
      let proto := (oldTtlWord &&& 0xFF).toUInt8
      let dstIp ← peek.getU32BE 30
      if dstIp != wanIp then break
      if proto == 6 && rawLen < 54 then break
      if proto != 6 && proto != 17 && proto != 1 then break
      if proto == 1 && (← peek.getU8 34) != 0 then break
      let natPort : UInt16 ← if proto == 1 then peek.getU16BE 38 else peek.getU16BE 36
      -- Disjointness gate: leave ARP/DHCP/DnsProxy/WanProbe/ICMP probes/:5112 mgmt for slow path
      if natPort < Nat44.natPortBase || natPort >= natEnd then break
      let pktLen := if rawLen < 60 then 60 else rawLen
      let remoteIp ← peek.getU32BE 26
      let remotePort : UInt16 ← if proto == 1 then pure 0 else peek.getU16BE 34
      let isSynAck := proto == 6 && ((← peek.getU8 47) &&& 0x12) == 0x12
      -- Single O(1) reverse NAT44 lookup (no double read, no double counter increment)
      let (found, origSrcIp, origSrcPort, outLanPortU32, clientMac48) ←
        Nat44.lookupReverseLiveNatDma tblPa wanIdx wanIp proto natPort remoteIp remotePort pktLen.toUInt64 nowMs
      if found then
        let outLanPort := outLanPortU32.toNat
        if outLanPort == primLan && lValid then
          let nextTail := (lTxTail + 1) &&& mask
          if nextTail == lTdh then
            if lBatchTx > 0 then
              Hal.mfence
              Hal.wr32 lTdtR lTxTail
              lBatchTx := 0
            for _ in [:200] do
              lTdh := (← Hal.rd32 lTdhR) &&& mask
              if nextTail != lTdh then break
              Hal.pause
          let tdPa := lTBase + lTxTail.toUInt64 * IntelNic.descStride
          let mut wb ← Hal.rd32 (tdPa + 12)
          if (wb &&& 0x1) == 0 then
            if lBatchTx > 0 then
              Hal.mfence
              Hal.wr32 lTdtR lTxTail
              lBatchTx := 0
            for _ in [:200] do
              wb ← Hal.rd32 (tdPa + 12)
              if (wb &&& 0x1) != 0 then break
              Hal.pause
          let srcBuf ← Nat44.takeRxSlot rxSlotPa
          if nextTail == lTdh || (wb &&& 0x1) == 0 then
            lTxDrops := lTxDrops + 1
            Nat44.refillRxSlot rxSlotPa rdPa srcBuf
          else
            let pktSlice := srcBuf.asSlice pktLen
            if rawLen < 60 then
              pktSlice.zeroRange rawLen (60 - rawLen)
            if isSynAck then
              WanProbe.noteWanSynAck wanIdx
            Nat44.applyInboundNatDma pktSlice proto oldTtlWord wanIp origSrcIp natPort origSrcPort clientMac48
            Nat44.wrMacSlice pktSlice 6 lMacLo lMacHi
            let txSlotPa := lTxSlotBase + lTxTail.toUInt64 * 8
            let replBuf ← Nat44.swapTxSlot txSlotPa tdPa pktLen srcBuf
            Nat44.refillRxSlot rxSlotPa rdPa replBuf
            lTxTail := nextTail
            lTxPkts := lTxPkts + 1
            lTxBytes := lTxBytes + pktLen.toUInt64
            natInDelta := natInDelta + 1
            totalPkts := totalPkts + 1
            totalBytes := totalBytes + pktLen.toUInt64
            lBatchTx := lBatchTx + 1
            if lBatchTx >= 32 then
              Hal.mfence
              Hal.wr32 lTdtR lTxTail
              lBatchTx := 0
        else if outLanPort != wanIdx && (actLanMask &&& ((1 : UInt32) <<< outLanPort.toUInt32)) != 0 then
          if isSynAck then
            WanProbe.noteWanSynAck wanIdx
          if ← txSwapInboundToPort outLanPort rxSlotPa rdPa rawLen pktLen proto oldTtlWord
              wanIp origSrcIp natPort origSrcPort clientMac48 then
            natInDelta := natInDelta + 1
            totalPkts := totalPkts + 1
            totalBytes := totalBytes + pktLen.toUInt64
        else
          let srcBuf ← Nat44.takeRxSlot rxSlotPa
          fwDropDelta := fwDropDelta + 1
          Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      else
        let srcBuf ← Nat44.takeRxSlot rxSlotPa
        fwDropDelta := fwDropDelta + 1
        Nat44.refillRxSlot rxSlotPa rdPa srcBuf
      rxBytesAcc := rxBytesAcc + pktLen.toUInt64
      lastRdt := rxCur
      rxCur := (rxCur + 1) &&& mask
      rxDrained := rxDrained + 1

    if rxDrained > 0 || lBatchTx > 0 then
      Hal.mfence
      if rxDrained > 0 then
        Hal.wr32 wRdtR lastRdt
      if lBatchTx > 0 then
        Hal.wr32 lTdtR lTxTail
      IntelNic.portsRef.modify fun arr =>
        let a1 :=
          if h1 : wanIdx < arr.size then
            let w := arr[wanIdx]
            arr.set wanIdx { w with
              rxCur := rxCur
              rxPkts := w.rxPkts + rxDrained
              rxBytes := w.rxBytes + rxBytesAcc } h1
          else arr
        if lValid && (lTxPkts > 0 || lTxDrops > 0) then
          if h2 : primLan < a1.size then
            let l := a1[primLan]
            a1.set primLan { l with
              txTail := lTxTail
              txCachedTdh := lTdh
              txPkts := l.txPkts + lTxPkts
              txBytes := l.txBytes + lTxBytes
              txDrops := l.txDrops + lTxDrops } h2
          else a1
        else a1
    return (totalPkts, totalBytes, natInDelta, fwDropDelta)
  return (0, 0, 0, 0)

/-- Zero-copy DMA buffer-swap fast path for live `ROUTER ON` mode.
    - Pass 1 (LAN ports): intra-LAN unicast FDB switching + outbound LAN→WAN stateful NAT44
      (TCP, UDP, ICMP Echo Request) directly in-place on `MutByteSlice` with `@* DmaBuf`.
    - Pass 2 (active WAN port): inbound WAN→LAN reverse NAT44 (TCP, UDP, ICMP Echo Reply)
      + fast-path stateful firewall drop for `natPortBase ..< natPortBase + liveTableSlots`.
    - Leaves ARP, DHCP, DNS proxy (`53000..`), `WanProbe` (`53100..`), ICMP probes (`0x6100+p`),
      gateway `:5112` mgmt, IP options, fragments, broadcasts, and unknown unicast on RX rings
      for `NetControl.pollAllPorts` / `Router.handleFrame`.
    Returns `(totalPkts, totalBytes)`. -/
def pollFastPath (maxPktsPerPort : Nat := 128) : BaseIO (UInt64 × UInt64) := do
  let st ← routerRef.get
  if !st.enabled then return (0, 0)
  let ps ← IntelNic.portsRef.get
  let dmaBase ← Hal.dmaBase
  let nowMs ← Hal.timeMs
  let tblPa := Nat44.liveTablePa dmaBase
  let burstLim : Nat := min maxPktsPerPort (IntelNic.ringEntries.toNat / 2)
  let actLanMask := IntelNic.activeBridgeMask ps st.lanMask
  let lanNet := st.lanIp &&& st.lanNetmask

  let (wanIdx, wanReady, wanIp, wanSrcLo, wanSrcHi, gwDstLo, gwDstHi) :
      (Nat × Bool × UInt32 × UInt32 × UInt16 × UInt32 × UInt16) :=
    match st.activeWan with
    | some aw =>
      if aw < ps.size && aw < st.wans.size then
        let w := st.wans[aw]!
        let p := ps[aw]!
        let ok := w.enabled && p.initialized && p.linkUp && w.ip != 0 && w.gwMacValid && w.gwMac.size >= 6
        if ok then
          (aw, true, w.ip, Nat44.packMacLo p.mac, Nat44.packMacHi p.mac,
           Nat44.packMacLo w.gwMac, Nat44.packMacHi w.gwMac)
        else (aw, false, 0, 0, 0, 0, 0)
      else (0, false, 0, 0, 0, 0, 0)
    | none => (0, false, 0, 0, 0, 0, 0)

  let mut totalPkts : UInt64 := 0
  let mut totalBytes : UInt64 := 0
  let mut natOutDelta : UInt64 := 0
  let mut natInDelta : UInt64 := 0
  let mut natFlowDelta : UInt64 := 0
  let mut fwDropDelta : UInt64 := 0
  let mut lanSwDelta : UInt64 := 0

  for srcPort in [:ps.size] do
    if (actLanMask &&& ((1 : UInt32) <<< srcPort.toUInt32)) != 0 then
      let (p, b, no, nf, ls) ←
        pollLanPortFast srcPort dmaBase tblPa nowMs actLanMask st.lanIp st.lanNetmask lanNet
          wanIdx wanReady wanIp wanSrcLo wanSrcHi gwDstLo gwDstHi burstLim
      totalPkts := totalPkts + p
      totalBytes := totalBytes + b
      natOutDelta := natOutDelta + no
      natFlowDelta := natFlowDelta + nf
      lanSwDelta := lanSwDelta + ls

  if wanReady && actLanMask != 0 then
    let (p, b, ni, fd) ←
      pollWanPortFast wanIdx dmaBase tblPa nowMs actLanMask wanIp burstLim
    totalPkts := totalPkts + p
    totalBytes := totalBytes + b
    natInDelta := natInDelta + ni
    fwDropDelta := fwDropDelta + fd

  if natOutDelta > 0 || natInDelta > 0 || natFlowDelta > 0 || fwDropDelta > 0 || lanSwDelta > 0 then
    routerRef.modify fun r => { r with
      natOutPkts := r.natOutPkts + natOutDelta
      natInPkts := r.natInPkts + natInDelta
      natFlows := r.natFlows + natFlowDelta
      fwDrops := r.fwDrops + fwDropDelta
      lanSwitchPkts := r.lanSwitchPkts + lanSwDelta }
  return (totalPkts, totalBytes)

/-! ## 8. Control Commands & Status Formatting -/

def setEnabled (on : Bool) : BaseIO String := do
  let st ← routerRef.get
  if on then
    let dmaBase ← Hal.dmaBase
    Nat44.flushLiveNatTable dmaBase
    routerRef.set { st with enabled := true }
    tick
    let rc ← saveConfigNvram
    return "ROUTER ON OK lan=" ++ ipv4Str st.lanIp ++ "/24 wan_mask=0x" ++ Hal.hexU32 st.wanMask ++
      " lan_mask=0x" ++ Hal.hexU32 st.lanMask ++ " " ++ nvramSuffix rc ++ "\n"
  else
    routerRef.set { st with enabled := false }
    let rc ← saveConfigNvram
    return "ROUTER OFF OK " ++ nvramSuffix rc ++ "\n"

def setLanIp (ip : UInt32) : BaseIO String := do
  let st ← routerRef.get
  routerRef.set { st with lanIp := ip, leases := #[] }
  let rc ← saveConfigNvram
  return "ROUTER LAN OK ip=" ++ ipv4Str ip ++ "/24 " ++ nvramSuffix rc ++ "\n"

def setProbeIp (ip : UInt32) : BaseIO String := do
  let st ← routerRef.get
  routerRef.set { st with probeTargetIp := ip }
  let rc ← saveConfigNvram
  return "ROUTER PROBE OK target=" ++ (if ip == 0 then "gateway" else ipv4Str ip) ++
    " " ++ nvramSuffix rc ++ "\n"

def setAllowWanMgmt (allow : Bool) (sessPortIdx : Nat := 999) (force : Bool := false) : BaseIO String := do
  let st ← routerRef.get
  if !allow && !force && st.enabled && isWanPort st sessPortIdx then
    return "ROUTER MGMT WAN ERR active_wan_mgmt_session\n"
  routerRef.set { st with allowWanMgmt := allow }
  let rc ← saveConfigNvram
  return "ROUTER MGMT WAN " ++ (if allow then "ON" else "OFF") ++ " OK " ++ nvramSuffix rc ++ "\n"

def setPortRole (portIdx : Nat) (role : String) (sessPortIdx : Nat) (sessLocalIp : UInt32)
    (force : Bool) : BaseIO String := do
  let st ← routerRef.get
  let ps ← IntelNic.getPorts
  if portIdx >= ps.size || portIdx >= IntelNic.maxPorts then
    return "ROUTER PORT ERR invalid_port\n"
  if role != "wan" && role != "lan" && role != "off" then
    return "ROUTER PORT ERR invalid_role\n"
  -- Anti-lockout guard on active :5112 management session port
  if !force && st.enabled && portIdx == sessPortIdx then
    if role == "off" then
      return "ROUTER PORT ERR active_mgmt_port\n"
    if sessLocalIp != st.lanIp && role != "wan" then
      return "ROUTER PORT ERR active_mgmt_port\n"
    if sessLocalIp == st.lanIp && role != "lan" then
      return "ROUTER PORT ERR active_mgmt_port\n"
  let bit : UInt32 := (1 : UInt32) <<< portIdx.toUInt32
  let mut wMask := st.wanMask &&& (~~~bit)
  let mut lMask := st.lanMask &&& (~~~bit)
  let mut newPrio : Array Nat := #[]
  for i in [:st.wanPrio.size] do
    let p := st.wanPrio[i]!
    if p != portIdx then newPrio := newPrio.push p
  let wBase : WanState := {
    enabled := role == "wan"
    dhcpMode := true
    dhcpXid := 0x61001000 + portIdx.toUInt32 * 0x101 }
  if role == "wan" then
    wMask := wMask ||| bit
    newPrio := newPrio.push portIdx
  else if role == "lan" then
    lMask := lMask ||| bit
  let nextActive :=
    if optNatEq st.activeWan (some portIdx) && role != "wan" then none else st.activeWan
  let dmaBase ← Hal.dmaBase
  Nat44.flushLiveNatTable dmaBase
  IntelNic.fdbClear dmaBase
  routerRef.set { st with
    wanMask := wMask
    lanMask := lMask
    wanPrio := newPrio
    activeWan := nextActive
    wans := st.wans.set! portIdx wBase }
  let nowMs ← Hal.timeMs
  applyWanSelection nowMs
  tick
  let rc ← saveConfigNvram
  return "ROUTER PORT OK port=" ++ Nat.repr portIdx ++ " role=" ++ role ++
    " wan_mask=0x" ++ Hal.hexU32 wMask ++ " lan_mask=0x" ++ Hal.hexU32 lMask ++
    " " ++ nvramSuffix rc ++ "\n"

def setWanPriority (prio : @& Array Nat) : BaseIO String := do
  let st ← routerRef.get
  if prio.size == 0 then
    return "ROUTER WANPRIO ERR empty\n"
  let containsNat (arr : @& Array Nat) (x : Nat) : Bool := Id.run do
    for j in [:arr.size] do
      if arr[j]! == x then return true
    return false
  let mut newPrio : Array Nat := #[]
  for i in [:prio.size] do
    let p := prio[i]!
    if !isWanPort st p then
      return "ROUTER WANPRIO ERR not_wan_port:" ++ Nat.repr p ++ "\n"
    if !containsNat newPrio p then
      newPrio := newPrio.push p
  for i in [:st.wanPrio.size] do
    let p := st.wanPrio[i]!
    if isWanPort st p && !containsNat newPrio p then
      newPrio := newPrio.push p
  for p in [:IntelNic.maxPorts] do
    if isWanPort st p && !containsNat newPrio p then
      newPrio := newPrio.push p
  let ps ← IntelNic.getPorts
  let nowMs ← Hal.timeMs
  let first := newPrio[0]!
  let firstUp := first < ps.size && ps[first]!.initialized && ps[first]!.linkUp
  let firstHealthy := wanTier st.wans[first]! firstUp == 2
  if firstHealthy && !optNatEq st.activeWan (some first) then
    let dmaBase ← Hal.dmaBase
    Nat44.flushLiveNatTable dmaBase
    let newFo := if st.activeWan.isSome then st.failoverCount + 1 else st.failoverCount
    routerRef.set { st with
      wanPrio := newPrio
      activeWan := some first
      failoverCount := newFo
      lastFailoverMs := nowMs
      lastFailoverReason := "prio_change" }
  else
    routerRef.set { st with wanPrio := newPrio }
    applyWanSelection nowMs
  let rc ← saveConfigNvram
  let mut pStr := ""
  for i in [:newPrio.size] do
    if i > 0 then pStr := pStr ++ ","
    pStr := pStr ++ Nat.repr newPrio[i]!
  return "ROUTER WANPRIO OK prio=" ++ pStr ++ " " ++ nvramSuffix rc ++ "\n"

def setPortSfpMode (portIdx : Nat) (modeStr : String) : BaseIO String := do
  let ps ← IntelNic.getPorts
  if portIdx >= ps.size || portIdx >= IntelNic.maxPorts then
    return "ROUTER SFP ERR invalid_port\n"
  if ps[portIdx]!.nic.family != .ixgbe then
    return "ROUTER SFP ERR not_sfp_port\n"
  match parseSfpModeStr modeStr with
  | none => return "ROUTER SFP ERR invalid_mode\n"
  | some m =>
    let _ ← IntelNic.ixgbeSetupSfi portIdx m.toUInt32
    let st1 ← routerRef.get
    routerRef.set { st1 with sfpModes := st1.sfpModes.set! portIdx m }
    let rc ← saveConfigNvram
    let linkStr ← match ← IntelNic.getPort? portIdx with
      | some p => pure ("link=" ++ (if p.linkUp then "up" else "down") ++ " speed=" ++ Nat.repr p.speedMbps.toNat)
      | none => pure "link=down speed=0"
    return "ROUTER SFP OK port=" ++ Nat.repr portIdx ++ " mode=" ++ sfpModeName m ++
      " " ++ linkStr ++ " " ++ nvramSuffix rc ++ "\n"

def resetConfigNvram : BaseIO String := do
  let st ← routerRef.get
  let ps ← IntelNic.getPorts
  let clearRc ← Hal.uefiClearRouterCfg
  let dmaBase ← Hal.dmaBase
  Nat44.flushLiveNatTable dmaBase
  IntelNic.fdbClear dmaBase
  routerRef.set (makeDefaultState st.isQemu ps.size)
  if (← routerRef.get).enabled then
    tick
  let clrStr := if clearRc == 0 then "cleared" else "err:" ++ Nat.repr clearRc.toNat
  return "ROUTER RESET OK nvram=" ++ clrStr ++ "\n"

def setWanStatic (portIdx : Nat) (ip mask gw dns : UInt32) : BaseIO String := do
  let st ← routerRef.get
  if !isWanPort st portIdx then
    return "ROUTER WANSTATIC ERR not a WAN port\n"
  let w := st.wans[portIdx]!
  let w' := { w with
    dhcpMode := false
    dhcpBound := false
    ip := ip
    netmask := mask
    gwIp := gw
    dnsIp := if dns != 0 then dns else defaultFallbackDns
    gwMac := ByteArray.empty
    gwMacValid := false
    probeOk := false
    probeConsecOk := 0
    probeConsecFail := 0
    lastArpTxMs := 0
    lastProbeTxMs := 0 }
  routerRef.set { st with wans := st.wans.set! portIdx w' }
  tick
  let rc ← saveConfigNvram
  return "ROUTER WANSTATIC OK port=" ++ Nat.repr portIdx ++
    " ip=" ++ ipv4Str ip ++ " gw=" ++ ipv4Str gw ++ " " ++ nvramSuffix rc ++ "\n"

def setWanDhcp (portIdx : Nat) : BaseIO String := do
  let st ← routerRef.get
  if !isWanPort st portIdx then
    return "ROUTER WANDHCP ERR not a WAN port\n"
  let w := st.wans[portIdx]!
  let w' := { w with
    dhcpMode := true
    dhcpBound := false
    ip := 0, netmask := 0, gwIp := 0, dnsIp := 0
    gwMac := ByteArray.empty, gwMacValid := false
    probeOk := false, probeConsecOk := 0, probeConsecFail := 0
    lastDhcpTxMs := 0 }
  routerRef.set { st with wans := st.wans.set! portIdx w' }
  tick
  let rc ← saveConfigNvram
  return "ROUTER WANDHCP OK port=" ++ Nat.repr portIdx ++ " " ++ nvramSuffix rc ++ "\n"

/-- Forces failover to the next available WAN port (for live testing) or re-evaluates health. -/
def forceFailover : BaseIO String := do
  let st ← routerRef.get
  let ps ← IntelNic.getPorts
  let nowMs ← Hal.timeMs
  let mut nextCand : Option Nat := none
  for i in [:st.wanPrio.size] do
    let p := st.wanPrio[i]!
    if !optNatEq st.activeWan (some p) && p < ps.size && p < st.wans.size then
      let up := ps[p]!.initialized && ps[p]!.linkUp
      if wanTier st.wans[p]! up >= 1 && nextCand.isNone then
        nextCand := some p
  match nextCand with
  | some p =>
    let dmaBase ← Hal.dmaBase
    Nat44.flushLiveNatTable dmaBase
    routerRef.set { st with
      activeWan := some p
      failoverCount := st.failoverCount + 1
      lastFailoverMs := nowMs
      lastFailoverReason := "manual" }
    return "ROUTER FAILOVER OK active_wan=" ++ Nat.repr p ++ "\n"
  | none =>
    applyWanSelection nowMs
    let st1 ← routerRef.get
    let curStr := match st1.activeWan with | some p => Nat.repr p | none => "none"
    return "ROUTER FAILOVER OK no_standby active_wan=" ++ curStr ++ "\n"

def activeWanIp : BaseIO UInt32 := do
  let st ← routerRef.get
  match st.activeWan with
  | some p => if p < st.wans.size then pure st.wans[p]!.ip else pure 0
  | none => pure 0

def compactSummary : BaseIO String := do
  let st ← routerRef.get
  if !st.enabled then return ""
  let awStr := match st.activeWan with | some p => Nat.repr p | none => "none"
  let awIp ← activeWanIp
  return "ROUTER(wan=" ++ awStr ++ "/" ++ ipv4Str awIp ++
    " lan=" ++ ipv4Str st.lanIp ++
    " leases=" ++ Nat.repr st.leases.size ++
    " nat=" ++ Nat.repr st.natOutPkts.toNat ++ "/" ++ Nat.repr st.natInPkts.toNat ++
    " fw_drop=" ++ Nat.repr st.fwDrops.toNat ++
    " fo=" ++ Nat.repr st.failoverCount.toNat ++ ")"

def formatStatus : BaseIO String := do
  let st ← routerRef.get
  let ps ← IntelNic.getPorts
  let nowMs ← Hal.timeMs
  let dmaBase ← Hal.dmaBase
  let actFlows ← if st.enabled && dmaBase != 0 then Nat44.countActiveLiveFlows (Nat44.liveTablePa dmaBase) nowMs else pure 0
  let awStr := match st.activeWan with | some p => Nat.repr p | none => "none"
  let pTarget := if st.probeTargetIp == 0 then "gateway" else ipv4Str st.probeTargetIp
  let mut out :=
    "SILO6100 ROUTER mode=" ++ (if st.enabled then "ROUTER" else "BRIDGE") ++
    " active_wan=" ++ awStr ++
    " failovers=" ++ Nat.repr st.failoverCount.toNat ++
    " (" ++ st.lastFailoverReason ++ ")" ++
    " probe=" ++ pTarget ++
    " wan_mgmt=" ++ (if st.allowWanMgmt then "ON" else "OFF") ++ "\n" ++
    "LAN gw=" ++ ipv4Str st.lanIp ++ "/24 mask=0x" ++ Hal.hexU32 st.lanMask ++
    " dhcp_leases=" ++ Nat.repr st.leases.size ++
    " offers=" ++ Nat.repr st.dhcpOffers.toNat ++
    " acks=" ++ Nat.repr st.dhcpAcks.toNat ++
    " arp=" ++ Nat.repr st.lanArp.size ++
    " switched=" ++ Nat.repr st.lanSwitchPkts.toNat ++ "\n" ++
    "NAT44 active_flows=" ++ Nat.repr actFlows ++
    " total_flows=" ++ Nat.repr st.natFlows.toNat ++
    " out_pkts=" ++ Nat.repr st.natOutPkts.toNat ++
    " in_pkts=" ++ Nat.repr st.natInPkts.toNat ++
    " fw_drops=" ++ Nat.repr st.fwDrops.toNat ++
    " no_wan_drops=" ++ Nat.repr st.noWanDrops.toNat ++ "\n" ++
    "WAN PORT LABEL      MODE   LINK STATE    IP              GW              DNS             RTT   FAILS\n"
  for idx in [:st.wanPrio.size] do
    let p := st.wanPrio[idx]!
    if p < ps.size && p < st.wans.size then
      let nic := ps[p]!
      let w := st.wans[p]!
      let pr ← WanProbe.getPortProbe p
      let (isDeg, degReason) := WanProbe.evaluateWanDegrade pr st.policy st.isQemu nowMs
      let up := nic.initialized && nic.linkUp
      let tier := wanTier4 w up isDeg
      let stateStr :=
        if tier == 3 then "HEALTHY"
        else if tier == 2 then "DEGRADED"
        else if tier == 1 then "GW_OK"
        else if !up then "DOWN"
        else if w.ip == 0 then "DHCP"
        else "ARP"
      let star := if optNatEq st.activeWan (some p) then "*" else " "
      let rttStr := if w.probeOk then Nat.repr (w.rttUs.toNat / 1000) ++ "ms" else "-"
      let bwStr := if pr.bwDownKbps > 0 then Nat.repr (pr.bwDownKbps.toNat / 1000) ++ "M"
        else if pr.bwSkippedBusy then "busy" else "-"
      out := out ++
        star ++ padRight (Nat.repr p) 3 ++ " " ++
        padRight (IntelNic.faceplateName nic.nic p) 11 ++
        padRight (if w.dhcpMode then "DHCP" else "STATIC") 7 ++
        padRight (if up then "UP" else "DOWN") 5 ++
        padRight stateStr 9 ++
        padRight (if w.ip != 0 then ipv4Str w.ip else "-") 16 ++
        padRight (if w.gwIp != 0 then ipv4Str w.gwIp else "-") 16 ++
        padRight (if w.dnsIp != 0 then ipv4Str w.dnsIp else "-") 16 ++
        padRight rttStr 6 ++
        padRight (Nat.repr w.probeConsecFail.toNat) 6 ++
        "bw=" ++ bwStr ++
        " rx=" ++ Nat.repr pr.rxKbps.toNat ++ "k tx=" ++ Nat.repr pr.txKbps.toNat ++ "k" ++
        " loss=" ++ Nat.repr pr.icmpLossPct.toNat ++ "%" ++
        (if isDeg then " deg=" ++ degReason else "") ++ "\n"
  return out

def setDnsConfig (useIsp : Bool) (dns1 dns2 : UInt32) : BaseIO String := do
  let st ← routerRef.get
  let p := st.policy
  let pol' := { p with
    dnsUseWanIsp := useIsp
    dnsPrimaryIp := if dns1 != 0 then dns1 else p.dnsPrimaryIp
    dnsSecondaryIp := if dns2 != 0 then dns2 else p.dnsSecondaryIp }
  routerRef.set { st with policy := pol' }
  let rc ← saveConfigNvram
  if useIsp then
    return "ROUTER DNS OK mode=isp " ++ nvramSuffix rc ++ "\n"
  else
    return "ROUTER DNS OK mode=custom d1=" ++ ipv4Str pol'.dnsPrimaryIp ++
      " d2=" ++ ipv4Str pol'.dnsSecondaryIp ++ " " ++ nvramSuffix rc ++ "\n"

def setHealthPolicy (minBwKbps maxRttInflateMs maxLossPct idleGateKbps bwIntervalSec bwChunkKiB : UInt32)
    (degradeFailover : Bool) : BaseIO String := do
  let st ← routerRef.get
  let p := st.policy
  let pol' := { p with
    minBwKbps := minBwKbps
    maxRttInflateMs := maxRttInflateMs
    maxLossPct := min maxLossPct 100
    idleGateKbps := idleGateKbps
    bwIntervalSec := if bwIntervalSec < 15 then 15 else bwIntervalSec
    bwChunkKiB := if bwChunkKiB < 16 then 16 else if bwChunkKiB > 512 then 512 else bwChunkKiB
    degradeFailover := degradeFailover }
  routerRef.set { st with policy := pol' }
  let nowMs ← Hal.timeMs
  applyWanSelection nowMs
  let rc ← saveConfigNvram
  return "ROUTER POLICY OK min_bw=" ++ Nat.repr pol'.minBwKbps.toNat ++
    " inflate=" ++ Nat.repr pol'.maxRttInflateMs.toNat ++
    " loss=" ++ Nat.repr pol'.maxLossPct.toNat ++
    " idle=" ++ Nat.repr pol'.idleGateKbps.toNat ++
    " int=" ++ Nat.repr pol'.bwIntervalSec.toNat ++
    " deg_fo=" ++ (if pol'.degradeFailover then "1" else "0") ++
    " " ++ nvramSuffix rc ++ "\n"

def triggerBwProbe (portIdx : Nat) : BaseIO String := do
  let st ← routerRef.get
  if !isWanPort st portIdx then
    return "ROUTER BWPROBE ERR not_wan_port\n"
  WanProbe.requestBwProbe portIdx
  tick
  return "ROUTER BWPROBE OK port=" ++ Nat.repr portIdx ++ "\n"

def setClientHint (portIdx : Nat) (stateStr reason : String) : BaseIO String := do
  let st ← routerRef.get
  if !isWanPort st portIdx then
    return "ROUTER HINT ERR not_wan_port\n"
  let code : UInt8 :=
    if stateStr == "ok" || stateStr == "clear" then 0
    else if stateStr == "degraded" then 1
    else if stateStr == "down" then 2
    else 255
  if code == 255 then
    return "ROUTER HINT ERR invalid_state\n"
  let nowMs ← Hal.timeMs
  WanProbe.setClientHint portIdx code reason nowMs
  applyWanSelection nowMs
  return "ROUTER HINT OK port=" ++ Nat.repr portIdx ++ " state=" ++ stateStr ++ "\n"

def formatJson : BaseIO String := do
  let st ← routerRef.get
  let ps ← IntelNic.getPorts
  let nowMs ← Hal.timeMs
  let dmaBase ← Hal.dmaBase
  let actFlows ← if st.enabled && dmaBase != 0 then Nat44.countActiveLiveFlows (Nat44.liveTablePa dmaBase) nowMs else pure 0
  let (dqTotal, dqHits, dqTo, dqConsec) ← DnsProxy.getStats
  let awStr := match st.activeWan with | some p => Nat.repr p | none => "-1"
  let mut prioJs := "["
  for i in [:st.wanPrio.size] do
    if i > 0 then prioJs := prioJs ++ ","
    prioJs := prioJs ++ Nat.repr st.wanPrio[i]!
  prioJs := prioJs ++ "]"
  let mut portsJs := "["
  for p in [:min ps.size IntelNic.maxPorts] do
    if p > 0 then portsJs := portsJs ++ ","
    let nic := ps[p]!
    let w := st.wans[p]!
    let pr ← WanProbe.getPortProbe p
    let (isDeg, degReason) := WanProbe.evaluateWanDegrade pr st.policy st.isQemu nowMs
    let up := nic.initialized && nic.linkUp
    let isSfp := nic.nic.deviceId == 0x15C4
    let roleStr := if isWanPort st p then "wan" else if isLanPort st p then "lan" else "off"
    let tier := wanTier4 w up isDeg
    let wState :=
      if roleStr != "wan" then ""
      else if tier == 3 then "HEALTHY"
      else if tier == 2 then "DEGRADED"
      else if tier == 1 then "GW_OK"
      else if !up then "DOWN"
      else if w.ip == 0 then "DHCP"
      else "ARP"
    let rttMs := if w.probeOk then w.rttUs.toNat / 1000 else 0
    let bwAgeS := if pr.bwLastMs > 0 && nowMs >= pr.bwLastMs then (nowMs - pr.bwLastMs) / 1000 else 0
    let isAct := optNatEq st.activeWan (some p)
    let hintStr := WanProbe.hintName pr.hintState pr.hintExpMs nowMs
    portsJs := portsJs ++
      "{\"idx\":" ++ Nat.repr p ++
      ",\"label\":\"" ++ IntelNic.faceplateName nic.nic p ++ "\"" ++
      ",\"family\":\"" ++ nic.nic.family.label ++ "\"" ++
      ",\"is_sfp\":" ++ (if isSfp then "true" else "false") ++
      ",\"sfp_mode\":\"" ++ sfpModeName st.sfpModes[p]! ++ "\"" ++
      ",\"role\":\"" ++ roleStr ++ "\"" ++
      ",\"link\":" ++ (if up then "true" else "false") ++
      ",\"speed_mbps\":" ++ Nat.repr nic.speedMbps.toNat ++
      ",\"wan_mode\":\"" ++ (if w.dhcpMode then "dhcp" else "static") ++ "\"" ++
      ",\"wan_state\":\"" ++ wState ++ "\"" ++
      ",\"wan_ip\":\"" ++ (if w.ip != 0 then ipv4Str w.ip else "") ++ "\"" ++
      ",\"wan_mask\":\"" ++ (if w.netmask != 0 then ipv4Str w.netmask else "") ++ "\"" ++
      ",\"wan_gw\":\"" ++ (if w.gwIp != 0 then ipv4Str w.gwIp else "") ++ "\"" ++
      ",\"wan_dns\":\"" ++ (if w.dnsIp != 0 then ipv4Str w.dnsIp else "") ++ "\"" ++
      ",\"rtt_ms\":" ++ Nat.repr rttMs ++
      ",\"probe_ok\":" ++ (if w.probeOk then "true" else "false") ++
      ",\"probe_fails\":" ++ Nat.repr w.probeConsecFail.toNat ++
      ",\"rx_kbps\":" ++ Nat.repr pr.rxKbps.toNat ++
      ",\"tx_kbps\":" ++ Nat.repr pr.txKbps.toNat ++
      ",\"bw_down_kbps\":" ++ Nat.repr pr.bwDownKbps.toNat ++
      ",\"bw_age_s\":" ++ Nat.repr bwAgeS.toNat ++
      ",\"bw_samples\":" ++ Nat.repr pr.bwSamples.toNat ++
      ",\"bw_skipped_busy\":" ++ (if pr.bwSkippedBusy then "true" else "false") ++
      ",\"dns_ok\":" ++ (if pr.dnsOk then "true" else "false") ++
      ",\"dns_rtt_ms\":" ++ Nat.repr pr.dnsRttMs.toNat ++
      ",\"http_ok\":" ++ (if pr.httpOk then "true" else "false") ++
      ",\"http_status\":" ++ Nat.repr pr.httpStatus.toNat ++
      ",\"http_ttfb_ms\":" ++ Nat.repr pr.httpTtfbMs.toNat ++
      ",\"icmp_loss_pct\":" ++ Nat.repr pr.icmpLossPct.toNat ++
      ",\"min_rtt_ms\":" ++ Nat.repr pr.minRttMs.toNat ++
      ",\"rtt_inflate_ms\":" ++ Nat.repr pr.rttInflateMs.toNat ++
      ",\"degraded\":" ++ (if isDeg then "true" else "false") ++
      ",\"degrade_reason\":\"" ++ degReason ++ "\"" ++
      ",\"client_hint\":\"" ++ hintStr ++ "\"" ++
      ",\"client_hint_reason\":\"" ++ (if hintStr == "none" then "" else pr.hintReason) ++ "\"" ++
      ",\"active\":" ++ (if isAct then "true" else "false") ++ "}"
  portsJs := portsJs ++ "]"
  let probeStr := if st.probeTargetIp == 0 then "" else ipv4Str st.probeTargetIp
  let pol := st.policy
  let polJs :=
    "{\"dns_primary\":\"" ++ ipv4Str pol.dnsPrimaryIp ++ "\"" ++
    ",\"dns_secondary\":\"" ++ ipv4Str pol.dnsSecondaryIp ++ "\"" ++
    ",\"dns_use_wan_isp\":" ++ (if pol.dnsUseWanIsp then "true" else "false") ++
    ",\"min_bw_kbps\":" ++ Nat.repr pol.minBwKbps.toNat ++
    ",\"max_rtt_inflate_ms\":" ++ Nat.repr pol.maxRttInflateMs.toNat ++
    ",\"max_loss_pct\":" ++ Nat.repr pol.maxLossPct.toNat ++
    ",\"idle_gate_kbps\":" ++ Nat.repr pol.idleGateKbps.toNat ++
    ",\"bw_interval_sec\":" ++ Nat.repr pol.bwIntervalSec.toNat ++
    ",\"bw_chunk_kib\":" ++ Nat.repr pol.bwChunkKiB.toNat ++
    ",\"degrade_failover\":" ++ (if pol.degradeFailover then "true" else "false") ++ "}"
  let dnsJs :=
    "{\"queries\":" ++ Nat.repr dqTotal.toNat ++
    ",\"cache_hits\":" ++ Nat.repr dqHits.toNat ++
    ",\"timeouts\":" ++ Nat.repr dqTo.toNat ++
    ",\"consec_timeouts\":" ++ Nat.repr dqConsec.toNat ++ "}"
  return "{\"router_on\":" ++ (if st.enabled then "true" else "false") ++
    ",\"active_wan\":" ++ awStr ++
    ",\"allow_wan_mgmt\":" ++ (if st.allowWanMgmt then "true" else "false") ++
    ",\"nvram_loaded\":" ++ (if st.nvramLoaded then "true" else "false") ++
    ",\"wan_mask\":\"0x" ++ Hal.hexU32 st.wanMask ++ "\"" ++
    ",\"lan_mask\":\"0x" ++ Hal.hexU32 st.lanMask ++ "\"" ++
    ",\"wan_prio\":" ++ prioJs ++
    ",\"lan_ip\":\"" ++ ipv4Str st.lanIp ++ "\"" ++
    ",\"lan_mask_ip\":\"" ++ ipv4Str st.lanNetmask ++ "\"" ++
    ",\"probe_ip\":\"" ++ probeStr ++ "\"" ++
    ",\"policy\":" ++ polJs ++
    ",\"dns_proxy\":" ++ dnsJs ++
    ",\"dhcp_leases\":" ++ Nat.repr st.leases.size ++
    ",\"dhcp_offers\":" ++ Nat.repr st.dhcpOffers.toNat ++
    ",\"dhcp_acks\":" ++ Nat.repr st.dhcpAcks.toNat ++
    ",\"lan_arp\":" ++ Nat.repr st.lanArp.size ++
    ",\"nat_active_flows\":" ++ Nat.repr actFlows ++
    ",\"nat_total_flows\":" ++ Nat.repr st.natFlows.toNat ++
    ",\"nat_out_pkts\":" ++ Nat.repr st.natOutPkts.toNat ++
    ",\"nat_in_pkts\":" ++ Nat.repr st.natInPkts.toNat ++
    ",\"fw_drops\":" ++ Nat.repr st.fwDrops.toNat ++
    ",\"no_wan_drops\":" ++ Nat.repr st.noWanDrops.toNat ++
    ",\"failovers\":" ++ Nat.repr st.failoverCount.toNat ++
    ",\"last_failover_reason\":\"" ++ st.lastFailoverReason ++ "\"" ++
    ",\"ports\":" ++ portsJs ++ "}\n"

/-! ## 9. Deterministic Self-Test (Multi-WAN Failover + Hysteresis + DHCP Client/Server + NVRAM Codec) -/

def selfTestRouter : BaseIO Bool := do
  let prio := defaultHwWanPrio -- #[2, 0, 1] (OPT1 10G > WAN1 1G > WAN2 1G; OPT2 port 3 is LAN)
  let mkWan (ip : UInt32) (ok : Bool) (cOk cFail : UInt32) : WanState := {
    enabled := true, dhcpMode := true, dhcpBound := ip != 0
    ip := ip, netmask := 0xFFFFFF00, gwIp := ip - 1, dnsIp := 0x01010101
    gwMac := ByteArray.mk #[0x10, 0x20, 0x30, 0x40, 0x50, 0x60], gwMacValid := ip != 0
    probeOk := ok, probeConsecOk := cOk, probeConsecFail := cFail }

  -- 0. Verify OPT2 (port 3) is LAN (not WAN)
  let hwSt : RouterState := { wanMask := defaultHwWanMask, lanMask := defaultHwLanMask }
  let t0 := isLanPort hwSt 3 && !isWanPort hwSt 3 && isWanPort hwSt 2 && isWanPort hwSt 0 && isWanPort hwSt 1

  -- 1. All 3 WANs healthy -> picks highest priority OPT1 (port 2)
  let mut wans := Array.replicate 8 ({} : WanState)
  wans := wans.set! 2 (mkWan 0x0A000202 true 5 0)
  wans := wans.set! 0 (mkWan 0x0A000002 true 5 0)
  wans := wans.set! 1 (mkWan 0x0A000102 true 5 0)
  let allUp := Array.replicate 8 true
  let (s1, _) := chooseActiveWanPure wans allUp prio none
  let t1 := optNatEq s1 (some 2)

  -- 2. Port 2 link drops -> immediately fails over to WAN1 (port 0)
  let linksNo2 := allUp.set! 2 false
  let (s2, r2) := chooseActiveWanPure wans linksNo2 prio (some 2)
  let t2 := optNatEq s2 (some 0) && r2 == "link_down"

  -- 3. Port 0 silent probe timeout (still linked!) -> fails over to WAN2 (port 1)
  let wans0Fail := wans.set! 0 (mkWan 0x0A000002 false 0 3)
  let (s3, r3) := chooseActiveWanPure wans0Fail linksNo2 prio (some 0)
  let t3 := optNatEq s3 (some 1) && r3 == "probe_timeout"

  -- 4. Port 2 comes back with only 1 probe ok -> hysteresis keeps active WAN on port 1
  let wans2Recover1 := wans0Fail.set! 2 (mkWan 0x0A000202 true 1 0)
  let links2Back := linksNo2.set! 2 true
  let (s4, _) := chooseActiveWanPure wans2Recover1 links2Back prio (some 1)
  let t4 := optNatEq s4 (some 1)

  -- 5. Port 2 reaches 3 consecutive ok probes -> preempts cleanly back to primary OPT1 (port 2)
  let wans2Recover3 := wans0Fail.set! 2 (mkWan 0x0A000202 true 3 0)
  let (s5, r5) := chooseActiveWanPure wans2Recover3 links2Back prio (some 1)
  let t5 := optNatEq s5 (some 2) && r5 == "preempt_primary"

  -- 6. DHCP client -> server -> client round-trip (DISCOVER -> OFFER -> parse)
  let cliMac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x77]
  let srvMac := ByteArray.mk #[0x90, 0xEC, 0x77, 0x8B, 0x6A, 0x1D]
  let disc := buildDhcpClientFrame cliMac 0x12345678 1 0 0
  let dhcpOk := match parseDhcpClientReq disc with
    | none => false
    | some req =>
      let offer := buildDhcpServerReply srvMac defaultLanIp defaultLanMask 0x01010101 req 0xC0A84D64 2
      match parseDhcpReply offer cliMac 0x12345678 with
      | none => false
      | some info =>
        info.msgType == 2 && info.yiaddr == 0xC0A84D64 &&
        info.gwIp == defaultLanIp && info.dnsIp == 0x01010101

  let ipParseOk :=
    (match parseIpv4Str "192.168.77.1" with | some v => v == 0xC0A84D01 | none => false) &&
    (parseIpv4Str "bad").isNone

  -- 7. NVRAM 192-byte binary codec round-trip, checksum corruption & overlap rejection
  let mut cfgWans := Array.replicate 8 ({} : WanState)
  cfgWans := cfgWans.set! 1 {
    enabled := true, dhcpMode := false
    ip := 0xC633640A, netmask := 0xFFFFFF00, gwIp := 0xC6336401, dnsIp := 0x08080808 }
  let cfgSt : RouterState := {
    enabled := true
    allowWanMgmt := false
    wanMask := 0x00000006 -- ports 1, 2
    lanMask := 0x000000F8 -- ports 3..7
    wanPrio := #[1, 2]
    lanIp := 0xC0A85801   -- 192.168.88.1
    lanNetmask := 0xFFFFFF00
    probeTargetIp := 0x08080808
    wans := cfgWans
    sfpModes := ((Array.replicate 8 (0xFF : UInt8)).set! 2 0).set! 3 1 }
  let enc := encodeConfig cfgSt
  let decOk :=
    enc.size == cfgRecordBytes &&
    match decodeConfig enc 8 with
    | none => false
    | some d =>
      d.enabled && !d.allowWanMgmt &&
      d.wanMask == 0x00000006 && d.lanMask == 0x000000F8 &&
      d.wanPrio.size == 2 && d.wanPrio[0]! == 1 && d.wanPrio[1]! == 2 &&
      d.lanIp == 0xC0A85801 && d.probeTargetIp == 0x08080808 &&
      !d.wans[1]!.dhcpMode && d.wans[1]!.ip == 0xC633640A &&
      d.wans[1]!.gwIp == 0xC6336401 && d.wans[1]!.dnsIp == 0x08080808 &&
      d.sfpModes[2]! == 0 && d.sfpModes[3]! == 1
  -- Corrupt one byte -> must reject
  let encBadCsum := enc.set! 10 (enc.get! 10 ^^^ 0x01)
  let badCsumRejected := (decodeConfig encBadCsum 8).isNone
  -- Overlapping wanMask & lanMask -> must reject
  let encOverlap := encodeConfig { cfgSt with wanMask := 0x0000000E, lanMask := 0x000000F8 }
  let overlapRejected := (decodeConfig encOverlap 8).isNone

  -- 8. 4-tier failover: DEGRADED primary preempted by HEALTHY standby; all-DEGRADED stays put
  let deg2 := (Array.replicate 8 false).set! 2 true
  let (sDeg1, rDeg1) := chooseActiveWanPure4 wans allUp deg2 prio (some 2)
  let degAll := Array.replicate 8 true
  let (sDeg2, _) := chooseActiveWanPure4 wans allUp degAll prio (some 2)
  let t4Tier := optNatEq sDeg1 (some 0) && rDeg1 == "wan_degraded" && optNatEq sDeg2 (some 2)

  -- 9. NVRAM v2 policy round-trip
  let cfgSt2 : RouterState := { cfgSt with
    policy := {
      dnsPrimaryIp := 0x09090909, dnsSecondaryIp := 0x01010101, dnsUseWanIsp := true,
      minBwKbps := 25000, maxRttInflateMs := 120, maxLossPct := 3,
      idleGateKbps := 3000, bwIntervalSec := 90, bwChunkKiB := 256, degradeFailover := false } }
  let enc2 := encodeConfig cfgSt2
  let dec2Ok := match decodeConfig enc2 8 with
    | none => false
    | some d =>
      d.policy.dnsUseWanIsp && d.policy.dnsPrimaryIp == 0x09090909 &&
      d.policy.minBwKbps == 25000 && d.policy.maxRttInflateMs == 120 &&
      d.policy.maxLossPct == 3 && d.policy.bwIntervalSec == 90 && !d.policy.degradeFailover

  let ok := t0 && t1 && t2 && t3 && t4 && t5 && dhcpOk && ipParseOk &&
    decOk && badCsumRejected && overlapRejected && t4Tier && dec2Ok
  Hal.serialPuts "X86 Router        : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end Router

end SiloX86
