import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.WifiWpa

/-! Pure-Lean 4 802.3 Ethernet II, ARP (`0x0806`), RFC 2131 DHCPv4 Client,
    and IPv4/ICMP Echo Stack (`lean4-stack-v4`).

    - Uses `SiloPlatform` packet structs (`EthHdr`, `ArpHdr`) and BE readers (`read16Be`, `read32Be`).
    - Zero hardcoded real SSIDs, PSKs, or private IPs (uses RFC 5737 TEST-NET-1 in self-test).
    - Includes `Dhcp.selfTestWpaDhcp` exercising `WifiWpa` + ARP + DHCPv4 + ICMP round-trips. -/

namespace SiloEl2

namespace Dhcp

/-! ## 1. Protocol Constants -/

def ethHdrLen          : Nat    := 14
def ethTypeIpv4        : UInt16 := 0x0800
def ethTypeArp         : UInt16 := 0x0806
def ethMaxFrameLen     : Nat    := 1518

def arpPayloadLen      : Nat    := 28
def arpFrameLen        : Nat    := 42
def arpHtypeEth        : UInt16 := 1
def arpHlenEth         : UInt8  := 6
def arpPlenIpv4        : UInt8  := 4
def arpOperReq         : UInt16 := 1
def arpOperReply       : UInt16 := 2

def ipv4MinHdrLen      : Nat    := 20
def ipv4ProtoIcmp      : UInt8  := 1
def ipv4ProtoUdp       : UInt8  := 17
def ipv4DefaultTtl     : UInt8  := 64
def udpHdrLen          : Nat    := 8
def icmpHdrLen         : Nat    := 8
def icmpTypeReply      : UInt8  := 0
def icmpTypeRequest    : UInt8  := 8

def dhcpPortServer     : UInt16 := 67
def dhcpPortClient     : UInt16 := 68
def bootpOpRequest     : UInt8  := 1
def bootpOpReply       : UInt8  := 2
def bootpFixedLen      : Nat    := 236
def bootpMinTotalLen   : Nat    := 300
def dhcpFrameLen       : Nat    := 342
def dhcpMinRxLen       : Nat    := 285
def dhcpMagicCookie    : UInt32 := 0x63825363
def dhcpFlagsBcast     : UInt16 := 0x8000

def dhcpMsgDiscover    : UInt8  := 1
def dhcpMsgOffer       : UInt8  := 2
def dhcpMsgRequest     : UInt8  := 3
def dhcpMsgAck         : UInt8  := 5
def dhcpMsgNak         : UInt8  := 6

def dhcpOptPad         : UInt8  := 0
def dhcpOptSubnetMask  : UInt8  := 1
def dhcpOptRouter      : UInt8  := 3
def dhcpOptDns         : UInt8  := 6
def dhcpOptReqIp       : UInt8  := 50
def dhcpOptLeaseTime   : UInt8  := 51
def dhcpOptMsgType     : UInt8  := 53
def dhcpOptServerId    : UInt8  := 54
def dhcpOptParamList   : UInt8  := 55
def dhcpOptClientId    : UInt8  := 61
def dhcpOptEnd         : UInt8  := 255

/-! ## 2. Structured Packet Results -/

structure DhcpReply where
  msgType    : UInt8
  xid        : UInt32
  yiaddrBe   : UInt32
  siaddrBe   : UInt32
  serverIdBe : UInt32
  subnetBe   : UInt32
  routerBe   : UInt32
  dnsBe      : UInt32
  leaseSec   : UInt32
  deriving Repr, BEq

structure IcmpEcho where
  icmpType : UInt8
  code     : UInt8
  ident    : UInt16
  seq      : UInt16
  srcIpBe  : UInt32
  dstIpBe  : UInt32
  ttl      : UInt8
  payload  : ByteArray

/-! ## 3. Pure RFC 1071 Checksums & Byte Helpers -/

@[inline] def foldCsum16 (acc : UInt32) : UInt16 :=
  let s1 := (acc &&& (0xFFFF : UInt32)) + (acc >>> (16 : UInt32))
  let s2 := (s1 &&& (0xFFFF : UInt32)) + (s1 >>> (16 : UInt32))
  ((s2 ^^^ (0xFFFF : UInt32)) &&& (0xFFFF : UInt32)).toUInt16

@[inline] def foldUdpCsum16 (acc : UInt32) : UInt16 :=
  let c := foldCsum16 acc
  if c == 0 then 0xFFFF else c

@[inline] def csumAddIp32 (acc ipBe : UInt32) : UInt32 :=
  acc + ((ipBe >>> 16) &&& 0xFFFF) + (ipBe &&& 0xFFFF)

@[inline] def udpPseudoHeaderAcc (srcIpBe dstIpBe : UInt32) (proto : UInt8) (len : UInt16) : UInt32 :=
  csumAddIp32 (csumAddIp32 0 srcIpBe) dstIpBe + proto.toUInt32 + len.toUInt32

def csumAccRange (b : @& ByteArray) (start stop : Nat) (initAcc : UInt32 := 0) : UInt32 := Id.run do
  let limit := if stop <= b.size then stop else b.size
  let mut acc := initAcc
  let mut pos := start
  while pos + 1 < limit do
    let w := SiloPlatform.read16Be b pos
    acc := acc + w.toUInt32
    pos := pos + 2
  if pos < limit then
    let hi := WifiWpa.byteAt b pos
    acc := acc + (hi.toUInt32 <<< 8)
  return acc

@[inline] def rfc1071Checksum (b : @& ByteArray) (start stop : Nat) (initAcc : UInt32 := 0) : UInt16 :=
  foldCsum16 (csumAccRange b start stop initAcc)

/-- Pure IPv4 20-byte header checksum (with checksum word zeroed), used by builders and `decide` proofs. -/
def ipv4HdrCsumPure (totLen idWord flagsFrag : UInt16) (ttl proto : UInt8)
    (srcIpBe dstIpBe : UInt32) : UInt16 :=
  let s0 : UInt32 := 0x4500
  let s1 := s0 + totLen.toUInt32
  let s2 := s1 + idWord.toUInt32
  let s3 := s2 + flagsFrag.toUInt32
  let s4 := s3 + ((ttl.toUInt32 <<< 8) ||| proto.toUInt32)
  let s5 := csumAddIp32 s4 srcIpBe
  let s6 := csumAddIp32 s5 dstIpBe
  foldCsum16 s6

/-- Pure ICMP Echo checksum (`type`, `code=0`, `ident`, `seq`, plus pre-summed 16-bit payload words). -/
def icmpEchoCsumPure (icmpType : UInt8) (ident seq : UInt16) (payWordsSum : UInt32 := 0) : UInt16 :=
  let s0 := (icmpType.toUInt32 <<< 8) + ident.toUInt32 + seq.toUInt32 + payWordsSum
  foldCsum16 s0

@[inline] private def pushU16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

@[inline] private def pushU32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

@[inline] private def pushMac (b : ByteArray) (hi : UInt16) (lo : UInt32) : ByteArray :=
  pushU32Be (pushU16Be b hi) lo

@[inline] private def setU16Be (b : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  let b1 := if h1 : off < b.size then b.set off (v >>> 8).toUInt8 h1 else b
  if h2 : off + 1 < b1.size then b1.set (off + 1) v.toUInt8 h2 else b1

@[inline] private def readMacHi (b : @& ByteArray) (off : Nat) : UInt16 :=
  SiloPlatform.read16Be b off

@[inline] private def readMacLo (b : @& ByteArray) (off : Nat) : UInt32 :=
  SiloPlatform.read32Be b (off + 2)

/-! ## 4. 802.3 Ethernet II & ARP (`0x0806`) -/

def parseEthHdr (frame : @& ByteArray) : Option SiloPlatform.EthHdr :=
  if frame.size < ethHdrLen then none
  else
    some {
      dstHi := readMacHi frame 0
      dstLo := readMacLo frame 0
      srcHi := readMacHi frame 6
      srcLo := readMacLo frame 6
      etype := SiloPlatform.read16Be frame 12
    }

/-- Build a 42-byte broadcast 802.3 + ARP Request (`oper=1`). -/
def buildArpRequest (srcMacHi : UInt16) (srcMacLo : UInt32) (srcIpBe targetIpBe : UInt32) : ByteArray :=
  let b := ByteArray.emptyWithCapacity arpFrameLen
  let b := pushMac b 0xFFFF 0xFFFFFFFF
  let b := pushMac b srcMacHi srcMacLo
  let b := pushU16Be b ethTypeArp
  let b := pushU16Be b arpHtypeEth
  let b := pushU16Be b ethTypeIpv4
  let b := (b.push arpHlenEth).push arpPlenIpv4
  let b := pushU16Be b arpOperReq
  let b := pushMac b srcMacHi srcMacLo
  let b := pushU32Be b srcIpBe
  let b := pushMac b 0 0
  pushU32Be b targetIpBe

/-- Build a 42-byte unicast 802.3 + ARP Reply (`oper=2`). -/
def buildArpReply (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe targetIpBe : UInt32) : ByteArray :=
  let b := ByteArray.emptyWithCapacity arpFrameLen
  let b := pushMac b dstMacHi dstMacLo
  let b := pushMac b srcMacHi srcMacLo
  let b := pushU16Be b ethTypeArp
  let b := pushU16Be b arpHtypeEth
  let b := pushU16Be b ethTypeIpv4
  let b := (b.push arpHlenEth).push arpPlenIpv4
  let b := pushU16Be b arpOperReply
  let b := pushMac b srcMacHi srcMacLo
  let b := pushU32Be b srcIpBe
  let b := pushMac b dstMacHi dstMacLo
  pushU32Be b targetIpBe

/-- Validate and parse a 42-byte 802.3 + ARP (`0x0806`) Request or Reply. -/
def parseArpFrame (frame : @& ByteArray) : Option SiloPlatform.ArpHdr :=
  if frame.size < arpFrameLen || frame.size > ethMaxFrameLen then none
  else if SiloPlatform.read16Be frame 12 != ethTypeArp then none
  else
    let htype := SiloPlatform.read16Be frame 14
    let ptype := SiloPlatform.read16Be frame 16
    let hlen  := WifiWpa.byteAt frame 18
    let plen  := WifiWpa.byteAt frame 19
    let op    := SiloPlatform.read16Be frame 20
    if htype != arpHtypeEth || ptype != ethTypeIpv4 || hlen != arpHlenEth || plen != arpPlenIpv4 then
      none
    else if op != arpOperReq && op != arpOperReply then
      none
    else
      some {
        op    := op
        shaHi := readMacHi frame 22
        shaLo := readMacLo frame 22
        spa   := SiloPlatform.read32Be frame 28
        tpa   := SiloPlatform.read32Be frame 38
      }

/-! ## 5. RFC 2131 DHCPv4 (`UDP 68 -> 67`) -/

private def buildDhcpClientFrame (msgType : UInt8) (srcMacHi : UInt16) (srcMacLo : UInt32)
    (xid reqIpBe serverIpBe : UInt32) : ByteArray :=
  let ipTotalLen  : UInt16 := (ipv4MinHdrLen + udpHdrLen + bootpMinTotalLen).toUInt16 -- 328
  let udpTotalLen : UInt16 := (udpHdrLen + bootpMinTotalLen).toUInt16                 -- 308
  let ipId        : UInt16 := (xid &&& 0xFFFF).toUInt16
  let ipCsum := ipv4HdrCsumPure ipTotalLen ipId 0 ipv4DefaultTtl ipv4ProtoUdp 0x00000000 0xFFFFFFFF

  let b := ByteArray.emptyWithCapacity dhcpFrameLen
  -- 1. 802.3 Ethernet II (14 B)
  let b := pushMac b 0xFFFF 0xFFFFFFFF
  let b := pushMac b srcMacHi srcMacLo
  let b := pushU16Be b ethTypeIpv4
  -- 2. IPv4 header (20 B): 0.0.0.0 -> 255.255.255.255
  let b := (b.push 0x45).push 0x00
  let b := pushU16Be b ipTotalLen
  let b := pushU16Be b ipId
  let b := pushU16Be b 0x0000
  let b := (b.push ipv4DefaultTtl).push ipv4ProtoUdp
  let b := pushU16Be b ipCsum
  let b := pushU32Be b 0x00000000
  let b := pushU32Be b 0xFFFFFFFF
  -- 3. UDP header (8 B): 68 -> 67, checksum placeholder 0
  let b := pushU16Be b dhcpPortClient
  let b := pushU16Be b dhcpPortServer
  let b := pushU16Be b udpTotalLen
  let b := pushU16Be b 0x0000
  -- 4. BOOTP fixed header (236 B: op..file)
  let b := (((b.push bootpOpRequest).push 1).push arpHlenEth).push 0
  let b := pushU32Be b xid
  let b := pushU16Be b 0
  let b := pushU16Be b dhcpFlagsBcast
  let b := WifiWpa.pushZeros b 16 -- ciaddr, yiaddr, siaddr, giaddr
  let b := pushMac b srcMacHi srcMacLo
  let b := WifiWpa.pushZeros b (10 + 64 + 128) -- chaddr pad + sname + file
  -- 5. DHCP magic cookie + TLV options
  let b := pushU32Be b dhcpMagicCookie
  let b := ((b.push dhcpOptMsgType).push 1).push msgType
  let b := pushMac (((b.push dhcpOptClientId).push 7).push 1) srcMacHi srcMacLo
  let b :=
    if msgType == dhcpMsgRequest then
      let b1 := pushU32Be ((b.push dhcpOptReqIp).push 4) reqIpBe
      pushU32Be ((b1.push dhcpOptServerId).push 4) serverIpBe
    else
      b
  let b := (((((b.push dhcpOptParamList).push 3).push dhcpOptSubnetMask).push dhcpOptRouter).push dhcpOptDns).push dhcpOptEnd
  let padNeeded := if b.size < dhcpFrameLen then dhcpFrameLen - b.size else 0
  let b := WifiWpa.pushZeros b padNeeded
  -- 6. RFC 768 UDP checksum over IPv4 pseudo-header + UDP[34..341]
  let pseudo := udpPseudoHeaderAcc 0x00000000 0xFFFFFFFF ipv4ProtoUdp udpTotalLen
  let udpCsum := foldUdpCsum16 (csumAccRange b 34 dhcpFrameLen pseudo)
  setU16Be b 40 udpCsum

/-- Build a 342-byte RFC 2131 `DHCPDISCOVER` broadcast Ethernet frame. -/
def buildDhcpDiscover (srcMacHi : UInt16) (srcMacLo : UInt32) (xid : UInt32) : ByteArray :=
  buildDhcpClientFrame dhcpMsgDiscover srcMacHi srcMacLo xid 0 0

/-- Build a 342-byte RFC 2131 `DHCPREQUEST` broadcast Ethernet frame. -/
def buildDhcpRequest (srcMacHi : UInt16) (srcMacLo : UInt32) (xid reqIpBe serverIpBe : UInt32) : ByteArray :=
  buildDhcpClientFrame dhcpMsgRequest srcMacHi srcMacLo xid reqIpBe serverIpBe

/-- Pure BOOTP offset validation (`42` for standard 20B IPv4 header) on a DHCP server reply frame. -/
private def validateDhcpReplyBootpOff (frame : @& ByteArray) (expectedSport expectedDport : UInt16)
    (expectedOp : UInt8) : Option Nat := Id.run do
  if frame.size < dhcpMinRxLen || frame.size > ethMaxFrameLen then return none
  if SiloPlatform.read16Be frame 12 != ethTypeIpv4 then return none
  let verIhl := WifiWpa.byteAt frame ethHdrLen
  if (verIhl >>> 4) != 4 then return none
  let ihl := (verIhl &&& 0x0F).toNat
  if ihl < 5 then return none
  let ipHdrLen := ihl * 4
  if ethHdrLen + ipHdrLen + udpHdrLen + bootpFixedLen + 4 > frame.size then return none
  if WifiWpa.byteAt frame (ethHdrLen + 9) != ipv4ProtoUdp then return none
  if rfc1071Checksum frame ethHdrLen (ethHdrLen + ipHdrLen) 0 != 0 then return none
  let udpOff := ethHdrLen + ipHdrLen
  let sport := SiloPlatform.read16Be frame udpOff
  let dport := SiloPlatform.read16Be frame (udpOff + 2)
  if sport != expectedSport || dport != expectedDport then return none
  let bootpOff := udpOff + udpHdrLen
  if WifiWpa.byteAt frame bootpOff != expectedOp then return none
  if WifiWpa.byteAt frame (bootpOff + 1) != 1 || WifiWpa.byteAt frame (bootpOff + 2) != arpHlenEth then
    return none
  if SiloPlatform.read32Be frame (bootpOff + bootpFixedLen) != dhcpMagicCookie then
    return none
  return some bootpOff

/-- Walk DHCP TLV options starting at `bootpOff + 240`, returning `(dataOff, optLen)` for `targetOpt`. -/
private def findDhcpOptSpan (frame : @& ByteArray) (optsStart : Nat) (targetOpt : UInt8)
    (minLen : Nat) : Option (Nat × Nat) := Id.run do
  let mut pos := optsStart
  for _ in [:64] do
    if pos >= frame.size then break
    let code := WifiWpa.byteAt frame pos
    if code == dhcpOptPad then
      pos := pos + 1
    else if code == dhcpOptEnd then
      break
    else
      if pos + 2 > frame.size then break
      let olen := (WifiWpa.byteAt frame (pos + 1)).toNat
      let dataOff := pos + 2
      let nextPos := dataOff + olen
      if nextPos > frame.size then break
      if code == targetOpt && olen >= minLen then
        return some (dataOff, olen)
      pos := nextPos
  return none

/-- Extract a 32-bit big-endian IPv4 / timer option (`1=Subnet`, `3=Router`, `6=DNS`, `51=Lease`, `54=ServerID`)
    from an incoming DHCP server reply frame (`UDP 67 -> 68`). -/
def extractDhcpOptIp (frame : @& ByteArray) (optCode : UInt8) : Option UInt32 :=
  match validateDhcpReplyBootpOff frame dhcpPortServer dhcpPortClient bootpOpReply with
  | none => none
  | some bootpOff =>
    match findDhcpOptSpan frame (bootpOff + bootpFixedLen + 4) optCode 4 with
    | none => none
    | some (off, _) => some (SiloPlatform.read32Be frame off)

/-- Parse and validate an incoming RFC 2131 DHCPv4 reply (`DHCPOFFER = 2`, `DHCPACK = 5`, `DHCPNAK = 6`). -/
def parseDhcpReply (frame : @& ByteArray) (expectedXid : UInt32) : Option DhcpReply :=
  match validateDhcpReplyBootpOff frame dhcpPortServer dhcpPortClient bootpOpReply with
  | none => none
  | some bootpOff =>
    let xid := SiloPlatform.read32Be frame (bootpOff + 4)
    if xid != expectedXid then none
    else
      let optsStart := bootpOff + bootpFixedLen + 4
      match findDhcpOptSpan frame optsStart dhcpOptMsgType 1 with
      | none => none
      | some (mtOff, _) =>
        let msgType := WifiWpa.byteAt frame mtOff
        if msgType == 0 then none
        else
          let optOr0 := fun (code : UInt8) =>
            match findDhcpOptSpan frame optsStart code 4 with
            | some (off, _) => SiloPlatform.read32Be frame off
            | none => 0
          some {
            msgType    := msgType
            xid        := xid
            yiaddrBe   := SiloPlatform.read32Be frame (bootpOff + 16)
            siaddrBe   := SiloPlatform.read32Be frame (bootpOff + 20)
            serverIdBe := optOr0 dhcpOptServerId
            subnetBe   := optOr0 dhcpOptSubnetMask
            routerBe   := optOr0 dhcpOptRouter
            dnsBe      := optOr0 dhcpOptDns
            leaseSec   := optOr0 dhcpOptLeaseTime
          }

/-! ## 6. 802.3 IPv4 Wrapping & ICMP Echo Request/Reply -/

/-- Wrap an IPv4 packet (`>= 20 B`, total `<= 1518 B`) with a 14-byte 802.3 Ethernet II `0x0800` header. -/
def ethWrapIpv4 (dstMacHi : UInt16) (dstMacLo : UInt32)
    (srcMacHi : UInt16) (srcMacLo : UInt32) (ipv4Pkt : @& ByteArray) : Option ByteArray :=
  if ipv4Pkt.size < ipv4MinHdrLen || ethHdrLen + ipv4Pkt.size > ethMaxFrameLen then none
  else
    let hdr := ByteArray.emptyWithCapacity (ethHdrLen + ipv4Pkt.size)
    let hdr := pushMac hdr dstMacHi dstMacLo
    let hdr := pushMac hdr srcMacHi srcMacLo
    let hdr := pushU16Be hdr ethTypeIpv4
    some (WifiWpa.appendBytes hdr ipv4Pkt)

private def buildIcmpFrame (icmpType : UInt8) (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe dstIpBe : UInt32)
    (ident seq : UInt16) (payload : @& ByteArray) : ByteArray :=
  let ipTotLen := (ipv4MinHdrLen + icmpHdrLen + payload.size).toUInt16
  let ipCsum := ipv4HdrCsumPure ipTotLen ident 0x4000 ipv4DefaultTtl ipv4ProtoIcmp srcIpBe dstIpBe
  -- Build IPv4 + ICMP packet first, then wrap with ethWrapIpv4
  let ip := ByteArray.emptyWithCapacity ipTotLen.toNat
  let ip := (ip.push 0x45).push 0x00
  let ip := pushU16Be ip ipTotLen
  let ip := pushU16Be ip ident
  let ip := pushU16Be ip 0x4000
  let ip := (ip.push ipv4DefaultTtl).push ipv4ProtoIcmp
  let ip := pushU16Be ip ipCsum
  let ip := pushU32Be ip srcIpBe
  let ip := pushU32Be ip dstIpBe
  -- ICMP header (8 B) + payload
  let icmpStart := ip.size
  let ip := (ip.push icmpType).push 0
  let ip := pushU16Be ip 0
  let ip := pushU16Be ip ident
  let ip := pushU16Be ip seq
  let ip := WifiWpa.appendBytes ip payload
  let icmpCsum := rfc1071Checksum ip icmpStart ip.size 0
  let ip := setU16Be ip (icmpStart + 2) icmpCsum
  match ethWrapIpv4 dstMacHi dstMacLo srcMacHi srcMacLo ip with
  | some frame => frame
  | none => ByteArray.emptyWithCapacity 0

/-- Build an 802.3 + IPv4 + ICMP Echo Request (`type = 8`, `code = 0`). -/
def buildIcmpEchoRequest (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe dstIpBe : UInt32)
    (ident seq : UInt16) (payload : @& ByteArray) : ByteArray :=
  buildIcmpFrame icmpTypeRequest srcMacHi srcMacLo dstMacHi dstMacLo srcIpBe dstIpBe ident seq payload

/-- Build an 802.3 + IPv4 + ICMP Echo Reply (`type = 0`, `code = 0`). -/
def buildIcmpEchoReply (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe dstIpBe : UInt32)
    (ident seq : UInt16) (payload : @& ByteArray) : ByteArray :=
  buildIcmpFrame icmpTypeReply srcMacHi srcMacLo dstMacHi dstMacLo srcIpBe dstIpBe ident seq payload

/-- Validate and parse an 802.3 + IPv4 + ICMP Echo Request/Reply frame (verifies both IPv4 & ICMP checksums). -/
def parseIcmpEcho (frame : @& ByteArray) : Option IcmpEcho :=
  if frame.size < ethHdrLen + ipv4MinHdrLen + icmpHdrLen || frame.size > ethMaxFrameLen then none
  else if SiloPlatform.read16Be frame 12 != ethTypeIpv4 then none
  else
    let verIhl := WifiWpa.byteAt frame ethHdrLen
    if (verIhl >>> 4) != 4 then none
    else
      let ihl := (verIhl &&& 0x0F).toNat
      if ihl < 5 then none
      else
        let ipHdrLen := ihl * 4
        let ipTotLen := (SiloPlatform.read16Be frame (ethHdrLen + 2)).toNat
        if ipTotLen < ipHdrLen + icmpHdrLen || ethHdrLen + ipTotLen > frame.size then none
        else if WifiWpa.byteAt frame (ethHdrLen + 9) != ipv4ProtoIcmp then none
        else if rfc1071Checksum frame ethHdrLen (ethHdrLen + ipHdrLen) 0 != 0 then none
        else
          let icmpOff := ethHdrLen + ipHdrLen
          let icmpEnd := ethHdrLen + ipTotLen
          if rfc1071Checksum frame icmpOff icmpEnd 0 != 0 then none
          else
            let icmpType := WifiWpa.byteAt frame icmpOff
            let code     := WifiWpa.byteAt frame (icmpOff + 1)
            if (icmpType != icmpTypeReply && icmpType != icmpTypeRequest) || code != 0 then none
            else
              some {
                icmpType := icmpType
                code     := code
                ident    := SiloPlatform.read16Be frame (icmpOff + 4)
                seq      := SiloPlatform.read16Be frame (icmpOff + 6)
                srcIpBe  := SiloPlatform.read32Be frame (ethHdrLen + 12)
                dstIpBe  := SiloPlatform.read32Be frame (ethHdrLen + 16)
                ttl      := WifiWpa.byteAt frame (ethHdrLen + 8)
                payload  := WifiWpa.sliceBytes frame (icmpOff + icmpHdrLen) (icmpEnd - (icmpOff + icmpHdrLen))
              }

/-! ## 7. Compile-Time `decide` Theorems (RFC 1071 Checksums & ARP/DHCP Framing) -/

/-- Pure 29-byte RFC 2131 DHCPv4 option stream (`53=5`, `PAD`, `54`, `1`, `3`, `6`, `END`)
    using RFC 5737 TEST-NET-1 addresses (`192.0.2.x`, no private IPs). -/
private def sampleDhcpOptByte (i : Nat) : UInt8 :=
  if i == 0 then 53 else if i == 1 then 1 else if i == 2 then 5
  else if i == 3 then 0
  else if i == 4 then 54 else if i == 5 then 4 else if i == 6 then 192 else if i == 7 then 0 else if i == 8 then 2 else if i == 9 then 1
  else if i == 10 then 1 else if i == 11 then 4 else if i == 12 then 255 else if i == 13 then 255 else if i == 14 then 255 else if i == 15 then 0
  else if i == 16 then 3 else if i == 17 then 4 else if i == 18 then 192 else if i == 19 then 0 else if i == 20 then 2 else if i == 21 then 1
  else if i == 22 then 6 else if i == 23 then 4 else if i == 24 then 192 else if i == 25 then 0 else if i == 26 then 2 else if i == 27 then 53
  else if i == 28 then 255
  else 0

private def stepDhcpOptPure (pos limit : Nat) (targetOpt : UInt8) : Nat :=
  if pos >= 100 || pos >= limit then pos
  else
    let code := sampleDhcpOptByte pos
    if code == dhcpOptPad then pos + 1
    else if code == dhcpOptEnd then limit
    else if pos + 2 > limit then limit
    else
      let olen := (sampleDhcpOptByte (pos + 1)).toNat
      let dataOff := pos + 2
      let nextPos := dataOff + olen
      if nextPos > limit then limit
      else if code == targetOpt then 1000 + dataOff
      else nextPos

private def findDhcpOpt8Pure (targetOpt : UInt8) : Option Nat :=
  let s1 := stepDhcpOptPure 0 29 targetOpt
  let s2 := stepDhcpOptPure s1 29 targetOpt
  let s3 := stepDhcpOptPure s2 29 targetOpt
  let s4 := stepDhcpOptPure s3 29 targetOpt
  let s5 := stepDhcpOptPure s4 29 targetOpt
  let s6 := stepDhcpOptPure s5 29 targetOpt
  let s7 := stepDhcpOptPure s6 29 targetOpt
  let s8 := stepDhcpOptPure s7 29 targetOpt
  if s8 >= 1000 then some (s8 - 1000) else none

theorem rfc1071_checksum_and_ipv4_icmp_valid :
    -- RFC 1071 IPv4 header checksum over RFC 5737 TEST-NET-1 (`192.0.2.1 -> 192.0.2.199`)
    let rfcCsum := ipv4HdrCsumPure 0x0073 0x0000 0x4000 0x40 0x11 0xC0000201 0xC00002C7
    let testNetIpCsum := ipv4HdrCsumPure 328 0x1234 0 64 ipv4ProtoUdp 0x00000000 0xFFFFFFFF
    let testNetVerify := foldCsum16 (0x4500 + 328 + 0x1234 + 0 + 0x4011 + testNetIpCsum.toUInt32 + 0xFFFF + 0xFFFF)
    let icmpReqCsum := icmpEchoCsumPure icmpTypeRequest 0x5110 1 0x5445
    let icmpReqVerify := foldCsum16 (0x0800 + icmpReqCsum.toUInt32 + 0x5110 + 1 + 0x5445)
    let icmpRepCsum := icmpEchoCsumPure icmpTypeReply 0x5110 1 0x5445
    let icmpRepVerify := foldCsum16 (0x0000 + icmpRepCsum.toUInt32 + 0x5110 + 1 + 0x5445)
    let rfcRefCsum := foldCsum16 (0x4500 + 0x0073 + 0x0000 + 0x4000 + 0x4011 + 0xC000 + 0x0201 + 0xC000 + 0x02C7)
    rfcCsum == rfcRefCsum &&
    foldCsum16 (0x4500 + 0x0073 + 0x0000 + 0x4000 + 0x4011 + rfcCsum.toUInt32 + 0xC000 + 0x0201 + 0xC000 + 0x02C7) == 0 &&
    testNetVerify == 0 &&
    icmpReqVerify == 0 &&
    icmpRepVerify == 0 &&
    icmpReqCsum != icmpRepCsum &&
    foldUdpCsum16 0xFFFF == 0xFFFF := by
  decide

theorem arp_and_dhcp_framing_valid :
    ethHdrLen + arpPayloadLen == arpFrameLen &&
    arpFrameLen == 42 &&
    ethHdrLen + ipv4MinHdrLen + udpHdrLen + bootpFixedLen == 278 &&
    ethHdrLen + ipv4MinHdrLen + udpHdrLen + bootpMinTotalLen == dhcpFrameLen &&
    dhcpFrameLen == 342 &&
    dhcpFrameLen <= 512 &&
    ethHdrLen + 1504 == ethMaxFrameLen &&
    findDhcpOpt8Pure dhcpOptMsgType == some 2 &&
    findDhcpOpt8Pure dhcpOptServerId == some 6 &&
    findDhcpOpt8Pure dhcpOptSubnetMask == some 12 &&
    findDhcpOpt8Pure dhcpOptRouter == some 18 &&
    findDhcpOpt8Pure dhcpOptDns == some 24 &&
    (findDhcpOpt8Pure 99).isNone := by
  decide

/-! ## 8. Self-Test (`QEMU Wpa/Dhcp   : PASS (...)`) -/

/-- Build a synthetic RFC 2131 DHCPv4 server reply (`DHCPOFFER` / `DHCPACK`) for `selfTestWpaDhcp`. -/
private def mkSyntheticDhcpServerReply (msgType : UInt8) (srvMacHi : UInt16) (srvMacLo : UInt32)
    (cliMacHi : UInt16) (cliMacLo : UInt32) (xid yiaddrBe serverIpBe subnetBe routerBe dnsBe : UInt32) : ByteArray :=
  let ipTotLen  : UInt16 := (ipv4MinHdrLen + udpHdrLen + bootpMinTotalLen).toUInt16
  let udpTotLen : UInt16 := (udpHdrLen + bootpMinTotalLen).toUInt16
  let ipCsum := ipv4HdrCsumPure ipTotLen 0x4242 0 ipv4DefaultTtl ipv4ProtoUdp serverIpBe yiaddrBe

  let b := ByteArray.emptyWithCapacity dhcpFrameLen
  let b := pushMac b cliMacHi cliMacLo
  let b := pushMac b srvMacHi srvMacLo
  let b := pushU16Be b ethTypeIpv4
  let b := (b.push 0x45).push 0x00
  let b := pushU16Be b ipTotLen
  let b := pushU16Be b 0x4242
  let b := pushU16Be b 0x0000
  let b := (b.push ipv4DefaultTtl).push ipv4ProtoUdp
  let b := pushU16Be b ipCsum
  let b := pushU32Be b serverIpBe
  let b := pushU32Be b yiaddrBe
  let b := pushU16Be b dhcpPortServer
  let b := pushU16Be b dhcpPortClient
  let b := pushU16Be b udpTotLen
  let b := pushU16Be b 0x0000
  let b := (((b.push bootpOpReply).push 1).push arpHlenEth).push 0
  let b := pushU32Be b xid
  let b := pushU16Be b 0
  let b := pushU16Be b 0
  let b := pushU32Be b 0
  let b := pushU32Be b yiaddrBe
  let b := pushU32Be b serverIpBe
  let b := pushU32Be b 0
  let b := pushMac b cliMacHi cliMacLo
  let b := WifiWpa.pushZeros b (10 + 64 + 128)
  let b := pushU32Be b dhcpMagicCookie
  let b := ((b.push dhcpOptMsgType).push 1).push msgType
  let b := pushU32Be ((b.push dhcpOptServerId).push 4) serverIpBe
  let b := pushU32Be ((b.push dhcpOptSubnetMask).push 4) subnetBe
  let b := pushU32Be ((b.push dhcpOptRouter).push 4) routerBe
  let b := pushU32Be ((b.push dhcpOptDns).push 4) dnsBe
  let b := pushU32Be ((b.push dhcpOptLeaseTime).push 4) 3600
  let b := b.push dhcpOptEnd
  let padNeeded := if b.size < dhcpFrameLen then dhcpFrameLen - b.size else 0
  let b := WifiWpa.pushZeros b padNeeded
  let pseudo := udpPseudoHeaderAcc serverIpBe yiaddrBe ipv4ProtoUdp udpTotLen
  let udpCsum := foldUdpCsum16 (csumAccRange b 34 dhcpFrameLen pseudo)
  setU16Be b 40 udpCsum

/-- Build a synthetic 132-byte `wl_bss_info_t` v109 + RSN IE (`0x30`) for `selfTestWpaDhcp`. -/
private def mkSyntheticBssInfo (ssid : @& ByteArray) (channel rssiI8 : UInt8) (withSae : Bool) : ByteArray :=
  let ieLen : Nat := if withSae then 8 else 4
  let recLen : Nat := WifiWpa.wlBssMinLen + ieLen
  let b := ByteArray.emptyWithCapacity recLen
  let b := WifiWpa.pushLe32 b WifiWpa.wlBssVer109
  let b := WifiWpa.pushLe32 b recLen.toUInt32
  let b := WifiWpa.pushZeros b (WifiWpa.wlBssOffSsidLen - 8)
  let b := b.push ssid.size.toUInt8
  let b := WifiWpa.appendBytes b ssid
  let b := WifiWpa.pushZeros b (32 - ssid.size)
  -- Now at offset 0x13 + 32 = 0x33; pad to 0x48 (chanspec)
  let b := WifiWpa.pushZeros b (WifiWpa.wlBssOffChanspec - 0x33)
  let b := WifiWpa.pushLe16 b channel.toUInt16
  let b := WifiWpa.pushZeros b (WifiWpa.wlBssOffRssi - (WifiWpa.wlBssOffChanspec + 2))
  let b := WifiWpa.pushLe16 b rssiI8.toUInt16
  let b := WifiWpa.pushZeros b (WifiWpa.wlBssOffCtlCh - (WifiWpa.wlBssOffRssi + 2))
  let b := b.push channel
  let b := WifiWpa.pushZeros b (WifiWpa.wlBssOffIeOffset - (WifiWpa.wlBssOffCtlCh + 1))
  let b := WifiWpa.pushLe16 b WifiWpa.wlBssMinLen.toUInt16
  let b := WifiWpa.pushZeros b 2
  let b := WifiWpa.pushLe32 b ieLen.toUInt32
  -- IE TLV: RSN tag 0x30
  if withSae then
    (((((b.push WifiWpa.ieTagRsn).push 6).push 0x01).push 0x00).push 0x00).push 0x0F |>.push 0xAC |>.push 0x08
  else
    (((b.push WifiWpa.ieTagRsn).push 2).push 0x01).push 0x00

/-- End-to-end self-test for `WifiWpa` and `Dhcp` using synthetic test vectors
    (no real SSIDs, PSKs, or private IPs). -/
def selfTestWpaDhcp (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. WPA2-PSK staging via local @* SecretBuffer + scrubPmkDma + buildSetSsidDesc
  let descPa    := scratchBase + 0x5000
  let pmkBufPa  := scratchBase + 0x5100
  let ssidBufPa := scratchBase + 0x5300
  let testSsid  := "TESTNET-AP-1".toUTF8
  let testPsk   := "test-passphrase-1234".toUTF8

  let pmkStaged ← WifiWpa.stageWsecPmkAndScrub descPa pmkBufPa testPsk 0x1001 0x0042
  let descType ← Hal.rd8 descPa
  let descCmd  ← Hal.rd32LeMem (descPa + 8)
  let pmkLenRd ← Hal.rd16LeMem pmkBufPa
  let pmkFlgRd ← Hal.rd16LeMem (pmkBufPa + 2)
  let pmkB0Rd  ← Hal.rd8 (pmkBufPa + 4)
  WifiWpa.scrubPmkDma pmkBufPa
  let mut pmkScrubbed := true
  for i in [:WifiWpa.wsecPmkPayloadLen] do
    if (← Hal.rd8 (pmkBufPa + i.toUInt64)) != 0 then
      pmkScrubbed := false

  let ssidStaged ← WifiWpa.buildSetSsidDesc descPa ssidBufPa testSsid 0x1002 0x0043
  let ssidCmd    ← Hal.rd32LeMem (descPa + 8)
  let ssidLenRd  ← Hal.rd32LeMem ssidBufPa
  let ssidB0Rd   ← Hal.rd8 (ssidBufPa + 4)
  let wpaStageOk :=
    pmkStaged && descType == WifiWpa.msgTypeIoctlPtrReq && descCmd == WifiWpa.wlcSetWsecPmk &&
    pmkLenRd.toNat == testPsk.size && pmkFlgRd == WifiWpa.wsecPassphraseFlag &&
    pmkB0Rd == WifiWpa.byteAt testPsk 0 && pmkScrubbed &&
    ssidStaged && ssidCmd == WifiWpa.wlcSetSsid &&
    ssidLenRd.toNat == testSsid.size && ssidB0Rd == WifiWpa.byteAt testSsid 0

  -- 2. IOCTL getvar/resp + eScan BSS parsing + best-RSSI saved AP selection
  let gvOk := match WifiWpa.buildIoctlGetVar WifiWpa.varTagEscan 7 8 0x90207000 with
    | some frame => frame.size == 118 && WifiWpa.readU32Le frame 8 == WifiWpa.wlcSetVar
    | none => false
  let bssWeak := mkSyntheticBssInfo "TESTNET-AP-0".toUTF8 6 0xB0 false   -- -80 dBm
  let bssBest := mkSyntheticBssInfo testSsid 36 0xCE true                -- -50 dBm, WPA3 SAE
  let parsedOk := match WifiWpa.parseEscanBss bssWeak, WifiWpa.parseEscanBss bssBest with
    | some a0, some a1 =>
      let saved := #["TESTNET-AP-0".toUTF8, testSsid]
      let scanned := #[a0, a1]
      match WifiWpa.selectBestSavedAp saved scanned with
      | some m => m.savedIdx == 1 && m.apIdx == 1 && m.rssiI8 == 0xCE && a0.rsnFlags == 0x01 && a1.rsnFlags == 0x02
      | none => false
    | _, _ => false

  -- 3. 802.3 + ARP Request / Reply round-trip (RFC 5737 TEST-NET-1: 192.0.2.10 <-> 192.0.2.1)
  let cliMacHi : UInt16 := 0x0200
  let cliMacLo : UInt32 := 0x00000001
  let gwMacHi  : UInt16 := 0x0200
  let gwMacLo  : UInt32 := 0x00000002
  let cliIp    : UInt32 := 0xC000020A -- 192.0.2.10
  let gwIp     : UInt32 := 0xC0000201 -- 192.0.2.1
  let dnsIp    : UInt32 := 0xC0000235 -- 192.0.2.53
  let maskBe   : UInt32 := 0xFFFFFF00

  let arpReq := buildArpRequest cliMacHi cliMacLo cliIp gwIp
  let arpRep := buildArpReply gwMacHi gwMacLo cliMacHi cliMacLo gwIp cliIp
  let arpOk := match parseArpFrame arpReq, parseArpFrame arpRep with
    | some q, some r =>
      q.op == arpOperReq && q.spa == cliIp && q.tpa == gwIp &&
      r.op == arpOperReply && r.shaHi == gwMacHi && r.shaLo == gwMacLo && r.spa == gwIp
    | _, _ => false

  -- 4. Synthetic RFC 2131 DHCPv4 DISCOVER -> OFFER -> REQUEST -> ACK round-trip
  let xid : UInt32 := 0x5110BEEF
  let disc := buildDhcpDiscover cliMacHi cliMacLo xid
  let offer := mkSyntheticDhcpServerReply dhcpMsgOffer gwMacHi gwMacLo cliMacHi cliMacLo xid cliIp gwIp maskBe gwIp dnsIp
  let req := buildDhcpRequest cliMacHi cliMacLo xid cliIp gwIp
  let ack := mkSyntheticDhcpServerReply dhcpMsgAck gwMacHi gwMacLo cliMacHi cliMacLo xid cliIp gwIp maskBe gwIp dnsIp
  let dhcpOk :=
    disc.size == dhcpFrameLen && req.size == dhcpFrameLen &&
    match parseDhcpReply offer xid, parseDhcpReply ack xid, extractDhcpOptIp ack dhcpOptDns with
    | some o, some a, some d =>
      o.msgType == dhcpMsgOffer && o.yiaddrBe == cliIp && o.serverIdBe == gwIp &&
      a.msgType == dhcpMsgAck && a.yiaddrBe == cliIp && a.routerBe == gwIp &&
      a.subnetBe == maskBe && d == dnsIp
    | _, _, _ => false

  -- 5. ICMP Echo Request -> Reply round-trip & ethWrapIpv4
  let pingPay := "TESTNET-ECHO".toUTF8
  let pingReq := buildIcmpEchoRequest cliMacHi cliMacLo gwMacHi gwMacLo cliIp gwIp 0x5110 1 pingPay
  let pingRep := buildIcmpEchoReply gwMacHi gwMacLo cliMacHi cliMacLo gwIp cliIp 0x5110 1 pingPay
  let icmpOk := match parseIcmpEcho pingReq, parseIcmpEcho pingRep with
    | some q, some r =>
      q.icmpType == icmpTypeRequest && q.ident == 0x5110 && q.seq == 1 &&
      r.icmpType == icmpTypeReply && r.srcIpBe == gwIp && r.dstIpBe == cliIp &&
      WifiWpa.bytesEq r.payload pingPay
    | _, _ => false

  let ok := wpaStageOk && gvOk && parsedOk && arpOk && dhcpOk && icmpOk
  Console.puts scratchBase "QEMU Wpa/Dhcp   : "
  if ok then Console.println scratchBase "PASS (WPA2-PMK/eScan/ARP/DHCPv4/ICMP)"
  else Console.println scratchBase "FAIL"
  return ok

end Dhcp

end SiloEl2
