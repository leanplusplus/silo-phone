import SiloPlatform.Types
import Common.ServiceAbi
import NetGuest.NetStack

/-! # NetGuest.DhcpClient — Pure-Lean 4 802.3 + ARP + RFC 2131 DHCPv4 Client & ICMP Echo

Ported from `SiloEl2.Dhcp` for isolated EL1 `NetGuest`:
  - Zero `SiloEl2.*` dependencies; uses `Common.ServiceAbi` + `NetGuest.NetStack`.
  - Uses RFC 5737 TEST-NET-1 addresses in pure kernel-checked `decide` theorems.
  - Uses `GuestSys.randomBytes` (backed by `HVC_CAP_CALL` DRBG) for DHCP `xid` generation.
-/

namespace NetGuest

namespace DhcpClient

open Common.ServiceAbi
open NetGuest.NetStack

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
    let hi := b.get! pos
    acc := acc + (hi.toUInt32 <<< 8)
  return acc

@[inline] def rfc1071Checksum (b : @& ByteArray) (start stop : Nat) (initAcc : UInt32 := 0) : UInt16 :=
  foldCsum16 (csumAccRange b start stop initAcc)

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

def icmpEchoCsumPure (icmpType : UInt8) (ident seq : UInt16) (payWordsSum : UInt32 := 0) : UInt16 :=
  let s0 := (icmpType.toUInt32 <<< 8) + ident.toUInt32 + seq.toUInt32 + payWordsSum
  foldCsum16 s0

@[inline] private def pushU16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

@[inline] private def pushU32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

@[inline] private def pushMac (b : ByteArray) (hi : UInt16) (lo : UInt32) : ByteArray :=
  pushU32Be (pushU16Be b hi) lo

@[inline] private def pushZeros (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := b
  for _ in [:n] do
    out := out.push 0
  return out

@[inline] private def setU16Be (b : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  let b1 := if h1 : off < b.size then b.set off (v >>> 8).toUInt8 h1 else b
  if h2 : off + 1 < b1.size then b1.set (off + 1) v.toUInt8 h2 else b1

/-! ## 4. RFC 2131 DHCPv4 (`UDP 68 -> 67`) -/

private def buildDhcpClientFrame (msgType : UInt8) (srcMacHi : UInt16) (srcMacLo : UInt32)
    (xid reqIpBe serverIpBe : UInt32) : ByteArray :=
  let ipTotalLen  : UInt16 := (ipv4MinHdrLen + udpHdrLen + bootpMinTotalLen).toUInt16
  let udpTotalLen : UInt16 := (udpHdrLen + bootpMinTotalLen).toUInt16
  let ipId        : UInt16 := (xid &&& 0xFFFF).toUInt16
  let ipCsum := ipv4HdrCsumPure ipTotalLen ipId 0 ipv4DefaultTtl ipv4ProtoUdp 0x00000000 0xFFFFFFFF

  let b := ByteArray.emptyWithCapacity dhcpFrameLen
  let b := pushMac b 0xFFFF 0xFFFFFFFF
  let b := pushMac b srcMacHi srcMacLo
  let b := pushU16Be b ethTypeIpv4
  let b := (b.push 0x45).push 0x00
  let b := pushU16Be b ipTotalLen
  let b := pushU16Be b ipId
  let b := pushU16Be b 0x0000
  let b := (b.push ipv4DefaultTtl).push ipv4ProtoUdp
  let b := pushU16Be b ipCsum
  let b := pushU32Be b 0x00000000
  let b := pushU32Be b 0xFFFFFFFF
  let b := pushU16Be b dhcpPortClient
  let b := pushU16Be b dhcpPortServer
  let b := pushU16Be b udpTotalLen
  let b := pushU16Be b 0x0000
  let b := (((b.push bootpOpRequest).push 1).push arpHlenEth).push 0
  let b := pushU32Be b xid
  let b := pushU16Be b 0
  let b := pushU16Be b dhcpFlagsBcast
  let b := pushZeros b 16
  let b := pushMac b srcMacHi srcMacLo
  let b := pushZeros b (10 + 64 + 128)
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
  let b := pushZeros b padNeeded
  let pseudo := udpPseudoHeaderAcc 0x00000000 0xFFFFFFFF ipv4ProtoUdp udpTotalLen
  let udpCsum := foldUdpCsum16 (csumAccRange b 34 dhcpFrameLen pseudo)
  setU16Be b 40 udpCsum

def buildDhcpDiscover (srcMacHi : UInt16) (srcMacLo : UInt32) (xid : UInt32) : ByteArray :=
  buildDhcpClientFrame dhcpMsgDiscover srcMacHi srcMacLo xid 0 0

def buildDhcpRequest (srcMacHi : UInt16) (srcMacLo : UInt32) (xid reqIpBe serverIpBe : UInt32) : ByteArray :=
  buildDhcpClientFrame dhcpMsgRequest srcMacHi srcMacLo xid reqIpBe serverIpBe

private def validateDhcpReplyBootpOff (frame : @& ByteArray) (expectedSport expectedDport : UInt16)
    (expectedOp : UInt8) : Option Nat := Id.run do
  if frame.size < dhcpMinRxLen || frame.size > ethMaxFrameLen then return none
  if SiloPlatform.read16Be frame 12 != ethTypeIpv4 then return none
  let verIhl := frame.get! ethHdrLen
  if (verIhl >>> 4) != 4 then return none
  let ihl := (verIhl &&& 0x0F).toNat
  if ihl < 5 then return none
  let ipHdrLen := ihl * 4
  if ethHdrLen + ipHdrLen + udpHdrLen + bootpFixedLen + 4 > frame.size then return none
  if frame.get! (ethHdrLen + 9) != ipv4ProtoUdp then return none
  if rfc1071Checksum frame ethHdrLen (ethHdrLen + ipHdrLen) 0 != 0 then return none
  let udpOff := ethHdrLen + ipHdrLen
  let sport := SiloPlatform.read16Be frame udpOff
  let dport := SiloPlatform.read16Be frame (udpOff + 2)
  if sport != expectedSport || dport != expectedDport then return none
  let bootpOff := udpOff + udpHdrLen
  if frame.get! bootpOff != expectedOp then return none
  if frame.get! (bootpOff + 1) != 1 || frame.get! (bootpOff + 2) != arpHlenEth then
    return none
  if SiloPlatform.read32Be frame (bootpOff + bootpFixedLen) != dhcpMagicCookie then
    return none
  return some bootpOff

private def findDhcpOptSpan (frame : @& ByteArray) (optsStart : Nat) (targetOpt : UInt8)
    (minLen : Nat) : Option (Nat × Nat) := Id.run do
  let mut pos := optsStart
  for _ in [:64] do
    if pos >= frame.size then break
    let code := frame.get! pos
    if code == dhcpOptPad then
      pos := pos + 1
    else if code == dhcpOptEnd then
      break
    else
      if pos + 2 > frame.size then break
      let olen := (frame.get! (pos + 1)).toNat
      let dataOff := pos + 2
      let nextPos := dataOff + olen
      if nextPos > frame.size then break
      if code == targetOpt && olen >= minLen then
        return some (dataOff, olen)
      pos := nextPos
  return none

def extractDhcpOptIp (frame : @& ByteArray) (optCode : UInt8) : Option UInt32 :=
  match validateDhcpReplyBootpOff frame dhcpPortServer dhcpPortClient bootpOpReply with
  | none => none
  | some bootpOff =>
    match findDhcpOptSpan frame (bootpOff + bootpFixedLen + 4) optCode 4 with
    | none => none
    | some (off, _) => some (SiloPlatform.read32Be frame off)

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
        let msgType := frame.get! mtOff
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

/-! ## 5. Interactive DHCPv4 Acquisition State Machine -/

inductive DhcpPhase where
  | idle
  | discoverSent
  | requestSent
  | bound
  | failed
  deriving Repr, BEq, Inhabited

structure DhcpLease where
  ipBe     : UInt32 := 0
  gwBe     : UInt32 := 0
  maskBe   : UInt32 := 0
  dnsBe    : UInt32 := 0
  serverBe : UInt32 := 0
  leaseSec : UInt32 := 0
  deriving Repr, BEq, Inhabited

private partial def waitDhcpReplyLoop
    (sys : GuestSys) (l2 : L2Transport) (txFrm : @& ByteArray)
    (xid : UInt32) (wantType : UInt8) (t0 timeoutMs nextTx : UInt64) (rem : Nat) :
    BaseIO (Option DhcpReply) := do
  if rem == 0 then return none
  let now ← sys.nowMs
  let nextTx' := if now >= nextTx then now + 350 else nextTx
  if now >= nextTx then
    let _ ← l2.sendTx txFrm
  match ← l2.pollRx with
  | some f =>
    match parseDhcpReply f xid with
    | some r =>
      if r.msgType == wantType then return some r
      if r.msgType == dhcpMsgNak then return none
      waitDhcpReplyLoop sys l2 txFrm xid wantType t0 timeoutMs nextTx' (rem - 1)
    | none => waitDhcpReplyLoop sys l2 txFrm xid wantType t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    sys.yieldTick
    waitDhcpReplyLoop sys l2 txFrm xid wantType t0 timeoutMs nextTx' (rem - 1)

def acquireDhcpLease (sys : GuestSys) (l2 : L2Transport) (macHi : UInt16) (macLo : UInt32)
    (timeoutMs : UInt64 := 3000) : BaseIO (Option DhcpLease) := do
  let rnd ← sys.randomBytes 4
  let xid : UInt32 := if rnd.size >= 4 then SiloPlatform.read32Be rnd 0 else 0x5110D4C0
  let disc := buildDhcpDiscover macHi macLo xid
  let t0 ← sys.nowMs
  let some offer ← waitDhcpReplyLoop sys l2 disc xid dhcpMsgOffer t0 timeoutMs t0 2000
    | return none
  let srvId := if offer.serverIdBe != 0 then offer.serverIdBe else offer.siaddrBe
  let req := buildDhcpRequest macHi macLo xid offer.yiaddrBe srvId
  let t1 ← sys.nowMs
  let some ack ← waitDhcpReplyLoop sys l2 req xid dhcpMsgAck t1 timeoutMs t1 2000
    | return none
  return some {
    ipBe     := ack.yiaddrBe
    gwBe     := if ack.routerBe != 0 then ack.routerBe else offer.routerBe
    maskBe   := if ack.subnetBe != 0 then ack.subnetBe else offer.subnetBe
    dnsBe    := if ack.dnsBe != 0 then ack.dnsBe else offer.dnsBe
    serverBe := if ack.serverIdBe != 0 then ack.serverIdBe else srvId
    leaseSec := ack.leaseSec
  }

/-! ## 6. 802.3 IPv4 Wrapping & ICMP Echo Request/Reply -/

def ethWrapIpv4 (dstMacHi : UInt16) (dstMacLo : UInt32)
    (srcMacHi : UInt16) (srcMacLo : UInt32) (ipv4Pkt : @& ByteArray) : Option ByteArray :=
  if ipv4Pkt.size < ipv4MinHdrLen || ethHdrLen + ipv4Pkt.size > ethMaxFrameLen then none
  else
    let hdr := ByteArray.emptyWithCapacity (ethHdrLen + ipv4Pkt.size)
    let hdr := pushMac hdr dstMacHi dstMacLo
    let hdr := pushMac hdr srcMacHi srcMacLo
    let hdr := pushU16Be hdr ethTypeIpv4
    some (pushSlice hdr ipv4Pkt 0 ipv4Pkt.size)

private def buildIcmpFrame (icmpType : UInt8) (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe dstIpBe : UInt32)
    (ident seq : UInt16) (payload : @& ByteArray) : ByteArray :=
  let ipTotLen := (ipv4MinHdrLen + icmpHdrLen + payload.size).toUInt16
  let ipCsum := ipv4HdrCsumPure ipTotLen ident 0x4000 ipv4DefaultTtl ipv4ProtoIcmp srcIpBe dstIpBe
  let ip := ByteArray.emptyWithCapacity ipTotLen.toNat
  let ip := (ip.push 0x45).push 0x00
  let ip := pushU16Be ip ipTotLen
  let ip := pushU16Be ip ident
  let ip := pushU16Be ip 0x4000
  let ip := (ip.push ipv4DefaultTtl).push ipv4ProtoIcmp
  let ip := pushU16Be ip ipCsum
  let ip := pushU32Be ip srcIpBe
  let ip := pushU32Be ip dstIpBe
  let icmpStart := ip.size
  let ip := (ip.push icmpType).push 0
  let ip := pushU16Be ip 0
  let ip := pushU16Be ip ident
  let ip := pushU16Be ip seq
  let ip := pushSlice ip payload 0 payload.size
  let icmpCsum := rfc1071Checksum ip icmpStart ip.size 0
  let ip := setU16Be ip (icmpStart + 2) icmpCsum
  match ethWrapIpv4 dstMacHi dstMacLo srcMacHi srcMacLo ip with
  | some frame => frame
  | none => ByteArray.emptyWithCapacity 0

def buildIcmpEchoRequest (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe dstIpBe : UInt32)
    (ident seq : UInt16) (payload : @& ByteArray) : ByteArray :=
  buildIcmpFrame icmpTypeRequest srcMacHi srcMacLo dstMacHi dstMacLo srcIpBe dstIpBe ident seq payload

def buildIcmpEchoReply (srcMacHi : UInt16) (srcMacLo : UInt32)
    (dstMacHi : UInt16) (dstMacLo : UInt32) (srcIpBe dstIpBe : UInt32)
    (ident seq : UInt16) (payload : @& ByteArray) : ByteArray :=
  buildIcmpFrame icmpTypeReply srcMacHi srcMacLo dstMacHi dstMacLo srcIpBe dstIpBe ident seq payload

def parseIcmpEcho (frame : @& ByteArray) : Option IcmpEcho :=
  if frame.size < ethHdrLen + ipv4MinHdrLen + icmpHdrLen || frame.size > ethMaxFrameLen then none
  else if SiloPlatform.read16Be frame 12 != ethTypeIpv4 then none
  else
    let verIhl := frame.get! ethHdrLen
    if (verIhl >>> 4) != 4 then none
    else
      let ihl := (verIhl &&& 0x0F).toNat
      if ihl < 5 then none
      else
        let ipHdrLen := ihl * 4
        let ipTotLen := (SiloPlatform.read16Be frame (ethHdrLen + 2)).toNat
        if ipTotLen < ipHdrLen + icmpHdrLen || ethHdrLen + ipTotLen > frame.size then none
        else if frame.get! (ethHdrLen + 9) != ipv4ProtoIcmp then none
        else if rfc1071Checksum frame ethHdrLen (ethHdrLen + ipHdrLen) 0 != 0 then none
        else
          let icmpOff := ethHdrLen + ipHdrLen
          let icmpEnd := ethHdrLen + ipTotLen
          if rfc1071Checksum frame icmpOff icmpEnd 0 != 0 then none
          else
            let icmpType := frame.get! icmpOff
            let code     := frame.get! (icmpOff + 1)
            if (icmpType != icmpTypeReply && icmpType != icmpTypeRequest) || code != 0 then none
            else
              some {
                icmpType := icmpType
                code     := code
                ident    := SiloPlatform.read16Be frame (icmpOff + 4)
                seq      := SiloPlatform.read16Be frame (icmpOff + 6)
                srcIpBe  := SiloPlatform.read32Be frame (ethHdrLen + 12)
                dstIpBe  := SiloPlatform.read32Be frame (ethHdrLen + 16)
                ttl      := frame.get! (ethHdrLen + 8)
                payload  := sliceBytes frame (icmpOff + icmpHdrLen) (icmpEnd - (icmpOff + icmpHdrLen))
              }

/-! ## 7. Compile-Time `decide` Theorems (RFC 1071 Checksums & DHCP Framing) -/

theorem dhcp_and_icmp_checksums_verified :
    let ipCsum := ipv4HdrCsumPure 328 0x1234 0 64 17 0x00000000 0xFFFFFFFF
    let icmpCsum := icmpEchoCsumPure 8 0x5110 1 0
    ipCsum != 0 &&
    foldCsum16 ((0x4500 : UInt32) + (328 : UInt32) + (0x1234 : UInt32) + ((64 : UInt32) <<< 8) + (17 : UInt32) + (0xFFFF : UInt32) + (0xFFFF : UInt32) + ipCsum.toUInt32) == 0 &&
    foldCsum16 (((8 : UInt32) <<< 8) + (0x5110 : UInt32) + (1 : UInt32) + icmpCsum.toUInt32) == 0 := by
  decide

end DhcpClient

end NetGuest
