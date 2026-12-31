/-! # SiloNet.Packet — Pure, Hardware-Agnostic L2/L3/L4 Packet & Checksum Core

Zero MMIO, zero HAL, zero `BaseIO`, zero libc/`Nat > 2^64` dependencies.
Shared across ARM64 EL2 (`SiloBpiR4`, `SiloEl2`) and x86_64 UEFI (`SiloX86`). -/

namespace SiloNet

namespace Packet

/-- Broadcast Ethernet MAC (`FF:FF:FF:FF:FF:FF`). -/
def bcastMac : ByteArray := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-! ## 1. Bare-Metal-Safe Byte & Endian Helpers -/

@[inline] def byteAt (b : @& ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

@[inline] def rd16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 > b.size then 0
  else ((byteAt b off).toUInt16 <<< 8) ||| (byteAt b (off + 1)).toUInt16

@[inline] def rd16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 > b.size then 0
  else (byteAt b off).toUInt16 ||| ((byteAt b (off + 1)).toUInt16 <<< 8)

@[inline] def rd32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else ((byteAt b off).toUInt32 <<< 24) ||| ((byteAt b (off + 1)).toUInt32 <<< 16) |||
       ((byteAt b (off + 2)).toUInt32 <<< 8) ||| (byteAt b (off + 3)).toUInt32

@[inline] def rd32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else (byteAt b off).toUInt32 ||| ((byteAt b (off + 1)).toUInt32 <<< 8) |||
       ((byteAt b (off + 2)).toUInt32 <<< 16) ||| ((byteAt b (off + 3)).toUInt32 <<< 24)

@[inline] def push16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push (v &&& 0xFF).toUInt8

@[inline] def push16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push (v >>> 8).toUInt8

@[inline] def push32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

@[inline] def push64Be (b : ByteArray) (v : UInt64) : ByteArray :=
  push32Be (push32Be b (v >>> 32).toUInt32) (v &&& 0xFFFFFFFF).toUInt32

def sliceBytes (b : @& ByteArray) (start len : Nat) : ByteArray := Id.run do
  let avail := if start < b.size then min len (b.size - start) else 0
  let mut out := ByteArray.emptyWithCapacity avail
  for i in [:avail] do
    out := out.push (byteAt b (start + i))
  return out

def appendBytes (a b : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (a.size + b.size)
  for i in [:a.size] do out := out.push (byteAt a i)
  for i in [:b.size] do out := out.push (byteAt b i)
  return out

def zeros (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [:n] do out := out.push 0
  return out

/-- Constant-time byte array equality. -/
def bytesEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut diff : UInt8 := 0
  for i in [:a.size] do
    diff := diff ||| ((byteAt a i) ^^^ (byteAt b i))
  return diff == 0

def bytesLt (a b : @& ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for i in [:n] do
    let x := byteAt a i
    let y := byteAt b i
    if x < y then return true
    if x > y then return false
  return a.size < b.size

def macMaxMin (a b : @& ByteArray) : ByteArray :=
  if bytesLt a b then appendBytes b a else appendBytes a b

def macMinMax (a b : @& ByteArray) : ByteArray :=
  if bytesLt a b then appendBytes a b else appendBytes b a

def ipv4Str (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

private def hexDigitChar (v : UInt8) : Char :=
  if v < 10 then Char.ofNat (48 + v.toNat) else Char.ofNat (97 + (v.toNat - 10))

def macStr (m : @& ByteArray) : String := Id.run do
  let mut chars : List Char := []
  let n := min 6 m.size
  for i in [:n] do
    if i > 0 then chars := ':' :: chars
    let b := byteAt m i
    chars := hexDigitChar (b >>> 4) :: chars
    chars := hexDigitChar (b &&& 0x0F) :: chars
  return String.ofList chars.reverse

/-! ## 2. RFC 1071 Internet & TCP Checksums -/

/-- RFC 1071 ones'-complement internet checksum over `b[off..off+len)`. -/
def inetChecksum (b : @& ByteArray) (off len : Nat) (initSum : UInt32 := 0) : UInt16 := Id.run do
  let mut sum : UInt32 := initSum
  let avail := if off < b.size then min len (b.size - off) else 0
  let mut i : Nat := 0
  while i + 1 < avail do
    let w := ((byteAt b (off + i)).toUInt32 <<< 8) ||| (byteAt b (off + i + 1)).toUInt32
    sum := sum + w
    i := i + 2
  if i < avail then
    sum := sum + ((byteAt b (off + i)).toUInt32 <<< 8)
  while (sum >>> 16) != 0 do
    sum := (sum &&& (0xFFFF : UInt32)) + (sum >>> 16)
  return ((~~~sum) &&& (0xFFFF : UInt32)).toUInt16

def tcpChecksum (srcIp dstIp : UInt32) (tcpSeg : @& ByteArray) : UInt16 :=
  let pseudo : UInt32 :=
    ((srcIp >>> 16) &&& (0xFFFF : UInt32)) + (srcIp &&& (0xFFFF : UInt32)) +
    ((dstIp >>> 16) &&& (0xFFFF : UInt32)) + (dstIp &&& (0xFFFF : UInt32)) +
    (6 : UInt32) + tcpSeg.size.toUInt32
  inetChecksum tcpSeg 0 tcpSeg.size pseudo

/-! ## 3. Ethernet / ARP / IPv4 / ICMP Echo / TCP Frame Builders -/

/-- Builds an ARP Reply Ethernet frame if `frame` is an ARP Request for `myIp`. -/
def handleArp (myIp : UInt32) (myMac frame : @& ByteArray) : Option ByteArray :=
  if frame.size < 42 then none
  else
    let ethType := rd16Be frame 12
    let oper    := rd16Be frame 20
    let targetIp := rd32Be frame 38
    if ethType != 0x0806 || oper != 1 || targetIp != myIp then none
    else Id.run do
      let mut out := ByteArray.emptyWithCapacity 42
      for i in [:6] do out := out.push (byteAt frame (22 + i))
      for i in [:6] do out := out.push (byteAt myMac i)
      out := push16Be out 0x0806 -- ARP
      out := push16Be out 0x0001 -- Ethernet
      out := push16Be out 0x0800 -- IPv4
      out := (out.push 6).push 4 -- hlen=6, plen=4
      out := push16Be out 0x0002 -- ARP Reply
      for i in [:6] do out := out.push (byteAt myMac i)
      out := push32Be out myIp
      for i in [:6] do out := out.push (byteAt frame (22 + i))
      for i in [:4] do out := out.push (byteAt frame (28 + i))
      return some out

/-- Builds a 42-byte Gratuitous ARP broadcast announcing `ip -> mac`. -/
def buildGratuitousArp (ip : UInt32) (mac : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 42
  for _ in [:6] do out := out.push 0xFF
  for i in [:6] do out := out.push (byteAt mac i)
  out := push16Be out 0x0806 -- ARP
  out := push16Be out 0x0001 -- Ethernet
  out := push16Be out 0x0800 -- IPv4
  out := (out.push 6).push 4
  out := push16Be out 0x0001 -- ARP Request (gratuitous)
  for i in [:6] do out := out.push (byteAt mac i)
  out := push32Be out ip
  for _ in [:6] do out := out.push 0x00
  out := push32Be out ip
  return out

/-- Wraps an IPv4 payload (proto + payload) into an Ethernet + IPv4 frame. -/
def buildIpv4EthFrame (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32) (proto : UInt8)
    (payload : @& ByteArray) (ipId : UInt16 := 0x5112) : ByteArray := Id.run do
  let totalLen : UInt16 := (20 + payload.size).toUInt16
  let mut ipHdr := ByteArray.emptyWithCapacity 20
  ipHdr := (ipHdr.push 0x45).push 0x00
  ipHdr := push16Be ipHdr totalLen
  ipHdr := push16Be ipHdr ipId
  ipHdr := push16Be ipHdr 0x4000 -- DF
  ipHdr := (ipHdr.push 64).push proto
  ipHdr := push16Be ipHdr 0 -- checksum placeholder
  ipHdr := push32Be ipHdr srcIp
  ipHdr := push32Be ipHdr dstIp
  let csum := inetChecksum ipHdr 0 20
  let mut out := ByteArray.emptyWithCapacity (14 + 20 + payload.size)
  for i in [:6] do out := out.push (if i < dstMac.size then byteAt dstMac i else 0xFF)
  for i in [:6] do out := out.push (byteAt srcMac i)
  out := push16Be out 0x0800
  for i in [:10] do out := out.push (byteAt ipHdr i)
  out := push16Be out csum
  for i in [12:20] do out := out.push (byteAt ipHdr i)
  for i in [:payload.size] do out := out.push (byteAt payload i)
  return out

/-- Builds an ICMP Echo Reply if `frame` is an ICMP Echo Request for `myIp`. -/
def handleIcmpEcho (myIp : UInt32) (myMac frame : @& ByteArray) : Option ByteArray :=
  if frame.size < 42 then none
  else if rd16Be frame 12 != 0x0800 then none
  else
    let ihl := ((byteAt frame 14) &&& 0x0F).toNat * 4
    let proto := byteAt frame 23
    let dstIp := rd32Be frame 30
    if ihl < 20 || proto != 1 || dstIp != myIp || frame.size < 14 + ihl + 8 then none
    else
      let icmpOff := 14 + ihl
      let icmpType := byteAt frame icmpOff
      if icmpType != 8 then none
      else Id.run do
        let ipTotal := (rd16Be frame 16).toNat
        let icmpLen := min (frame.size - icmpOff) (if ipTotal > ihl then ipTotal - ihl else 0)
        if icmpLen < 8 then return none
        let mut icmp := ByteArray.emptyWithCapacity icmpLen
        icmp := (icmp.push 0).push 0 -- Echo Reply (type=0, code=0)
        icmp := push16Be icmp 0      -- checksum placeholder
        for i in [4:icmpLen] do icmp := icmp.push (byteAt frame (icmpOff + i))
        let csum := inetChecksum icmp 0 icmpLen
        let mut fixed := ByteArray.emptyWithCapacity icmpLen
        fixed := (fixed.push 0).push 0
        fixed := push16Be fixed csum
        for i in [4:icmpLen] do fixed := fixed.push (byteAt icmp i)
        let srcMac := sliceBytes frame 6 6
        let srcIp  := rd32Be frame 26
        return some (buildIpv4EthFrame myMac srcMac myIp srcIp 1 fixed)

/-- Builds a TCP segment wrapped in IPv4 + Ethernet. -/
def buildTcpFrame (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32) (srcPort dstPort : UInt16)
    (seq ack : UInt32) (flags : UInt8) (payload : @& ByteArray) : ByteArray := Id.run do
  let mut tcp := ByteArray.emptyWithCapacity (20 + payload.size)
  tcp := push16Be tcp srcPort
  tcp := push16Be tcp dstPort
  tcp := push32Be tcp seq
  tcp := push32Be tcp ack
  tcp := (tcp.push 0x50).push flags -- data offset = 5 (20B)
  tcp := push16Be tcp 65535         -- window
  tcp := push16Be tcp 0             -- checksum placeholder
  tcp := push16Be tcp 0             -- urgent ptr
  for i in [:payload.size] do tcp := tcp.push (byteAt payload i)
  let csum := tcpChecksum srcIp dstIp tcp
  let mut fixed := ByteArray.emptyWithCapacity tcp.size
  for i in [:16] do fixed := fixed.push (byteAt tcp i)
  fixed := push16Be fixed csum
  for i in [18:tcp.size] do fixed := fixed.push (byteAt tcp i)
  return buildIpv4EthFrame srcMac dstMac srcIp dstIp 6 fixed

/-! ## 4. Pure Self-Test -/

def selfTest : Bool := Id.run do
  let myIp : UInt32 := 0xC0A802D6
  let peerIp : UInt32 := 0xC0A80265
  let myMac := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]
  let peerMac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01]
  let fmtOk := ipv4Str myIp == "192.168.2.214" && macStr myMac == "02:51:10:b4:00:01"
  let garp := buildGratuitousArp myIp myMac
  let garpOk := garp.size == 42 && rd16Be garp 12 == 0x0806 && rd32Be garp 28 == myIp && rd32Be garp 38 == myIp
  let mut arpReq := ByteArray.emptyWithCapacity 42
  for _ in [:6] do arpReq := arpReq.push 0xFF
  for i in [:6] do arpReq := arpReq.push (byteAt peerMac i)
  arpReq := push16Be arpReq 0x0806
  arpReq := push16Be arpReq 0x0001
  arpReq := push16Be arpReq 0x0800
  arpReq := (arpReq.push 6).push 4
  arpReq := push16Be arpReq 0x0001
  for i in [:6] do arpReq := arpReq.push (byteAt peerMac i)
  arpReq := push32Be arpReq peerIp
  for _ in [:6] do arpReq := arpReq.push 0
  arpReq := push32Be arpReq myIp
  let arpOk := match handleArp myIp myMac arpReq with
    | some rep => rep.size == 42 && rd16Be rep 20 == 2 && rd32Be rep 28 == myIp && bytesEq (sliceBytes rep 22 6) myMac
    | none => false
  let mut icmpPay := ByteArray.emptyWithCapacity 12
  icmpPay := (icmpPay.push 8).push 0
  icmpPay := push16Be icmpPay 0
  icmpPay := push32Be icmpPay 0x12340001
  icmpPay := push32Be icmpPay 0x53494C4F
  let icmpReq := buildIpv4EthFrame peerMac myMac peerIp myIp 1 icmpPay
  let icmpOk := match handleIcmpEcho myIp myMac icmpReq with
    | some rep =>
      rep.size == 46 && byteAt rep 34 == 0 && rd32Be rep 26 == myIp &&
      inetChecksum rep 14 20 == 0 && inetChecksum rep 34 12 == 0
    | none => false
  let tcpFrm := buildTcpFrame myMac peerMac myIp peerIp 5112 54321 0x100 0x200 0x18 "OK".toUTF8
  let tcpOk := tcpFrm.size == 56 && rd16Be tcpFrm 12 == 0x0800 && byteAt tcpFrm 23 == 6 &&
    inetChecksum tcpFrm 14 20 == 0 && tcpChecksum myIp peerIp (sliceBytes tcpFrm 34 22) == 0
  return fmtOk && garpOk && arpOk && icmpOk && tcpOk

end Packet

end SiloNet
