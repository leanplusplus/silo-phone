import SiloPlatform.Types
import Common.ServiceAbi

/-! # NetGuest.NetStack — Pure-Lean 4 EL1 Network Stack (`Eth/ARP/IPv4/UDP/DNS/TCP/HTTP`)

Adapted from `SiloMirage.NetStack` and `SiloEl2.Beeper` for isolated EL1 execution:
  - Uses parameterized `Common.ServiceAbi.L2Transport` (Stage-2 SPSC L2 RX/TX rings at
    `0x08000`/`0x18000` or custom driver guest ring bases, plus loopback queues for unit tests).
  - Provides ARP resolution + automatic ARP responder + short ARP cache.
  - Provides UDP, DNS A-record resolution (with IPv4 literal fast-path), TCP 3-way handshake,
    chunked TX, sequence-ordered RX, and HTTP/1.0 GET/POST/PUT/PATCH/DELETE.
  - Bridges `VoiceGuest` UDP datagrams over Stage-2 `net_sock_tx_ring` (`0x0F0000`) and
    `net_sock_rx_ring` (`0x100000`).
-/

namespace NetGuest

namespace NetStack

open Common.ServiceAbi

structure TcpSeg where
  flags   : UInt8 := 0
  seq     : UInt32 := 0
  ack     : UInt32 := 0
  payload : ByteArray := ByteArray.emptyWithCapacity 0

instance : Inhabited TcpSeg where
  default := { flags := 0, seq := 0, ack := 0, payload := ByteArray.emptyWithCapacity 0 }

structure ArpEntry where
  ipBe : UInt32 := 0
  mac  : ByteArray := ByteArray.emptyWithCapacity 0

instance : Inhabited ArpEntry where
  default := { ipBe := 0, mac := ByteArray.emptyWithCapacity 0 }

structure NetState where
  ephemPort : UInt16 := 52100
  arpCache  : List ArpEntry := []

instance : Inhabited NetState where
  default := { ephemPort := 52100, arpCache := [] }

@[inline] private def pushBe16B (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

@[inline] private def pushBe32B (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

def macToBytes (hi : UInt16) (lo : UInt32) : ByteArray :=
  pushBe32B (pushBe16B (ByteArray.emptyWithCapacity 6) hi) lo

def pushSlice (dst : ByteArray) (src : @& ByteArray) (off len : Nat) : ByteArray := Id.run do
  let mut out := dst
  for i in [:len] do
    if off + i < src.size then
      out := out.push (src.get! (off + i))
  return out

def appendSlice (dst : ByteArray) (src : @& ByteArray) (off len : Nat) : ByteArray :=
  pushSlice dst src off len

def sliceBytes (src : @& ByteArray) (off len : Nat) : ByteArray :=
  pushSlice (ByteArray.emptyWithCapacity len) src off len

def pushAscii (dst : ByteArray) (s : String) : ByteArray :=
  let utf := s.toUTF8
  pushSlice dst utf 0 utf.size

def bytesEqSlice (a : @& ByteArray) (offA : Nat) (b : @& ByteArray) (offB len : Nat) : Bool := Id.run do
  if a.size < offA + len || b.size < offB + len then
    return false
  for i in [:len] do
    if a.get! (offA + i) != b.get! (offB + i) then
      return false
  return true

def rfc1071Sum (buf : @& ByteArray) (off len : Nat) (init : UInt32 := 0) : UInt32 := Id.run do
  let mut sum := init
  let pairs := len / 2
  for i in [:pairs] do
    let w := ((buf.get! (off + i * 2)).toUInt32 <<< 8) ||| (buf.get! (off + i * 2 + 1)).toUInt32
    sum := sum + w
  if len % 2 == 1 then
    sum := sum + ((buf.get! (off + len - 1)).toUInt32 <<< 8)
  return sum

def rfc1071Finish (initSum : UInt32) : UInt16 := Id.run do
  let mut s := initSum
  for _ in [:4] do
    let hi := s >>> 16
    if hi == 0 then break
    s := (s &&& 0xFFFF) + hi
  return ~~~s.toUInt16

def ipv4PseudoSum (srcIp dstIp : UInt32) (proto : UInt8) (l4Len : UInt16) : UInt32 :=
  let m : UInt32 := 0xFFFF
  ((srcIp >>> 16) &&& m) + (srcIp &&& m) +
  ((dstIp >>> 16) &&& m) + (dstIp &&& m) +
  proto.toUInt32 + l4Len.toUInt32

private def writeBe16At (b : ByteArray) (off : Nat) (v : UInt16) : ByteArray :=
  (b.set! off (v >>> 8).toUInt8).set! (off + 1) v.toUInt8

private def pushEthHdr (dstMac srcMac : @& ByteArray) (ethType : UInt16) (cap : Nat) : ByteArray :=
  let b := ByteArray.emptyWithCapacity cap
  let b := pushSlice b dstMac 0 6
  let b := pushSlice b srcMac 0 6
  pushBe16B b ethType

private def pushIpv4Hdr (b : ByteArray) (srcIp dstIp : UInt32) (proto : UInt8) (totLen ident : UInt16) : ByteArray :=
  let hdrStart := b.size
  let b := (b.push 0x45).push 0x00
  let b := pushBe16B b totLen
  let b := pushBe16B b ident
  let b := pushBe16B b 0x4000
  let b := (b.push 64).push proto
  let b := pushBe16B b 0
  let b := pushBe32B b srcIp
  let b := pushBe32B b dstIp
  let csum := rfc1071Finish (rfc1071Sum b hdrStart 20)
  writeBe16At b (hdrStart + 10) csum

-- ============================================================================
-- ARP
-- ============================================================================

def buildArpRequest (srcMac : @& ByteArray) (srcIp targetIp : UInt32) : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 42
  for _ in [:6] do
    f := f.push 0xFF
  f := pushSlice f srcMac 0 6
  f := pushBe16B f 0x0806
  f := pushBe16B f 1
  f := pushBe16B f 0x0800
  f := (f.push 6).push 4
  f := pushBe16B f 1
  f := pushSlice f srcMac 0 6
  f := pushBe32B f srcIp
  for _ in [:6] do
    f := f.push 0
  f := pushBe32B f targetIp
  return f

def buildArpReply (srcMac dstMac : @& ByteArray) (srcIp targetIp : UInt32) : ByteArray :=
  let f := pushEthHdr dstMac srcMac 0x0806 42
  let f := pushBe16B f 1
  let f := pushBe16B f 0x0800
  let f := (f.push 6).push 4
  let f := pushBe16B f 2
  let f := pushSlice f srcMac 0 6
  let f := pushBe32B f srcIp
  let f := pushSlice f dstMac 0 6
  pushBe32B f targetIp

def parseArpReply (frame : @& ByteArray) (wantIp : UInt32) : Option ByteArray :=
  if frame.size < 42 then none
  else
    let hdr : SiloPlatform.EthHdr := ⟨
      SiloPlatform.read16Be frame 0, SiloPlatform.read32Be frame 2,
      SiloPlatform.read16Be frame 6, SiloPlatform.read32Be frame 8,
      SiloPlatform.read16Be frame 12
    ⟩
    if !SiloPlatform.ethHdrSrcMatch hdr 0x0806 then none
    else if SiloPlatform.read16Be frame 14 != 1 || SiloPlatform.read16Be frame 16 != 0x0800 then none
    else if frame.get! 18 != 6 || frame.get! 19 != 4 then none
    else if SiloPlatform.read16Be frame 20 != 2 then none
    else if SiloPlatform.read32Be frame 28 != wantIp then none
    else some (sliceBytes frame 22 6)

def maybeReplyArp (l2 : @& L2Transport) (myMac : @& ByteArray) (myIp : UInt32) (frame : @& ByteArray) : BaseIO Bool := do
  if myIp == 0 || frame.size < 42 then return false
  if SiloPlatform.read16Be frame 12 != 0x0806 then return false
  if SiloPlatform.read16Be frame 14 != 1 || SiloPlatform.read16Be frame 16 != 0x0800 then return false
  if frame.get! 18 != 6 || frame.get! 19 != 4 || SiloPlatform.read16Be frame 20 != 1 then return false
  if SiloPlatform.read32Be frame 38 != myIp then return false
  let sha := sliceBytes frame 22 6
  let spa := SiloPlatform.read32Be frame 28
  let rep := buildArpReply myMac sha myIp spa
  l2.sendTx rep

private partial def arpLoop
    (sys : @& GuestSys) (l2 : @& L2Transport) (req : @& ByteArray) (myMac : @& ByteArray) (myIp targetIp : UInt32)
    (t0 timeoutMs nextTx : UInt64) (rem : Nat) : BaseIO (Option ByteArray) := do
  if rem == 0 then return none
  let now ← sys.nowMs
  let nextTx' := if now >= nextTx then now + 150 else nextTx
  if now >= nextTx then
    let _ ← l2.sendTx req
  match ← l2.pollRx with
  | some f =>
    let _ ← maybeReplyArp l2 myMac myIp f
    match parseArpReply f targetIp with
    | some mac => return some mac
    | none => arpLoop sys l2 req myMac myIp targetIp t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    sys.yieldTick
    arpLoop sys l2 req myMac myIp targetIp t0 timeoutMs nextTx' (rem - 1)

def arpResolve (sys : @& GuestSys) (l2 : @& L2Transport) (stRef : IO.Ref NetState)
    (myMac : @& ByteArray) (myIp targetIp : UInt32) (timeoutMs : UInt64 := 900) : BaseIO (Option ByteArray) := do
  let st ← stRef.get
  if let some hit := st.arpCache.find? (fun e => e.ipBe == targetIp) then
    return some hit.mac
  let req := buildArpRequest myMac myIp targetIp
  let t0 ← sys.nowMs
  match ← arpLoop sys l2 req myMac myIp targetIp t0 timeoutMs t0 2000 with
  | none => return none
  | some mac =>
    let stNow ← stRef.get
    let filtered := stNow.arpCache.filter (fun e => e.ipBe != targetIp)
    let trimmed := if filtered.length >= 16 then filtered.take 15 else filtered
    stRef.set { stNow with arpCache := { ipBe := targetIp, mac := mac } :: trimmed }
    return some mac

def nextEphemPort (stRef : IO.Ref NetState) : BaseIO UInt16 := do
  let st ← stRef.get
  let p := st.ephemPort
  let nxt : UInt16 := if p >= 60000 then 52100 else p + 1
  stRef.set { st with ephemPort := nxt }
  return p

-- ============================================================================
-- UDP & DNS (A-record query/response + IPv4 literal parser)
-- ============================================================================

def buildIpv4Udp (dstMac srcMac : @& ByteArray) (srcIp dstIp : UInt32) (sport dport : UInt16) (pay : @& ByteArray) : ByteArray :=
  let udpLen : UInt16 := (8 + pay.size).toUInt16
  let totLen : UInt16 := 20 + udpLen
  let f := pushEthHdr dstMac srcMac 0x0800 (14 + totLen.toNat)
  let f := pushIpv4Hdr f srcIp dstIp 17 totLen 0x4100
  let uStart := f.size
  let f := pushBe16B f sport
  let f := pushBe16B f dport
  let f := pushBe16B f udpLen
  let f := pushBe16B f 0
  let f := pushSlice f pay 0 pay.size
  let psum := ipv4PseudoSum srcIp dstIp 17 udpLen
  let ucsum := rfc1071Finish (rfc1071Sum f uStart udpLen.toNat psum)
  let ucsum := if ucsum == 0 then 0xFFFF else ucsum
  writeBe16At f (uStart + 6) ucsum

def parseIpv4Udp (frame : @& ByteArray) (wantDstIp : UInt32) (wantDport : UInt16) : Option (UInt32 × UInt16 × ByteArray) := Id.run do
  if frame.size < 42 then return none
  if SiloPlatform.read16Be frame 12 != 0x0800 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || 14 + ihl + 8 > frame.size then return none
  let ip : SiloPlatform.Ipv4Hdr := ⟨
    SiloPlatform.read32Be frame 26, SiloPlatform.read32Be frame 30,
    frame.get! 23, ihl.toUInt16, SiloPlatform.read16Be frame 16
  ⟩
  let uOff := 14 + ihl
  let udp : SiloPlatform.UdpHdr := ⟨
    SiloPlatform.read16Be frame uOff,
    SiloPlatform.read16Be frame (uOff + 2),
    SiloPlatform.read16Be frame (uOff + 4)
  ⟩
  if !SiloPlatform.ipv4IsUdpFor ip udp wantDport || (wantDstIp != 0 && ip.dstIp != wantDstIp) then return none
  let uLen := udp.len.toNat
  if uLen < 8 || uOff + uLen > frame.size then return none
  return some (ip.srcIp, udp.srcPort, sliceBytes frame (uOff + 8) (uLen - 8))

def parseIpv4UdpAny (frame : @& ByteArray) : Option (UInt32 × UInt32 × UInt16 × UInt16 × ByteArray) := Id.run do
  if frame.size < 42 then return none
  if SiloPlatform.read16Be frame 12 != 0x0800 then return none
  if (frame.get! 14 >>> 4) != 4 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || 14 + ihl + 8 > frame.size then return none
  if frame.get! 23 != 17 then return none
  let srcIp := SiloPlatform.read32Be frame 26
  let dstIp := SiloPlatform.read32Be frame 30
  let uOff := 14 + ihl
  let sport := SiloPlatform.read16Be frame uOff
  let dport := SiloPlatform.read16Be frame (uOff + 2)
  let uLen := (SiloPlatform.read16Be frame (uOff + 4)).toNat
  if uLen < 8 || uOff + uLen > frame.size then return none
  return some (srcIp, dstIp, sport, dport, sliceBytes frame (uOff + 8) (uLen - 8))

def parseIpv4Literal? (host : String) : Option UInt32 := Id.run do
  let bs := host.toUTF8
  if bs.size < 7 || bs.size > 15 then return none
  let mut octs : List UInt32 := []
  let mut cur : Nat := 0
  let mut digits : Nat := 0
  for i in [:bs.size] do
    let b := bs.get! i
    if b >= 0x30 && b <= 0x39 then
      cur := cur * 10 + (b - 0x30).toNat
      digits := digits + 1
      if cur > 255 || digits > 3 then return none
    else if b == 0x2E then
      if digits == 0 then return none
      octs := octs ++ [cur.toUInt32]
      cur := 0
      digits := 0
    else
      return none
  if digits == 0 then return none
  octs := octs ++ [cur.toUInt32]
  match octs with
  | [a, b, c, d] => some ((a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d)
  | _ => none

def buildDnsQueryA (txid : UInt16) (labels : List String) : ByteArray := Id.run do
  let mut q := ByteArray.emptyWithCapacity 64
  q := pushBe16B q txid
  q := pushBe16B q 0x0100
  q := pushBe16B q 1
  q := pushBe16B q 0
  q := pushBe16B q 0
  q := pushBe16B q 0
  for lbl in labels do
    let u := lbl.toUTF8
    q := q.push u.size.toUInt8
    q := pushSlice q u 0 u.size
  q := q.push 0
  q := pushBe16B q 1
  q := pushBe16B q 1
  return q

def splitHostLabels (host : String) : List String :=
  (strSplitOn host ".").filter (fun s => !s.isEmpty)

private partial def skipDnsName (pkt : @& ByteArray) (pos fuel : Nat) : Option Nat :=
  if fuel == 0 || pos >= pkt.size then none
  else
    let len := (pkt.get! pos).toNat
    if len == 0 then some (pos + 1)
    else if (len &&& 0xC0) == 0xC0 then
      if pos + 2 <= pkt.size then some (pos + 2) else none
    else
      if pos + 1 + len <= pkt.size then skipDnsName pkt (pos + 1 + len) (fuel - 1) else none

def parseDnsAnswerA (pkt : @& ByteArray) (wantTxid : UInt16) : Option UInt32 := Id.run do
  if pkt.size < 12 then return none
  if SiloPlatform.read16Be pkt 0 != wantTxid then return none
  let flags := SiloPlatform.read16Be pkt 2
  if (flags &&& 0x800F) != 0x8000 then return none
  let qd := (SiloPlatform.read16Be pkt 4).toNat
  let an := (SiloPlatform.read16Be pkt 6).toNat
  let mut pos := 12
  for _ in [:qd] do
    match skipDnsName pkt pos 32 with
    | none => return none
    | some np => pos := np + 4
    if pos > pkt.size then return none
  for _ in [:an] do
    match skipDnsName pkt pos 32 with
    | none => return none
    | some np =>
      if np + 10 > pkt.size then return none
      let rtype := SiloPlatform.read16Be pkt np
      let rclass := SiloPlatform.read16Be pkt (np + 2)
      let rdlen := (SiloPlatform.read16Be pkt (np + 8)).toNat
      let rdata := np + 10
      if rdata + rdlen > pkt.size then return none
      if rtype == 1 && rclass == 1 && rdlen == 4 then
        return some (SiloPlatform.read32Be pkt rdata)
      pos := rdata + rdlen
  return none

private partial def dnsLoop
    (sys : @& GuestSys) (l2 : @& L2Transport) (frm : @& ByteArray)
    (myIp : UInt32) (sport txid : UInt16) (t0 timeoutMs nextTx : UInt64) (rem : Nat) : BaseIO (Option UInt32) := do
  if rem == 0 then return none
  let now ← sys.nowMs
  let nextTx' := if now >= nextTx then now + 250 else nextTx
  if now >= nextTx then
    let _ ← l2.sendTx frm
  match ← l2.pollRx with
  | some f =>
    match parseIpv4Udp f myIp sport with
    | some (_, sp, pay) =>
      if sp == 53 then
        match parseDnsAnswerA pay txid with
        | some ip => return some ip
        | none => dnsLoop sys l2 frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)
      else
        dnsLoop sys l2 frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)
    | none => dnsLoop sys l2 frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    sys.yieldTick
    dnsLoop sys l2 frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)

def dnsResolveA (sys : @& GuestSys) (l2 : @& L2Transport) (stRef : IO.Ref NetState)
    (dstMac myMac : @& ByteArray) (myIp dnsIp : UInt32) (host : String)
    (timeoutMs : UInt64 := 1800) : BaseIO (Option UInt32) := do
  if let some lit := parseIpv4Literal? host then
    return some lit
  let labels := splitHostLabels host
  if labels.isEmpty then return none
  let rnd ← sys.randomBytes 4
  let txid : UInt16 := if rnd.size >= 2 then SiloPlatform.read16Be rnd 0 else 0x5110
  let sport ← nextEphemPort stRef
  let q := buildDnsQueryA txid labels
  let frm := buildIpv4Udp dstMac myMac myIp dnsIp sport 53 q
  let t0 ← sys.nowMs
  dnsLoop sys l2 frm myIp sport txid t0 timeoutMs t0 2000

-- ============================================================================
-- TCP Client & HTTP/1.0
-- ============================================================================

def buildIpv4Tcp (dstMac srcMac : @& ByteArray) (srcIp dstIp : UInt32) (sport dport : UInt16)
    (seq ack : UInt32) (flags : UInt8) (win : UInt16) (pay : @& ByteArray) : ByteArray :=
  let tcpLen : UInt16 := (20 + pay.size).toUInt16
  let totLen : UInt16 := 20 + tcpLen
  let f := pushEthHdr dstMac srcMac 0x0800 (14 + totLen.toNat)
  let f := pushIpv4Hdr f srcIp dstIp 6 totLen (seq &&& 0xFFFF).toUInt16
  let tStart := f.size
  let f := pushBe16B f sport
  let f := pushBe16B f dport
  let f := pushBe32B f seq
  let f := pushBe32B f ack
  let f := (f.push 0x50).push flags
  let f := pushBe16B f win
  let f := pushBe16B f 0
  let f := pushBe16B f 0
  let f := pushSlice f pay 0 pay.size
  let psum := ipv4PseudoSum srcIp dstIp 6 tcpLen
  let csum := rfc1071Finish (rfc1071Sum f tStart tcpLen.toNat psum)
  writeBe16At f (tStart + 16) csum

def parseIpv4Tcp (frame : @& ByteArray) (wantSrcIp wantDstIp : UInt32) (wantSport wantDport : UInt16) : Option TcpSeg := Id.run do
  if frame.size < 54 then return none
  if SiloPlatform.read16Be frame 12 != 0x0800 then return none
  if frame.get! 23 != 6 then return none
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  let ipTot := (SiloPlatform.read16Be frame 16).toNat
  if ihl < 20 || ipTot < ihl + 20 || 14 + ipTot > frame.size then return none
  if SiloPlatform.read32Be frame 26 != wantSrcIp || SiloPlatform.read32Be frame 30 != wantDstIp then return none
  let tOff := 14 + ihl
  if SiloPlatform.read16Be frame tOff != wantSport || SiloPlatform.read16Be frame (tOff + 2) != wantDport then return none
  let doff := ((frame.get! (tOff + 12) >>> 4) &&& 0x0F).toNat * 4
  if doff < 20 || tOff + doff > 14 + ipTot then return none
  let payLen := (14 + ipTot) - (tOff + doff)
  return some {
    flags   := frame.get! (tOff + 13)
    seq     := SiloPlatform.read32Be frame (tOff + 4)
    ack     := SiloPlatform.read32Be frame (tOff + 8)
    payload := sliceBytes frame (tOff + doff) payLen
  }

def extractStatusLine (http : @& ByteArray) : String := Id.run do
  let mut chars : List Char := []
  let maxN := if http.size < 96 then http.size else 96
  for i in [:maxN] do
    let b := http.get! i
    if b == 13 || b == 10 then break
    if b >= 0x20 && b <= 0x7E then
      chars := Char.ofNat b.toNat :: chars
  return String.ofList chars.reverse

def parseHttpStatusCode (http : @& ByteArray) : UInt16 := Id.run do
  let mut sp : Nat := 0
  let maxN := if http.size < 64 then http.size else 64
  for i in [:maxN] do
    let b := http.get! i
    if b == 13 || b == 10 then break
    if b == 0x20 then
      sp := i + 1
      break
  if sp == 0 || sp + 3 > http.size then return 0
  let c0 := http.get! sp
  let c1 := http.get! (sp + 1)
  let c2 := http.get! (sp + 2)
  if c0 >= 0x30 && c0 <= 0x39 && c1 >= 0x30 && c1 <= 0x39 && c2 >= 0x30 && c2 <= 0x39 then
    return ((c0 - 0x30).toNat * 100 + (c1 - 0x30).toNat * 10 + (c2 - 0x30).toNat).toUInt16
  return 0

def findHttpHeaderEnd (http : @& ByteArray) : Option Nat := Id.run do
  if http.size < 4 then return none
  for i in [:http.size - 3] do
    if http.get! i == 13 && http.get! (i + 1) == 10 && http.get! (i + 2) == 13 && http.get! (i + 3) == 10 then
      return some (i + 4)
  return none

private partial def httpSynLoop
    (sys : @& GuestSys) (l2 : @& L2Transport) (synFrm : @& ByteArray) (myMac : @& ByteArray)
    (myIp serverIp : UInt32) (sport dport : UInt16) (mySeq : UInt32)
    (t0 timeoutMs nextTx : UInt64) (rem : Nat) : BaseIO (Option UInt32) := do
  if rem == 0 then return none
  let now ← sys.nowMs
  let nextTx' := if now >= nextTx then now + 200 else nextTx
  if now >= nextTx then
    let _ ← l2.sendTx synFrm
  match ← l2.pollRx with
  | some f =>
    let _ ← maybeReplyArp l2 myMac myIp f
    match parseIpv4Tcp f serverIp myIp dport sport with
    | some seg =>
      if (seg.flags &&& 0x12) == 0x12 && seg.ack == mySeq then
        return some (seg.seq + 1)
      httpSynLoop sys l2 synFrm myMac myIp serverIp sport dport mySeq t0 timeoutMs nextTx' (rem - 1)
    | none => httpSynLoop sys l2 synFrm myMac myIp serverIp sport dport mySeq t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    sys.yieldTick
    httpSynLoop sys l2 synFrm myMac myIp serverIp sport dport mySeq t0 timeoutMs nextTx' (rem - 1)

private partial def httpRxLoop
    (sys : @& GuestSys) (l2 : @& L2Transport) (dstMac myMac : @& ByteArray)
    (myIp serverIp : UInt32) (sport dport : UInt16)
    (t0 timeoutMs : UInt64) (mySeq srvSeq : UInt32)
    (acc : ByteArray) (rem : Nat) : BaseIO (Option ByteArray) := do
  if rem == 0 then
    if acc.size > 0 then return some acc
    return none
  let now ← sys.nowMs
  match ← l2.pollRx with
  | some f =>
    match parseIpv4Tcp f serverIp myIp dport sport with
    | some seg =>
      let mut acc' := acc
      let mut srv' := srvSeq
      if seg.payload.size > 0 && seg.seq == srvSeq then
        acc' := appendSlice acc' seg.payload 0 seg.payload.size
        srv' := srvSeq + seg.payload.size.toUInt32
        let ackPkt := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq srv' 0x10 16384 (ByteArray.emptyWithCapacity 0)
        let _ ← l2.sendTx ackPkt
      if (seg.flags &&& 0x01) != 0 then
        let srvFin := srv' + 1
        let finPkt := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq srvFin 0x11 16384 (ByteArray.emptyWithCapacity 0)
        let _ ← l2.sendTx finPkt
        if acc'.size > 0 then return some acc'
        return none
      httpRxLoop sys l2 dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srv' acc' (rem - 1)
    | none =>
      httpRxLoop sys l2 dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srvSeq acc (rem - 1)
  | none =>
    if acc.size > 0 && now - t0 >= 600 then
      return some acc
    if now - t0 >= timeoutMs then
      if acc.size > 0 then return some acc
      return none
    sys.yieldTick
    httpRxLoop sys l2 dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srvSeq acc (rem - 1)

def sendTcpChunked (l2 : @& L2Transport) (dstMac myMac : @& ByteArray)
    (myIp serverIp : UInt32) (sport dport : UInt16)
    (mySeq0 srvSeq : UInt32) (bytes : @& ByteArray) : BaseIO UInt32 := do
  let mut seq := mySeq0
  let mut off : Nat := 0
  while off < bytes.size do
    let rem := bytes.size - off
    let chunk := if rem <= 1400 then rem else 1400
    let sub := sliceBytes bytes off chunk
    let frm := buildIpv4Tcp dstMac myMac myIp serverIp sport dport seq srvSeq 0x18 16384 sub
    let _ ← l2.sendTx frm
    seq := seq + chunk.toUInt32
    off := off + chunk
  return seq

def httpExchangeRaw (sys : @& GuestSys) (l2 : @& L2Transport) (stRef : IO.Ref NetState)
    (dstMac myMac : @& ByteArray) (myIp serverIp : UInt32) (dport : UInt16)
    (reqBytes : @& ByteArray) (timeoutMs : UInt64 := 2500) : BaseIO (Option ByteArray) := do
  let empty := ByteArray.emptyWithCapacity 0
  let sport ← nextEphemPort stRef
  let rnd ← sys.randomBytes 4
  let iss : UInt32 := if rnd.size >= 4 then SiloPlatform.read32Be rnd 0 else 0x51100001
  let synFrm := buildIpv4Tcp dstMac myMac myIp serverIp sport dport iss 0 0x02 8192 empty
  let t0 ← sys.nowMs
  let mySeq0 : UInt32 := iss + 1
  let some srvSeq ← httpSynLoop sys l2 synFrm myMac myIp serverIp sport dport mySeq0 t0 timeoutMs t0 2000
    | return none
  let ackFrm := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq0 srvSeq 0x10 16384 empty
  let _ ← l2.sendTx ackFrm
  let mySeq1 ← sendTcpChunked l2 dstMac myMac myIp serverIp sport dport mySeq0 srvSeq reqBytes
  httpRxLoop sys l2 dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq1 srvSeq empty 4000

-- ============================================================================
-- Stage-2 SPSC L2 Ring Transport (`0x08000` / `0x18000` or custom base)
-- ============================================================================

private def l2SlotBytes : UInt64 := 2048
private def l2RingUsableSlots : UInt32 := 31

def mkStage2L2Transport (shm : MemBus) (rxRingOff txRingOff : UInt64)
    (cfgRef : IO.Ref SiloPlatform.NetConfig) (kickFn : BaseIO Unit) : L2Transport := {
  netConfig := cfgRef.get
  pollRx := do
    shm.dcacheCivac rxRingOff 192
    let t ← shm.rd32 (rxRingOff + 0x40)
    shm.dmb
    let h ← shm.rd32 rxRingOff
    if h == t then return none
    let slotIdx := t % l2RingUsableSlots
    let slotOff := rxRingOff + 2048 + slotIdx.toUInt64 * l2SlotBytes
    shm.dcacheCivac slotOff l2SlotBytes
    let lenFlags ← shm.rd32 slotOff
    let len := lenFlags &&& 0xFFFF
    let clamped := if len > l2MaxFrame then l2MaxFrame else len
    let frame ← if clamped > 0 then shm.readBytes (slotOff + 64) clamped else pure (ByteArray.emptyWithCapacity 0)
    shm.dmb
    shm.wr32 (rxRingOff + 0x40) (t + 1)
    shm.dmb
    shm.dcacheCivac (rxRingOff + 0x40) 64
    if frame.size == 0 then return none
    return some frame
  sendTx := fun frame => do
    if frame.size == 0 || frame.size > l2MaxFrame.toNat then return false
    shm.dcacheCivac txRingOff 192
    let h ← shm.rd32 txRingOff
    shm.dmb
    let t ← shm.rd32 (txRingOff + 0x40)
    if (h - t) >= l2RingUsableSlots then
      let d ← shm.rd32 (txRingOff + 0x84)
      shm.wr32 (txRingOff + 0x84) (d + 1)
      shm.dcacheCivac (txRingOff + 0x80) 64
      return false
    let slotIdx := h % l2RingUsableSlots
    let slotOff := txRingOff + 2048 + slotIdx.toUInt64 * l2SlotBytes
    shm.wr32 slotOff frame.size.toUInt32
    shm.writeBytes (slotOff + 64) frame 0 frame.size.toUInt32
    shm.dcacheCivac slotOff (64 + frame.size.toUInt64)
    shm.dmb
    shm.wr32 txRingOff (h + 1)
    shm.dmb
    shm.dcacheCivac txRingOff 64
    kickFn
    return true
}

end NetStack

end NetGuest
