import SiloPlatform.Types

/-! Portable Pure-Lean 4 MirageOS Network Stack (`Ethernet + ARP + IPv4 + UDP + DNS + TCP + HTTP/1.0`)
    using linear `@* ByteArray` builders & `StackAlloc` header structs against `SiloPlatform.PlatformEnv`. -/

namespace SiloMirage

namespace NetStack

structure TcpSeg where
  flags   : UInt8
  seq     : UInt32
  ack     : UInt32
  payload : ByteArray

def macToBytes (hi : UInt16) (lo : UInt32) : @* ByteArray :=
  let b := ByteArray.emptyWithCapacity 6
  let b := SiloPlatform.pushBe16 b hi
  SiloPlatform.pushBe32 b lo

def pushSlice (dst : @* ByteArray) (src : @& ByteArray) (off len : Nat) : @* ByteArray := Id.run do
  let mut out := dst
  for i in [:len] do
    out := out.push (src.get! (off + i))
  return out

def sliceBytes (src : @& ByteArray) (off len : Nat) : @* ByteArray :=
  pushSlice (ByteArray.emptyWithCapacity len) src off len

def pushAscii (dst : @* ByteArray) (s : String) : @* ByteArray :=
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

private def writeBe16At (b : @* ByteArray) (off : Nat) (v : UInt16) : @* ByteArray :=
  (b.set! off (v >>> 8).toUInt8).set! (off + 1) v.toUInt8

private def pushEthHdr (dstMac srcMac : @& ByteArray) (ethType : UInt16) (cap : Nat) : @* ByteArray :=
  let b := ByteArray.emptyWithCapacity cap
  let b := pushSlice b dstMac 0 6
  let b := pushSlice b srcMac 0 6
  SiloPlatform.pushBe16 b ethType

private def pushIpv4Hdr (b : @* ByteArray) (srcIp dstIp : UInt32) (proto : UInt8) (totLen ident : UInt16) : @* ByteArray :=
  let hdrStart := b.size
  let b := (b.push 0x45).push 0x00
  let b := SiloPlatform.pushBe16 b totLen
  let b := SiloPlatform.pushBe16 b ident
  let b := SiloPlatform.pushBe16 b 0x4000
  let b := (b.push 64).push proto
  let b := SiloPlatform.pushBe16 b 0
  let b := SiloPlatform.pushBe32 b srcIp
  let b := SiloPlatform.pushBe32 b dstIp
  let csum := rfc1071Finish (rfc1071Sum b hdrStart 20)
  writeBe16At b (hdrStart + 10) csum

-- ============================================================================
-- ARP
-- ============================================================================

def buildArpRequest (srcMac : @& ByteArray) (srcIp targetIp : UInt32) : @* ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 42
  for _ in [:6] do
    f := f.push 0xFF
  f := pushSlice f srcMac 0 6
  f := SiloPlatform.pushBe16 f 0x0806
  f := SiloPlatform.pushBe16 f 1
  f := SiloPlatform.pushBe16 f 0x0800
  f := (f.push 6).push 4
  f := SiloPlatform.pushBe16 f 1
  f := pushSlice f srcMac 0 6
  f := SiloPlatform.pushBe32 f srcIp
  for _ in [:6] do
    f := f.push 0
  f := SiloPlatform.pushBe32 f targetIp
  return f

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

private partial def arpLoop
    (env : @& SiloPlatform.PlatformEnv) (req : @& ByteArray)
    (targetIp : UInt32) (t0 timeoutMs nextTx : UInt64) (rem : Nat) : BaseIO (Option ByteArray) := do
  if rem == 0 then return none
  let now ← env.clock.nowMs
  let nextTx' := if now >= nextTx then now + 150 else nextTx
  if now >= nextTx then
    let _ ← env.net.sendTx req
  match ← env.net.pollRx with
  | some f =>
    match parseArpReply f targetIp with
    | some mac => return some mac
    | none => arpLoop env req targetIp t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    env.net.yieldTick
    arpLoop env req targetIp t0 timeoutMs nextTx' (rem - 1)

def arpResolve (env : @& SiloPlatform.PlatformEnv) (myMac : @& ByteArray) (myIp targetIp : UInt32) (timeoutMs : UInt64) : BaseIO (Option ByteArray) := do
  let req := buildArpRequest myMac myIp targetIp
  let t0 ← env.clock.nowMs
  arpLoop env req targetIp t0 timeoutMs t0 5000

-- ============================================================================
-- UDP & DNS (A record query / response)
-- ============================================================================

def buildIpv4Udp (dstMac srcMac : @& ByteArray) (srcIp dstIp : UInt32) (sport dport : UInt16) (pay : @& ByteArray) : @* ByteArray :=
  let udpLen : UInt16 := (8 + pay.size).toUInt16
  let totLen : UInt16 := 20 + udpLen
  let f := pushEthHdr dstMac srcMac 0x0800 (14 + totLen.toNat)
  let f := pushIpv4Hdr f srcIp dstIp 17 totLen 0x4100
  let uStart := f.size
  let f := SiloPlatform.pushBe16 f sport
  let f := SiloPlatform.pushBe16 f dport
  let f := SiloPlatform.pushBe16 f udpLen
  let f := SiloPlatform.pushBe16 f 0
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
  if !SiloPlatform.ipv4IsUdpFor ip udp wantDport || ip.dstIp != wantDstIp then return none
  let uLen := udp.len.toNat
  if uLen < 8 || uOff + uLen > frame.size then return none
  return some (ip.srcIp, udp.srcPort, sliceBytes frame (uOff + 8) (uLen - 8))

def buildDnsQueryA (txid : UInt16) (labels : List String) : @* ByteArray := Id.run do
  let mut q := ByteArray.emptyWithCapacity 64
  q := SiloPlatform.pushBe16 q txid
  q := SiloPlatform.pushBe16 q 0x0100
  q := SiloPlatform.pushBe16 q 1
  q := SiloPlatform.pushBe16 q 0
  q := SiloPlatform.pushBe16 q 0
  q := SiloPlatform.pushBe16 q 0
  for lbl in labels do
    let u := lbl.toUTF8
    q := q.push u.size.toUInt8
    q := pushSlice q u 0 u.size
  q := q.push 0
  q := SiloPlatform.pushBe16 q 1
  q := SiloPlatform.pushBe16 q 1
  return q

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
    (env : @& SiloPlatform.PlatformEnv) (frm : @& ByteArray)
    (myIp : UInt32) (sport txid : UInt16) (t0 timeoutMs nextTx : UInt64) (rem : Nat) : BaseIO (Option UInt32) := do
  if rem == 0 then return none
  let now ← env.clock.nowMs
  let nextTx' := if now >= nextTx then now + 200 else nextTx
  if now >= nextTx then
    let _ ← env.net.sendTx frm
  match ← env.net.pollRx with
  | some f =>
    match parseIpv4Udp f myIp sport with
    | some (_, sp, pay) =>
      if sp == 53 then
        match parseDnsAnswerA pay txid with
        | some ip => return some ip
        | none => dnsLoop env frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)
      else
        dnsLoop env frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)
    | none => dnsLoop env frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    env.net.yieldTick
    dnsLoop env frm myIp sport txid t0 timeoutMs nextTx' (rem - 1)

def dnsResolveA (env : @& SiloPlatform.PlatformEnv) (dstMac myMac : @& ByteArray)
    (myIp dnsIp : UInt32) (labels : List String) (timeoutMs : UInt64) : BaseIO (Option UInt32) := do
  let txid : UInt16 := 0x5110
  let sport : UInt16 := 53053
  let q := buildDnsQueryA txid labels
  let frm := buildIpv4Udp dstMac myMac myIp dnsIp 53 sport q
  let t0 ← env.clock.nowMs
  dnsLoop env frm myIp sport txid t0 timeoutMs t0 5000

-- ============================================================================
-- TCP Client & HTTP/1.0 GET
-- ============================================================================

def buildIpv4Tcp (dstMac srcMac : @& ByteArray) (srcIp dstIp : UInt32) (sport dport : UInt16)
    (seq ack : UInt32) (flags : UInt8) (win : UInt16) (pay : @& ByteArray) : @* ByteArray :=
  let tcpLen : UInt16 := (20 + pay.size).toUInt16
  let totLen : UInt16 := 20 + tcpLen
  let f := pushEthHdr dstMac srcMac 0x0800 (14 + totLen.toNat)
  let f := pushIpv4Hdr f srcIp dstIp 6 totLen (seq &&& 0xFFFF).toUInt16
  let tStart := f.size
  let f := SiloPlatform.pushBe16 f sport
  let f := SiloPlatform.pushBe16 f dport
  let f := SiloPlatform.pushBe32 f seq
  let f := SiloPlatform.pushBe32 f ack
  let f := (f.push 0x50).push flags
  let f := SiloPlatform.pushBe16 f win
  let f := SiloPlatform.pushBe16 f 0
  let f := SiloPlatform.pushBe16 f 0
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

private partial def httpRxLoop
    (env : @& SiloPlatform.PlatformEnv) (dstMac myMac : @& ByteArray)
    (myIp serverIp : UInt32) (sport dport : UInt16)
    (t0 timeoutMs : UInt64) (mySeq srvSeq : UInt32)
    (rxTotal : Nat) (statusLine : String) (rem : Nat) : BaseIO (Option (String × Nat)) := do
  if rem == 0 then
    if rxTotal > 0 then return some (statusLine, rxTotal)
    return none
  let now ← env.clock.nowMs
  match ← env.net.pollRx with
  | some f =>
    match parseIpv4Tcp f serverIp myIp dport sport with
    | some seg =>
      if seg.payload.size > 0 && seg.seq == srvSeq then
        let st' := if statusLine == "" then extractStatusLine seg.payload else statusLine
        let rx' := rxTotal + seg.payload.size
        let srv' := srvSeq + seg.payload.size.toUInt32
        let ackPkt := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq srv' 0x10 16384 (ByteArray.emptyWithCapacity 0)
        let _ ← env.net.sendTx ackPkt
        httpRxLoop env dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srv' rx' st' (rem - 1)
      else if (seg.flags &&& 0x01) != 0 then
        let srv' := srvSeq + 1
        let finPkt := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq srv' 0x11 16384 (ByteArray.emptyWithCapacity 0)
        let _ ← env.net.sendTx finPkt
        if rxTotal > 0 then return some (statusLine, rxTotal)
        httpRxLoop env dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srv' rxTotal statusLine (rem - 1)
      else
        httpRxLoop env dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srvSeq rxTotal statusLine (rem - 1)
    | none =>
      httpRxLoop env dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srvSeq rxTotal statusLine (rem - 1)
  | none =>
    if rxTotal > 0 && now - t0 >= 600 then
      return some (statusLine, rxTotal)
    if now - t0 >= timeoutMs then
      if rxTotal > 0 then return some (statusLine, rxTotal)
      return none
    env.net.yieldTick
    httpRxLoop env dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srvSeq rxTotal statusLine (rem - 1)

private partial def httpSynLoop
    (env : @& SiloPlatform.PlatformEnv) (synFrm : @& ByteArray)
    (myIp serverIp : UInt32) (sport dport : UInt16)
    (mySeq : UInt32) (t0 timeoutMs nextTx : UInt64) (rem : Nat) : BaseIO (Option UInt32) := do
  if rem == 0 then return none
  let now ← env.clock.nowMs
  let nextTx' := if now >= nextTx then now + 200 else nextTx
  if now >= nextTx then
    let _ ← env.net.sendTx synFrm
  match ← env.net.pollRx with
  | some f =>
    match parseIpv4Tcp f serverIp myIp dport sport with
    | some seg =>
      if (seg.flags &&& 0x12) == 0x12 && seg.ack == mySeq then
        return some (seg.seq + 1)
      httpSynLoop env synFrm myIp serverIp sport dport mySeq t0 timeoutMs nextTx' (rem - 1)
    | none => httpSynLoop env synFrm myIp serverIp sport dport mySeq t0 timeoutMs nextTx' (rem - 1)
  | none =>
    if now - t0 >= timeoutMs then return none
    env.net.yieldTick
    httpSynLoop env synFrm myIp serverIp sport dport mySeq t0 timeoutMs nextTx' (rem - 1)

def httpGet80 (env : @& SiloPlatform.PlatformEnv) (dstMac myMac : @& ByteArray)
    (myIp serverIp : UInt32) (host path : String) (timeoutMs : UInt64) : BaseIO (Option (String × Nat)) := do
  let empty := ByteArray.emptyWithCapacity 0
  let sport : UInt16 := 54321
  let dport : UInt16 := 80
  let iss : UInt32 := 0x51100001
  let synFrm := buildIpv4Tcp dstMac myMac myIp serverIp sport dport iss 0 0x02 8192 empty
  let t0 ← env.clock.nowMs
  let mySeq : UInt32 := iss + 1
  let some srvSeq ← httpSynLoop env synFrm myIp serverIp sport dport mySeq t0 timeoutMs t0 4000
    | return none

  let reqStr := "GET " ++ path ++ " HTTP/1.0\r\nHost: " ++ host ++ "\r\nConnection: close\r\n\r\n"
  let reqPay := pushAscii (ByteArray.emptyWithCapacity reqStr.length) reqStr
  let ackFrm := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq srvSeq 0x10 16384 empty
  let _ ← env.net.sendTx ackFrm
  let reqFrm := buildIpv4Tcp dstMac myMac myIp serverIp sport dport mySeq srvSeq 0x18 16384 reqPay
  let _ ← env.net.sendTx reqFrm
  let mySeq := mySeq + reqPay.size.toUInt32

  httpRxLoop env dstMac myMac myIp serverIp sport dport t0 timeoutMs mySeq srvSeq 0 "" 6000

end NetStack

end SiloMirage
