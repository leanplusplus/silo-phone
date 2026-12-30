import SiloX86.Hal
import SiloX86.IntelNic

/-! # SiloX86.DnsProxy — Pure-Lean 4 Local LAN UDP/53 DNS Forwarder & Short-TTL Cache

Runs on the router's LAN IP (`192.168.77.1:53`, advertised via DHCP Option 6), forwarding and
hedging queries out the currently active WAN port on ephemeral UDP ports `53000..53063`
(strictly disjoint from `Nat44` `40000..41023`). Uses fixed-capacity arrays (64 pending,
64 cache entries) so heap usage stays flat across arbitrary runtime load. -/

namespace SiloX86

namespace DnsProxy

def proxyPortBase  : UInt16 := 53000
def maxPending     : Nat    := 64
def maxCache       : Nat    := 64
def maxCachedBytes : Nat    := 512
def maxKeyBytes    : Nat    := 128
def pendingTtlMs   : UInt64 := 2000
def minCacheTtlSec : UInt32 := 10
def maxCacheTtlSec : UInt32 := 300

/-! ## 1. Pure Byte & Packet Helpers -/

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

private def bytesEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [:a.size] do
    if a.get! i != b.get! i then return false
  return true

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

def buildUdpEthFrame (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32)
    (srcPort dstPort : UInt16) (payload : @& ByteArray) : ByteArray := Id.run do
  let udpLen : UInt16 := (8 + payload.size).toUInt16
  let totalLen : UInt16 := (20 + 8 + payload.size).toUInt16
  let mut ipHdr := ByteArray.emptyWithCapacity 20
  ipHdr := (ipHdr.push 0x45).push 0x00
  ipHdr := push16Be ipHdr totalLen
  ipHdr := push16Be ipHdr 0x6103
  ipHdr := push16Be ipHdr 0x4000
  ipHdr := (ipHdr.push 64).push 17
  ipHdr := push16Be ipHdr 0
  ipHdr := push32Be ipHdr srcIp
  ipHdr := push32Be ipHdr dstIp
  let csum := inetChecksum ipHdr 0 20
  let mut out := ByteArray.emptyWithCapacity (14 + 20 + 8 + payload.size)
  for i in [:6] do out := out.push (if i < dstMac.size then dstMac.get! i else 0xFF)
  for i in [:6] do out := out.push (if i < srcMac.size then srcMac.get! i else 0x02)
  out := push16Be out 0x0800
  for i in [:10] do out := out.push (ipHdr.get! i)
  out := push16Be out csum
  for i in [12:20] do out := out.push (ipHdr.get! i)
  out := push16Be out srcPort
  out := push16Be out dstPort
  out := push16Be out udpLen
  out := push16Be out 0
  for i in [:payload.size] do out := out.push (payload.get! i)
  return out

/-! ## 2. Pure RFC 1035 DNS Wire Helpers -/

/-- Builds a standard RFC 1035 DNS A-record query (RD=1, QDCOUNT=1). -/
def buildDnsQueryA (txId : UInt16) (labels : @& Array String) : ByteArray := Id.run do
  let mut p := ByteArray.emptyWithCapacity 64
  p := push16Be p txId
  p := push16Be p 0x0100 -- standard query, RD=1
  p := push16Be p 1      -- QDCOUNT=1
  p := push16Be p 0      -- ANCOUNT=0
  p := push16Be p 0      -- NSCOUNT=0
  p := push16Be p 0      -- ARCOUNT=0
  for i in [:labels.size] do
    let lbs := labels[i]!.toUTF8
    let ln := min 63 lbs.size
    if ln > 0 then
      p := p.push ln.toUInt8
      for j in [:ln] do
        p := p.push (lbs.get! j)
  p := p.push 0
  p := push16Be p 1 -- QTYPE = A
  p := push16Be p 1 -- QCLASS = IN
  return p

/-- Advances past a DNS domain name (handling `0xC0` compression pointers safely). -/
private def skipDnsName (dns : @& ByteArray) (startOff : Nat) : Option Nat := Id.run do
  let mut pos := startOff
  let mut steps := 0
  while steps < 64 && pos < dns.size do
    let len := dns.get! pos
    if len == 0 then
      return some (pos + 1)
    if (len &&& 0xC0) == 0xC0 then
      if pos + 2 > dns.size then return none
      return some (pos + 2)
    if (len &&& 0xC0) != 0 then
      return none
    let adv := len.toNat + 1
    if pos + adv > dns.size then return none
    pos := pos + adv
    steps := steps + 1
  return none

/-- Extracts `(txId, questionKey)` from a DNS query/response with `QDCOUNT == 1`. -/
def parseDnsQuestionKey (dns : @& ByteArray) : Option (UInt16 × ByteArray) := do
  if dns.size < 17 then none
  let qd := rd16Be dns 4
  if qd != 1 then none
  let endQName ← skipDnsName dns 12
  let keyEnd := endQName + 4
  if keyEnd > dns.size then none
  let keyLen := keyEnd - 12
  if keyLen == 0 || keyLen > maxKeyBytes then none
  some (rd16Be dns 0, sliceBytes dns 12 keyLen)

/-- Returns a copy of `dns` with header bytes `0..1` replaced by `newTxId`. -/
def rewriteDnsTxId (dns : @& ByteArray) (newTxId : UInt16) : ByteArray := Id.run do
  if dns.size < 2 then return dns
  let mut out := ByteArray.emptyWithCapacity dns.size
  out := push16Be out newTxId
  for i in [2:dns.size] do
    out := out.push (dns.get! i)
  return out

/-- Parses the first IPv4 A-record answer `(ipv4, ttlSec)` from a DNS response. -/
def parseDnsReplyFirstA (dns : @& ByteArray) (expectTxId : UInt16) : Option (UInt32 × UInt32) := Id.run do
  if dns.size < 12 then return none
  if rd16Be dns 0 != expectTxId then return none
  let flags := rd16Be dns 2
  if (flags &&& 0x8000) == 0 then return none -- QR must be 1 (response)
  if (flags &&& 0x000F) != 0 then return none -- RCODE must be 0 (NOERROR)
  let qdCount := (rd16Be dns 4).toNat
  let anCount := (rd16Be dns 6).toNat
  if anCount == 0 || qdCount > 4 then return none
  let mut pos := 12
  for _ in [:qdCount] do
    match skipDnsName dns pos with
    | none => return none
    | some nx =>
      if nx + 4 > dns.size then return none
      pos := nx + 4
  for _ in [:min anCount 16] do
    match skipDnsName dns pos with
    | none => return none
    | some nx =>
      if nx + 10 > dns.size then return none
      let rType := rd16Be dns nx
      let rClass := rd16Be dns (nx + 2)
      let ttl := rd32Be dns (nx + 4)
      let rdLen := (rd16Be dns (nx + 8)).toNat
      let rData := nx + 10
      if rData + rdLen > dns.size then return none
      if rType == 1 && rClass == 1 && rdLen == 4 then
        return some (rd32Be dns rData, ttl)
      pos := rData + rdLen
  return none

/-- Extracts `RCODE` and `TTL` (first answer TTL, or default 60s) from a DNS response. -/
private def parseDnsReplyRcodeAndTtl (dns : @& ByteArray) : Option (UInt8 × UInt32) := Id.run do
  if dns.size < 12 then return none
  let flags := rd16Be dns 2
  if (flags &&& 0x8000) == 0 then return none
  let rcode := (flags &&& 0x000F).toUInt8
  let qdCount := (rd16Be dns 4).toNat
  let anCount := (rd16Be dns 6).toNat
  if rcode != 0 || anCount == 0 || qdCount > 4 then
    return some (rcode, 0)
  let mut pos := 12
  for _ in [:qdCount] do
    match skipDnsName dns pos with
    | none => return some (rcode, minCacheTtlSec)
    | some nx =>
      if nx + 4 > dns.size then return some (rcode, minCacheTtlSec)
      pos := nx + 4
  match skipDnsName dns pos with
  | none => return some (rcode, minCacheTtlSec)
  | some nx =>
    if nx + 10 > dns.size then return some (rcode, minCacheTtlSec)
    let ttl := rd32Be dns (nx + 4)
    let clamped := if ttl < minCacheTtlSec then minCacheTtlSec else if ttl > maxCacheTtlSec then maxCacheTtlSec else ttl
    return some (rcode, clamped)

/-! ## 3. Fixed-Capacity Proxy State (64 Pending + 64 Cache) -/

structure PendingDnsQuery where
  active     : Bool      := false
  origTxId   : UInt16    := 0
  upTxId     : UInt16    := 0
  clientIp   : UInt32    := 0
  clientPort : UInt16    := 0
  clientMac  : ByteArray := ByteArray.empty
  lanPort    : Nat       := 0
  wanPort    : Nat       := 0
  sentMs     : UInt64    := 0
  key        : ByteArray := ByteArray.empty
  deriving Inhabited

structure DnsCacheEntry where
  valid     : Bool      := false
  key       : ByteArray := ByteArray.empty
  resp      : ByteArray := ByteArray.empty
  expiresMs : UInt64    := 0
  deriving Inhabited

structure DnsProxyState where
  pending        : Array PendingDnsQuery := Array.replicate maxPending {}
  cache          : Array DnsCacheEntry   := Array.replicate maxCache {}
  nextPending    : Nat                   := 0
  nextCache      : Nat                   := 0
  nextUpTxId     : UInt16                := 0x3100
  queriesTotal   : UInt64                := 0
  cacheHits      : UInt64                := 0
  forwarded      : UInt64                := 0
  repliesOk      : UInt64                := 0
  timeouts       : UInt64                := 0
  consecTimeouts : UInt32                := 0
  deriving Inhabited

initialize proxyRef : IO.Ref DnsProxyState ← IO.mkRef {}

private def lookupCachePure (cache : @& Array DnsCacheEntry) (key : @& ByteArray)
    (nowMs : UInt64) : Option ByteArray := Id.run do
  for i in [:cache.size] do
    let e := cache[i]!
    if e.valid && e.expiresMs > nowMs && bytesEq e.key key then
      return some e.resp
  return none

private def storeCachePure (st : DnsProxyState) (key resp : @& ByteArray) (ttlSec : UInt32)
    (nowMs : UInt64) : DnsProxyState := Id.run do
  if key.size == 0 || key.size > maxKeyBytes || resp.size < 12 || resp.size > maxCachedBytes then
    return st
  let expMs := nowMs + ttlSec.toUInt64 * 1000
  for i in [:st.cache.size] do
    let e := st.cache[i]!
    if e.valid && bytesEq e.key key then
      return { st with cache := st.cache.set! i { valid := true, key := key, resp := resp, expiresMs := expMs } }
  let slot := st.nextCache % maxCache
  let nx := (slot + 1) % maxCache
  return { st with
    cache := st.cache.set! slot { valid := true, key := key, resp := resp, expiresMs := expMs }
    nextCache := nx }

def resetPending : BaseIO Unit := do
  let st ← proxyRef.get
  proxyRef.set { st with pending := Array.replicate maxPending {}, consecTimeouts := 0 }

def getStats : BaseIO (UInt64 × UInt64 × UInt64 × UInt32) := do
  let st ← proxyRef.get
  return (st.queriesTotal, st.cacheHits, st.timeouts, st.consecTimeouts)

/-- Handles a LAN client UDP/53 DNS query destined for `lanIp`. -/
def handleLanQuery (lanPort : Nat) (myLanMac : @& ByteArray) (lanIp : UInt32)
    (frame : @& ByteArray) (activeWan? : Option Nat) (wanSrcMac wanGwMac : @& ByteArray)
    (wanIp up1 up2 : UInt32) (nowMs : UInt64) : BaseIO Bool := do
  if frame.size < 14 + 20 + 8 + 12 then return false
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.get! 23 != 17 then return false
  let l4Off := 14 + ihl
  let ipTotal := (rd16Be frame 16).toNat
  let ipEnd := min frame.size (14 + ipTotal)
  let dnsOff := l4Off + 8
  if ipEnd <= dnsOff + 12 then return false
  let clientIp := rd32Be frame 26
  let clientPort := rd16Be frame l4Off
  let clientMac := sliceBytes frame 6 6
  let dns := sliceBytes frame dnsOff (ipEnd - dnsOff)
  match parseDnsQuestionKey dns with
  | none => return true
  | some (origTxId, qKey) =>
    let st ← proxyRef.get
    let qTotal := st.queriesTotal + 1
    -- 1. Check short-TTL cache
    match lookupCachePure st.cache qKey nowMs with
    | some cached =>
      let reply := rewriteDnsTxId cached origTxId
      let eth := buildUdpEthFrame myLanMac clientMac lanIp clientIp 53 clientPort reply
      let _ ← IntelNic.txFrame lanPort eth
      proxyRef.set { st with queriesTotal := qTotal, cacheHits := st.cacheHits + 1 }
      return true
    | none =>
      -- 2. Forward & hedge out active WAN
      match activeWan? with
      | none =>
        proxyRef.set { st with queriesTotal := qTotal }
        return true
      | some wanIdx =>
        if wanIp == 0 || wanGwMac.size < 6 || up1 == 0 then
          proxyRef.set { st with queriesTotal := qTotal }
          return true
        let slot := st.nextPending % maxPending
        let upTx := st.nextUpTxId
        let srcP : UInt16 := proxyPortBase + slot.toUInt16
        let entry : PendingDnsQuery := {
          active := true
          origTxId := origTxId
          upTxId := upTx
          clientIp := clientIp
          clientPort := clientPort
          clientMac := clientMac
          lanPort := lanPort
          wanPort := wanIdx
          sentMs := nowMs
          key := qKey }
        let outDns := rewriteDnsTxId dns upTx
        let eth1 := buildUdpEthFrame wanSrcMac wanGwMac wanIp up1 srcP 53 outDns
        let _ ← IntelNic.txFrame wanIdx eth1
        if up2 != 0 && up2 != up1 then
          let eth2 := buildUdpEthFrame wanSrcMac wanGwMac wanIp up2 srcP 53 outDns
          let _ ← IntelNic.txFrame wanIdx eth2
        proxyRef.set { st with
          pending := st.pending.set! slot entry
          nextPending := (slot + 1) % maxPending
          nextUpTxId := upTx + 1
          queriesTotal := qTotal
          forwarded := st.forwarded + 1 }
        return true

/-- Handles an upstream WAN UDP `53 -> 53000..53063` reply. Returns `true` if consumed. -/
def handleWanReply (wanPort : Nat) (frame : @& ByteArray) (lanIp : UInt32)
    (getPortMac : Nat → BaseIO ByteArray) (nowMs : UInt64) : BaseIO Bool := do
  if frame.size < 14 + 20 + 8 + 12 then return false
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  if ihl < 20 || frame.get! 23 != 17 then return false
  let l4Off := 14 + ihl
  let srcP := rd16Be frame l4Off
  let dstP := rd16Be frame (l4Off + 2)
  if srcP != 53 || dstP < proxyPortBase || dstP >= proxyPortBase + maxPending.toUInt16 then
    return false
  let slot := (dstP - proxyPortBase).toNat
  let st ← proxyRef.get
  let entry := st.pending[slot]!
  if !entry.active || entry.wanPort != wanPort then return true
  let ipTotal := (rd16Be frame 16).toNat
  let ipEnd := min frame.size (14 + ipTotal)
  let dnsOff := l4Off + 8
  if ipEnd <= dnsOff + 12 then return true
  let dns := sliceBytes frame dnsOff (ipEnd - dnsOff)
  if rd16Be dns 0 != entry.upTxId then return true
  let mut st1 := { st with
    pending := st.pending.set! slot {}
    repliesOk := st.repliesOk + 1
    consecTimeouts := 0 }
  match parseDnsReplyRcodeAndTtl dns with
  | some (0, ttl) =>
    st1 := storeCachePure st1 entry.key dns ttl nowMs
  | _ => pure ()
  proxyRef.set st1
  let lanMac ← getPortMac entry.lanPort
  let outDns := rewriteDnsTxId dns entry.origTxId
  let eth := buildUdpEthFrame lanMac entry.clientMac lanIp entry.clientIp 53 entry.clientPort outDns
  let _ ← IntelNic.txFrame entry.lanPort eth
  return true

/-- Expires pending queries older than `pendingTtlMs`; returns current `consecTimeouts`. -/
def expirePending (nowMs : UInt64) : BaseIO UInt32 := do
  let st ← proxyRef.get
  let mut pend := st.pending
  let mut newTimeouts := st.timeouts
  let mut newConsec := st.consecTimeouts
  let mut changed := false
  for i in [:maxPending] do
    let e := pend[i]!
    if e.active && nowMs >= e.sentMs + pendingTtlMs then
      pend := pend.set! i {}
      newTimeouts := newTimeouts + 1
      newConsec := newConsec + 1
      changed := true
  if changed then
    proxyRef.set { st with pending := pend, timeouts := newTimeouts, consecTimeouts := newConsec }
  return newConsec

/-! ## 4. Deterministic Self-Test -/

def selfTestDnsProxy : BaseIO Bool := do
  let q := buildDnsQueryA 0x4242 #["cp", "cloudflare", "com"]
  let keyOk := match parseDnsQuestionKey q with
    | some (tx, k) => tx == 0x4242 && k.size > 8
    | none => false
  -- Build a synthetic DNS response with compression pointer 0xC00C and A record 1.2.3.4 TTL=60
  let mut resp := rewriteDnsTxId q 0x4242
  -- Set flags to 0x8180 (QR=1, RD=1, RA=1, NOERROR) and ANCOUNT=1
  resp := (resp.set! 2 0x81).set! 3 0x80
  resp := (resp.set! 6 0x00).set! 7 0x01
  resp := (resp.push 0xC0).push 0x0C -- NAME ptr to offset 12
  resp := push16Be resp 1            -- TYPE A
  resp := push16Be resp 1            -- CLASS IN
  resp := push32Be resp 60           -- TTL 60s
  resp := push16Be resp 4            -- RDLENGTH 4
  resp := (((resp.push 1).push 2).push 3).push 4
  let parseOk := match parseDnsReplyFirstA resp 0x4242 with
    | some (ip, ttl) => ip == 0x01020304 && ttl == 60
    | none => false
  let badTxRejected := (parseDnsReplyFirstA resp 0x9999).isNone
  let st0 : DnsProxyState := {}
  let cacheOk := match parseDnsQuestionKey q with
    | none => false
    | some (_, qKey) =>
      let st1 := storeCachePure st0 qKey resp 60 1000
      match lookupCachePure st1.cache qKey 2000 with
      | some hit => hit.size == resp.size && (lookupCachePure st1.cache qKey 70000).isNone
      | none => false
  let ok := keyOk && parseOk && badTxRejected && cacheOk
  Hal.serialPuts "X86 DnsProxy      : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end DnsProxy

end SiloX86
