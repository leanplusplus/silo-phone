import SiloNet.Packet
import SiloNet.Crossbar

/-! # SiloApps.DnsApp — Isolated `silo.net.dns` v1.0.0 Network App

Hardware-agnostic, pure Lean 4 DNS resolver & forwarder designed to run isolated on
Cores 1–3 (ARM64 EL1 Stage-2 or x86_64 Ring-3 `CR3`/PCID) over `SiloNet.Crossbar` SPSC rings,
replacing `SiloX86/DnsProxy.lean` out of Core 0.

Features:
- Full RFC 1035 wire parser/builder with compression-pointer (`0xC0`) cycle/loop protection.
- Read-only Core 0 DHCP-lease local zone (`*.lan`, e.g. `umbrel.lan`, `winnow-tor-gateway.lan`).
- Static split-horizon overrides & exact/suffix blocklist (`NXDOMAIN` or `0.0.0.0` sinkhole).
- Fixed-capacity 64-entry response cache with TTL clamping (`10..300 s`, zero unbounded growth).
- Bounded 64-slot upstream forwarding & `txId` remapping correlation + query telemetry counters.
- Strict TCB boundary: ZERO `BaseIO`, ZERO MMIO, ZERO `unsafe`, ZERO `partial`, ZERO `extern`. -/

namespace SiloApps

namespace DnsApp

open SiloNet.Packet

def maxCache       : Nat    := 64
def maxPending     : Nat    := 64
def maxCachedBytes : Nat    := 512
def maxKeyBytes    : Nat    := 128
def maxNameBytes   : Nat    := 255
def maxNameLabels  : Nat    := 64
def maxPtrJumps    : Nat    := 16
def pendingTtlMs   : UInt64 := 2000
def minCacheTtlSec : UInt32 := 10
def maxCacheTtlSec : UInt32 := 300
def localLanTtlSec : UInt32 := 30
def sinkholeTtlSec : UInt32 := 60

private def emptyBytes : ByteArray := ByteArray.emptyWithCapacity 0

/-! ## 1. Pure Bare-Metal-Safe ASCII & Domain Matching Helpers -/

@[inline] private def asciiLowerByte (b : UInt8) : UInt8 :=
  if b >= 0x41 && b <= 0x5A then b + 32 else b

def asciiLower (s : String) : String := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity raw.size
  for i in [:raw.size] do
    out := out.push (asciiLowerByte (byteAt raw i))
  return (String.fromUTF8? out).getD s

/-- Strips a trailing dot if present and ASCII-lowercases a domain name. -/
def normalizeDomain (s : String) : String := Id.run do
  let raw := s.toUTF8
  let mut stop := raw.size
  while stop > 0 && byteAt raw (stop - 1) == 0x2E do
    stop := stop - 1
  let mut out := ByteArray.emptyWithCapacity stop
  for i in [:stop] do
    out := out.push (asciiLowerByte (byteAt raw i))
  return (String.fromUTF8? out).getD ""

/-- Checks whether `hay` ends with `sfx` (byte-level, zero Unicode allocations). -/
private def bytesEndsWith (hay sfx : @& ByteArray) : Bool := Id.run do
  if hay.size < sfx.size then return false
  let base := hay.size - sfx.size
  for i in [:sfx.size] do
    if byteAt hay (base + i) != byteAt sfx i then return false
  return true

/-- Checks whether normalized domain `qname` belongs to the local `.lan` zone. -/
def isLanZoneName (qname : String) : Bool :=
  let qb := (normalizeDomain qname).toUTF8
  let sfx := ".lan".toUTF8
  qb.size > sfx.size && bytesEndsWith qb sfx

/-- Strips the `.lan` suffix from a normalized `.lan` domain name. -/
def stripLanSuffix (qname : String) : Option String :=
  let norm := normalizeDomain qname
  let qb := norm.toUTF8
  let sfx := ".lan".toUTF8
  if qb.size > sfx.size && bytesEndsWith qb sfx then
    String.fromUTF8? (sliceBytes qb 0 (qb.size - sfx.size))
  else
    none

/-- Exact or label-boundary suffix match:
    `matchesDomainRule "a.ads.example.com" "ads.example.com" true = true`,
    `matchesDomainRule "notads.example.com" "ads.example.com" true = false`. -/
def matchesDomainRule (qname ruleDomain : String) (matchSuffix : Bool) : Bool :=
  let q := normalizeDomain qname
  let r := normalizeDomain ruleDomain
  if r.isEmpty then false
  else if q == r then true
  else if !matchSuffix then false
  else
    let qb := q.toUTF8
    let rb := r.toUTF8
    if qb.size <= rb.size then false
    else
      let dotPos := qb.size - rb.size - 1
      byteAt qb dotPos == 0x2E && bytesEndsWith qb rb

@[inline] def clampTtl (ttlSec : UInt32) : UInt32 :=
  if ttlSec < minCacheTtlSec then minCacheTtlSec
  else if ttlSec > maxCacheTtlSec then maxCacheTtlSec
  else ttlSec

/-! ## 2. RFC 1035 Wire Parser & Builder (Compression-Pointer Loop Protected) -/

/-- Encodes a dotted domain name into RFC 1035 wire labels (lowercased, terminated by `0x00`). -/
def encodeDnsName (domain : String) : ByteArray := Id.run do
  let nb := (normalizeDomain domain).toUTF8
  let mut out := ByteArray.emptyWithCapacity (nb.size + 2)
  let mut start := 0
  let mut i := 0
  while i <= nb.size do
    let isSep := i == nb.size || byteAt nb i == 0x2E
    if isSep then
      let lLen := i - start
      if lLen > 0 && lLen <= 63 then
        out := out.push lLen.toUInt8
        for j in [start:i] do
          out := out.push (byteAt nb j)
      start := i + 1
    i := i + 1
  out := out.push 0
  return out

private def natArrayContains (arr : @& Array Nat) (v : Nat) : Bool := Id.run do
  for hi : i in [:arr.size] do
    if arr[i]'hi.upper == v then return true
  return false

/-- Parses an RFC 1035 domain name starting at `startOff` with strict `0xC0` pointer-loop
    and bounds protection. Returns `(normalizedDottedName, nextOffInOriginalStream)`. -/
def decodeDnsName (dns : @& ByteArray) (startOff : Nat) : Option (String × Nat) := Id.run do
  if startOff >= dns.size then return none
  let mut pos := startOff
  let mut jumped := false
  let mut returnOff := startOff
  let mut jumps : Nat := 0
  let mut labels : Nat := 0
  let mut wireLen : Nat := 0
  let mut visited : Array Nat := Array.mkEmpty maxPtrJumps
  let mut out := ByteArray.emptyWithCapacity 64
  for _ in [:maxNameLabels + maxPtrJumps + 1] do
    if pos >= dns.size then return none
    let lenByte := byteAt dns pos
    if lenByte == 0 then
      let endOff := if jumped then returnOff else pos + 1
      match String.fromUTF8? out with
      | some s => return some (s, endOff)
      | none => return none
    let tag := lenByte &&& 0xC0
    if tag == 0xC0 then
      if pos + 2 > dns.size then return none
      let target := (((lenByte &&& 0x3F).toNat) <<< 8) ||| (byteAt dns (pos + 1)).toNat
      -- Reject self-pointer, out-of-bounds pointer, repeated target cycle, or excessive jumps.
      if target >= dns.size || target == pos || jumps >= maxPtrJumps ||
         natArrayContains visited target then
        return none
      if !jumped then
        returnOff := pos + 2
        jumped := true
      visited := visited.push pos
      visited := visited.push target
      pos := target
      jumps := jumps + 1
    else if tag != 0 then
      -- Reserved label type bits (0x40 / 0x80) are invalid in RFC 1035.
      return none
    else
      let labelLen := lenByte.toNat
      if labels >= maxNameLabels || pos + 1 + labelLen > dns.size then return none
      wireLen := wireLen + 1 + labelLen
      if wireLen > maxNameBytes then return none
      if out.size > 0 then
        out := out.push 0x2E -- '.'
      for j in [:labelLen] do
        let c := asciiLowerByte (byteAt dns (pos + 1 + j))
        -- Reject NUL bytes embedded inside a label.
        if c == 0 then return none
        out := out.push c
      pos := pos + 1 + labelLen
      labels := labels + 1
  return none

/-- Validates and skips an RFC 1035 domain name (including `0xC0` loop/bounds checks). -/
def skipDnsName (dns : @& ByteArray) (startOff : Nat) : Option Nat :=
  (decodeDnsName dns startOff).map Prod.snd

/-- Parsed DNS question section (`QDCOUNT == 1`). -/
structure DnsQuestion where
  txId   : UInt16    := 0
  flags  : UInt16    := 0
  qname  : String    := ""
  qtype  : UInt16    := 0
  qclass : UInt16    := 0
  qKey   : ByteArray := emptyBytes
  qEnd   : Nat       := 0

instance : Inhabited DnsQuestion := ⟨{}⟩

/-- Builds a normalized cache key `(wireQname || qtype || qclass)`. -/
def makeQuestionKey (qname : String) (qtype qclass : UInt16) : ByteArray :=
  let wire := encodeDnsName qname
  push16Be (push16Be wire qtype) qclass

/-- Parses a standard RFC 1035 DNS query packet (`QR == 0`, `QDCOUNT == 1`). -/
def parseDnsQuery (dns : @& ByteArray) : Option DnsQuestion := do
  if dns.size < 17 then none
  let txId := rd16Be dns 0
  let flags := rd16Be dns 2
  if (flags &&& 0x8000) != 0 then none -- must be query (QR=0)
  let qdCount := rd16Be dns 4
  if qdCount != 1 then none
  let (qname, afterName) ← decodeDnsName dns 12
  let qEnd := afterName + 4
  if qEnd > dns.size then none
  let qtype := rd16Be dns afterName
  let qclass := rd16Be dns (afterName + 2)
  let qKey := makeQuestionKey qname qtype qclass
  if qKey.size == 0 || qKey.size > maxKeyBytes then none
  some { txId, flags, qname, qtype, qclass, qKey, qEnd }

/-- Builds a standard RFC 1035 DNS A-record query (`RD=1`, `QDCOUNT=1`). -/
def buildDnsQueryA (txId : UInt16) (qname : String) : ByteArray := Id.run do
  let wire := encodeDnsName qname
  let mut p := ByteArray.emptyWithCapacity (12 + wire.size + 4)
  p := push16Be p txId
  p := push16Be p 0x0100 -- RD=1
  p := push16Be p 1      -- QDCOUNT=1
  p := push16Be p 0
  p := push16Be p 0
  p := push16Be p 0
  for i in [:wire.size] do p := p.push (byteAt wire i)
  p := push16Be p 1      -- QTYPE=A
  p := push16Be p 1      -- QCLASS=IN
  return p

/-- Returns a copy of `dns` with the 16-bit header TXID replaced by `newTxId`. -/
def rewriteDnsTxId (dns : @& ByteArray) (newTxId : UInt16) : ByteArray := Id.run do
  if dns.size < 2 then return dns
  let mut out := ByteArray.emptyWithCapacity dns.size
  out := push16Be out newTxId
  for i in [2:dns.size] do
    out := out.push (byteAt dns i)
  return out

/-- Builds an RFC 1035 IPv4 `A` response for `req` (preserving question bytes `[12..qEnd)`). -/
def buildDnsReplyA (req : @& ByteArray) (qEnd : Nat) (ip ttlSec : UInt32)
    (authoritative : Bool := true) : ByteArray := Id.run do
  let txId := rd16Be req 0
  let rdBit : UInt16 := rd16Be req 2 &&& 0x0100
  let aaBit : UInt16 := if authoritative then 0x0400 else 0
  let respFlags : UInt16 := 0x8080 ||| aaBit ||| rdBit -- QR=1, RA=1, NOERROR
  let qLen := if qEnd > 12 then min (qEnd - 12) (req.size - 12) else 0
  let mut out := ByteArray.emptyWithCapacity (12 + qLen + 16)
  out := push16Be out txId
  out := push16Be out respFlags
  out := push16Be out 1 -- QDCOUNT=1
  out := push16Be out 1 -- ANCOUNT=1
  out := push16Be out 0 -- NSCOUNT=0
  out := push16Be out 0 -- ARCOUNT=0
  for i in [:qLen] do out := out.push (byteAt req (12 + i))
  -- Answer RR: compression pointer to QNAME at offset 12
  out := push16Be out 0xC00C
  out := push16Be out 1      -- TYPE A
  out := push16Be out 1      -- CLASS IN
  out := push32Be out ttlSec
  out := push16Be out 4      -- RDLENGTH=4
  out := push32Be out ip
  return out

/-- Builds an RFC 1035 `NXDOMAIN` (`RCODE=3`) response for `req`. -/
def buildDnsReplyNxDomain (req : @& ByteArray) (qEnd : Nat)
    (authoritative : Bool := true) : ByteArray := Id.run do
  let txId := rd16Be req 0
  let rdBit : UInt16 := rd16Be req 2 &&& 0x0100
  let aaBit : UInt16 := if authoritative then 0x0400 else 0
  let respFlags : UInt16 := 0x8083 ||| aaBit ||| rdBit -- QR=1, RA=1, RCODE=3 (NXDOMAIN)
  let qLen := if qEnd > 12 then min (qEnd - 12) (req.size - 12) else 0
  let mut out := ByteArray.emptyWithCapacity (12 + qLen)
  out := push16Be out txId
  out := push16Be out respFlags
  out := push16Be out 1 -- QDCOUNT=1
  out := push16Be out 0 -- ANCOUNT=0
  out := push16Be out 0
  out := push16Be out 0
  for i in [:qLen] do out := out.push (byteAt req (12 + i))
  return out

/-- Parses the first IPv4 `A` answer `(ipv4, ttlSec)` from a DNS response. -/
def parseDnsReplyFirstA (dns : @& ByteArray) (expectTxId : UInt16) : Option (UInt32 × UInt32) := Id.run do
  if dns.size < 12 then return none
  if rd16Be dns 0 != expectTxId then return none
  let flags := rd16Be dns 2
  if (flags &&& 0x8000) == 0 then return none -- QR must be 1
  if (flags &&& 0x000F) != 0 then return none -- NOERROR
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

/-- Extracts `(rcode, clampedTtlSec)` from a DNS response after validating all name fields. -/
def parseDnsReplyRcodeAndTtl (dns : @& ByteArray) : Option (UInt8 × UInt32) := Id.run do
  if dns.size < 12 then return none
  let flags := rd16Be dns 2
  if (flags &&& 0x8000) == 0 then return none
  let rcode := (flags &&& 0x000F).toUInt8
  let qdCount := (rd16Be dns 4).toNat
  let anCount := (rd16Be dns 6).toNat
  if qdCount > 4 then return none
  let mut pos := 12
  for _ in [:qdCount] do
    match skipDnsName dns pos with
    | none => return none
    | some nx =>
      if nx + 4 > dns.size then return none
      pos := nx + 4
  if rcode != 0 || anCount == 0 then
    return some (rcode, 0)
  match skipDnsName dns pos with
  | none => return none
  | some nx =>
    if nx + 10 > dns.size then return none
    let ttl := rd32Be dns (nx + 4)
    return some (rcode, clampTtl ttl)

/-! ## 3. Local DHCP-Lease Zone, Split-Horizon, Blocklist & Fixed-Capacity Cache -/

/-- Read-only DHCP lease snapshot entry fed from Core 0. -/
structure LeaseRecord where
  hostname  : String
  ip        : UInt32
  expiresMs : UInt64 := 0 -- 0 = static/no expiry
  active    : Bool   := true
  deriving Repr, BEq, Inhabited

/-- Static split-horizon A-record override. -/
structure StaticRecord where
  domain : String
  ip     : UInt32
  ttlSec : UInt32 := 60
  deriving Repr, BEq, Inhabited

inductive BlockMode where
  | nxdomain
  | sinkholeZero
  deriving Repr, BEq, DecidableEq, Inhabited

structure BlockRule where
  domain      : String
  mode        : BlockMode := .nxdomain
  matchSuffix : Bool      := true
  deriving Repr, BEq, Inhabited

structure CacheEntry where
  valid     : Bool      := false
  key       : ByteArray := emptyBytes
  resp      : ByteArray := emptyBytes
  expiresMs : UInt64    := 0
  deriving Inhabited

structure PendingQuery where
  active     : Bool      := false
  origTxId   : UInt16    := 0
  upTxId     : UInt16    := 0
  clientIp   : UInt32    := 0
  clientPort : UInt16    := 0
  sentMs     : UInt64    := 0
  key        : ByteArray := emptyBytes
  deriving Inhabited

structure DnsStats where
  queriesTotal    : UInt64 := 0
  hits            : UInt64 := 0
  misses          : UInt64 := 0
  localLan        : UInt64 := 0
  staticHits      : UInt64 := 0
  blocked         : UInt64 := 0
  forwarded       : UInt64 := 0
  upstreamReplies : UInt64 := 0
  timeouts        : UInt64 := 0
  malformed       : UInt64 := 0
  deriving Repr, BEq, Inhabited

structure DnsAppState where
  leases      : Array LeaseRecord  := #[]
  statics     : Array StaticRecord := #[]
  blocklist   : Array BlockRule    := #[]
  cache       : Array CacheEntry   := Array.replicate maxCache {}
  pending     : Array PendingQuery := Array.replicate maxPending {}
  nextCache   : Nat                := 0
  nextPending : Nat                := 0
  nextUpTxId  : UInt16             := 0x4100
  stats       : DnsStats           := {}
  deriving Inhabited

inductive DnsAction where
  | replyClient (dnsResp : ByteArray)
  | forwardUpstream (upTxId : UInt16) (slot : Nat) (upDnsReq : ByteArray)
  | drop

instance : Inhabited DnsAction := ⟨.drop⟩

/-- Replaces the read-only DHCP lease table with a fresh Core 0 snapshot. -/
def applyLeaseSnapshot (st : DnsAppState) (leases : Array LeaseRecord) : DnsAppState :=
  { st with leases := leases }

def lookupBlocklist (rules : @& Array BlockRule) (qname : String) : Option BlockMode := Id.run do
  for hi : i in [:rules.size] do
    let r := rules[i]'hi.upper
    if matchesDomainRule qname r.domain r.matchSuffix then
      return some r.mode
  return none

def lookupStatic (records : @& Array StaticRecord) (qname : String) : Option StaticRecord := Id.run do
  let norm := normalizeDomain qname
  for hi : i in [:records.size] do
    let r := records[i]'hi.upper
    if normalizeDomain r.domain == norm then
      return some r
  return none

def lookupLanLease (leases : @& Array LeaseRecord) (qname : String) (nowMs : UInt64) : Option UInt32 := Id.run do
  match stripLanSuffix qname with
  | none => return none
  | some host =>
    for hi : i in [:leases.size] do
      let l := leases[i]'hi.upper
      if l.active && (l.expiresMs == 0 || l.expiresMs > nowMs) then
        let lh := normalizeDomain l.hostname
        let lhStripped := (stripLanSuffix lh).getD lh
        if lhStripped == host then
          return some l.ip
    return none

def lookupCache (cache : @& Array CacheEntry) (key : @& ByteArray) (nowMs : UInt64) : Option ByteArray := Id.run do
  for hi : i in [:cache.size] do
    let e := cache[i]'hi.upper
    if e.valid && e.expiresMs > nowMs && bytesEq e.key key then
      return some e.resp
  return none

def storeCache (st : DnsAppState) (key resp : @& ByteArray) (ttlSec : UInt32) (nowMs : UInt64) : DnsAppState := Id.run do
  if key.size == 0 || key.size > maxKeyBytes || resp.size < 12 || resp.size > maxCachedBytes then
    return st
  let clamped := clampTtl ttlSec
  let expMs := nowMs + clamped.toUInt64 * 1000
  let cache := if st.cache.size < maxCache then Array.replicate maxCache {} else st.cache
  for hi : i in [:cache.size] do
    let e := cache[i]'hi.upper
    if e.valid && bytesEq e.key key then
      return { st with cache := cache.set i { valid := true, key := key, resp := resp, expiresMs := expMs } hi.upper }
  let slot := st.nextCache % maxCache
  let cache' := if hs : slot < cache.size then
      cache.set slot { valid := true, key := key, resp := resp, expiresMs := expMs } hs
    else cache
  return { st with
    cache := cache'
    nextCache := (slot + 1) % maxCache }

/-! ## 4. Pure DNS App State Machine -/

/-- Handles a LAN client DNS query payload.
    Priority: validate -> blocklist -> static split-horizon -> local `*.lan` -> cache -> forward upstream. -/
def handleQuery (st : DnsAppState) (clientIp : UInt32) (clientPort : UInt16)
    (dnsReq : @& ByteArray) (nowMs : UInt64) : (DnsAppState × DnsAction) :=
  let s0 := { st.stats with queriesTotal := st.stats.queriesTotal + 1 }
  match parseDnsQuery dnsReq with
  | none =>
    ({ st with stats := { s0 with malformed := s0.malformed + 1 } }, .drop)
  | some q =>
    -- 1. Blocklist check (NXDOMAIN or 0.0.0.0 sinkhole)
    match lookupBlocklist st.blocklist q.qname with
    | some .nxdomain =>
      let resp := buildDnsReplyNxDomain dnsReq q.qEnd true
      ({ st with stats := { s0 with blocked := s0.blocked + 1 } }, .replyClient resp)
    | some .sinkholeZero =>
      let resp :=
        if q.qtype == 1 && q.qclass == 1 then buildDnsReplyA dnsReq q.qEnd 0 sinkholeTtlSec true
        else buildDnsReplyNxDomain dnsReq q.qEnd true
      ({ st with stats := { s0 with blocked := s0.blocked + 1 } }, .replyClient resp)
    | none =>
      -- 2. Static split-horizon override
      match (if q.qtype == 1 && q.qclass == 1 then lookupStatic st.statics q.qname else none) with
      | some rec =>
        let resp := buildDnsReplyA dnsReq q.qEnd rec.ip rec.ttlSec true
        ({ st with stats := { s0 with staticHits := s0.staticHits + 1 } }, .replyClient resp)
      | none =>
        -- 3. Local DHCP-lease *.lan zone (never leak private .lan upstream)
        if isLanZoneName q.qname then
          let resp :=
            if q.qtype == 1 && q.qclass == 1 then
              match lookupLanLease st.leases q.qname nowMs with
              | some ip => buildDnsReplyA dnsReq q.qEnd ip localLanTtlSec true
              | none => buildDnsReplyNxDomain dnsReq q.qEnd true
            else
              buildDnsReplyNxDomain dnsReq q.qEnd true
          ({ st with stats := { s0 with localLan := s0.localLan + 1 } }, .replyClient resp)
        else
          -- 4. Bounded 64-entry response cache
          match lookupCache st.cache q.qKey nowMs with
          | some cached =>
            let resp := rewriteDnsTxId cached q.txId
            ({ st with stats := { s0 with hits := s0.hits + 1 } }, .replyClient resp)
          | none =>
            -- 5. Upstream forwarding with txId remapping
            let slot := st.nextPending % maxPending
            let upTx := st.nextUpTxId
            let pendArr := if st.pending.size < maxPending then Array.replicate maxPending {} else st.pending
            let entry : PendingQuery := {
              active := true
              origTxId := q.txId
              upTxId := upTx
              clientIp := clientIp
              clientPort := clientPort
              sentMs := nowMs
              key := q.qKey
            }
            let upReq := rewriteDnsTxId dnsReq upTx
            let st' := { st with
              pending := pendArr.set! slot entry
              nextPending := (slot + 1) % maxPending
              nextUpTxId := upTx + 1
              stats := { s0 with misses := s0.misses + 1, forwarded := s0.forwarded + 1 }
            }
            (st', .forwardUpstream upTx slot upReq)

/-- Correlates an upstream DNS reply with `pending[slot]`, caches NOERROR replies with
    clamped TTL (`10..300 s`), and returns `some (clientIp, clientPort, clientResp)`. -/
def handleUpstreamReply (st : DnsAppState) (slot : Nat) (upDnsResp : @& ByteArray)
    (nowMs : UInt64) : (DnsAppState × Option (UInt32 × UInt16 × ByteArray)) :=
  if hSlot : slot < st.pending.size then
    if upDnsResp.size < 12 then (st, none)
    else
      let entry := st.pending[slot]'hSlot
      if !entry.active || rd16Be upDnsResp 0 != entry.upTxId then
        (st, none)
      else
        match parseDnsReplyRcodeAndTtl upDnsResp with
        | none =>
          ({ st with stats := { st.stats with malformed := st.stats.malformed + 1 } }, none)
        | some (rcode, ttl) =>
          let st1 : DnsAppState := { st with
            pending := st.pending.set slot {} hSlot
            stats := { st.stats with upstreamReplies := st.stats.upstreamReplies + 1 }
          }
          let st2 :=
            if rcode == 0 && ttl > 0 then storeCache st1 entry.key upDnsResp ttl nowMs
            else st1
          let clientResp := rewriteDnsTxId upDnsResp entry.origTxId
          (st2, some (entry.clientIp, entry.clientPort, clientResp))
  else (st, none)

/-- Expires pending upstream queries older than `pendingTtlMs`. -/
def expirePending (st : DnsAppState) (nowMs : UInt64) : DnsAppState := Id.run do
  let mut pend := st.pending
  let mut timeouts := st.stats.timeouts
  for i in [:pend.size] do
    if h : i < pend.size then
      let e := pend[i]'h
      if e.active && nowMs >= e.sentMs + pendingTtlMs then
        pend := pend.set i {} h
        timeouts := timeouts + 1
  return { st with pending := pend, stats := { st.stats with timeouts := timeouts } }

/-! ## 5. Crossbar Ethernet/IPv4/UDP Frame Adapter -/

inductive CrossbarOutcome where
  | replyFrame (ethFrame : ByteArray)
  | forwardUpstream (upTxId : UInt16) (slot : Nat) (upDnsReq : ByteArray)
  | drop

instance : Inhabited CrossbarOutcome := ⟨.drop⟩

@[inline] private def setByte (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else b

private def wrapUdpReplyFrame (reqFrame dnsResp : @& ByteArray) : ByteArray := Id.run do
  let ihl := ((byteAt reqFrame 14) &&& 0x0F).toNat * 4
  let udpOff := 14 + ihl
  let srcMac := sliceBytes reqFrame 0 6
  let dstMac := sliceBytes reqFrame 6 6
  let srcIp := rd32Be reqFrame 30
  let dstIp := rd32Be reqFrame 26
  let srcPort := rd16Be reqFrame (udpOff + 2)
  let dstPort := rd16Be reqFrame udpOff
  let udpLen : UInt16 := (8 + dnsResp.size).toUInt16
  let mut udp := ByteArray.emptyWithCapacity (8 + dnsResp.size)
  udp := push16Be udp srcPort
  udp := push16Be udp dstPort
  udp := push16Be udp udpLen
  udp := push16Be udp 0
  for i in [:dnsResp.size] do udp := udp.push (byteAt dnsResp i)
  let rawCsum := SiloNet.Crossbar.udpChecksum srcIp dstIp udp
  let csum : UInt16 := if rawCsum == 0 then 0xFFFF else rawCsum
  let udpFixed := setByte (setByte udp 6 (csum >>> 8).toUInt8) 7 (csum &&& 0xFF).toUInt8
  return buildIpv4EthFrame srcMac dstMac srcIp dstIp 17 udpFixed (rd16Be dnsResp 0)

/-- Processes an Ethernet/IPv4/UDP/53 frame received from `SiloNet.Crossbar` (`DnsRx`). -/
def handleCrossbarFrame (st : DnsAppState) (frame : @& ByteArray) (nowMs : UInt64)
    : (DnsAppState × CrossbarOutcome) :=
  match SiloNet.Crossbar.classifyL2UdpDstPort frame with
  | some (0x0800, 17, 53) =>
    let ihl := ((byteAt frame 14) &&& 0x0F).toNat * 4
    let udpOff := 14 + ihl
    let dnsOff := udpOff + 8
    let ipTotal := (rd16Be frame 16).toNat
    let ipEnd := min frame.size (14 + ipTotal)
    if ipEnd <= dnsOff + 12 then (st, .drop)
    else
      let clientIp := rd32Be frame 26
      let clientPort := rd16Be frame udpOff
      let dnsReq := sliceBytes frame dnsOff (ipEnd - dnsOff)
      let (st', act) := handleQuery st clientIp clientPort dnsReq nowMs
      match act with
      | .replyClient resp => (st', .replyFrame (wrapUdpReplyFrame frame resp))
      | .forwardUpstream upTx slot upReq => (st', .forwardUpstream upTx slot upReq)
      | .drop => (st', .drop)
  | _ => (st, .drop)

/-! ## 6. Deterministic Self-Test -/

def selfTest : Bool := Id.run do
  let umbrelIp : UInt32 := 0xC0A84D14 -- 192.168.77.20
  let torGwIp  : UInt32 := 0xC0A84D15 -- 192.168.77.21
  let splitIp  : UInt32 := 0xC0A84D32 -- 192.168.77.50
  let extIp    : UInt32 := 0x5DB8D822 -- 93.184.216.34
  let clientIp : UInt32 := 0xC0A84D64 -- 192.168.77.100

  let st0 : DnsAppState := {
    leases := #[
      { hostname := "umbrel", ip := umbrelIp, expiresMs := 100000, active := true },
      { hostname := "winnow-tor-gateway.lan", ip := torGwIp, expiresMs := 0, active := true },
      { hostname := "stale-box", ip := 0xC0A84D99, expiresMs := 500, active := true }
    ]
    statics := #[
      { domain := "ph4.fralex.art", ip := splitIp, ttlSec := 120 }
    ]
    blocklist := #[
      { domain := "ads.tracker.example", mode := .nxdomain, matchSuffix := true },
      { domain := "telemetry.vendor.test", mode := .sinkholeZero, matchSuffix := false }
    ]
  }

  -- 1. Local *.lan resolution (case-insensitive, static lease, expired lease -> NXDOMAIN, unknown .lan -> NXDOMAIN)
  let qUmbrel := buildDnsQueryA 0x1001 "Umbrel.LAN"
  let (st1, a1) := handleQuery st0 clientIp 50001 qUmbrel 1000
  let umbrelOk := match a1 with
    | .replyClient resp => parseDnsReplyFirstA resp 0x1001 == some (umbrelIp, localLanTtlSec)
    | _ => false

  let qTor := buildDnsQueryA 0x1002 "winnow-tor-gateway.lan"
  let (st2, a2) := handleQuery st1 clientIp 50002 qTor 1000
  let torOk := match a2 with
    | .replyClient resp => parseDnsReplyFirstA resp 0x1002 == some (torGwIp, localLanTtlSec)
    | _ => false

  let qStale := buildDnsQueryA 0x1003 "stale-box.lan"
  let (st3, a3) := handleQuery st2 clientIp 50003 qStale 1000
  let staleNxOk := match a3 with
    | .replyClient resp => (rd16Be resp 2 &&& 0x000F) == 3 && rd16Be resp 6 == 0
    | _ => false

  -- 2. Static split-horizon override
  let qSplit := buildDnsQueryA 0x1004 "ph4.fralex.art"
  let (st4, a4) := handleQuery st3 clientIp 50004 qSplit 1000
  let splitOk := match a4 with
    | .replyClient resp => parseDnsReplyFirstA resp 0x1004 == some (splitIp, 120)
    | _ => false

  -- 3. Blocklist: suffix NXDOMAIN, exact 0.0.0.0 sinkhole, and non-matching sibling boundary
  let qBlkSub := buildDnsQueryA 0x1005 "pixel.ads.tracker.example"
  let (st5, a5) := handleQuery st4 clientIp 50005 qBlkSub 1000
  let blkNxOk := match a5 with
    | .replyClient resp => (rd16Be resp 2 &&& 0x000F) == 3
    | _ => false

  let qBlkSink := buildDnsQueryA 0x1006 "telemetry.vendor.test"
  let (st6, a6) := handleQuery st5 clientIp 50006 qBlkSink 1000
  let blkSinkOk := match a6 with
    | .replyClient resp => parseDnsReplyFirstA resp 0x1006 == some (0, sinkholeTtlSec)
    | _ => false

  let boundaryOk := !matchesDomainRule "notads.tracker.example" "ads.tracker.example" true

  -- 4. Upstream forward + txId remapping + reply correlation + wrong-txId rejection + cache hit & TTL clamping/expiry
  let qExt := buildDnsQueryA 0x2001 "example.com"
  let (st7, a7) := handleQuery st6 clientIp 50007 qExt 1000
  let (st8, fwdAndCacheOk) := match a7 with
    | .forwardUpstream upTx slot upReq =>
      let remappedOk := upTx != 0x2001 && rd16Be upReq 0 == upTx
      -- Build upstream reply with raw TTL=3s (must clamp to minCacheTtlSec=10s)
      let upQEnd := (parseDnsQuery upReq).map DnsQuestion.qEnd |>.getD upReq.size
      let upResp := buildDnsReplyA upReq upQEnd extIp 3 false
      -- Wrong txId must be rejected
      let wrongResp := rewriteDnsTxId upResp (upTx + 7)
      let (stWrong, rWrong) := handleUpstreamReply st7 slot wrongResp 1050
      let wrongRej := rWrong.isNone
      -- Correct upstream reply correlates & caches
      let (stRep, rOk) := handleUpstreamReply stWrong slot upResp 1050
      let corrOk := match rOk with
        | some (cIp, cPort, cResp) =>
          cIp == clientIp && cPort == 50007 && parseDnsReplyFirstA cResp 0x2001 == some (extIp, 3)
        | none => false
      -- Cache hit at t=5000ms (within clamped 10s TTL) with a different client txId & uppercase name
      let qExt2 := buildDnsQueryA 0x2002 "EXAMPLE.COM"
      let (stHit, aHit) := handleQuery stRep clientIp 50008 qExt2 5000
      let hitOk := match aHit with
        | .replyClient resp => parseDnsReplyFirstA resp 0x2002 == some (extIp, 3)
        | _ => false
      -- Cache expiry at t=12000ms (> 1050 + 10000ms) -> must forward again
      let (stExp, aExp) := handleQuery stHit clientIp 50009 qExt2 12000
      let expOk := match aExp with
        | .forwardUpstream _ _ _ => true
        | _ => false
      (stExp, remappedOk && wrongRej && corrOk && hitOk && expOk)
    | _ => (st7, false)

  -- 5. Malformed compression-pointer loop rejection (self-loop 0xC00C at offset 12, and 2-cycle)
  let mut selfLoop := ByteArray.emptyWithCapacity 18
  selfLoop := push16Be selfLoop 0x3001
  selfLoop := push16Be selfLoop 0x0100
  selfLoop := push16Be selfLoop 1
  selfLoop := push16Be selfLoop 0
  selfLoop := push16Be selfLoop 0
  selfLoop := push16Be selfLoop 0
  selfLoop := (selfLoop.push 0xC0).push 0x0C -- points directly to itself (offset 12)!
  selfLoop := push16Be selfLoop 1
  selfLoop := push16Be selfLoop 1
  let (st9, aLoop) := handleQuery st8 clientIp 50010 selfLoop 12000
  let selfLoopRej := match aLoop with | .drop => true | _ => false

  let mut twoCycle := ByteArray.emptyWithCapacity 22
  twoCycle := push16Be twoCycle 0x3002
  twoCycle := push16Be twoCycle 0x0100
  twoCycle := push16Be twoCycle 1
  twoCycle := push16Be twoCycle 0
  twoCycle := push16Be twoCycle 0
  twoCycle := push16Be twoCycle 0
  twoCycle := (twoCycle.push 0xC0).push 0x0E -- offset 12 -> 14
  twoCycle := (twoCycle.push 0xC0).push 0x0C -- offset 14 -> 12 (cycle!)
  twoCycle := push16Be twoCycle 1
  twoCycle := push16Be twoCycle 1
  let (st10, aCyc) := handleQuery st9 clientIp 50011 twoCycle 12000
  let twoCycleRej := match aCyc with | .drop => true | _ => false

  -- 6. Bounded cache capacity check (insert 80 distinct entries, array stays exactly 64)
  let mut stCap := st10
  for i in [:80] do
    let k := makeQuestionKey ("h" ++ Nat.repr i ++ ".test") 1 1
    stCap := storeCache stCap k qUmbrel 9999 20000
  let capBoundOk := stCap.cache.size == maxCache

  -- 7. Stats check
  let statsOk :=
    st10.stats.localLan == 3 &&
    st10.stats.staticHits == 1 &&
    st10.stats.blocked == 2 &&
    st10.stats.hits == 1 &&
    st10.stats.misses == 2 &&
    st10.stats.forwarded == 2 &&
    st10.stats.malformed == 2

  return umbrelOk && torOk && staleNxOk && splitOk && blkNxOk && blkSinkOk &&
    boundaryOk && fwdAndCacheOk && selfLoopRej && twoCycleRej && capBoundOk && statsOk

end DnsApp

end SiloApps
