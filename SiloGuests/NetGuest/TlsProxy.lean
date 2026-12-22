import SiloPlatform.Types
import Common.ServiceAbi
import NetGuest.NetStack
import NetGuest.Tls13Client

/-! # NetGuest.TlsProxy — Origin-Scoped HTTP/TLS 1.3 Proxy Service over Stage-2 SPSC Rings

Receives origin-scoped HTTP requests from unprivileged App Guests on `net_proxy_req_ring`
(`0x000D0000`), enforces origin pinning (`scheme`, `host`, `port`, 32 B SPKI SHA-256 pin),
unseals only the origin-bound Bearer / `CF-Access` secret via `HVC_VAULT_UNSEAL` (`0x0202`),
signs mTLS / transcript hashes via `HVC_VAULT_SIGN` (`0x0202`) so long-lived private keys
NEVER enter EL1 DRAM, executes the HTTP/TLS 1.3 request, and writes the response to
`net_proxy_resp_ring` (`0x000E0000`).
-/

namespace NetGuest

namespace TlsProxy

open Common.ServiceAbi
open NetGuest.NetStack
open NetGuest.Tls13Client

structure OriginPolicy where
  appId          : String
  scheme         : String
  host           : String
  port           : UInt16
  spkiPinSha256  : ByteArray := ByteArray.emptyWithCapacity 0
  injectBearer   : Bool := false
  injectCfAccess : Bool := false
  mtlsKeyId      : Option String := none
  overrideIp     : UInt32 := 0
  deriving Inhabited

structure ParsedUrl where
  scheme : String
  host   : String
  port   : UInt16
  path   : String
  deriving Repr, BEq, Inhabited

structure ProxyExecReq where
  appId   : String
  method  : String
  url     : ParsedUrl
  headers : List (String × String)
  body    : ByteArray
  mtlsSig : Option ByteArray := none

structure ProxyExecResp where
  status  : UInt16
  headers : List (String × String)
  body    : ByteArray

abbrev HttpTransportFn := ProxyExecReq → BaseIO (Option ProxyExecResp)

structure ProxyStats where
  totalReqs   : UInt32 := 0
  allowedReqs : UInt32 := 0
  deniedReqs  : UInt32 := 0
  vaultUnseals : UInt32 := 0
  vaultSigns   : UInt32 := 0
  deriving Repr, Inhabited

def errCodeBadUrl       : UInt32 := 1
def errCodeBadMethod    : UInt32 := 2
def errCodeBadHeaders   : UInt32 := 3
def errCodeOriginDenied : UInt32 := 4
def errCodePinMissing   : UInt32 := 5
def errCodeVaultDenied  : UInt32 := 6
def errCodeNetFail      : UInt32 := 7

def asciiLowerStr (s : String) : String := Id.run do
  let utf := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity utf.size
  for i in [:utf.size] do
    let b := utf.get! i
    out := out.push (if b >= 0x41 && b <= 0x5A then b + 32 else b)
  return String.fromUTF8? out |>.getD s

private def hasByte (b : @& ByteArray) (needle : UInt8) : Bool := Id.run do
  for i in [:b.size] do
    if b.get! i == needle then return true
  return false

private def findByteFrom (b : @& ByteArray) (needle : UInt8) (start : Nat) : Option Nat := Id.run do
  for i in [start:b.size] do
    if b.get! i == needle then return some i
  return none

private def parseNatBytes? (b : @& ByteArray) : Option Nat := Id.run do
  if b.size == 0 then return none
  let mut acc := 0
  for i in [:b.size] do
    let ch := b.get! i
    if ch < 0x30 || ch > 0x39 then return none
    acc := acc * 10 + (ch - 0x30).toNat
  return some acc

private def strSliceBytes (b : @& ByteArray) (s e : Nat) : String :=
  String.fromUTF8? (sliceBytes b s (e - s)) |>.getD ""

private def hasPrefixStr (s pfx : String) : Bool :=
  let sb := s.toUTF8
  let pb := pfx.toUTF8
  sb.size >= pb.size && bytesEqSlice sb 0 pb 0 pb.size

def parseHttpUrl? (url : String) : Option ParsedUrl := do
  let ub := url.toUTF8
  let (scheme, defPort, restOff) ←
    if hasPrefixStr url "https://" then some ("https", (443 : UInt16), 8)
    else if hasPrefixStr url "http://" then some ("http", (80 : UInt16), 7)
    else none
  if restOff >= ub.size then none
  let restB := sliceBytes ub restOff (ub.size - restOff)
  let (authorityB, path) :=
    match findByteFrom restB 0x2F 0 with
    | some sl => (sliceBytes restB 0 sl, strSliceBytes restB sl restB.size)
    | none => (restB, "/")
  if authorityB.size == 0 then none
  let (host, port) ←
    match findByteFrom authorityB 0x3A 0 with
    | some col =>
      let h := strSliceBytes authorityB 0 col
      let pNat ← parseNatBytes? (sliceBytes authorityB (col + 1) (authorityB.size - (col + 1)))
      if h.isEmpty || pNat == 0 || pNat > 65535 then none
      some (asciiLowerStr h, pNat.toUInt16)
    | none =>
      let h ← String.fromUTF8? authorityB
      some (asciiLowerStr h, defPort)
  let hb := host.toUTF8
  let pb := path.toUTF8
  if hasByte hb 0x20 || hasByte hb 0x0D || hasByte hb 0x0A then none
  if hasByte pb 0x20 || hasByte pb 0x0D || hasByte pb 0x0A then none
  some { scheme, host, port, path }

def methodFromCode (code : UInt16) : Option String :=
  if code == httpMethodGet then some "GET"
  else if code == httpMethodPost then some "POST"
  else if code == httpMethodPut then some "PUT"
  else if code == httpMethodPatch then some "PATCH"
  else if code == httpMethodDelete then some "DELETE"
  else none

private def trimAscii (s : String) : String :=
  let b := s.toUTF8
  Id.run do
    let mut lo := 0
    while lo < b.size && (b.get! lo == 0x20 || b.get! lo == 0x09) do lo := lo + 1
    let mut hi := b.size
    while hi > lo && (b.get! (hi - 1) == 0x20 || b.get! (hi - 1) == 0x09 || b.get! (hi - 1) == 0x0D) do
      hi := hi - 1
    return strSliceBytes b lo hi

def parseAndSanitizeHeaders? (raw : String) : Option (List (String × String)) := Id.run do
  if raw.isEmpty then return some []
  let lines := strSplitOn raw "\n"
  let mut out : List (String × String) := []
  for ln in lines do
    let t := trimAscii ln
    if !t.isEmpty then
      let tb := t.toUTF8
      if hasByte tb 0x0D || hasByte tb 0x0A then return none
      match findByteFrom tb 0x3A 0 with
      | none => return none
      | some col =>
        let k := trimAscii (strSliceBytes tb 0 col)
        let v := trimAscii (strSliceBytes tb (col + 1) tb.size)
        if k.isEmpty then return none
        let kl := asciiLowerStr k
        -- Strip caller-supplied privileged/auth/framing headers
        if kl != "authorization" && kl != "cf-access-client-id" &&
           kl != "cf-access-client-secret" && kl != "host" &&
           kl != "content-length" && kl != "x-silo-transcript-sig" then
          out := out ++ [(k, v)]
  return some out

def matchOriginPolicy (policies : List OriginPolicy) (appId : String) (u : ParsedUrl) : Option OriginPolicy :=
  policies.find? fun o =>
    o.appId == appId &&
    asciiLowerStr o.scheme == u.scheme &&
    asciiLowerStr o.host == u.host &&
    o.port == u.port

def serializeHttpRequest (method path host : String) (headers : List (String × String)) (body : @& ByteArray) :
    ByteArray := Id.run do
  let mut hdr := method ++ " " ++ path ++ " HTTP/1.0\r\nHost: " ++ host ++ "\r\n"
  let mut hasUa := false
  let mut hasConn := false
  for (k, v) in headers do
    let kl := asciiLowerStr k
    if kl != "host" && kl != "content-length" then
      if kl == "user-agent" then hasUa := true
      if kl == "connection" then hasConn := true
      hdr := hdr ++ k ++ ": " ++ v ++ "\r\n"
  if !hasUa then hdr := hdr ++ "User-Agent: SiloTlsProxy/1.0\r\n"
  if !hasConn then hdr := hdr ++ "Connection: close\r\n"
  if body.size > 0 then hdr := hdr ++ "Content-Length: " ++ Nat.repr body.size ++ "\r\n"
  hdr := hdr ++ "\r\n"
  let hb := hdr.toUTF8
  let mut out := ByteArray.emptyWithCapacity (hb.size + body.size)
  out := pushSlice out hb 0 hb.size
  pushSlice out body 0 body.size

private def bytesToHexLower (ba : @& ByteArray) : String := Id.run do
  let hexDigit := fun (n : Nat) =>
    let v := n &&& 0xF
    (if v < 10 then 48 + v else 97 + (v - 10)).toUInt8
  let mut out := ByteArray.emptyWithCapacity (ba.size * 2)
  for i in [:ba.size] do
    let b := (ba.get! i).toNat
    out := out.push (hexDigit (b >>> 4))
    out := out.push (hexDigit (b &&& 0xF))
  return String.fromUTF8? out |>.getD ""

/-- Compute SHA-256 transcript digest of `(method || path || body)` inside `TlsCtx` arena (no private keys). -/
def computeRequestTranscriptDigest32 (tlsCtx : TlsCtx) (method path : String) (body : @& ByteArray) :
    BaseIO ByteArray := do
  let head := (method ++ " " ++ path ++ "\n").toUTF8
  let mut msg := ByteArray.emptyWithCapacity (head.size + body.size)
  msg := pushSlice msg head 0 head.size
  msg := pushSlice msg body 0 body.size
  shaInit tlsCtx oShaTmp
  let mut off : Nat := 0
  while off < msg.size do
    let rem := msg.size - off
    let chunk := if rem <= 256 then rem else 256
    for i in [:chunk] do
      aWrite8 tlsCtx (oTxRecBuf + i.toUInt64) (msg.get! (off + i)).toUInt64
    shaUpdate tlsCtx oShaTmp oTxRecBuf chunk.toUInt64
    off := off + chunk
  shaFinal tlsCtx oShaTmp oD0
  let mut d := ByteArray.emptyWithCapacity 32
  for i in [:32] do
    d := d.push (← aRead8 tlsCtx (oD0 + i.toUInt64)).toUInt8
  aZeroLoop tlsCtx oTxRecBuf 256
  aZeroLoop tlsCtx oD0 32
  return d

def processProxySlot
    (tlsCtx : TlsCtx) (sys : GuestSys) (policies : List OriginPolicy)
    (transport : HttpTransportFn) (statsRef : IO.Ref ProxyStats)
    (req : ProxyRingSlotData) : BaseIO ProxyRingSlotData := do
  let st0 ← statsRef.get
  statsRef.set { st0 with totalReqs := st0.totalReqs + 1 }
  let deny := fun (code : UInt32) (msg : String) => do
    let s ← statsRef.get
    statsRef.set { s with deniedReqs := s.deniedReqs + 1 }
    return { reqId := req.reqId, methodOrStatus := 403, errCode := code, body := msg.toUTF8 }

  let some method := methodFromCode req.methodOrStatus
    | return ← deny errCodeBadMethod "bad-method"
  let some u := parseHttpUrl? req.url
    | return ← deny errCodeBadUrl "bad-url"
  let some sanHdrs := parseAndSanitizeHeaders? req.hdrsRaw
    | return ← deny errCodeBadHeaders "bad-headers"
  let some pol := matchOriginPolicy policies req.appId u
    | return ← deny errCodeOriginDenied "origin-denied"
  if u.scheme == "https" && pol.spkiPinSha256.size != 32 then
    return ← deny errCodePinMissing "missing-spki-pin"

  let originStr := u.scheme ++ "://" ++ u.host ++ ":" ++ Nat.repr u.port.toNat
  let mut finalHdrs := sanHdrs

  -- Unseal ONLY the origin-bound Bearer secret via HVC_VAULT_UNSEAL
  if pol.injectBearer || (req.flags &&& proxyFlagInjectBearer) != 0 then
    if !pol.injectBearer then
      return ← deny errCodeVaultDenied "bearer-not-allowed"
    match ← sys.vaultUnseal req.appId originStr "bearer" with
    | none => return ← deny errCodeVaultDenied "bearer-unseal-failed"
    | some tokBytes =>
      let s ← statsRef.get
      statsRef.set { s with vaultUnseals := s.vaultUnseals + 1 }
      let tokStr := String.fromUTF8? tokBytes |>.getD ""
      if tokStr.isEmpty || hasByte tokBytes 0x0D || hasByte tokBytes 0x0A then
        return ← deny errCodeVaultDenied "invalid-bearer"
      finalHdrs := finalHdrs ++ [("Authorization", "Bearer " ++ tokStr)]

  -- Unseal ONLY the origin-bound CF-Access pair via HVC_VAULT_UNSEAL
  if pol.injectCfAccess || (req.flags &&& proxyFlagInjectCfAcc) != 0 then
    if !pol.injectCfAccess then
      return ← deny errCodeVaultDenied "cf-access-not-allowed"
    let some cidB ← sys.vaultUnseal req.appId originStr "cf_access_id"
      | return ← deny errCodeVaultDenied "cf-access-id-failed"
    let some csecB ← sys.vaultUnseal req.appId originStr "cf_access_secret"
      | return ← deny errCodeVaultDenied "cf-access-secret-failed"
    let s ← statsRef.get
    statsRef.set { s with vaultUnseals := s.vaultUnseals + 2 }
    let cid := String.fromUTF8? cidB |>.getD ""
    let csec := String.fromUTF8? csecB |>.getD ""
    if cid.isEmpty || csec.isEmpty then
      return ← deny errCodeVaultDenied "invalid-cf-access"
    finalHdrs := finalHdrs ++ [("CF-Access-Client-Id", cid), ("CF-Access-Client-Secret", csec)]

  -- Sign transcript / mTLS hash via HVC_VAULT_SIGN = 0x0202 (long-lived key stays in EL2 Vault!)
  let mut mtlsSig? : Option ByteArray := none
  if let some keyId := pol.mtlsKeyId then
    let digest32 ← computeRequestTranscriptDigest32 tlsCtx method u.path req.body
    match ← sys.vaultSign req.appId originStr keyId digest32 with
    | none => return ← deny errCodeVaultDenied "vault-sign-failed"
    | some sig64 =>
      let s ← statsRef.get
      statsRef.set { s with vaultSigns := s.vaultSigns + 1 }
      finalHdrs := finalHdrs ++ [("X-Silo-Transcript-Sig", bytesToHexLower sig64)]
      mtlsSig? := some sig64
  else if (req.flags &&& proxyFlagMtlsSign) != 0 then
    return ← deny errCodeVaultDenied "mtls-not-configured"

  match ← transport { appId := req.appId, method := method, url := u, headers := finalHdrs, body := req.body, mtlsSig := mtlsSig? } with
  | none =>
    let s ← statsRef.get
    statsRef.set { s with deniedReqs := s.deniedReqs + 1 }
    return { reqId := req.reqId, methodOrStatus := 502, errCode := errCodeNetFail, body := "upstream-error".toUTF8 }
  | some resp =>
    let s ← statsRef.get
    statsRef.set { s with allowedReqs := s.allowedReqs + 1 }
    let mut hdrOut := ""
    for (k, v) in resp.headers do
      hdrOut := hdrOut ++ k ++ ": " ++ v ++ "\n"
    let maxBody := if resp.body.size + hdrOut.toUTF8.size <= proxyMaxPayload.toNat then resp.body.size
      else if proxyMaxPayload.toNat > hdrOut.toUTF8.size then proxyMaxPayload.toNat - hdrOut.toUTF8.size else 0
    return {
      reqId := req.reqId
      methodOrStatus := resp.status
      errCode := 0
      hdrsRaw := hdrOut
      body := sliceBytes resp.body 0 maxBody
    }

def mkLiveTransport (tlsCtx : TlsCtx) (sys : GuestSys) (l2 : L2Transport)
    (netStRef : IO.Ref NetState) (policies : List OriginPolicy) : HttpTransportFn := fun req => do
  let cfg ← l2.netConfig
  if !cfg.linkUp || cfg.ipBe == 0 then return none
  let myMac := macToBytes cfg.macHi cfg.macLo
  let pol? := matchOriginPolicy policies req.appId req.url
  let nextHopIp := if cfg.gwBe != 0 then cfg.gwBe else cfg.dnsBe
  let some gwMac ← arpResolve sys l2 netStRef myMac cfg.ipBe nextHopIp 900 | return none
  let dnsIp := if cfg.dnsBe != 0 then cfg.dnsBe else 0x01010101
  let dstIpOpt ←
    match pol? with
    | some p => if p.overrideIp != 0 then pure (some p.overrideIp) else dnsResolveA sys l2 netStRef gwMac myMac cfg.ipBe dnsIp req.url.host 1800
    | none => dnsResolveA sys l2 netStRef gwMac myMac cfg.ipBe dnsIp req.url.host 1800
  let some dstIp := dstIpOpt | return none
  let rawReq := serializeHttpRequest req.method req.url.path req.url.host req.headers req.body
  let rawRespOpt ←
    if req.url.scheme == "https" then
      let some p := pol? | pure none
      httpsExchange tlsCtx sys l2 netStRef gwMac myMac cfg.ipBe dstIp req.url.port req.url.host p.spkiPinSha256 rawReq
    else
      httpExchangeRaw sys l2 netStRef gwMac myMac cfg.ipBe dstIp req.url.port rawReq 2500
  let some rawResp := rawRespOpt | return none
  let status := parseHttpStatusCode rawResp
  let hdrEnd := (findHttpHeaderEnd rawResp).getD 0
  let body := if hdrEnd > 0 && hdrEnd <= rawResp.size then sliceBytes rawResp hdrEnd (rawResp.size - hdrEnd)
    else ByteArray.emptyWithCapacity 0
  return some { status := status, headers := [], body := body }

/-- Pop up to 1 request from Stage-2 `net_proxy_req_ring` and push response to `net_proxy_resp_ring`. -/
def stepProxyRingOnce (shm : MemBus) (tlsCtx : TlsCtx) (sys : GuestSys)
    (policies : List OriginPolicy) (transport : HttpTransportFn)
    (statsRef : IO.Ref ProxyStats) : BaseIO Bool := do
  match ← proxyRingPop shm proxyReqRingOff with
  | none => return false
  | some req =>
    let resp ← processProxySlot tlsCtx sys policies transport statsRef req
    let _ ← proxyRingPush shm proxyRespRingOff resp
    return true

end TlsProxy

end NetGuest
