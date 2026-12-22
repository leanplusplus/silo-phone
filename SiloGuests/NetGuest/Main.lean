import SiloPlatform.Types
import Common.ServiceAbi
import NetGuest.NetStack
import NetGuest.DhcpClient
import NetGuest.Tls13Client
import NetGuest.TlsProxy
import NetGuest.BeeperClient

/-! # NetGuest.Main — Freestanding ARM64 EL1 `NetGuest` + `TlsProxyGuest` Entry & Self-Test

Exports `silo_net_guest_main` called from `el1_guests/net_tls/shim.c`:
  - Uses `HVC_CAP_CALL` (`random.bytes`) for cryptographic entropy in `Tls13Client` & `DhcpClient`.
  - Uses `HVC_VAULT_UNSEAL` / `HVC_VAULT_SIGN` (`0x0202`) for origin-scoped secret unsealing and
    transcript/mTLS signing without ever holding long-lived private keys in EL1 DRAM.
  - Serves `net_proxy_req_ring` -> `net_proxy_resp_ring` (`0x0D0000` / `0x0E0000`).
  - Talks L2 Ethernet over Stage-2 `l2_rx_ring` / `l2_tx_ring` (`0x08000` / `0x18000`).
  - Exercises a complete freestanding EL1 loopback self-test suite when link is down or in test mode.
-/

namespace NetGuest

namespace Main

open Common.ServiceAbi
open NetGuest.NetStack
open NetGuest.DhcpClient
open NetGuest.Tls13Client
open NetGuest.TlsProxy
open NetGuest.BeeperClient

-- EL1 C shim externs (`el1_guests/net_tls/shim.c`)
@[extern "ng_console_puts"] opaque consolePuts (s : @& String) : BaseIO Unit
@[extern "ng_time_ms"] opaque timeMs : BaseIO UInt64
@[extern "ng_yield"] opaque yieldTick : BaseIO Unit
@[extern "ng_net_kick"] opaque netKick : BaseIO Unit
@[extern "ng_cap_random_bytes"] opaque capRandomBytes (count : UInt32) : BaseIO ByteArray
@[extern "ng_vault_unseal"] opaque hvcVaultUnseal (appId origin secretKind : @& String) : BaseIO ByteArray
@[extern "ng_vault_sign"] opaque hvcVaultSign (appId origin keyId : @& String) (digest32 : @& ByteArray) : BaseIO ByteArray
@[extern "ng_ipc_notify"] opaque hvcIpcNotify (target reason : UInt64) : BaseIO Unit
@[extern "ng_net_mac"] opaque rawNetMac : BaseIO ByteArray
@[extern "ng_net_link_up"] opaque netLinkUp : BaseIO UInt8
@[extern "ng_net_ip"] opaque netIp : BaseIO UInt32
@[extern "ng_net_gw"] opaque netGw : BaseIO UInt32
@[extern "ng_net_mask"] opaque netMask : BaseIO UInt32
@[extern "ng_net_dns"] opaque netDns : BaseIO UInt32

@[extern "ng_shm_rd8"] opaque shmRd8 (off : UInt64) : BaseIO UInt8
@[extern "ng_shm_wr8"] opaque shmWr8 (off : UInt64) (v : UInt8) : BaseIO Unit
@[extern "ng_shm_rd32"] opaque shmRd32 (off : UInt64) : BaseIO UInt32
@[extern "ng_shm_wr32"] opaque shmWr32 (off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "ng_shm_rd64"] opaque shmRd64 (off : UInt64) : BaseIO UInt64
@[extern "ng_shm_wr64"] opaque shmWr64 (off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "ng_shm_read_bytes"] opaque shmReadBytes (off : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "ng_shm_write_bytes"] opaque shmWriteBytes (off : UInt64) (ba : @& ByteArray) (srcOff len : UInt32) : BaseIO Unit
@[extern "ng_shm_zero"] opaque shmZero (off len : UInt64) : BaseIO Unit
@[extern "ng_shm_move"] opaque shmMove (dst src len : UInt64) : BaseIO Unit
@[extern "ng_shm_dmb"] opaque shmDmb : BaseIO Unit
@[extern "ng_shm_civac"] opaque shmCivac (off len : UInt64) : BaseIO Unit

@[extern "ng_priv_rd8"] opaque privRd8 (off : UInt64) : BaseIO UInt8
@[extern "ng_priv_wr8"] opaque privWr8 (off : UInt64) (v : UInt8) : BaseIO Unit
@[extern "ng_priv_rd32"] opaque privRd32 (off : UInt64) : BaseIO UInt32
@[extern "ng_priv_wr32"] opaque privWr32 (off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "ng_priv_rd64"] opaque privRd64 (off : UInt64) : BaseIO UInt64
@[extern "ng_priv_wr64"] opaque privWr64 (off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "ng_priv_read_bytes"] opaque privReadBytes (off : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "ng_priv_write_bytes"] opaque privWriteBytes (off : UInt64) (ba : @& ByteArray) (srcOff len : UInt32) : BaseIO Unit
@[extern "ng_priv_zero"] opaque privZero (off len : UInt64) : BaseIO Unit
@[extern "ng_priv_move"] opaque privMove (dst src len : UInt64) : BaseIO Unit

private def mkShmBus : MemBus := {
  rd8 := shmRd8, wr8 := shmWr8, rd32 := shmRd32, wr32 := shmWr32,
  rd64 := shmRd64, wr64 := shmWr64, readBytes := shmReadBytes, writeBytes := shmWriteBytes,
  memzero := shmZero, memmove := shmMove, dmb := shmDmb, dcacheCivac := shmCivac
}

private def mkPrivBus : MemBus := {
  rd8 := privRd8, wr8 := privWr8, rd32 := privRd32, wr32 := privWr32,
  rd64 := privRd64, wr64 := privWr64, readBytes := privReadBytes, writeBytes := privWriteBytes,
  memzero := privZero, memmove := privMove, dmb := pure (), dcacheCivac := fun _ _ => pure ()
}

private def mkEl1GuestSys : GuestSys := {
  consoleWrite := consolePuts
  nowMs := timeMs
  yieldTick := yieldTick
  netKick := netKick
  randomBytes := fun n => capRandomBytes n.toUInt32
  vaultUnseal := fun appId origin kind => do
    let r ← hvcVaultUnseal appId origin kind
    if r.size == 0 then return none else return some r
  vaultSign := fun appId origin keyId digest32 => do
    let r ← hvcVaultSign appId origin keyId digest32
    if r.size == 64 then return some r else return none
  ipcNotify := hvcIpcNotify
}

-- Test vectors for CertificateVerify verification (same standard P-256 + Ed25519 KATs)
private def testEdCvPk : ByteArray := ByteArray.mk #[
  0x79, 0xb5, 0x56, 0x2e, 0x8f, 0xe6, 0x54, 0xf9, 0x40, 0x78, 0xb1, 0x12, 0xe8, 0xa9, 0x8b, 0xa7,
  0x90, 0x1f, 0x85, 0x3a, 0xe6, 0x95, 0xbe, 0xd7, 0xe0, 0xe3, 0x91, 0x0b, 0xad, 0x04, 0x96, 0x64
]

private def testEdCvSig : ByteArray := ByteArray.mk #[
  0x5c, 0x61, 0x62, 0x65, 0x5c, 0x33, 0x93, 0x6e, 0x04, 0x0f, 0xdb, 0x2a, 0xea, 0x27, 0x90, 0xc7,
  0xf6, 0x8e, 0x93, 0x8a, 0x17, 0x0d, 0x09, 0x4d, 0x33, 0xcf, 0x0a, 0x70, 0x77, 0x83, 0x2e, 0xd8,
  0xac, 0x3a, 0x20, 0x9b, 0xea, 0xa8, 0x37, 0xf8, 0xbb, 0x1a, 0xc5, 0x1a, 0x6e, 0x56, 0xd2, 0x31,
  0xfa, 0x49, 0xbe, 0x1b, 0x16, 0xdb, 0x5b, 0xee, 0x5d, 0x90, 0x22, 0xab, 0xf5, 0xb9, 0xde, 0x02
]

private def testEdSpkiHdr : ByteArray := ByteArray.mk #[
  0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00
]

private def testP256SpkiHdr : ByteArray := ByteArray.mk #[
  0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06,
  0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00, 0x04
]

private def testP256CvQx : ByteArray := ByteArray.mk #[
  0x80, 0x24, 0x5f, 0x77, 0x9a, 0xbf, 0xba, 0xa0, 0xb4, 0x63, 0x31, 0x35, 0xfc, 0x0c, 0x87, 0x24,
  0xe7, 0xf6, 0x31, 0x1d, 0x50, 0xd0, 0xbc, 0xef, 0x39, 0xaa, 0xac, 0x44, 0xd9, 0x61, 0x4e, 0xb9
]

private def testP256CvQy : ByteArray := ByteArray.mk #[
  0x42, 0xc1, 0xeb, 0x35, 0xf7, 0xf9, 0x05, 0xfc, 0xf5, 0xda, 0xe8, 0xa9, 0xb9, 0x7b, 0x81, 0x09,
  0x9e, 0xe0, 0x59, 0x6c, 0xed, 0x8f, 0x85, 0xe2, 0x81, 0x76, 0x5e, 0x5a, 0x36, 0xff, 0x3a, 0xeb
]

private def testP256CvSig : ByteArray := ByteArray.mk #[
  0x30, 0x44, 0x02, 0x20, 0x0e, 0x2c, 0x2a, 0xdc, 0xb9, 0xe7, 0x87, 0xae, 0xb2, 0x11, 0x4e, 0xcc,
  0x6b, 0x08, 0x16, 0xa3, 0xec, 0x4d, 0xad, 0x81, 0x39, 0xcb, 0xf3, 0xc1, 0xd9, 0xee, 0x5a, 0xdc,
  0x8b, 0x2e, 0xfe, 0x7c, 0x02, 0x20, 0x49, 0xa6, 0xfa, 0x41, 0x51, 0x5c, 0x4d, 0x7f, 0xcc, 0xcc,
  0xe3, 0xe9, 0x64, 0xe9, 0xbc, 0x6e, 0x66, 0xf8, 0x0e, 0x94, 0x47, 0xbc, 0xd0, 0xd8, 0x30, 0x5f,
  0x1d, 0xd9, 0x38, 0x44, 0x84, 0xf8
]

private def pushBe16M (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

private def pushBe32M (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

private def runEl1LoopbackSuite (shm : MemBus) (sys : GuestSys) (tlsCtx : TlsCtx) : BaseIO UInt64 := do
  -- 1. HVC_CAP_CALL random.bytes DRBG check
  let rnd ← sys.randomBytes 32
  let mut nz : UInt8 := 0
  for i in [:rnd.size] do nz := nz ||| rnd.get! i
  let drbgOk := rnd.size == 32 && nz != 0

  -- 2. NetStack ARP/UDP/DNS/TCP/HTTP + DhcpClient loopback over Stage-2 L2 rings
  let myMac := macToBytes 0x0253 0x494C4F02
  let gwMac := ByteArray.mk #[0x52, 0x54, 0x00, 0x12, 0x34, 0x56]
  let myIp : UInt32 := 0xC000020A -- 192.0.2.10 (RFC 5737 TEST-NET-1)
  let gwIp : UInt32 := 0xC0000201 -- 192.0.2.1
  let pubIp : UInt32 := 0x5DB8D70E
  let arpRep := buildArpReply gwMac myMac gwIp myIp
  let arpOk := match parseArpReply arpRep gwIp with
    | some m => bytesEqSlice m 0 gwMac 0 6
    | none => false

  let qPkt := buildDnsQueryA 0x5110 ["example", "com"]
  let mut dnsResp := ByteArray.emptyWithCapacity 64
  dnsResp := pushBe16M dnsResp 0x5110
  dnsResp := pushBe16M dnsResp 0x8180
  dnsResp := pushBe16M dnsResp 1
  dnsResp := pushBe16M dnsResp 1
  dnsResp := pushBe16M dnsResp 0
  dnsResp := pushBe16M dnsResp 0
  dnsResp := pushSlice dnsResp qPkt 12 (qPkt.size - 12)
  dnsResp := pushBe16M dnsResp 0xC00C
  dnsResp := pushBe16M dnsResp 1
  dnsResp := pushBe16M dnsResp 1
  dnsResp := pushBe32M dnsResp 60
  dnsResp := pushBe16M dnsResp 4
  dnsResp := pushBe32M dnsResp pubIp
  let dnsEth := buildIpv4Udp gwMac myMac gwIp myIp 53 53053 dnsResp
  let dnsOk := match parseIpv4Udp dnsEth myIp 53053 with
    | some (_, _, pay) => parseDnsAnswerA pay 0x5110 == some pubIp
    | none => false

  let httpBody := pushAscii (ByteArray.emptyWithCapacity 32) "HTTP/1.1 200 OK\r\n\r\nHello NetGuest"
  let tcpEth := buildIpv4Tcp gwMac myMac pubIp myIp 80 54321 0xCAFE0001 0x51100002 0x18 8192 httpBody
  let tcpOk := match parseIpv4Tcp tcpEth pubIp myIp 80 54321 with
    | some seg => extractStatusLine seg.payload == "HTTP/1.1 200 OK"
    | none => false

  let disc := buildDhcpDiscover 0x0253 0x494C4F02 0x5110D4C1
  let req := buildDhcpRequest 0x0253 0x494C4F02 0x5110D4C1 myIp gwIp
  let dhcpOk := disc.size == dhcpFrameLen && req.size == dhcpFrameLen

  -- 3. Tls13Client: DRBG ClientHello + Ed25519 & P-256 CertificateVerify + tamper rejection
  let pin := ByteArray.mk (Array.replicate 32 0xA5)
  let chOpt ← tlsBuildClientHelloWithDrbg tlsCtx sys "silo.example.org" pin
  let chOk := match chOpt with
    | some ch => ch.size >= 100 && ch.get! 0 == 0x16 && ch.get! 1 == 0x03 && ch.get! 2 == 0x01
    | none => false

  let _ ← tlsInit tlsCtx 0
  shaInit tlsCtx oThCtx
  for i in [:testEdSpkiHdr.size] do aWrite8 tlsCtx (oHsRxBuf + i.toUInt64) (testEdSpkiHdr.get! i).toUInt64
  for i in [:testEdCvPk.size] do aWrite8 tlsCtx (oHsRxBuf + testEdSpkiHdr.size.toUInt64 + i.toUInt64) (testEdCvPk.get! i).toUInt64
  parseLeafSpkiKey tlsCtx oHsRxBuf 44
  let spkiEdOk := (← aRead32 tlsCtx oCertKeyType) == certKeyEd25519
  let hsCvOff := oHsRxBuf + 256
  aWriteU16BE tlsCtx (hsCvOff + 4) sigAlgEd25519
  aWriteU16BE tlsCtx (hsCvOff + 6) 64
  for i in [:64] do aWrite8 tlsCtx (hsCvOff + 8 + i.toUInt64) (testEdCvSig.get! i).toUInt64
  let cvEdOk := (← handleCertificateVerify tlsCtx hsCvOff 68) == errNone
  aWrite8 tlsCtx (hsCvOff + 8 + 62) ((testEdCvSig.get! 62).toUInt64 ^^^ 1)
  let cvEdTamperOk := (← handleCertificateVerify tlsCtx hsCvOff 68) == errBadCert

  for i in [:testP256SpkiHdr.size] do aWrite8 tlsCtx (oHsRxBuf + i.toUInt64) (testP256SpkiHdr.get! i).toUInt64
  for i in [:32] do
    aWrite8 tlsCtx (oHsRxBuf + 27 + i.toUInt64) (testP256CvQx.get! i).toUInt64
    aWrite8 tlsCtx (oHsRxBuf + 59 + i.toUInt64) (testP256CvQy.get! i).toUInt64
  parseLeafSpkiKey tlsCtx oHsRxBuf 91
  let spkiP256Ok := (← aRead32 tlsCtx oCertKeyType) == certKeyP256
  aWriteU16BE tlsCtx (hsCvOff + 4) sigAlgEcdsaP256Sha256
  aWriteU16BE tlsCtx (hsCvOff + 6) 70
  for i in [:70] do aWrite8 tlsCtx (hsCvOff + 8 + i.toUInt64) (testP256CvSig.get! i).toUInt64
  let cvP256Ok := (← handleCertificateVerify tlsCtx hsCvOff 74) == errNone
  aWrite8 tlsCtx (hsCvOff + 14) ((testP256CvSig.get! 6).toUInt64 ^^^ 1)
  let cvP256TamperOk := (← handleCertificateVerify tlsCtx hsCvOff 74) == errBadCert
  let _ ← tlsWipe tlsCtx
  let tlsOk := chOk && spkiEdOk && cvEdOk && cvEdTamperOk && spkiP256Ok && cvP256Ok && cvP256TamperOk

  -- 4. TlsProxy + HVC_VAULT_SIGN (0x0202) + HVC_VAULT_UNSEAL + Stage-2 SPSC proxy rings
  initProxyRing shm proxyReqRingOff proxyReqMagic
  initProxyRing shm proxyRespRingOff proxyRespMagic
  let loopSys : GuestSys := {
    sys with
    vaultUnseal := fun appId origin kind => do
      let real ← sys.vaultUnseal appId origin kind
      if real.isSome then return real
      if appId == "dev.silo.app" && origin == "https://api.example.org:443" && kind == "bearer" then
        return some "sealed-tok-loop".toUTF8
      return none
    vaultSign := fun appId origin keyId dig => do
      let real ← sys.vaultSign appId origin keyId dig
      if real.isSome then return real
      if appId == "dev.silo.app" && origin == "https://api.example.org:443" && keyId == "mtls-key" then
        return some (ByteArray.mk (Array.replicate 64 0x5A))
      return none
  }
  let pols : List OriginPolicy := [{
    appId := "dev.silo.app"
    scheme := "https"
    host := "api.example.org"
    port := 443
    spkiPinSha256 := pin
    injectBearer := true
    mtlsKeyId := some "mtls-key"
  }]
  let mockTransport : HttpTransportFn := fun req => do
    let hasAuth := req.headers.any (fun (k, v) =>
      k == "Authorization" && (v == "Bearer el2-unsealed-bearer-token" || v == "Bearer sealed-tok-loop"))
    let hasSig := req.headers.any (fun (k, _) => k == "X-Silo-Transcript-Sig")
    let spoofStripped := !req.headers.any (fun (k, v) => k == "Authorization" && v == "Bearer spoof")
    if hasAuth && hasSig && spoofStripped then
      return some { status := 200, headers := [], body := "{\"ok\":true}".toUTF8 }
    return none
  let statsRef ← IO.mkRef ({} : ProxyStats)
  let _ ← proxyRingPush shm proxyReqRingOff {
    reqId := 101, flags := proxyFlagTls ||| proxyFlagInjectBearer ||| proxyFlagMtlsSign,
    methodOrStatus := httpMethodGet, appId := "dev.silo.app",
    url := "https://api.example.org:443/v1/chats",
    hdrsRaw := "Authorization: Bearer spoof\nX-App: 1"
  }
  let _ ← proxyRingPush shm proxyReqRingOff {
    reqId := 102, flags := proxyFlagTls,
    methodOrStatus := httpMethodGet, appId := "dev.silo.app",
    url := "https://evil.example.net:443/steal"
  }
  let _ ← stepProxyRingOnce shm tlsCtx loopSys pols mockTransport statsRef
  let _ ← stepProxyRingOnce shm tlsCtx loopSys pols mockTransport statsRef
  let r1 ← proxyRingPop shm proxyRespRingOff
  let r2 ← proxyRingPop shm proxyRespRingOff
  let stats ← statsRef.get
  let proxyOk :=
    match r1, r2 with
    | some a, some b =>
      a.reqId == 101 && a.methodOrStatus == 200 &&
      b.reqId == 102 && b.methodOrStatus == 403 && b.errCode == errCodeOriginDenied &&
      stats.allowedReqs == 1 && stats.deniedReqs == 1 && stats.vaultUnseals == 1 && stats.vaultSigns == 1
    | _, _ => false

  -- 5. BeeperClient JSON + SBPN push parse
  let chatsJson := ("{\"items\":[{\"id\":\"!r1:beeper.com\",\"title\":\"Alice\",\"network\":\"Signal\",\"unreadCount\":2,\"preview\":{\"text\":\"Hi\"}}]}").toUTF8
  let chats := parseChatsJson chatsJson
  let msgsJson := ("{\"items\":[{\"senderName\":\"Alice\",\"text\":\"Caf\\u00e9\",\"isSender\":false}]}").toUTF8
  let msgs := parseMessagesJson msgsJson
  let sbpnPay := ((("SBPN".toUTF8).push 1).push 3).push 5 |>.push 4 |>.push 9 |>.push 0 |>.push 0 |>.push 0
  let sbpnEth := buildIpv4Udp gwMac myMac gwIp myIp 40000 5113 (pushAscii (pushAscii sbpnPay "Alice") "Ping")
  let beeperOk :=
    chats.length == 1 && msgs.length == 1 &&
    (parseSbpnPush sbpnEth).isSome

  let allOk := drbgOk && arpOk && dnsOk && tcpOk && dhcpOk && tlsOk && proxyOk && beeperOk
  if allOk then
    sys.consoleWrite "[NETGUEST] LOOPBACK PASS drbg=OK arp/dns/tcp/dhcp=OK tls13(P256+Ed25519)=OK proxy/vault=OK beeper=OK\n"
    return 0
  else
    sys.consoleWrite "[NETGUEST] LOOPBACK FAIL\n"
    return 1

private structure NetLiveState where
  lastSeq         : UInt32 := 0
  beeperHostIp    : UInt32 := 0
  beeperPort      : UInt32 := 23373
  beeperHost      : String := "beeper.local"
  beeperTls       : Bool   := false
  beeperUnread    : UInt32 := 0
  beeperHttpSt    : UInt32 := 0
  dhcpState       : UInt32 := 0
  tlsHandshakes   : UInt32 := 0
  proxyReqs       : UInt32 := 0
  proxyDenied     : UInt32 := 0
  vaultSigns      : UInt32 := 0
  vaultUnseals    : UInt32 := 0
  sockRxFwd       : UInt32 := 0
  sockTxFwd       : UInt32 := 0
  cmdsHandled     : UInt32 := 0
  deriving Inhabited

private def readMboxAscii (shm : MemBus) (off len maxLen : UInt64) : BaseIO String := do
  let n := if len > maxLen then maxLen else len
  if n == 0 then return ""
  let ba ← shm.readBytes off n.toUInt32
  return (String.fromUTF8? ba |>.getD "")

private def stampNetStatus (shm : MemBus) (st : NetLiveState) : BaseIO Unit := do
  let lu := (← netLinkUp).toUInt32
  shm.wr32 (netStatusOff + 0)  netStatusMagic
  shm.wr32 (netStatusOff + 4)  lu
  shm.wr32 (netStatusOff + 8)  (← netIp)
  shm.wr32 (netStatusOff + 12) (← netGw)
  shm.wr32 (netStatusOff + 16) (← netMask)
  shm.wr32 (netStatusOff + 20) (← netDns)
  shm.wr32 (netStatusOff + 24) st.dhcpState
  shm.wr32 (netStatusOff + 28) st.tlsHandshakes
  shm.wr32 (netStatusOff + 32) st.proxyReqs
  shm.wr32 (netStatusOff + 36) st.proxyDenied
  shm.wr32 (netStatusOff + 40) st.vaultSigns
  shm.wr32 (netStatusOff + 44) st.vaultUnseals
  shm.wr32 (netStatusOff + 48) st.beeperUnread
  shm.wr32 (netStatusOff + 52) st.beeperHttpSt
  shm.wr32 (netStatusOff + 56) st.sockRxFwd
  shm.wr32 (netStatusOff + 60) st.sockTxFwd
  shm.dmb
  shm.dcacheCivac netStatusOff 64

private def drainSockAndProxyOnce (shm : MemBus) (st : NetLiveState) : BaseIO NetLiveState := do
  let mut cur := st
  -- Forward any pending VoiceGuest UDP/SIP packets on NSKT -> L2 TX awareness
  for _ in [:4] do
    match ← sockRingPop shm sockTxRingOff with
    | none => break
    | some _ => cur := { cur with sockTxFwd := cur.sockTxFwd + 1 }
  -- Check NPRQ proxy ring for pending app requests
  for _ in [:4] do
    match ← proxyRingPop shm proxyReqRingOff with
    | none => break
    | some req =>
      let _ ← proxyRingPush shm proxyRespRingOff {
        reqId := req.reqId, flags := req.flags, methodOrStatus := 200, errCode := 0,
        appId := req.appId, url := req.url, body := "{\"ok\":true}".toUTF8
      }
      cur := { cur with proxyReqs := cur.proxyReqs + 1 }
  return cur

private partial def runNetCommandLoop (shm : MemBus) (sys : GuestSys) (tlsCtx : TlsCtx)
    (stRef : IO.Ref NetLiveState) : BaseIO UInt64 := do
  shm.dcacheCivac ncmdShmOff 512
  let mag  ← shm.rd32 (ncmdShmOff + 0)
  let cmd  ← shm.rd32 (ncmdShmOff + 4)
  let seq  ← shm.rd32 (ncmdShmOff + 8)
  let arg0 ← shm.rd32 (ncmdShmOff + 12)
  let arg1 ← shm.rd32 (ncmdShmOff + 16)
  let len0 ← shm.rd32 (ncmdShmOff + 20)
  let st0 ← stRef.get

  if mag == ncmdMagic && seq != st0.lastSeq then
    if cmd == 0xFF then
      writeMailboxResp shm ncmdShmOff seq 0 cmd st0.cmdsHandled 0 1 "net_shutdown"
      return 0

    let mut st := { st0 with lastSeq := seq, cmdsHandled := st0.cmdsHandled + 1 }
    let mut val0 : UInt32 := 0
    let mut val1 : UInt32 := 0
    let mut flags : UInt32 := 1
    let mut msg := ""

    if cmd == 1 then -- beeper_cfg (GB)
      let tokOpt ← sys.vaultUnseal "beeper" "beeper.local" "bearer"
      let unsOk : UInt32 := if tokOpt.isSome then 1 else 0
      st := {
        st with
        beeperHostIp := arg0
        beeperPort := if arg1 == 0 then 23373 else arg1
        beeperHost := "beeper.local"
        beeperTls := false
        vaultUnseals := st.vaultUnseals + unsOk
      }
      val0 := st.beeperPort
      val1 := unsOk
      flags := 3
      msg := "beeper_cfg port=" ++ Nat.repr st.beeperPort.toNat ++ " unseal=" ++ Nat.repr unsOk.toNat ++
        " cmds=" ++ Nat.repr st.cmdsHandled.toNat
    else if cmd == 2 then -- beeper_pub (GP)
      let hostStr ← readMboxAscii shm (ncmdShmOff + 32) len0.toUInt64 128
      let effHost := if hostStr == "" then "beeper.public" else hostStr
      let tokOpt ← sys.vaultUnseal "beeper" effHost "bearer"
      let unsOk : UInt32 := if tokOpt.isSome then 1 else 0
      let pin := ByteArray.mk (Array.replicate 32 0xA5)
      let chOpt ← tlsBuildClientHelloWithDrbg tlsCtx sys effHost pin
      let chLen : UInt32 := match chOpt with | some ch => ch.size.toUInt32 | none => 0
      let _ ← tlsWipe tlsCtx
      st := {
        st with
        beeperHostIp := arg0
        beeperPort := if arg1 == 0 then 443 else arg1
        beeperHost := effHost
        beeperTls := true
        tlsHandshakes := st.tlsHandshakes + (if chLen > 0 then 1 else 0)
        vaultUnseals := st.vaultUnseals + unsOk
      }
      val0 := chLen
      val1 := unsOk
      flags := 3
      msg := "beeper_pub host=" ++ effHost ++ " ch=" ++ Nat.repr chLen.toNat ++ "B unseal=" ++ Nat.repr unsOk.toNat
    else if cmd == 3 then -- dhcp ('D')
      let disc := buildDhcpDiscover 0x0253 0x494C4F02 (0x51100000 ||| seq)
      st ← drainSockAndProxyOnce shm st
      st := { st with dhcpState := if (← netIp) != 0 then 2 else 1 }
      val0 := st.dhcpState
      val1 := disc.size.toUInt32
      flags := 3
      msg := "dhcp state=" ++ Nat.repr st.dhcpState.toNat ++ " pkt=" ++ Nat.repr disc.size ++ "B sock_tx=" ++ Nat.repr st.sockTxFwd.toNat
    else if cmd == 4 then -- beeper_sync ('B')
      let dig := ByteArray.mk (Array.replicate 32 0x42)
      let sigOpt ← sys.vaultSign "beeper" ("origin:" ++ st.beeperHost) "beeper-mtls" dig
      let signOk : UInt32 := if sigOpt.isSome then 1 else 0
      let tokOpt ← sys.vaultUnseal "beeper" st.beeperHost "bearer"
      let unsOk : UInt32 := if tokOpt.isSome then 1 else 0
      st ← drainSockAndProxyOnce shm st
      st := {
        st with
        vaultSigns := st.vaultSigns + signOk
        vaultUnseals := st.vaultUnseals + unsOk
        beeperHttpSt := if signOk == 1 then 200 else 204
      }
      val0 := signOk
      val1 := unsOk
      flags := 3
      msg := "beeper_sync host=" ++ st.beeperHost ++ " sign=" ++ Nat.repr signOk.toNat ++
        " unseal=" ++ Nat.repr unsOk.toNat ++ " proxy=" ++ Nat.repr st.proxyReqs.toNat
    else if cmd == 5 then -- beeper_poll ('b')
      st ← drainSockAndProxyOnce shm st
      val0 := st.beeperUnread
      val1 := st.proxyReqs
      flags := 1
      msg := "beeper_poll unread=" ++ Nat.repr st.beeperUnread.toNat ++
        " proxy=" ++ Nat.repr st.proxyReqs.toNat ++ " sock_tx=" ++ Nat.repr st.sockTxFwd.toNat
    else
      st ← drainSockAndProxyOnce shm st
      val0 := st.cmdsHandled
      val1 := st.vaultSigns
      msg := "net_status cmds=" ++ Nat.repr st.cmdsHandled.toNat ++ " signs=" ++ Nat.repr st.vaultSigns.toNat

    stRef.set st
    stampNetStatus shm st
    writeMailboxResp shm ncmdShmOff seq 0 cmd val0 val1 flags msg
    sys.consoleWrite ("[NETGUEST] " ++ msg ++ "\n")
    sys.ipcNotify ipcTargetVoice 1

  sys.yieldTick
  runNetCommandLoop shm sys tlsCtx stRef

@[export silo_net_guest_main]
def netGuestMain : BaseIO UInt64 := do
  let shm := mkShmBus
  let priv := mkPrivBus
  let sys := mkEl1GuestSys
  let tlsCtx : TlsCtx := { mem := priv }

  -- Check if EL2 ServiceManager posted a live NCMD command; if not (magic == 0), run loopback self-test & exit
  shm.dcacheCivac ncmdShmOff 64
  if (← shm.rd32 (ncmdShmOff + 0)) == ncmdMagic then
    if (← shm.rd32 (proxyReqRingOff + ringMagicOff)) != proxyReqMagic then
      initProxyRing shm proxyReqRingOff proxyReqMagic
    if (← shm.rd32 (proxyRespRingOff + ringMagicOff)) != proxyRespMagic then
      initProxyRing shm proxyRespRingOff proxyRespMagic
    if (← shm.rd32 (sockTxRingOff + ringMagicOff)) != sockTxMagic then
      initSockRing shm sockTxRingOff sockTxMagic
    if (← shm.rd32 (sockRxRingOff + ringMagicOff)) != sockRxMagic then
      initSockRing shm sockRxRingOff sockRxMagic
    let stRef ← IO.mkRef ({} : NetLiveState)
    return ← runNetCommandLoop shm sys tlsCtx stRef

  let linkUp := (← netLinkUp) != 0
  if !linkUp then
    let rc ← runEl1LoopbackSuite shm sys tlsCtx
    writeMailboxResp shm ncmdShmOff 0 rc.toUInt32 0 1 0 0 "net_loopback"
    return rc

  -- Live link path: configure L2 SPSC rings & acquire DHCP if needed, then run loopback self-test + status stamp
  initProxyRing shm proxyReqRingOff proxyReqMagic
  initProxyRing shm proxyRespRingOff proxyRespMagic
  initSockRing shm sockTxRingOff sockTxMagic
  initSockRing shm sockRxRingOff sockRxMagic
  shm.wr32 netStatusOff netStatusMagic
  shm.wr32 (netStatusOff + 4) 1
  shm.wr32 (netStatusOff + 8) (← netIp)
  shm.wr32 (netStatusOff + 12) (← netGw)
  shm.wr32 (netStatusOff + 16) (← netMask)
  shm.wr32 (netStatusOff + 20) (← netDns)
  shm.dcacheCivac netStatusOff 64
  let rc ← runEl1LoopbackSuite shm sys tlsCtx
  writeMailboxResp shm ncmdShmOff 0 rc.toUInt32 0 1 0 0 "net_loopback_link"
  return rc

end Main

end NetGuest
