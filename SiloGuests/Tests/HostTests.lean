import SiloPlatform.Types
import Common.ServiceAbi
import NetGuest.NetStack
import NetGuest.DhcpClient
import NetGuest.Tls13Client
import NetGuest.TlsProxy
import NetGuest.BeeperClient
import VoiceGuest.SipClient
import VoiceGuest.VoicePump

/-! # Tests.HostTests — Comprehensive Host Lean Unit Test Suite for Phase 2 (`NetGuest` + `VoiceGuest`) -/

open Common.ServiceAbi
open NetGuest.NetStack
open NetGuest.DhcpClient
open NetGuest.Tls13Client
open NetGuest.TlsProxy
open NetGuest.BeeperClient
open VoiceGuest.SipClient
open VoiceGuest.VoicePump

private def assertCheck (name : String) (ok : Bool) : IO Bool := do
  IO.println s!"[HOST-TEST] {name}: {if ok then "PASS" else "FAIL"}"
  return ok

private def mkTestGuestSys (clockRef : IO.Ref UInt64) (ctrRef : IO.Ref UInt8) : GuestSys := {
  consoleWrite := fun _ => pure ()
  nowMs := do
    let t ← clockRef.get
    clockRef.set (t + 5)
    return t
  yieldTick := pure ()
  netKick := pure ()
  randomBytes := fun n => do
    let c0 ← ctrRef.get
    ctrRef.set (c0 + 1)
    let mut out := ByteArray.emptyWithCapacity n
    for i in [:n] do
      out := out.push ((c0 + i.toUInt8 * 17) ^^^ 0xA5)
    return out
  vaultUnseal := fun appId origin kind => do
    if appId == "dev.silo.beeper" && origin == "https://hub.example.org:443" && kind == "bearer" then
      return some "unsealed-beeper-secret".toUTF8
    if appId == "dev.silo.beeper" && origin == "https://hub.example.org:443" && kind == "cf_access_id" then
      return some "cf-id-123".toUTF8
    if appId == "dev.silo.beeper" && origin == "https://hub.example.org:443" && kind == "cf_access_secret" then
      return some "cf-sec-456".toUTF8
    return none
  vaultSign := fun appId origin keyId digest32 => do
    if appId == "dev.silo.beeper" && origin == "https://hub.example.org:443" &&
       keyId == "mtls-p256" && digest32.size == 32 then
      -- Deterministic 64-byte synthetic (r||s) signature bound to digest32[0]
      let mut sig := ByteArray.emptyWithCapacity 64
      for i in [:64] do sig := sig.push ((digest32.get! (i % 32)) ^^^ 0x5C)
      return some sig
    return none
  ipcNotify := fun _ _ => pure ()
}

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

private def be16 (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push v.toUInt8

private def be32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8

private def testNetStackAndDhcp (shm : MemBus) (sys : GuestSys) : IO Bool := do
  -- Stage-2 L2 SPSC ring transport + ARP + UDP + DNS + TCP + HTTP + DHCPv4
  shm.memzero l2RxRingOff l2RingSize
  shm.memzero l2TxRingOff l2RingSize
  let myIp : UInt32 := 0xC000020A -- 192.0.2.10
  let gwIp : UInt32 := 0xC0000201 -- 192.0.2.1
  let dnsIp : UInt32 := 0xC0000235 -- 192.0.2.53
  let pubIp : UInt32 := 0x5DB8D70E
  let myMac := macToBytes 0x0253 0x494C4F02
  let gwMac := ByteArray.mk #[0x52, 0x54, 0x00, 0x12, 0x34, 0x56]
  let cfgRef ← IO.mkRef ({ linkUp := true, macHi := 0x0253, macLo := 0x494C4F02, ipBe := myIp, gwBe := gwIp, maskBe := 0xFFFFFF00, dnsBe := dnsIp } : SiloPlatform.NetConfig)
  let rxQRef ← IO.mkRef ([] : List ByteArray)
  let txQRef ← IO.mkRef ([] : List ByteArray)
  let netStRef ← IO.mkRef ({} : NetState)

  let l2 : L2Transport := {
    netConfig := cfgRef.get
    pollRx := do
      let xs ← rxQRef.get
      match xs with
      | [] => return none
      | h :: t => rxQRef.set t; return some h
    sendTx := fun frm => do
      -- Auto-respond to ARP / DNS / DHCP / TCP SYN + HTTP in-memory!
      txQRef.set ((← txQRef.get) ++ [frm])
      if frm.size >= 42 && SiloPlatform.read16Be frm 12 == 0x0806 && SiloPlatform.read16Be frm 20 == 1 then
        let tpa := SiloPlatform.read32Be frm 38
        if tpa == gwIp then
          rxQRef.set ((← rxQRef.get) ++ [buildArpReply gwMac myMac gwIp myIp])
      else if let some (_, dstIp, sport, dport, pay) := parseIpv4UdpAny frm then
        if dport == 53 && pay.size >= 12 then
          let txid := SiloPlatform.read16Be pay 0
          let mut dnsResp := be16 (be16 (be16 (be16 (be16 (be16 (ByteArray.emptyWithCapacity 64) txid) 0x8180) 1) 1) 0) 0
          dnsResp := pushSlice dnsResp pay 12 (pay.size - 12)
          dnsResp := be32 (be16 (be32 (be16 (be16 (be16 dnsResp 0xC00C) 1) 1) 60) 4) pubIp
          rxQRef.set ((← rxQRef.get) ++ [buildIpv4Udp myMac gwMac dstIp myIp 53 sport dnsResp])
        else if dport == 67 && pay.size >= 248 then
          let xid := SiloPlatform.read32Be pay 4
          let mt := pay.get! 242
          let replyMt : UInt8 := if mt == dhcpMsgDiscover then dhcpMsgOffer else dhcpMsgAck
          let mut bootp := ByteArray.emptyWithCapacity 300
          bootp := (((bootp.push 2).push 1).push 6).push 0
          bootp := be32 bootp xid
          bootp := be16 (be16 bootp 0) 0x8000
          bootp := be32 (be32 (be32 (be32 bootp 0) myIp) gwIp) 0
          bootp := pushSlice bootp myMac 0 6
          for _ in [:202] do bootp := bootp.push 0
          bootp := be32 bootp dhcpMagicCookie
          bootp := ((bootp.push dhcpOptMsgType).push 1).push replyMt
          bootp := be32 ((bootp.push dhcpOptServerId).push 4) gwIp
          bootp := be32 ((bootp.push dhcpOptSubnetMask).push 4) 0xFFFFFF00
          bootp := be32 ((bootp.push dhcpOptRouter).push 4) gwIp
          bootp := be32 ((bootp.push dhcpOptDns).push 4) dnsIp
          bootp := be32 ((bootp.push dhcpOptLeaseTime).push 4) 3600
          bootp := bootp.push dhcpOptEnd
          while bootp.size < 300 do bootp := bootp.push 0
          rxQRef.set ((← rxQRef.get) ++ [buildIpv4Udp myMac gwMac gwIp myIp 67 68 bootp])
      else if frm.size >= 54 && SiloPlatform.read16Be frm 12 == 0x0800 && frm.get! 23 == 6 then
        let sport := SiloPlatform.read16Be frm 34
        let dport := SiloPlatform.read16Be frm 36
        let seq := SiloPlatform.read32Be frm 38
        let flags := frm.get! 47
        if dport == 80 && (flags &&& 0x02) != 0 then
          rxQRef.set ((← rxQRef.get) ++ [buildIpv4Tcp myMac gwMac pubIp myIp 80 sport 0xCAFE0001 (seq + 1) 0x12 16384 (ByteArray.emptyWithCapacity 0)])
        else if dport == 80 && frm.size > 54 then
          let ackNum := SiloPlatform.read32Be frm 42
          let body := "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nOK".toUTF8
          rxQRef.set ((← rxQRef.get) ++ [buildIpv4Tcp myMac gwMac pubIp myIp 80 sport ackNum (seq + (frm.size - 54).toUInt32) 0x18 16384 body])
          rxQRef.set ((← rxQRef.get) ++ [buildIpv4Tcp myMac gwMac pubIp myIp 80 sport (ackNum + body.size.toUInt32) (seq + (frm.size - 54).toUInt32) 0x11 16384 (ByteArray.emptyWithCapacity 0)])
      return true
  }

  let leaseOpt ← acquireDhcpLease sys l2 0x0253 0x494C4F02 1000
  let dhcpOk := leaseOpt == some { ipBe := myIp, gwBe := gwIp, maskBe := 0xFFFFFF00, dnsBe := dnsIp, serverBe := gwIp, leaseSec := 3600 }
  let macOpt ← arpResolve sys l2 netStRef myMac myIp gwIp 500
  let arpOk := match macOpt with | some m => bytesEqSlice m 0 gwMac 0 6 | none => false
  let dnsOpt ← dnsResolveA sys l2 netStRef gwMac myMac myIp dnsIp "example.org" 500
  let dnsOk := dnsOpt == some pubIp
  let httpOpt ← httpExchangeRaw sys l2 netStRef gwMac myMac myIp pubIp 80 "GET / HTTP/1.0\r\nHost: example.org\r\n\r\n".toUTF8 1000
  let httpOk := match httpOpt with | some r => parseHttpStatusCode r == 200 && extractStatusLine r == "HTTP/1.1 200 OK" | none => false
  let icmpReq := buildIcmpEchoRequest 0x0253 0x494C4F02 0x5254 0x00123456 myIp gwIp 0x5110 1 "ping".toUTF8
  let icmpOk := match parseIcmpEcho icmpReq with | some e => e.icmpType == 8 && e.ident == 0x5110 && e.payload == "ping".toUTF8 | none => false

  -- Also exercise Stage-2 L2 SPSC ring wrapper (`0x08000` / `0x18000`)
  let stage2L2 := mkStage2L2Transport shm l2RxRingOff l2TxRingOff cfgRef (pure ())
  let txPush ← stage2L2.sendTx icmpReq
  let txHead ← shm.rd32 l2TxRingOff

  assertCheck "NetStack + DhcpClient (ARP/DNS/TCP/HTTP/ICMP/DHCP/L2Ring)" (dhcpOk && arpOk && dnsOk && httpOk && icmpOk && txPush && txHead == 1)

private def testTls13AndProxyAndBeeper (shm : MemBus) (sys : GuestSys) : IO Bool := do
  let priv ← mkInMemoryBus (72 * 1024)
  let ctx : TlsCtx := { mem := priv }
  let pin := ByteArray.mk (Array.replicate 32 0xA5)
  let chOpt ← tlsBuildClientHelloWithDrbg ctx sys "hub.example.org" pin
  let chOk := match chOpt with
    | some ch => ch.size >= 100 && ch.get! 0 == 0x16 && ch.get! 1 == 0x03 && ch.get! 2 == 0x01
    | none => false

  -- CertificateVerify P-256 & Ed25519 + tamper rejection
  let _ ← tlsInit ctx 0
  shaInit ctx oThCtx
  for i in [:testEdSpkiHdr.size] do aWrite8 ctx (oHsRxBuf + i.toUInt64) (testEdSpkiHdr.get! i).toUInt64
  for i in [:testEdCvPk.size] do aWrite8 ctx (oHsRxBuf + testEdSpkiHdr.size.toUInt64 + i.toUInt64) (testEdCvPk.get! i).toUInt64
  parseLeafSpkiKey ctx oHsRxBuf 44
  let hsCvOff := oHsRxBuf + 256
  aWriteU16BE ctx (hsCvOff + 4) sigAlgEd25519
  aWriteU16BE ctx (hsCvOff + 6) 64
  for i in [:64] do aWrite8 ctx (hsCvOff + 8 + i.toUInt64) (testEdCvSig.get! i).toUInt64
  let edOk := (← handleCertificateVerify ctx hsCvOff 68) == errNone
  aWrite8 ctx (hsCvOff + 8 + 62) ((testEdCvSig.get! 62).toUInt64 ^^^ 1)
  let edTamper := (← handleCertificateVerify ctx hsCvOff 68) == errBadCert

  for i in [:testP256SpkiHdr.size] do aWrite8 ctx (oHsRxBuf + i.toUInt64) (testP256SpkiHdr.get! i).toUInt64
  for i in [:32] do
    aWrite8 ctx (oHsRxBuf + 27 + i.toUInt64) (testP256CvQx.get! i).toUInt64
    aWrite8 ctx (oHsRxBuf + 59 + i.toUInt64) (testP256CvQy.get! i).toUInt64
  parseLeafSpkiKey ctx oHsRxBuf 91
  aWriteU16BE ctx (hsCvOff + 4) sigAlgEcdsaP256Sha256
  aWriteU16BE ctx (hsCvOff + 6) 70
  for i in [:70] do aWrite8 ctx (hsCvOff + 8 + i.toUInt64) (testP256CvSig.get! i).toUInt64
  let p256Ok := (← handleCertificateVerify ctx hsCvOff 74) == errNone
  aWrite8 ctx (hsCvOff + 14) ((testP256CvSig.get! 6).toUInt64 ^^^ 1)
  let p256Tamper := (← handleCertificateVerify ctx hsCvOff 74) == errBadCert

  -- ChaCha20-Poly1305 encrypt/decrypt round-trip inside TlsCtx arena
  for i in [:32] do aWrite8 ctx (oCKey + i.toUInt64) (0x10 + i.toUInt64); aWrite8 ctx (oSKey + i.toUInt64) (0x10 + i.toUInt64)
  for i in [:12] do aWrite8 ctx (oCIv + i.toUInt64) (0x20 + i.toUInt64); aWrite8 ctx (oSIv + i.toUInt64) (0x20 + i.toUInt64)
  aWrite32 ctx oCSeqLo 0; aWrite32 ctx oCSeqHi 0; aWrite32 ctx oSSeqLo 0; aWrite32 ctx oSSeqHi 0
  let msg := "Secret TLS13 AppData".toUTF8
  for i in [:msg.size] do aWrite8 ctx (oTxRecBuf + 5 + i.toUInt64) (msg.get! i).toUInt64
  let encLen ← encryptRecord ctx ctAppData msg.size.toUInt64
  for i in [:encLen.toNat] do aWrite8 ctx (oRecBuf + i.toUInt64) (← aRead8 ctx (oTxRecBuf + i.toUInt64))
  let decRes ← decryptRecord ctx (encLen - 5)
  let decOk := (decRes >>> 63) == 1 && ((decRes >>> 32) &&& 0xFF) == ctAppData && (decRes &&& 0xFFFF) == msg.size.toUInt64
  let _ ← tlsWipe ctx

  -- TlsProxy Stage-2 SPSC rings + HVC_VAULT_UNSEAL + HVC_VAULT_SIGN + origin pinning
  initProxyRing shm proxyReqRingOff proxyReqMagic
  initProxyRing shm proxyRespRingOff proxyRespMagic
  let pols : List OriginPolicy := [{
    appId := "dev.silo.beeper", scheme := "https", host := "hub.example.org", port := 443,
    spkiPinSha256 := pin, injectBearer := true, injectCfAccess := true, mtlsKeyId := some "mtls-p256"
  }]
  let transport : HttpTransportFn := fun req => do
    let hasB := req.headers.any (fun (k, v) => k == "Authorization" && v == "Bearer unsealed-beeper-secret")
    let hasCf1 := req.headers.any (fun (k, v) => k == "CF-Access-Client-Id" && v == "cf-id-123")
    let hasCf2 := req.headers.any (fun (k, v) => k == "CF-Access-Client-Secret" && v == "cf-sec-456")
    let hasSig := req.headers.any (fun (k, _) => k == "X-Silo-Transcript-Sig")
    let noSpoof := !req.headers.any (fun (k, v) => k == "Authorization" && v == "Bearer attacker")
    if hasB && hasCf1 && hasCf2 && hasSig && noSpoof then
      return some { status := 200, headers := [], body := "{\"items\":[]}".toUTF8 }
    return none
  let statsRef ← IO.mkRef ({} : ProxyStats)
  let _ ← proxyRingPush shm proxyReqRingOff {
    reqId := 1, flags := proxyFlagTls ||| proxyFlagInjectBearer ||| proxyFlagInjectCfAcc ||| proxyFlagMtlsSign,
    methodOrStatus := httpMethodGet, appId := "dev.silo.beeper",
    url := "https://hub.example.org:443/v1/chats",
    hdrsRaw := "Authorization: Bearer attacker\nCF-Access-Client-Id: spoof\nX-Custom: ok"
  }
  let _ ← proxyRingPush shm proxyReqRingOff {
    reqId := 2, flags := proxyFlagTls, methodOrStatus := httpMethodGet,
    appId := "dev.silo.beeper", url := "https://unpinned.example.net:443/"
  }
  let _ ← proxyRingPush shm proxyReqRingOff {
    reqId := 3, flags := proxyFlagTls, methodOrStatus := httpMethodGet,
    appId := "dev.silo.beeper", url := "https://hub.example.org:443/bad\r\n"
  }
  for _ in [:3] do let _ ← stepProxyRingOnce shm ctx sys pols transport statsRef
  let p1 ← proxyRingPop shm proxyRespRingOff
  let p2 ← proxyRingPop shm proxyRespRingOff
  let p3 ← proxyRingPop shm proxyRespRingOff
  let stats ← statsRef.get
  let proxyOk := match p1, p2, p3 with
    | some a, some b, some c =>
      a.reqId == 1 && a.methodOrStatus == 200 &&
      b.reqId == 2 && b.methodOrStatus == 403 && b.errCode == errCodeOriginDenied &&
      c.reqId == 3 && c.methodOrStatus == 403 && c.errCode == errCodeBadUrl &&
      stats.allowedReqs == 1 && stats.deniedReqs == 2 && stats.vaultUnseals == 3 && stats.vaultSigns == 1
    | _, _, _ => false

  -- BeeperClient JSON + UTF-8 surrogate pair + SBPN push parse
  let chatsJson := ("{\"items\":[{\"id\":\"!r1:beeper.com\",\"title\":\"Caf\\u00e9\",\"network\":\"iMessage\",\"unreadCount\":3,\"participants\":{\"items\":[{\"id\":\"!bad\",\"title\":\"Bad\"}]},\"preview\":{\"text\":\"Hi \\ud83d\\ude00\"}}]}").toUTF8
  let chats := parseChatsJson chatsJson
  let msgsJson := ("{\"items\":[{\"senderName\":\"Alice\",\"text\":\"Newest\",\"isSender\":false},{\"senderName\":\"Me\",\"text\":\"Older\",\"isSender\":true}]}").toUTF8
  let msgs := parseMessagesJson msgsJson
  let wanEv := parseWanPushEventJson ("{\"changed\":true,\"seq\":77,\"unread\":4,\"title\":\"Bob\",\"preview\":\"Ping\"}").toUTF8
  let beeperOk :=
    chats.length == 1 &&
    (match chats.head? with | some c => c.title == "Café".toUTF8 && c.preview == "Hi 😀".toUTF8 && c.unread == 3 | none => false) &&
    msgs.length == 2 &&
    (match msgs.head? with | some m => m.text == "Older".toUTF8 && m.isSender | none => false) &&
    wanEv == some { changed := true, seq := 77, unread := 4, title := "Bob", preview := "Ping" } &&
    urlEncodeByteArray "!eT:a".toUTF8 == "%21eT%3Aa".toUTF8 &&
    buildBeeperSendMessageBody "hi \"x\"".toUTF8 == "{\"text\":\"hi \\\"x\\\"\"}".toUTF8

  IO.println s!"  [TLS/PROXY/BEEPER] ch={chOk} ed={edOk} edT={edTamper} p256={p256Ok} p256T={p256Tamper} dec={decOk} proxy={proxyOk} beeper={beeperOk}"
  assertCheck "Tls13Client + TlsProxy (VaultUnseal/Sign) + BeeperClient" (chOk && edOk && edTamper && p256Ok && p256Tamper && decOk && proxyOk && beeperOk)

private def testVoiceGuest (shm : MemBus) (sys : GuestSys) (clockRef : IO.Ref UInt64) : IO Bool := do
  -- 1. RFC 1321 MD5 + RFC 2617 Digest KATs
  let md5Ok :=
    md5Hex "".toUTF8 == "d41d8cd98f00b204e9800998ecf8427e" &&
    md5Hex "abc".toUTF8 == "900150983cd24fb0d6963f7d28e17f72" &&
    buildDigestResponse "Mufasa" "testrealm@host.com" "Circle Of Life" "GET" "/dir/index.html" "dcd98b7102dd2f0e8b11d0f600bfb0c093" == "670fd8c2df070c60b045671b8b24ff02"

  -- 2. Jitter buffer out-of-order + loss recovery + adaptation (2 -> 4 frames)
  let f1 := ByteArray.mk #[1, 1]; let f2 := ByteArray.mk #[2, 2]; let f3 := ByteArray.mk #[3, 3]; let f4 := ByteArray.mk #[4, 4]
  let jb0 : RtpJitterState := {}
  let jb1 := jitterPushPure jb0 100 1 f1
  let (pop0, jb1b) := jitterPopPure jb1 -- < 2 frames -> none
  let jb2 := jitterPushPure jb1b 102 1 f3 -- out of order
  let jb3 := jitterPushPure jb2 101 1 f2 -- primed
  let (p100, jb4) := jitterPopPure jb3
  let (p101, jb5) := jitterPopPure jb4
  let (p102, jb6) := jitterPopPure jb5
  -- Trigger underrun (seq 103 missing) -> targetDepth adapts 2 -> 3
  let jb7 := jitterPushPure jb6 104 1 f4
  let (pMiss, jb8) := jitterPopPure jb7
  let jbOk := pop0.isNone && jb3.primed &&
    (match p100, p101, p102 with | some a, some b, some c => a.seq == 100 && b.seq == 101 && c.seq == 102 | _, _, _ => false) &&
    pMiss.isNone && jb8.underruns == 1 && jb8.targetDepth == 3

  -- 3. Stage-2 AudioRing (16 x 320 B) full capacity + overflow + VoicePump end-to-end
  initAudioRing shm audioUlRingOff
  initAudioRing shm audioDlRingOff
  initSockRing shm sockTxRingOff sockTxMagic
  initSockRing shm sockRxRingOff sockRxMagic
  let mut synthPcm := ByteArray.emptyWithCapacity 320
  for i in [:160] do
    let s16 := synthPcmSamplePure ((i * 3604).toUInt64) 3604
    synthPcm := synthPcm.push (s16 &&& 0xFF).toUInt8
    synthPcm := synthPcm.push ((s16 >>> 8) &&& 0xFF).toUInt8
  let mut all16Ok := true
  for _ in [:16] do
    if !(← audioRingPush shm audioUlRingOff synthPcm) then all16Ok := false
  let overflowBlocked := !(← audioRingPush shm audioUlRingOff synthPcm)
  let mut drained := 0
  for _ in [:16] do
    if (← audioRingPop shm audioUlRingOff).isSome then drained := drained + 1
  let ringOk := all16Ok && overflowBlocked && drained == 16 && (← audioRingPop shm audioUlRingOff).isNone

  -- 4. VoicePump full SIP REGISTER (401 auth) + INVITE + active 20ms AudioRing pump
  let stRef ← IO.mkRef ({ cfg := { sipDomain := "sip.example.org", sipUser := "alice", sipPass := "pw123" } } : VoiceState)
  let _ ← startRegister shm sys stRef
  let _ ← sockRingPop shm sockTxRingOff
  let chal := "SIP/2.0 401 Unauthorized\r\nWWW-Authenticate: Digest realm=\"sip.example.org\", nonce=\"n1\"\r\nContent-Length: 0\r\n\r\n".toUTF8
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5060, dstPort := 5060, payload := chal }
  stepPumpOnce shm sys stRef
  let regAuth ← sockRingPop shm sockTxRingOff
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5060, dstPort := 5060, payload := "SIP/2.0 200 OK\r\nContent-Length: 0\r\n\r\n".toUTF8 }
  stepPumpOnce shm sys stRef
  let _ ← startOutgoingCall shm sys stRef "15551234567"
  let _ ← sockRingPop shm sockTxRingOff
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5060, dstPort := 5060, payload := "SIP/2.0 200 OK\r\nContent-Type: application/sdp\r\nContent-Length: 32\r\n\r\nv=0\r\nm=audio 5064 RTP/AVP 0\r\n".toUTF8 }
  stepPumpOnce shm sys stRef
  let _ ← sockRingPop shm sockTxRingOff -- ACK
  let _ ← sockRingPop shm sockTxRingOff -- initial t0 silence RTP tick on transition to active
  let rtp0 := buildRtpPcmuFromPcm320 0 0 0x12345678 synthPcm
  let rtpA := buildRtpPcmuFromPcm320 1 160 0x12345678 synthPcm
  let rtpB := buildRtpPcmuFromPcm320 2 320 0x12345678 synthPcm
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5064, dstPort := 5062, payload := rtp0 }
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5064, dstPort := 5062, payload := rtpB }
  let _ ← sockRingPush shm sockRxRingOff { srcPort := 5064, dstPort := 5062, payload := rtpA }
  let _ ← audioRingPush shm audioUlRingOff synthPcm
  -- Advance clock by 25ms to cross the 20ms RTP TX/DL anchor
  clockRef.modify (· + 25)
  stepPumpOnce shm sys stRef
  let dlOut ← audioRingPop shm audioDlRingOff
  let txRtp ← sockRingPop shm sockTxRingOff
  let stEnd ← stRef.get
  let pumpOk :=
    (match regAuth with | some m => (String.fromUTF8? m.payload |>.getD "").contains "Authorization: Digest " | none => false) &&
    stEnd.regState == .registered && stEnd.callState == .active &&
    (match dlOut with | some b => b.size == 320 | none => false) &&
    (match txRtp with | some m => m.payload.size == 172 && m.dstPort == 5064 | none => false)

  IO.println s!"  [VOICE] md5={md5Ok} jb={jbOk} ring={ringOk} pump={pumpOk}"
  assertCheck "VoiceGuest (MD5/Digest/PCMU/Jitter/AudioRing16x320B/VoicePump)" (md5Ok && jbOk && ringOk && pumpOk)

def main : IO UInt32 := do
  let shm ← mkInMemoryBus sharedRegionSize.toNat
  let clockRef ← IO.mkRef (1000 : UInt64)
  let ctrRef ← IO.mkRef (1 : UInt8)
  let sys := mkTestGuestSys clockRef ctrRef
  let ok1 ← testNetStackAndDhcp shm sys
  let ok2 ← testTls13AndProxyAndBeeper shm sys
  let ok3 ← testVoiceGuest shm sys clockRef
  if ok1 && ok2 && ok3 then
    IO.println "ALL SILO PHASE 2 HOST TESTS PASSED!"
    return 0
  else
    IO.println "SILO PHASE 2 HOST TESTS FAILED!"
    return 1
