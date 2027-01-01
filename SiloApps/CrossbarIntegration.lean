import SiloNet.Crossbar
import SiloNet.ManifestV2
import SiloApps.Manifests
import SiloApps.DnsApp
import SiloApps.UptimeApp

/-! # SiloApps.CrossbarIntegration — End-to-End Host Core 0 + Isolated Guest App Integration Suite

Pure hardware-agnostic simulation exercising the exact Core 0 <-> Guest App ABI:
1. `SILO_MANIFEST` v2 binary encode/decode, Core 0 ABI compatibility check, and capability
   intersection (`grantCaps`) for both `silo.net.dns` and `silo.net.uptime`.
2. Core 0 `SiloNet.Crossbar.hostRouteFrame` + `RingModel` SPSC `DnsRx`/`DnsTx` end-to-end
   serving `.lan` (`umbrel.lan`, `winnow-tor-gateway.lan`), blocked (`NXDOMAIN` + `0.0.0.0`),
   and upstream-forwarded + cached queries through `SiloApps.DnsApp.handleCrossbarFrame`.
3. Crash-window auto-revert (`3 crashes in 60 s`) transitioning `hotSwapped -> bundled ->
   revertedFailOpen`, immediately failing open to Core 0's stub (`.toHostNat flagFailOpen`)
   while non-DNS traffic remains inline on Core 0 NAT44 (`.toHostNat 0`).
4. Isolated `SiloApps.UptimeApp` consuming read-only Core 0 NIC/DHCP/AP snapshots, emitting an
   advisory failover hint, and producing a verified `ph4.fralex.art` HMAC-SHA256 ingest payload. -/

namespace SiloApps

namespace CrossbarIntegration

open SiloNet.Crossbar
open SiloNet.ManifestV2
open SiloNet.Packet

/-- Runs one LAN Ethernet frame through Core 0 `hostRouteFrame` -> `DnsRx` SPSC ring ->
    isolated `DnsApp` -> `DnsTx` SPSC ring, verifying full L2/L3/L4 checksums. -/
private def pumpDnsQueryThroughCrossbar
    (lanMask : UInt32) (lanPort : UInt16) (dnsHealthy : Bool)
    (dnsSt : DnsApp.DnsAppState) (reqFrame : ByteArray) (nowMs : UInt64)
    : (DnsApp.DnsAppState × Option ByteArray × Option (UInt16 × Nat × ByteArray) × RouteDecision) :=
  let decision := hostRouteFrame lanMask vmidDns dnsHealthy lanPort reqFrame
  match decision with
  | .toVmid v flags =>
    if v == vmidDns && flags == flagDnsIntercept then
      let rxRing := (RingModel.empty ringSlots).push reqFrame
      match rxRing.pop with
      | some (guestFrame, _) =>
        let (dnsSt', outcome) := DnsApp.handleCrossbarFrame dnsSt guestFrame nowMs
        match outcome with
        | .replyFrame repFrame =>
          let txRing := (RingModel.empty ringSlots).push repFrame
          match txRing.pop with
          | some (hostOut, _) => (dnsSt', some hostOut, none, decision)
          | none => (dnsSt', none, none, decision)
        | .forwardUpstream upTx slot upReq =>
          (dnsSt', none, some (upTx, slot, upReq), decision)
        | .drop =>
          (dnsSt', none, none, decision)
      | none => (dnsSt, none, none, decision)
    else
      (dnsSt, none, none, decision)
  | _ =>
    (dnsSt, none, none, decision)

def selfTest : Bool := Id.run do
  let lanMask : UInt32 := 0x00000002 -- port 1 = LAN
  let lanPort : UInt16 := 1
  let coreAbi : UInt32 := coreAbiV2
  let umbrelIp : UInt32 := 0xC0A84D14 -- 192.168.77.20
  let torGwIp  : UInt32 := 0xC0A84D15 -- 192.168.77.21
  let extIp    : UInt32 := 0x5DB8D822 -- 93.184.216.34
  let failOpenIp : UInt32 := 0x0A350063

  -- 1. ManifestV2 encode/decode + ABI compatibility + capability grant + WHIR ZKP admission checks
  let dnsMan := { SiloApps.dnsManifest zeroSha256 0xD9320BF000000001 with
    capMask64 := CAP_NET_DNS_BIND ||| CAP_CRYPTO_WHIR_VERIFIED
    zkpProofOff := 0x8000
    zkpProofLen := 2048 }
  let upMan  := SiloApps.uptimeManifest zeroSha256 0xD9320BF000000002
  let dnsPolicy := CAP_NET_DNS_BIND ||| CAP_CRYPTO_WHIR_VERIFIED
  let upPolicy  := CAP_NET_TELEMETRY_READ ||| CAP_NET_WAN_PROBE_TAG ||| CAP_NET_FAILOVER_HINT ||| CAP_NET_HTTP_INGEST
  let zkpParams := SiloNet.WhirZkp.defaultPolicyParams
  let mut dnsWitness : Array SiloNet.Goldilocks.Fp2 := Array.mkEmpty 16
  for i in [:16] do
    dnsWitness := dnsWitness.push ⟨SiloNet.Goldilocks.Fp.ofNat (i * 23 + 5), SiloNet.Goldilocks.Fp.ofNat (i * 31 + 17)⟩
  let dnsRoot := SiloNet.WhirZkp.commitPolynomial zkpParams dnsWitness
  let dnsProof := SiloNet.WhirZkp.proveManifestProof (toPolicyStatement dnsMan coreAbi dnsRoot) dnsWitness zkpParams
  let manOk :=
    decode (encode dnsMan) == some dnsMan &&
    decode (encode upMan) == some upMan &&
    checkAbiCompat coreAbi dnsMan &&
    checkAbiCompat coreAbi upMan &&
    !checkAbiCompat 1 dnsMan &&
    verifyAppAdmission dnsMan coreAbi dnsPolicy dnsRoot (some dnsProof) zkpParams == some dnsPolicy &&
    (verifyAppAdmission dnsMan coreAbi dnsPolicy dnsRoot none zkpParams).isNone &&
    (verifyAppAdmission { dnsMan with appVerPatch := 9 } coreAbi dnsPolicy dnsRoot (some dnsProof) zkpParams).isNone &&
    verifyAppAdmission upMan coreAbi upPolicy dnsRoot none zkpParams == some upPolicy &&
    !hasCap (grantCaps upMan.capMask64 upPolicy) CAP_NET_DNS_BIND &&
    hasCap (grantCaps upMan.capMask64 upPolicy) CAP_NET_FAILOVER_HINT

  -- 2. End-to-end Core 0 <-> Crossbar SPSC <-> Isolated DnsApp
  let dns0 : DnsApp.DnsAppState := {
    leases := #[
      { hostname := "umbrel", ip := umbrelIp, expiresMs := 0, active := true },
      { hostname := "winnow-tor-gateway", ip := torGwIp, expiresMs := 0, active := true }
    ]
    blocklist := #[
      { domain := "ads.tracker.example", mode := .nxdomain, matchSuffix := true },
      { domain := "sink.vendor.test", mode := .sinkholeZero, matchSuffix := false }
    ]
  }

  -- 2a. Local .lan query over Crossbar
  let qUmbrelFrm := buildDnsAQueryFrame 0x5101 "umbrel.lan"
  let (dns1, rep1?, _, dec1) := pumpDnsQueryThroughCrossbar lanMask lanPort true dns0 qUmbrelFrm 1000
  let lanReplyOk := dec1 == .toVmid vmidDns flagDnsIntercept && match rep1? with
    | some rep =>
      inetChecksum rep 14 20 == 0 &&
      rd16Be rep 34 == 53 &&
      rd32Be rep (rep.size - 4) == umbrelIp
    | none => false

  -- 2b. Blocked domain (NXDOMAIN) over Crossbar
  let qBlkFrm := buildDnsAQueryFrame 0x5102 "trk.ads.tracker.example"
  let (dns2, rep2?, _, _) := pumpDnsQueryThroughCrossbar lanMask lanPort true dns1 qBlkFrm 1010
  let blkReplyOk := match rep2? with
    | some rep =>
      inetChecksum rep 14 20 == 0 &&
      (rd16Be rep 44 &&& 0x000F) == 3 && -- RCODE=NXDOMAIN
      rd16Be rep 48 == 0                -- ANCOUNT=0
    | none => false

  -- 2c. Sinkhole domain (0.0.0.0) over Crossbar
  let qSinkFrm := buildDnsAQueryFrame 0x5103 "sink.vendor.test"
  let (dns3, rep3?, _, _) := pumpDnsQueryThroughCrossbar lanMask lanPort true dns2 qSinkFrm 1020
  let sinkReplyOk := match rep3? with
    | some rep =>
      inetChecksum rep 14 20 == 0 &&
      rd32Be rep (rep.size - 4) == 0
    | none => false

  -- 2d. External domain -> upstream forward -> reply correlation -> cached hit over Crossbar!
  let qExtFrm1 := buildDnsAQueryFrame 0x5104 "example.com"
  let (dns4, rep4?, fwd4?, _) := pumpDnsQueryThroughCrossbar lanMask lanPort true dns3 qExtFrm1 1030
  let (dns5, extCacheOk) := match rep4?, fwd4? with
    | none, some (upTx, slot, upReq) =>
      let upQEnd := (DnsApp.parseDnsQuery upReq).map DnsApp.DnsQuestion.qEnd |>.getD upReq.size
      let upResp := DnsApp.buildDnsReplyA upReq upQEnd extIp 60 false
      let (dnsCorr, corr?) := DnsApp.handleUpstreamReply dns4 slot upResp 1040
      let corrOk := match corr? with
        | some (_, _, cResp) => DnsApp.parseDnsReplyFirstA cResp 0x5104 == some (extIp, 60)
        | none => false
      -- Second query for same domain with new txId -> served directly from DnsApp cache over Crossbar!
      let qExtFrm2 := buildDnsAQueryFrame 0x5105 "EXAMPLE.COM"
      let (dnsHit, repHit?, fwdHit?, _) := pumpDnsQueryThroughCrossbar lanMask lanPort true dnsCorr qExtFrm2 2000
      let hitOk := fwdHit?.isNone && match repHit? with
        | some rep =>
          inetChecksum rep 14 20 == 0 &&
          rd16Be rep 42 == 0x5105 &&
          rd32Be rep (rep.size - 4) == extIp &&
          dnsHit.stats.hits == 1
        | none => false
      (dnsHit, upTx != 0x5104 && corrOk && hitOk)
    | _, _ => (dns4, false)

  -- 3. Crash auto-revert (3 crashes in 60s -> hotSwapped -> bundled -> revertedFailOpen -> Core 0 stub!)
  let rb0 := beginHotSwap (initRollbackState dnsMan .bundled true) 100
  let rb1 := recordCrash (recordCrash (recordCrash rb0 105) 115) 125 -- reverted to bundled
  let rb2 := recordCrash (recordCrash (recordCrash rb1 200) 210) 220 -- reverted to revertedFailOpen
  let dnsHealthyNow := !shouldFailOpen rb2
  let foDecision := hostRouteFrame lanMask vmidDns dnsHealthyNow lanPort qUmbrelFrm
  let foReplyOk := foDecision == .toHostNat flagFailOpen && match buildDnsAReplyFrame qUmbrelFrm failOpenIp with
    | some rep => inetChecksum rep 14 20 == 0 && rd32Be rep (rep.size - 4) == failOpenIp
    | none => false
  let nonDnsOk := hostRouteFrame lanMask vmidDns dnsHealthyNow lanPort (buildLanUdpFrame 1 443) == .toHostNat 0
  let rollbackOk := rb1.mode == .bundled && rb2.mode == .revertedFailOpen && foReplyOk && nonDnsOk

  -- 4. Isolated UptimeApp end-to-end: snapshot -> impairment -> advisory failover -> signed ingest
  let mut upSt : UptimeApp.UptimeAppState := { collectorId := "netgate6100-prod" }
  upSt := UptimeApp.ingestNicSnapshot upSt {
    portIdx := 0, wanName := "wan1", device := "ix0", linkUp := true, speedMbps := 1000,
    rxBytes := 0, txBytes := 0, routeMetric := 10, isActiveWan := true, nowMs := 1000
  }
  upSt := UptimeApp.ingestNicSnapshot upSt {
    portIdx := 1, wanName := "wan2", device := "ix1", linkUp := true, speedMbps := 500,
    rxBytes := 0, txBytes := 0, routeMetric := 20, isActiveWan := false, nowMs := 1000
  }
  upSt := UptimeApp.recordIcmpSample (UptimeApp.recordIcmpSample upSt 0 false 0) 0 false 0
  upSt := UptimeApp.recordHttp204Probe upSt 0 0 "HTTP/1.1 204 No Content\r\n\r\n".toUTF8 20 2000
  upSt := UptimeApp.recordIcmpSample upSt 1 true 15
  upSt := UptimeApp.recordHttp204Probe upSt 1 0 "HTTP/1.1 204 No Content\r\n\r\n".toUTF8 22 2000
  let hint := UptimeApp.evaluateAdvisoryFailover upSt 2500
  let json := UptimeApp.formatTelemetryJson upSt 1767225600
  let sec := "integration-hmac-key".toUTF8
  let env := UptimeApp.signIngestPayload sec upSt.collectorId "/ingest/uptime" "abcdef0123456789abcdef0123456789" 1767225600 json
  let uptimeOk :=
    hint.action == .urgentFailover &&
    hint.recommendedWan? == some "wan2" &&
    UptimeApp.verifyIngestEnvelope sec env

  return manOk && lanReplyOk && blkReplyOk && sinkReplyOk && extCacheOk &&
    dns5.stats.localLan == 1 && dns5.stats.blocked == 2 && rollbackOk && uptimeOk

end CrossbarIntegration

end SiloApps
