import SiloPlatform.Types
import SiloMirage.El1Runtime
import SiloMirage.NetStack

/-! Portable Pure-Lean 4 MirageOS DNS + HTTP Client Unikernel (`SiloPlatform.PlatformEnv`). -/

namespace SiloMirage

namespace DnsHttpClient

open SiloMirage.NetStack

private def ip4U32 (a b c d : UInt8) : UInt32 :=
  (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32

private def runLoopbackSelftest
    (env : @& SiloPlatform.PlatformEnv)
    (loopbackInject : (@& ByteArray) → BaseIO Bool)
    (liveFn peakFn : BaseIO UInt64)
    (myMac : @& ByteArray) (t0 : UInt64) : BaseIO UInt64 := do
  let myIp := ip4U32 10 0 2 15
  let gwIp := ip4U32 10 0 2 2
  let gwMac := ((((ByteArray.emptyWithCapacity 6 |>.push 0x52 |>.push 0x54).push 0x00).push 0x12).push 0x34).push 0x56
  let pubIp := ip4U32 93 184 215 14

  let mut arp := ByteArray.emptyWithCapacity 42
  arp := pushSlice arp myMac 0 6
  arp := pushSlice arp gwMac 0 6
  arp := SiloPlatform.pushBe16 arp 0x0806
  arp := SiloPlatform.pushBe16 arp 1
  arp := SiloPlatform.pushBe16 arp 0x0800
  arp := (arp.push 6).push 4
  arp := SiloPlatform.pushBe16 arp 2
  arp := pushSlice arp gwMac 0 6
  arp := SiloPlatform.pushBe32 arp gwIp
  arp := pushSlice arp myMac 0 6
  arp := SiloPlatform.pushBe32 arp myIp
  let _ ← loopbackInject arp
  match ← env.net.pollRx with
  | none =>
    SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback arp\n"
    return 1
  | some rxArp =>
    let some parsedMac := parseArpReply rxArp gwIp
      | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback arp\n"; return 1
    if !bytesEqSlice parsedMac 0 gwMac 0 6 then
      SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback arp mac\n"
      return 1

  let qPkt := buildDnsQueryA 0x5110 ["example", "com"]
  let mut dnsResp := ByteArray.emptyWithCapacity 64
  dnsResp := SiloPlatform.pushBe16 dnsResp 0x5110
  dnsResp := SiloPlatform.pushBe16 dnsResp 0x8180
  dnsResp := SiloPlatform.pushBe16 dnsResp 1
  dnsResp := SiloPlatform.pushBe16 dnsResp 1
  dnsResp := SiloPlatform.pushBe16 dnsResp 0
  dnsResp := SiloPlatform.pushBe16 dnsResp 0
  dnsResp := pushSlice dnsResp qPkt 12 (qPkt.size - 12)
  dnsResp := SiloPlatform.pushBe16 dnsResp 0xC00C
  dnsResp := SiloPlatform.pushBe16 dnsResp 1
  dnsResp := SiloPlatform.pushBe16 dnsResp 1
  dnsResp := SiloPlatform.pushBe32 dnsResp 60
  dnsResp := SiloPlatform.pushBe16 dnsResp 4
  dnsResp := SiloPlatform.pushBe32 dnsResp pubIp
  let dnsEth := buildIpv4Udp gwMac myMac gwIp myIp 53 53053 dnsResp
  let _ ← loopbackInject dnsEth
  let some rxDns ← env.net.pollRx
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback udp\n"; return 2
  let some (_, _, udpPay) := parseIpv4Udp rxDns myIp 53053
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback udp\n"; return 2
  let some resolved := parseDnsAnswerA udpPay 0x5110
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback dns\n"; return 2

  let httpBody := pushAscii (ByteArray.emptyWithCapacity 32) "HTTP/1.1 200 OK\r\n\r\nHello Mirage"
  let tcpEth := buildIpv4Tcp gwMac myMac pubIp myIp 80 54321 0xCAFE0001 0x51100002 0x18 8192 httpBody
  let _ ← loopbackInject tcpEth
  let some rxTcp ← env.net.pollRx
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback tcp\n"; return 3
  let some seg := parseIpv4Tcp rxTcp pubIp myIp 80 54321
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL loopback tcp\n"; return 3
  let stLine := extractStatusLine seg.payload

  let t1 ← env.clock.nowMs
  let live ← liveFn
  let peak ← peakFn
  let msg := "[MIRAGE/NET] LOOPBACK PASS arp=OK dns=example.com->" ++
    SiloPlatform.fmtIpBe resolved ++ " http=\"" ++ stLine ++
    "\" rx=" ++ Nat.repr seg.payload.size ++ "B dt_ms=" ++ Nat.repr (t1 - t0).toNat ++
    " heap_live=" ++ Nat.repr live.toNat ++ "B heap_peak=" ++ Nat.repr peak.toNat ++ "B\n"
  SiloPlatform.writeStr env.console msg
  return 0

def runDnsHttp
    (env : @& SiloPlatform.PlatformEnv)
    (loopbackInject : (@& ByteArray) → BaseIO Bool)
    (liveFn peakFn : BaseIO UInt64) : BaseIO UInt64 := do
  let t0 ← env.clock.nowMs
  let cfg ← env.net.netConfig
  let myMac := macToBytes cfg.macHi cfg.macLo
  if !cfg.linkUp || cfg.ipBe == 0 then
    return ← runLoopbackSelftest env loopbackInject liveFn peakFn myMac t0

  let cfIp := ip4U32 1 1 1 1
  let nextHopIp := if cfg.gwBe != 0 then cfg.gwBe else if cfg.dnsBe != 0 then cfg.dnsBe else cfIp
  let some gwMac ← arpResolve env myMac cfg.ipBe nextHopIp 900
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL live arp\n"; return 1

  let mut useDns := if cfg.dnsBe != 0 then cfg.dnsBe else cfIp
  let mut dnsMac := gwMac
  if useDns != nextHopIp && cfg.maskBe != 0 && (useDns &&& cfg.maskBe) == (cfg.ipBe &&& cfg.maskBe) then
    match ← arpResolve env myMac cfg.ipBe useDns 600 with
    | some dm => dnsMac := dm
    | none => useDns := cfIp; dnsMac := gwMac

  let some resolvedIp ← dnsResolveA env dnsMac myMac cfg.ipBe useDns ["example", "com"] 1800
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL live dns\n"; return 2

  let some (stLine, rxBytes) ← httpGet80 env gwMac myMac cfg.ipBe resolvedIp "example.com" "/" 2500
    | do SiloPlatform.writeStr env.console "[MIRAGE/NET] FAIL live http\n"; return 3

  let t1 ← env.clock.nowMs
  let live ← liveFn
  let peak ← peakFn
  let msg := "[MIRAGE/NET] LIVE PASS arp=OK dns=example.com->" ++
    SiloPlatform.fmtIpBe resolvedIp ++ " http=\"" ++ stLine ++
    "\" rx=" ++ Nat.repr rxBytes ++ "B dt_ms=" ++ Nat.repr (t1 - t0).toNat ++
    " heap_live=" ++ Nat.repr live.toNat ++ "B heap_peak=" ++ Nat.repr peak.toNat ++ "B\n"
  SiloPlatform.writeStr env.console msg
  return 0

@[export silo_dns_http_main]
def mirageMain : BaseIO UInt64 :=
  runDnsHttp El1Runtime.mkPlatformEnv El1Runtime.loopbackInject El1Runtime.heapLive El1Runtime.heapPeak

end DnsHttpClient

end SiloMirage
