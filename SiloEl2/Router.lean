import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.MtkEth
import SiloEl2.MtkPpe

/-! # SiloEl2.Router — Dual-ISP 8Gbps Router Engine, 3-Layer WAN Deactivation Monitor, NAT44, DHCPv4 & DNS

Implements the Pure-Lean router control & slow data plane for Banana Pi BPI-R4:
- **Independent Dual-ISP WANs (`WAN0` / `GDMA2` and `WAN1` / `GDMA3`)**: separate provider ID,
  optional `802.1Q` WAN VLAN tag, DHCPv4 lease state, public IP, gateway IP/MAC, DNS, MTU & TCP MSS clamping.
- **Strict Per-Flow / Sticky SNAT Affinity**: `flow5Tuple` (16 Gbps aggregate) or `srcDstSticky`
  (multi-connection TLS/SIP/banking affinity), never splitting one flow across two ISP IPs.
- **3-Layer WAN Deactivation Detection**:
  1. `L1_LOS` (`< 5 ms`): instant USXGMII/SFP+ carrier drop
  2. `L2_ARP` (`~1.5 s`): gateway ARP miss streak on RX stall (`3` misses)
  3. `L3_PROBE` (`~1.5–3.0 s`): source-routed dual-target probes (`1.1.1.1` & `8.8.8.8`),
     tripping only when *both* targets fail `K = 3` times; plus `DHCP_LOST` on lease expiry/NAK.
  - Anti-flap recovery requires L1 + `M = 5` consecutive clean L3 probes before re-entering ECMP.
- **Instant Failover**: invalidates dead-ISP PPE0/1/2 FOE entries (`MtkPpe.invalidateByPsePort`)
  and emits local **TCP RST** to LAN/WLAN clients whose flows were SNAT'd to the dead provider's IP.
- **Single Flat LAN (`192.168.77.0/24`)**: distributed Anycast Gateway `192.168.77.1`
  (`02:53:49:4C:4F:01`), disjoint-slice DHCPv4 server, local DNS `silo.lan`, and stateful firewall. -/

namespace SiloEl2

namespace Router

/-! ## 1. Core Router & Dual-ISP Types -/

def anycastGwIp   : UInt32 := 0xC0A84D01 -- 192.168.77.1
def lanSubnetMask : UInt32 := 0xFFFFFF00 -- /24
def anycastMac    : ByteArray := ByteArray.mk #[0x02, 0x53, 0x49, 0x4C, 0x4F, 0x01]

def failThresholdK    : UInt8 := 3 -- 3 consecutive dual-target misses -> DOWN(L3_PROBE)
def arpFailThreshold  : UInt8 := 3 -- 3 consecutive gateway ARP misses -> DOWN(L2_ARP)
def recoverThresholdM : UInt8 := 5 -- 5 consecutive clean probes -> UP(RECOVERED)

inductive WanHealth where
  | up
  | downL1Los
  | downL2Arp
  | downL3Probe
  | downDhcpLost
  deriving BEq, Repr, Inhabited

def WanHealth.label : WanHealth → String
  | .up           => "UP"
  | .downL1Los    => "DOWN(L1_LOS)"
  | .downL2Arp    => "DOWN(L2_ARP)"
  | .downL3Probe  => "DOWN(L3_PROBE)"
  | .downDhcpLost => "DOWN(DHCP_LOST)"

inductive WanAffinityMode where
  | flow5Tuple   -- Max 16 Gbps aggregate across parallel flows
  | srcDstSticky -- Same (LAN client, dest IP) always uses same ISP
  deriving BEq, Repr, Inhabited

structure WanState where
  wanId           : UInt8   -- 0 = WAN0 (GDMA2), 1 = WAN1 (GDMA3)
  psePort         : UInt8   -- MtkEth.psePortGdma2 / psePortGdma3
  providerTag     : String  := "isp"
  vlanId          : UInt16  := 0
  mtu             : UInt16  := 1500
  speedMbps       : UInt32  := 8000
  publicIp        : UInt32  := 0
  gwIp            : UInt32  := 0
  gwMacHi         : UInt32  := 0
  gwMacLo         : UInt16  := 0
  dnsIp           : UInt32  := 0x01010101
  probeTargetA    : UInt32  := 0x01010101 -- 1.1.1.1
  probeTargetB    : UInt32  := 0x08080808 -- 8.8.8.8
  carrierUp       : Bool    := false
  arpMissStreak   : UInt8   := 0
  probeFailStreak : UInt8   := 0
  probeOkStreak   : UInt8   := 0
  dhcpExpiryMs    : UInt64  := 0
  health          : WanHealth := .downL1Los
  lastReason      : String  := "INIT"
  deriving Repr, Inhabited

/-- Active NAT44 / SNAT flow record (tracks which ISP public IP owns this flow). -/
structure NatFlow where
  wanId     : UInt8
  psePort   : UInt8
  isUdp     : Bool
  lanIp     : UInt32
  lanMac    : ByteArray
  lanPort   : UInt16
  dstIp     : UInt32
  dstPort   : UInt16
  wanIp     : UInt32
  wanPort   : UInt16
  tcpSeq    : UInt32 := 0
  tcpAck    : UInt32 := 0
  offloaded : Bool   := false
  deriving Inhabited

structure DhcpLease where
  mac       : ByteArray
  ip        : UInt32
  expiryMs  : UInt64
  deriving Inhabited

structure RouterState where
  nodeId       : UInt8 := 1
  wan0         : WanState := {
    wanId := 0, psePort := MtkEth.psePortGdma2, providerTag := "isp-a",
    publicIp := 0xC6336402, gwIp := 0xC6336401, dnsIp := 0x01010101,
    carrierUp := true, health := .up, lastReason := "UP" }
  wan1         : WanState := {
    wanId := 1, psePort := MtkEth.psePortGdma3, providerTag := "isp-b",
    publicIp := 0xCB007102, gwIp := 0xCB007101, dnsIp := 0x08080808,
    carrierUp := true, health := .up, lastReason := "UP" }
  affinity     : WanAffinityMode := .flow5Tuple
  fastRstOnFail : Bool := true
  flows        : Array NatFlow := #[]
  leases       : Array DhcpLease := #[]
  nextNatPort  : UInt16 := 40000
  rstsSent     : UInt64 := 0
  failovers    : UInt64 := 0
  ppeFlushes   : UInt64 := 0
  wifiClients  : UInt32 := 0
  deriving Inhabited

initialize routerStateRef : IO.Ref RouterState ← IO.mkRef {}

def getState : BaseIO RouterState := routerStateRef.get

/-! ## 2. Dual-ISP Selection & Stateful Firewall -/

/-- Selects the active WAN (`some 0` or `some 1`) honoring health and affinity mode. -/
def selectWan (st : RouterState) (lanIp dstIp : UInt32) (lanPort dstPort : UInt16)
    (isUdp : Bool) : Option UInt8 :=
  let up0 := st.wan0.health == .up && st.wan0.publicIp != 0
  let up1 := st.wan1.health == .up && st.wan1.publicIp != 0
  if up0 && up1 then
    let h :=
      match st.affinity with
      | .flow5Tuple =>
        MtkPpe.foeHash lanIp dstIp lanPort dstPort isUdp
      | .srcDstSticky =>
        let x := lanIp ^^^ (dstIp * 2654435761)
        (x ^^^ (x >>> 16))
    some (if (h &&& 1) == 0 then 0 else 1)
  else if up0 then some 0
  else if up1 then some 1
  else none

/-- Stateful firewall: management ports `5111` (SDV1) and `5112` (SILOFB01 TCP) are strictly LAN/WLAN-only. -/
def isMgmtPortAllowed (fromWan : Bool) (dstPort : UInt16) : Bool :=
  if fromWan && (dstPort == 5111 || dstPort == 5112) then false
  else true

/-- Computes TCP MSS clamp for a WAN's MTU (e.g. 1460 for 1500B Ethernet, 1452 for 1492B PPPoE). -/
@[inline] def tcpMssForWan (w : WanState) : UInt16 :=
  if w.mtu > 40 then w.mtu - 40 else 1460

/-! ## 3. Local TCP RST Builder for Fast Dead-ISP Failover (`< 200 ms` Client Reconnect) -/

private def putBe16 (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v >>> 8).toUInt8 |>.push (v &&& 0xFF).toUInt8

private def putBe32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v >>> 24).toUInt8 |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8 |>.push (v &&& 0xFF).toUInt8

/-- RFC 1071 one's-complement checksum over `[off, off + len)`. -/
def ipChecksum (buf : ByteArray) (off len : Nat) : UInt16 := Id.run do
  let mut sum : UInt32 := 0
  let mut i := 0
  while i + 1 < len do
    let hi := (buf.get! (off + i)).toUInt32
    let lo := (buf.get! (off + i + 1)).toUInt32
    sum := sum + ((hi <<< 8) ||| lo)
    i := i + 2
  if i < len then
    sum := sum + ((buf.get! (off + i)).toUInt32 <<< 8)
  while (sum >>> 16) != 0 do
    sum := (sum &&& (0xFFFF : UInt32)) + (sum >>> 16)
  return ((~~~sum) &&& (0xFFFF : UInt32)).toUInt16

/-- Synthesizes an Ethernet + IPv4 + TCP RST frame spoofed from `(flow.dstIp, flow.dstPort)`
    back to `(flow.lanIp, flow.lanPort)` so LAN/WLAN clients immediately tear down dead-ISP
    TCP sockets and reconnect over the healthy ISP. -/
def buildLocalTcpRst (flow : NatFlow) : ByteArray := Id.run do
  let dstMac := if flow.lanMac.size == 6 then flow.lanMac else ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
  -- 14-byte Ethernet header
  let mut eth := dstMac ++ anycastMac
  eth := putBe16 eth 0x0800
  -- 20-byte IPv4 header (len = 40, proto = 6 TCP)
  let mut ip := ByteArray.mk #[0x45, 0x00, 0x00, 0x28, 0x00, 0x00, 0x40, 0x00, 64, 6, 0, 0]
  ip := putBe32 ip flow.dstIp
  ip := putBe32 ip flow.lanIp
  let ipCsum := ipChecksum ip 0 20
  ip := (ip.set! 10 (ipCsum >>> 8).toUInt8).set! 11 (ipCsum &&& 0xFF).toUInt8
  -- 20-byte TCP header (flags = RST|ACK = 0x14)
  let mut tcp := ByteArray.emptyWithCapacity 20
  tcp := putBe16 tcp flow.dstPort
  tcp := putBe16 tcp flow.lanPort
  tcp := putBe32 tcp flow.tcpAck
  tcp := putBe32 tcp flow.tcpSeq
  tcp := tcp ++ ByteArray.mk #[0x50, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  -- Pseudo-header + TCP checksum
  let mut pseudo := ByteArray.emptyWithCapacity 32
  pseudo := putBe32 pseudo flow.dstIp
  pseudo := putBe32 pseudo flow.lanIp
  pseudo := pseudo ++ ByteArray.mk #[0, 6, 0, 20] ++ tcp
  let tcpCsum := ipChecksum pseudo 0 32
  tcp := (tcp.set! 16 (tcpCsum >>> 8).toUInt8).set! 17 (tcpCsum &&& 0xFF).toUInt8
  return eth ++ ip ++ tcp

/-! ## 4. 3-Layer WAN Deactivation State Machine & Instant PPE Failover -/

/-- Pure state transition for one WAN given L1 carrier, L2 ARP result, L3 dual-target probe results,
    and DHCP lease validity. Returns `(updatedWan, becameDown, becameUp)`. -/
def stepWanHealthPure (w : WanState) (carrierUp : Bool) (arpOk : Bool)
    (probeAOk probeBOk : Bool) (dhcpValid : Bool) : WanState × Bool × Bool :=
  let wasUp := w.health == .up
  if !carrierUp then
    let w' := { w with
      carrierUp := false, probeOkStreak := 0, health := .downL1Los, lastReason := "L1_LOS" }
    (w', wasUp, false)
  else if !dhcpValid then
    let w' := { w with
      carrierUp := true, probeOkStreak := 0, health := .downDhcpLost, lastReason := "DHCP_LOST" }
    (w', wasUp, false)
  else if !arpOk then
    let misses := w.arpMissStreak + 1
    if misses >= arpFailThreshold then
      let w' := { w with
        carrierUp := true, arpMissStreak := misses, probeOkStreak := 0,
        health := .downL2Arp, lastReason := "L2_ARP" }
      (w', wasUp, false)
    else
      ({ w with carrierUp := true, arpMissStreak := misses }, false, false)
  else
    -- L1, DHCP, and L2 ARP are healthy; evaluate L3 dual-target probes
    let anyProbeOk := probeAOk || probeBOk
    if !anyProbeOk then
      let fails := w.probeFailStreak + 1
      if fails >= failThresholdK then
        let w' := { w with
          carrierUp := true, arpMissStreak := 0, probeFailStreak := fails, probeOkStreak := 0,
          health := .downL3Probe, lastReason := "L3_PROBE" }
        (w', wasUp, false)
      else
        ({ w with carrierUp := true, arpMissStreak := 0, probeFailStreak := fails, probeOkStreak := 0 }, false, false)
    else
      -- At least one independent upstream target replied cleanly
      if wasUp then
        ({ w with carrierUp := true, arpMissStreak := 0, probeFailStreak := 0 }, false, false)
      else
        let okCnt := w.probeOkStreak + 1
        if okCnt >= recoverThresholdM then
          let w' := { w with
            carrierUp := true, arpMissStreak := 0, probeFailStreak := 0, probeOkStreak := okCnt,
            health := .up, lastReason := "RECOVERED" }
          (w', false, true)
        else
          ({ w with carrierUp := true, arpMissStreak := 0, probeFailStreak := 0, probeOkStreak := okCnt }, false, false)

/-- Executes immediate failover when `deadWanId` deactivates:
    1. Invalidates all PPE0/1/2 FOE entries bound to that WAN's `psePort` and flushes PPE caches.
    2. Emits local TCP RST frames back to LAN/WLAN clients for dead-ISP TCP flows.
    3. Removes dead-ISP flows from the active NAT44 table. -/
def onWanDeactivated (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (deadWanId : UInt8) : BaseIO (Nat × Nat) := do
  let st ← routerStateRef.get
  let deadPse := if deadWanId == 0 then st.wan0.psePort else st.wan1.psePort
  let ppeInv ← MtkPpe.invalidateByPsePort isQemuVirt win dma deadPse
  let mut kept : Array NatFlow := #[]
  let mut rsts : Nat := 0
  for f in st.flows do
    if f.wanId == deadWanId then
      if st.fastRstOnFail && !f.isUdp then
        let rstFrame := buildLocalTcpRst f
        let _ ← MtkEth.txFrame isQemuVirt win dma MtkEth.psePortGdma1 rstFrame
        rsts := rsts + 1
    else
      kept := kept.push f
  routerStateRef.set { st with
    flows := kept
    rstsSent := st.rstsSent + rsts.toUInt64
    failovers := st.failovers + 1
    ppeFlushes := st.ppeFlushes + (if ppeInv > 0 then 1 else 0) }
  return (ppeInv, rsts)

/-- Advances health monitoring for `wanId` (`0` or `1`) and triggers immediate failover on deactivation. -/
def stepWanHealth (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (wanId : UInt8) (carrierUp arpOk probeAOk probeBOk dhcpValid : Bool) : BaseIO (Bool × Nat × Nat) := do
  let st ← routerStateRef.get
  let cur := if wanId == 0 then st.wan0 else st.wan1
  let (next, becameDown, _) := stepWanHealthPure cur carrierUp arpOk probeAOk probeBOk dhcpValid
  let st' := if wanId == 0 then { st with wan0 := next } else { st with wan1 := next }
  routerStateRef.set st'
  if becameDown then
    let (inv, rsts) ← onWanDeactivated isQemuVirt win dma wanId
    return (true, inv, rsts)
  return (false, 0, 0)

/-! ## 5. Single-LAN Distributed DHCPv4 Server & Local DNS (`silo.lan`) -/

/-- Disjoint lease range per router node inside `192.168.77.0/24` (zero DHCP collisions across mesh nodes). -/
def dhcpPoolStart (nodeId : UInt8) : UInt32 :=
  let baseOff : UInt32 := 100 + ((nodeId.toUInt32 &&& 3) - 1) * 50
  0xC0A84D00 ||| (if baseOff >= 100 && baseOff <= 200 then baseOff else 100)

/-- Allocates or renews a lease inside this node's disjoint `192.168.77.0/24` slice. -/
def dhcpOfferOrAck (mac : ByteArray) (nowMs : UInt64) : BaseIO (Option UInt32) := do
  if mac.size != 6 then return none
  let st ← routerStateRef.get
  for l in st.leases do
    if l.mac == mac then
      return some l.ip
  let base := dhcpPoolStart st.nodeId
  if st.leases.size >= 48 then return none
  let ip := base + st.leases.size.toUInt32
  let lease : DhcpLease := { mac := mac, ip := ip, expiryMs := nowMs + 86400000 }
  routerStateRef.set { st with leases := st.leases.push lease }
  return some ip

/-- Resolves local cluster hostnames (`silo.lan`, `router.lan`, `bpi-r4.lan`) to Anycast GW `192.168.77.1`. -/
def resolveLocalDns (qname : String) : Option UInt32 :=
  if qname == "silo.lan" || qname == "router.lan" || qname == "bpi-r4.lan" || qname == "ai.lan" then
    some anycastGwIp
  else
    none

/-- Opens a NAT44 flow on the selected healthy ISP and promotes it into hardware PPE0/1/2. -/
def openAndOffloadFlow (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (lanIp dstIp : UInt32) (lanMac : ByteArray) (lanPort dstPort : UInt16) (isUdp : Bool) :
    BaseIO (Option NatFlow) := do
  let st ← routerStateRef.get
  let some wanId := selectWan st lanIp dstIp lanPort dstPort isUdp | return none
  let wan := if wanId == 0 then st.wan0 else st.wan1
  let natPort := st.nextNatPort
  let nextPort := if natPort >= 65000 then 40000 else natPort + 1
  let foe : MtkPpe.FoeFlow := {
    pktType   := .ipv4Hnapt
    isUdp     := isUdp
    origSrcIp := lanIp
    origDstIp := dstIp
    origSport := lanPort
    origDport := dstPort
    newSrcIp  := wan.publicIp
    newDstIp  := dstIp
    newSport  := natPort
    newDport  := dstPort
    psePort   := wan.psePort
    vlanId    := wan.vlanId
    dstMacHi  := wan.gwMacHi
    dstMacLo  := wan.gwMacLo
  }
  let bound ← MtkPpe.bindFlow isQemuVirt win dma foe
  let flow : NatFlow := {
    wanId := wanId, psePort := wan.psePort, isUdp := isUdp
    lanIp := lanIp, lanMac := lanMac, lanPort := lanPort
    dstIp := dstIp, dstPort := dstPort
    wanIp := wan.publicIp, wanPort := natPort
    offloaded := bound.isSome
  }
  routerStateRef.set { st with flows := st.flows.push flow, nextNatPort := nextPort }
  return some flow

/-- Redacted one-line telemetry string for DeskPilot & `silo_ctl.py router-status` (zero raw IPs/secrets). -/
def statusLine : BaseIO String := do
  let st ← routerStateRef.get
  let ppeCnt ← MtkPpe.activeBoundCount
  return "ROUTER node=" ++ Nat.repr st.nodeId.toNat ++
    " wan0=" ++ st.wan0.health.label ++
    " wan1=" ++ st.wan1.health.label ++
    " ppe=" ++ Nat.repr ppeCnt ++
    " flows=" ++ Nat.repr st.flows.size ++
    " leases=" ++ Nat.repr st.leases.size ++
    " wifi_sta=" ++ Nat.repr st.wifiClients.toNat ++
    " failovers=" ++ Nat.repr st.failovers.toNat ++
    " rsts=" ++ Nat.repr st.rstsSent.toNat

/-! ## 6. Self-Test: Dual-ISP Failover (L1 Drop + Silent L3 Blackhole + PPE Flush + TCP RST + Anti-Flap) -/

def selfTestRouter (scratchBase : UInt64) : BaseIO Bool := do
  let win := Hal.mintMtkEthWin ()
  let dma := Hal.mintBpiDmaArena ()
  let _ ← MtkEth.initHardware true win dma
  let _ ← MtkPpe.initHardware true win dma
  routerStateRef.set {}

  -- 1. DHCP disjoint pool + local DNS + firewall check
  let macA := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0x00, 0x00, 0x01]
  let some ipA ← dhcpOfferOrAck macA 1000 | return false
  let dhcpOk := ipA == 0xC0A84D64 -- 192.168.77.100
  let dnsOk := resolveLocalDns "silo.lan" == some anycastGwIp && resolveLocalDns "example.com" == none
  let fwOk := !isMgmtPortAllowed true 5111 && !isMgmtPortAllowed true 5112 && isMgmtPortAllowed false 5111

  -- 2. Open two TCP flows (one pinned to WAN0, one to WAN1) and verify hardware PPE offload
  let some f0 ← openAndOffloadFlow true win dma ipA 0x01010101 macA 50000 443 false | return false
  let some f1 ← openAndOffloadFlow true win dma ipA 0x08080808 macA 50001 443 false | return false
  -- Ensure at least one flow lands on WAN0 by opening a few distinct ports if needed
  let mut wan0Flows : Nat := (if f0.wanId == 0 then 1 else 0) + (if f1.wanId == 0 then 1 else 0)
  for p in [:8] do
    if wan0Flows == 0 then
      if let some fx ← openAndOffloadFlow true win dma ipA (0x01010102 + p.toUInt32) macA (50100 + p.toUInt16) 443 false then
        if fx.wanId == 0 then wan0Flows := wan0Flows + 1
  let offloadOk := f0.offloaded && f1.offloaded && wan0Flows > 0

  -- 3. Fault Injection A: Silent L3 blackhole on WAN0 (L1 carrier UP, ARP UP, both probes FAIL × 3)
  let (d1, _, _) ← stepWanHealth true win dma 0 true true false false true
  let (d2, _, _) ← stepWanHealth true win dma 0 true true false false true
  let (d3, inv3, rsts3) ← stepWanHealth true win dma 0 true true false false true
  let stAfterL3 ← getState
  let l3FailOk :=
    !d1 && !d2 && d3 &&
    stAfterL3.wan0.health == .downL3Probe &&
    inv3 >= 1 && rsts3 >= 1 &&
    selectWan stAfterL3 ipA 0x01010101 55555 443 false == some 1 -- instant shift to WAN1!

  -- 4. Anti-flap recovery: 4 clean probes must keep WAN0 DOWN, 5th clean probe brings WAN0 UP
  for _ in [:4] do
    let _ ← stepWanHealth true win dma 0 true true true false true
  let stillDown := (← getState).wan0.health != .up
  let _ ← stepWanHealth true win dma 0 true true true true true
  let recovered := (← getState).wan0.health == .up && (← getState).wan0.lastReason == "RECOVERED"

  -- 5. Fault Injection B: Instant L1 SFP+ carrier loss (`< 5 ms`, single tick)
  let (dL1, _, _) ← stepWanHealth true win dma 1 false true true true true
  let l1FailOk := dL1 && (← getState).wan1.health == .downL1Los

  -- Restore clean healthy state
  routerStateRef.set {}
  let _ ← MtkPpe.invalidateByPsePort true win dma MtkEth.psePortGdma2
  let _ ← MtkPpe.invalidateByPsePort true win dma MtkEth.psePortGdma3

  let ok := dhcpOk && dnsOk && fwOk && offloadOk && l3FailOk && stillDown && recovered && l1FailOk
  Console.puts scratchBase "BPI-R4 Router     : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end Router

end SiloEl2
