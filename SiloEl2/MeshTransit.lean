import SiloNet.Sdv2Auth
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.MtkEth
import SiloEl2.MtkPpe
import SiloEl2.Router

/-! # SiloEl2.MeshTransit — Single-LAN 20 Gbps Inter-Router Mesh, 802.11r/k/v Roaming & Peer-WAN Transit

Connects multiple BPI-R4 Silo routers over dual 10G SFP+ links (20 Gbps full-duplex):
- **Single flat local network (`192.168.77.0/24` on `VLAN 100`)** with distributed Anycast Gateway
  `192.168.77.1` (`02:53:49:4C:4F:01`) so every device talks natively at L2/L3 across all APs.
- **Seamless Wi-Fi 7 roaming (`802.11r` FT-SAE/FT-PSK + `802.11k` Neighbor Reports + `802.11v` BTM)**:
  exchanges `PMK-R1` keys and BSSID/channel tables over authenticated `SILO-MESH`, and emits L2 FDB
  updates on STA association so active TCP/QUIC flows survive roaming with zero IP change.
- **Zero-double-NAT 20 Gbps peer-WAN transit (`VLAN 4000` + `VLAN 4001`)**:
  Router A binds `MTK_PPE_PKT_TYPE_IPV4_ROUTE` (no NAT) across the 20G trunk; Router B performs
  single `MTK_PPE_PKT_TYPE_IPV4_HNAPT` out its healthy 8 Gbps ISP and returns packets onto `VLAN 100`.
- **Loop-free by construction (`theorem peerTransit_loopFree`)**: split-horizon + `maxTransitHops = 1`
  guarantees a router only transits to a peer's *local* healthy WAN, never chaining peer→peer. -/

namespace SiloEl2

namespace MeshTransit

/-! ## 1. VLANs, Wire Format & Authenticated `SILO-MESH` Heartbeat -/

def vlanLanBridge   : UInt16 := 100  -- Flat 192.168.77.0/24 LAN/WLAN bridge
def vlanTransitLink0 : UInt16 := 4000 -- 10G SFP+ inter-router link 0
def vlanTransitLink1 : UInt16 := 4001 -- 10G SFP+ inter-router link 1
def meshMagic       : UInt32 := 0x48534D53 -- "SMSH" LE (legacy v1 FNV-1a64 — rejected)
def meshMagicV2     : UInt32 := 0x32534D53 -- "SMS2" LE (v2 256-bit keyed BLAKE3)
def meshV2Version   : UInt8  := 2
def meshV2BodyBytes : Nat    := 16
def meshV2FrameBytes : Nat   := 48 -- 16-byte body + 32-byte keyed BLAKE3-256 tag
def meshUdpPort     : UInt16 := 5113
def roamRssiNegThresh : UInt32 := 72 -- Trigger 802.11v BSS Transition when RSSI < -72 dBm (negated dBm > 72)

/-- Summary of one local WAN advertised by a peer BPI-R4 node. -/
structure PeerWanAd where
  wanId      : UInt8
  up         : Bool
  speedMbps  : UInt32
  rttMs      : UInt16
  deriving BEq, Repr, Inhabited

/-- Peer BPI-R4 node tracked over the 20 Gbps inter-router trunk. -/
structure PeerNode where
  nodeId      : UInt8
  link0Up     : Bool := true   -- 10G VLAN 4000
  link1Up     : Bool := true   -- 10G VLAN 4001
  peerMacHi   : UInt32 := 0x0253494C
  peerMacLo   : UInt16 := 0x4F02
  bssid       : ByteArray := ByteArray.mk #[0x02, 0x53, 0x49, 0x4C, 0x4F, 0x12]
  channel6G   : UInt8 := 37
  wans        : Array PeerWanAd := #[]
  lastSeenMs  : UInt64 := 0
  deriving Inhabited

def PeerNode.hasHealthyLocalWan (p : PeerNode) : Bool :=
  (p.link0Up || p.link1Up) && p.wans.any (·.up)

def PeerNode.trunkBandwidthGbps (p : PeerNode) : Nat :=
  (if p.link0Up then 10 else 0) + (if p.link1Up then 10 else 0)

/-- Selected egress decision for a flow: either a local healthy WAN or a 1-hop peer's local WAN. -/
inductive EgressChoice where
  | localWan (wanId : UInt8)
  | peerTransit (peerNodeId : UInt8) (peerWanId : UInt8) (transitVlan : UInt16)
  | noneAvailable
  deriving BEq, Repr, Inhabited

/-- Pure egress selector with split-horizon (`hopCount == 0` required to use `peerTransit`). -/
def selectEgress (hopCount : Nat) (selfNodeId : UInt8) (localWan? : Option UInt8)
    (peers : Array PeerNode) (flowHash : UInt32) : EgressChoice :=
  match localWan? with
  | some wid => .localWan wid
  | none =>
    if hopCount > 0 then
      -- Split-horizon / maxTransitHops = 1: never forward already-transited traffic to another peer
      .noneAvailable
    else
      let eligible := peers.filter fun p => p.nodeId != selfNodeId && p.hasHealthyLocalWan
      if eligible.size == 0 then
        .noneAvailable
      else
        let p := eligible[flowHash.toNat % eligible.size]!
        let wanId :=
          match p.wans.find? (·.up) with
          | some w => w.wanId
          | none => 0
        -- 20 Gbps dual-link ECMP across VLAN 4000 and VLAN 4001 (instant failover to 10G if one drops)
        let tvlan :=
          if p.link0Up && p.link1Up then
            if ((flowHash >>> 1) &&& 1) == 0 then vlanTransitLink0 else vlanTransitLink1
          else if p.link0Up then vlanTransitLink0
          else vlanTransitLink1
        .peerTransit p.nodeId wanId tvlan

/-- Machine-checked loop-freedom invariant: an already-transited packet (`hopCount ≥ 1`)
    is NEVER forwarded to another peer router (`selectEgress` cannot return `.peerTransit`),
    so WAN transit paths have length at most 1 and are strictly acyclic. -/
theorem peerTransit_loopFree (hopCount : Nat) (hHop : hopCount ≥ 1)
    (selfNodeId : UInt8) (localWan? : Option UInt8) (peers : Array PeerNode) (flowHash : UInt32) :
    ∀ pid wid tvlan, selectEgress hopCount selfNodeId localWan? peers flowHash ≠ .peerTransit pid wid tvlan := by
  intro pid wid tvlan
  unfold selectEgress
  cases localWan? with
  | some _ => simp
  | none =>
    have hgt : hopCount > 0 := Nat.lt_of_lt_of_le Nat.zero_lt_one hHop
    simp [hgt]

/-! ## 2. Authenticated `SILO-MESH` Heartbeat Framing (Cluster `devKey`) -/

private def putU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8 |>.push (v >>> 8).toUInt8

private def putU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  b |>.push (v &&& 0xFF).toUInt8 |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8 |>.push (v >>> 24).toUInt8

private def putU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  putU32Le (putU32Le b v.toUInt32) (v >>> 32).toUInt32

private def getU32Le (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 ||| ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) ||| ((b.get! (off + 3)).toUInt32 <<< 24)

private def getU64Le (b : ByteArray) (off : Nat) : UInt64 :=
  (getU32Le b off).toUInt64 ||| ((getU32Le b (off + 4)).toUInt64 <<< 32)

/-- Derive a 32-byte domain-separated BLAKE3 key for `:5113` `SILO-MESH` v2 from cluster `devKey`. -/
def deriveMeshKey32 (devKey : UInt64) : ByteArray :=
  SiloNet.Sdv2Auth.deriveKey32FromU64 "SILO-MESH-V2-KEY" devKey

/-- Keyed 256-bit BLAKE3 authentication tag over a `SILO-MESH` v2 packet body (replaces FNV-1a64). -/
def meshAuthTagV2 (key32 : @& ByteArray) (body : @& ByteArray) : ByteArray :=
  SiloNet.Sdv2Auth.blake3KeyedHash256 key32 body

/-- Encodes a 48-byte authenticated `SILO-MESH` v2 heartbeat / triggered `WAN_DOWN` frame
    with a 256-bit keyed BLAKE3 tag (replacing legacy 24-byte FNV-1a64 framing). -/
def encodeHeartbeatV2Keyed (key32 : @& ByteArray) (nodeId : UInt8) (seq : UInt32)
    (wan0Up wan1Up link0Up link1Up triggered : Bool) (chan6G : UInt8) : ByteArray :=
  let flags : UInt8 :=
    (if wan0Up then 1 else 0) |||
    (if wan1Up then 2 else 0) |||
    (if link0Up then 4 else 0) |||
    (if link1Up then 8 else 0) |||
    (if triggered then 16 else 0)
  let body :=
    putU32Le ByteArray.empty meshMagicV2
      |>.push nodeId
      |>.push flags
      |>.push chan6G
      |>.push meshV2Version
      |> (fun b => putU32Le b seq)
      |> (fun b => putU32Le b 0) -- reserved
  body ++ meshAuthTagV2 key32 body

/-- Verifies 256-bit keyed BLAKE3 tag in constant time and decodes `(nodeId, flags, chan6G, seq)`.
    Strictly rejects legacy v1 FNV-1a64 frames, wrong-version frames, and truncated frames. -/
def decodeHeartbeatV2Keyed (key32 : @& ByteArray) (pkt : @& ByteArray)
    : Option (UInt8 × UInt8 × UInt8 × UInt32) :=
  if key32.size != 32 then none
  else if pkt.size != meshV2FrameBytes then none
  else if getU32Le pkt 0 != meshMagicV2 then none
  else if pkt.get! 7 != meshV2Version then none
  else
    let body := pkt.extract 0 meshV2BodyBytes
    let gotTag := pkt.extract meshV2BodyBytes meshV2FrameBytes
    let expTag := meshAuthTagV2 key32 body
    if !SiloNet.Sdv2Auth.ctEq32 gotTag expTag then none
    else some (pkt.get! 4, pkt.get! 5, pkt.get! 6, getU32Le pkt 8)

/-- Encodes a 48-byte `SILO-MESH` v2 heartbeat using a cluster `devKey` expanded via BLAKE3. -/
def encodeHeartbeat (devKey : UInt64) (nodeId : UInt8) (seq : UInt32)
    (wan0Up wan1Up link0Up link1Up triggered : Bool) (chan6G : UInt8) : ByteArray :=
  encodeHeartbeatV2Keyed (deriveMeshKey32 devKey) nodeId seq wan0Up wan1Up link0Up link1Up triggered chan6G

/-- Verifies a 48-byte `SILO-MESH` v2 heartbeat using a cluster `devKey` expanded via BLAKE3. -/
def decodeHeartbeat (devKey : UInt64) (pkt : @& ByteArray) : Option (UInt8 × UInt8 × UInt8 × UInt32) :=
  decodeHeartbeatV2Keyed (deriveMeshKey32 devKey) pkt

theorem meshV2_magic_ne_v1 : meshMagicV2 ≠ meshMagic := by decide

theorem decodeHeartbeatV2_rejects_short (key32 pkt : ByteArray) (h : pkt.size ≠ meshV2FrameBytes) :
    decodeHeartbeatV2Keyed key32 pkt = none := by
  unfold decodeHeartbeatV2Keyed
  by_cases hk : key32.size != 32
  · simp [hk]
  · simp [hk, h]

theorem decodeHeartbeatV2_rejects_bad_magic (key32 pkt : ByteArray) (h : getU32Le pkt 0 ≠ meshMagicV2) :
    decodeHeartbeatV2Keyed key32 pkt = none := by
  unfold decodeHeartbeatV2Keyed
  by_cases hk : key32.size != 32
  · simp [hk]
  · by_cases hs : pkt.size != meshV2FrameBytes
    · simp [hk, hs]
    · simp [hk, hs, h]

/-! ## 3. 802.11r / 802.11k / 802.11v Seamless Wi-Fi 7 Roaming Helpers -/

structure RoamDecision where
  shouldSteer   : Bool
  targetNodeId  : UInt8 := 0
  targetChannel : UInt8 := 0
  deriving BEq, Repr, Inhabited

/-- Evaluates whether an associated STA with negated RSSI `clientRssiNegDbm` (e.g. `78` = `-78 dBm`)
    should receive an `802.11v` BSS Transition Management steering request to a sibling BPI-R4 AP. -/
def evaluateRoamSteer (clientRssiNegDbm : UInt32) (peers : Array PeerNode) : RoamDecision :=
  if clientRssiNegDbm <= roamRssiNegThresh then
    { shouldSteer := false }
  else
    match peers.find? (fun p => p.link0Up || p.link1Up) with
    | some p => { shouldSteer := true, targetNodeId := p.nodeId, targetChannel := p.channel6G }
    | none => { shouldSteer := false }

/-- Encodes an `802.11k` Neighbor Report element (Element ID `52`) for all reachable sibling BPI-R4 APs. -/
def buildNeighborReport (peers : Array PeerNode) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (peers.size * 15)
  for p in peers do
    if (p.link0Up || p.link1Up) && p.bssid.size == 6 then
      out := out.push 52  -- Element ID: Neighbor Report
      out := out.push 13  -- Length
      out := out ++ p.bssid
      out := putU32Le out 0x0000000F -- BSSID Info: reachable + security + FT/802.11r
      out := out.push 131 -- Operating class: 6 GHz 20/40/80/160/320 MHz
      out := out.push p.channel6G
      out := out.push 14  -- PHY Type: EHT (Wi-Fi 7)
  return out

/-- Builds a 1-frame gratuitous L2 FDB MAC-move announcement on `VLAN 100` when `staMac` roams
    onto this AP, so sibling switches and PPEs immediately retarget `staMac` without dropping TCP. -/
def buildFdbRoamUpdate (staMac : ByteArray) : ByteArray :=
  if staMac.size != 6 then ByteArray.empty
  else
    let bcast := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
    -- 802.1Q tag for VLAN 100 (0x8100, 0x0064) + EtherType 0x88CC/0x88B5 L2 FDB notify
    bcast ++ staMac ++ ByteArray.mk #[0x81, 0x00, 0x00, 0x64, 0x88, 0xB5, 0x52, 0x4F, 0x41, 0x4D]

/-! ## 4. Runtime Mesh State & Hardware Peer-WAN PPE Offload -/

structure MeshState where
  selfNodeId  : UInt8 := 1
  mdid        : UInt16 := 0x534C -- "SL" 802.11r Mobility Domain ID
  devKey      : UInt64 := 0x0CA53BBF92F5BF30
  peers       : Array PeerNode := #[]
  seq         : UInt32 := 0
  deriving Inhabited

initialize meshStateRef : IO.Ref MeshState ← IO.mkRef {}

def getState : BaseIO MeshState := meshStateRef.get

/-- Binds a zero-double-NAT `MTK_PPE_PKT_TYPE_IPV4_ROUTE` entry in PPE0/1/2 for a flow transiting
    over `VLAN 4000`/`4001` (20 Gbps trunk) to a peer BPI-R4's healthy 8 Gbps ISP. -/
def bindPeerTransitFlow (isQemuVirt : Bool) (win : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (peer : PeerNode) (transitVlan : UInt16) (lanIp dstIp : UInt32) (lanPort dstPort : UInt16)
    (isUdp : Bool) : BaseIO (Option UInt32) := do
  let pse := if transitVlan == vlanTransitLink0 then MtkEth.psePortGdma2 else MtkEth.psePortGdma3
  let foe : MtkPpe.FoeFlow := {
    pktType   := .ipv4Route -- Pure L3 route: ZERO double-NAT!
    isUdp     := isUdp
    origSrcIp := lanIp
    origDstIp := dstIp
    origSport := lanPort
    origDport := dstPort
    newSrcIp  := lanIp
    newDstIp  := dstIp
    newSport  := lanPort
    newDport  := dstPort
    psePort   := pse
    vlanId    := transitVlan
    dstMacHi  := peer.peerMacHi
    dstMacLo  := peer.peerMacLo
  }
  MtkPpe.bindFlow isQemuVirt win dma foe

/-! ## 5. Self-Test (QEMU & Host Verifiable) -/

def selfTestMeshTransit (scratchBase : UInt64) : BaseIO Bool := do
  let win := Hal.mintMtkEthWin ()
  let dma := Hal.mintBpiDmaArena ()
  let _ ← MtkPpe.initHardware true win dma

  let key : UInt64 := 0x0CA53BBF92F5BF30
  -- 1. Authenticated SILO-MESH v2 heartbeat (48 B keyed BLAKE3-256) + tamper/wrong-key/v1 rejection
  let hb := encodeHeartbeat key 2 42 true false true true true 37
  let decOk := hb.size == meshV2FrameBytes && decodeHeartbeat key hb == some (2, 0x1D, 37, 42)
  let badHbBody := hb.set! 5 (hb.get! 5 ^^^ 1)
  let badHbTag  := hb.set! 20 (hb.get! 20 ^^^ 0x80)
  let legacyV1  := (putU32Le ByteArray.empty meshMagic) ++ ByteArray.mk (Array.replicate 20 0)
  let tamperRejected :=
    (decodeHeartbeat key badHbBody).isNone &&
    (decodeHeartbeat key badHbTag).isNone &&
    (decodeHeartbeat (key ^^^ 1) hb).isNone &&
    (decodeHeartbeat key legacyV1).isNone

  -- 2. 20 Gbps dual-link ECMP + 1-link drop to 10 Gbps + split-horizon loop prevention
  let peer2 : PeerNode := {
    nodeId := 2, link0Up := true, link1Up := true, channel6G := 37
    wans := #[{ wanId := 0, up := true, speedMbps := 8000, rttMs := 4 }]
  }
  let bw20 := peer2.trunkBandwidthGbps == 20
  let eg0 := selectEgress 0 1 none #[peer2] 0x00 -- link0 (VLAN 4000)
  let eg1 := selectEgress 0 1 none #[peer2] 0x02 -- link1 (VLAN 4001)
  let ecmpOk := eg0 == .peerTransit 2 0 vlanTransitLink0 && eg1 == .peerTransit 2 0 vlanTransitLink1

  let peer2OneLink := { peer2 with link0Up := false }
  let failover10Ok :=
    peer2OneLink.trunkBandwidthGbps == 10 &&
    selectEgress 0 1 none #[peer2OneLink] 0x00 == .peerTransit 2 0 vlanTransitLink1

  -- Split-horizon: hopCount = 1 must never re-transit to another peer
  let loopFreeOk := selectEgress 1 1 none #[peer2] 0x00 == .noneAvailable

  -- 3. Hardware PPE zero-double-NAT IPV4_ROUTE offload on VLAN 4000
  let some slot ← bindPeerTransitFlow true win dma peer2 vlanTransitLink0 0xC0A84D64 0x01010101 52000 443 false
    | return false
  let ib1 ← Hal.rd32 (dma.ppeFoePa + slot.toUInt64 * MtkPpe.foeEntryBytes)
  let ppeRouteOk := MtkPpe.ib1StateBits ib1 == 2 && ((ib1 >>> 23) &&& 0x1F) == 1 -- IPV4_ROUTE

  -- 4. 802.11r/k/v seamless roaming: neighbor report + BTM steer + L2 FDB update
  let nr := buildNeighborReport #[peer2]
  let steer := evaluateRoamSteer 78 #[peer2]
  let fdb := buildFdbRoamUpdate (ByteArray.mk #[0xAA, 0xBB, 0xCC, 0x11, 0x22, 0x33])
  let roamOk :=
    nr.size == 15 && nr.get! 0 == 52 &&
    steer.shouldSteer && steer.targetNodeId == 2 && steer.targetChannel == 37 &&
    fdb.size == 22 && fdb.get! 12 == 0x81 && fdb.get! 15 == 0x64

  let _ ← MtkPpe.invalidateByPsePort true win dma MtkEth.psePortGdma2
  let ok := decOk && tamperRejected && bw20 && ecmpOk && failover10Ok && loopFreeOk && ppeRouteOk && roamOk
  Console.puts scratchBase "BPI-R4 MeshTransit: "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end MeshTransit

end SiloEl2
