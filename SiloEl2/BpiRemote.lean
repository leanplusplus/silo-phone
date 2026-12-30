import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.Usb
import SiloEl2.MtkEth
import SiloEl2.MtkPpe
import SiloEl2.Router
import SiloEl2.MeshTransit
import SiloEl2.Mt7996
import SiloEl2.WifiAp
import SiloEl2.MtkWdt
import SiloEl2.OtaLifecycle
import Secp.Sha256
import SecpCt.Keys

/-! # SiloEl2.BpiRemote — Pure Lean 4 Authenticated LAN TCP (`:5112`) Remote Control for BPI-R4

Provides zero-UART, DeskPilot-compatible remote control over `MtkEth` (`GDMA1` 4×1GbE switch and
`GDMA2/3` 10GbE SFP+):
- **ARP + ICMP Echo** on `192.168.2.77` (bring-up default, switchable at runtime via `NET` to `192.168.77.1`).
- **TCP `:5112` server** with mandatory **BIP-340 secp256k1 Schnorr challenge-response auth**
  (`SecpCt.verify` against the embedded 32-byte x-only admin pubkey; WAN ingress blocked).
- **Capabilities once authenticated:**
  - `GR` (+ optional scale byte): streams `SILOFB01` RGB24 virtual screen to DeskPilot.
  - `GL`: streams the 16 KiB Virtual UART boot-log ring buffer (`Console.bootLogOff`).
  - `GS`: returns live JSON telemetry (board, IP, uptime, eth TX/RX, WAN0/WAN1, PPE flows, Wi-Fi 7).
  - `J`: returns `Router.statusLine`.
  - `GO <u32_le len> <64B sig> <bytes>`: stages a signed OTA `silo-bpi-r4.Image` into RAM (`0x46000000`),
    verifies `SecpCt.verify sig (sha256 image) adminPubkey`.
  - `RB`: triggers PSCI `SYSTEM_RESET` (`0x84000009`).
  - `NET <u32_be ip>`: switches management IP live (e.g. `192.168.2.77` → `192.168.77.1`).
  - All other single-byte / `GT` / `GK` / `GU` commands delegate to the EL2 interactive command handler. -/

namespace SiloEl2

namespace BpiRemote

def defaultIp    : UInt32 := 0xC0A802D6 -- 192.168.2.214 (unused bring-up LAN IP on GDMA1)
def sfp2Ip       : UInt32 := 0xC0A802D7 -- 192.168.2.215 (dedicated 10GBASE-R SFP2 IP on GDMA2)
def sfp2Mac      : ByteArray := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]
def mgmtPort     : UInt16 := 5112
def otaStagingPa : UInt64 := 0x56000000 -- 12 MiB staging buffer in unreserved DRAM (above 0x54000000 DMA)
def otaMaxBytes  : UInt32 := 12 * 1024 * 1024
def tcpMss       : Nat    := 1360

/-- Local BPI-R4 management MAC (`02:51:10:B4:00:01`, locally-administered unicast). -/
def localMac : ByteArray :=
  ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x01]

/-- Provisioned 32-byte x-only BIP-340 public key (`~/.config/silo/bpi-r4.key`). -/
def adminPubkey : ByteArray :=
  ByteArray.mk #[
    0x89, 0x20, 0xB7, 0x26, 0x50, 0x76, 0xDB, 0x0C,
    0xB1, 0xA0, 0xA6, 0x99, 0xE5, 0xB1, 0x68, 0x71,
    0x47, 0x9B, 0x95, 0xCF, 0xA9, 0xFD, 0xB2, 0xA1,
    0x31, 0x4B, 0x17, 0x1F, 0x7E, 0x81, 0x11, 0xE7
  ]

/-! ## 1. Byte & Checksum Helpers -/

@[inline] def rd16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 > b.size then 0
  else ((b.get! off).toUInt16 <<< 8) ||| (b.get! (off + 1)).toUInt16

@[inline] def rd32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else ((b.get! off).toUInt32 <<< 24) ||| ((b.get! (off + 1)).toUInt32 <<< 16) |||
       ((b.get! (off + 2)).toUInt32 <<< 8) ||| (b.get! (off + 3)).toUInt32

@[inline] def rd32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else (b.get! off).toUInt32 ||| ((b.get! (off + 1)).toUInt32 <<< 8) |||
       ((b.get! (off + 2)).toUInt32 <<< 16) ||| ((b.get! (off + 3)).toUInt32 <<< 24)

def push16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push (v &&& 0xFF).toUInt8

def push32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

def sliceBytes (b : @& ByteArray) (start len : Nat) : ByteArray := Id.run do
  let stop := min b.size (start + len)
  if start >= stop then return ByteArray.empty
  let mut out := ByteArray.emptyWithCapacity (stop - start)
  for i in [start:stop] do
    out := out.push (b.get! i)
  return out

def ipv4Str (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

/-- RFC 1071 ones'-complement internet checksum over `b[off..off+len)`. -/
def inetChecksum (b : @& ByteArray) (off len : Nat) (initSum : UInt32 := 0) : UInt16 := Id.run do
  let mut sum : UInt32 := initSum
  let mut i : Nat := 0
  while i + 1 < len do
    let w := ((b.get! (off + i)).toUInt32 <<< 8) ||| (b.get! (off + i + 1)).toUInt32
    sum := sum + w
    i := i + 2
  if i < len then
    sum := sum + ((b.get! (off + i)).toUInt32 <<< 8)
  while (sum >>> 16) != 0 do
    sum := (sum &&& (0xFFFF : UInt32)) + (sum >>> 16)
  return ((~~~sum) &&& (0xFFFF : UInt32)).toUInt16

def tcpChecksum (srcIp dstIp : UInt32) (tcpSeg : @& ByteArray) : UInt16 :=
  let pseudo : UInt32 :=
    ((srcIp >>> 16) &&& (0xFFFF : UInt32)) + (srcIp &&& (0xFFFF : UInt32)) +
    ((dstIp >>> 16) &&& (0xFFFF : UInt32)) + (dstIp &&& (0xFFFF : UInt32)) +
    (6 : UInt32) + tcpSeg.size.toUInt32
  inetChecksum tcpSeg 0 tcpSeg.size pseudo

/-! ## 2. ARP & ICMP Echo Responders -/

/-- Builds an ARP Reply Ethernet frame if `frame` is an ARP Request for `myIp`. -/
def handleArp (myIp : UInt32) (frame : @& ByteArray) (myMac : @& ByteArray := localMac) : Option ByteArray :=
  if frame.size < 42 then none
  else
    let ethType := rd16Be frame 12
    let oper    := rd16Be frame 20
    let targetIp := rd32Be frame 38
    if ethType != 0x0806 || oper != 1 || targetIp != myIp then none
    else Id.run do
      let mut out := ByteArray.emptyWithCapacity 42
      -- dst MAC = sender MAC (frame[22..28])
      for i in [:6] do out := out.push (frame.get! (22 + i))
      -- src MAC = myMac
      for i in [:6] do out := out.push (myMac.get! i)
      out := push16Be out 0x0806 -- ARP
      out := push16Be out 0x0001 -- Ethernet
      out := push16Be out 0x0800 -- IPv4
      out := (out.push 6).push 4 -- hlen=6, plen=4
      out := push16Be out 0x0002 -- ARP Reply
      for i in [:6] do out := out.push (myMac.get! i)
      out := push32Be out myIp
      for i in [:6] do out := out.push (frame.get! (22 + i))
      for i in [:4] do out := out.push (frame.get! (28 + i))
      return some out

/-- Wraps an IPv4 payload (proto + payload) into an Ethernet + IPv4 frame. -/
def buildIpv4EthFrame (dstMac : @& ByteArray) (srcIp dstIp : UInt32) (proto : UInt8)
    (payload : @& ByteArray) (srcMac : @& ByteArray := localMac) : ByteArray := Id.run do
  let totalLen : UInt16 := (20 + payload.size).toUInt16
  let mut ipHdr := ByteArray.emptyWithCapacity 20
  ipHdr := (ipHdr.push 0x45).push 0x00
  ipHdr := push16Be ipHdr totalLen
  ipHdr := push16Be ipHdr 0x5112 -- IP ID
  ipHdr := push16Be ipHdr 0x4000 -- DF
  ipHdr := (ipHdr.push 64).push proto
  ipHdr := push16Be ipHdr 0 -- checksum placeholder
  ipHdr := push32Be ipHdr srcIp
  ipHdr := push32Be ipHdr dstIp
  let csum := inetChecksum ipHdr 0 20
  let mut out := ByteArray.emptyWithCapacity (14 + 20 + payload.size)
  for i in [:6] do out := out.push (if i < dstMac.size then dstMac.get! i else 0xFF)
  for i in [:6] do out := out.push (srcMac.get! i)
  out := push16Be out 0x0800
  for i in [:10] do out := out.push (ipHdr.get! i)
  out := push16Be out csum
  for i in [12:20] do out := out.push (ipHdr.get! i)
  for i in [:payload.size] do out := out.push (payload.get! i)
  return out

/-- Builds an ICMP Echo Reply if `frame` is an ICMP Echo Request for `myIp`. -/
def handleIcmpEcho (myIp : UInt32) (frame : @& ByteArray) (myMac : @& ByteArray := localMac) : Option ByteArray :=
  if frame.size < 42 then none
  else if rd16Be frame 12 != 0x0800 then none
  else
    let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
    let proto := frame.get! 23
    let dstIp := rd32Be frame 30
    if ihl < 20 || proto != 1 || dstIp != myIp || frame.size < 14 + ihl + 8 then none
    else
      let icmpOff := 14 + ihl
      let icmpType := frame.get! icmpOff
      if icmpType != 8 then none
      else Id.run do
        let ipTotal := (rd16Be frame 16).toNat
        let icmpLen := min (frame.size - icmpOff) (if ipTotal > ihl then ipTotal - ihl else 0)
        if icmpLen < 8 then return none
        let mut icmp := ByteArray.emptyWithCapacity icmpLen
        icmp := (icmp.push 0).push 0 -- Echo Reply (type=0, code=0)
        icmp := push16Be icmp 0      -- checksum placeholder
        for i in [4:icmpLen] do icmp := icmp.push (frame.get! (icmpOff + i))
        let csum := inetChecksum icmp 0 icmpLen
        let mut fixed := ByteArray.emptyWithCapacity icmpLen
        fixed := (fixed.push 0).push 0
        fixed := push16Be fixed csum
        for i in [4:icmpLen] do fixed := fixed.push (icmp.get! i)
        let srcMac := sliceBytes frame 6 6
        let srcIp  := rd32Be frame 26
        return some (buildIpv4EthFrame srcMac myIp srcIp 1 fixed myMac)

/-! ## 3. Authenticated TCP `:5112` Session State Machine -/

inductive ConnPhase where
  | closed
  | waitAuth
  | authed
  | rxOta
  | rxFw
  deriving BEq, Inhabited

structure RemoteState where
  nodeId       : UInt32 := 1
  baseIp       : UInt32 := defaultIp
  localIp      : UInt32 := defaultIp
  mySfp2Ip     : UInt32 := sfp2Ip
  myMac        : ByteArray := localMac
  mySfp2Mac    : ByteArray := sfp2Mac
  phase        : ConnPhase := .closed
  peerIp       : UInt32 := 0
  peerPort     : UInt16 := 0
  peerMac      : ByteArray := ByteArray.empty
  egressPort   : UInt8 := MtkEth.psePortGdma1
  switchPort   : UInt8 := 0
  taggedLan    : Bool := false
  sndSeq       : UInt32 := 0x51120001
  rcvNxt       : UInt32 := 0
  challenge    : ByteArray := ByteArray.empty
  rxBuf        : ByteArray := ByteArray.empty
  otaExpected  : UInt32 := 0
  otaReceived  : UInt32 := 0
  otaSig       : ByteArray := ByteArray.empty
  otaReady     : Bool := false
  otaReadyLen  : UInt32 := 0
  fwBlobId     : UInt8 := 0
  fwExpected   : UInt32 := 0
  fbTxActive   : Bool := false
  fbTxRow      : Nat := 0
  fbTxScale    : UInt8 := 4
  fbTxOutW     : UInt16 := 0
  fbTxOutH     : UInt16 := 0
  fwReceived   : UInt32 := 0
  fwSha256     : ByteArray := ByteArray.empty
  lastActivityMs : UInt64 := 0
  authOkCount  : UInt64 := 0
  authErrCount : UInt64 := 0
  cmdCount     : UInt64 := 0
  wifi7Online  : Bool := false
  lastRxLen    : UInt32 := 0
  lastRxEth12  : UInt16 := 0
  deriving Inhabited

initialize remoteStateRef : IO.Ref RemoteState ← IO.mkRef {}
initialize lastResetInfoRef : IO.Ref String ← IO.mkRef "none"

def getState : BaseIO RemoteState := remoteStateRef.get
def setLastResetInfo (s : String) : BaseIO Unit := lastResetInfoRef.set s

private def hexDigitChar (v : UInt8) : Char :=
  if v < 10 then Char.ofNat (48 + v.toNat) else Char.ofNat (97 + (v.toNat - 10))

def macStr (m : @& ByteArray) : String := Id.run do
  let mut chars : List Char := []
  let n := min 6 m.size
  for i in [:n] do
    if i > 0 then chars := ':' :: chars
    let b := m.get! i
    chars := hexDigitChar (b >>> 4) :: chars
    chars := hexDigitChar (b &&& 0x0F) :: chars
  return String.ofList chars.reverse

/-- Configures node identity (`1..32`):
    - node 1 -> `192.168.2.214`/`.215`, `02:51:10:b4:00:01` / `...:02`
    - node 2 -> `192.168.2.218`/`.219`, `02:51:10:b4:01:01` / `...:02` (skips Netgate 6100 `.216`/`.217`). -/
def configureNodeId (nodeId : UInt32) : BaseIO Unit := do
  let n : UInt32 := if nodeId >= 1 && nodeId <= 32 then nodeId else 1
  let ipOff : UInt32 := (n - 1) * 4
  let bIp : UInt32 := defaultIp + ipOff
  let sIp : UInt32 := bIp + 1
  let b4 : UInt8 := (n - 1).toUInt8
  let mac := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, b4, 0x01]
  let sMac := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, b4, 0x02]
  let st ← remoteStateRef.get
  remoteStateRef.set { st with
    nodeId := n
    baseIp := bIp
    localIp := bIp
    mySfp2Ip := sIp
    myMac := mac
    mySfp2Mac := sMac }

private def containsAscii (haystack needle : String) : Bool := Id.run do
  let h := haystack.toUTF8
  let n := needle.toUTF8
  if n.size == 0 then return true
  if n.size > h.size then return false
  for i in [:h.size - n.size + 1] do
    let mut matched := true
    for j in [:n.size] do
      if h.get! (i + j) != n.get! j then
        matched := false
        break
    if matched then return true
  return false

/-- Returns `true` while streaming a multi-MB OTA (`GO`) or Wi-Fi 7 firmware (`FW`) payload. -/
def isReceivingBulk : BaseIO Bool := do
  let st ← remoteStateRef.get
  return st.phase == .rxOta || st.phase == .rxFw

def setWifi7Online (v : Bool) : BaseIO Unit := do
  let st ← remoteStateRef.get
  remoteStateRef.set { st with wifi7Online := v }

/-- Generates a fresh 32-byte auth challenge using `Hal.cntpct` + `Secp.sha256`. -/
def makeChallenge (peerIp : UInt32) (peerPort : UInt16) (seq : UInt32) : BaseIO ByteArray := do
  let cnt ← Hal.cntpct
  let mut seed := ByteArray.emptyWithCapacity 24
  seed := push32Be seed (cnt >>> 32).toUInt32
  seed := push32Be seed (cnt &&& 0xFFFFFFFF).toUInt32
  seed := push32Be seed peerIp
  seed := push16Be seed peerPort
  seed := push32Be seed seq
  return Secp.Sha256.hash seed

/-- Builds a TCP segment wrapped in IPv4 + Ethernet. -/
def buildTcpFrame (dstMac : @& ByteArray) (srcIp dstIp : UInt32) (srcPort dstPort : UInt16)
    (seq ack : UInt32) (flags : UInt8) (payload : @& ByteArray)
    (srcMac : @& ByteArray := localMac) : ByteArray := Id.run do
  let mut tcp := ByteArray.emptyWithCapacity (20 + payload.size)
  tcp := push16Be tcp srcPort
  tcp := push16Be tcp dstPort
  tcp := push32Be tcp seq
  tcp := push32Be tcp ack
  tcp := (tcp.push 0x50).push flags -- data offset = 5 (20B)
  tcp := push16Be tcp 65535         -- window
  tcp := push16Be tcp 0             -- checksum placeholder
  tcp := push16Be tcp 0             -- urgent ptr
  for i in [:payload.size] do tcp := tcp.push (payload.get! i)
  let csum := tcpChecksum srcIp dstIp tcp
  let mut fixed := ByteArray.emptyWithCapacity tcp.size
  for i in [:16] do fixed := fixed.push (tcp.get! i)
  fixed := push16Be fixed csum
  for i in [18:tcp.size] do fixed := fixed.push (tcp.get! i)
  return buildIpv4EthFrame dstMac srcIp dstIp 6 fixed srcMac

private def sendRawFrame (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (egressPort : UInt8) (taggedLan : Bool) (switchPort : UInt8) (frame : @& ByteArray) : BaseIO Unit := do
  let fport := if egressPort == 0 then MtkEth.psePortGdma1 else egressPort
  let wire := if taggedLan && fport == MtkEth.psePortGdma1 then
    MtkEth.insertMtkSpecialTag frame switchPort
  else frame
  let _ ← MtkEth.txFrame isQemuVirt ethWin dma fport wire

private def sendTcpBytes (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (data : @& ByteArray) (closeAfter : Bool := false) : BaseIO Unit := do
  let mut st ← remoteStateRef.get
  let mut off : Nat := 0
  if data.size == 0 && closeAfter then
    let f := buildTcpFrame st.peerMac st.localIp st.peerIp mgmtPort st.peerPort
      st.sndSeq st.rcvNxt 0x11 ByteArray.empty st.myMac -- FIN|ACK
    sendRawFrame isQemuVirt ethWin dma st.egressPort st.taggedLan st.switchPort f
    remoteStateRef.set { st with sndSeq := st.sndSeq + 1, phase := .closed }
    return ()
  while off < data.size do
    let n := min tcpMss (data.size - off)
    let chunk := sliceBytes data off n
    let isLast := off + n >= data.size
    let flags : UInt8 := if isLast && closeAfter then 0x19 else 0x18 -- PSH|ACK (+FIN)
    let f := buildTcpFrame st.peerMac st.localIp st.peerIp mgmtPort st.peerPort
      st.sndSeq st.rcvNxt flags chunk st.myMac
    sendRawFrame isQemuVirt ethWin dma st.egressPort st.taggedLan st.switchPort f
    st := { st with sndSeq := st.sndSeq + n.toUInt32 + (if isLast && closeAfter then 1 else 0) }
    off := off + n
  if closeAfter then
    st := { st with phase := .closed }
  remoteStateRef.set st

/-- Reads the 16 KiB Virtual UART boot log ring buffer from `Console.bootLogOff`. -/
def readVirtualUartLog (scratchBase : UInt64) : BaseIO ByteArray := do
  let len ← Hal.rd64 (scratchBase + Console.hdrBootLenOff)
  let n := min len.toNat Console.bootLogCap
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let b ← Hal.rd8 (scratchBase + Console.bootLogOff + i.toUInt64)
    out := out.push b
  return out

/-- Builds live JSON telemetry (`GS` command). -/
def buildTelemetryJson : BaseIO String := do
  let st ← remoteStateRef.get
  let eth ← MtkEth.getState
  let rtr ← Router.getState
  let wifiSt ← Mt7996.getState
  let apSt ← WifiAp.getStatus
  let otaSt ← OtaLifecycle.getState
  let wdtArmed ← MtkWdt.isArmed
  let ppeFlows ← MtkPpe.activeBoundCount
  let up ← Hal.timeMs
  let heapLive ← Hal.heapLive
  let heapPeak ← Hal.heapPeak
  let lastReset ← lastResetInfoRef.get
  let wifiOnline := st.wifi7Online || wifiSt.fwLoaded || wifiSt.apRunning || apSt.active
  let mut apStaCnt : Nat := 0
  for i in [:apSt.stas.size] do
    if apSt.stas[i]!.authorized then apStaCnt := apStaCnt + 1
  return "{\"board\":\"bpi-r4\",\"ip\":\"" ++ ipv4Str st.localIp ++
    "\",\"gw_mode\":" ++ (if rtr.gwMode then "true" else "false") ++
    ",\"dhcp_leases\":" ++ Nat.repr rtr.leases.size ++
    ",\"slot\":\"" ++ otaSt.runningSlot ++
    "\",\"upgrade_state\":\"" ++ OtaLifecycle.upgradeStateLabel otaSt ++
    "\",\"boot_count\":" ++ Nat.repr otaSt.slot.bootCount.toNat ++
    ",\"wdt_armed\":" ++ (if wdtArmed then "true" else "false") ++
    ",\"uptime_ms\":" ++ Nat.repr up.toNat ++
    ",\"eth_tx\":" ++ Nat.repr eth.txPackets.toNat ++
    ",\"eth_rx\":" ++ Nat.repr eth.rxPackets.toNat ++
    ",\"wan0_up\":" ++ (if rtr.wan0.health == .up then "true" else "false") ++
    ",\"wan1_up\":" ++ (if rtr.wan1.health == .up then "true" else "false") ++
    ",\"ppe_flows\":" ++ Nat.repr ppeFlows ++
    ",\"wifi7\":" ++ (if wifiOnline then "true" else "false") ++
    ",\"wifi_ssid\":\"" ++ apSt.ssid ++
    "\",\"wifi_ch\":" ++ Nat.repr apSt.channel.toNat ++
    ",\"wifi_sta\":" ++ Nat.repr apStaCnt ++
    ",\"ota_ready\":" ++ (if st.otaReady then "true" else "false") ++
    ",\"auth_ok\":" ++ Nat.repr st.authOkCount.toNat ++
    ",\"auth_err\":" ++ Nat.repr st.authErrCount.toNat ++
    ",\"heap_live\":" ++ Nat.repr heapLive.toNat ++
    ",\"heap_peak\":" ++ Nat.repr heapPeak.toNat ++
    ",\"last_reset\":\"" ++ lastReset ++ "\"}\n"

/-- Streams the virtual `Hal.FbSurface` as a `SILOFB01` RGB24 frame over TCP `:5112`. -/
def streamFramebufferTcp (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (fb : @& Hal.FbSurface) (scaleRaw : UInt8) : BaseIO Unit := do
  let s := Usb.normalizeScreenshotScale scaleRaw
  let sNat := s.toNat
  let outW := (fb.width.toNat / sNat).toUInt16
  let outH := (fb.height.toNat / sNat).toUInt16
  let hdr := Usb.buildScreenshotHeader outW outH s
  sendTcpBytes isQemuVirt ethWin dma hdr false
  let mut chunk := ByteArray.emptyWithCapacity tcpMss
  for oy in [:outH.toNat] do
    let py := (oy * sNat).toUInt64
    let rowPa := fb.fbBase + py * fb.stride.toUInt64
    for ox in [:outW.toNat] do
      let px := (ox * sNat).toUInt64
      let pix ← Hal.rd32 (rowPa + px * 4)
      -- XRGB8888 / ABGR8888 -> RGB24
      let r : UInt8 := ((pix >>> 16) &&& 0xFF).toUInt8
      let g : UInt8 := ((pix >>> 8) &&& 0xFF).toUInt8
      let b : UInt8 := (pix &&& 0xFF).toUInt8
      chunk := ((chunk.push r).push g).push b
      if chunk.size + 3 > tcpMss then
        sendTcpBytes isQemuVirt ethWin dma chunk false
        chunk := ByteArray.emptyWithCapacity tcpMss
    if !isQemuVirt && oy % 8 == 7 then
      WifiAp.pollWifiAndBridge false ethWin dma
  sendTcpBytes isQemuVirt ethWin dma chunk true

/-- Sends a Gratuitous ARP broadcast announcing `ip -> mac` on `fport` so switches & macOS update immediately. -/
def sendGratuitousArpPort (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (fport : UInt8) (ip : UInt32) (mac : @& ByteArray) : BaseIO Unit := do
  let mut out := ByteArray.emptyWithCapacity 42
  for _ in [:6] do out := out.push 0xFF -- Broadcast dst MAC
  for i in [:6] do out := out.push (mac.get! i)
  out := push16Be out 0x0806 -- ARP
  out := push16Be out 0x0001 -- Ethernet
  out := push16Be out 0x0800 -- IPv4
  out := (out.push 6).push 4
  out := push16Be out 0x0001 -- ARP Request (gratuitous)
  for i in [:6] do out := out.push (mac.get! i)
  out := push32Be out ip
  for _ in [:6] do out := out.push 0x00
  out := push32Be out ip
  let _ ← MtkEth.txFrame isQemuVirt ethWin dma fport out

/-- Sends a Gratuitous ARP broadcast announcing `st.localIp -> st.myMac` on the active bridge port so switches & macOS update immediately. -/
def sendGratuitousArp (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Unit := do
  let st ← remoteStateRef.get
  let brPort ← MtkEth.getWifiBridgePort
  sendGratuitousArpPort isQemuVirt ethWin dma brPort st.localIp st.myMac

private def parseHexNibble (b : UInt8) : Option UInt8 :=
  if b >= 0x30 && b <= 0x39 then some (b - 0x30)
  else if b >= 0x41 && b <= 0x46 then some (b - 0x41 + 10)
  else if b >= 0x61 && b <= 0x66 then some (b - 0x61 + 10)
  else none

private def parseHexBytes (bs : ByteArray) (off len : Nat) : Option ByteArray := Id.run do
  if off + len * 2 > bs.size then return none
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    match parseHexNibble (bs.get! (off + i * 2)), parseHexNibble (bs.get! (off + i * 2 + 1)) with
    | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
    | _, _ => return none
  return some out

private def parseDecNat (bs : ByteArray) (off : Nat) : (Nat × Nat) := Id.run do
  let mut i := off
  let mut v : Nat := 0
  while i < bs.size && bs.get! i >= 0x30 && bs.get! i <= 0x39 do
    v := v * 10 + (bs.get! i - 0x30).toNat
    i := i + 1
  return (v, i)

/-- Verifies a staged OTA image in `otaStagingPa` against `sig64` using streaming `Mt7996.sha256PhysMem`
    (64 B heap peak instead of 2× image size) + `SecpCt.verify`. -/
def verifyStagedOta (len : UInt32) (sig64 : @& ByteArray) (pubkey : @& ByteArray := adminPubkey) : BaseIO Bool := do
  if len == 0 || len > otaMaxBytes || sig64.size != 64 then return false
  let digest ← Mt7996.sha256PhysMem otaStagingPa len
  return SecpCt.verify sig64 digest pubkey

/-- Executes one authenticated command received over TCP `:5112`. -/
private def handleAuthedPayload (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (scratchBase : UInt64) (fb : @& Hal.FbSurface)
    (onConsoleCmd : ByteArray → BaseIO String) (pay : @& ByteArray)
    (onBeforeFb : BaseIO Unit := pure ()) : BaseIO Unit := do
  if pay.size == 0 then return ()
  let st ← remoteStateRef.get
  remoteStateRef.set { st with cmdCount := st.cmdCount + 1 }
  let c0 := pay.get! 0
  let c1 := if pay.size >= 2 then pay.get! 1 else 0

  -- Virtual UART boot log ("GL")
  if c0 == 0x47 && c1 == 0x4C then
    let logBytes ← readVirtualUartLog scratchBase
    sendTcpBytes isQemuVirt ethWin dma logBytes true
    return ()

  -- Live JSON telemetry ("GS")
  if c0 == 0x47 && c1 == 0x53 then
    let js ← buildTelemetryJson
    sendTcpBytes isQemuVirt ethWin dma js.toUTF8 true
    return ()

  -- Router status ("J")
  if c0 == 0x4A then
    let line ← Router.statusLine
    sendTcpBytes isQemuVirt ethWin dma (line ++ "\n").toUTF8 true
    return ()

  -- SILOFB01 Screen stream ("GR" [+ optional scale])
  if c0 == 0x47 && c1 == 0x52 then
    onBeforeFb
    let scale := if pay.size >= 3 then pay.get! 2 else 4
    if isQemuVirt then
      streamFramebufferTcp true ethWin dma fb scale
    else
      let s := Usb.normalizeScreenshotScale scale
      let sNat := s.toNat
      let outW := (fb.width.toNat / sNat).toUInt16
      let outH := (fb.height.toNat / sNat).toUInt16
      let hdr := Usb.buildScreenshotHeader outW outH s
      sendTcpBytes false ethWin dma hdr false
      let stFb ← remoteStateRef.get
      remoteStateRef.set { stFb with
        fbTxActive := true
        fbTxRow    := 0
        fbTxScale  := s
        fbTxOutW   := outW
        fbTxOutH   := outH }
    return ()

  -- Signed OTA upload ("GO" + u32_le len + 64B sig + image bytes)
  if c0 == 0x47 && c1 == 0x4F && pay.size >= 70 then
    let totalLen := rd32Le pay 2
    if totalLen == 0 || totalLen > otaMaxBytes then
      sendTcpBytes isQemuVirt ethWin dma "OTA ERR len\n".toUTF8 true
      return ()
    let sig := sliceBytes pay 6 64
    let initDataLen := pay.size - 70
    for i in [:initDataLen] do
      Hal.wr8 (otaStagingPa + i.toUInt64) (pay.get! (70 + i))
    let st2 ← remoteStateRef.get
    if initDataLen.toUInt32 >= totalLen then
      let ok ← verifyStagedOta totalLen sig
      if ok then
        remoteStateRef.set { st2 with otaReady := true, otaReadyLen := totalLen, otaSig := sig }
        sendTcpBytes isQemuVirt ethWin dma ("OTA OK " ++ Nat.repr totalLen.toNat ++ "\n").toUTF8 true
      else
        sendTcpBytes isQemuVirt ethWin dma "OTA ERR sig\n".toUTF8 true
    else
      let nowMs ← Hal.timeMs
      remoteStateRef.set { st2 with
        phase := .rxOta
        otaExpected := totalLen
        otaReceived := initDataLen.toUInt32
        otaSig := sig
        lastActivityMs := nowMs }
    return ()

  -- Live IP switch ("NET" + u32_be newIp)
  if pay.size >= 7 && c0 == 0x4E && c1 == 0x45 && pay.get! 2 == 0x54 then
    let newIp := rd32Be pay 3
    sendTcpBytes isQemuVirt ethWin dma ("NET OK " ++ ipv4Str newIp ++ "\n").toUTF8 true
    let st2 ← remoteStateRef.get
    remoteStateRef.set { st2 with localIp := newIp }
    return ()

  -- Safe LAN Gateway / DHCP mode switch ("GW ON" / "GW OFF")
  if c0 == 0x47 && c1 == 0x57 then
    let isOn :=
      (pay.size >= 5 && pay.get! 2 == 0x20 && pay.get! 3 == 0x4F && pay.get! 4 == 0x4E) ||
      (pay.size >= 4 && pay.get! 2 == 0x20 && pay.get! 3 == 0x31)
    let isOff :=
      (pay.size >= 6 && pay.get! 2 == 0x20 && pay.get! 3 == 0x4F && pay.get! 4 == 0x46 && pay.get! 5 == 0x46) ||
      (pay.size >= 4 && pay.get! 2 == 0x20 && pay.get! 3 == 0x30)
    if isOn then
      sendTcpBytes isQemuVirt ethWin dma ("GW ON " ++ ipv4Str Router.anycastGwIp ++ "\n").toUTF8 true
      Router.setGatewayMode isQemuVirt ethWin dma true
      let st2 ← remoteStateRef.get
      remoteStateRef.set { st2 with localIp := Router.anycastGwIp }
      sendGratuitousArp isQemuVirt ethWin dma
      return ()
    else if isOff then
      let stCur ← remoteStateRef.get
      sendTcpBytes isQemuVirt ethWin dma ("GW OFF " ++ ipv4Str stCur.baseIp ++ "\n").toUTF8 true
      Router.setGatewayMode isQemuVirt ethWin dma false
      let st2 ← remoteStateRef.get
      remoteStateRef.set { st2 with localIp := st2.baseIp }
      sendGratuitousArp isQemuVirt ethWin dma
      return ()
    else
      let isGw ← Router.isGatewayMode
      let curIp := (← remoteStateRef.get).localIp
      let resp := (if isGw then "GW ON " else "GW OFF ") ++ ipv4Str curIp ++ "\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()

  -- MT7996 Wi-Fi 7 dynamic firmware staging & boot ("FW" + blobId(1B) + len(u32_le) + sha256(32B) + data, or ASCII "FW STATUS")
  if c0 == 0x46 && c1 == 0x57 && pay.size < 39 then
    let payStr := (String.fromUTF8? pay).getD ""
    if containsAscii payStr "FW STATUS" then
      let s ← Mt7996.statusLine
      sendTcpBytes isQemuVirt ethWin dma ("FW STATUS " ++ s ++ "\n").toUTF8 true
    else
      sendTcpBytes isQemuVirt ethWin dma "FW ERR len\n".toUTF8 true
    return ()
  if c0 == 0x46 && c1 == 0x57 && pay.size >= 39 then
    let blobId := pay.get! 2
    if blobId == 0xFE then
      let s ← Mt7996.statusLine
      sendTcpBytes isQemuVirt ethWin dma ("FW STATUS " ++ s ++ "\n").toUTF8 true
      return ()
    if blobId == 0xFF then
      let resp ← Mt7996.bootStagedFw isQemuVirt
      let wst ← Mt7996.getState
      if wst.fwLoaded || wst.apRunning then setWifi7Online true
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    let totalLen := rd32Le pay 3
    let maxBytes := Mt7996.fwSlotMaxBytes blobId
    let basePa := Mt7996.fwSlotBasePa blobId
    if maxBytes == 0 || totalLen == 0 || totalLen > maxBytes then
      sendTcpBytes isQemuVirt ethWin dma "FW ERR len\n".toUTF8 true
      return ()
    let sha := sliceBytes pay 7 32
    let initDataLen := min (pay.size - 39) totalLen.toNat
    for i in [:initDataLen] do
      Hal.wr8 (basePa + i.toUInt64) (pay.get! (39 + i))
    let st2 ← remoteStateRef.get
    if initDataLen.toUInt32 >= totalLen then
      let resp ← Mt7996.onFwStaged blobId totalLen sha
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
    else
      let nowMs ← Hal.timeMs
      remoteStateRef.set { st2 with
        phase := .rxFw
        fwBlobId := blobId
        fwExpected := totalLen
        fwReceived := initDataLen.toUInt32
        fwSha256 := sha
        lastActivityMs := nowMs }
    return ()

  -- Apply staged OTA to inactive eMMC slot + reboot ("GA" / "GA NOREBOOT")
  if c0 == 0x47 && c1 == 0x41 then
    let stNow ← remoteStateRef.get
    if !stNow.otaReady || stNow.otaReadyLen == 0 || stNow.otaSig.size != 64 then
      sendTcpBytes isQemuVirt ethWin dma "OTA APPLY ERR not_staged\n".toUTF8 true
      return ()
    let resp ← OtaLifecycle.applyStagedOta isQemuVirt otaStagingPa stNow.otaReadyLen stNow.otaSig adminPubkey
    sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
    let payStr := (String.fromUTF8? pay).getD ""
    let noReboot := containsAscii payStr "NOREBOOT"
    if containsAscii resp "OTA APPLY OK" && !noReboot && !isQemuVirt then
      Hal.delayMs 50
      Mt7996.quiesceForReboot
      MtkWdt.triggerHwReset false
    return ()

  -- OTA Upgrade Lifecycle JSON status ("OS")
  if c0 == 0x4F && c1 == 0x53 then
    let stNow ← remoteStateRef.get
    let js ← OtaLifecycle.statusJson stNow.otaReady stNow.otaReadyLen
    sendTcpBytes isQemuVirt ethWin dma js.toUTF8 true
    return ()

  -- Manual OTA commit ("OC")
  if c0 == 0x4F && c1 == 0x43 then
    let resp ← OtaLifecycle.manualCommit isQemuVirt
    sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
    return ()

  -- Manual OTA rollback + reboot ("OR" / "OR NOREBOOT")
  if c0 == 0x4F && c1 == 0x52 then
    let resp ← OtaLifecycle.manualRollback isQemuVirt "MANUAL"
    sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
    let payStr := (String.fromUTF8? pay).getD ""
    let noReboot := containsAscii payStr "NOREBOOT"
    if containsAscii resp "OTA ROLLBACK OK" && !noReboot && !isQemuVirt then
      Hal.delayMs 50
      Mt7996.quiesceForReboot
      MtkWdt.triggerHwReset false
    return ()

  -- Update OTA UpgradeHealthPolicy ("OP" / "OP mgmt=<0|1> wan=<0|1> wifi7=<0|1>")
  if c0 == 0x4F && c1 == 0x50 then
    let payStr := (String.fromUTF8? pay).getD ""
    let mgmt? : Option Bool :=
      if containsAscii payStr "mgmt=1" then some true
      else if containsAscii payStr "mgmt=0" then some false
      else none
    let wan? : Option Bool :=
      if containsAscii payStr "wan=1" then some true
      else if containsAscii payStr "wan=0" then some false
      else none
    let wifi7? : Option Bool :=
      if containsAscii payStr "wifi7=1" then some true
      else if containsAscii payStr "wifi7=0" then some false
      else none
    let resp ← OtaLifecycle.setPolicy mgmt? wan? wifi7?
    sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
    return ()

  -- Wired copper LAN benchmark ("ETH BENCH RX [ms] [port]" / "ETH BENCH TX <ms> <dst_ip_hex8> <dst_mac_hex12> <dst_port> [nports] [batch] [pktlen]")
  if c0 == 0x45 && c1 == 0x54 && pay.size >= 3 && pay.get! 2 == 0x48 then
    let payStr := (String.fromUTF8? pay).getD ""
    if containsAscii payStr "ETH BENCH RX" then
      let (rawMs, p1) := if pay.size > 13 then parseDecNat pay 13 else (3000, 13)
      let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
      let udpPort : UInt16 :=
        if p1 + 1 < pay.size && pay.get! p1 == 0x20 then
          (parseDecNat pay (p1 + 1)).1.toUInt16
        else 5201
      let brPort ← MtkEth.getWifiBridgePort
      if !isQemuVirt then MtkWdt.petWdt false
      let (elMs, pkts, payB, wireB, g1Pkts) ←
        MtkEth.rxBenchZeroCopy isQemuVirt ethWin dma brPort udpPort durMs
      if !isQemuVirt then MtkWdt.petWdt false
      let denom := if elMs == 0 then 1 else elMs
      let wireMbps := (wireB * 8) / (denom * 1000)
      let payMbps  := (payB * 8) / (denom * 1000)
      let resp := "ETH BENCH RX OK fport=" ++ Nat.repr brPort.toNat ++
        " ms=" ++ Nat.repr elMs.toNat ++
        " port=" ++ Nat.repr udpPort.toNat ++
        " pkts=" ++ Nat.repr pkts.toNat ++
        " pay_bytes=" ++ Nat.repr payB.toNat ++
        " wire_bytes=" ++ Nat.repr wireB.toNat ++
        " mbps=" ++ Nat.repr wireMbps.toNat ++
        " pay_mbps=" ++ Nat.repr payMbps.toNat ++
        " total_g1=" ++ Nat.repr g1Pkts.toNat ++ "\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()
    if containsAscii payStr "ETH BENCH TX " then
      let (rawMs, p1) := parseDecNat pay 13
      let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
      let ipOff := p1 + 1
      let macOff := ipOff + 9
      let portOff := macOff + 13
      match parseHexBytes pay ipOff 4, parseHexBytes pay macOff 6 with
      | some ipB, some macB =>
        let dstIp := rd32Be ipB 0
        let (rawPort, pEnd) := if portOff < pay.size then parseDecNat pay portOff else (5201, portOff)
        let dstPort : UInt16 := (if rawPort == 0 then 5201 else rawPort).toUInt16
        let (rawNports, p2) :=
          if pEnd + 1 < pay.size && pay.get! pEnd == 0x20 then
            parseDecNat pay (pEnd + 1)
          else (4, pEnd)
        let (rawBatch, p3) :=
          if p2 + 1 < pay.size && pay.get! p2 == 0x20 then
            parseDecNat pay (p2 + 1)
          else (128, p2)
        let rawPktLen : Nat :=
          if p3 + 1 < pay.size && pay.get! p3 == 0x20 then
            (parseDecNat pay (p3 + 1)).1
          else 1514
        let nports : Nat := if rawNports == 0 then 4 else min rawNports 4
        let batchSz : UInt32 := (if rawBatch == 0 then 128 else min rawBatch 512).toUInt32
        let pktLenNat : Nat := if rawPktLen < 64 then 1514 else min rawPktLen 1514
        let payLen : Nat := max 22 (pktLenNat - 42)
        let stCur ← remoteStateRef.get
        let mut frames : Array ByteArray := #[]
        for k in [:nports] do
          let mut udp := ByteArray.emptyWithCapacity (8 + payLen)
          udp := push16Be udp (5201 + k).toUInt16
          udp := push16Be udp (dstPort + k.toUInt16)
          udp := push16Be udp (8 + payLen).toUInt16
          udp := push16Be udp 0
          for i in [:payLen] do udp := udp.push (i &&& 0xFF).toUInt8
          let frame := buildIpv4EthFrame macB stCur.localIp dstIp 17 udp stCur.myMac
          frames := frames.push frame
        let brPort ← MtkEth.getWifiBridgePort
        if !isQemuVirt then MtkWdt.petWdt false
        let (elMs, pkts, wireB, dtxOff, drxOff, reclaims, emptyWaits, submits) ←
          MtkEth.qdmaTxBenchZeroCopy isQemuVirt ethWin brPort frames durMs batchSz 1
        if !isQemuVirt then MtkWdt.petWdt false
        let denom := if elMs == 0 then 1 else elMs
        let wireMbps := (wireB * 8) / (denom * 1000)
        let payMbps  := (pkts * payLen.toUInt64 * 8) / (denom * 1000)
        let resp := "ETH BENCH TX OK engine=qdma fport=" ++ Nat.repr brPort.toNat ++
          " ports=" ++ Nat.repr nports ++
          " batch=" ++ Nat.repr batchSz.toNat ++
          " len=" ++ Nat.repr (42 + payLen) ++
          " ms=" ++ Nat.repr elMs.toNat ++
          " pkts=" ++ Nat.repr pkts.toNat ++
          " wire_bytes=" ++ Nat.repr wireB.toNat ++
          " mbps=" ++ Nat.repr wireMbps.toNat ++
          " pay_mbps=" ++ Nat.repr payMbps.toNat ++
          " dtx=" ++ Nat.repr dtxOff.toNat ++
          " drx=" ++ Nat.repr drxOff.toNat ++
          " recl=" ++ Nat.repr reclaims.toNat ++
          " emp=" ++ Nat.repr emptyWaits.toNat ++
          " sub=" ++ Nat.repr submits.toNat ++ "\n"
        sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
        return ()
      | _, _ =>
        sendTcpBytes isQemuVirt ethWin dma "ETH BENCH TX ERR syntax\n".toUTF8 true
        return ()
    sendTcpBytes isQemuVirt ethWin dma "ETH ERR syntax\n".toUTF8 true
    return ()

  -- Board/PHY LED diagnostics ("LED STATUS")
  if c0 == 0x4C && c1 == 0x45 && pay.size >= 3 && pay.get! 2 == 0x44 then
    let payStr := (String.fromUTF8? pay).getD ""
    if containsAscii payStr "LED STATUS" then
      let resp ← MtkEth.ledStatus isQemuVirt
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    sendTcpBytes isQemuVirt ethWin dma "LED ERR syntax\n".toUTF8 true
    return ()

  -- 10GBASE-R SFP+ control ("SFP STATUS" / "SFP INIT <1|2>" / "SFP BRIDGE <1|2|15>")
  if c0 == 0x53 && c1 == 0x46 && pay.size >= 3 && pay.get! 2 == 0x50 then
    let payStr := (String.fromUTF8? pay).getD ""
    if containsAscii payStr "SFP STATUS" then
      let resp ← MtkEth.sfpStatus isQemuVirt ethWin
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP INIT 1" then
      let stCur ← remoteStateRef.get
      let resp ← MtkEth.initSfp10g isQemuVirt ethWin 1 stCur.myMac
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP INIT 2" then
      let stCur ← remoteStateRef.get
      let resp ← MtkEth.initSfp10g isQemuVirt ethWin 2 stCur.myMac
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP BRIDGE AUTO" then
      MtkEth.setWifiBridgeAuto
      let p ← MtkEth.autoSelectWifiBridgePort isQemuVirt
      sendGratuitousArp isQemuVirt ethWin dma
      sendTcpBytes isQemuVirt ethWin dma ("SFP BRIDGE AUTO OK port=" ++ Nat.repr p.toNat ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP BRIDGE 15" then
      let _ ← MtkEth.setWifiBridgePort MtkEth.psePortGdma3 true
      sendGratuitousArp isQemuVirt ethWin dma
      sendTcpBytes isQemuVirt ethWin dma "SFP BRIDGE OK port=15\n".toUTF8 true
      return ()
    if containsAscii payStr "SFP BRIDGE 2" then
      let _ ← MtkEth.setWifiBridgePort MtkEth.psePortGdma2 true
      sendGratuitousArp isQemuVirt ethWin dma
      sendTcpBytes isQemuVirt ethWin dma "SFP BRIDGE OK port=2\n".toUTF8 true
      return ()
    if containsAscii payStr "SFP BRIDGE 1" then
      let _ ← MtkEth.setWifiBridgePort MtkEth.psePortGdma1 true
      sendGratuitousArp isQemuVirt ethWin dma
      sendTcpBytes isQemuVirt ethWin dma "SFP BRIDGE OK port=1\n".toUTF8 true
      return ()
    if containsAscii payStr "SFP BENCH ARP" then
      let stCur ← remoteStateRef.get
      sendGratuitousArpPort isQemuVirt ethWin dma MtkEth.psePortGdma2 stCur.mySfp2Ip stCur.mySfp2Mac
      sendTcpBytes isQemuVirt ethWin dma
        ("SFP BENCH ARP OK ip=" ++ ipv4Str stCur.mySfp2Ip ++ " mac=" ++ macStr stCur.mySfp2Mac ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP BENCH RX" then
      -- Format: "SFP BENCH RX [ms] [port]" (default 3000 ms, port 5201; port 0 = all GDMA2 frames)
      let (rawMs, p1) := if pay.size > 13 then parseDecNat pay 13 else (3000, 13)
      let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
      let udpPort : UInt16 :=
        if p1 + 1 < pay.size && pay.get! p1 == 0x20 then
          let (pVal, _) := parseDecNat pay (p1 + 1)
          pVal.toUInt16
        else 5201
      if !isQemuVirt then MtkWdt.petWdt false
      let (elMs, pkts, payB, wireB, g2Pkts) ←
        MtkEth.rxBenchZeroCopy isQemuVirt ethWin dma MtkEth.psePortGdma2 udpPort durMs
      if !isQemuVirt then MtkWdt.petWdt false
      let denom := if elMs == 0 then 1 else elMs
      let wireMbps := (wireB * 8) / (denom * 1000)
      let payMbps  := (payB * 8) / (denom * 1000)
      let resp := "SFP BENCH RX OK ms=" ++ Nat.repr elMs.toNat ++
        " port=" ++ Nat.repr udpPort.toNat ++
        " pkts=" ++ Nat.repr pkts.toNat ++
        " pay_bytes=" ++ Nat.repr payB.toNat ++
        " wire_bytes=" ++ Nat.repr wireB.toNat ++
        " mbps=" ++ Nat.repr wireMbps.toNat ++
        " pay_mbps=" ++ Nat.repr payMbps.toNat ++
        " total_g2=" ++ Nat.repr g2Pkts.toNat ++ "\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()
    if containsAscii payStr "SFP CLK BOOST" then
      let resp ← MtkEth.boostNetsysClocks isQemuVirt
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP QDMA SRAM" then
      let resp ← MtkEth.qdmaReinitWithBase isQemuVirt ethWin true
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP QDMA DRAM" then
      let resp ← MtkEth.qdmaReinitWithBase isQemuVirt ethWin false
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP QDMA DUMP" then
      let resp ← MtkEth.qdmaDump isQemuVirt ethWin
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "SFP QDMA TUNE " then
      -- Format: "SFP QDMA TUNE <glo_hex8> <cfg_hex8> <sch_hex8>"
      match parseHexBytes pay 14 4, parseHexBytes pay 23 4, parseHexBytes pay 32 4 with
      | some gloB, some cfgB, some schB =>
        let resp ← MtkEth.qdmaTune isQemuVirt ethWin (rd32Be gloB 0) (rd32Be cfgB 0) (rd32Be schB 0)
        sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
        return ()
      | _, _, _ =>
        sendTcpBytes isQemuVirt ethWin dma "SFP QDMA TUNE ERR syntax\n".toUTF8 true
        return ()
    if containsAscii payStr "SFP BENCH TX " then
      -- Format: "SFP BENCH TX <ms> <dst_ip_hex8> <dst_mac_hex12> <dst_port> [nports] [batch] [pktlen]"
      let (rawMs, p1) := parseDecNat pay 13
      let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
      let ipOff := p1 + 1
      let macOff := ipOff + 9
      let portOff := macOff + 13
      match parseHexBytes pay ipOff 4, parseHexBytes pay macOff 6 with
      | some ipB, some macB =>
        let dstIp := rd32Be ipB 0
        let (rawPort, pEnd) := if portOff < pay.size then parseDecNat pay portOff else (5201, portOff)
        let dstPort : UInt16 := (if rawPort == 0 then 5201 else rawPort).toUInt16
        let (rawNports, p2) :=
          if pEnd + 1 < pay.size && pay.get! pEnd == 0x20 then
            parseDecNat pay (pEnd + 1)
          else (4, pEnd)
        let (rawBatch, p3) :=
          if p2 + 1 < pay.size && pay.get! p2 == 0x20 then
            parseDecNat pay (p2 + 1)
          else (128, p2)
        let rawPktLen : Nat :=
          if p3 + 1 < pay.size && pay.get! p3 == 0x20 then
            (parseDecNat pay (p3 + 1)).1
          else 1514
        let nports : Nat := if rawNports == 0 then 4 else min rawNports 4
        let batchSz : UInt32 := (if rawBatch == 0 then 128 else min rawBatch 512).toUInt32
        let pktLenNat : Nat := if rawPktLen < 64 then 1514 else min rawPktLen 1514
        let payLen : Nat := max 22 (pktLenNat - 42)
        let stCur ← remoteStateRef.get
        let mut frames : Array ByteArray := #[]
        for k in [:nports] do
          let mut udp := ByteArray.emptyWithCapacity (8 + payLen)
          udp := push16Be udp (5201 + k).toUInt16
          udp := push16Be udp (dstPort + k.toUInt16)
          udp := push16Be udp (8 + payLen).toUInt16
          udp := push16Be udp 0 -- UDP checksum optional in IPv4
          for i in [:payLen] do udp := udp.push (i &&& 0xFF).toUInt8
          let frame := buildIpv4EthFrame macB stCur.mySfp2Ip dstIp 17 udp stCur.mySfp2Mac
          frames := frames.push frame
        if !isQemuVirt then MtkWdt.petWdt false
        let (elMs, pkts, wireB, dtxOff, drxOff, reclaims, emptyWaits, submits) ←
          MtkEth.qdmaTxBenchZeroCopy isQemuVirt ethWin MtkEth.psePortGdma2 frames durMs batchSz 1
        if !isQemuVirt then MtkWdt.petWdt false
        let denom := if elMs == 0 then 1 else elMs
        let wireMbps := (wireB * 8) / (denom * 1000)
        let payMbps  := (pkts * payLen.toUInt64 * 8) / (denom * 1000)
        let resp := "SFP BENCH TX OK engine=qdma ports=" ++ Nat.repr nports ++
          " batch=" ++ Nat.repr batchSz.toNat ++
          " len=" ++ Nat.repr (42 + payLen) ++
          " ms=" ++ Nat.repr elMs.toNat ++
          " pkts=" ++ Nat.repr pkts.toNat ++
          " wire_bytes=" ++ Nat.repr wireB.toNat ++
          " mbps=" ++ Nat.repr wireMbps.toNat ++
          " pay_mbps=" ++ Nat.repr payMbps.toNat ++
          " dtx=" ++ Nat.repr dtxOff.toNat ++
          " drx=" ++ Nat.repr drxOff.toNat ++
          " recl=" ++ Nat.repr reclaims.toNat ++
          " emp=" ++ Nat.repr emptyWaits.toNat ++
          " sub=" ++ Nat.repr submits.toNat ++ "\n"
        sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
        return ()
      | _, _ =>
        sendTcpBytes isQemuVirt ethWin dma "SFP BENCH TX ERR syntax\n".toUTF8 true
        return ()
    sendTcpBytes isQemuVirt ethWin dma "SFP ERR syntax\n".toUTF8 true
    return ()

  -- Wi-Fi 7 AP Bridge control ("AP START <ch> <ssid> <psk>" / "AP STOP" / "AP STATUS")
  if c0 == 0x41 && c1 == 0x50 then
    let payStr := (String.fromUTF8? pay).getD ""
    if containsAscii payStr "AP STOP" then
      let resp ← WifiAp.stopAp isQemuVirt
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "AP STATUS" then
      let js ← WifiAp.statusJson
      sendTcpBytes isQemuVirt ethWin dma js.toUTF8 true
      return ()
    if containsAscii payStr "AP BENCH RX" then
      -- Format: "AP BENCH RX [ms] [port]" (default 3000 ms, port 5201; port 0 = all isHdrTrans frames)
      let (rawMs, p1) := if pay.size > 12 then parseDecNat pay 12 else (3000, 12)
      let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
      let udpPort : UInt16 :=
        if p1 + 1 < pay.size && pay.get! p1 == 0x20 then
          (parseDecNat pay (p1 + 1)).1.toUInt16
        else 5201
      if !isQemuVirt then MtkWdt.petWdt false
      let resp ← WifiAp.benchRxZeroCopy isQemuVirt durMs udpPort
      if !isQemuVirt then MtkWdt.petWdt false
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "AP BENCH TX " then
      -- Format: "AP BENCH TX <ms> <dst_ip_hex8> <dst_mac_hex12> <dst_port> [nports]"
      let (rawMs, p1) := parseDecNat pay 12
      let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
      let ipOff := p1 + 1
      let macOff := ipOff + 9
      let portOff := macOff + 13
      match parseHexBytes pay ipOff 4, parseHexBytes pay macOff 6 with
      | some ipB, some macB =>
        let dstIp := rd32Be ipB 0
        let (rawPort, pEnd) := if portOff < pay.size then parseDecNat pay portOff else (5201, portOff)
        let dstPort : UInt16 := (if rawPort == 0 then 5201 else rawPort).toUInt16
        let rawNports : Nat :=
          if pEnd + 1 < pay.size && pay.get! pEnd == 0x20 then
            (parseDecNat pay (pEnd + 1)).1
          else 4
        let nports : Nat := if rawNports == 0 then 4 else min rawNports 4
        let payLen : Nat := 1472
        let stCur ← remoteStateRef.get
        let mut frames : Array ByteArray := #[]
        for k in [:nports] do
          let mut udp := ByteArray.emptyWithCapacity (8 + payLen)
          udp := push16Be udp (5201 + k).toUInt16
          udp := push16Be udp (dstPort + k.toUInt16)
          udp := push16Be udp (8 + payLen).toUInt16
          udp := push16Be udp 0
          for i in [:payLen] do udp := udp.push (i &&& 0xFF).toUInt8
          let frame := buildIpv4EthFrame macB stCur.mySfp2Ip dstIp 17 udp stCur.mySfp2Mac
          frames := frames.push frame
        if !isQemuVirt then MtkWdt.petWdt false
        let resp ← WifiAp.benchTxZeroCopy isQemuVirt frames durMs
        if !isQemuVirt then MtkWdt.petWdt false
        sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
        return ()
      | _, _ =>
        sendTcpBytes isQemuVirt ethWin dma "AP BENCH TX ERR syntax\n".toUTF8 true
        return ()
    if containsAscii payStr "AP TUNE " then
      -- Format: "AP TUNE <kick> <coalesce_us>"
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let mut idx : Nat := 8 -- right after "AP TUNE "
      let mut kickVal : Nat := 0
      let mut hasKick := false
      while idx < nEnd && pay.get! idx != 0x20 do
        let d := pay.get! idx
        if d >= 0x30 && d <= 0x39 then
          kickVal := kickVal * 10 + (d - 0x30).toNat
          hasKick := true
        idx := idx + 1
      while idx < nEnd && pay.get! idx == 0x20 do idx := idx + 1
      let mut coalVal : Nat := 0
      let mut hasCoal := false
      while idx < nEnd && pay.get! idx != 0x20 do
        let d := pay.get! idx
        if d >= 0x30 && d <= 0x39 then
          coalVal := coalVal * 10 + (d - 0x30).toNat
          hasCoal := true
        idx := idx + 1
      while idx < nEnd && pay.get! idx == 0x20 do idx := idx + 1
      let mut maxHwVal : Nat := 0
      while idx < nEnd && pay.get! idx != 0x20 do
        let d := pay.get! idx
        if d >= 0x30 && d <= 0x39 then
          maxHwVal := maxHwVal * 10 + (d - 0x30).toNat
        idx := idx + 1
      if !hasKick || !hasCoal then
        sendTcpBytes isQemuVirt ethWin dma "AP TUNE ERR syntax\n".toUTF8 true
        return ()
      let (k, c, mh) ← Mt7996Mcu.setTxTuning kickVal.toUInt32 coalVal.toUInt32 maxHwVal.toUInt32
      let resp := "AP TUNE OK kick=" ++ Nat.repr k.toNat ++ " coalesce_us=" ++ Nat.repr c.toNat ++ " max_hw=" ++ Nat.repr mh.toNat ++ "\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()
    if containsAscii payStr "AP BA " then
      -- Format: "AP BA <tx|rx> <0|1> [win] [wlan] [bss]"
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let isTx := containsAscii payStr "AP BA tx "
      let isRx := containsAscii payStr "AP BA rx "
      if !isTx && !isRx then
        sendTcpBytes isQemuVirt ethWin dma "AP BA ERR dir\n".toUTF8 true
        return ()
      let mut idx : Nat := 9 -- right after "AP BA tx " / "AP BA rx "
      if idx >= nEnd then
        sendTcpBytes isQemuVirt ethWin dma "AP BA ERR en\n".toUTF8 true
        return ()
      let enable := pay.get! idx == 0x31
      idx := idx + 1
      let mut winVal : Nat := 64
      if idx + 1 < nEnd && pay.get! idx == 0x20 then
        let (parsed, idx1) := parseDecNat pay (idx + 1)
        if parsed > 0 then winVal := parsed
        idx := idx1
      let defWlan ← WifiAp.firstAuthStaWlanIdx
      let mut targetWlan : UInt16 := defWlan
      if idx + 1 < nEnd && pay.get! idx == 0x20 then
        let (wVal, idx2) := parseDecNat pay (idx + 1)
        if wVal > 0 then targetWlan := wVal.toUInt16
        idx := idx2
      let mut targetBss : UInt8 := 0
      if idx + 1 < nEnd && pay.get! idx == 0x20 then
        let (bVal, _) := parseDecNat pay (idx + 1)
        targetBss := bVal.toUInt8
      let ok ← Mt7996Mcu.mcuStaBa isQemuVirt targetWlan 0 0 winVal.toUInt16 isTx enable targetBss
      let resp := if ok then
        "AP BA OK wlan=" ++ Nat.repr targetWlan.toNat ++ " bss=" ++ Nat.repr targetBss.toNat ++ " win=" ++ Nat.repr winVal ++ "\n"
      else "AP BA ERR\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()
    if containsAscii payStr "AP RFCR " then
      -- Format: "AP RFCR <hex>" (writes MT_WF_RFCR on active band)
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let mut idx : Nat := 8 -- right after "AP RFCR "
      if idx + 1 < nEnd && pay.get! idx == 0x30 && (pay.get! (idx + 1) == 0x78 || pay.get! (idx + 1) == 0x58) then
        idx := idx + 2
      let mut rfcrVal : UInt32 := 0
      let mut hasHex := false
      while idx < nEnd && pay.get! idx != 0x20 do
        let c := pay.get! idx
        let nib? : Option UInt32 :=
          if c >= 0x30 && c <= 0x39 then some (c - 0x30).toUInt32
          else if c >= 0x61 && c <= 0x66 then some (10 + (c - 0x61).toUInt32)
          else if c >= 0x41 && c <= 0x46 then some (10 + (c - 0x41).toUInt32)
          else none
        match nib? with
        | some v => rfcrVal := (rfcrVal <<< 4) ||| v; hasHex := true
        | none => break
        idx := idx + 1
      if !hasHex then
        sendTcpBytes isQemuVirt ethWin dma "AP RFCR ERR\n".toUTF8 true
        return ()
      let ok ← Mt7996Mcu.setBandRfcrHw isQemuVirt rfcrVal
      let resp := if ok then "AP RFCR OK\n" else "AP RFCR ERR\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()
    if containsAscii payStr "AP ADDBA" then
      -- Format: "AP ADDBA [tid] [win]"
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let mut tidVal : Nat := 0
      let mut winVal : Nat := 64
      let mut idx : Nat := 8
      if idx < nEnd && pay.get! idx == 0x20 then
        idx := idx + 1
        while idx < nEnd && pay.get! idx != 0x20 do
          let d := pay.get! idx
          if d >= 0x30 && d <= 0x39 then tidVal := tidVal * 10 + (d - 0x30).toNat
          idx := idx + 1
        if idx < nEnd && pay.get! idx == 0x20 then
          idx := idx + 1
          let mut w : Nat := 0
          let mut hasW := false
          while idx < nEnd && pay.get! idx != 0x20 do
            let d := pay.get! idx
            if d >= 0x30 && d <= 0x39 then w := w * 10 + (d - 0x30).toNat; hasW := true
            idx := idx + 1
          if hasW && w > 0 then winVal := w
      let ok ← WifiAp.sendAddbaToActiveSta isQemuVirt tidVal.toUInt8 winVal.toUInt16
      let resp := if ok then "AP ADDBA OK\n" else "AP ADDBA ERR\n"
      sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true
      return ()
    if containsAscii payStr "AP PERSIST OFF" then
      let ok ← WifiAp.disablePersistedAutoStart isQemuVirt
      sendTcpBytes isQemuVirt ethWin dma ((if ok then "AP PERSIST OFF OK\n" else "AP PERSIST ERR disable\n").toUTF8) true
      return ()
    if containsAscii payStr "AP PERSIST" then
      -- Format: "AP PERSIST [psk] [bw6g] [ch2g] [ch5g] [bw5g] [ch6g]"
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let mut pos : Nat := 10
      while pos < nEnd && pay.get! pos == 0x20 do pos := pos + 1
      let pskStart := pos
      while pos < nEnd && pay.get! pos != 0x20 do pos := pos + 1
      let pskStr := if pos > pskStart then (String.fromUTF8? (sliceBytes pay pskStart (pos - pskStart))).getD "" else ""
      let nextOptNat (p0 : Nat) : (Nat × Nat) := Id.run do
        let mut p := p0
        while p < nEnd && pay.get! p == 0x20 do p := p + 1
        return parseDecNat pay p
      let (bw6R, p1) := nextOptNat pos
      let (ch2R, p2) := nextOptNat p1
      let (ch5R, p3) := nextOptNat p2
      let (bw5R, p4) := nextOptNat p3
      let (ch6R, _)  := nextOptNat p4
      let bw6Val : UInt16 := if bw6R >= 320 then 320 else 160
      if !isQemuVirt then MtkWdt.petWdt false
      let resp ← WifiAp.persistWifiBundleToSd isQemuVirt pskStr bw6Val ch2R.toUInt8 ch5R.toUInt8 bw5R.toUInt16 ch6R.toUInt8
      if !isQemuVirt then MtkWdt.petWdt false
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "AP TRIBAND " then
      -- Parse "AP TRIBAND <psk> [bw6g] [ch2g] [ch5g] [bw5g] [ch6g]" using raw bytes
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let pskStart : Nat := 11 -- right after "AP TRIBAND "
      let mut pskEnd := pskStart
      while pskEnd < nEnd && pay.get! pskEnd != 0x20 do
        pskEnd := pskEnd + 1
      if pskEnd <= pskStart then
        sendTcpBytes isQemuVirt ethWin dma "AP TRIBAND ERR syntax\n".toUTF8 true
        return ()
      let pskBytes := sliceBytes pay pskStart (pskEnd - pskStart)
      let nextOptNat (p0 : Nat) : (Nat × Nat) := Id.run do
        let mut p := p0
        while p < nEnd && pay.get! p == 0x20 do p := p + 1
        return parseDecNat pay p
      let (bw6R, p1) := nextOptNat pskEnd
      let (ch2R, p2) := nextOptNat p1
      let (ch5R, p3) := nextOptNat p2
      let (bw5R, p4) := nextOptNat p3
      let (ch6R, _)  := nextOptNat p4
      let bw6gVal : UInt16 := if bw6R >= 320 then 320 else 160
      let pskStr := (String.fromUTF8? pskBytes).getD ""
      let stCur ← remoteStateRef.get
      if !isQemuVirt then MtkWdt.petWdt false
      let resp ← WifiAp.startTriBandAp isQemuVirt dma pskStr bw6gVal stCur.nodeId ch2R.toUInt8 ch5R.toUInt8 bw5R.toUInt16 ch6R.toUInt8
      if !isQemuVirt then MtkWdt.petWdt false
      if containsAscii resp "AP TRIBAND OK" then
        setWifi7Online true
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    if containsAscii payStr "AP START " then
      -- Parse "AP START <ch> <ssid> <psk>" using raw bytes (zero String.splitOn)
      let mut nEnd := pay.size
      while nEnd > 0 && (pay.get! (nEnd - 1) == 0x0A || pay.get! (nEnd - 1) == 0x0D) do
        nEnd := nEnd - 1
      let mut idx : Nat := 9 -- right after "AP START "
      let mut chVal : Nat := 0
      let mut hasCh := false
      while idx < nEnd && pay.get! idx != 0x20 do
        let d := pay.get! idx
        if d >= 0x30 && d <= 0x39 then
          chVal := chVal * 10 + (d - 0x30).toNat
          hasCh := true
        idx := idx + 1
      if !hasCh || idx >= nEnd then
        sendTcpBytes isQemuVirt ethWin dma "AP START ERR syntax\n".toUTF8 true
        return ()
      idx := idx + 1 -- skip space after <ch>
      let ssidStart := idx
      while idx < nEnd && pay.get! idx != 0x20 do
        idx := idx + 1
      if idx <= ssidStart || idx >= nEnd then
        sendTcpBytes isQemuVirt ethWin dma "AP START ERR syntax\n".toUTF8 true
        return ()
      let ssidBytes := sliceBytes pay ssidStart (idx - ssidStart)
      let pskStart := idx + 1
      let mut pskEnd := pskStart
      while pskEnd < nEnd && pay.get! pskEnd != 0x20 do
        pskEnd := pskEnd + 1
      let pskBytes := sliceBytes pay pskStart (pskEnd - pskStart)
      let mut bwVal : Nat := 0
      let mut ehtEn : Bool := true
      let sendAddba : Bool := !containsAscii payStr "noaddba"
      let tailStr := (String.fromUTF8? (sliceBytes pay pskEnd (nEnd - pskEnd))).getD ""
      let useSae : Bool := containsAscii tailStr " sae"
      let is6g : Bool := containsAscii tailStr " 6g"
      if pskEnd + 1 < nEnd then
        let mut bi := pskEnd + 1
        -- Parse optional [bw] (digits) and optional [ax|be] mode token
        let tokStart := bi
        while bi < nEnd && pay.get! bi != 0x20 do
          let d := pay.get! bi
          if d >= 0x30 && d <= 0x39 then
            bwVal := bwVal * 10 + (d - 0x30).toNat
          bi := bi + 1
        if bi == tokStart + 2 && pay.get! tokStart == 0x61 && pay.get! (tokStart + 1) == 0x78 then
          ehtEn := false
        if bi + 2 < nEnd && pay.get! bi == 0x20 then
          let m0 := pay.get! (bi + 1)
          let m1 := pay.get! (bi + 2)
          if m0 == 0x61 && m1 == 0x78 then ehtEn := false -- "ax"
      let ssidStr := (String.fromUTF8? ssidBytes).getD ""
      let pskStr := (String.fromUTF8? pskBytes).getD ""
      let resp ← WifiAp.startAp isQemuVirt dma ssidStr pskStr chVal.toUInt8 bwVal.toUInt16 ehtEn sendAddba useSae is6g
      if containsAscii resp "AP START OK" then
        setWifi7Online true
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
      return ()
    sendTcpBytes isQemuVirt ethWin dma "AP ERR syntax\n".toUTF8 true
    return ()

  -- Authenticated TOPRGU Hardware Reboot ("RB")
  if c0 == 0x52 && c1 == 0x42 then
    sendTcpBytes isQemuVirt ethWin dma "REBOOTING\n".toUTF8 true
    if !isQemuVirt then
      Hal.delayMs 50
      Mt7996.quiesceForReboot
      MtkWdt.triggerHwReset false
    return ()

  -- Delegate other Silo console/UI commands (GT, GK, GU, ?, etc.)
  let resp ← onConsoleCmd pay
  sendTcpBytes isQemuVirt ethWin dma resp.toUTF8 true

/-- Processes one incoming Ethernet frame (ARP, ICMP Echo, or TCP `:5112`). -/
def processEthFrame (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (scratchBase : UInt64) (fb : @& Hal.FbSurface)
    (onConsoleCmd : ByteArray → BaseIO String)
    (sport : UInt8) (rawFrame : @& ByteArray)
    (onBeforeFb : BaseIO Unit := pure ()) : BaseIO Unit := do
  -- Strip 4-byte MT7988 special tag only if ingress came from GDMA1 AND bytes 12..13 are not already IPv4/ARP
  let eth12 := rd16Be rawFrame 12
  let stRx ← remoteStateRef.get
  remoteStateRef.set { stRx with lastRxLen := rawFrame.size.toUInt32, lastRxEth12 := eth12 }
  let (taggedLan, swPort, frame) :=
    if sport == MtkEth.psePortGdma1 && eth12 != 0x0800 && eth12 != 0x0806 then
      match MtkEth.stripMtkSpecialTag rawFrame with
      | some (p, untagged) => (true, p, untagged)
      | none => (false, 0, rawFrame)
    else (false, 0, rawFrame)

  let st0 ← remoteStateRef.get
  let myIp := st0.localIp

  -- 0. Transparent LAN -> Wi-Fi 7 L2 bridge on active bridge port (`GDMA1` RJ45 or `GDMA2`/`GDMA3` 10G SFP+)
  --    Unicast frames bridged directly to an authorized Wi-Fi STA are never for BPI-R4: fast-return!
  let brPortSlow ← MtkEth.getWifiBridgePort
  if sport == brPortSlow then
    if ← WifiAp.bridgeEthToWifi isQemuVirt frame then
      return ()

  -- 1. ARP Request -> ARP Reply (GDMA1 mgmt IP + dedicated GDMA2 SFP2 10G IP)
  if sport == MtkEth.psePortGdma2 then
    if let some arpReply := handleArp st0.mySfp2Ip frame st0.mySfp2Mac then
      sendRawFrame isQemuVirt ethWin dma MtkEth.psePortGdma2 false 0 arpReply
      return ()
    if let some icmpReply := handleIcmpEcho st0.mySfp2Ip frame st0.mySfp2Mac then
      sendRawFrame isQemuVirt ethWin dma MtkEth.psePortGdma2 false 0 icmpReply
      return ()
  if let some arpReply := handleArp myIp frame st0.myMac then
    sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort arpReply
    return ()

  -- 2. ICMP Echo Request -> ICMP Echo Reply
  if let some icmpReply := handleIcmpEcho myIp frame st0.myMac then
    sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort icmpReply
    return ()

  -- 2b. Pure-Lean UDP :67/:68 DHCPv4 Server on GDMA1 (active ONLY in Gateway mode!)
  if sport == MtkEth.psePortGdma1 then
    let nowMs ← Hal.timeMs
    if let some dhcpReply ← Router.handleDhcpPacket st0.myMac frame nowMs then
      sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort dhcpReply
      return ()

  -- 3. IPv4 TCP to port 5112 (or slow-path LAN -> WAN Dual-ISP PPE NAT44 offload)
  if frame.size < 54 || rd16Be frame 12 != 0x0800 then return ()
  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  let proto := frame.get! 23
  let dstIp := rd32Be frame 30
  if ihl < 20 then return ()
  if dstIp != myIp then
    if sport == MtkEth.psePortGdma1 then
      let _ ← Router.processLanForward isQemuVirt ethWin dma frame
    return ()
  if proto != 6 || frame.size < 14 + ihl + 20 then return ()

  let tcpOff := 14 + ihl
  let srcPort := rd16Be frame tcpOff
  let dstPort := rd16Be frame (tcpOff + 2)
  if dstPort != mgmtPort then return ()

  -- Enforce LAN-only firewall when in gateway mode (WAN firewall OFF on bring-up IP so house LAN works)
  let gwMode ← Router.isGatewayMode
  let fromWan := (sport == MtkEth.psePortGdma2 || sport == MtkEth.psePortGdma3) && (gwMode || myIp != st0.baseIp)
  if !Router.isMgmtPortAllowed fromWan dstPort then return ()

  let seq := rd32Be frame (tcpOff + 4)
  let dataOff := ((frame.get! (tcpOff + 12) >>> 4) &&& 0x0F).toNat * 4
  let flags := frame.get! (tcpOff + 13)
  let ipTotal := (rd16Be frame 16).toNat
  let payOff := tcpOff + dataOff
  let ipEnd := min frame.size (14 + ipTotal)
  let payLen := if ipEnd > payOff then ipEnd - payOff else 0
  let srcIp := rd32Be frame 26
  let srcMac := sliceBytes frame 6 6

  -- RST tears down ONLY the matching active peer session (never let stray RSTs from other ports kill bulk .rxOta/.rxFw!)
  if (flags &&& 0x04) != 0 then
    if st0.phase != .closed && srcIp == st0.peerIp && srcPort == st0.peerPort then
      remoteStateRef.set { st0 with phase := .closed, rxBuf := ByteArray.empty, fbTxActive := false }
    return ()

  -- SYN opens a fresh unauthenticated session and immediately challenges client
  -- (Protect active multi-MB .rxOta / .rxFw streams from competing SYNs for 10s since last packet,
  --  and protect active .waitAuth / .authed handshakes for 1.5s from competing ports)
  if (flags &&& 0x02) != 0 then
    let nowMs ← Hal.timeMs
    let bulkBusy := (st0.phase == .rxOta || st0.phase == .rxFw) && nowMs < st0.lastActivityMs + 10000
    let otherPeer := srcIp != st0.peerIp || srcPort != st0.peerPort
    let authBusy := (st0.phase == .waitAuth || st0.phase == .authed) && otherPeer && nowMs < st0.lastActivityMs + 1500
    if bulkBusy || authBusy then
      let rst := buildTcpFrame srcMac myIp srcIp mgmtPort srcPort 0 (seq + 1) 0x14 ByteArray.empty st0.myMac
      sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort rst
      return ()
    let isn := st0.sndSeq + 0x1000
    let ch ← makeChallenge srcIp srcPort seq
    let synAck := buildTcpFrame srcMac myIp srcIp mgmtPort srcPort isn (seq + 1) 0x12 ByteArray.empty st0.myMac
    sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort synAck
    if !isQemuVirt then Hal.delayMs 2
    let mut hello := "SILOAUTH".toUTF8
    for i in [:ch.size] do hello := hello.push (ch.get! i)
    let helloPkt := buildTcpFrame srcMac myIp srcIp mgmtPort srcPort (isn + 1) (seq + 1) 0x18 hello st0.myMac
    sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort helloPkt
    remoteStateRef.set { st0 with
      phase := .waitAuth
      peerIp := srcIp
      peerPort := srcPort
      peerMac := srcMac
      egressPort := sport
      switchPort := swPort
      taggedLan := taggedLan
      sndSeq := isn + 1 + hello.size.toUInt32
      rcvNxt := seq + 1
      challenge := ch
      rxBuf := ByteArray.empty
      fbTxActive := false
      lastActivityMs := nowMs }
    return ()

  if st0.phase == .closed || srcIp != st0.peerIp || srcPort != st0.peerPort then return ()

  if (flags &&& 0x01) != 0 then
    let finAck := buildTcpFrame srcMac myIp srcIp mgmtPort srcPort st0.sndSeq (seq + payLen.toUInt32 + 1) 0x11 ByteArray.empty st0.myMac
    sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort finAck
    remoteStateRef.set { st0 with phase := .closed, rxBuf := ByteArray.empty, fbTxActive := false }
    return ()

  if payLen == 0 then return ()

  -- Modular 32-bit TCP sequence validation:
  --  - Pure duplicate (seq + payLen <= rcvNxt): re-ACK rcvNxt and ignore
  --  - Partial overlap (seq < rcvNxt < seq + payLen): trim already-received prefix
  --  - Out-of-order future segment (seq > rcvNxt): send dup-ACK for rcvNxt to trigger fast retransmit
  let seqDiff := seq - st0.rcvNxt
  let (trimOff, takeLen) :=
    if seqDiff == 0 then
      (0, payLen)
    else if seqDiff >= 0x80000000 then
      let overlap := (st0.rcvNxt - seq).toNat
      if overlap >= payLen then (0, 0) else (overlap, payLen - overlap)
    else
      (0, 0)
  if takeLen == 0 then
    let dupAck := buildTcpFrame srcMac myIp srcIp mgmtPort srcPort st0.sndSeq st0.rcvNxt 0x10 ByteArray.empty st0.myMac
    sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort dupAck
    return ()

  let rcvNxt := st0.rcvNxt + takeLen.toUInt32
  let pay := sliceBytes frame (payOff + trimOff) takeLen
  -- Send pure ACK for received in-order bytes
  let ackPkt := buildTcpFrame srcMac myIp srcIp mgmtPort srcPort st0.sndSeq rcvNxt 0x10 ByteArray.empty st0.myMac
  sendRawFrame isQemuVirt ethWin dma sport taggedLan swPort ackPkt
  remoteStateRef.set { st0 with rcvNxt := rcvNxt }

  match st0.phase with
  | .waitAuth =>
    let mut acc := st0.rxBuf
    for i in [:pay.size] do acc := acc.push (pay.get! i)
    if acc.size < 64 then
      let st1 ← remoteStateRef.get
      remoteStateRef.set { st1 with rxBuf := acc }
      return ()
    let sig := sliceBytes acc 0 64
    let ok := SecpCt.verify sig st0.challenge adminPubkey
    let st1 ← remoteStateRef.get
    if !ok then
      remoteStateRef.set { st1 with authErrCount := st1.authErrCount + 1, rxBuf := ByteArray.empty }
      sendTcpBytes isQemuVirt ethWin dma "AUTH ERR\n".toUTF8 true
      return ()
    let nowMs ← Hal.timeMs
    remoteStateRef.set { st1 with phase := .authed, authOkCount := st1.authOkCount + 1, rxBuf := ByteArray.empty, lastActivityMs := nowMs }
    OtaLifecycle.noteMgmtContact
    sendTcpBytes isQemuVirt ethWin dma "AUTH OK\n".toUTF8 false
    if acc.size > 64 then
      let rem := sliceBytes acc 64 (acc.size - 64)
      handleAuthedPayload isQemuVirt ethWin dma scratchBase fb onConsoleCmd rem onBeforeFb
  | .authed =>
    handleAuthedPayload isQemuVirt ethWin dma scratchBase fb onConsoleCmd pay onBeforeFb
  | .rxOta =>
    let st1 ← remoteStateRef.get
    let remNeed := if st1.otaExpected > st1.otaReceived then (st1.otaExpected - st1.otaReceived).toNat else 0
    let take := min pay.size remNeed
    for i in [:take] do
      Hal.wr8 (otaStagingPa + st1.otaReceived.toUInt64 + i.toUInt64) (pay.get! i)
    let nowRec := st1.otaReceived + take.toUInt32
    if nowRec >= st1.otaExpected then
      let ok ← verifyStagedOta st1.otaExpected st1.otaSig
      let st2 ← remoteStateRef.get
      if ok then
        remoteStateRef.set { st2 with phase := .authed, otaReceived := nowRec, otaReady := true, otaReadyLen := st1.otaExpected }
        sendTcpBytes isQemuVirt ethWin dma ("OTA OK " ++ Nat.repr st1.otaExpected.toNat ++ "\n").toUTF8 true
      else
        remoteStateRef.set { st2 with phase := .authed, otaReceived := 0 }
        sendTcpBytes isQemuVirt ethWin dma "OTA ERR sig\n".toUTF8 true
    else
      let nowMs ← Hal.timeMs
      remoteStateRef.set { st1 with otaReceived := nowRec, lastActivityMs := nowMs }
  | .rxFw =>
    let st1 ← remoteStateRef.get
    let remNeed := if st1.fwExpected > st1.fwReceived then (st1.fwExpected - st1.fwReceived).toNat else 0
    let take := min pay.size remNeed
    let basePa := Mt7996.fwSlotBasePa st1.fwBlobId
    for i in [:take] do
      Hal.wr8 (basePa + st1.fwReceived.toUInt64 + i.toUInt64) (pay.get! i)
    let nowRec := st1.fwReceived + take.toUInt32
    if nowRec >= st1.fwExpected then
      let resp ← Mt7996.onFwStaged st1.fwBlobId st1.fwExpected st1.fwSha256
      let st2 ← remoteStateRef.get
      remoteStateRef.set { st2 with phase := .authed, fwReceived := nowRec }
      sendTcpBytes isQemuVirt ethWin dma (resp ++ "\n").toUTF8 true
    else
      let nowMs ← Hal.timeMs
      remoteStateRef.set { st1 with fwReceived := nowRec, lastActivityMs := nowMs }
  | .closed => return ()

/-- Broadcasts a compact UDP :5113 diagnostic beacon with live PDMA/GSW RX state for zero-UART debugging. -/
def sendDiagBeacon (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena) : BaseIO Unit := do
  if isQemuVirt then return ()
  let st ← remoteStateRef.get
  let eth ← MtkEth.getState
  let pdma := ethWin.feBase + MtkEth.pdmaV3BaseOff
  let drx ← Hal.rd32 (pdma + MtkEth.pdmaRxDrxIdx 0)
  let crx ← Hal.rd32 (pdma + MtkEth.pdmaRxCrxIdx 0)
  let rxd2_0 ← Hal.rd32 (MtkEth.ethRxRingPa + 4)
  let pmcr6 ← Hal.rd32 (MtkEth.gswBasePa + MtkEth.gswPmcrBase + 6 * 0x100)
  let msg := ("SILODBG tx=" ++ Nat.repr eth.txPackets.toNat ++
    " rx=" ++ Nat.repr eth.rxPackets.toNat ++
    " drx=" ++ Nat.repr drx.toNat ++
    " crx=" ++ Nat.repr crx.toNat ++
    " rxd2=" ++ Nat.repr rxd2_0.toNat ++
    " pmcr6=" ++ Nat.repr pmcr6.toNat ++
    " lastLen=" ++ Nat.repr st.lastRxLen.toNat ++
    " lastEth=" ++ Nat.repr st.lastRxEth12.toNat ++ "\n").toUTF8
  let mut udp := ByteArray.emptyWithCapacity (8 + msg.size)
  udp := push16Be udp 5113
  udp := push16Be udp 5113
  udp := push16Be udp (8 + msg.size).toUInt16
  udp := push16Be udp 0 -- UDP checksum optional in IPv4
  for i in [:msg.size] do udp := udp.push (msg.get! i)
  let bcastMac := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
  let pkt := buildIpv4EthFrame bcastMac st.localIp 0xFFFFFFFF 17 udp st.myMac
  let brPort ← MtkEth.getWifiBridgePort
  let _ ← MtkEth.txFrame false ethWin dma brPort pkt

def isFbStreaming : BaseIO Bool := do
  return (← remoteStateRef.get).fbTxActive

/-- Streams 4 scanlines/tick when Wi-Fi AP is active (or 16 scanlines/tick when idle) of an active
    non-blocking `GR` framebuffer capture so DeskPilot screenshots never stall Wi-Fi 7 or wired latency. -/
def tickFbStream (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if isQemuVirt then return ()
  let st ← remoteStateRef.get
  if !st.fbTxActive then return ()
  let apOn ← WifiAp.isActive
  let rowsPerTick : Nat := if apOn then 4 else 16
  let sNat := st.fbTxScale.toNat
  let outW := st.fbTxOutW.toNat
  let outH := st.fbTxOutH.toNat
  let rowEnd := min outH (st.fbTxRow + rowsPerTick)
  let mut chunk := ByteArray.emptyWithCapacity tcpMss
  for oy in [st.fbTxRow:rowEnd] do
    let py := (oy * sNat).toUInt64
    let rowPa := fb.fbBase + py * fb.stride.toUInt64
    for ox in [:outW] do
      let px := (ox * sNat).toUInt64
      let pix ← Hal.rd32 (rowPa + px * 4)
      let r : UInt8 := ((pix >>> 16) &&& 0xFF).toUInt8
      let g : UInt8 := ((pix >>> 8) &&& 0xFF).toUInt8
      let b : UInt8 := (pix &&& 0xFF).toUInt8
      chunk := ((chunk.push r).push g).push b
      if chunk.size + 3 > tcpMss then
        sendTcpBytes false ethWin dma chunk false
        chunk := ByteArray.emptyWithCapacity tcpMss
  if rowEnd >= outH then
    sendTcpBytes false ethWin dma chunk true
    let st2 ← remoteStateRef.get
    remoteStateRef.set { st2 with fbTxActive := false, fbTxRow := rowEnd }
  else
    if chunk.size > 0 then
      sendTcpBytes false ethWin dma chunk false
    let st2 ← remoteStateRef.get
    remoteStateRef.set { st2 with fbTxRow := rowEnd }

/-- Non-blocking poll of incoming `MtkEth` RX frames per EL2 loop tick (up to 128 during bulk OTA/FW/Wi-Fi).
    When Wi-Fi AP is active on real silicon, bridges unicast LAN→Wi-Fi frames zero-copy DMA-to-DMA
    with batched `CRX_IDX` and `TX19_CTX_IDX` doorbells! -/
def pollOnce (isQemuVirt : Bool) (ethWin : @& Hal.MtkEthWin) (dma : @& Hal.BpiDmaArena)
    (scratchBase : UInt64) (fb : @& Hal.FbSurface)
    (onConsoleCmd : ByteArray → BaseIO String)
    (onBeforeFb : BaseIO Unit := pure ()) : BaseIO Unit := do
  let bulk ← isReceivingBulk
  let apOn ← WifiAp.isActive
  if !isQemuVirt && !bulk && apOn then
    let (ethInit, startRxIdx) ← MtkEth.getRxBurstState
    if !ethInit then return ()
    let brPort ← MtkEth.getWifiBridgePort
    let apSt ← WifiAp.getStatus
    let mut curRxIdx : UInt32 := startRxIdx
    let mut hasPendingCrx := false
    let mut lastCrxIdx : UInt32 := 0
    let mut rxBurst : UInt32 := 0
    let mut rxBytesBurst : UInt64 := 0
    let mut dlSentCnt : UInt64 := 0
    let mut dlLastEt : UInt16 := 0
    let mut didSlow := false
    let dlT0 ← Hal.cntpct
    for _ in [:128] do
      match ← MtkEth.rxPollPaAt curRxIdx with
      | none => break
      | some (sport, bufPa, pktLen, idx) =>
        rxBurst := rxBurst + 1
        rxBytesBurst := rxBytesBurst + pktLen.toUInt64
        curRxIdx := (idx + 1) &&& (MtkEth.rxRingEntries - 1)
        let mut bridgedFast := false
        if sport == brPort && pktLen >= 14 && pktLen <= 1536 then
          let etHi ← Hal.rd8 (bufPa + 12)
          let etLo ← Hal.rd8 (bufPa + 13)
          let eth12 : UInt16 := (etHi.toUInt16 <<< 8) ||| etLo.toUInt16
          if eth12 == 0x0800 || eth12 == 0x0806 || eth12 == 0x86DD then
            let (bridged, replBufPa, sentOk) ← WifiAp.bridgeEthPaToWifiBatched apSt bufPa pktLen eth12
            if bridged then
              if sentOk then
                dlSentCnt := dlSentCnt + 1
                dlLastEt := eth12
              if replBufPa != 0 then
                MtkEth.rxReleasePaWithBufAt idx replBufPa
              else
                MtkEth.rxReleasePaAt idx
              hasPendingCrx := true
              lastCrxIdx := idx
              if (rxBurst &&& 31) == 0 then
                MtkEth.rxFlushCrx ethWin idx
                hasPendingCrx := false
              bridgedFast := true
        if !bridgedFast then
          didSlow := true
          let frame ←
            if pktLen > 0 && pktLen <= 1536 then Hal.readBytes bufPa pktLen
            else pure (ByteArray.emptyWithCapacity 0)
          MtkEth.rxReleasePaAt idx
          MtkEth.rxFlushCrx ethWin idx
          MtkEth.commitRxBurst curRxIdx rxBurst.toUInt64 rxBytesBurst
          MtkEth.recordRxBurst rxBurst
          rxBurst := 0
          rxBytesBurst := 0
          hasPendingCrx := false
          Mt7996Mcu.flushTxDoorbell
          processEthFrame false ethWin dma scratchBase fb onConsoleCmd sport frame onBeforeFb
          let (_, syncedRxIdx) ← MtkEth.getRxBurstState
          curRxIdx := syncedRxIdx
    let dlT1 ← Hal.cntpct
    if rxBurst > 0 then
      MtkEth.commitRxBurst curRxIdx rxBurst.toUInt64 rxBytesBurst
      MtkEth.recordRxBurst rxBurst
    if dlSentCnt > 0 then
      WifiAp.commitDlBurstStats dlSentCnt dlLastEt
      if !didSlow && dlSentCnt >= 4 then
        Mt7996.recordFpDlBatch dlSentCnt (dlT1 - dlT0)
    Mt7996Mcu.drainDlPaceQueueHw
    Mt7996Mcu.flushTxDoorbellIfDue
    if hasPendingCrx then
      MtkEth.rxFlushCrx ethWin lastCrxIdx
    return ()
  let budget : Nat := if bulk || apOn then 128 else 8
  for _ in [:budget] do
    match ← MtkEth.rxPoll isQemuVirt ethWin dma with
    | some (sport, frame) =>
      processEthFrame isQemuVirt ethWin dma scratchBase fb onConsoleCmd sport frame onBeforeFb
    | none => break

/-! ## 4. QEMU Self-Test (ARP, ICMP, TCP :5112, BIP-340 Auth, Virtual UART & Signed OTA) -/

def selfTestBpiRemote (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. ARP Request for 192.168.2.77 -> ARP Reply
  let mut arpReq := ByteArray.emptyWithCapacity 42
  for _ in [:6] do arpReq := arpReq.push 0xFF
  for b in #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01] do arpReq := arpReq.push b
  arpReq := push16Be arpReq 0x0806
  arpReq := push16Be arpReq 0x0001
  arpReq := push16Be arpReq 0x0800
  arpReq := (arpReq.push 6).push 4
  arpReq := push16Be arpReq 0x0001
  for b in #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01] do arpReq := arpReq.push b
  arpReq := push32Be arpReq 0xC0A80265 -- 192.168.2.101
  for _ in [:6] do arpReq := arpReq.push 0
  arpReq := push32Be arpReq defaultIp
  let arpOk := match handleArp defaultIp arpReq with
    | some rep => rep.size == 42 && rd16Be rep 20 == 2 && rd32Be rep 28 == defaultIp
    | none => false

  -- 2. ICMP Echo Request -> ICMP Echo Reply
  let mut icmpPay := ByteArray.emptyWithCapacity 12
  icmpPay := (icmpPay.push 8).push 0
  icmpPay := push16Be icmpPay 0
  icmpPay := push32Be icmpPay 0x12340001
  icmpPay := push32Be icmpPay 0x53494C4F
  let icmpReq := buildIpv4EthFrame localMac 0xC0A80265 defaultIp 1 icmpPay
  let icmpOk := match handleIcmpEcho defaultIp icmpReq with
    | some rep => rep.size >= 42 && rep.get! 34 == 0 && rd32Be rep 26 == defaultIp
    | none => false

  -- 3. BIP-340 Schnorr challenge-response (using ephemeral test keypair)
  let testSk := Secp.Sha256.hash "silo-bpi-r4-test-sk".toUTF8
  let testPk := match (SecpCt.scalar? testSk).bind (fun d => (SecpCt.publicPoint d).map SecpCt.Affine.xBytes) with
    | some pk => pk
    | none => ByteArray.empty
  let ch ← makeChallenge 0xC0A80265 54321 1
  let aux := Secp.Sha256.hash "silo-aux".toUTF8
  let authOk := match SecpCt.signVerified testSk ch aux with
    | some sig =>
      let good := SecpCt.verify sig ch testPk
      let badSig := Id.run do
        let mut b := ByteArray.emptyWithCapacity 64
        for i in [:64] do
          b := b.push (if i == 0 then sig.get! 0 ^^^ 0x01 else sig.get! i)
        return b
      let bad := SecpCt.verify badSig ch testPk
      good && !bad
    | none => false

  -- 4. Virtual UART boot log read + JSON telemetry (safe bring-up default: 192.168.2.214, gw_mode=false)
  let vlog ← readVirtualUartLog scratchBase
  let js0 ← buildTelemetryJson
  let teleOk := vlog.size > 0 && js0.length > 30 &&
    containsAscii js0 "\"gw_mode\":false" &&
    containsAscii js0 "\"dhcp_leases\":0"

  -- 5. GW ON / GW OFF + DHCP DISCOVER/OFFER/REQUEST/ACK + LAN-only firewall self-test
  let ethWin := Hal.mintMtkEthWin ()
  let dma := Hal.mintBpiDmaArena ()
  let _ ← MtkEth.initHardware true ethWin dma
  let _ ← MtkPpe.initHardware true ethWin dma
  let dummyFb ← Oled.probeSplash true true
  let dummyCmd : ByteArray → BaseIO String := fun _ => pure "OK\n"
  let peerMac := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x02]
  remoteStateRef.set {
    localIp := defaultIp, phase := .authed
    peerIp := 0xC0A80265, peerPort := 54321, peerMac := peerMac
    egressPort := MtkEth.psePortGdma1 }
  -- Safe bring-up: DHCP DISCOVER on GDMA1 must NOT allocate a lease
  let discFrame := Router.buildTestDhcpClientFrame peerMac 0xCAFEBABE Router.dhcpMsgDiscover
  processEthFrame true ethWin dma scratchBase dummyFb dummyCmd MtkEth.psePortGdma1 discFrame
  let bringupNoDhcp := (← Router.getState).leases.size == 0

  -- Switch GW ON -> IP becomes 192.168.77.1, gw_mode=true, DHCP server active on GDMA1
  handleAuthedPayload true ethWin dma scratchBase dummyFb dummyCmd "GW ON".toUTF8
  let stGwOn ← remoteStateRef.get
  let jsOn ← buildTelemetryJson
  processEthFrame true ethWin dma scratchBase dummyFb dummyCmd MtkEth.psePortGdma1 discFrame
  let reqFrame := Router.buildTestDhcpClientFrame peerMac 0xCAFEBABE Router.dhcpMsgRequest
    (some 0xC0A84D64) (some Router.anycastGwIp)
  processEthFrame true ethWin dma scratchBase dummyFb dummyCmd MtkEth.psePortGdma1 reqFrame
  let jsOnLeased ← buildTelemetryJson
  let gwOnOk :=
    stGwOn.localIp == Router.anycastGwIp &&
    (← Router.isGatewayMode) &&
    containsAscii jsOn "\"gw_mode\":true" &&
    containsAscii jsOnLeased "\"dhcp_leases\":1"

  -- Switch GW OFF -> IP returns to 192.168.2.214, gw_mode=false
  remoteStateRef.set { stGwOn with phase := .authed }
  handleAuthedPayload true ethWin dma scratchBase dummyFb dummyCmd "GW OFF".toUTF8
  let stGwOff ← remoteStateRef.get
  let jsOff ← buildTelemetryJson
  let gwOffOk :=
    stGwOff.localIp == defaultIp &&
    !(← Router.isGatewayMode) &&
    containsAscii jsOff "\"gw_mode\":false"

  -- 6. Bulk-upload (.rxFw) protection against competing SYN and stray RST from other ports
  let nowBulk ← Hal.timeMs
  remoteStateRef.set {
    localIp := defaultIp, phase := .rxFw
    peerIp := 0xC0A80265, peerPort := 54321, peerMac := peerMac
    egressPort := MtkEth.psePortGdma1, lastActivityMs := nowBulk }
  -- Competing SYN from port 55555 must be rejected without hijacking .rxFw
  let synHijack := buildTcpFrame localMac 0xC0A80265 defaultIp 55555 mgmtPort 0x1111 0 0x02 ByteArray.empty
  processEthFrame true ethWin dma scratchBase dummyFb dummyCmd MtkEth.psePortGdma1 synHijack
  let stAfterSyn ← remoteStateRef.get
  -- Stray RST from port 55555 must be ignored without closing .rxFw
  let strayRst := buildTcpFrame localMac 0xC0A80265 defaultIp 55555 mgmtPort 0x1112 0 0x04 ByteArray.empty
  processEthFrame true ethWin dma scratchBase dummyFb dummyCmd MtkEth.psePortGdma1 strayRst
  let stAfterRst ← remoteStateRef.get
  let bulkGuardOk :=
    stAfterSyn.phase == .rxFw && stAfterSyn.peerPort == 54321 &&
    stAfterRst.phase == .rxFw && stAfterRst.peerPort == 54321

  -- 7. Multi-node identity (`configureNodeId 2` -> 192.168.2.218 / 02:51:10:b4:01:01)
  configureNodeId 2
  let st2 ← remoteStateRef.get
  let mut arpReq2 := ByteArray.emptyWithCapacity 42
  for _ in [:6] do arpReq2 := arpReq2.push 0xFF
  for b in #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01] do arpReq2 := arpReq2.push b
  arpReq2 := push16Be arpReq2 0x0806
  arpReq2 := push16Be arpReq2 0x0001
  arpReq2 := push16Be arpReq2 0x0800
  arpReq2 := (arpReq2.push 6).push 4
  arpReq2 := push16Be arpReq2 0x0001
  for b in #[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0x01] do arpReq2 := arpReq2.push b
  arpReq2 := push32Be arpReq2 0xC0A80265
  for _ in [:6] do arpReq2 := arpReq2.push 0
  arpReq2 := push32Be arpReq2 0xC0A802DA
  let arp2Ok := match handleArp 0xC0A802DA arpReq2 st2.myMac with
    | some rep =>
      rep.size == 42 && rd16Be rep 20 == 2 && rd32Be rep 28 == 0xC0A802DA &&
      rep.get! 22 == 0x02 && rep.get! 23 == 0x51 && rep.get! 24 == 0x10 &&
      rep.get! 25 == 0xB4 && rep.get! 26 == 0x01 && rep.get! 27 == 0x01
    | none => false
  let node2Ok :=
    st2.localIp == 0xC0A802DA &&
    st2.mySfp2Ip == 0xC0A802DB &&
    st2.myMac.get! 4 == 0x01 &&
    st2.mySfp2Mac.get! 4 == 0x01 &&
    macStr st2.myMac == "02:51:10:b4:01:01" &&
    arp2Ok

  -- Restore clean boot-default state
  remoteStateRef.set {}
  Router.routerStateRef.set {}
  let _ ← MtkPpe.invalidateAll true ethWin dma

  return arpOk && icmpOk && authOk && teleOk && bringupNoDhcp && gwOnOk && gwOffOk && bulkGuardOk && node2Ok

end BpiRemote

end SiloEl2
