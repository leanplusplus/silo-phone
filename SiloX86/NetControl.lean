import SiloX86.Hal
import SiloX86.Pci
import SiloX86.IntelNic
import SiloX86.BlockDev
import SiloX86.Nat44
import SiloX86.Router
import Secp.Sha256
import SecpCt.Keys

/-! # SiloX86.NetControl — Pure-Lean 4 Authenticated `:5112` Control Plane, ARP, ICMP & Forwarding Control

Reuses the exact BIP-340 secp256k1 Schnorr `:5112` wire protocol from `SiloEl2.BpiRemote`
so `tools/silo_bpi_auth.py` works out of the box against both QEMU (`10.0.2.15:5112`) and
a physical Netgate 6100 (`192.168.2.216:5112`). -/

namespace SiloX86

namespace NetControl

def qemuIp    : UInt32 := 0x0A00020F -- 10.0.2.15 (QEMU user-net default)
def defaultIp : UInt32 := 0xC0A802D8 -- 192.168.2.216 (Netgate 6100 bring-up LAN IP)
def sfp10gIp  : UInt32 := 0xC0A802D9 -- 192.168.2.217 (dedicated 10G X553 SFP+ IP)
def mgmtPort  : UInt16 := 5112
def tcpMss    : Nat    := 1360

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

def push16Be (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v >>> 8).toUInt8).push (v &&& 0xFF).toUInt8

def push32Be (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push (v >>> 24).toUInt8).push ((v >>> 16) &&& 0xFF).toUInt8).push
    ((v >>> 8) &&& 0xFF).toUInt8).push (v &&& 0xFF).toUInt8

def sliceBytes (b : @& ByteArray) (off len : Nat) : ByteArray := Id.run do
  let n := if off >= b.size then 0 else min len (b.size - off)
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (b.get! (off + i))
  return out

def inetChecksum (b : @& ByteArray) (off len : Nat) : UInt16 := Id.run do
  let mut sum : UInt32 := 0
  let mut i := off
  let stop := min b.size (off + len)
  while i + 1 < stop do
    let w := ((b.get! i).toUInt32 <<< 8) ||| (b.get! (i + 1)).toUInt32
    sum := sum + w
    i := i + 2
  if i < stop then
    sum := sum + ((b.get! i).toUInt32 <<< 8)
  while (sum >>> 16) != 0 do
    sum := (sum &&& (0xFFFF : UInt32)) + (sum >>> 16)
  return ((~~~sum) &&& (0xFFFF : UInt32)).toUInt16

def tcpChecksum (srcIp dstIp : UInt32) (tcpSeg : @& ByteArray) : UInt16 := Id.run do
  let mut pseudo := ByteArray.emptyWithCapacity (12 + tcpSeg.size)
  pseudo := push32Be pseudo srcIp
  pseudo := push32Be pseudo dstIp
  pseudo := (pseudo.push 0).push 6
  pseudo := push16Be pseudo tcpSeg.size.toUInt16
  for i in [:tcpSeg.size] do
    pseudo := pseudo.push (tcpSeg.get! i)
  return inetChecksum pseudo 0 pseudo.size

def ipv4Str (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

private def trimAscii (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut l := 0
  let mut r := bs.size
  while l < r && (bs.get! l == 0x20 || bs.get! l == 0x09 || bs.get! l == 0x0A || bs.get! l == 0x0D) do
    l := l + 1
  while r > l && (bs.get! (r - 1) == 0x20 || bs.get! (r - 1) == 0x09 || bs.get! (r - 1) == 0x0A || bs.get! (r - 1) == 0x0D) do
    r := r - 1
  return (String.fromUTF8? (sliceBytes bs l (r - l))).getD ""

private def parseDecNat (bs : @& ByteArray) (off : Nat) : (Nat × Nat) := Id.run do
  let mut i := off
  while i < bs.size && bs.get! i == 0x20 do i := i + 1
  let mut v : Nat := 0
  while i < bs.size && bs.get! i >= 0x30 && bs.get! i <= 0x39 do
    v := v * 10 + (bs.get! i - 0x30).toNat
    i := i + 1
  return (v, i)

private def parseHexNibble (b : UInt8) : Option UInt8 :=
  if b >= 0x30 && b <= 0x39 then some (b - 0x30)
  else if b >= 0x41 && b <= 0x46 then some (b - 0x41 + 10)
  else if b >= 0x61 && b <= 0x66 then some (b - 0x61 + 10)
  else none

private def parseHexBytes (bs : @& ByteArray) (off len : Nat) : Option ByteArray := Id.run do
  if off + len * 2 > bs.size then return none
  let mut out := ByteArray.emptyWithCapacity len
  for i in [:len] do
    match parseHexNibble (bs.get! (off + i * 2)), parseHexNibble (bs.get! (off + i * 2 + 1)) with
    | some hi, some lo => out := out.push ((hi <<< 4) ||| lo)
    | _, _ => return none
  return some out

private def skipSpaces (bs : @& ByteArray) (off : Nat) : Nat := Id.run do
  let mut i := off
  while i < bs.size && bs.get! i == 0x20 do i := i + 1
  return i

private def startsWithAscii (bs : @& ByteArray) (pfx : String) : Bool := Id.run do
  let p := pfx.toUTF8
  if bs.size < p.size then return false
  for i in [:p.size] do
    if bs.get! i != p.get! i then return false
  return true

/-! ## 2. Frame Builders: ARP, ICMP Echo, IPv4, TCP -/

def buildIpv4EthFrame (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32) (proto : UInt8)
    (payload : @& ByteArray) : ByteArray := Id.run do
  let totalLen : UInt16 := (20 + payload.size).toUInt16
  let mut ipHdr := ByteArray.emptyWithCapacity 20
  ipHdr := (ipHdr.push 0x45).push 0x00
  ipHdr := push16Be ipHdr totalLen
  ipHdr := push16Be ipHdr 0x6100
  ipHdr := push16Be ipHdr 0x4000
  ipHdr := (ipHdr.push 64).push proto
  ipHdr := push16Be ipHdr 0
  ipHdr := push32Be ipHdr srcIp
  ipHdr := push32Be ipHdr dstIp
  let csum := inetChecksum ipHdr 0 20
  let mut out := ByteArray.emptyWithCapacity (14 + 20 + payload.size)
  for i in [:6] do out := out.push (if i < dstMac.size then dstMac.get! i else 0xFF)
  for i in [:6] do out := out.push (if i < srcMac.size then srcMac.get! i else 0x02)
  out := push16Be out 0x0800
  for i in [:10] do out := out.push (ipHdr.get! i)
  out := push16Be out csum
  for i in [12:20] do out := out.push (ipHdr.get! i)
  for i in [:payload.size] do out := out.push (payload.get! i)
  return out

def handleArp (myIp : UInt32) (myMac : @& ByteArray) (frame : @& ByteArray) : Option ByteArray :=
  if frame.size < 42 then none
  else
    let ethType := rd16Be frame 12
    let oper    := rd16Be frame 20
    let targetIp := rd32Be frame 38
    if ethType != 0x0806 || oper != 1 || targetIp != myIp then none
    else Id.run do
      let mut out := ByteArray.emptyWithCapacity 42
      for i in [:6] do out := out.push (frame.get! (22 + i))
      for i in [:6] do out := out.push (myMac.get! i)
      out := push16Be out 0x0806
      out := push16Be out 0x0001
      out := push16Be out 0x0800
      out := (out.push 6).push 4
      out := push16Be out 0x0002
      for i in [:6] do out := out.push (myMac.get! i)
      out := push32Be out myIp
      for i in [:6] do out := out.push (frame.get! (22 + i))
      for i in [:4] do out := out.push (frame.get! (28 + i))
      return some out

def handleIcmpEcho (myIp : UInt32) (myMac : @& ByteArray) (frame : @& ByteArray) : Option ByteArray :=
  if frame.size < 42 || rd16Be frame 12 != 0x0800 then none
  else
    let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
    let proto := frame.get! 23
    let dstIp := rd32Be frame 30
    if ihl < 20 || proto != 1 || dstIp != myIp || frame.size < 14 + ihl + 8 then none
    else
      let icmpOff := 14 + ihl
      if frame.get! icmpOff != 8 then none
      else Id.run do
        let ipTotal := (rd16Be frame 16).toNat
        let icmpLen := min (frame.size - icmpOff) (if ipTotal > ihl then ipTotal - ihl else 0)
        if icmpLen < 8 then return none
        let mut icmp := ByteArray.emptyWithCapacity icmpLen
        icmp := (icmp.push 0).push 0
        icmp := push16Be icmp 0
        for i in [4:icmpLen] do icmp := icmp.push (frame.get! (icmpOff + i))
        let csum := inetChecksum icmp 0 icmpLen
        let mut fixed := ByteArray.emptyWithCapacity icmpLen
        fixed := (fixed.push 0).push 0
        fixed := push16Be fixed csum
        for i in [4:icmpLen] do fixed := fixed.push (icmp.get! i)
        let srcMac := sliceBytes frame 6 6
        let srcIp  := rd32Be frame 26
        return some (buildIpv4EthFrame myMac srcMac myIp srcIp 1 fixed)

def buildTcpFrame (srcMac dstMac : @& ByteArray) (srcIp dstIp : UInt32) (srcPort dstPort : UInt16)
    (seq ack : UInt32) (flags : UInt8) (payload : @& ByteArray) : ByteArray := Id.run do
  let mut tcp := ByteArray.emptyWithCapacity (20 + payload.size)
  tcp := push16Be tcp srcPort
  tcp := push16Be tcp dstPort
  tcp := push32Be tcp seq
  tcp := push32Be tcp ack
  tcp := (tcp.push 0x50).push flags
  tcp := push16Be tcp 65535
  tcp := push16Be tcp 0
  tcp := push16Be tcp 0
  for i in [:payload.size] do tcp := tcp.push (payload.get! i)
  let csum := tcpChecksum srcIp dstIp tcp
  let mut fixed := ByteArray.emptyWithCapacity tcp.size
  for i in [:16] do fixed := fixed.push (tcp.get! i)
  fixed := push16Be fixed csum
  for i in [18:tcp.size] do fixed := fixed.push (tcp.get! i)
  return buildIpv4EthFrame srcMac dstMac srcIp dstIp 6 fixed

/-! ## 3. Control Plane State & Telemetry -/

inductive ConnPhase where
  | closed
  | waitHandshake
  | waitAuth
  | authed
  | rxOta
  deriving BEq, Inhabited

def bootAId : UInt16 := 0x0050
def bootBId : UInt16 := 0x0051

structure ControlState where
  localIp        : UInt32    := defaultIp
  sessLocalIp    : UInt32    := defaultIp
  isQemu         : Bool      := false
  phase          : ConnPhase := .closed
  portIdx        : Nat       := 0
  peerIp         : UInt32    := 0
  peerPort       : UInt16    := 0
  peerMac        : ByteArray := ByteArray.empty
  sndSeq         : UInt32    := 0x61000001
  rcvNxt         : UInt32    := 0
  challenge      : ByteArray := ByteArray.empty
  rxBuf          : ByteArray := ByteArray.empty
  lastActivityMs : UInt64    := 0
  authOkCount    : UInt64    := 0
  authErrCount   : UInt64    := 0
  cmdCount       : UInt64    := 0
  fwdOn          : Bool      := false
  fwdA           : Nat       := 0
  fwdB           : Nat       := 1
  bridgeMask     : UInt32    := 0
  fwdPkts        : UInt64    := 0
  fwdBytes       : UInt64    := 0
  otaExpected    : UInt32    := 0
  otaReceived    : UInt32    := 0
  otaSig         : ByteArray := ByteArray.empty
  otaReady       : Bool      := false
  otaReadyLen    : UInt32    := 0
  otaCommitted   : Bool      := true
  deriving Inhabited

-- Default Netgate 6100 L2 bridge mask (when ROUTER OFF): OPT1 (Port 2) <-> OPT2 + LAN1..LAN4 (Ports 3..7)
def defaultHwBridgeMask : UInt32 := 0x000000FC

initialize ctrlRef : IO.Ref ControlState ← IO.mkRef {}

def enableDefaultBridge : BaseIO Unit := do
  let st ← ctrlRef.get
  ctrlRef.set { st with fwdOn := true, fwdA := 2, fwdB := 4, bridgeMask := defaultHwBridgeMask }

def getState : BaseIO ControlState := ctrlRef.get

def recordForwardStats (pkts bytes : UInt64) : BaseIO Unit := do
  if pkts == 0 then return ()
  let st ← ctrlRef.get
  ctrlRef.set { st with fwdPkts := st.fwdPkts + pkts, fwdBytes := st.fwdBytes + bytes }

private def rd32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  if off + 4 > b.size then 0
  else (b.get! off).toUInt32 ||| ((b.get! (off + 1)).toUInt32 <<< 8) |||
       ((b.get! (off + 2)).toUInt32 <<< 16) ||| ((b.get! (off + 3)).toUInt32 <<< 24)

private def rd16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  if off + 2 > b.size then 0
  else (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)

private def slotLabel (slotVal : UInt64) : String :=
  if slotVal == 1 then "A"
  else if slotVal == 2 then "B"
  else "USB"

private def inactiveSlotLabel (slotVal : UInt64) : String :=
  if slotVal == 2 then "A" else "B"

private def verifyPe32PlusAmd64 (bufPa : UInt64) (len : UInt32) : BaseIO Bool := do
  if len < 512 then return false
  let m0 ← Hal.rd8 bufPa
  let m1 ← Hal.rd8 (bufPa + 1)
  if m0 != 0x4D || m1 != 0x5A then return false
  let peOff ← Hal.rd32 (bufPa + 0x3C)
  if peOff.toUInt64 + 24 >= len.toUInt64 then return false
  let p0 ← Hal.rd8 (bufPa + peOff.toUInt64)
  let p1 ← Hal.rd8 (bufPa + peOff.toUInt64 + 1)
  let p2 ← Hal.rd8 (bufPa + peOff.toUInt64 + 2)
  let p3 ← Hal.rd8 (bufPa + peOff.toUInt64 + 3)
  if p0 != 0x50 || p1 != 0x45 || p2 != 0x00 || p3 != 0x00 then return false
  let mach ← Hal.rd16 (bufPa + peOff.toUInt64 + 4)
  return mach == 0x8664

/-- Selects `10.0.2.15` when all detected NICs are QEMU `igb` (`0x10C9`), else `192.168.2.216`. -/
def init : BaseIO Unit := do
  let ps ← IntelNic.getPorts
  let allQemuIgb := ps.size > 0 && ps.all (fun p => p.nic.family == .igb && p.nic.deviceId == 0x10C9)
  let ip := if allQemuIgb then qemuIp else defaultIp
  let bSlot ← Hal.bootSlot
  let bo0 ← Hal.bootOrder0
  let isPending := (bSlot == 1 && bo0 == bootBId.toUInt64) || (bSlot == 2 && bo0 == bootAId.toUInt64)
  -- On 8-port Netgate 6100, Router mode (Multi-WAN failover + LAN NAT44) owns forwarding at boot.
  let autoBridge := !allQemuIgb && ps.size >= 5 && ps.size < 8
  ctrlRef.set {
    localIp := ip
    sessLocalIp := ip
    isQemu := allQemuIgb
    otaCommitted := !isPending
    fwdOn := autoBridge
    fwdA := if autoBridge then 2 else 0
    fwdB := if autoBridge then 4 else 1
    bridgeMask := if autoBridge then defaultHwBridgeMask else 0 }

def otaStatusJson : BaseIO String := do
  let st ← ctrlRef.get
  let bSlot ← Hal.bootSlot
  let instSt ← Hal.installStatus
  let espK ← BlockDev.kindLabel
  let sA ← Hal.slotALba
  let sB ← Hal.slotBLba
  let sBytes ← Hal.slotBytes
  let bo0 ← Hal.bootOrder0
  let pfId ← Hal.pfsenseBootId
  let blkOk ← BlockDev.isReady
  let slotStr := slotLabel bSlot
  let inactStr := inactiveSlotLabel bSlot
  let upgState := if st.otaCommitted then "COMMITTED" else "PENDING"
  return "{\"slot\":\"" ++ slotStr ++ "\"" ++
    ",\"inactive_slot\":\"" ++ inactStr ++ "\"" ++
    ",\"upgrade_state\":\"" ++ upgState ++ "\"" ++
    ",\"boot_count\":0" ++
    ",\"rollback_reason\":\"\"" ++
    ",\"install_status\":" ++ Nat.repr instSt.toNat ++
    ",\"esp_kind\":\"" ++ espK ++ "\"" ++
    ",\"slot_a_lba\":" ++ Nat.repr sA.toNat ++
    ",\"slot_b_lba\":" ++ Nat.repr sB.toNat ++
    ",\"slot_bytes\":" ++ Nat.repr sBytes.toNat ++
    ",\"boot_order_0\":\"0x" ++ Hal.hexU16 bo0.toUInt16 ++ "\"" ++
    ",\"pfsense_boot_id\":\"0x" ++ Hal.hexU16 pfId.toUInt16 ++ "\"" ++
    ",\"block_ready\":" ++ (if blkOk then "true" else "false") ++
    ",\"ota_ready\":" ++ (if st.otaReady then "true" else "false") ++ "}\n"

def formatNicTable : BaseIO String := do
  let nPorts ← IntelNic.portCount
  for i in [:nPorts] do
    let _ ← IntelNic.pollLink i
  let ps ← IntelNic.getPorts
  let mut out := "PORT BDF     FAM   DID    NAME        BAR0               MAC                LINK SPEED\n"
  for i in [:ps.size] do
    let p := ps[i]!
    out := out ++ Nat.repr i ++ "    " ++
      Pci.formatBdf p.nic ++ " " ++
      p.nic.family.label ++ (if p.nic.family == .ixgbe then " " else "   ") ++
      "0x" ++ Hal.hexU16 p.nic.deviceId ++ " " ++
      p.nic.name ++ "  0x" ++ Hal.hexU64 p.nic.bar0Pa ++ " " ++
      IntelNic.formatMac p.mac ++ "  " ++
      (if p.linkUp then "UP  " else "DOWN") ++ " " ++
      Nat.repr p.speedMbps.toNat ++ "M\n"
  return out

def statusJson : BaseIO String := do
  let st ← ctrlRef.get
  let nPorts ← IntelNic.portCount
  for i in [:nPorts] do
    let _ ← IntelNic.pollLink i
  let ps ← IntelNic.getPorts
  let upMs ← Hal.timeMs
  let tscMhz := (← Hal.tscKhz) / 1000
  let heapLive ← Hal.heapLive
  let heapPeak ← Hal.heapPeak
  let mut portsJs := "["
  for i in [:ps.size] do
    let p := ps[i]!
    if i > 0 then portsJs := portsJs ++ ","
    portsJs := portsJs ++
      "{\"idx\":" ++ Nat.repr i ++
      ",\"bdf\":\"" ++ Pci.formatBdf p.nic ++ "\"" ++
      ",\"family\":\"" ++ p.nic.family.label ++ "\"" ++
      ",\"device_id\":\"0x" ++ Hal.hexU16 p.nic.deviceId ++ "\"" ++
      ",\"name\":\"" ++ p.nic.name ++ "\"" ++
      ",\"mac\":\"" ++ IntelNic.formatMac p.mac ++ "\"" ++
      ",\"link\":" ++ (if p.linkUp then "true" else "false") ++
      ",\"speed_mbps\":" ++ Nat.repr p.speedMbps.toNat ++
      ",\"rx_pkts\":" ++ Nat.repr p.rxPkts.toNat ++
      ",\"tx_pkts\":" ++ Nat.repr p.txPkts.toNat ++
      ",\"rx_bytes\":" ++ Nat.repr p.rxBytes.toNat ++
      ",\"tx_bytes\":" ++ Nat.repr p.txBytes.toNat ++
      ",\"tx_drops\":" ++ Nat.repr p.txDrops.toNat ++ "}"
  portsJs := portsJs ++ "]"
  let bSlot ← Hal.bootSlot
  let instSt ← Hal.installStatus
  let espK ← BlockDev.kindLabel
  let sA ← Hal.slotALba
  let sB ← Hal.slotBLba
  let upgState := if st.otaCommitted then "COMMITTED" else "PENDING"
  let rSt ← Router.getState
  let awInt : Int := match rSt.activeWan with | some p => Int.ofNat p | none => -1
  let awIp ← Router.activeWanIp
  return "{\"board\":\"netgate-6100-x86_64\"" ++
    ",\"ip\":\"" ++ ipv4Str st.localIp ++ "\"" ++
    ",\"uptime_ms\":" ++ Nat.repr upMs.toNat ++
    ",\"tsc_mhz\":" ++ Nat.repr tscMhz.toNat ++
    ",\"heap_live\":" ++ Nat.repr heapLive.toNat ++
    ",\"heap_peak\":" ++ Nat.repr heapPeak.toNat ++
    ",\"auth_ok\":" ++ Nat.repr st.authOkCount.toNat ++
    ",\"boot_slot\":\"" ++ slotLabel bSlot ++ "\"" ++
    ",\"slot\":\"" ++ slotLabel bSlot ++ "\"" ++
    ",\"install_status\":" ++ Nat.repr instSt.toNat ++
    ",\"esp_kind\":\"" ++ espK ++ "\"" ++
    ",\"slot_a_lba\":" ++ Nat.repr sA.toNat ++
    ",\"slot_b_lba\":" ++ Nat.repr sB.toNat ++
    ",\"upgrade_state\":\"" ++ upgState ++ "\"" ++
    ",\"fwd_on\":" ++ (if st.fwdOn then "true" else "false") ++
    ",\"fwd_a\":" ++ Nat.repr st.fwdA ++
    ",\"fwd_b\":" ++ Nat.repr st.fwdB ++
    ",\"bridge_mask\":\"0x" ++ Hal.hexU32 st.bridgeMask ++ "\"" ++
    ",\"fwd_pkts\":" ++ Nat.repr st.fwdPkts.toNat ++
    ",\"fwd_bytes\":" ++ Nat.repr st.fwdBytes.toNat ++
    ",\"router_on\":" ++ (if rSt.enabled then "true" else "false") ++
    ",\"active_wan\":" ++ toString awInt ++
    ",\"wan_ip\":\"" ++ ipv4Str awIp ++ "\"" ++
    ",\"lan_ip\":\"" ++ ipv4Str rSt.lanIp ++ "\"" ++
    ",\"dhcp_leases\":" ++ Nat.repr rSt.leases.size ++
    ",\"nat_out_pkts\":" ++ Nat.repr rSt.natOutPkts.toNat ++
    ",\"nat_in_pkts\":" ++ Nat.repr rSt.natInPkts.toNat ++
    ",\"fw_drops\":" ++ Nat.repr rSt.fwDrops.toNat ++
    ",\"failovers\":" ++ Nat.repr rSt.failoverCount.toNat ++
    ",\"ports\":" ++ portsJs ++ "}\n"

private def makeChallenge (peerIp : UInt32) (peerPort : UInt16) (seq : UInt32) : BaseIO ByteArray := do
  let cnt ← Hal.rdtsc
  let mut seed := ByteArray.emptyWithCapacity 24
  seed := push32Be seed (cnt >>> 32).toUInt32
  seed := push32Be seed (cnt &&& 0xFFFFFFFF).toUInt32
  seed := push32Be seed peerIp
  seed := push16Be seed peerPort
  seed := push32Be seed seq
  return Secp.Sha256.hash seed

private def myMacForPort (portIdx : Nat) : BaseIO ByteArray := do
  match ← IntelNic.getPort? portIdx with
  | some p => pure p.mac
  | none => pure (ByteArray.mk #[0x02, 0x51, 0x61, 0x00, 0x00, 0x00])

private def sendTcpBytes (data : @& ByteArray) (closeAfter : Bool := false) : BaseIO Unit := do
  let mut st ← ctrlRef.get
  let srcMac ← myMacForPort st.portIdx
  let sIp := if st.sessLocalIp != 0 then st.sessLocalIp else st.localIp
  let mut off : Nat := 0
  if data.size == 0 && closeAfter then
    let f := buildTcpFrame srcMac st.peerMac sIp st.peerIp mgmtPort st.peerPort
      st.sndSeq st.rcvNxt 0x11 ByteArray.empty
    let _ ← IntelNic.txFrame st.portIdx f
    ctrlRef.set { st with phase := .closed, sndSeq := st.sndSeq + 1, rxBuf := ByteArray.empty }
    return ()
  while off < data.size do
    let chunkLen := min tcpMss (data.size - off)
    let chunk := sliceBytes data off chunkLen
    let isLast := off + chunkLen >= data.size
    let flags : UInt8 := if isLast && closeAfter then 0x19 else 0x18
    let f := buildTcpFrame srcMac st.peerMac sIp st.peerIp mgmtPort st.peerPort
      st.sndSeq st.rcvNxt flags chunk
    let _ ← IntelNic.txFrame st.portIdx f
    st := { st with sndSeq := st.sndSeq + chunkLen.toUInt32 + (if isLast && closeAfter then 1 else 0) }
    off := off + chunkLen
  if closeAfter then
    ctrlRef.set { st with phase := .closed, rxBuf := ByteArray.empty }
  else
    ctrlRef.set st

private def finishOtaRx : BaseIO Unit := do
  let st ← ctrlRef.get
  let otaPa ← Hal.otaBufPa
  let len := st.otaExpected
  let peOk ← verifyPe32PlusAmd64 otaPa len
  if !peOk then
    ctrlRef.set { st with phase := .authed, otaReceived := 0, otaReady := false, rxBuf := ByteArray.empty }
    sendTcpBytes "OTA ERR pe32+\n".toUTF8 true
    return ()
  let img ← Hal.readBytes otaPa len
  let digest := Secp.Sha256.hash img
  let sigOk := SecpCt.verify st.otaSig digest adminPubkey
  let st1 ← ctrlRef.get
  if sigOk then
    ctrlRef.set { st1 with
      phase := .authed
      otaReceived := len
      otaReady := true
      otaReadyLen := len
      rxBuf := ByteArray.empty }
    sendTcpBytes ("OTA OK " ++ Nat.repr len.toNat ++ "\n").toUTF8 true
  else
    ctrlRef.set { st1 with
      phase := .authed
      otaReceived := 0
      otaReady := false
      rxBuf := ByteArray.empty }
    sendTcpBytes "OTA ERR sig\n".toUTF8 true

private def feedOtaChunk (pay : @& ByteArray) : BaseIO Unit := do
  let st ← ctrlRef.get
  let otaPa ← Hal.otaBufPa
  let remNeed := if st.otaExpected > st.otaReceived then (st.otaExpected - st.otaReceived).toNat else 0
  let take := min pay.size remNeed
  if take > 0 then
    Hal.writeBytes (otaPa + st.otaReceived.toUInt64) pay 0 take.toUInt32
  let nowRec := st.otaReceived + take.toUInt32
  let nowMs ← Hal.timeMs
  ctrlRef.set { st with otaReceived := nowRec, lastActivityMs := nowMs }
  if nowRec >= st.otaExpected then
    finishOtaRx

private def tryHandleBinaryOta (pay : @& ByteArray) : BaseIO Bool := do
  let st ← ctrlRef.get
  -- Binary OTA upload ("GO" + u32le len + 64B BIP-340 sig + payload)
  if (st.rxBuf.size > 0 && st.rxBuf.get! 0 == 0x47) ||
     (pay.size >= 2 && pay.get! 0 == 0x47 && pay.get! 1 == 0x4F) then
    let mut acc := st.rxBuf
    for i in [:pay.size] do acc := acc.push (pay.get! i)
    if acc.size < 70 then
      ctrlRef.set { st with rxBuf := acc }
      return true
    let expected := rd32Le acc 2
    let sig := sliceBytes acc 6 64
    let slotBytes ← Hal.slotBytes
    if expected < 512 || expected.toUInt64 > slotBytes then
      ctrlRef.set { st with rxBuf := ByteArray.empty }
      sendTcpBytes "OTA ERR len\n".toUTF8 true
      return true
    let nowMs ← Hal.timeMs
    ctrlRef.set { st with
      phase := .rxOta
      otaExpected := expected
      otaReceived := 0
      otaSig := sig
      otaReady := false
      otaReadyLen := 0
      rxBuf := ByteArray.empty
      lastActivityMs := nowMs }
    let tail := sliceBytes acc 70 (acc.size - 70)
    if tail.size > 0 then
      feedOtaChunk tail
    return true
  return false

private def handleCommand (pay : @& ByteArray) : BaseIO Unit := do
  if ← tryHandleBinaryOta pay then return ()
  ctrlRef.modify fun s => { s with cmdCount := s.cmdCount + 1 }
  let st ← ctrlRef.get

  let raw := (String.fromUTF8? pay).getD ""
  let cmd := trimAscii raw
  let bs := cmd.toUTF8

  if cmd == "GS" then
    let js ← statusJson
    sendTcpBytes js.toUTF8 true
    return ()

  if cmd == "OS" then
    let js ← otaStatusJson
    sendTcpBytes js.toUTF8 true
    return ()

  if cmd == "OC" then
    let bSlot ← Hal.bootSlot
    let (prim, sec, lbl) :=
      if bSlot == 2 then (bootBId, bootAId, "B")
      else (bootAId, bootBId, "A")
    let rc ← Hal.uefiSetActiveSlot prim sec
    if rc == 0 then
      ctrlRef.modify fun s => { s with otaCommitted := true }
      sendTcpBytes ("OTA COMMIT OK slot=" ++ lbl ++ "\n").toUTF8 true
    else
      sendTcpBytes ("OTA COMMIT ERR status=" ++ Nat.repr rc.toNat ++ "\n").toUTF8 true
    return ()

  if cmd == "OR" then
    let bSlot ← Hal.bootSlot
    let (prim, sec, lbl) :=
      if bSlot == 2 then (bootAId, bootBId, "A")
      else (bootBId, bootAId, "B")
    let rc ← Hal.uefiSetActiveSlot prim sec
    if rc == 0 then
      sendTcpBytes ("OTA ROLLBACK OK slot=" ++ lbl ++ "\n").toUTF8 true
      Hal.delayMs 50
      Hal.uefiResetCold
    else
      sendTcpBytes ("OTA ROLLBACK ERR status=" ++ Nat.repr rc.toNat ++ "\n").toUTF8 true
    return ()

  if cmd == "GA" || cmd == "GA NOREBOOT" then
    let noReboot := cmd == "GA NOREBOOT"
    let st1 ← ctrlRef.get
    let readyLen := st1.otaReadyLen
    if !st1.otaReady || readyLen < 512 then
      sendTcpBytes "OTA APPLY ERR not_staged\n".toUTF8 true
      return ()
    let bSlot ← Hal.bootSlot
    let (targetLba, targetId, prevId, targetLbl) ←
      if bSlot == 2 then
        pure (← Hal.slotALba, bootAId, bootBId, "A")
      else
        pure (← Hal.slotBLba, bootBId, bootAId, "B")
    match ← BlockDev.verifyAndWriteSlot targetLba readyLen.toUInt64 with
    | .error err =>
      sendTcpBytes ("OTA APPLY ERR " ++ err ++ "\n").toUTF8 true
      return ()
    | .ok () =>
      let rc ← Hal.uefiStageTrialBoot targetId prevId
      if rc != 0 then
        sendTcpBytes ("OTA APPLY ERR stage=" ++ Nat.repr rc.toNat ++ "\n").toUTF8 true
        return ()
      ctrlRef.modify fun s => { s with otaReady := false }
      sendTcpBytes ("OTA APPLY OK slot=" ++ targetLbl ++ " len=" ++ Nat.repr readyLen.toNat ++ "\n").toUTF8 true
      if !noReboot then
        Hal.delayMs 50
        Hal.uefiResetCold
      return ()

  if cmd == "BOOT PFSENSE" then
    let pfId ← Hal.pfsenseBootId
    if pfId == 0xFFFF then
      sendTcpBytes "BOOT PFSENSE ERR no_entry\n".toUTF8 true
      return ()
    let rc ← Hal.uefiSetActiveSlot pfId.toUInt16 pfId.toUInt16
    let _ ← Hal.uefiSetBootNext pfId.toUInt16
    if rc == 0 then
      sendTcpBytes ("BOOT PFSENSE OK id=0x" ++ Hal.hexU16 pfId.toUInt16 ++ "\n").toUTF8 true
      Hal.delayMs 50
      Hal.uefiResetCold
    else
      sendTcpBytes ("BOOT PFSENSE ERR status=" ++ Nat.repr rc.toNat ++ "\n").toUTF8 true
    return ()

  if cmd == "PCI" then
    let tbl ← Pci.dumpAllPci
    sendTcpBytes tbl.toUTF8 true
    return ()

  if cmd == "NIC" then
    let tbl ← formatNicTable
    sendTcpBytes tbl.toUTF8 true
    return ()

  if cmd == "DIAG" then
    let bSlot ← Hal.bootSlot
    let slotStr := if bSlot == 1 then "A" else if bSlot == 2 then "B" else "USB"
    let upState := if st.otaCommitted then "COMMITTED" else "TRIAL"
    let hLive ← Hal.heapLive
    let hPeak ← Hal.heapPeak
    let rSum ← Router.compactSummary
    let out ← IntelNic.formatDiag slotStr upState hLive hPeak
      st.fwdOn st.fwdA st.fwdB st.fwdPkts st.fwdBytes st.bridgeMask rSum
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER STATUS" then
    let out ← Router.formatStatus
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER JSON" then
    let out ← Router.formatJson
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER SAVE" then
    let rc ← Router.saveConfigNvram
    if rc == 0 then
      sendTcpBytes "ROUTER SAVE OK nvram=ok\n".toUTF8 true
    else
      sendTcpBytes ("ROUTER SAVE ERR status=" ++ Nat.repr rc.toNat ++ "\n").toUTF8 true
    return ()

  if cmd == "ROUTER RESET" then
    let out ← Router.resetConfigNvram
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER ON" then
    ctrlRef.modify fun s => { s with fwdOn := false, bridgeMask := 0 }
    let out ← Router.setEnabled true
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER OFF" then
    let out ← Router.setEnabled false
    let n ← IntelNic.portCount
    if !st.isQemu && n >= 5 then
      ctrlRef.modify fun s => { s with fwdOn := true, fwdA := 2, fwdB := 4, bridgeMask := defaultHwBridgeMask }
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER FAILOVER" then
    let out ← Router.forceFailover
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER MGMT WAN ON" then
    let out ← Router.setAllowWanMgmt true st.portIdx true
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER MGMT WAN OFF" then
    let out ← Router.setAllowWanMgmt false st.portIdx false
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "ROUTER MGMT WAN OFF FORCE" then
    let out ← Router.setAllowWanMgmt false st.portIdx true
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER PORT " then
    let (pIdx, i1) := parseDecNat bs 12
    let nextTok (off : Nat) : (String × Nat) := Id.run do
      let s := skipSpaces bs off
      let mut e := s
      while e < bs.size && bs.get! e != 0x20 do e := e + 1
      return ((String.fromUTF8? (sliceBytes bs s (e - s))).getD "", e)
    let (roleS, i2) := nextTok i1
    let (flagS, _) := nextTok i2
    let isForce := flagS == "FORCE" || flagS == "force"
    let out ← Router.setPortRole pIdx roleS st.portIdx st.sessLocalIp isForce
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER WANPRIO " then
    let mut off := skipSpaces bs 15
    let mut prio : Array Nat := #[]
    while off < bs.size do
      let s := off
      let mut v : Nat := 0
      while off < bs.size && bs.get! off >= 0x30 && bs.get! off <= 0x39 do
        v := v * 10 + (bs.get! off - 0x30).toNat
        off := off + 1
      if off > s then
        prio := prio.push v
      else
        break
      off := skipSpaces bs off
    let out ← Router.setWanPriority prio
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER SFP " then
    let (pIdx, i1) := parseDecNat bs 11
    let mOff := skipSpaces bs i1
    let mStr := trimAscii ((String.fromUTF8? (sliceBytes bs mOff (bs.size - mOff))).getD "")
    let out ← Router.setPortSfpMode pIdx mStr
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER DNS " then
    let nextTok (off : Nat) : (String × Nat) := Id.run do
      let s := skipSpaces bs off
      let mut e := s
      while e < bs.size && bs.get! e != 0x20 do e := e + 1
      return ((String.fromUTF8? (sliceBytes bs s (e - s))).getD "", e)
    let (t1, i1) := nextTok 11
    if t1 == "ISP" || t1 == "isp" then
      let out ← Router.setDnsConfig true 0 0
      sendTcpBytes out.toUTF8 true
    else
      let (t2, _) := nextTok i1
      let d2S := if t2.length > 0 then t2 else "8.8.8.8"
      match Router.parseIpv4Str t1, Router.parseIpv4Str d2S with
      | some d1, some d2 =>
        let out ← Router.setDnsConfig false d1 d2
        sendTcpBytes out.toUTF8 true
      | _, _ =>
        sendTcpBytes "ROUTER DNS ERR syntax: ROUTER DNS <ISP | ip1 [ip2]>\n".toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER POLICY " then
    let (minBw, i1) := parseDecNat bs 14
    let (maxInf, i2) := parseDecNat bs i1
    let (maxLoss, i3) := parseDecNat bs i2
    let (idleG, i4) := parseDecNat bs i3
    let (bwInt, i5) := parseDecNat bs i4
    let (bwChk, i6) := parseDecNat bs i5
    let (degFo, _) := parseDecNat bs i6
    let out ← Router.setHealthPolicy
      minBw.toUInt32 maxInf.toUInt32 maxLoss.toUInt32 idleG.toUInt32
      bwInt.toUInt32 bwChk.toUInt32 (degFo != 0)
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER BWPROBE " then
    let (pIdx, _) := parseDecNat bs 15
    let out ← Router.triggerBwProbe pIdx
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER HINT " then
    let (pIdx, i1) := parseDecNat bs 12
    let nextTok (off : Nat) : (String × Nat) := Id.run do
      let s := skipSpaces bs off
      let mut e := s
      while e < bs.size && bs.get! e != 0x20 do e := e + 1
      return ((String.fromUTF8? (sliceBytes bs s (e - s))).getD "", e)
    let (stStr, i2) := nextTok i1
    let (reason, _) := nextTok i2
    let out ← Router.setClientHint pIdx stStr reason
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER LAN " then
    let ipStr := trimAscii ((String.fromUTF8? (sliceBytes bs 11 (bs.size - 11))).getD "")
    match Router.parseIpv4Str ipStr with
    | some ip =>
      let out ← Router.setLanIp ip
      sendTcpBytes out.toUTF8 true
    | none =>
      sendTcpBytes "ROUTER LAN ERR invalid IPv4\n".toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER PROBE " then
    let ipStr := trimAscii ((String.fromUTF8? (sliceBytes bs 13 (bs.size - 13))).getD "")
    match Router.parseIpv4Str ipStr with
    | some ip =>
      let out ← Router.setProbeIp ip
      sendTcpBytes out.toUTF8 true
    | none =>
      sendTcpBytes "ROUTER PROBE ERR invalid IPv4\n".toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER WANDHCP " then
    let (pIdx, _) := parseDecNat bs 15
    let out ← Router.setWanDhcp pIdx
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "ROUTER WANSTATIC " then
    let (pIdx, i1) := parseDecNat bs 17
    let nextTok (off : Nat) : (String × Nat) := Id.run do
      let s := skipSpaces bs off
      let mut e := s
      while e < bs.size && bs.get! e != 0x20 do e := e + 1
      return ((String.fromUTF8? (sliceBytes bs s (e - s))).getD "", e)
    let (ipS, i2) := nextTok i1
    let (maskS, i3) := nextTok i2
    let (gwS, i4) := nextTok i3
    let (dnsS0, _) := nextTok i4
    let dnsS := if dnsS0.length > 0 then dnsS0 else "1.1.1.1"
    match Router.parseIpv4Str ipS, Router.parseIpv4Str maskS, Router.parseIpv4Str gwS, Router.parseIpv4Str dnsS with
    | some ip, some mask, some gw, some dns =>
      let out ← Router.setWanStatic pIdx ip mask gw dns
      sendTcpBytes out.toUTF8 true
    | _, _, _, _ =>
      sendTcpBytes "ROUTER WANSTATIC ERR syntax: ROUTER WANSTATIC <port> <ip> <mask> <gw> [dns]\n".toUTF8 true
    return ()

  if cmd == "PEERS" then
    let out ← IntelNic.formatPeers
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "LED " then
    let (pIdx, i1) := parseDecNat bs 4
    let mOff := skipSpaces bs i1
    let mStr := (String.fromUTF8? (sliceBytes bs mOff (bs.size - mOff))).getD "auto"
    let out ← IntelNic.setPortLed pIdx mStr
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "NICREG " then
    let (pIdx, _) := parseDecNat bs 7
    let regs ← IntelNic.dumpPortRegs pIdx
    sendTcpBytes regs.toUTF8 true
    return ()

  if startsWithAscii bs "SFPINFO " then
    let (pIdx, _) := parseDecNat bs 8
    let info ← IntelNic.ixgbeReadSfpEeprom pIdx
    sendTcpBytes info.toUTF8 true
    return ()

  if startsWithAscii bs "SFPDIAG " then
    let (pIdx, _) := parseDecNat bs 8
    let info ← IntelNic.ixgbeSfpDiag pIdx
    sendTcpBytes info.toUTF8 true
    return ()

  if startsWithAscii bs "SFPPHY " then
    let (pIdx, _) := parseDecNat bs 7
    let info ← IntelNic.ixgbeSfpPhyDump pIdx
    sendTcpBytes info.toUTF8 true
    return ()

  if startsWithAscii bs "SFPC45 " then
    let (pIdx, i1) := parseDecNat bs 7
    let opOff := skipSpaces bs i1
    if opOff >= bs.size then
      sendTcpBytes "SFPC45 ERR syntax\n".toUTF8 true
      return ()
    let op := bs.get! opOff
    let isWrite := op == 0x77 || op == 0x57
    if !isWrite && op != 0x72 && op != 0x52 then
      sendTcpBytes "SFPC45 ERR syntax\n".toUTF8 true
      return ()
    let (devad, i2) := parseDecNat bs (opOff + 1)
    let regOff := skipSpaces bs i2
    match parseHexBytes bs regOff 2 with
    | none =>
      sendTcpBytes "SFPC45 ERR syntax\n".toUTF8 true
    | some regB =>
      let reg := rd16Be regB 0
      if !isWrite then
        let out ← IntelNic.ixgbeSfpC45Cmd pIdx false devad.toUInt8 reg 0
        sendTcpBytes out.toUTF8 true
      else
        let valOff := skipSpaces bs (regOff + 4)
        match parseHexBytes bs valOff 2 with
        | none =>
          sendTcpBytes "SFPC45 ERR syntax\n".toUTF8 true
        | some valB =>
          let val := rd16Be valB 0
          let out ← IntelNic.ixgbeSfpC45Cmd pIdx true devad.toUInt8 reg val
          sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "SFPC22 " then
    let (pIdx, i1) := parseDecNat bs 7
    let opOff := skipSpaces bs i1
    if opOff >= bs.size then
      sendTcpBytes "SFPC22 ERR syntax\n".toUTF8 true
      return ()
    let op := bs.get! opOff
    let isWrite := op == 0x77 || op == 0x57
    if !isWrite && op != 0x72 && op != 0x52 then
      sendTcpBytes "SFPC22 ERR syntax\n".toUTF8 true
      return ()
    let (reg, i2) := parseDecNat bs (opOff + 1)
    if !isWrite then
      let out ← IntelNic.ixgbeSfpC22Cmd pIdx false reg.toUInt8 0
      sendTcpBytes out.toUTF8 true
    else
      let valOff := skipSpaces bs i2
      match parseHexBytes bs valOff 2 with
      | none =>
        sendTcpBytes "SFPC22 ERR syntax\n".toUTF8 true
      | some valB =>
        let val := rd16Be valB 0
        let out ← IntelNic.ixgbeSfpC22Cmd pIdx true reg.toUInt8 val
        sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "IXRATE " then
    let (pIdx, i1) := parseDecNat bs 7
    let mOff := skipSpaces bs i1
    let mStr := (String.fromUTF8? (sliceBytes bs mOff (bs.size - mOff))).getD "10g"
    let is10g := mStr != "1g"
    let out ← IntelNic.ixgbeSetRateSelect pIdx is10g
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "IXESDP " then
    let (pIdx, i1) := parseDecNat bs 7
    let hexOff := skipSpaces bs i1
    match parseHexBytes bs hexOff 4 with
    | some valB =>
      let val := rd32Be valB 0
      let out ← IntelNic.ixgbeWriteEsdp pIdx val
      sendTcpBytes out.toUTF8 true
    | none =>
      sendTcpBytes "IXESDP ERR syntax\n".toUTF8 true
    return ()

  if startsWithAscii bs "IXRST " then
    let (pIdx, _) := parseDecNat bs 6
    let out ← IntelNic.ixgbeLinkReset pIdx
    sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "IXMMIO " then
    let (pIdx, i1) := parseDecNat bs 7
    let opOff := skipSpaces bs i1
    if opOff >= bs.size then
      sendTcpBytes "IXMMIO ERR syntax\n".toUTF8 true
      return ()
    let op := bs.get! opOff
    let isWrite := op == 0x77 || op == 0x57
    if !isWrite && op != 0x72 && op != 0x52 then
      sendTcpBytes "IXMMIO ERR syntax\n".toUTF8 true
      return ()
    let offPos := skipSpaces bs (opOff + 1)
    match parseHexBytes bs offPos 3 with
    | none =>
      sendTcpBytes "IXMMIO ERR syntax\n".toUTF8 true
    | some offB =>
      let off : UInt32 := ((offB.get! 0).toUInt32 <<< 16) |||
                          ((offB.get! 1).toUInt32 <<< 8) |||
                          (offB.get! 2).toUInt32
      if !isWrite then
        let out ← IntelNic.ixgbeMmioCmd pIdx false off 0
        sendTcpBytes out.toUTF8 true
      else
        let valPos := skipSpaces bs (offPos + 6)
        match parseHexBytes bs valPos 4 with
        | none =>
          sendTcpBytes "IXMMIO ERR syntax\n".toUTF8 true
        | some valB =>
          let val := rd32Be valB 0
          let out ← IntelNic.ixgbeMmioCmd pIdx true off val
          sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "IXIOSF " || startsWithAscii bs "IXHIC " then
    let isHic := startsWithAscii bs "IXHIC "
    let pfxLen := if isHic then 6 else 7
    let (pIdx, i1) := parseDecNat bs pfxLen
    let opOff := skipSpaces bs i1
    if opOff >= bs.size then
      sendTcpBytes ((if isHic then "IXHIC" else "IXIOSF") ++ " ERR syntax\n").toUTF8 true
      return ()
    let op := bs.get! opOff
    let isWrite := op == 0x77 || op == 0x57
    if !isWrite && op != 0x72 && op != 0x52 then
      sendTcpBytes ((if isHic then "IXHIC" else "IXIOSF") ++ " ERR syntax\n").toUTF8 true
      return ()
    let addrPos := skipSpaces bs (opOff + 1)
    match parseHexBytes bs addrPos 2 with
    | none =>
      sendTcpBytes ((if isHic then "IXHIC" else "IXIOSF") ++ " ERR syntax\n").toUTF8 true
    | some addrB =>
      let addr := rd16Be addrB 0
      if !isWrite then
        let out ←
          if isHic then IntelNic.ixgbeHicPhyCmd pIdx false addr 0
          else IntelNic.ixgbeIosfCmd pIdx false addr.toUInt32 0
        sendTcpBytes out.toUTF8 true
      else
        let valPos := skipSpaces bs (addrPos + 4)
        match parseHexBytes bs valPos 4 with
        | none =>
          sendTcpBytes ((if isHic then "IXHIC" else "IXIOSF") ++ " ERR syntax\n").toUTF8 true
        | some valB =>
          let val := rd32Be valB 0
          let out ←
            if isHic then IntelNic.ixgbeHicPhyCmd pIdx true addr val
            else IntelNic.ixgbeIosfCmd pIdx true addr.toUInt32 val
          sendTcpBytes out.toUTF8 true
    return ()

  if startsWithAscii bs "IXSFI " then
    let (pIdx, i1) := parseDecNat bs 6
    let mOff := skipSpaces bs i1
    let mStr := (String.fromUTF8? (sliceBytes bs mOff (bs.size - mOff))).getD "sr"
    let mode : UInt32 :=
      if mStr == "da" then 0
      else if mStr == "lr" then 2
      else if mStr == "1g" then 3
      else if mStr == "an" then 4
      else if mStr == "2g5" then 5
      else if mStr == "sgmii" then 6
      else 1
    let out ← IntelNic.ixgbeSetupSfi pIdx mode
    sendTcpBytes out.toUTF8 true
    return ()

  if cmd == "FWD OFF" then
    ctrlRef.modify fun s => { s with fwdOn := false, bridgeMask := 0 }
    sendTcpBytes "FWD OFF OK\n".toUTF8 true
    return ()

  if cmd == "FWD AUTO" then
    let _ ← Router.setEnabled false
    ctrlRef.modify fun s => { s with fwdOn := true, fwdA := 2, fwdB := 4, bridgeMask := defaultHwBridgeMask }
    sendTcpBytes ("FWD BRIDGE OK mask=0x" ++ Hal.hexU32 defaultHwBridgeMask ++ "\n").toUTF8 true
    return ()

  if startsWithAscii bs "FWD BRIDGE " then
    let (mVal, _) := parseDecNat bs 11
    let n ← IntelNic.portCount
    let capMask : UInt32 := if n >= 32 then 0xFFFFFFFF else (((1 : UInt32) <<< n.toUInt32) - 1)
    let m : UInt32 := mVal.toUInt32 &&& capMask
    if (m &&& (m - 1)) != 0 then
      let _ ← Router.setEnabled false
      ctrlRef.modify fun s => { s with fwdOn := true, bridgeMask := m }
      sendTcpBytes ("FWD BRIDGE OK mask=0x" ++ Hal.hexU32 m ++ "\n").toUTF8 true
    else
      sendTcpBytes "FWD ERR invalid bridge mask\n".toUTF8 true
    return ()

  if startsWithAscii bs "FWD ON " then
    let (a, i1) := parseDecNat bs 7
    let (b, _) := parseDecNat bs i1
    let n ← IntelNic.portCount
    if a < n && b < n && a != b then
      let _ ← Router.setEnabled false
      let pairMask : UInt32 := ((1 : UInt32) <<< a.toUInt32) ||| ((1 : UInt32) <<< b.toUInt32)
      ctrlRef.modify fun s => { s with fwdOn := true, fwdA := a, fwdB := b, bridgeMask := pairMask }
      sendTcpBytes ("FWD ON OK a=" ++ Nat.repr a ++ " b=" ++ Nat.repr b ++ "\n").toUTF8 true
    else
      sendTcpBytes "FWD ERR invalid ports\n".toUTF8 true
    return ()

  if startsWithAscii bs "BENCH NATCPU " then
    let (rawMs, _) := parseDecNat bs 13
    let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
    let (elMs, pkts, wireB, flows) ← Nat44.natCpuBench durMs
    let denom := if elMs == 0 then 1 else elMs
    let mbps := (wireB * 8) / (denom * 1000)
    let kpps := pkts / denom
    let resp := "BENCH NATCPU OK ms=" ++ Nat.repr elMs.toNat ++
      " pkts=" ++ Nat.repr pkts.toNat ++
      " flows=" ++ Nat.repr flows.toNat ++
      " wire_bytes=" ++ Nat.repr wireB.toNat ++
      " mbps=" ++ Nat.repr mbps.toNat ++
      " kpps=" ++ Nat.repr kpps.toNat ++ "\n"
    sendTcpBytes resp.toUTF8 true
    return ()

  if startsWithAscii bs "BENCH FWD " || startsWithAscii bs "BENCH NAT " then
    let isNat := startsWithAscii bs "BENCH NAT "
    let pfx := if isNat then "NAT" else "FWD"
    let (inPort, i1) := parseDecNat bs 10
    let (outPort, i2) := parseDecNat bs i1
    let (rawMs, i3) := parseDecNat bs i2
    let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
    let (rawMatchP, i4) := parseDecNat bs i3
    let matchPort : UInt16 := rawMatchP.toUInt16
    let ipOff := skipSpaces bs i4
    let macOff := skipSpaces bs (ipOff + 8)
    let dnatPOff := skipSpaces bs (macOff + 12)
    match parseHexBytes bs ipOff 4, parseHexBytes bs macOff 6 with
    | some ipB, some macB =>
      let dnatIp := rd32Be ipB 0
      let (rawDnatP, _) := if dnatPOff < bs.size then parseDecNat bs dnatPOff else (0, dnatPOff)
      let dnatPort : UInt16 := rawDnatP.toUInt16
      let (elMs, rxP, txP, drops, wireB, flows) ←
        Nat44.natBenchZeroCopy inPort outPort isNat matchPort st.localIp dnatIp dnatPort macB durMs
      let denom := if elMs == 0 then 1 else elMs
      let mbps := (wireB * 8) / (denom * 1000)
      let kpps := txP / denom
      let flowFld := if isNat then " flows=" ++ Nat.repr flows.toNat else ""
      let resp := "BENCH " ++ pfx ++ " OK in=" ++ Nat.repr inPort ++
        " out=" ++ Nat.repr outPort ++
        " ms=" ++ Nat.repr elMs.toNat ++
        " rx_pkts=" ++ Nat.repr rxP.toNat ++
        " tx_pkts=" ++ Nat.repr txP.toNat ++
        " drops=" ++ Nat.repr drops.toNat ++
        flowFld ++
        " wire_bytes=" ++ Nat.repr wireB.toNat ++
        " mbps=" ++ Nat.repr mbps.toNat ++
        " kpps=" ++ Nat.repr kpps.toNat ++ "\n"
      sendTcpBytes resp.toUTF8 true
      return ()
    | _, _ =>
      sendTcpBytes ("BENCH " ++ pfx ++ " ERR syntax\n").toUTF8 true
      return ()

  if startsWithAscii bs "BENCH RX " then
    let (portIdx, i1) := parseDecNat bs 9
    let (rawMs, _) := parseDecNat bs i1
    let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
    let (elMs, pkts, payB, wireB) ← IntelNic.rxBenchZeroCopy portIdx 5201 durMs
    let denom := if elMs == 0 then 1 else elMs
    let wireMbps := (wireB * 8) / (denom * 1000)
    let payMbps  := (payB * 8) / (denom * 1000)
    let resp := "BENCH RX OK port=" ++ Nat.repr portIdx ++
      " ms=" ++ Nat.repr elMs.toNat ++
      " pkts=" ++ Nat.repr pkts.toNat ++
      " pay_bytes=" ++ Nat.repr payB.toNat ++
      " wire_bytes=" ++ Nat.repr wireB.toNat ++
      " mbps=" ++ Nat.repr wireMbps.toNat ++
      " pay_mbps=" ++ Nat.repr payMbps.toNat ++ "\n"
    sendTcpBytes resp.toUTF8 true
    return ()

  if startsWithAscii bs "BENCH TX " then
    let (portIdx, i1) := parseDecNat bs 9
    let (rawMs, i2) := parseDecNat bs i1
    let durMs : UInt64 := (if rawMs == 0 then 3000 else min rawMs 10000).toUInt64
    let ipOff := skipSpaces bs i2
    let macOff := skipSpaces bs (ipOff + 8)
    let portOff := skipSpaces bs (macOff + 12)
    match parseHexBytes bs ipOff 4, parseHexBytes bs macOff 6 with
    | some ipB, some macB =>
      let dstIp := rd32Be ipB 0
      let (rawPort, _) := if portOff < bs.size then parseDecNat bs portOff else (5201, portOff)
      let dstPort : UInt16 := (if rawPort == 0 then 5201 else rawPort).toUInt16
      let srcMac ← myMacForPort portIdx
      let payLen : Nat := 1472
      let mut udp := ByteArray.emptyWithCapacity (8 + payLen)
      udp := push16Be udp 5201
      udp := push16Be udp dstPort
      udp := push16Be udp (8 + payLen).toUInt16
      udp := push16Be udp 0
      for i in [:payLen] do udp := udp.push (i &&& 0xFF).toUInt8
      let frame := buildIpv4EthFrame srcMac macB st.localIp dstIp 17 udp
      let (elMs, pkts, wireB) ← IntelNic.txBenchZeroCopy portIdx frame durMs
      let denom := if elMs == 0 then 1 else elMs
      let wireMbps := (wireB * 8) / (denom * 1000)
      let payMbps  := (pkts * payLen.toUInt64 * 8) / (denom * 1000)
      let resp := "BENCH TX OK port=" ++ Nat.repr portIdx ++
        " ms=" ++ Nat.repr elMs.toNat ++
        " pkts=" ++ Nat.repr pkts.toNat ++
        " wire_bytes=" ++ Nat.repr wireB.toNat ++
        " mbps=" ++ Nat.repr wireMbps.toNat ++
        " pay_mbps=" ++ Nat.repr payMbps.toNat ++ "\n"
      sendTcpBytes resp.toUTF8 true
      return ()
    | _, _ =>
      sendTcpBytes "BENCH TX ERR syntax\n".toUTF8 true
      return ()

  if cmd == "RB" then
    sendTcpBytes "REBOOTING\n".toUTF8 true
    Hal.delayMs 50
    Hal.uefiResetCold
    return ()

  sendTcpBytes ("ERR unknown cmd: " ++ cmd ++ "\n").toUTF8 true

private def portIsSfp10g (portIdx : Nat) : BaseIO Bool := do
  match ← IntelNic.getPort? portIdx with
  | some p => return p.nic.deviceId == 0x15C4
  | none => return false

private def processFrame (portIdx : Nat) (myMac : @& ByteArray) (frame : @& ByteArray) : BaseIO Unit := do
  let st0 ← ctrlRef.get
  let rSt ← Router.getState
  if rSt.enabled then
    let handled ← Router.handleFrame portIdx myMac frame st0.localIp
    if handled then return ()
  let myIp :=
    if rSt.enabled && Router.isLanPort rSt portIdx then rSt.lanIp
    else st0.localIp
  let isSfp := (← portIsSfp10g portIdx) && myIp == defaultIp

  -- 1. ARP Request -> ARP Reply (always answer primary mgmt IP, plus dedicated .217 on 10G SFP+ ports)
  if let some arpReply := handleArp myIp myMac frame then
    let _ ← IntelNic.txFrame portIdx arpReply
    return ()
  if isSfp then
    if let some arpReply := handleArp sfp10gIp myMac frame then
      let _ ← IntelNic.txFrame portIdx arpReply
      return ()

  -- 2. ICMP Echo Request -> ICMP Echo Reply
  if let some icmpReply := handleIcmpEcho myIp myMac frame then
    let _ ← IntelNic.txFrame portIdx icmpReply
    return ()
  if isSfp then
    if let some icmpReply := handleIcmpEcho sfp10gIp myMac frame then
      let _ ← IntelNic.txFrame portIdx icmpReply
      return ()

  -- 3. IPv4 TCP to :5112 (or switch non-local frames across active bridge ports when forwarding is active)
  if frame.size < 42 || rd16Be frame 12 != 0x0800 then
    if st0.fwdOn then
      if st0.bridgeMask != 0 then
        let (fp, fb) ← IntelNic.bridgeSlowFrame portIdx st0.bridgeMask frame
        recordForwardStats fp fb
      else if portIdx == st0.fwdA then
        let _ ← IntelNic.txFrame st0.fwdB frame
        recordForwardStats 1 frame.size.toUInt64
      else if portIdx == st0.fwdB then
        let _ ← IntelNic.txFrame st0.fwdA frame
        recordForwardStats 1 frame.size.toUInt64
    return ()

  let ihl := ((frame.get! 14) &&& 0x0F).toNat * 4
  let proto := frame.get! 23
  let dstIp := rd32Be frame 30
  if ihl < 20 then return ()
  if dstIp != myIp && !(isSfp && dstIp == sfp10gIp) then
    if st0.fwdOn then
      if st0.bridgeMask != 0 then
        let (fp, fb) ← IntelNic.bridgeSlowFrame portIdx st0.bridgeMask frame
        recordForwardStats fp fb
      else if portIdx == st0.fwdA then
        let _ ← IntelNic.txFrame st0.fwdB frame
        recordForwardStats 1 frame.size.toUInt64
      else if portIdx == st0.fwdB then
        let _ ← IntelNic.txFrame st0.fwdA frame
        recordForwardStats 1 frame.size.toUInt64
    return ()

  if proto != 6 || frame.size < 14 + ihl + 20 then return ()
  let tcpOff := 14 + ihl
  let srcPort := rd16Be frame tcpOff
  let dstPort := rd16Be frame (tcpOff + 2)
  if dstPort != mgmtPort then return ()

  let seq := rd32Be frame (tcpOff + 4)
  let dataOff := ((frame.get! (tcpOff + 12) >>> 4) &&& 0x0F).toNat * 4
  let flags := frame.get! (tcpOff + 13)
  let ipTotal := (rd16Be frame 16).toNat
  let payOff := tcpOff + dataOff
  let ipEnd := min frame.size (14 + ipTotal)
  let payLen := if ipEnd > payOff then ipEnd - payOff else 0
  let srcIp := rd32Be frame 26
  let srcMac := sliceBytes frame 6 6

  let localSessIp := if isSfp && dstIp == sfp10gIp then sfp10gIp else myIp

  -- RST tears down matching session
  if (flags &&& 0x04) != 0 then
    if st0.phase != .closed && srcIp == st0.peerIp && srcPort == st0.peerPort then
      ctrlRef.set { st0 with phase := .closed, rxBuf := ByteArray.empty }
    return ()

  -- SYN opens fresh session with SYN-ACK only; send "SILOAUTH" + challenge after handshake ACK (RFC 793)
  if (flags &&& 0x02) != 0 then
    let nowMs ← Hal.timeMs
    let otherPeer := srcIp != st0.peerIp || srcPort != st0.peerPort
    let bulkBusy := st0.phase == .rxOta && nowMs < st0.lastActivityMs + 10000
    if bulkBusy || (st0.phase != .closed && otherPeer && nowMs < st0.lastActivityMs + 1500) then
      let rst := buildTcpFrame myMac srcMac localSessIp srcIp mgmtPort srcPort 0 (seq + 1) 0x14 ByteArray.empty
      let _ ← IntelNic.txFrame portIdx rst
      return ()
    let isn := st0.sndSeq + 0x1000
    let ch ← makeChallenge srcIp srcPort seq
    let synAck := buildTcpFrame myMac srcMac localSessIp srcIp mgmtPort srcPort isn (seq + 1) 0x12 ByteArray.empty
    let _ ← IntelNic.txFrame portIdx synAck
    ctrlRef.set { st0 with
      phase := .waitHandshake
      portIdx := portIdx
      sessLocalIp := localSessIp
      peerIp := srcIp
      peerPort := srcPort
      peerMac := srcMac
      sndSeq := isn + 1
      rcvNxt := seq + 1
      challenge := ch
      rxBuf := ByteArray.empty
      lastActivityMs := nowMs }
    return ()

  if st0.phase == .closed || srcIp != st0.peerIp || srcPort != st0.peerPort then return ()

  if (flags &&& 0x01) != 0 then
    let finAck := buildTcpFrame myMac srcMac localSessIp srcIp mgmtPort srcPort st0.sndSeq (seq + payLen.toUInt32 + 1) 0x11 ByteArray.empty
    let _ ← IntelNic.txFrame portIdx finAck
    ctrlRef.set { st0 with phase := .closed, rxBuf := ByteArray.empty }
    return ()

  -- Complete 3-way handshake on client ACK: emit "SILOAUTH" + 32-byte challenge and move to .waitAuth
  let mut stCur := st0
  if stCur.phase == .waitHandshake then
    if (flags &&& 0x10) == 0 then return ()
    let mut hello := "SILOAUTH".toUTF8
    for i in [:stCur.challenge.size] do hello := hello.push (stCur.challenge.get! i)
    let helloPkt := buildTcpFrame myMac srcMac localSessIp srcIp mgmtPort srcPort stCur.sndSeq stCur.rcvNxt 0x18 hello
    let _ ← IntelNic.txFrame portIdx helloPkt
    stCur := { stCur with
      phase := .waitAuth
      sndSeq := stCur.sndSeq + hello.size.toUInt32 }
    ctrlRef.set stCur

  if payLen == 0 then return ()

  let seqDiff := seq - stCur.rcvNxt
  let (trimOff, takeLen) :=
    if seqDiff == 0 then (0, payLen)
    else if seqDiff >= 0x80000000 then
      let overlap := (stCur.rcvNxt - seq).toNat
      if overlap >= payLen then (0, 0) else (overlap, payLen - overlap)
    else (0, 0)
  if takeLen == 0 then
    let dupAck := buildTcpFrame myMac srcMac localSessIp srcIp mgmtPort srcPort stCur.sndSeq stCur.rcvNxt 0x10 ByteArray.empty
    let _ ← IntelNic.txFrame portIdx dupAck
    return ()

  let rcvNxt := stCur.rcvNxt + takeLen.toUInt32
  let pay := sliceBytes frame (payOff + trimOff) takeLen
  let ackPkt := buildTcpFrame myMac srcMac localSessIp srcIp mgmtPort srcPort stCur.sndSeq rcvNxt 0x10 ByteArray.empty
  let _ ← IntelNic.txFrame portIdx ackPkt
  ctrlRef.set { stCur with rcvNxt := rcvNxt }

  match stCur.phase with
  | .waitAuth =>
    let mut acc := stCur.rxBuf
    for i in [:pay.size] do acc := acc.push (pay.get! i)
    if acc.size < 64 then
      let st1 ← ctrlRef.get
      ctrlRef.set { st1 with rxBuf := acc }
      return ()
    let sig := sliceBytes acc 0 64
    let ok := SecpCt.verify sig stCur.challenge adminPubkey
    let st1 ← ctrlRef.get
    if !ok then
      ctrlRef.set { st1 with authErrCount := st1.authErrCount + 1, rxBuf := ByteArray.empty }
      sendTcpBytes "AUTH ERR\n".toUTF8 true
      return ()
    let nowMs ← Hal.timeMs
    let bSlot ← Hal.bootSlot
    let mut committed := st1.otaCommitted
    if !committed && (bSlot == 1 || bSlot == 2) then
      let (prim, sec) := if bSlot == 2 then (bootBId, bootAId) else (bootAId, bootBId)
      if (← Hal.uefiSetActiveSlot prim sec) == 0 then
        committed := true
    ctrlRef.set { st1 with
      phase := .authed
      authOkCount := st1.authOkCount + 1
      rxBuf := ByteArray.empty
      lastActivityMs := nowMs
      otaCommitted := committed }
    sendTcpBytes "AUTH OK\n".toUTF8 false
    if acc.size > 64 then
      handleCommand (sliceBytes acc 64 (acc.size - 64))
  | .authed =>
    handleCommand pay
  | .rxOta =>
    feedOtaChunk pay
  | .waitHandshake => return ()
  | .closed => return ()

/-- Broadcasts a Gratuitous ARP and a compact UDP `:5113` discovery beacon out every
    linked port so the host can spot the Netgate 6100 on the LAN without a serial cable. -/
def sendBeacons : BaseIO Unit := do
  let st ← ctrlRef.get
  let ps ← IntelNic.getPorts
  let upMs ← Hal.timeMs
  let bcastMac := ByteArray.mk #[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
  let nStr := Nat.repr ps.size
  let mut sentPrimary := false
  for i in [:ps.size] do
    let p := ps[i]!
    if p.initialized && p.linkUp then
      let sendIp (bIp : UInt32) : BaseIO Unit := do
        let bIpStr := ipv4Str bIp
        -- 1. Gratuitous ARP Request (spa = tpa = bIp, sha = p.mac)
        let mut arp := ByteArray.emptyWithCapacity 42
        for _ in [:6] do arp := arp.push 0xFF
        for j in [:6] do arp := arp.push (p.mac.get! j)
        arp := push16Be arp 0x0806
        arp := push16Be arp 0x0001
        arp := push16Be arp 0x0800
        arp := (arp.push 6).push 4
        arp := push16Be arp 1
        for j in [:6] do arp := arp.push (p.mac.get! j)
        arp := push32Be arp bIp
        for _ in [:6] do arp := arp.push 0x00
        arp := push32Be arp bIp
        let _ ← IntelNic.txFrame i arp
        -- 2. UDP :5113 discovery beacon
        let msg := ("SILO6100 ip=" ++ bIpStr ++
          " p=" ++ Nat.repr i ++ "/" ++ nStr ++
          " " ++ IntelNic.faceplateName p.nic i ++
          " " ++ Nat.repr p.speedMbps.toNat ++ "M" ++
          " rx=" ++ Nat.repr p.rxPkts.toNat ++
          " tx=" ++ Nat.repr p.txPkts.toNat ++
          " up=" ++ Nat.repr upMs.toNat ++ "ms\n").toUTF8
        let mut udp := ByteArray.emptyWithCapacity (8 + msg.size)
        udp := push16Be udp 5113
        udp := push16Be udp 5113
        udp := push16Be udp (8 + msg.size).toUInt16
        udp := push16Be udp 0
        for j in [:msg.size] do udp := udp.push (msg.get! j)
        let pkt := buildIpv4EthFrame p.mac bcastMac bIp 0xFFFFFFFF 17 udp
        let _ ← IntelNic.txFrame i pkt
      let rSt ← Router.getState
      if rSt.enabled then
        if Router.isWanPort rSt i then
          if rSt.allowWanMgmt then
            if !sentPrimary then
              sendIp st.localIp
              sentPrimary := true
            if st.localIp == defaultIp && p.nic.deviceId == 0x15C4 then
              sendIp sfp10gIp
        else if Router.isLanPort rSt i then
          sendIp rSt.lanIp
      else
        if !sentPrimary then
          sendIp st.localIp
          sentPrimary := true
        if st.localIp == defaultIp && p.nic.deviceId == 0x15C4 then
          sendIp sfp10gIp

/-- Polls every initialized Intel NIC for control-plane & router packets. -/
def pollAllPorts : BaseIO Unit := do
  let ps ← IntelNic.getPorts
  for i in [:ps.size] do
    let mac := ps[i]!.mac
    for _ in [:64] do
      match ← IntelNic.rxPoll i with
      | none => break
      | some frame => processFrame i mac frame

def selfTestNetControl : BaseIO Bool := do
  let myMac := ByteArray.mk #[0x02, 0x51, 0x61, 0x00, 0x00, 0x01]
  let srcMac := ByteArray.mk #[0x64, 0x4B, 0xF0, 0x60, 0x7A, 0x10]
  -- 1. Build synthetic ARP Request and verify ARP Reply
  let mut arpReq := ByteArray.emptyWithCapacity 42
  for _ in [:6] do arpReq := arpReq.push 0xFF
  for i in [:6] do arpReq := arpReq.push (srcMac.get! i)
  arpReq := push16Be arpReq 0x0806
  arpReq := push16Be arpReq 0x0001
  arpReq := push16Be arpReq 0x0800
  arpReq := (arpReq.push 6).push 4
  arpReq := push16Be arpReq 1
  for i in [:6] do arpReq := arpReq.push (srcMac.get! i)
  arpReq := push32Be arpReq 0xC0A80265
  for _ in [:6] do arpReq := arpReq.push 0
  arpReq := push32Be arpReq defaultIp
  let arpOk := match handleArp defaultIp myMac arpReq with
    | some rep => rep.size == 42 && rd16Be rep 20 == 2 && rd32Be rep 28 == defaultIp
    | none => false
  -- 2. Build synthetic ICMP Echo Request and verify Echo Reply
  let icmpReq := (ByteArray.emptyWithCapacity 12 |>.push 8 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 1 |>.push 0 |>.push 2 |>.push 0xAA |>.push 0xBB |>.push 0xCC |>.push 0xDD)
  let ipIcmp := buildIpv4EthFrame srcMac myMac 0xC0A80265 defaultIp 1 icmpReq
  let icmpOk := match handleIcmpEcho defaultIp myMac ipIcmp with
    | some rep => rep.size == ipIcmp.size && rep.get! 34 == 0 && rd32Be rep 26 == defaultIp
    | none => false
  -- 3. TCP checksum sanity (valid frame checksums to 0x0000)
  let tcpPkt := buildTcpFrame myMac srcMac defaultIp 0xC0A80265 5112 40000 100 200 0x18 "AUTH OK\n".toUTF8
  let tcpSeg := sliceBytes tcpPkt 34 (tcpPkt.size - 34)
  let csumOk := tcpChecksum defaultIp 0xC0A80265 tcpSeg == 0
  -- 4. BIP-340 signVerified + verify round-trip
  let testSk := ByteArray.mk (Array.replicate 31 0 |>.push 7)
  let testAux := ByteArray.mk (Array.replicate 32 0x42)
  let testMsg := Secp.Sha256.hash "SILO6100".toUTF8
  let bipOk := (SecpCt.signVerified testSk testMsg testAux).isSome
  let ok := arpOk && icmpOk && csumOk && bipOk
  Hal.serialPuts "X86 NetControl    : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end NetControl

end SiloX86
