/-! Portable MirageOS / Bare-Metal Platform Abstractions & Stack-Allocated Packet Structs. -/

namespace SiloPlatform

/-- Fixed-layout 802.3 Ethernet header (non-escaping `StackAlloc` candidate). -/
structure EthHdr where
  dstHi : UInt16
  dstLo : UInt32
  srcHi : UInt16
  srcLo : UInt32
  etype : UInt16

/-- Fixed-layout IPv4 header metadata (non-escaping `StackAlloc` candidate). -/
structure Ipv4Hdr where
  srcIp : UInt32
  dstIp : UInt32
  proto : UInt8
  ihl   : UInt16
  totLen : UInt16

/-- Fixed-layout UDP header metadata (non-escaping `StackAlloc` candidate). -/
structure UdpHdr where
  srcPort : UInt16
  dstPort : UInt16
  len     : UInt16

/-- Fixed-layout ARP payload metadata (non-escaping `StackAlloc` candidate). -/
structure ArpHdr where
  op     : UInt16
  shaHi  : UInt16
  shaLo  : UInt32
  spa    : UInt32
  tpa    : UInt32

/-- Network configuration exposed to portable MirageOS unikernels. -/
structure NetConfig where
  linkUp : Bool
  macHi  : UInt16
  macLo  : UInt32
  ipBe   : UInt32
  gwBe   : UInt32
  maskBe : UInt32
  dnsBe  : UInt32

/-- Portable console interface (EL1 HVC console on Pixel/QEMU, stdout/serial on servers). -/
structure PlatformConsole where
  write : ByteArray → BaseIO Unit

/-- Portable monotonic millisecond clock interface. -/
structure PlatformClock where
  nowMs : BaseIO UInt64

/-- Portable raw L2 Ethernet frame interface. -/
structure PlatformNet where
  netConfig : BaseIO NetConfig
  pollRx    : BaseIO (Option ByteArray)
  sendTx    : (@& ByteArray) → BaseIO Bool
  yieldTick : BaseIO Unit

/-- Optional framebuffer display surface (headlessly omitted by server apps). -/
structure PlatformDisplay where
  width  : UInt32
  height : UInt32
  flush  : BaseIO Unit

/-- Bundle of capabilities passed to any portable MirageOS application. -/
structure PlatformEnv where
  console : PlatformConsole
  clock   : PlatformClock
  net     : PlatformNet
  display : Option PlatformDisplay := none

@[inline] def writeStr (c : PlatformConsole) (s : String) : BaseIO Unit :=
  c.write s.toUTF8

@[inline] def read16Be (b : @& ByteArray) (off : Nat) : UInt16 :=
  ((b.get! off).toUInt16 <<< 8) ||| (b.get! (off + 1)).toUInt16

@[inline] def read32Be (b : @& ByteArray) (off : Nat) : UInt32 :=
  ((b.get! off).toUInt32 <<< 24) |||
  ((b.get! (off + 1)).toUInt32 <<< 16) |||
  ((b.get! (off + 2)).toUInt32 <<< 8) |||
  (b.get! (off + 3)).toUInt32

@[inline] def read16Le (b : @& ByteArray) (off : Nat) : UInt16 :=
  (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)

@[inline] def read32Le (b : @& ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

@[inline] def read64Le (b : @& ByteArray) (off : Nat) : UInt64 :=
  (read32Le b off).toUInt64 ||| ((read32Le b (off + 4)).toUInt64 <<< 32)

@[inline] def pushBe16 (b : @* ByteArray) (v : UInt16) : @* ByteArray :=
  (b.push ((v >>> 8).toUInt8)).push v.toUInt8

@[inline] def pushBe32 (b : @* ByteArray) (v : UInt32) : @* ByteArray :=
  (((b.push ((v >>> 24).toUInt8)).push ((v >>> 16).toUInt8)).push ((v >>> 8).toUInt8)).push v.toUInt8

@[inline] def pushLe32 (b : @* ByteArray) (v : UInt32) : @* ByteArray :=
  (((b.push v.toUInt8).push ((v >>> 8).toUInt8)).push ((v >>> 16).toUInt8)).push ((v >>> 24).toUInt8)

@[inline] def pushLe64 (b : @* ByteArray) (v : UInt64) : @* ByteArray :=
  pushLe32 (pushLe32 b v.toUInt32) ((v >>> 32).toUInt32)

@[noinline] def ethHdrSrcMatch (h : @& EthHdr) (wantType : UInt16) : Bool :=
  h.etype == wantType

@[noinline] def ipv4IsUdpFor (ip : @& Ipv4Hdr) (udp : @& UdpHdr) (port : UInt16) : Bool :=
  ip.proto == 17 && udp.dstPort == port

@[noinline] def arpMatchesTarget (arp : @& ArpHdr) (myIp : UInt32) : Bool :=
  arp.op == 1 && myIp != 0 && arp.tpa == myIp

def fmtIpBe (ip : UInt32) : String :=
  Nat.repr ((ip >>> 24) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 16) &&& 0xFF).toNat ++ "." ++
  Nat.repr ((ip >>> 8) &&& 0xFF).toNat ++ "." ++
  Nat.repr (ip &&& 0xFF).toNat

end SiloPlatform
