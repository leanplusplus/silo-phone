import SiloPlatform.Types

/-! Pure Lean 4 EL1 MirageOS Runtime Backend (`SiloPlatform.PlatformEnv` over EL2 HVC/SPSC Rings). -/

namespace SiloMirage

namespace El1Runtime

@[extern "mirage_console_puts"] opaque consolePuts (s : @& String) : BaseIO Unit
@[extern "mirage_time_ms"] opaque timeMs : BaseIO UInt64
@[extern "mirage_yield"] opaque yield : BaseIO Unit
@[extern "mirage_net_mac"] opaque rawNetMac : BaseIO ByteArray
@[extern "mirage_net_link_up"] opaque netLinkUp : BaseIO UInt8
@[extern "mirage_net_ip"] opaque netIp : BaseIO UInt32
@[extern "mirage_net_gw"] opaque netGw : BaseIO UInt32
@[extern "mirage_net_mask"] opaque netMask : BaseIO UInt32
@[extern "mirage_net_dns"] opaque netDns : BaseIO UInt32
@[extern "mirage_net_rx"] opaque rawNetRx : BaseIO ByteArray
@[extern "mirage_net_tx"] opaque rawNetTx (frame : @& ByteArray) : BaseIO UInt8
@[extern "mirage_net_loopback_inject"] opaque rawLoopbackInject (frame : @& ByteArray) : BaseIO UInt8
@[extern "mirage_heap_live_bytes"] opaque heapLive : BaseIO UInt64
@[extern "mirage_heap_peak_bytes"] opaque heapPeak : BaseIO UInt64
@[extern "mirage_exit"] opaque exit (code : UInt64) : BaseIO Unit

def netConfig : BaseIO SiloPlatform.NetConfig := do
  let mac ← rawNetMac
  let up := (← netLinkUp) != 0
  let ip ← netIp
  let gw ← netGw
  let mask ← netMask
  let dns ← netDns
  let macHi := if mac.size >= 2 then SiloPlatform.read16Be mac 0 else 0x0253
  let macLo := if mac.size >= 6 then SiloPlatform.read32Be mac 2 else 0x494C4F01
  return { linkUp := up, macHi := macHi, macLo := macLo, ipBe := ip, gwBe := gw, maskBe := mask, dnsBe := dns }

def pollRx : BaseIO (Option ByteArray) := do
  let arr ← rawNetRx
  if arr.size == 0 then return none
  return some arr

def sendTx (frame : @& ByteArray) : BaseIO Bool := do
  return (← rawNetTx frame) != 0

def loopbackInject (frame : @& ByteArray) : BaseIO Bool := do
  return (← rawLoopbackInject frame) != 0

def mkPlatformEnv : SiloPlatform.PlatformEnv := {
  console := {
    write := fun bs =>
      match String.fromUTF8? bs with
      | some s => consolePuts s
      | none => pure ()
  }
  clock := { nowMs := timeMs }
  net := {
    netConfig := netConfig
    pollRx    := pollRx
    sendTx    := sendTx
    yieldTick := yield
  }
  display := none
}

end El1Runtime

end SiloMirage
