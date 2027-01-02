import SiloApps.Manifests
import SiloApps.DnsApp
import SiloApps.UptimeApp
import SiloApps.RatchetApp
import SiloApps.Runtime
import SiloApps.CrossbarIntegration

/-! # SiloApps — Isolated Production Network Apps (`silo.net.dns`, `silo.net.uptime`, `silo.crypto.triple_ratchet_zkp`)

Hardware-agnostic, pure Lean 4 network & crypto apps versioned behind `SiloNet.ManifestV2`
and communicating with Core 0 exclusively over `SiloNet.Crossbar` SPSC rings & `CapBroker`.
Zero `BaseIO`, zero MMIO, zero `unsafe`, zero `partial`, zero `extern`. -/

namespace SiloApps

def selfTestAll : Bool :=
  DnsApp.selfTest &&
  UptimeApp.selfTest &&
  RatchetApp.selfTest &&
  Runtime.selfTest &&
  CrossbarIntegration.selfTest

end SiloApps
