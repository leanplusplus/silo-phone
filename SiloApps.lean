import SiloApps.Manifests
import SiloApps.DnsApp
import SiloApps.UptimeApp
import SiloApps.CrossbarIntegration

/-! # SiloApps — Isolated Production Network Apps (`silo.net.dns`, `silo.net.uptime`)

Hardware-agnostic, pure Lean 4 network apps versioned behind `SiloNet.ManifestV2`
and communicating with Core 0 exclusively over `SiloNet.Crossbar` SPSC rings & `CapBroker`.
Zero `BaseIO`, zero MMIO, zero `unsafe`, zero `partial`, zero `extern`. -/

namespace SiloApps

def selfTestAll : Bool :=
  DnsApp.selfTest &&
  UptimeApp.selfTest &&
  CrossbarIntegration.selfTest

end SiloApps
