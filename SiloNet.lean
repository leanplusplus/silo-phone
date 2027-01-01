import SiloNet.Packet
import SiloNet.Bip340Auth
import SiloNet.Sha256Slice
import SiloNet.Wpa3Sae
import SiloNet.WifiIe
import SiloNet.Crossbar
import SiloNet.CrossbarProofs

/-! # SiloNet — Pure, Hardware-Agnostic Protocol & Crypto Core

Shared across ARM64 EL2 (`SiloBpiR4`, `SiloEl2`) and x86_64 UEFI (`SiloX86`).
Zero MMIO, zero HAL, zero `BaseIO` dependencies. -/

namespace SiloNet

def selfTestAll : Bool :=
  Packet.selfTest &&
  Bip340Auth.selfTest &&
  Wpa3Sae.selfTest &&
  WifiIe.selfTest &&
  Crossbar.selfTest

end SiloNet
