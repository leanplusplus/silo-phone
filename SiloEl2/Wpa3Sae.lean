import SiloNet.Wpa3Sae
import SiloEl2.Console

/-! # SiloEl2.Wpa3Sae — Compatibility Re-Export of `SiloNet.Wpa3Sae`

Thin EL2 wrapper over the pure, hardware-agnostic `SiloNet.Wpa3Sae` core (zero `SiloEl2.Tls13`
dependency) plus the `Console`-reporting `selfTestWpa3Sae` entry point. -/

namespace SiloEl2

namespace Wpa3Sae

abbrev U256 := SiloNet.Wpa3Sae.U256
abbrev U320 := SiloNet.Wpa3Sae.U320
abbrev U512 := SiloNet.Wpa3Sae.U512
abbrev P256Pt := SiloNet.Wpa3Sae.P256Pt

abbrev u256Zero := SiloNet.Wpa3Sae.u256Zero
abbrev u256One := SiloNet.Wpa3Sae.u256One
abbrev p256Id := SiloNet.Wpa3Sae.p256Id
abbrev p256P := SiloNet.Wpa3Sae.p256P
abbrev p256B := SiloNet.Wpa3Sae.p256B
abbrev p256N := SiloNet.Wpa3Sae.p256N
abbrev p256A := SiloNet.Wpa3Sae.p256A
abbrev p256Z := SiloNet.Wpa3Sae.p256Z
abbrev p256NMinus1 := SiloNet.Wpa3Sae.p256NMinus1
abbrev p256SqrtExp := SiloNet.Wpa3Sae.p256SqrtExp

abbrev u256FromBeBytes := SiloNet.Wpa3Sae.u256FromBeBytes
abbrev u256ToBeBytes := SiloNet.Wpa3Sae.u256ToBeBytes
abbrev u512FromBeBytes := SiloNet.Wpa3Sae.u512FromBeBytes
abbrev p256ModAddN := SiloNet.Wpa3Sae.p256ModAddN
abbrev p256ModSubN := SiloNet.Wpa3Sae.p256ModSubN
abbrev p256ModNMinus1Plus1 := SiloNet.Wpa3Sae.p256ModNMinus1Plus1
abbrev p256Sqrt := SiloNet.Wpa3Sae.p256Sqrt
abbrev p256PtNeg := SiloNet.Wpa3Sae.p256PtNeg
abbrev p256PtMul := SiloNet.Wpa3Sae.p256PtMul
abbrev p256ToAffine := SiloNet.Wpa3Sae.p256ToAffine
abbrev p256IsOnCurve := SiloNet.Wpa3Sae.p256IsOnCurve

abbrev hmacSha256 := SiloNet.Wpa3Sae.hmacSha256
abbrev hkdfExtract := SiloNet.Wpa3Sae.hkdfExtract
abbrev hkdfExpand := SiloNet.Wpa3Sae.hkdfExpand
abbrev kdfSha256 := SiloNet.Wpa3Sae.kdfSha256
abbrev sswuP256 := SiloNet.Wpa3Sae.sswuP256
abbrev derivePtP256 := SiloNet.Wpa3Sae.derivePtP256
abbrev derivePweH2e := SiloNet.Wpa3Sae.derivePweH2e
abbrev derivePweHnp := SiloNet.Wpa3Sae.derivePweHnp
abbrev generateCommit := SiloNet.Wpa3Sae.generateCommit
abbrev processPeerCommit := SiloNet.Wpa3Sae.processPeerCommit
abbrev computeConfirm := SiloNet.Wpa3Sae.computeConfirm
abbrev derivePtkSha256 := SiloNet.Wpa3Sae.derivePtkSha256

def selfTestWpa3Sae (scratchBase : UInt64) : BaseIO Bool := do
  let ok := SiloNet.Wpa3Sae.selfTest
  Console.puts scratchBase "BPI-R4 Wpa3Sae    : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end Wpa3Sae

end SiloEl2
