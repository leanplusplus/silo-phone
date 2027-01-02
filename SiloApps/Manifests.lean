import SiloNet.ManifestV2

/-! # SiloApps.Manifests — Canonical `SILO_MANIFEST` v2 Declarations for Isolated Network Apps

Separates Core 0 manifest metadata from the freestanding guest runtime modules
(`SiloApps.DnsApp`, `SiloApps.UptimeApp`) so Ring-3 / EL1 guest ELFs stay minimal. -/

namespace SiloApps

open SiloNet.ManifestV2

/-- Canonical `SILO_MANIFEST` v2 declaration for `silo.net.dns` v1.0.0. -/
def dnsManifest (imageSha256 : ByteArray := zeroSha256) (gitSha8 : UInt64 := 0) : ManifestV2 := {
  appId := "silo.net.dns"
  appVerMajor := 1
  appVerMinor := 0
  appVerPatch := 0
  gitSha8 := gitSha8
  minCoreAbi := coreAbiV2
  maxCoreAbi := coreAbiV2
  capMask64 := CAP_NET_DNS_BIND
  imageSha256 := imageSha256
  zkpProofOff := 0
  zkpProofLen := 0
  maxCrashWindowSec := 60
  maxCrashesBeforeRevert := 3
}

/-- Canonical `SILO_MANIFEST` v2 declaration for `silo.net.uptime` v1.0.0. -/
def uptimeManifest (imageSha256 : ByteArray := zeroSha256) (gitSha8 : UInt64 := 0) : ManifestV2 := {
  appId := "silo.net.uptime"
  appVerMajor := 1
  appVerMinor := 0
  appVerPatch := 0
  gitSha8 := gitSha8
  minCoreAbi := coreAbiV2
  maxCoreAbi := coreAbiV2
  capMask64 :=
    CAP_NET_TELEMETRY_READ |||
    CAP_NET_WAN_PROBE_TAG |||
    CAP_NET_FAILOVER_HINT |||
    CAP_NET_HTTP_INGEST
  imageSha256 := imageSha256
  zkpProofOff := 0
  zkpProofLen := 0
  maxCrashWindowSec := 60
  maxCrashesBeforeRevert := 3
}

/-- Canonical `SILO_MANIFEST` v2 declaration for `silo.crypto.triple_ratchet_zkp` v1.0.0. -/
def ratchetManifest (imageSha256 : ByteArray := zeroSha256) (gitSha8 : UInt64 := 0)
    (zkpProofOff : UInt32 := 0x10000) (zkpProofLen : UInt32 := 2048) : ManifestV2 := {
  appId := "silo.crypto.triple_ratchet_zkp"
  appVerMajor := 1
  appVerMinor := 0
  appVerPatch := 0
  gitSha8 := gitSha8
  minCoreAbi := coreAbiV2
  maxCoreAbi := coreAbiV2
  capMask64 := CAP_CRYPTO_WHIR_VERIFIED
  imageSha256 := imageSha256
  zkpProofOff := zkpProofOff
  zkpProofLen := zkpProofLen
  maxCrashWindowSec := 60
  maxCrashesBeforeRevert := 3
}

end SiloApps
