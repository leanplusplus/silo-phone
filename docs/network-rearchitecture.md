# Silo Network Rearchitecture: Host-Owned Dataplane + Isolated Network Apps

This document captures the locked-in architecture for splitting Silo's monolithic router stack (`SiloX86/Router.lean` 3,049 LOC, `SiloX86/Nat44.lean` 1,615 LOC, `SiloX86/DnsProxy.lean` 444 LOC, `SiloX86/WanProbe.lean` 694 LOC) into a **Host-owned Core 0 universal dataplane** plus isolated pure-network guest Apps running on Cores 1–3 over cache-line-isolated zero-copy SPSC packet rings.

## 1. Platform Model: Hybrid Asymmetric SMP Isolation

Both target ISAs run the same asymmetric 4-core SMP architecture with hardware-enforced per-app memory isolation and zero cross-core hops on the NAT44 fast path:

| ISA / Hardware | Guest Isolation Mechanism | Core Topology |
|---|---|---|
| **ARM64** (`Banana Pi BPI-R4`) | **EL2 Stage-2 (`VTTBR_EL2`)** | 4x Cortex-A73 cores (Core 0 EL2 Host, Cores 1–3 EL1 guests) |
| **ARM64** (`Pixel` Tensor G4) | **EL2 Stage-2 (`VTTBR_EL2`)** | Core 0 EL2 Host + isolated EL1 guest Apps (shared Winnow/LTE model) |
| **x86_64** (`Netgate 6100`) | **Ring-3 + per-app `CR3`/PCID** | 4x Intel Atom C3558 cores (Core 0 Ring-0 Host, Cores 1–3 Ring-3 sandboxes) |

On x86_64, Ring-3 sandboxes enforce strict 4 KiB W^X page tables (`RX` = `U|P`, `RO` = `U|P|NX`, `RW` = `U|P|RW|NX`), supervisor-only (`U=0`) kernel/NAT44/MMIO/IDT/TSS RAM, and hardware `#PF` fault isolation — delivering identical behavior under local Mac QEMU TCG and bare-metal Atom C3558.

Both ISAs share:
- **`SiloNet.Crossbar`** (`SiloNet/Crossbar.lean`) & **`SiloNet.CrossbarProofs`** (`SiloNet/CrossbarProofs.lean`) — zero `BaseIO`, zero MMIO, zero imports from `SiloEl2` or `SiloX86`.
- **`SiloNet.WhirZkp`** (`SiloNet/WhirZkp.lean`) over **`SiloNet.Goldilocks`** (`Fp2`) + SHA-256 (`Secp/Sha256.lean`) — tiny Core 0 hash-only Post-Quantum ZKP verifier (`~298` code LOC verifier core), paired with minimal `ChaCha20-Poly1305` for confidentiality.
- **`SILO_MANIFEST` v2 & `CapBroker`** (`SiloEl2/CapBroker.lean`) — TLV capability gating, `abiVersion` compatibility checks, WHIR ZKP proof slot, crash-window auto-revert, and scoped cross-App IPC.
- **Atomic signed A/B OTA bundles** — hypervisor/host image plus pinned guest blobs verified before commit with hardware watchdog rollback.

## 2. Host Core (Core 0 — Universal Dataplane & Minimal Trust Anchor)

Core 0 stays pinned in privileged mode (EL2 on ARM64 / Ring-0 on x86_64) and owns the universal packet fast path so steady-state forwarding incurs **zero cross-core hops**:

- **Physical NIC/radio DMA rings & L2 switching**.
- **Zero-copy in-place NAT44 + stateful firewall** (`SiloNet.Crossbar.hostRouteFrame` -> `.toHostNat 0`).
- **WAN & LAN DHCPv4** (client + link/ICMP failover, LAN server).
- **40-line fail-open DNS stub** (`.toHostNat flagFailOpen` when the isolated DNS App is absent or crashed).
- **Zero-copy SPSC packet crossbar** (`SiloNet.Crossbar`): fixed-offset classification only (`classifyL2UdpDstPort`: Ethernet EtherType `0x0800`, IPv4 `IHL >= 5`, protocol byte, UDP destination port) — zero DNS/TLS/DoH/blocklist/telemetry parsing on Core 0.
- **`CapBroker` (`SILO_MANIFEST`)**, **`Vault` / `Btc/Signer`** with hypervisor spend caps, **BIP-340 recovery & atomic signed A/B OTA**, and **hardware watchdog** (`SiloEl2/MtkWdt.lean`, `SiloX86/Watchdog.lean`).

### 2.1 Simple Host-Owned Power Management on Core 0

Power management stays 100% simple and Host-owned on Core 0 — **no Android-style wakelocks, Doze managers, JobSchedulers, or per-app power state machines**:

- **Lifecycle (`AWAKE -> DIM -> SLEEP`):** Core 0 owns PMU registers, ACPM, DPU power domains, UFS Auto-Hibern8, and PCIe ASPM L1 directly. Because Core 0 also owns the physical NIC/radio DMA rings, it has exact ground truth on DMA busyness with zero cross-core wakelock RPCs.
- **Secondary core parking:** Before entering `SLEEP`, Core 0 cleanly parks Cores 1–3 via `PSCI_CPU_OFF`, runs the deterministic 5-stage power-down sequence (SICD/CPD + low-rate wakeups, full display teardown, ABL-left-on PDs + `MIF`/`INT` DVFS floor + AoC `0x00D5` sleep, unplugged USB PHY suspend + `PD_HSI0` off, UFS Auto-Hibern8 + clock/PHY gating), and resumes Cores 1–3 on wake.
- **Minimal app boundary (only 2 surfaces):**
  1. Read-only **64 B `PWR1` telemetry snapshot** (`sharedBase + 0x0700`, `SiloEl2/Power.lean`) exposed to Settings and `uptime_measure`.
  2. Two user-preference booleans (**`Battery Saver`**, **`80% Charge Limit`**) persisted in `SILO_NV2` (`flags` bits 10 & 11) via `CapBroker`.

## 3. Isolated Pure-Network Guest Apps (Cores 1–3)

```text
                       +-------------------------------------------+
   Physical NICs  <--> |  Core 0: Host Core (EL2 / Ring-0)         |
   (WAN / LAN / LTE)   |  DMA rings | L2 switch | In-place NAT44   |
                       |  DHCPv4 | 40-line fail-open DNS stub      |
                       |  SPSC Crossbar | CapBroker | Vault/Signer |
                       |  BIP-340 A/B OTA | Hardware Watchdog      |
                       +-----+---------------+---------------+-----+
                             |               |               |
                     disjoint 4 KiB W^X   disjoint 4 KiB W^X   disjoint 4 KiB W^X
                     SPSC ring pair       SPSC ring pair       SPSC ring pair
                     (Stage-2 / CR3)      (Stage-2 / CR3)      (Stage-2 / CR3)
                             |               |               |
                    +--------v------+ +------v--------+ +----v------------+
                    | App 1: DNS    | | App 2:        | | App 3: Winnow   |
                    | :53 UDP/TCP   | | uptime_measure| | LTE Bootstrap   |
                    | *.lan / DoH   | | Telemetry     | | Btc/Signer cap  |
                    | blocklists    | | (read-only)   | | + modem.ops     |
                    +---------------+ +---------------+ +-----------------+
```

1. **DNS App** (x86_64 App 1 / Core 1; ARM64 `VMID 4` / Core 2)
   - LAN `:53` UDP/TCP forwarder and cache.
   - DHCP-lease local zones (`*.lan`) and split-horizon resolution.
   - DoH / DoT upstream transports and blocklists.
   - If the DNS App faults (ARM64 Stage-2 Data Abort `EC=0x24` or x86_64 `#PF` vector 14), Core 0 immediately flips `dnsHealthy := false` (`hostRouteFrame` -> `.toHostNat flagFailOpen`, served by Core 0's 40-line stub), wipes the guest's physical pages and page tables, re-verifies W^X isolation, and hot-restarts the App without interrupting Core 0 NAT44 or Telemetry.
2. **Telemetry / Uptime App (`uptime_measure`)** (x86_64 App 2 / Core 2; ARM64 Stage A test harness `VMID 2` / Core 1; production Core 3 `VMID 6`)
   - Read-only NIC/WAN/DHCP/AP telemetry via `CapBroker`.
   - Per-WAN active probes via a WAN-tagged SPSC ring (`flagWanTagged = 4`).
   - BPI-R4 AP polling authenticated with BIP-340.
   - Advisory failover hints (cannot directly mutate forwarding policy).
   - HMAC-authenticated ingest to Cloudflare `ph4.fralex.art` and read-only LAN presence API for Umbrel.
3. **Winnow LTE Bootstrap App**
   - Unified across Phone (`Exynos 5400`) and Router/AP (M.2/USB LTE backup WAN).
   - Uses vault-backed `Btc/Signer` with strict hypervisor satoshi spend caps plus a scoped `modem.ops` capability to buy/renew eSIM/data over whatever bootstrap path exists.

### 3.1 Simple Default Wi-Fi (Core 0 Fail-Open) + Fancy Wi-Fi App (Isolated EL1)

The exact same **Core 0 fail-open stub + isolated Guest App** pattern used for DNS extends directly to Wi-Fi on both Pixel (`BCM4390`/`BCM4383`) and BPI-R4 (`MT7996`):

- **Simple Default Wi-Fi (Core 0, minimal TCB, OTA-safe fail-open):**
  - Retains S2MPU enforcement and the **zero-copy raw DMA frame pump** on Core 0 (zero cross-core packet hops on multi-Gbps bursts).
  - Runs a safe **2 MiB S2MPU DMA cage**, conservative PCIe link + 64–256-slot MsgBuf rings, basic single-link WPA2/WPA3-SAE join, DHCP, and `SDV1` OTA recovery.
- **Fancy Wi-Fi App (isolated EL1 Guest App via `SILO_MANIFEST` + `CapBroker`, hot-restartable):**
  - Evolves the existing `SiloGuests/` `guest_wifi.img` Stage-2 EL1 skeleton to own the complex Wi-Fi 7 control plane: **320 MHz EHT**, **MLO (5+6 GHz multi-link)**, **roaming / 802.11k/v/r / band steering**, **RNR/6 GHz scan & channel optimization**, and **BLE/Wi-Fi coex**.
  - Requests the **turbo DMA/link profile** (PCIe1 Gen3 + 8 MiB S2MPU cage + 1024–2048 TX/RX rings + `DHD_AGGR_WI_EN` + optional `TX/RX_CSO`) via scoped `wifi.ctrl` / `wifi.turbo_profile` `CapBroker` HVCs.
- **Instant fail-open fault containment:** If the Fancy Wi-Fi App faults or triggers a firmware trap, Core 0 tears down the guest, wipes its Stage-2 pages, and **immediately fails open back to Simple Default Wi-Fi**, keeping OTA, Phone, and recovery online.

## 4. Non-Network Boundary

Umbrel (`ph4-umbrel`) and Cloudflare (`ph4.fralex.art`) retain all non-network workloads for now:

- Home Assistant.
- `ph4-bridge` (lights, cistern, climate).
- `ph4-winnow-gateways` (Tor / I2P).
- Dashboards, alerting, and MCP services.

## 5. SPSC Ring ABI (`SiloNet.Crossbar`)

- Magic: `0x53584252` (`"SXBR"`).
- Geometry: `ringSlots = 64` (`ringMask = 63`), `ringHdrBytes = 4096`, `slotStride = 2048`, `slotHdrBytes = 32`, `maxFrameBytes = 1536`, `ringTotalBytes = 0x21000`, `ringAllocStride = 0x24000`, pair size `0x048000`.
- Cache-line-split header: `offHead = 0x00` (CL0), `offTail = 0x40` (CL1), `offMagic = 0x80`, `offDrops = 0x84`, `offPkts = 0x88`, `offBytes = 0x90`, `offState = 0x98` (CL2).
- Disjoint per-VMID/app offsets (relative to `ringArenaBase`, formally proved 4 KiB-aligned and pairwise disjoint in `SiloNet/CrossbarProofs.lean`):
  - `natRxOff = 0x000000`, `natTxOff = 0x024000` (legacy/reserved slot pair `0x048000`)
  - `dnsRxOff = 0x048000`, `dnsTxOff = 0x06C000` (`VMID 4` / DNS App)
  - `monRxOff = 0x090000`, `monTxOff = 0x0B4000` (`VMID 6` / Telemetry App)
- Slot metadata (32 B): `port` (`UInt16 @ 0`), `flags` (`UInt16 @ 2`), `len` (`UInt32 @ 4`), `seq` (`UInt64 @ 8`), `ts` (`UInt64 @ 16`), `tag` (`UInt64 @ 24`), `data @ 32`.
- Steering decisions (`RouteDecision`): `toHostNat (flags)`, `toVmid (vmid) (flags)`, `drop`.
- Steering flags: `flagFailOpen = 1`, `flagDnsIntercept = 2`, `flagWanTagged = 4`.

## 6. Two-Stage Rollout

1. **Stage A — ARM64 EL2 Stage-2 SMP + Pure-Lean Proofs**:
   - Shared pure-Lean `SiloNet.Crossbar` (`hostRouteFrame`, `RouteDecision.toHostNat`, legacy `routeFrame`) + formal Lean proofs (`SiloNet/CrossbarProofs.lean`: cache-line split, slot bounds/disjointness, ring arena page alignment/disjointness, SPSC boundedness & single-item FIFO, healthy DNS steering, fail-open steering, Host-NAT fast-path proofs, `canTx` port-mask enforcement).
   - 4-core QEMU ARM64 EL2 Stage-2 SMP harness: Core 0 Host NAT44 + Core 1 Telemetry (`VMID 2`) + Core 2 DNS (`VMID 4`), verifying Stage-2 W^X disjointness, zero-drop throughput, hardware Stage-2 Data Abort (`EC=0x24`) isolation, Core 0 fail-open DNS stub continuity, and hot restart.
2. **Stage B — x86_64 Ring-3 `CR3`/PCID SMP + Production Netgate 6100 Parity**:
   - ACPI MADT (`APIC`) discovery + `INIT-SIPI-SIPI` 4-core SMP bring-up + per-app 4-level `CR3`/PCID page tables with strict 4 KiB W^X (`SiloX86/Sandbox.lean`, `SiloX86/Ring3Guests.lean`, `x86_uefi/smp_ring3.{h,c}`).
   - 4-core QEMU q35 (`OVMF`) SMP test suite proving `#PF` (vec 14) isolation, Core 0 Host NAT44 + fail-open DNS continuity, and hot restart, plus `tools/build_netgate6100.sh` regression verification and full `.olean`-indexed `lean-sourcecheck` audit across `SiloNet` + `SiloX86`.

## 7. Explicitly Rejected / Non-Goals

- **Intel VT-x/EPT on x86_64 (permanently killed):** Replaced by pure-Lean Ring-3 + per-app `CR3`/PCID sandboxes. Ring-3 `CR3` gives strict 4 KiB W^X hardware isolation, supervisor-only protection of Core 0 kernel/NAT44 RAM, hardware `#PF` fault containment, simpler TCB, and full parity between local Mac QEMU TCG and bare-metal Atom C3558.
- **Linux microVMs on the router:** Deliberately rejected to preserve the zero-Linux, minimal-TCB, formally audited hypervisor/host surface and deterministic watchdog/OTA recovery.
- **Moving NAT44 off Core 0:** Reverted after evaluating cross-core hop overhead; Host-owned inline NAT44 on Core 0 keeps the steady-state packet fast path local with zero cross-core rings.

## 8. Final Verified Results (Stage A + Stage B + `lean-sourcecheck`)

### Final Verified `lean-sourcecheck` TCB & Complexity Comparison (`sourcecheck 0.2.0`, `v4.38.0-lnpp.4`, full `.olean` index incl. `SiloX86`)

| Module / Group | Code LOC | Total | Funcs | Sum CC | Max CC | CC>30 | `BaseIO` | `.olean` Decls | `provedBy` | Theorems | `ext`/`uns`/`par`/`sorry` | `@[implemented_by]` / Seams |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `SiloX86.Router` | 2,752 | 3,049 | 123 | 1,210 | 137 (`handleFrame`) | 10 | 49 | 190 | 0 | 0 | 0/0/0/0 | 0 / 1 (`writer-reader`, risk 264) |
| `SiloX86.DnsProxy` | 385 | 444 | 30 | 141 | 17 | 0 | 6 | 57 | 0 | 0 | 0/0/0/0 | 0 / 0 |
| `SiloX86.WanProbe` | 585 | 694 | 31 | 237 | 50 (`handleWanProbeFrame`) | 2 | 15 | 102 | 0 | 0 | 0/0/0/0 | 0 / 1 (`stateful`, risk 98) |
| **Monolithic Subtotal** | **3,722** | **4,187** | **184** | **1,588** | **137** | **12** | **70** | **349** | **0** | **0** | **0/0/0/0** | **0 / 2 (`writer-reader` + `stateful`)** |
| `SiloNet.Crossbar` | 356 | 507 | 69 | 152 | 42 (`selfTest`; hot path `natRewriteUdpFrame`=9, `classifyL2UdpDstPort`=8) | 1 | 0* | 95 | 37 (38.9%) | 0 | 0/0/0/0 | 1 (`RouteDecision.ctorIdx`, compiler-gen) / 1 (`tcb`, risk 7.5) |
| `SiloNet.CrossbarProofs` | 117 | 162 | 0 | 0 | 0 | 0 | 0 | 11 | 0 | 11 (0 non-std) | 0/0/0/0 | 0 / 0 |
| **Crossbar + Proofs Subtotal** | **473** | **669** | **69** | **152** | **42** | **1** | **0** | **106** | **37** | **11** | **0/0/0/0** | **1 (compiler-gen) / 1 (`tcb`)** |
| `SiloX86.Sandbox` (harness) | 406 | 472 | 18 | 132 | 95 (`sandboxMain`) | 1 | — | 35 | 0 | 0 | 34/0/0/0 | 0 / 34 (`trust-boundary`) |
| `SiloX86.Ring3Guests` | 183 | 223 | 16 | 42 | 7 | 0 | — | 22 | 0 | 0 | 15/0/0/0 | 0 / 15 (`trust-boundary`) |
| `SiloMirage.CrossbarMonGuest` | 94 | 117 | 9 | 16 | 4 | 0 | — | 18 | 0 | 0 | 14/0/0/0 | 0 / 14 (`trust-boundary`) |
| `SiloMirage.CrossbarDnsGuest` | 124 | 152 | 12 | 27 | 7 | 0 | — | 22 | 0 | 0 | 16/0/0/0 | 0 / 16 (`trust-boundary`) |

- `*` 1 docstring line mentions `BaseIO`; 0 code references.
- Crossbar + Proofs vs Monolithic Subtotal: **-87.3% code LOC** (3,722 → 473), **-90.4% sum CC** (1,588 → 152), **100% `BaseIO` removal** (70 → 0), **0** unproved `writer-reader`/`stateful` seams (vs `encodeConfig->decodeConfig` risk 264 and `recordIcmpOutcomePure` risk 98).
- Repo-wide final `sourcecheck`: `totalCodeLines=150,397`, `declarations=11,555`, `theorems=166` (all clean), `prodDefsProved=1,558`, `proofCoveragePct=15.1%` (reflects 944 newly indexed `SiloX86` decls), `externDecls=310`, `implementedByDecls=52`, `tcbDecls=362`, `unsafeDecls=0`, `partialDecls=0`, `sorries=0`, `nonStandardAxiomDecls=0`, `seamsTotal=527`, `auditClean=true`.
- `#print axioms` (all 11 theorems in `SiloNet.CrossbarProofs`, 0 `sorryAx`): `head_tail_separate_cachelines` & `vmid_ring_arenas_page_aligned_and_disjoint` = none; `ringModel_fifo_single` = `[propext]`; `slot_addrs_disjoint`, `ringModel_push_pop_bounded`, `routeFrame_dns_healthy_steers_to_dns`, `routeFrame_dns_unhealthy_failopen_to_nat`, `hostRouteFrame_normal_stays_on_host`, `hostRouteFrame_dns_healthy_steers_to_dns`, `hostRouteFrame_dns_unhealthy_failopen_to_host`, `canTx_enforces_port_mask` = `[propext, Classical.choice, Quot.sound]`.

### Stage A Verified Results — ARM64 4-Core SMP EL2 Stage-2 (`Host-NAT + Mon + DNS`)

Command: `bash tools/build_crossbar_smp_test.sh` (`qemu-system-aarch64 -M virt,virtualization=on,gic-version=3 -cpu max -smp 4 -m 512M -nographic`, `frq = 1 GHz`).
Artifacts: `build/crossbar_mon_guest.img` & `build/crossbar_dns_guest.img` = `45,220 B` (`bin=45,088 B`, `UNDEF=0`, `rela=3`, `non_1027=0`, `wx_bad_reloc=0`, `RX=[0x0..0xa000) RO=[0xa000..0xb000) RW=[0xb000..0xc000)`); `build/silo-crossbar-smp-test.Image` = `312,472 B`.

| Test | Status | Verified Metrics (independent run) |
|---|---|---|
| XB Test 1: Stage-2 W^X + Disjoint Rings | **PASS** | `monPages=72`, `dnsPages=72`, `sharedRw=0`, `gic=1`, cross-RAM unmapped, `!hasAnyRwxPte` for VMID 2 & 4 |
| XB Test 2: 4-Core SMP Host-NAT + Mon + DNS | **PASS** | `cpus=0x0f`, `monoTicks=1709000` (`monoTpp=834`), `smpTicks=6741000` (`smpTpp=3291`), `natRx=2048`, `natDrops=0`, `monReplies=64`, `monDrops=0`, `dnsReplies=64`, `dnsDrops=0`, `core0Traps=0`, `disp1=1`, `disp2=1` |
| XB Test 3: DNS Stage-2 Fault + Core 0 Fail-Open + Hot Restart | **PASS** | `faultIsolated=1`, `ec=0x24`, `far=0x4c001000`, `faultCore=2`, `monSentinelIntact=1`, `natRx=512`, `natDrops=0`, `monDrops=0`, `failOpenReplies=16` (`10.53.0.99`), `postRestartDnsReplies=16` (`10.53.0.1`), `restartNoRwx=1` |
| Clean Exit (`offState == 1`) | **PASS** | `mon=0`, `dns=0`, `STATUS: ALL CROSSBAR SMP THESIS PROOFS PASSED!` |

(Vs earlier historical NAT-as-guest run `smpTicks=9439000`/`smpTpp=4608`, Host-NAT + Mon + DNS ran **28.6% faster** on QEMU TCG even with both isolated guests active.)

### Stage B Verified Results — x86_64 4-Core SMP + Ring-3 `CR3`/PCID (`Host-NAT + DNS + Mon`)

Command: `bash tools/build_x86_ring3_smp_test.sh` (`qemu-system-x86_64 -machine q35 -cpu max -smp 4 -m 512M -nographic` + OVMF).
Artifacts: `smp_trampoline.S` (`207 B`); `r3_dns` (`elf=72,408 B`, `bin=40,992 B`) & `r3_mon` (`elf=72,368 B`, `bin=40,992 B`), both `UNDEF=0 rela=3 non_R_X86_64_REL=0 wx_bad_reloc=0 RX=[0x0..0x9000) RO=[0x9000..0xa000) RW=[0xa000..0xb000)`; `build/x86_ring3_test/EFI/BOOT/BOOTX64.EFI` (`306K`) + `silo-x86-ring3-test-usb.img` (`40M`).

| Test | Status | Verified Metrics (independent run) |
|---|---|---|
| X86-R3 Test 1: 4-Core SMP + CR3 4K W^X + Disjoint Rings | **PASS** | `cpus=4`, `mask=0x0f`, `pcid=0` (TCG does not advertise CPUID.1:ECX[17]; auto-enables on real HW), `rwxPages=0`, `sharedUserRw=0`, `cr3Disjoint=1`, `dnsPages=326`, `monPages=326` |
| X86-R3 Test 2: Core 0 Host NAT44 + Ring-3 DNS & Mon | **PASS** | `monoTicks=5014000` (`monoTpp=1224`), `smpTicks=7405000` (`smpTpp=1807`), `natRx=4096`, `natDrops=0`, `dnsReplies=64`, `dnsDrops=0`, `monReplies=64`, `monDrops=0`, `core0UserTraps=0` (by construction: Core 0 stays Ring-0), `disp1=1`, `disp2=1` |
| X86-R3 Test 3: Ring-3 DNS `#PF` + Core 0 Fail-Open + Hot Restart | **PASS** | `faultIsolated=1`, `vec=14` (`#PF`), `cr2=0x1c856000` (`natSentinel`), `faultCore=1`, `natSentinelIntact=1`, `natRx=1024`, `natDrops=0`, `monDrops=0`, `failOpenReplies=16` (`10.53.0.99`), `postRestartDnsReplies=16` (`10.53.0.1`), `restartNoRwx=1` |
| Clean Exit (`INT 0x80`) | **PASS** | `dns=0`, `mon=0`, `STATUS: ALL X86 RING-3 SMP THESIS PROOFS PASSED!` |

### Production Netgate 6100 Regression Check

- `bash tools/build_netgate6100.sh`: **PASS** (59 jobs, `PE32+ OK: machine=0x8664 magic=0x020b subsystem=10 (EFI_APPLICATION) sections=4 entry_rva=0x1000 size=814,080 B`, live + dual-boot installer USB images built cleanly, 0 regressions).

(Note: QEMU TCG multiplexes 4 vCPUs on host CPU and copies frames via `Hal.readBytes`/`Hal.writeBytes` through Lean `ByteArray`; bare-metal head-to-head benchmarking against the 9.85G Netgate 6100 `BENCH NATCPU` baseline is the next hardware step.)

## 9. Historical Baseline — Initial Stage A (NAT-as-Guest, Superseded)

*Retained only as the superseded baseline prior to moving NAT44 back to Host Core 0.*

| Test | Status | Verified Metrics |
|---|---|---|
| XB Test 1: Stage-2 W^X + Disjoint Rings | **PASS** | `natPages=72` (`[0x4A000000, 0x4A048000)` RW+XN), `dnsPages=72` (`[0x4A048000, 0x4A090000)` RW+XN), `sharedRw=0`, `gic=1`, cross-RAM unmapped, `!hasAnyRwxPte` for VMID 2 & 4 |
| XB Test 2: 4-Core SMP NAT+DNS Benchmark | **PASS** | `cpus=0x0f`, `frq=1000000000`, `monoTicks=1602000` (`monoTpp=782`), `smpTicks=9439000` (`smpTpp=4608`), `natRx=2048`, `natDrops=0`, `dnsReplies=64`, `dnsDrops=0`, `core0Traps=0`, `disp1=1`, `disp2=1` |
| XB Test 3: DNS Stage-2 Fault + Fail-Open + Hot Restart | **PASS** | `faultIsolated=1`, `ec=0x24`, `far=0x4c001000`, `faultCore=2`, `natSentinelIntact=1`, `natRx=512`, `natDrops=0`, `failOpenReplies=16` (`10.53.0.99`), `postRestartDnsReplies=16` (`10.53.0.1`), `restartNoRwx=1` |
| Clean Exit (`offState == 1`) | **PASS** | `nat=0`, `dns=0`, `STATUS: ALL CROSSBAR SMP THESIS PROOFS PASSED!` |

## 10. Unified 4-Track Hardware Bring-Up & Optimization Roadmap (`sw8-silo-phone`)

Four isolated, sequenced PR tracks branch from `sw8-silo-phone` `main` (`358cc29`, containing PR #44 BFU/AFU PIN + Wi-Fi 7 fixes and PR #45 Battery/ASPM L1/Stage-2 W^X fixes; Track 1 extends `feat/wifi7-throughput-fastpath` `e5ab21b`):

| Track (PR) | Branch / Worktree | Target | Key Changes |
|---|---|---|---|
| **Track 1 (PR 1): Wi-Fi 7 Turbo** | `feat/wifi7-throughput-fastpath` (`e5ab21b`+, `sw8-silo-phone`) | **`458/257 Mbps -> 1.5–2+ Gbps`** | Expand Wi-Fi S2MPU DMA cage `2 MiB -> 8 MiB` (disjoint from Modem `0x84200000`, UFS `0x84400000`, Camera `0x84600000`), PCIe1 Gen1 -> Gen3 upshift (`+0xA0`/`+0x80C` + MPS/MRRS), fix `pciedev_shared_t` (`host_trap_addr` `+0x58`, `host_cap2` `+0x70`, `host_cap3` `+0x74`, `aggr_sh_info` `+0x84`) + `HOSTCAP_H2D_DAR` + `DHD_AGGR_WI_EN = 0x0E` + batched TX doorbell (up to 48), bring-up iovars (`ampdu_ba_wsize=64`, `txbf=1`, `frameburst=1`, `vht_features\|=0x7`, `allmulti=0`, 6 GHz `bw_cap`), and `SiloBpiR4` 6 GHz `bw6g = 320` MHz. |
| **Track 2 (PR 2): Tensor G4 Deep Standby** | `feat/tensor-g4-deep-standby` (`358cc29`+, `sw8-track2-power`) | **`542 mW -> <80 mW`** | 5 host-owned stages gated behind per-stage `'E*'` bench toggles on Core 0: (1) SICD/CPD (`PMU_INFORM0`, `CPU_INFORM[0]`, real FDT `psciParams`, stop 66 Hz / 4 ms sleep wakeups), (2) full display teardown (`DSIM0` ULPS, D-PHY ISO, `DECON0`, `PD_DPUB`/`DPUF0`/`DPUF1`, panel rails), (3) ABL-left-on PDs (`G3D`/`TPU`/`AUR`/`ISPFE`/`MFC`) + `MIF`/`INT` DVFS floor + AoC `0x00D5` sleep, (4) USB PHY suspend + `PD_HSI0` off strictly guarded on `!vbusPres`, (5) UFS Auto-Hibern8 (`AHIT = 0x080A`) + `HCI_CLKSTOP_CTRL`/`HCI_FORCE_HCS`. |
| **Track 3 (PR 3): `super` `liblp` RO Inspect** | `feat/super-liblp-ro-inspect` (`358cc29`+, `sw8-track3-liblp`) | **Read-only `vendor_b` visibility** | Parse `LpMetadataGeometry` (`0x616c4467`, primary `+1` / backup `+2`), Slot `0`/`1` `LpMetadataHeader` (`0x414C5030`), and multi-extent `LpMetadataPartition`/`LpMetadataExtent` in `SiloEl2/Ufs.lean` + read-only console probe for `/vendor/etc/init/*storage*`, `*fingerprint*`, `qfs4008`, and panel DT/DCS configs. Strictly no `TrustyTipc`, RPMB `0xC4`, `storageproxyd`, or `'T9'` apploader changes. |
| **Track 4 (PR 4): `stallion` Modem + AoC Audio** | `feat/stallion-modem-aoc-fixes` (`358cc29`+, `sw8-track4-modem-aoc`) | **Gen3 x2 + AEC/voice fixes** | `Aoc.lean`/`Audio.lean`: fix speaker AEC `0x0144` byte 9 (`4 -> 0`), fix cellular voice mic mask `0x00E9` (`key = 0 -> 1`), earpiece vs speaker smart-amp mode, VoIP UL AEC, BT SCO/HFP. `Modem.lean`/`ModemPcie.lean`: wire `isStallion`, set `ds_det = 1`, verify `TOC[1]`/`TOC[2]` `0xB400` split, add `AOC_PCIE_WINDOW_START (0x195FD000, 0x3000)` to `modemS2mpuCageDual`, add `CP2AP_WAKEUP == 1` guard + L1SS restore, Zuma `ch_num == 0` PHY tuning, and Stage-2 relink **Gen3 x2**. |

### Hardware & Repository Guardrails

- **RAM-boot ONLY (`fastboot boot`):** Never flash `boot_a`/`boot_b` without explicit approval; never touch `boot_a` (Stock Android lives on Slot B `system_b`/`vendor_b` in `super` on both `komodo` and `stallion`).
- **Toolchain & Audit:** Stay pinned on `leanplusplus/lean4:v4.38.0-lnpp.4`; never use `SKIP_BINCHECK=1` for final PR verification.
- **Authorship & Hygiene:** Human-only commit author (zero AI `Co-authored-by:` trailers, no `claude/`/`codex/` branches); zero Wi-Fi PSKs, credentials, or device serials in tracked files or commits.
- **Host/Guest Boundary:** Power management remains Host-owned on Core 0; Wi-Fi retains Simple Default Wi-Fi on Core 0 with Fancy Wi-Fi App isolated in EL1; **no Android wakelocks, Doze managers, or Linux microVMs** on the router or phone core.

## 11. Core 0 PQ ZKP Verifier, Triple Ratchet ZKP & `SILO_MANIFEST` v2

To keep Core 0's cryptographic TCB minimal and post-quantum sound, Core 0 ships **one tiny hash-only Post-Quantum ZKP verifier** (zero elliptic curves, zero lattices, zero trusted setup) paired with minimal `ChaCha20-Poly1305` for confidentiality. All other crypto and network protocols (`BIP-340`, `ML-KEM`, `SLH-DSA`, `TLS`, `Triple Ratchet ZKP`, `DNS`, `uptime_measure`, `Fancy Wi-Fi`, `Winnow`) live as versioned isolated Apps behind `SILO_MANIFEST` v2.

### 11.1 WHIR + Sumcheck PQ ZKP Verifier (`SiloNet/{Goldilocks,WhirZkp,WhirZkpProofs}.lean`, commit `cd278f9`)

- **Field (`SiloNet/Goldilocks.lean`, 253 code LOC):** Goldilocks prime `p = 2^64 - 2^32 + 1 = 18446744069414584321` (`Fp` canonical `UInt64 < p`) with exact `add`/`sub`/`mul`/`neg`/`pow`/`inv`/`w32`/`twoAdicRoot`, quadratic extension `Fp2 = Fp[u]/(u^2 - 7)` (128-bit field soundness, 16 B LE), and radix-2 Cooley-Tukey NTT/INTT + `rsEncodeFp2`.
- **WHIR + Sumcheck (`SiloNet/WhirZkp.lean`, 481 code LOC; verifier core = 298 code LOC, ~335 incl. `verifyManifestProof`):**
  - Domain-separated SHA-256 Fiat-Shamir `Transcript` (`absorbBytes`, `absorbFp2`, `squeezeFp2`, `squeezeIndex`).
  - Binary SHA-256 Merkle tree (`0x00` leaf / `0x01` internal-node prefix to prevent second-preimage attacks).
  - Degree-2/3 `SumcheckRound` folding prover + tiny Core 0 verifier (`foldingFactor = 2`, out-of-domain sampling, STIR-style shift/query openings folded into the running Sumcheck, final direct polynomial check).
  - `PolicyStatement` + single-call Core 0 `verifyManifestProof` authenticating `manifestHash`, `rootCommitment`, `abiVersion`, and `appVersion`.
- **Formal Proofs (`SiloNet/WhirZkpProofs.lean`, 190 code LOC, 23 theorems, 0 `sorry`, 0 `Lean.ofReduceBool`):**
  - Goldilocks canonical reduction bounds (`fp_{add,sub,mul}_lt_p`), field laws (`fp_{add,mul}_comm`, `fp_add_zero`, `fp_mul_one`, `fp_mul_zero`, `fp_add_neg_self`, `fp2_{add,mul}_comm`, `fp2_mul_one`).
  - `fp2_nonresidue_seven` (`7^((p-1)/2) = p - 1`, kernel-reduced via 16-step `powModState` checkpoints — zero `native_decide`), `w32_primitive_order`.
  - `merkle_domain_separation`, `sumcheck_round_soundness_check`, and boundary rejection theorems (`whir_verify_rejects_{bad_round_count,empty_queries,wrong_commitment}`).
- **Verified checks:** `lake build SiloNet` (57 jobs, 0 errors/warnings/sorry); `#eval SiloNet.selfTestAll = true`; full negative tamper suite rejects flipped manifest byte, tampered Sumcheck coeff, tampered Merkle sibling, wrong root commitment, tampered final poly, bad `abiVersion`, bad `appVersion`, bad OOD sample, and bad claimed value.
- **`lean-sourcecheck` (`sourcecheck 0.2.0`):** `11,799` decls (`15.7%` proved, up from `15.1%`), `362` TCB (**`+0` new TCB**); all 4 new modules have `0` `BaseIO`, `0` `extern`, `0` `unsafe`, `0` `partial`, `0` `sorry`, `0` `implemented_by`, `0` non-standard axioms, and `0` `CC > 30` (`maxCC = 17` in `whirVerifyBody`, `maxCC = 14` in `verifyRatchetTransition`).

### 11.2 Triple Ratchet ZKP App Model (`SiloNet/TripleRatchetZkp.lean`, 194 code LOC)

- Pure model for the versioned `silo.crypto.triple_ratchet_zkp` App.
- Tracks 3-ratchet epoch state (`symChainKey`, `dhPub`/`dhEpoch`, `pqKemEpoch`, `epochCounter`, `groupRoot`) with `stepEpoch` combining symmetric KDF + classical DH + PQ KEM secrets via domain-separated SHA-256 KDF and `wipeState` zeroing prior epoch material (designed for linear `@* SecretBuffer` wiping in EL1/Ring-3).
- Produces a `WhirProof` proving valid epoch transition `epoch -> epoch + 1` under the authorized `groupRoot` without revealing device identity.
- `selfTest` passes valid transitions and rejects replay, rollback, fork, rogue-group, PQ-epoch regression, and tampered proofs.

### 11.3 `SILO_MANIFEST` v2 Contract & Auto-Revert

Versioned isolated Apps (`silo.net.dns`, `silo.net.uptime`, `silo.net.wifi_fancy`, `silo.net.winnow_lte`, `silo.crypto.triple_ratchet_zkp`) bind to Core 0 through `SILO_MANIFEST` v2 (`magic = "SLMN0002"`):

- **Identity & versioning:** `appId`, `appVerMajor/Minor/Patch`, `gitSha8`, `imageSha256` (32 B).
- **ABI compatibility gate:** Core 0 enforces `minCoreAbi <= coreAbi <= maxCoreAbi` before launch or hot-swap; incompatible Apps are refused cleanly.
- **Scoped capabilities & PQ proof slot:** `capMask64` intersected monotonically with Core 0 policy (no App can self-grant capabilities), plus `zkpProofOff`/`zkpProofLen` pointing to the Core 0-verified WHIR PQ ZKP proof.
- **Crash-window auto-revert:** Each App runs in `bundled | hotSwapped | revertedFailOpen` with a bounded crash window (default: 3 crashes within 60 s triggers automatic revert to the bundled App version or Core 0's minimal fail-open stub — DNS stub or Simple Default Wi-Fi).
