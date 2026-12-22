# Silo EL2 (`lean-el2-core`)

**Zero-Linux, Pure-Lean 4 ARM64 EL2 Unikernel Phone OS for Google Pixel 10a (`stallion`) and Pixel 9 Pro XL (`komodo`).**

Silo EL2 boots directly at ARM64 **EL2** via RAM-only `fastboot boot` (zero flash partition modification, zero Linux kernel) into a freestanding position-independent image built on a minimal `< 300` LOC C HAL (`el2/el2_hal.c`) plus `pixel_boot.S` and pure-Lean 4 drivers compiled with `lean4-stack-v4`.

Security-sensitive cryptography and resource handles use the `lean4-stack-v4` / `lean4-secret-handles` compiler extensions:
- **`@[secret]`**: constant-time compilation (`PSTATE.DIT`, no FP/SIMD spills, automatic register & stack scrubbing via `lean_scrub_stack` / `lean_memzero_explicit`, audited with `lean-bincheck --strict` on ARM64 and `sail-audit --strict` on x86-64)
- **`@*` linear uniqueness types**: single-ownership resource and DMA/MMIO capability tokens (`Stage2Cage`, `FbSurface`, `UsbDmaArena`, `SpiTouchBus`, `UfsDmaArena`, `Pcie1Bus`, `S2mpuWindow`, `TxDmaSlot`) checked at compile time
- **Compile-time `decide` and theorem proofs**: Stage-2 isolation bounds, S2MPU v9 64 KiB SMPT tables, split-trust OLED bounds (`y >= 152`), protocol wire codecs, and GPIO/CSI/PMIC invariants verified by the Lean kernel at build time

---

## 3-Layer Pure-Lean Architecture

| Layer / Guest | Location | Role |
| :--- | :--- | :--- |
| **Layer 1 — Shared Platform** | `SiloPlatform/` (`SiloPlatform/Types.lean`) | Shared pure-Lean wire types, endianness helpers, and cross-layer invariants |
| **Layer 2 — EL2 Hypervisor & Drivers** | `SiloEl2/` (`SiloEl2.lean`, `SiloEl2/Core.lean`, `el2/el2_hal.c`, `pixel_boot.S`) | ARM64 EL2 Stage-1/Stage-2 MMU cage, HVC/SMC trap dispatcher, `@[secret]` Vault, and all bare-metal hardware drivers |
| **Layer 3 — EL1 MirageOS Guest** | `SiloMirage/` (`SiloMirage.lean`, `SiloMirage/El1Runtime.lean`, `NetStack.lean`, `DnsHttpClient.lean`) | Freestanding pure-Lean EL1 unikernel guest library (`build/mirage_DnsHttpClient.img`, `build/mirage_HelloMirage.img`) |
| **EL1 FramebufferShell UI** | `el1_fb/` (`pixel_el1_fb.c`, `pixel_el1_fb_entry.S`, `pixel_el1_fb.ld`) | PIE EL1 `SILOEL1F` 4-tab Phone OS shell (**Phone**, **Beeper**, **Vault**, **Settings**) rendered via `ln_fb_core`/`ln_ttf` below the EL2 trusted top band |
| **EL1 Signet Winnow Wallet** | `el1_winnow/` (`WinnowEl1.lean`, `winnow_el1_main.c`, `winnow_rt_extra.c`) | Isolated Bitcoin **Signet** wallet guest (`SILOEL1F` + `WINNOW01` tag, `forcedNetwork := some .signet`), hot-swapped from the EL1 Vault tab |

---

## Verified Target Boards

| Board | SoC / Display | Touch / USB Gadget | Sensors / Audio / Connectivity |
| :--- | :--- | :--- | :--- |
| **Google Pixel 10a (`stallion`)** | Tensor G4 / `DECON0` + `DPP0` (`1080x2424` OLED) | FocalTech `FT3683U` (`SPI20`), `DWC3` (`18d1:5111`) | `IMX712` Front (`CSIS6`) & Rear UW (`CSIS1`) + `S5KGN8@0x56` Main (`hsi2c_5`); AoC + dual `TAS2572` smart PA + `CS40L26A`; `BCM4390` Wi-Fi 7; `Exynos 5400` 5G modem; `MAX77779` FG/charger |
| **Google Pixel 9 Pro XL (`komodo`)** | Tensor G4 / `DECON0` + `DPP0` (`1344x2992` OLED) | Synaptics `S3908` TCM (`SPI20`), `DWC3` (`18d1:5110`) | `IMX858` Front (`CSIS6`) & Rear UW (`CSIS1`) + `S5KGNK@0x3D` Main (`hsi2c_5`); AoC + dual `CS35L41` + `CS40L26A`; `BCM4390` Wi-Fi 7; `Exynos 5400` 5G modem; `MAX77779` FG/charger |

---

## Landed Subsystems

| Subsystem | Key Module(s) | Capabilities |
| :--- | :--- | :--- |
| **EL2 Hypervisor, Stage-2 Cage & Vault** | `SiloEl2/Stage2.lean`, `SiloEl2/Vault.lean`, `SiloEl2/Hal.lean` | 32 MiB EL1 Stage-2 cage (`0x98000000` arena, 2 MiB shared page + guest RAM), SMCCC allowlist, fault-safe MMIO probes (`probeRd32`/`probeWr32`), `@[secret]` PIN gate & BLAKE3-XOF/MAC AEAD (`SVL1`) |
| **Split-Trust OLED & EL1 Shell** | `SiloEl2/Oled.lean`, `el1_fb/pixel_el1_fb.c` | EL2-owned top status/notification band (`y < 152`), `HVC_FB_SUBMIT` (`op = 5`) clipping & FNV-1a verification, PIN overlay wipe, 4-tab Phone OS shell |
| **Power, Fuel Gauge & Low-Power Sleep** | `SiloEl2/Power.lean`, `SiloEl2/Oled.lean`, `SiloEl2/Core.lean` | Short `KEY_POWER` (`gpa4-0`) screen-off sleep (`0xFF000000` OLED blank, `DECON0` trigger quiesce, touch pause, `CNTHP_EL2` + GICv3 `WFI` / `WFE` idle polling) with smooth wake on `Power`, incoming SIP call, or Beeper push; 3 s hold `PSCI SYSTEM_OFF`; `VolDown` fastboot failsafe; `MAX77779` (`hsi2c_6`) SOC/Vcell/current/temp/VBUS readout |
| **`SILO_NV1` Encrypted Persistence** | `SiloEl2/NvConfig.lean`, `SiloEl2/Ufs.lean` | Guarded UFS 4.0 LUN0 `klog` tail persistence (`SNVC` payload, BLAKE3 AEAD, read-before-write magic check, strict partition/LBA allowlist) preserving Wi-Fi/Beeper/SIP config across cold reboots |
| **Wi-Fi 7 (`BCM4390`) & Pure-Lean Net** | `SiloEl2/WifiPcie.lean`, `SiloEl2/WifiS2mpu.lean`, `SiloEl2/WifiBoot.lean`, `SiloEl2/WifiWpa.lean`, `SiloEl2/Dhcp.lean`, `SiloEl2/WifiKexec.lean` | UFS `ext4` `vendor_a` firmware boot, PCIe1 RC, `S2MPU_HSI2` 2 MiB DMA cage, WPA2-PSK 4-way handshake (runtime credential zeroization), DHCP/ARP/ICMP/DNS/UDP/TCP, `SDV1` control |
| **Cloudflare TLS 1.3 Beeper & WAN Push** | `SiloEl2/Tls13.lean`, `SiloEl2/Beeper.lean`, `drivers/beeper/silo_msg_hub.py` | Pure-Lean TLS 1.3 (X25519 + ChaCha20-Poly1305 / AES-GCM + SHA-256 SPKI pin verification), LAN `SBP1`/`SBPN` + direct Beeper Client API v5 + off-LAN WAN long-poll push (`silo_msg_hub.py`) with live green notification bar |
| **SIP/VoIP + AoC + `TAS2572` / `CS40L26A`** | `SiloEl2/SipPhone.lean`, `SiloEl2/VoiceCall.lean`, `SiloEl2/Aoc.lean`, `SiloEl2/Audio.lean`, `SiloEl2/TrustyTipc.lean` | RFC 3261/3550 SIP + RTP G.711 µ-law PCMU (LAN UDP & WAN SIP-over-TLS), FF-A Trusty TIPC (`hwmgr.aoc`), GSA AoC superbin boot (`aoc.bin` from `vendor_a`), dual `TAS2572` (`stallion`) / `CS35L41` (`komodo`) smart amps, safe `CS40L26A` haptics (`hapticsEnabledRef`) |
| **Camera Pipeline & Viewfinder** | `SiloEl2/CameraHw.lean`, `SiloEl2/CameraSensor.lean`, `SiloEl2/CameraCsis.lean`, `SiloEl2/CameraDebayer.lean`, `SiloEl2/Camera.lean` | `S2MPG15`/`S2MPG14`/`SLG51002` rails, `pd_ispfe` + `S2MPU_ISPFE` (`0x84600000`), `IMX712` (`CSIS6`/`CSIS1`) & `S5KGN8@0x56` (`hsi2c_5`) on `stallion`, `IMX858` & `S5KGNK` on `komodo`, 1080p RAW10 live viewfinder (`FLIP`/`SNAP`/`BARS`/`EXIT`), in-RAM RGB24 snapshot feedback in EL1 Vault UI, `SCM1` USB capture |
| **5G Baseband (`Exynos 5400`)** | `SiloEl2/ModemPcie.lean`, `SiloEl2/Modem.lean` | PCIe0 RC (`144D:A5A5`), `S2MPU_HSI1` cage, `modem_a` Ext4 TOC Stage-1/Stage-2 boot, `s5910` SIM status, `SIT` Dial/SMS, `RMNET` IPv4 bridge |
| **Signet Winnow Wallet** | `SiloEl2/WinnowHost.lean`, `el1_winnow/WinnowEl1.lean` | Isolated EL1 Signet wallet (`forcedNetwork := some .signet`), RNG/KV/Signet HVC host bridge, Vault-to-Winnow hot-swap |

---

## Building & Verification Gates

### Prerequisites
- `lean4-stack-v4` toolchain (`~/.elan/toolchains/lean4-stack-v4`) and `leanprover/lean4:v4.35.0` (`~/.elan/toolchains/leanprover--lean4---v4.35.0`)
- `leannative-journey-v2` framework (`LN_DIR` / `LN_UK_DIR` / `LN_FB_DIR`)
- Read-only `winnow-lean` checkout (`WINNOW_LEAN_DIR`, default `/Users/posix4e/code/winnow-lean`) for `el1_winnow`
- `qemu-system-aarch64` (`-M virt,virtualization=on`) and `python3` (`libusb-1.0` for host USB-C tools)

### Build & Run Pre-Flight Checks

```bash
# 1. Verify C HAL stays strictly < 300 LOC
wc -l el2/el2_hal.c

# 2. Build PIE EL1 FramebufferShell guest (must report UNDEF=0 non_1027=0)
bash tools/build_el1_fb.sh

# 3. Build PIE EL1 Signet Winnow guest (must report UNDEF=0 non_1027=0)
bash tools/build_winnow_el1.sh

# 4. Optional: build standalone SiloMirage EL1 guest
bash tools/build_mirage.sh DnsHttpClient

# 5. Build EL2 hypervisor + run ARM64 lean-bincheck --strict, x86-64 sail-audit --strict,
#    pack build/silo-lean-el2-boot.img, and run QEMU self-tests
bash tools/build_el2.sh --qemu build/mirage_DnsHttpClient.img
```

QEMU verification succeeds when all self-tests pass and prints `STATUS: ALL CHECKS PASSED!`.

---

## Safe RAM-Only Boot & Host Tools

> **Never flash** `build/silo-lean-el2-boot.img` to persistent partitions. Always use RAM-only `fastboot boot` so a reboot restores stock Android cleanly.

```bash
# RAM-boot into EL2 from bootloader/fastboot mode
fastboot boot build/silo-lean-el2-boot.img

# Inspect boot log, run health checks, or reboot cleanly to fastboot
# (Use SILO_USB_PID=0x5111 for Pixel 10a / stallion; 0x5110 for Pixel 9 Pro XL / komodo)
SILO_USB_PID=0x5111 python3 tools/silo_ctl.py log
SILO_USB_PID=0x5111 python3 tools/silo_ctl.py faults
SILO_USB_PID=0x5111 python3 tools/silo_ctl.py reboot-fb
```

USB console diagnostic commands (`send` / raw bulk OUT):
- `P` / `?` — boot log dump / command help, fault count, USB & heap stats
- `p` / `z` — power/fuel-gauge/`WFI`/`DECON0` telemetry / toggle screen-off sleep & wake
- `C` / `GC\x00..\x07` — camera sensor probe, CSIS diagnostics, and RGB24 capture/viewfinder control
- `W` / `S` / `D` — Wi-Fi UFS firmware boot, scan, and link diagnostics
- `B` / `b` — Beeper sync and status
- `m` / `c` / `x` — 5G modem FDT/TOC probe, Stage-1/2 bring-up, and `S2MPU_HSI1` lock/power-off
- `a` / `A` / `r` / `R` / `k` — AoC/audio probe, SIP status/register, and call answer/hangup
- `N` / `K` / `g` — `SILO_NV1` status, snapshot save to `klog`, and read-only GPT summary
- `F` / `O` — reboot to fastboot / clean `PSCI SYSTEM_OFF`

---

## Security Notes
- No Wi-Fi credentials, API tokens, SPKI private keys, private LAN IPs, or device serial numbers are committed to this repository.
- Runtime Wi-Fi join credentials (`WF_CMD_JOIN_REQ`) and Vault secrets are scrub-zeroized in EL2 RAM immediately after use.
- `S2MPU v9` DMA cages isolate Wi-Fi (`0x84000000`), 5G Modem (`0x84200000`), and Camera WDMA (`0x84600000`) from EL2 kernel/Vault RAM (`0x80000000..0x82000000`) and OLED FB (`0xFA000000..0xFC000000`).
