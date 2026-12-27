# Silo EL2 (`silo-phone`)

**Zero-Linux, Pure-Lean 4 ARM64 EL2 Unikernel Phone OS for Google Pixel 10a (`stallion`) and Pixel 9 Pro XL (`komodo`).**

Silo EL2 boots directly at ARM64 **EL2** via RAM-only `fastboot boot` (zero flash partition modification, zero Linux kernel) into a freestanding position-independent image built on `pixel_boot.S` (2,089 LOC), either the C HAL (`el2/el2_hal.c`, 1,056 LOC) or the pure-Lean native HAL (`el2/El2NativeHal.lean`, 693 LOC + `el2/El2InitRt.lean`, 145 LOC), and Lean 4 drivers compiled with `leanplusplus/lean4:v4.38.0-lnpp.3`.

Security-sensitive cryptography and hardware handles use the Lean++ compiler extensions (`lean-toolchain`: `leanplusplus/lean4:v4.38.0-lnpp.3`):
- **`@[secret]` & `@* SecretBuffer`**: constant-time compilation (`PSTATE.DIT`, no FP/SIMD spills, explicit stack/buffer scrubbing via `SecretBuffer.wipe` / `lean_scrub_stack` / `lean_memzero_explicit`), zero per-word `declassify%` in P-256 arithmetic, and `@* SecretBuffer`-backed signing keys & RFC 6979 state (`SiloEl2/KeyBackend.lean`)
- **Standard AEAD & KDF (`SiloEl2/AeadKdf.lean`)**: pure-Lean RFC 5869 HKDF-SHA256 + RFC 8439 ChaCha20-Poly1305 AEAD protecting `SILO_NV2` persisted configuration (`SiloEl2/NvConfig.lean`)
- **Sealed `@*` hardware capability tokens & fetch-once shared memory (`SiloEl2/Hal.lean`)**: all 9 hardware capability types (`Stage2Cage`, `TxDmaSlot`, `BcmBarWin`, `FbSurface`, `UsbDmaArena`, `SpiTouchBus`, `UfsDmaArena`, `Pcie1Bus`, `S2mpuWindow`) seal their constructors with `private mk ::` and mint exclusively through allowlisted, bounds-checked factories; guest shared memory is read through fetch-once immutable `SharedMemView` snapshots
- **A panic never goes on**: a panic or OOM in EL2 raises the fatal fault (`el2_fatal_halt`): crash screen, then restart. A guest that panics stops for good; MailVault and Winnow are then loaded again from the start (`tools/test_panic_halt.sh`, `tools/test_live_panic.sh`)
- **Checked ABI struct layouts**: `tools/gen_abi_layouts.py` generates both `SiloEl2/AbiLayouts.lean` (with Lean `decide` proofs) and `el2/abi_layouts_check.h` (verified by C11 `_Static_assert(offsetof(...))` / `sizeof` checks against `el2/el2_hal.c`)

---

## Repository Layout: Linked Default Targets vs. Unlinked / Standalone Guest Packages

### 1. Root Lake Package (`lakefile.toml`) — Default Linked Targets

Running `lake build` builds `defaultTargets = ["SiloPlatform", "SiloEl2", "SiloMirage"]` (and `lake build SiloEl1` builds the optional `SiloEl1` library):

| Target / Layer | Location | Build / Link Status | Role |
| :--- | :--- | :--- | :--- |
| **Layer 1 — Shared Platform** | `SiloPlatform/` (`SiloPlatform.lean`, `SiloPlatform/Types.lean`) | Default `lake build` target; linked into `silo-lean-el2.elf` by `tools/build_el2.sh` | Shared pure-Lean wire types, endianness helpers, and cross-layer invariants |
| **Layer 2 — EL2 Hypervisor & Drivers** | `SiloEl2/` (57 modules, one file of proofs, and `Btc/`), `SiloEl2.lean`, `el2/el2_hal.c` (1,056 LOC), `el2/El2NativeHal.lean` (693 LOC), `el2/El2InitRt.lean` (145 LOC), `el2/abi_layouts_check.h`, `pixel_boot.S` (2,089 LOC) | Default `lake build` target; all `SiloEl2` IR units are listed in `tools/build_el2.sh` `MOD_CS` | ARM64 EL2 Stage-1/Stage-2 MMU cage, HVC/SMC trap dispatcher, `@[secret]` Vault/AEAD/P-256, and bare-metal drivers |
| **Layer 3 — EL1 MirageOS Guest Lib** | `SiloMirage/` (`SiloMirage.lean`, `El1Runtime.lean`, `HelloMirage.lean`, `NetStack.lean`, `DnsHttpClient.lean`) | Default `lake build` target; packed into standalone EL1 images only when running `tools/build_mirage.sh` | Freestanding pure-Lean EL1 unikernel guest library |
| **Pure-Lean EL1 Shell Lib (`SiloEl1`)** | `SiloEl1/` (10 modules), `SiloEl1.lean`, `el1_lean/El1NativeHal.lean`, `el1_lean/el1_entry.S` | Non-default root Lake target (`lake build SiloEl1`); packed only via `tools/build_el1_lean.sh` and optionally embedded | Pure-Lean EL1 Phone/Beeper/Vault/Settings/Launcher UI apps |

### 2. Separate / Unlinked EL1 Guest Packages (NOT Linked by Default `lake build`)

The following directories are separate standalone packages or C/assembly EL1 guests. They are **not** compiled by root `lake build` and are **not** linked into `silo-lean-el2.elf` unless separately built and embedded via `SILO_EMBED_*_IMG`:

| Component | Actual Files | Build Script | Role |
| :--- | :--- | :--- | :--- |
| **C EL1 FramebufferShell UI** | `el1_fb/` (`pixel_el1_fb.c`, `pixel_el1_fb_entry.S`, `pixel_el1_fb.ld`, `SiloPhoneWire.h`, `ln_cap_abi.h`) | `tools/build_el1_fb.sh` | PIE EL1 4-tab Phone OS shell (**Phone**, **Beeper**, **Vault**, **Settings**) |
| **EL1 Signet Winnow Wallet** | `el1_winnow/` (`WinnowEl1.lean`, `VaultClient.lean`, `WinnowHost.lean`, `WinnowHvc.lean`, `WinnowInitRt.lean`, `WinnowNativeHal.lean`, `WinnowWire.lean`, `el1_entry.S`, `winnow_el1.ld`) | `tools/build_winnow_el1.sh` | Isolated Bitcoin Signet wallet EL1 guest (separate Lake package) |
| **EL1 MailVault Guest** | `el1_mailvault/` (`CryptoKit.lean`, `MailVaultEl1.lean`, `MailVaultHost.lean`, `MailVaultInitRt.lean`, `MailVaultNativeHal.lean`, `mailvault_el1_entry.S`, `mailvault_el1.ld`) | `tools/build_mailvault_el1.sh` | Isolated EL1 MailVault guest (separate Lake package) |
| **Isolated Service Guests (`SiloGuests`)** | `SiloGuests/` (`NetGuest`, `VoiceGuest`, `RadioGuest`, `MediaGuest`, `Common`, `Tests`), `SiloGuestsRadioMedia/`, `el1_guests/{net_tls,voice,wifi,modem,media}/` | `tools/build_phase2_guests.sh`, `tools/build_phase3_guests.sh` | Separate VMID-isolated EL1 service guests for TLS/Beeper/DHCP, SIP/Voice, Wi-Fi/Modem, and Camera |
| **EL1 Capability Test Guest** | `el1_cap_test/` (`cap_test_main.c`, `cap_test_entry.S`, `cap_test.ld`) | `tools/build_cap_test_el1.sh` | Standalone EL1 Stage-2 / capability regression test binary |

---

## `SiloEl2` Subsystems: Active Boot Core vs. On-Demand / Diagnostic Drivers

`SiloEl2/Btc/` (with `Secp/` and `SecpCt/`) is the vault's Bitcoin signer, for signet ([DESIGN.md](SiloEl2/Btc/DESIGN.md)). The Winnow app holds no recovery words and no keys: it asks EL2, and EL2 shows every payment on a screen of its own (`SiloEl2/VaultScreen.lean`), takes the touch itself and signs. It needs a storage PIN. It has run in QEMU only, not yet on a phone.

All 57 `SiloEl2/*.lean` modules (`TwoSlotsProofs.lean` holds only proofs and is not linked) are imported by `SiloEl2.lean` and built by `lake build SiloEl2`, but their runtime activation differs:

### Active Cold-Boot EL2 Core
| Subsystem | Modules | Capabilities |
| :--- | :--- | :--- |
| **EL2 HAL, Sealed Capabilities & ABI Layouts** | `SiloEl2/Hal.lean`, `SiloEl2/AbiLayouts.lean`, `el2/abi_layouts_check.h` | Sealed `@*` hardware capability tokens, fetch-once `SharedMemView`, SMCCC allowlist, C11 `_Static_assert`-checked `el2_vcpu_ctx` / UFS / GPT layouts |
| **Stage-2 Cage, GICv3, SMP Scheduler & Service Manager** | `SiloEl2/Stage2.lean`, `SiloEl2/Gicv3.lean`, `SiloEl2/Scheduler.lean`, `SiloEl2/ServiceHvcs.lean`, `SiloEl2/ServiceManager.lean`, `SiloEl2/CapBroker.lean`, `SiloEl2/CapJson.lean` | Multi-VMID Stage-2 isolation, 4 KiB W^X enforcement, preemptive `CNTHP` vCPU scheduler, capability-gated JSON IPC |
| **Crypto, Vault, KeyBackend & Encrypted Persistence** | `SiloEl2/Vault.lean`, `SiloEl2/AeadKdf.lean`, `SiloEl2/Drbg.lean`, `SiloEl2/VaultStore.lean`, `SiloEl2/KeyBackend.lean`, `SiloEl2/NvConfig.lean`, `SiloEl2/Ufs.lean`, `SiloEl2/Ext4.lean`, `SiloEl2/BootSlot.lean` | `@[secret]` NIST P-256 + RFC 6979 (`SecretBuffer`), RFC 5869 HKDF-SHA256 + RFC 8439 ChaCha20-Poly1305 `SILO_NV2` persistence, guarded UFS 4.0 LUN0 `klog` storage, one saved wrong-PIN counter with a growing wait, PIN change only with the current PIN (`silo_ctl.py change-pin`) |
| **Console, FDT, Display, Touch, Power, USB & CrashDump** | `SiloEl2/Fdt.lean`, `SiloEl2/Console.lean`, `SiloEl2/DsiPanel.lean`, `SiloEl2/Oled.lean`, `SiloEl2/Touch.lean`, `SiloEl2/Power.lean`, `SiloEl2/Dvfs.lean`, `SiloEl2/Usb.lean`, `SiloEl2/CrashDump.lean`, `SiloEl2/Core.lean` | FDT discovery, split-trust OLED (`y < 176` trusted top bar), SPI20 touch, `MAX77779` power/sleep, DWC3 USB console, structured crash reporting |

### On-Demand Hardware Bring-Up, Protocol & QEMU Self-Test Modules
These modules are compiled into `SiloEl2` and exercised by QEMU self-tests or explicit USB console / runtime commands (not auto-started unconditionally on cold boot unless configured or requested; isolated EL1 counterparts also exist under `SiloGuests/`):
- **Wi-Fi 7 & Networking**: `WifiS2mpu.lean`, `WifiPcie.lean`, `WifiWpa.lean`, `Dhcp.lean`, `WifiBoot.lean`, `WifiKexec.lean`, `Tls13.lean`
- **Messaging & VoIP**: `Beeper.lean`, `SipPhone.lean`, `VoiceCall.lean`, `drivers/beeper/silo_msg_hub.py`
- **5G Modem & Bluetooth**: `ModemPcie.lean`, `ModemFs.lean`, `Modem.lean`, `Bluetooth.lean`
- **Audio, TEE & Secure Element**: `Aoc.lean`, `Audio.lean`, `AudioRing.lean`, `TrustyTipc.lean`, `SecElem.lean`
- **Camera Pipeline**: `CameraHw.lean`, `CameraSensor.lean`, `CameraCsis.lean`, `CameraDebayer.lean`, `CameraRing.lean`, `Camera.lean`

---

## Verified Target Boards

| Board | SoC / Display | Touch / USB Gadget | Sensors / Audio / Connectivity |
| :--- | :--- | :--- | :--- |
| **Google Pixel 10a (`stallion`)** | Tensor G4 / `DECON0` + `DPP0` (`1080x2424` OLED) | FocalTech `FT3683U` (`SPI20`), `DWC3` (`18d1:5111`) | `IMX712` Front (`CSIS6`) & Rear UW (`CSIS1`) + `S5KGN8@0x56` Main (`hsi2c_5`); AoC + dual `TAS2572` + `CS40L26A`; `BCM4390` Wi-Fi 7; `Exynos 5400` 5G modem; `MAX77779` FG/charger |
| **Google Pixel 9 Pro XL (`komodo`)** | Tensor G4 / `DECON0` + `DPP0` (`1344x2992` OLED) | Synaptics `S3908` TCM (`SPI20`), `DWC3` (`18d1:5110`) | `IMX858` Front (`CSIS6`) & Rear UW (`CSIS1`) + `S5KGNK@0x3D` Main (`hsi2c_5`); AoC + dual `CS35L41` + `CS40L26A`; `BCM4390` Wi-Fi 7; `Exynos 5400` 5G modem; `MAX77779` FG/charger |

---

## Building & Verification

### Standalone Lean & ABI Layout Checks (No External Repos Required)

```bash
# 1. Build all root Lean targets with the pinned toolchain (leanplusplus/lean4:v4.38.0-lnpp.3)
lake build SiloPlatform SiloEl2 SiloMirage SiloEl1

# 2. Regenerate and verify C11 _Static_assert ABI struct layouts (vCPU ctx, UFS UTRD/PRDT/UPIU, GPT)
python3 tools/gen_abi_layouts.py
cc -std=c11 -Wall -Wextra -Werror -fsyntax-only -x c el2/abi_layouts_check.h

# 3. Verify RFC 5869 (HKDF-SHA256) and RFC 8439 (ChaCha20-Poly1305) test vectors
lake env lean --stdin <<< $'import SiloEl2.AeadKdf\n#eval SiloEl2.AeadKdf.verifyRfcVectors'
```

### Full Bare-Metal ARM64 Image & QEMU Boot Flow (Optional External Dependencies)

Building full bootable ARM64 images via `tools/build_*.sh` additionally requires an external freestanding runtime (`LN_DIR` / `LN_UK_DIR`), ARM64 LLVM/lld, and `qemu-system-aarch64`. `tools/build_winnow_el1.sh` pins its Winnow and LeanNative commits and fetches them into `build/winnow-src`: from a local checkout (`WINNOW_LEAN_DIR`, `LEANNATIVE_DIR`, or siblings of this repository) when there is one, which it only reads, and otherwise from GitHub:

```bash
# Optional standalone EL1 guests
bash tools/build_el1_fb.sh
bash tools/build_el1_lean.sh
bash tools/build_winnow_el1.sh
bash tools/build_mirage.sh DnsHttpClient

# Pack EL2 ARM64 PIE image and run QEMU self-tests
bash tools/build_el2.sh --qemu build/mirage_DnsHttpClient.img

# More QEMU tests (after the EL2, phase 2, phase 3 and MailVault builds)
bash tools/test_panic_halt.sh   # panics and out-of-range array use stop every guest runtime
bash tools/test_live_panic.sh   # MailVault starts again after a panic; an EL2 panic restarts the phone
bash tools/test_dit_reentry.sh  # guests start with DIT on, and it is on again whenever one traps into EL2
bash tools/test_pin_limit.sh    # wrong PINs, power loss, a damaged counter, a locked phone's cable, and the wallet through every fault of the flash
bash tools/test_ota_write.sh   # a failed flash write or read-back is never reported as success, and never makes the phone choose slot B, or call it good, before boot_b was verified
python3 tools/test_silo_ctl_locked.py  # silo_ctl.py says at once that a phone at the PIN screen refused a command (no phone or QEMU needed)

# The Bitcoin signer from the finger to the signed transaction, with the real Winnow app and a hostile one
# (after tools/build_winnow_el1.sh and tools/build_el2.sh, with LEAN_SILICON set as for them)
bash tools/test_btc_wallet.sh   # one part of it: `test_btc_wallet.sh app`, or finger, pages, hostile, flash
```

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

A phone with a saved PIN starts at the PIN screen, and there it refuses these commands. Unlock it first, on the glass or with `silo_ctl.py unlock-pin <pin>`. For fastboot, volume-down works there too.

---

## Hardware Benchmarks & Engineering Notes

Live Tensor G4 SMP performance snapshots across Phases 1–5 (boot timings, EL2/host UI latency, 4-core lock-contention telemetry, background-load UI jitter, and sleep/wake verification) are tracked in-repo:

- **[bench/BENCHMARK.md](bench/BENCHMARK.md)** — Auto-generated per-board comparison tables (`stallion` & `komodo`) with deltas vs Phase 1 baseline
- **[bench/NOTES.md](bench/NOTES.md)** — Permanent engineering logbook: 4-core Cortex-A520 topology, phase-by-phase takeaways, Tensor G4 hardware invariants, and metric guide
- **[bench/results.jsonl](bench/results.jsonl)** — Raw append-only JSONL benchmark snapshots
- **[tools/silo_bench.py](tools/silo_bench.py)** — Zero-pip-dependency benchmark harness (`--reps`, `--sleep-test`, `--jitter-load`, `--render-only`, `--self-test`)

---

## Security Notes
- No Wi-Fi credentials, API tokens, SPKI private keys, private LAN IPs, hardcoded PIN checks, or device serial numbers are committed to this repository.
- P-256 signing keys, ECDH scalars, and RFC 6979 `K`/`V` state are kept inside `@[secret]` types and `@* SecretBuffer`s with explicit `SecretBuffer.wipe` on exit.
- Persisted `SILO_NV2` configuration uses RFC 5869 HKDF-SHA256 (requiring a 256-bit secret IKM plus per-device DiskGUID salt) and RFC 8439 ChaCha20-Poly1305 AEAD with constant-time tag verification.
- `S2MPU v9` DMA cages isolate Wi-Fi (`0x84000000`), 5G Modem (`0x84200000`), and Camera WDMA (`0x84600000`) from EL2 kernel/Vault RAM (`0x80000000..0x82000000`) and OLED FB (`0xFA000000..0xFC000000`).
