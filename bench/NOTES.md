# Silo EL2 SMP Engineering & Performance Notes

Permanent engineering logbook accompanying the auto-generated tables in [BENCHMARK.md](BENCHMARK.md) and raw snapshots in [results.jsonl](results.jsonl). Updated manually per phase; never overwritten by `tools/silo_bench.py`.

---

## 4-Core Tensor G4 SMP Topology

Silo EL2 runs across all 4 Little Cortex-A520 cores on Tensor G4 (`stallion` / Pixel 10a and `komodo` / Pixel 9 Pro XL) with Stage-2 4 KiB W^X enforcement (`0-RWX`) across all guest VMIDs:

| Core | MPIDR (`Aff1`) | Owned Workload / VMIDs | Notes |
| :--- | :--- | :--- | :--- |
| **CPU 0** | `0x81000000` | Interactive UI / Touch / OLED / USB (`VMID 0/1`) + EL2 orchestrator | Never blocked by modem, Wi-Fi scan, or Beeper TLS |
| **CPU 1** | `0x81000100` | `NetTls` (`VMID 2`) + `Voice` (`VMID 3`) | TLS/Beeper/DHCP & SIP/RTP voice service VMs |
| **CPU 2** | `0x81000200` | `Wifi` (`VMID 4`) + `Modem` (`VMID 5`) | BCM4390 Wi-Fi 7 & Exynos 5400 5G radio service VMs |
| **CPU 3** | `0x81000300` | `Media` (`VMID 6`, NEON enabled) | Isolated camera/debayer VM (`CPTR_EL2.TFP=0` scoped to Core 3) |

- **Default live mask:** `SM=0x1F` (all 5 isolated EL1 service VMs active, `0-RWX` Stage-2 verified).
- **Power management:** Screen sleep (`z`) powers off all 3 secondary cores via `PSCI_CPU_OFF` (`0x84000002`), dropping `cpus=0x0f -> 0x01`; wake (`z`) brings CPUs `1..3` back online in parallel via `PSCI_CPU_ON_64` (`0xC4000003`).

---

## Phase-by-Phase Progression & Quantitative Takeaways

- **Phase 1 (`dbb9f5e`, PR #10 — 2-Core SMP Baseline):**
  - 2-core SMP (`SM=0x03`, `NetTls` + `Voice` on Core 1), `NvConfig` write deduplication (`NV1 SAVE: SKIP unchanged`), WAN SIP LAN-clobber guard (`KEEP wan_sip_active`), and bounded Beeper fail-fast.
  - Baselines (`stallion` / `komodo`): `bootTot=1582 ms` (`svc=94 ms`) / `svc=47 ms`, `phone_open` EL2 `13 ms` on both, `keypad_tap` EL2 `14.5 ms` / `12.0 ms`, `idlePct=93%` / `90%`, `faults=0`.
- **Phase 2 (`0160ac5`, PR #12 — 4-Core Cortex-A520 Scaling):**
  - Scaled live SMP to 4 Little cores (`cpus=0x0f`), added per-core 64 KiB stacks & 4-slot HAL/GICv3 state, and fixed two live-silicon bugs caught during soak:
    1. Switched `PSCI_CPU_ON_64` from a serial `500000`-iter spin to parallel power-on with a `300 ms` `CNTPCT_EL0` deadline — cutting `svc` bring-up from `351 ms` to **`105 ms`** (`+11 ms` vs 2-core) and deterministically latching `expectedOnlineMask=0x0F`.
    2. Added `Scheduler.parkVcpu` so unenabled VMIDs (`4/5/6` under `SM=0x03`) stay parked in `stateBlocked` (`disp2=0 disp3=0 irq2=0 irq3=0`) instead of running one-shot loopback suites on cold boot.
  - `stallion` `keypad_tap` EL2 improved `-3.5 ms` (`11.0 ms`), `scroll` `-3.0 ms` (`16.5 ms`), sleep transition `-42 ms` (`644 ms`), `faults=0`.
- **Phase 3 (`115650e`, PR #14 — Full 5-VM `SM=0x1F` + Non-Blocking Async Offloads):**
  - Activated all 5 isolated EL1 VMs (`SM=0x1F`) across Cores 1–3 (`svc=106 ms`, `+1 ms` over Phase 2), added live-SMP-safe `runServiceMboxCmd` (preserving `liveSmpTrapHook`), and routed both Wi-Fi and LTE `rmnet0` frames through `pumpNetL2BridgeOnce`.
  - Replaced blocking Core 0 bring-up and network operations with cooperative chunked state machines (`Modem.startBringupAsync`/`stepBringupAsync` `<= 15 ms`/tick, async `Beeper`, `VoiceCall`, and `WifiBoot`) plus `routeEpochRef` and fast LTE failover (`missCnt >= 1`).
  - Eliminated the 45 s cold-boot Core 0 freeze during 86 MB modem UDL + LTE attach on `komodo`: EL2 UI taps stayed **`5–20 ms`** (`13–14 ms` typical) throughout bring-up, and `--jitter-load` stayed `14/22/23 ms` EL2 (`12/12` ok) under background `B`/`S`/`R` activity.
- **Phase 4 (`8ddca11`, PR #16 — Lock-Free HVC Fast-Path + Contention Telemetry):**
  - Added zero-alloc lock-free `tryFastHvc` in `El2NativeHal.lean` ahead of `el2_hyp_lock` handling `HVC_NOP (0)`, legacy deny (`1..3`), `HVC_TIME_MS (9)`, read-only `HVC_FAST_STATUS (0x0207)`, Live SMP `HVC_IPC_NOTIFY (0x0206)` via atomic `el2_vcpu_try_wake` CAS + SGI 0, and cached-gate real-HW `HVC_DOORBELL (0x0204)`.
  - Added 64 B cache-line-padded `g_hyp_lock_stats[4]` (`acq`, `contend`, `wait_ticks`, `fast_hvc`) in `pixel_boot.S`, exposed in `ES` as `lAcq/lCont/lWaitUs/fHvc/lAcq0..3`.
  - Cut `--jitter-load` max RT stall on `stallion` by **`759 ms`** (`2181 ms -> 1422 ms`, keypad RT `614/628/636 ms`), improved `keypad_tap` EL2 to `12.5 ms` and `scroll` EL2 to `14.5 ms`, and measured **`0.045%–0.35%` lock contention** (`~1.1–1.4 µs`/contention) across 4 active cores.
- **Phase 5 (`f35f28a` / `748f1cc`, PR #18 — Dual-Phone `boot_b` Rollout & Road Verification):**
  - Clean `LEAN_SILICON_STRICT=1` build (`54/54` modules, `0` clang fallback, `130/130` bincheck gate, all 4 QEMU suites PASS) flashed to `boot_b` on both phones (`boot_a` untouched, `MARKED_SLOT_B_SUCCESSFUL`).
  - **`stallion` (`phase5-bootb-final` vs Phase 1):** `bootTot=1599 ms` (**`+17 ms`** total for 4 cores + 5 active VMs), `svc=96 ms` (`+2 ms`), `phone_open` EL2 `13.0 ms` (`0 ms` Δ) / RT `-6.4 ms`, `keypad_tap` EL2 `12.0 ms` (`-2.5 ms`), `scroll` EL2 `18.5 ms` (`-1.0 ms`), `camera_probe` p95 `-154 ms`, `idlePct=93%` (`0%` Δ), heap `-82 KB`, lock contention **`0.045%`** (`12 / 26,707`), sleep/wake PASS, `faults=0`.
  - **`komodo` (`phase5-bootb-final` vs Phase 1):** `svc=49 ms` (`+2 ms`), non-blocking 86 MB async `AUTO-MODEM` (`MODEM UP: OK pdp=up`), LTE-only failover Beeper TLS 1.3 **`http=200`**, `phone_open` EL2 `13.0 ms` (`0 ms` Δ), `--jitter-load` EL2 **`12.5/15.4/16.0 ms`** / RT `603/617/623 ms`, heap `-44 KB`, lock contention **`0.158%`** (`47 / 29,693`, `67 µs` total wait), sleep/wake PASS (`4 mW` sleep draw), `faults=0`.

---

## Tensor G4 Hardware Invariants & Lessons Learned

1. **Pre-MMU Page-Table PoC Clean:** Clean EL2 translation tables (`l1Pa` and `g_el2_mmu_l2_gb3`) to Point of Coherency (`dc cvac` + `dsb sy`) before issuing `PSCI_CPU_ON_64`; newly powered secondary cores read page tables with caches off before enabling `SCTLR_EL2.M`.
2. **Cluster-Per-Core MPIDRs (`MT=1`):** Tensor G4 Little cores encode the core index in `Aff1` (`0x81000000..0x81000300`), not `Aff0`. `ICC_SGI1R_EL1` must pack full `Aff3/Aff2/Aff1/Aff0` routing fields from recorded per-core `MPIDR_EL1` values and issue a `dsb` before writing `ICC_SGI1R_EL1`.
3. **Cortex-A520 EL2 `WFI` Wakeup Discipline (`E2H=0, TGE=0`):** Requires `HCR_EL2.IMO=1` and SGI priority `0x20 < ICC_PMR_EL1 (0xF0)`. Execute `wfi` with `DAIF.I=1` masked (pending interrupt still wakes `wfi` even when masked), then unmask and immediately remask `DAIF.I` *after* `wfi` to ack/EOI — eliminating the classic check-then-`wfi` lost-wakeup race.
4. **`el2_hyp_lock` Re-Entrancy & Separation:** `Hal.wfetWait` and `Hal.delayMs` already release and re-acquire `el2_hyp_lock` internally. Never nest manual `hypUnlock`/`hypLock` around them, and never run Lean heap allocations or `IO.Ref` accesses while unlocked (use static `.bss` / `CNTPCT_EL0` only in unlocked polling or `tryFastHvc`).
5. **Secondary-Core EL2 Fault Isolation:** In `el2_unexpected_vec`, check `tpidr_el2 != 0`, switch to that CPU's dedicated fault stack, call `el2_panic_ext` to clear `g_cpu_online[cpu]`, release `el2_hyp_lock` if owned by that CPU, and power off via `PSCI_CPU_OFF` so a secondary-core fault never deadlocks or halts Core 0.

---

## Metric Guide & Capturing Future Phases

- **On-device `EL2 ms=` vs Host `RT`:** `EL2 ms=` is the pure on-device guest render + HVC flip duration (`~11–20 ms`). Host `RT` measures end-to-end `tools/silo_ctl.py` subprocess wall time including Python startup, `libusb` open/claim, bulk transfer, and `idle_stop_s` drain (`~590–640 ms` floor on USB-C).
- **`komodo` `nv` / `bootTot` with Boot PIN:** When `SILO_NV2` Boot PIN lock is active, `nv` (and therefore `bootTot`) includes wall-clock wait time until unlock; compare `fdt`, `initrd`, `oled`, `usb`, `bs`, `svc`, and `dvfs` directly across runs.
- **Recording a new phase snapshot:**

```bash
# Run on live awake hardware (wrap komodo USB calls automatically via built-in retry)
python3 tools/silo_bench.py --board stallion --phase <phase-label> --reps 8 --sleep-test --jitter-load
python3 tools/silo_bench.py --board komodo   --phase <phase-label> --reps 8 --sleep-test --jitter-load

# Offline re-render & unit verification
python3 tools/silo_bench.py --render-only
python3 tools/silo_bench.py --self-test
```

After recording a new phase, add a concise bullet under **Phase-by-Phase Progression** in this file summarizing architectural changes, deltas, and any new silicon observations.
