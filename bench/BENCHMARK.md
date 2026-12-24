# Silo EL2 SMP Hardware Benchmarks

Measured on live Tensor G4 hardware via `tools/silo_bench.py` (using read-only `tools/silo_ctl.py` USB-C telemetry & UI probes).
Deltas in parentheses are relative to each board's Phase 1 baseline.

## stallion (1080x2424)

### Boot Timings & Configuration

| Phase | Commit | Timestamp (UTC) | `SVC_MASK` | CPUs | `bootTot` (ms) | `fdt` | `initrd` | `oled` | `usb` | `nv` | `bs` | `svc` | `dvfs` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `phase1-2core-sm03` | `dbb9f5e` | 2026-12-24T11:54:10Z | `0x03` | 2 (0,1) | 1582 | 95 | 133 | 8 | 219 | 727 | 98 | 94 | 18 |

### Interactive UI Latency (`p50/p95`, delta on `p50` vs Phase 1)

| Phase | Reps | `home` | `phone_open` | `keypad_tap` | `scroll` | `camera_probe` |
|---|---:|---|---|---|---|---|
| `phase1-2core-sm03` | 8 (cam:8) | RT 626/632ms | EL2 13/14ms<br>RT 614/622ms | EL2 14/23ms<br>RT 599/614ms | EL2 20/25ms<br>RT 604/617ms | RT 1005/1265ms |

### SMP Telemetry, Power, Memory & Sleep/Wake

| Phase | `disp` Δ | `irq` Δ | `hbAgeMs` | `idlePct` | `idleMode` | `pwr` / `curr` | Heap (live/peak) | Faults | Sleep / Wake (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `phase1-2core-sm03` | 384 | 0 | 67 | 93% | 1 (wfet) | 8mW / 2mA | 402832/403376 | smp=0, el2=0 | PASS (687 / 828ms, sleep=8mW) |

## komodo (1344x2992)

### Boot Timings & Configuration

| Phase | Commit | Timestamp (UTC) | `SVC_MASK` | CPUs | `bootTot` (ms) | `fdt` | `initrd` | `oled` | `usb` | `nv` | `bs` | `svc` | `dvfs` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `phase1-2core-sm03` | `dbb9f5e` | 2026-12-24T11:54:57Z | `0x03` | 2 (0,1) | 21165 | 97 | 121 | 6 | 221 | 20352 | 66 | 47 | 7 |

### Interactive UI Latency (`p50/p95`, delta on `p50` vs Phase 1)

| Phase | Reps | `home` | `phone_open` | `keypad_tap` | `scroll` | `camera_probe` |
|---|---:|---|---|---|---|---|
| `phase1-2core-sm03` | 8 (cam:8) | RT 617/625ms | EL2 13/14ms<br>RT 607/614ms | EL2 12/15ms<br>RT 600/606ms | EL2 12/15ms<br>RT 593/606ms | RT 839/854ms |

### SMP Telemetry, Power, Memory & Sleep/Wake

| Phase | `disp` Δ | `irq` Δ | `hbAgeMs` | `idlePct` | `idleMode` | `pwr` / `curr` | Heap (live/peak) | Faults | Sleep / Wake (ms) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `phase1-2core-sm03` | 435 | 0 | 40 | 90% | 1 (wfet) | 0mW / 0mA | 461472/462192 | smp=0, el2=0 | PASS (1040 / 1107ms, sleep=0mW) |

## Reproducing

```bash
python3 tools/silo_bench.py --board stallion --phase <label> --reps 8 --sleep-test
python3 tools/silo_bench.py --board komodo   --phase <label> --reps 8 --sleep-test
```
