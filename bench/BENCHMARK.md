# Silo EL2 SMP Hardware Benchmarks

Measured on live Tensor G4 hardware via `tools/silo_bench.py` (using read-only `tools/silo_ctl.py` USB-C telemetry & UI probes).
Deltas in parentheses are relative to each board's Phase 1 baseline.

## stallion (1080x2424)

### Boot Timings & Configuration

| Phase | Commit | Timestamp (UTC) | `SVC_MASK` | CPUs | `bootTot` (ms) | `fdt` | `initrd` | `oled` | `usb` | `nv` | `bs` | `svc` | `dvfs` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `phase1-2core-sm03` | `dbb9f5e` | 2026-12-24T11:54:10Z | `0x03` | 2 (0,1) | 1582 | 95 | 133 | 8 | 219 | 727 | 98 | 94 | 18 |
| `phase2-4core-sm03` | `cb60471` | 2026-12-24T12:11:51Z | `0x03` | 4 (0,1,2,3) | 2123 (+541) | 131 | 186 | 4 | 213 | 1176 | 51 | 105 | 8 |
| `phase3-4core-sm1f-async` | `a0a18c0` | 2026-12-24T12:32:22Z | `0x1f` | 4 (0,1,2,3) | 2141 (+559) | 132 | 186 | 4 | 209 | 1176 | 51 | 106 | 23 |

### Interactive UI Latency (`p50/p95`, delta on `p50` vs Phase 1)

| Phase | Reps | `home` | `phone_open` | `keypad_tap` | `scroll` | `camera_probe` |
|---|---:|---|---|---|---|---|
| `phase1-2core-sm03` | 8 (cam:8) | RT 626/632ms | EL2 13/14ms<br>RT 614/622ms | EL2 14/23ms<br>RT 599/614ms | EL2 20/25ms<br>RT 604/617ms | RT 1005/1265ms |
| `phase2-4core-sm03` | 8 (cam:8) | RT 626/640ms (-0.6ms) | EL2 18/19ms (+5.5ms)<br>RT 634/644ms (+20.2ms) | EL2 11/19ms (-3.5ms)<br>RT 602/617ms (+2.8ms) | EL2 16/21ms (-3.0ms)<br>RT 610/620ms (+6.8ms) | RT 1040/1054ms (+35.2ms) |
| `phase3-4core-sm1f-async` | 8 (cam:8) | RT 636/648ms (+9.5ms) | EL2 18/20ms (+5.5ms)<br>RT 628/639ms (+14.7ms) | EL2 16/24ms (+2.0ms)<br>RT 609/622ms (+10.2ms) | EL2 22/25ms (+2.0ms)<br>RT 610/617ms (+6.0ms) | RT 1044/1065ms (+39.0ms) |

### SMP Telemetry, Power, Memory & Sleep/Wake

| Phase | `disp` Δ | `irq` Δ | `hbAgeMs` | `idlePct` | `idleMode` | `pwr` / `curr` | Heap (live/peak) | Faults | Sleep / Wake (ms) | `cpus` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `phase1-2core-sm03` | 384 | 0 | 67 | 93% | 1 (wfet) | 8mW / 2mA | 402832/403376 | smp=0, el2=0 | PASS (687 / 828ms, sleep=8mW) | — |
| `phase2-4core-sm03` | 0 | 0 | 78335 | 82% (-11%) | 1 (wfet) | 0mW / 0mA | 258768/259328 | smp=0, el2=0 | PASS (644 / 834ms, sleep=17mW) | 0x0f |
| `phase3-4core-sm1f-async` | 0 | 0 | 75711 | 82% (-11%) | 1 (wfet) | 0mW / 0mA | 263536/264096 | smp=0, el2=0 | PASS (660 / 841ms, sleep=8mW) | 0x0f |

### Core 0 UI Jitter Under Background Load (`--jitter-load`)

| Phase | Taps OK | Keypad EL2 `p50/p95/max` | Keypad RT `p50/p95/max` | Trigger RT (`B` / `S` / `R`) | Max Stall (ms) |
|---|---:|---|---|---|---:|
| `phase3-4core-sm1f-async` | 12/12 | 14/22/23ms | 607/1324/2181ms | 696.4 / 1417.9 / 619.0ms | 2181 |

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
