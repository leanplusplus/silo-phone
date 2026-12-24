#!/usr/bin/env python3
"""Zero-pip-dependency performance benchmark harness for Silo EL2 on live Tensor G4 hardware.

Measures and records per-phase SMP performance snapshots to JSONL (`bench/results.jsonl`)
and renders a cross-phase Markdown comparison report (`bench/BENCHMARK.md`).

All device interactions are read-only / non-destructive UI & status commands executed
exclusively via `tools/silo_ctl.py` (with automatic retry/backoff for transient USB
contention such as macOS `deskpilot-cli` polling `18d1:5110`).
"""

import argparse
import datetime
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SILO_CTL = Path(__file__).resolve().parent / "silo_ctl.py"

# Board-specific verified UI coordinates (SiloEl1/Launcher.lean + SiloEl1/Phone.lean)
# Phone button on Launcher: (540, 380) hits `tab=1 act=29/0` on both 1080x2424 and 1344x2992.
# Keypad 3x4 grid inside Phone app (`act=8/<digit>`, DEL=`act=9/0`; CALL is NEVER tapped).
BOARD_UI = {
    "stallion": {
        "resolution": "1080x2424",
        "pid": "0x5111",
        "phone_btn": (540, 380),
        "keypad_digits": [
            (214, 850), (540, 850), (866, 850),    # 1, 2, 3
            (214, 990), (540, 990), (866, 990),    # 4, 5, 6
            (214, 1130), (540, 1130), (866, 1130), # 7, 8, 9
            (540, 1270),                           # 0
        ],
        "keypad_del": (214, 1270),
    },
    "komodo": {
        "resolution": "1344x2992",
        "pid": "0x5110",
        "phone_btn": (540, 380),
        "keypad_digits": [
            (266, 884), (672, 884), (1078, 884),    # 1, 2, 3
            (266, 1050), (672, 1050), (1078, 1050), # 4, 5, 6
            (266, 1215), (672, 1215), (1078, 1215), # 7, 8, 9
            (672, 1380),                            # 0
        ],
        "keypad_del": (266, 1380),
    },
}

SECRET_PATTERNS = re.compile(
    r"(SIP_PASSWORD|beeper_token|dev_key|SILO_WIFI_KEY|psk=|wifi_psk|password=|passwd=|secret=)",
    re.IGNORECASE,
)

BASE_ES_KEYS = {
    "live", "psci", "disp", "hbAgeMs", "fault", "SVC_MASK", "l2", "order",
}


def sanitize_check(text: str) -> None:
    if SECRET_PATTERNS.search(text):
        raise RuntimeError("Refusing to emit output containing potential secret pattern")


def get_git_sha() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=str(REPO_ROOT),
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        return out or "unknown"
    except Exception:
        return "unknown"


def percentile(values: list[float], p: float) -> float:
    if not values:
        return 0.0
    s = sorted(values)
    if len(s) == 1:
        return float(s[0])
    idx = (p / 100.0) * (len(s) - 1)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return float(s[lo])
    frac = idx - lo
    return float(s[lo]) + frac * (float(s[hi]) - float(s[lo]))


def summarize_samples(values: list[float]) -> dict | None:
    if not values:
        return None
    return {
        "min": round(min(values), 1),
        "p50": round(percentile(values, 50.0), 1),
        "p95": round(percentile(values, 95.0), 1),
        "max": round(max(values), 1),
        "mean": round(sum(values) / len(values), 1),
    }


def _parse_val(raw: str):
    if re.fullmatch(r"[+-]?\d+", raw):
        return int(raw)
    return raw


def parse_boot_log(log_text: str) -> dict:
    """Extract whitelisted boot timing & board metadata from `silo_ctl.py log`."""
    timings = {}
    meta = {}
    for line in log_text.splitlines():
        if "PONG board=" in line:
            for m in re.finditer(r"\b([A-Za-z0-9_]+)=([^\s]+)", line):
                if m.group(1) in ("board", "core"):
                    meta[m.group(1)] = m.group(2)
        if "Boot Timing (ms)" in line:
            for m in re.finditer(r"\b(fdt|initrd|oled|total)=(\d+)", line):
                timings[m.group(1)] = int(m.group(2))
        elif "Boot Timing 2 (ms)" in line:
            for m in re.finditer(r"\b(usb|nv|bs|svc|dvfs|bootTot)=(\d+)", line):
                timings[m.group(1)] = int(m.group(2))
        elif "HW Live SMP" in line:
            m = re.search(r"SM=(0x[0-9a-fA-F]+)", line)
            if m:
                meta["boot_sm"] = m.group(1)
    return {"timings_ms": timings, "meta": meta}


def parse_es(text: str) -> dict:
    """Generic parser for `send ES` output (forward-compatible with Phase 2/3/4 counters)."""
    kv = {}
    services = {}
    for line in text.splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        # Parse service descriptors like NetTls=1[v2,stg=1]
        for sm in re.finditer(r"\b([A-Za-z][A-Za-z0-9_]*)=(\d+)\[v(\d+),stg=(\d+)\]", line_s):
            services[sm.group(1)] = {
                "enabled": int(sm.group(2)),
                "vmid": int(sm.group(3)),
                "staged": int(sm.group(4)),
            }
        # Strip parenthesized service list before generic key=value scan
        cleaned = re.sub(r"\([^)]*\)", " ", line_s)
        for m in re.finditer(r"\b([A-Za-z][A-Za-z0-9_]*)=([^\s)]+)", cleaned):
            k, v = m.group(1), m.group(2)
            kv[k] = _parse_val(v)

    cpus = {}
    irqs = {}
    disp_cores = {}
    extra = {}
    for k, v in kv.items():
        if re.fullmatch(r"cpu\d+", k) and isinstance(v, int):
            cpus[k] = v
        elif re.fullmatch(r"irq\d+", k) and isinstance(v, int):
            irqs[k] = v
        elif re.fullmatch(r"disp\d+", k) and isinstance(v, int):
            disp_cores[k] = v
        elif re.fullmatch(r"mpidr\d+", k):
            pass
        elif k not in BASE_ES_KEYS:
            extra[k] = v

    online_secondary = sum(1 for v in cpus.values() if v == 1)
    disp_total = kv.get("disp")
    if disp_total is None and disp_cores:
        disp_total = sum(disp_cores.values())
    irq_total = kv.get("irq") if isinstance(kv.get("irq"), int) else sum(irqs.values())

    return {
        "live": kv.get("live"),
        "cpus": cpus,
        "online_secondary": online_secondary,
        "total_online_cpus": 1 + online_secondary,
        "disp": disp_total,
        "disp_cores": disp_cores,
        "irqs": irqs,
        "irq_total": irq_total,
        "hbAgeMs": kv.get("hbAgeMs"),
        "fault": kv.get("fault"),
        "svc_mask": kv.get("SVC_MASK"),
        "services": services,
        "l2": kv.get("l2"),
        "extra": extra,
        "raw_kv": kv,
    }


def compute_es_delta(before: dict, after: dict) -> dict:
    delta = {}
    if isinstance(before.get("disp"), int) and isinstance(after.get("disp"), int):
        delta["disp_delta"] = after["disp"] - before["disp"]
    if isinstance(before.get("irq_total"), int) and isinstance(after.get("irq_total"), int):
        delta["irq_delta"] = after["irq_total"] - before["irq_total"]
    irq_per_core = {}
    for k, v_after in after.get("irqs", {}).items():
        v_before = before.get("irqs", {}).get(k)
        if isinstance(v_before, int) and isinstance(v_after, int):
            irq_per_core[k] = v_after - v_before
    if irq_per_core:
        delta["irq_per_core_delta"] = irq_per_core

    extra_delta = {}
    for k, v_after in after.get("extra", {}).items():
        v_before = before.get("extra", {}).get(k)
        if isinstance(v_before, int) and isinstance(v_after, int):
            extra_delta[k] = v_after - v_before
    if extra_delta:
        delta["extra_delta"] = extra_delta
    return delta


def parse_power(text: str) -> dict:
    """Parse `send p` output (`PWR bat=... idlePct=... pwr=...mW curr=...mA ...`)."""
    out = {}
    m_bat = re.search(r"\bbat=(\d+)%", text)
    if m_bat:
        out["bat_pct"] = int(m_bat.group(1))
    m_vc = re.search(r"\bvcell=(\d+)mV", text)
    if m_vc:
        out["vcell_mv"] = int(m_vc.group(1))
    m_cur = re.search(r"\bcurr=([+-]?\d+)mA", text)
    if m_cur:
        out["curr_ma"] = int(m_cur.group(1))
    m_acur = re.search(r"\bavgCurr=([+-]?\d+)mA", text)
    if m_acur:
        out["avg_curr_ma"] = int(m_acur.group(1))
    m_pwr = re.search(r"\bpwr=([+-]?\d+)mW", text)
    if m_pwr:
        out["pwr_mw"] = int(m_pwr.group(1))
    m_tmp = re.search(r"\btemp01=([+-]?\d+)", text)
    if m_tmp:
        out["temp_c"] = round(int(m_tmp.group(1)) / 10.0, 1)
    m_ip = re.search(r"\bidlePct=(\d+)%", text)
    if m_ip:
        out["idle_pct"] = int(m_ip.group(1))
    m_im = re.search(r"\bidleMode=(\d+)", text)
    if m_im:
        out["idle_mode"] = int(m_im.group(1))
    m_in = re.search(r"\bidle=([A-Za-z0-9_]+)", text)
    if m_in:
        out["idle_name"] = m_in.group(1)
    m_slp = re.search(r"\bsleep=(\d+)", text)
    if m_slp:
        out["sleep"] = int(m_slp.group(1))
    m_scr = re.search(r"\bscreen=([A-Za-z0-9_]+)", text)
    if m_scr:
        out["screen"] = m_scr.group(1)
    m_chg = re.search(r"\bchg=(\d+)", text)
    if m_chg:
        out["chg"] = int(m_chg.group(1))
    m_vbus = re.search(r"\bvbus=(\d+)", text)
    if m_vbus:
        out["vbus"] = int(m_vbus.group(1))
    return out


def parse_help_status(text: str) -> dict:
    """Parse `send ?` output (`HELP ... board=... faults=0 usb(...) heap=live/peak`)."""
    out = {}
    m_b = re.search(r"\bboard=([A-Za-z0-9_-]+)", text)
    if m_b:
        out["board"] = m_b.group(1)
    m_f = re.search(r"\bfaults=(\d+)", text)
    if m_f:
        out["faults"] = int(m_f.group(1))
    m_h = re.search(r"\bheap=(\d+)/(\d+)", text)
    if m_h:
        out["heap_live"] = int(m_h.group(1))
        out["heap_peak"] = int(m_h.group(2))
    m_u = re.search(r"usb\(replug=(\d+),disconn=(\d+),txAbort=(\d+)\)", text)
    if m_u:
        out["usb_replug"] = int(m_u.group(1))
        out["usb_disconn"] = int(m_u.group(2))
        out["usb_tx_abort"] = int(m_u.group(3))
    return out


def parse_el2_ms(text: str) -> int | None:
    m = re.search(r"\bms=(\d+)", text)
    return int(m.group(1)) if m else None


class SiloCtlRunner:
    """Executes read-only `tools/silo_ctl.py` commands with retry/backoff."""

    def __init__(self, board: str, max_attempts: int = 5, backoff_s: float = 1.0):
        self.board = board
        self.max_attempts = max_attempts
        self.backoff_s = backoff_s
        self.retries = 0

    def run(self, args: list[str], expect: str | None = None, timeout_s: float = 30.0) -> tuple[str, float]:
        cmd = [sys.executable, str(SILO_CTL), "--board", self.board] + args
        last_err = ""
        for attempt in range(1, self.max_attempts + 1):
            t0 = time.monotonic()
            try:
                proc = subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    cwd=str(REPO_ROOT),
                )
            except subprocess.TimeoutExpired as exc:
                last_err = f"timeout after {timeout_s}s: {exc}"
                if attempt < self.max_attempts:
                    self.retries += 1
                    time.sleep(self.backoff_s)
                    continue
                raise RuntimeError(f"silo_ctl {' '.join(args)} failed: {last_err}")

            rt_ms = (time.monotonic() - t0) * 1000.0
            out = proc.stdout or ""
            err = (proc.stderr or "").strip()
            ok = proc.returncode == 0 and (expect is None or expect in out)
            if ok:
                return out, rt_ms

            last_err = f"rc={proc.returncode} stderr={err!r} stdout={out.strip()[:160]!r}"
            if attempt < self.max_attempts:
                self.retries += 1
                time.sleep(self.backoff_s)
        raise RuntimeError(
            f"silo_ctl --board {self.board} {' '.join(args)} failed after "
            f"{self.max_attempts} attempts: {last_err}"
        )


def ensure_awake(ctl: SiloCtlRunner) -> dict:
    """Wake device with `home` if auto-slept so baseline measurements run on an active screen."""
    p_txt, _ = ctl.run(["send", "p"], expect="PWR ")
    pwr = parse_power(p_txt)
    if pwr.get("sleep") == 1:
        print(f"  [{ctl.board}] device is sleeping; sending 'home' to wake...", flush=True)
        ctl.run(["home"], expect="HOME: OK")
        time.sleep(0.5)
        p_txt, _ = ctl.run(["send", "p"], expect="PWR ")
        pwr = parse_power(p_txt)
    return pwr


def run_jitter_load(ctl: SiloCtlRunner, ui_cfg: dict, taps_per_trigger: int = 4) -> dict:
    """Measure Core 0 `keypad_tap` latency while triggering background Beeper (`B`),
    Wi-Fi scan (`S`), and SIP register (`R`) activity (non-destructive; raw responses
    are never persisted to avoid any PII/secret exposure)."""
    px, py = ui_cfg["phone_btn"]
    digits = ui_cfg["keypad_digits"]
    del_x, del_y = ui_cfg["keypad_del"]

    ctl.run(["home"], expect="HOME: OK")
    ctl.run(["tap-el1", str(px), str(py)], expect="tab=1")

    triggers = [("beeper_sync", "B"), ("wifi_scan", "S"), ("sip_reg", "R")]
    trigger_rt_by_name: dict[str, float] = {}
    trigger_rts: list[float] = []
    kp_el2: list[float] = []
    kp_rt: list[float] = []
    kp_ok = 0
    entered = 0
    tap_idx = 0

    for name, ch in triggers:
        # Fire background trigger; longer timeout handles pre-Phase-3 synchronous blocking cleanly.
        try:
            _, trt = ctl.run(["send", ch], expect=None, timeout_s=20.0)
            trigger_rt_by_name[name] = round(trt, 1)
            trigger_rts.append(round(trt, 1))
        except RuntimeError:
            trigger_rt_by_name[name] = -1.0

        # Immediately issue Core 0 keypad taps while async job runs in background
        for _ in range(taps_per_trigger):
            if entered >= 12:
                for _ in range(entered):
                    ctl.run(["tap-el1", str(del_x), str(del_y)], expect="EL1 FB TAP:")
                entered = 0
            dx, dy = digits[tap_idx % len(digits)]
            tap_idx += 1
            kout, krt = ctl.run(["tap-el1", str(dx), str(dy)], expect="EL1 FB TAP:")
            if "act=8/" in kout:
                kp_ok += 1
                entered += 1
            kms = parse_el2_ms(kout)
            if kms is not None:
                kp_el2.append(float(kms))
            kp_rt.append(round(krt, 1))

    for _ in range(entered):
        ctl.run(["tap-el1", str(del_x), str(del_y)], expect="EL1 FB TAP:")
    ctl.run(["home"], expect="HOME: OK")

    all_rts = [v for v in trigger_rts if v >= 0] + kp_rt
    return {
        "triggers": [t[0] for t in triggers],
        "taps_per_trigger": taps_per_trigger,
        "total_taps": tap_idx,
        "ok_taps": kp_ok,
        "trigger_rt_ms": trigger_rt_by_name,
        "keypad_el2_ms": summarize_samples(kp_el2),
        "keypad_rt_ms": summarize_samples(kp_rt),
        "max_stall_ms": round(max(all_rts), 1) if all_rts else None,
    }


def run_benchmark(
    board: str,
    phase: str,
    reps: int,
    cam_reps: int,
    sleep_test: bool,
    jitter_load: bool = False,
    sha_override: str | None = None,
) -> dict:
    if board not in BOARD_UI:
        raise ValueError(f"Unsupported board {board!r}; expected one of {sorted(BOARD_UI)}")
    ui_cfg = BOARD_UI[board]
    ctl = SiloCtlRunner(board=board, max_attempts=8, backoff_s=1.0)

    ts_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    git_sha = sha_override.strip() if sha_override else get_git_sha()
    print(f"=== Silo Benchmark: board={board} ({ui_cfg['resolution']}) phase={phase} sha={git_sha} reps={reps} ===", flush=True)

    # 1. Boot log timings
    print("  [1/6] Reading boot timings (`log`)...", flush=True)
    log_txt, _ = ctl.run(["log"], expect="Boot Timing")
    boot_info = parse_boot_log(log_txt)

    # 2. Ensure awake & capture pre-run SMP / power / status
    print("  [2/6] Capturing pre-run SMP (`ES`), power (`p`), and status (`?`)...", flush=True)
    pwr_before = ensure_awake(ctl)
    ctl.run(["home"], expect="HOME: OK")
    es_before_txt, _ = ctl.run(["send", "ES"], expect="SMP:")
    es_before = parse_es(es_before_txt)
    help_before_txt, _ = ctl.run(["send", "?"], expect="HELP ")
    status_before = parse_help_status(help_before_txt)

    # 3. Interactive UI latency: phone_open + home (paired so every rep is a real app transition)
    print(f"  [3/6] Benchmarking `phone_open` + `home` ({reps} reps)...", flush=True)
    px, py = ui_cfg["phone_btn"]
    phone_el2, phone_rt = [], []
    home_el2, home_rt = [], []
    phone_ok, home_ok = 0, 0
    for _ in range(reps):
        tout, trt = ctl.run(["tap-el1", str(px), str(py)], expect="EL1 FB TAP:")
        if "tab=1" in tout:
            phone_ok += 1
        ems = parse_el2_ms(tout)
        if ems is not None:
            phone_el2.append(float(ems))
        phone_rt.append(round(trt, 1))

        hout, hrt = ctl.run(["home"], expect="HOME: OK")
        if "HOME: OK" in hout:
            home_ok += 1
        hms = parse_el2_ms(hout)
        if hms is not None:
            home_el2.append(float(hms))
        home_rt.append(round(hrt, 1))

    # 4. Keypad taps on Phone app
    print(f"  [4/6] Benchmarking `keypad_tap` ({reps} taps) & `scroll` ({reps} ops)...", flush=True)
    ctl.run(["tap-el1", str(px), str(py)], expect="tab=1")
    digits = ui_cfg["keypad_digits"]
    del_x, del_y = ui_cfg["keypad_del"]
    kp_el2, kp_rt = [], []
    kp_ok = 0
    entered = 0
    for idx in range(reps):
        if entered >= 12:
            for _ in range(entered):
                ctl.run(["tap-el1", str(del_x), str(del_y)], expect="EL1 FB TAP:")
            entered = 0
        dx, dy = digits[idx % len(digits)]
        kout, krt = ctl.run(["tap-el1", str(dx), str(dy)], expect="EL1 FB TAP:")
        if "act=8/" in kout:
            kp_ok += 1
            entered += 1
        kms = parse_el2_ms(kout)
        if kms is not None:
            kp_el2.append(float(kms))
        kp_rt.append(round(krt, 1))
    # Clean up dialed digits and return Home
    for _ in range(entered):
        ctl.run(["tap-el1", str(del_x), str(del_y)], expect="EL1 FB TAP:")
    ctl.run(["home"], expect="HOME: OK")

    # Scroll reps (alternating +240 / -240 so net scroll returns to 0)
    scr_el2, scr_rt = [], []
    scr_ok = 0
    for idx in range(reps):
        dy_val = 240 if (idx % 2 == 0) else -240
        sout, srt = ctl.run(["scroll-el1", str(dy_val)], expect="EL1 FB SCROLL:")
        if "EL1 FB SCROLL:" in sout:
            scr_ok += 1
        sms = parse_el2_ms(sout)
        if sms is not None:
            scr_el2.append(float(sms))
        scr_rt.append(round(srt, 1))
    if reps % 2 == 1:
        ctl.run(["scroll-el1", "-240"], expect="EL1 FB SCROLL:")

    # 5. Camera probe (`send C`)
    print(f"  [5/6] Benchmarking `camera_probe` (`send C`, {cam_reps} reps)...", flush=True)
    cam_el2, cam_rt = [], []
    cam_ok = 0
    for _ in range(cam_reps):
        cout, crt = ctl.run(["send", "C"], expect="CAM UP:")
        if "CAM UP:" in cout and "faults=0" in cout:
            cam_ok += 1
        cms = parse_el2_ms(cout)
        if cms is not None:
            cam_el2.append(float(cms))
        cam_rt.append(round(crt, 1))
    ctl.run(["home"], expect="HOME: OK")

    # Capture post-UI SMP, power, and memory status
    es_after_txt, _ = ctl.run(["send", "ES"], expect="SMP:")
    es_after = parse_es(es_after_txt)
    pwr_after_txt, _ = ctl.run(["send", "p"], expect="PWR ")
    pwr_after = parse_power(pwr_after_txt)
    help_after_txt, _ = ctl.run(["send", "?"], expect="HELP ")
    status_after = parse_help_status(help_after_txt)

    # 6. Optional jitter-under-load test (`--jitter-load`)
    jitter_res = None
    if jitter_load:
        print("  [6/7] Running `--jitter-load` (`keypad_tap` under background B/S/R load)...", flush=True)
        jitter_res = run_jitter_load(ctl, ui_cfg, taps_per_trigger=max(4, reps // 2))
    else:
        print("  [6/7] Skipping `--jitter-load` (flag not set).", flush=True)

    # 7. Optional sleep/wake test (`send z` -> `ES`/`p` -> `send z` -> `ES`/`?`/`p`)
    sleep_res = None
    if sleep_test:
        print("  [7/7] Running `--sleep-test` (`send z` sleep -> verify offline -> `send z` wake)...", flush=True)
        pre_sec = es_after.get("online_secondary", 0)
        slp_out, slp_rt = ctl.run(["send", "z"], expect="SLEEP=1")
        time.sleep(0.35)
        es_sleep_txt, _ = ctl.run(["send", "ES"], expect="SMP:")
        es_sleep = parse_es(es_sleep_txt)
        pwr_sleep_txt, _ = ctl.run(["send", "p"], expect="PWR ")
        pwr_sleep = parse_power(pwr_sleep_txt)

        wake_out, wake_rt = ctl.run(["send", "z"], expect="SLEEP=0")
        time.sleep(0.5)
        es_wake_txt, _ = ctl.run(["send", "ES"], expect="SMP:")
        es_wake = parse_es(es_wake_txt)
        help_wake_txt, _ = ctl.run(["send", "?"], expect="HELP ")
        status_wake = parse_help_status(help_wake_txt)
        pwr_wake_txt, _ = ctl.run(["send", "p"], expect="PWR ")
        pwr_wake = parse_power(pwr_wake_txt)

        offline_ok = (es_sleep.get("live") == 0 and es_sleep.get("online_secondary") == 0)
        online_ok = (
            es_wake.get("live") == 1
            and es_wake.get("online_secondary") == pre_sec
            and es_wake.get("fault") == 0
            and status_wake.get("faults") == 0
        )
        sleep_res = {
            "sleep_rt_ms": round(slp_rt, 1),
            "wake_rt_ms": round(wake_rt, 1),
            "sleep_ok": "SLEEP=1" in slp_out,
            "wake_ok": "SLEEP=0" in wake_out,
            "es_sleep": {
                "live": es_sleep.get("live"),
                "cpus": es_sleep.get("cpus"),
                "online_secondary": es_sleep.get("online_secondary"),
                "fault": es_sleep.get("fault"),
            },
            "pwr_sleep": pwr_sleep,
            "es_wake": {
                "live": es_wake.get("live"),
                "cpus": es_wake.get("cpus"),
                "online_secondary": es_wake.get("online_secondary"),
                "fault": es_wake.get("fault"),
                "hbAgeMs": es_wake.get("hbAgeMs"),
            },
            "pwr_wake": pwr_wake,
            "wake_faults": status_wake.get("faults"),
            "secondary_offline_verified": offline_ok,
            "secondary_online_verified": online_ok,
            "passed": bool(offline_ok and online_ok),
        }
        ctl.run(["home"], expect="HOME: OK")
    else:
        print("  [7/7] Skipping `--sleep-test` (flag not set).", flush=True)

    record = {
        "schema_version": 1,
        "timestamp": ts_utc,
        "git_sha": git_sha,
        "board": board,
        "resolution": ui_cfg["resolution"],
        "phase": phase,
        "reps": reps,
        "cam_reps": cam_reps,
        "usb_retries": ctl.retries,
        "boot": boot_info,
        "ui": {
            "home": {
                "n": reps,
                "ok": home_ok,
                "el2_ms": summarize_samples(home_el2),
                "rt_ms": summarize_samples(home_rt),
            },
            "phone_open": {
                "n": reps,
                "ok": phone_ok,
                "el2_ms": summarize_samples(phone_el2),
                "rt_ms": summarize_samples(phone_rt),
            },
            "keypad_tap": {
                "n": reps,
                "ok": kp_ok,
                "el2_ms": summarize_samples(kp_el2),
                "rt_ms": summarize_samples(kp_rt),
            },
            "scroll": {
                "n": reps,
                "ok": scr_ok,
                "el2_ms": summarize_samples(scr_el2),
                "rt_ms": summarize_samples(scr_rt),
            },
            "camera_probe": {
                "n": cam_reps,
                "ok": cam_ok,
                "el2_ms": summarize_samples(cam_el2),
                "rt_ms": summarize_samples(cam_rt),
            },
        },
        "smp": {
            "before": es_before,
            "after": es_after,
            "delta": compute_es_delta(es_before, es_after),
        },
        "power": {
            "before": pwr_before,
            "after": pwr_after,
        },
        "status": {
            "before": status_before,
            "after": status_after,
        },
        "sleep_test": sleep_res,
        "jitter_load": jitter_res,
    }
    sanitize_check(json.dumps(record))
    return record


def load_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    records = []
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            if not s:
                continue
            records.append(json.loads(s))
    return records


def append_jsonl(path: Path, record: dict) -> None:
    line = json.dumps(record, separators=(",", ":"))
    sanitize_check(line)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(line + "\n")


def _fmt_delta(cur, base, unit: str = "", lower_is_better: bool = True) -> str:
    if cur is None or base is None:
        return ""
    diff = cur - base
    if isinstance(cur, float) or isinstance(base, float):
        if abs(diff) < 0.05:
            return " (0)"
        sign = "+" if diff > 0 else ""
        return f" ({sign}{diff:.1f}{unit})"
    if diff == 0:
        return " (0)"
    sign = "+" if diff > 0 else ""
    return f" ({sign}{diff}{unit})"


def _fmt_ui_cell(entry: dict | None, base_entry: dict | None, show_delta: bool) -> str:
    if not entry:
        return "—"
    el2 = entry.get("el2_ms")
    rt = entry.get("rt_ms")
    b_el2 = base_entry.get("el2_ms") if base_entry else None
    b_rt = base_entry.get("rt_ms") if base_entry else None
    parts = []
    if el2:
        d = _fmt_delta(el2["p50"], b_el2["p50"], "ms") if (show_delta and b_el2) else ""
        parts.append(f"EL2 {el2['p50']:.0f}/{el2['p95']:.0f}ms{d}")
    if rt:
        d = _fmt_delta(rt["p50"], b_rt["p50"], "ms") if (show_delta and b_rt) else ""
        parts.append(f"RT {rt['p50']:.0f}/{rt['p95']:.0f}ms{d}")
    return "<br>".join(parts) if parts else "—"


def _cpus_label(es: dict) -> str:
    cpus = es.get("cpus") or {}
    online = ["0"] + [k[3:] for k in sorted(cpus.keys()) if cpus[k] == 1]
    return f"{len(online)} ({','.join(online)})"


def render_markdown(records: list[dict]) -> str:
    lines = [
        "# Silo EL2 SMP Hardware Benchmarks",
        "",
        "Measured on live Tensor G4 hardware via `tools/silo_bench.py` (using read-only `tools/silo_ctl.py` USB-C telemetry & UI probes).",
        "Deltas in parentheses are relative to each board's Phase 1 baseline.",
        "See [NOTES.md](NOTES.md) for per-phase architectural changes, Tensor G4 silicon lessons, and metric interpretation.",
        "",
    ]
    if not records:
        lines.append("_No benchmark snapshots recorded yet._")
        return "\n".join(lines) + "\n"

    by_board: dict[str, list[dict]] = {}
    for rec in records:
        by_board.setdefault(rec.get("board", "unknown"), []).append(rec)

    board_order = ["stallion", "komodo"] + [b for b in sorted(by_board) if b not in ("stallion", "komodo")]
    for board in board_order:
        if board not in by_board:
            continue
        recs = by_board[board]
        res = recs[-1].get("resolution", "")
        base = next((r for r in recs if str(r.get("phase", "")).startswith("phase1")), recs[0])

        lines.append(f"## {board} ({res})")
        lines.append("")

        # Table 1: Boot timings & SMP config
        lines.append("### Boot Timings & Configuration")
        lines.append("")
        lines.append("| Phase | Commit | Timestamp (UTC) | `SVC_MASK` | CPUs | `bootTot` (ms) | `fdt` | `initrd` | `oled` | `usb` | `nv` | `bs` | `svc` | `dvfs` |")
        lines.append("|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        base_bt = base.get("boot", {}).get("timings_ms", {})
        for idx, r in enumerate(recs):
            bt = r.get("boot", {}).get("timings_ms", {})
            es = r.get("smp", {}).get("after", {})
            show_d = r is not base
            btot = bt.get("bootTot")
            btot_s = f"{btot}{_fmt_delta(btot, base_bt.get('bootTot')) if show_d else ''}" if btot is not None else "—"
            lines.append(
                f"| `{r.get('phase')}` | `{r.get('git_sha')}` | {r.get('timestamp')} | "
                f"`{es.get('svc_mask', '—')}` | {_cpus_label(es)} | {btot_s} | "
                f"{bt.get('fdt', '—')} | {bt.get('initrd', '—')} | {bt.get('oled', '—')} | "
                f"{bt.get('usb', '—')} | {bt.get('nv', '—')} | {bt.get('bs', '—')} | "
                f"{bt.get('svc', '—')} | {bt.get('dvfs', '—')} |"
            )
        lines.append("")

        # Table 2: Interactive UI latency
        lines.append("### Interactive UI Latency (`p50/p95`, delta on `p50` vs Phase 1)")
        lines.append("")
        lines.append("| Phase | Reps | `home` | `phone_open` | `keypad_tap` | `scroll` | `camera_probe` |")
        lines.append("|---|---:|---|---|---|---|---|")
        base_ui = base.get("ui", {})
        for r in recs:
            ui = r.get("ui", {})
            show_d = r is not base
            lines.append(
                f"| `{r.get('phase')}` | {r.get('reps')} (cam:{r.get('cam_reps', r.get('reps'))}) | "
                f"{_fmt_ui_cell(ui.get('home'), base_ui.get('home'), show_d)} | "
                f"{_fmt_ui_cell(ui.get('phone_open'), base_ui.get('phone_open'), show_d)} | "
                f"{_fmt_ui_cell(ui.get('keypad_tap'), base_ui.get('keypad_tap'), show_d)} | "
                f"{_fmt_ui_cell(ui.get('scroll'), base_ui.get('scroll'), show_d)} | "
                f"{_fmt_ui_cell(ui.get('camera_probe'), base_ui.get('camera_probe'), show_d)} |"
            )
        lines.append("")

        # Table 3: SMP, Power, Heap & Sleep/Wake
        extra_keys = sorted({
            k
            for r in recs
            for k in (r.get("smp", {}).get("after", {}).get("extra") or {}).keys()
        })
        extra_hdr = "".join(f" `{k}` |" for k in extra_keys)
        extra_sep = "".join("---:|" for _ in extra_keys)
        lines.append("### SMP Telemetry, Power, Memory & Sleep/Wake")
        lines.append("")
        lines.append(
            f"| Phase | `disp` Δ | `irq` Δ | `hbAgeMs` | `idlePct` | `idleMode` | `pwr` / `curr` | Heap (live/peak) | Faults | Sleep / Wake (ms) |{extra_hdr}"
        )
        lines.append(
            f"|---|---:|---:|---:|---:|---:|---:|---:|---:|---|{extra_sep}"
        )
        base_pwr = base.get("power", {}).get("after", {})
        for r in recs:
            smp = r.get("smp", {})
            es = smp.get("after", {})
            dlt = smp.get("delta", {})
            pwr = r.get("power", {}).get("after", {})
            st = r.get("status", {}).get("after", {})
            slp = r.get("sleep_test")
            show_d = r is not base

            ip = pwr.get("idle_pct")
            ip_s = f"{ip}%{_fmt_delta(ip, base_pwr.get('idle_pct'), '%') if show_d else ''}" if ip is not None else "—"
            im_s = f"{pwr.get('idle_mode', '—')} ({pwr.get('idle_name', '—')})"
            pwr_s = f"{pwr.get('pwr_mw', '—')}mW / {pwr.get('curr_ma', '—')}mA"
            heap_s = (
                f"{st['heap_live']}/{st['heap_peak']}"
                if ("heap_live" in st and "heap_peak" in st) else "—"
            )
            flt_s = f"smp={es.get('fault', '—')}, el2={st.get('faults', '—')}"
            if slp:
                badge = "PASS" if slp.get("passed") else "FAIL"
                spwr = slp.get("pwr_sleep", {}).get("pwr_mw", "—")
                slp_s = f"{badge} ({slp['sleep_rt_ms']:.0f} / {slp['wake_rt_ms']:.0f}ms, sleep={spwr}mW)"
            else:
                slp_s = "—"
            extra_vals = ""
            for k in extra_keys:
                ev = (es.get("extra") or {}).get(k, "—")
                ed = (dlt.get("extra_delta") or {}).get(k)
                cell = f"{ev} (Δ{ed})" if ed is not None else f"{ev}"
                extra_vals += f" {cell} |"
            lines.append(
                f"| `{r.get('phase')}` | {dlt.get('disp_delta', '—')} | {dlt.get('irq_delta', '—')} | "
                f"{es.get('hbAgeMs', '—')} | {ip_s} | {im_s} | {pwr_s} | {heap_s} | {flt_s} | {slp_s} |{extra_vals}"
            )
        lines.append("")

        # Table 4 (optional): Jitter under background load (--jitter-load)
        jitter_recs = [r for r in recs if r.get("jitter_load")]
        if jitter_recs:
            lines.append("### Core 0 UI Jitter Under Background Load (`--jitter-load`)")
            lines.append("")
            lines.append("| Phase | Taps OK | Keypad EL2 `p50/p95/max` | Keypad RT `p50/p95/max` | Trigger RT (`B` / `S` / `R`) | Max Stall (ms) |")
            lines.append("|---|---:|---|---|---|---:|")
            for r in jitter_recs:
                jl = r["jitter_load"]
                ke = jl.get("keypad_el2_ms")
                kr = jl.get("keypad_rt_ms")
                ke_s = f"{ke['p50']:.0f}/{ke['p95']:.0f}/{ke['max']:.0f}ms" if ke else "—"
                kr_s = f"{kr['p50']:.0f}/{kr['p95']:.0f}/{kr['max']:.0f}ms" if kr else "—"
                tr = jl.get("trigger_rt_ms") or {}
                tr_s = (
                    f"{tr.get('beeper_sync', '—')} / "
                    f"{tr.get('wifi_scan', '—')} / "
                    f"{tr.get('sip_reg', '—')}ms"
                )
                ms_s = f"{jl['max_stall_ms']:.0f}" if jl.get("max_stall_ms") is not None else "—"
                lines.append(
                    f"| `{r.get('phase')}` | {jl.get('ok_taps', 0)}/{jl.get('total_taps', 0)} | "
                    f"{ke_s} | {kr_s} | {tr_s} | {ms_s} |"
                )
            lines.append("")

    lines.extend([
        "## Reproducing",
        "",
        "```bash",
        "python3 tools/silo_bench.py --board stallion --phase <label> --reps 8 --sleep-test",
        "python3 tools/silo_bench.py --board komodo   --phase <label> --reps 8 --sleep-test",
        "```",
        "",
    ])
    md = "\n".join(lines)
    sanitize_check(md)
    return md


def run_self_test() -> int:
    # 1. Boot log parser
    sample_log = """
PONG board=stallion core=lean-el2-3layer
Boot Timing (ms)  : fdt=95 initrd=133 oled=8 total=328
HW Live SMP       : SMP START: OK(SM=0x03) SMP: live=1 cpu1=1 disp=1 irq1=0 hbAgeMs=0 fault=0
Boot Timing 2 (ms): usb=219 nv=727 bs=98 svc=94 dvfs=18 bootTot=1582
"""
    bt = parse_boot_log(sample_log)
    assert bt["meta"]["board"] == "stallion"
    assert bt["meta"]["boot_sm"] == "0x03"
    assert bt["timings_ms"]["fdt"] == 95
    assert bt["timings_ms"]["bootTot"] == 1582
    assert bt["timings_ms"]["dvfs"] == 18

    # 2. Generic ES parser (Phase 1 2-core AND Phase 4 4-core + lock/HVC counters)
    es_p1 = parse_es(
        "SMP: live=1 cpu1=1 mpidr1=0x81000100 psci=0x0 disp=629 irq1=32 hbAgeMs=457 fault=0\n"
        "SVC_MASK=0x03 (NetTls=1[v2,stg=1] Voice=1[v3,stg=1] Wifi=0[v4,stg=1] Media=0[v6,stg=1] Modem=0[v5,stg=1]) l2=0/29 order=NetTls>Voice\n"
    )
    assert es_p1["live"] == 1 and es_p1["online_secondary"] == 1 and es_p1["total_online_cpus"] == 2
    assert es_p1["disp"] == 629 and es_p1["irq_total"] == 32 and es_p1["svc_mask"] == "0x03"
    assert es_p1["services"]["NetTls"] == {"enabled": 1, "vmid": 2, "staged": 1}

    es_p4_a = parse_es(
        "SMP: live=1 cpu1=1 cpu2=1 cpu3=1 disp=100 irq1=10 irq2=20 irq3=30 hbAgeMs=12 fault=0 lAcq=500 lCont=12 lWaitUs=45 fHvc=1000\n"
        "SVC_MASK=0x1F (NetTls=1[v2,stg=1] Voice=1[v3,stg=1] Wifi=1[v4,stg=1] Media=1[v6,stg=1] Modem=1[v5,stg=1])\n"
    )
    es_p4_b = parse_es(
        "SMP: live=1 cpu1=1 cpu2=1 cpu3=1 disp=150 irq1=15 irq2=25 irq3=35 hbAgeMs=5 fault=0 lAcq=700 lCont=14 lWaitUs=50 fHvc=1400\n"
        "SVC_MASK=0x1F (NetTls=1[v2,stg=1] Voice=1[v3,stg=1] Wifi=1[v4,stg=1] Media=1[v6,stg=1] Modem=1[v5,stg=1])\n"
    )
    assert es_p4_a["online_secondary"] == 3 and es_p4_a["total_online_cpus"] == 4
    assert es_p4_a["extra"]["lAcq"] == 500 and es_p4_a["extra"]["fHvc"] == 1000
    dlt = compute_es_delta(es_p4_a, es_p4_b)
    assert dlt["disp_delta"] == 50 and dlt["irq_delta"] == 15
    assert dlt["extra_delta"] == {"lAcq": 200, "lCont": 2, "lWaitUs": 5, "fHvc": 400}

    # 3. Power & help status parsers
    pwr = parse_power(
        "PWR bat=89% fg=1 chg=1 vcell=4317mV curr=-4mA avgCurr=+0mA pwr=-17mW temp01=+331 "
        "vbus=1 btns=0x0 sleep=0 screen=awake idlePct=94% idleMode=1 idle=wfet"
    )
    assert pwr["bat_pct"] == 89 and pwr["curr_ma"] == -4 and pwr["pwr_mw"] == -17
    assert pwr["idle_pct"] == 94 and pwr["idle_mode"] == 1 and pwr["idle_name"] == "wfet"

    st = parse_help_status(
        "HELP cmds=[P,?] board=stallion faults=0 usb(replug=0,disconn=0,txAbort=1) heap=305792/308000"
    )
    assert st["faults"] == 0 and st["heap_live"] == 305792 and st["heap_peak"] == 308000 and st["usb_tx_abort"] == 1

    # 4. Percentiles & summary
    s = summarize_samples([10.0, 20.0, 30.0, 40.0, 50.0])
    assert s == {"min": 10.0, "p50": 30.0, "p95": 48.0, "max": 50.0, "mean": 30.0}

    # 5. Secret check
    blocked = False
    try:
        sanitize_check("leak SIP_PASSWORD=123")
    except RuntimeError:
        blocked = True
    assert blocked, "Secret guard failed"

    # 6. Round-trip JSONL + Markdown rendering with Phase 1 -> Phase 4 delta
    rec1 = {
        "schema_version": 1,
        "timestamp": "2026-12-24T00:00:00Z",
        "git_sha": "dbb9f5e",
        "board": "stallion",
        "resolution": "1080x2424",
        "phase": "phase1-2core-sm03",
        "reps": 8,
        "cam_reps": 8,
        "boot": bt,
        "ui": {
            "home": {"n": 8, "ok": 8, "el2_ms": None, "rt_ms": summarize_samples([420, 430, 440])},
            "phone_open": {"n": 8, "ok": 8, "el2_ms": summarize_samples([12, 13, 15]), "rt_ms": summarize_samples([450, 460, 470])},
            "keypad_tap": {"n": 8, "ok": 8, "el2_ms": summarize_samples([10, 14, 20]), "rt_ms": summarize_samples([440, 450, 460])},
            "scroll": {"n": 8, "ok": 8, "el2_ms": summarize_samples([15, 16, 17]), "rt_ms": summarize_samples([445, 455, 465])},
            "camera_probe": {"n": 8, "ok": 8, "el2_ms": None, "rt_ms": summarize_samples([3200, 3300, 3400])},
        },
        "smp": {"before": es_p1, "after": es_p1, "delta": {"disp_delta": 10, "irq_delta": 2}},
        "power": {"before": pwr, "after": pwr},
        "status": {"before": st, "after": st},
        "sleep_test": {"sleep_rt_ms": 510.0, "wake_rt_ms": 620.0, "passed": True, "pwr_sleep": {"pwr_mw": 4}},
    }
    rec4 = dict(rec1)
    rec4["phase"] = "phase4-fast-hvc"
    rec4["smp"] = {"before": es_p4_a, "after": es_p4_b, "delta": dlt}
    rec4["jitter_load"] = {
        "triggers": ["beeper_sync", "wifi_scan", "sip_reg"],
        "taps_per_trigger": 4,
        "total_taps": 12,
        "ok_taps": 12,
        "trigger_rt_ms": {"beeper_sync": 510.0, "wifi_scan": 520.0, "sip_reg": 490.0},
        "keypad_el2_ms": summarize_samples([11, 12, 14, 16]),
        "keypad_rt_ms": summarize_samples([590, 600, 610, 620]),
        "max_stall_ms": 620.0,
    }
    with tempfile.TemporaryDirectory() as td:
        jp = Path(td) / "results.jsonl"
        append_jsonl(jp, rec1)
        append_jsonl(jp, rec4)
        loaded = load_jsonl(jp)
        assert len(loaded) == 2
        md = render_markdown(loaded)
        assert "## stallion (1080x2424)" in md
        assert "`phase1-2core-sm03`" in md and "`phase4-fast-hvc`" in md
        assert "`fHvc`" in md and "1400 (Δ400)" in md
        assert "Core 0 UI Jitter Under Background Load" in md and "510.0 / 520.0 / 490.0ms" in md

    print("ALL silo_bench.py --self-test checks PASSED!")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Silo EL2 SMP live hardware benchmark harness")
    ap.add_argument("--board", choices=sorted(BOARD_UI.keys()), help="Target board (stallion or komodo)")
    ap.add_argument("--phase", help="Benchmark phase label (e.g. phase1-2core-sm03)")
    ap.add_argument("--sha", default=None, help="Override recorded git commit SHA (useful for RAM-booted worktree builds)")
    ap.add_argument("--reps", type=int, default=10, help="Repetitions per UI operation (default: 10)")
    ap.add_argument("--cam-reps", type=int, default=None, help="Override repetitions for camera_probe (default: --reps)")
    ap.add_argument("--sleep-test", action="store_true", help="Run sleep/wake (`send z`) transition & SMP offline/online test")
    ap.add_argument("--jitter-load", action="store_true", help="Measure Core 0 keypad_tap jitter under background Beeper/Wifi/SIP load")
    ap.add_argument("--out", default="bench/results.jsonl", help="Output JSONL path (default: bench/results.jsonl)")
    ap.add_argument("--report", default="bench/BENCHMARK.md", help="Output Markdown report path (default: bench/BENCHMARK.md)")
    ap.add_argument("--render-only", action="store_true", help="Only re-render Markdown report from existing JSONL")
    ap.add_argument("--self-test", action="store_true", help="Run offline unit self-test")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()

    out_path = Path(args.out)
    report_path = Path(args.report)
    if not out_path.is_absolute():
        out_path = REPO_ROOT / out_path
    if not report_path.is_absolute():
        report_path = REPO_ROOT / report_path

    if args.render_only:
        records = load_jsonl(out_path)
        md = render_markdown(records)
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(md, encoding="utf-8")
        print(f"Rendered {report_path} from {len(records)} record(s) in {out_path}")
        return 0

    if not args.board or not args.phase:
        ap.error("--board and --phase are required unless --self-test or --render-only is set")
    if args.reps < 1:
        ap.error("--reps must be >= 1")
    cam_reps = args.reps if args.cam_reps is None else args.cam_reps
    if cam_reps < 1:
        ap.error("--cam-reps must be >= 1")

    record = run_benchmark(
        board=args.board,
        phase=args.phase,
        reps=args.reps,
        cam_reps=cam_reps,
        sleep_test=args.sleep_test,
        jitter_load=args.jitter_load,
        sha_override=args.sha,
    )
    append_jsonl(out_path, record)
    records = load_jsonl(out_path)
    md = render_markdown(records)
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(md, encoding="utf-8")

    # Print concise summary
    ui = record["ui"]
    bt = record["boot"]["timings_ms"]
    es_a = record["smp"]["after"]
    dlt = record["smp"]["delta"]
    pwr = record["power"]["after"]
    st = record["status"]["after"]
    print(f"\n=== Benchmark Summary: {args.board} / {args.phase} ({record['git_sha']}) ===")
    print(f"  bootTot={bt.get('bootTot')}ms (fdt={bt.get('fdt')} initrd={bt.get('initrd')} oled={bt.get('oled')} usb={bt.get('usb')} nv={bt.get('nv')} bs={bt.get('bs')} svc={bt.get('svc')} dvfs={bt.get('dvfs')})")
    for op in ("home", "phone_open", "keypad_tap", "scroll", "camera_probe"):
        o = ui[op]
        el2_s = f"el2 p50/p95={o['el2_ms']['p50']}/{o['el2_ms']['p95']}ms" if o["el2_ms"] else "el2=n/a"
        rt_s = f"rt p50/p95={o['rt_ms']['p50']}/{o['rt_ms']['p95']}ms" if o["rt_ms"] else "rt=n/a"
        print(f"  {op:13s}: ok={o['ok']}/{o['n']}  {el2_s:24s}  {rt_s}")
    print(
        f"  SMP: cpus={_cpus_label(es_a)} SVC_MASK={es_a.get('svc_mask')} "
        f"disp_delta={dlt.get('disp_delta')} irq_delta={dlt.get('irq_delta')} "
        f"hbAgeMs={es_a.get('hbAgeMs')} fault={es_a.get('fault')}"
    )
    print(
        f"  PWR/MEM: idlePct={pwr.get('idle_pct')}% idleMode={pwr.get('idle_mode')}({pwr.get('idle_name')}) "
        f"pwr={pwr.get('pwr_mw')}mW curr={pwr.get('curr_ma')}mA "
        f"heap={st.get('heap_live')}/{st.get('heap_peak')} faults={st.get('faults')} usb_retries={record['usb_retries']}"
    )
    if record.get("jitter_load"):
        jl = record["jitter_load"]
        ke = jl.get("keypad_el2_ms") or {}
        kr = jl.get("keypad_rt_ms") or {}
        print(
            f"  JITTER-LOAD: ok={jl['ok_taps']}/{jl['total_taps']} "
            f"kp_el2 p50/p95/max={ke.get('p50')}/{ke.get('p95')}/{ke.get('max')}ms "
            f"kp_rt p50/p95/max={kr.get('p50')}/{kr.get('p95')}/{kr.get('max')}ms "
            f"triggers={jl['trigger_rt_ms']} max_stall={jl['max_stall_ms']}ms"
        )
    if record["sleep_test"]:
        sl = record["sleep_test"]
        print(
            f"  SLEEP-TEST: passed={sl['passed']} sleep={sl['sleep_rt_ms']}ms wake={sl['wake_rt_ms']}ms "
            f"offline_ok={sl['secondary_offline_verified']} online_ok={sl['secondary_online_verified']} "
            f"sleep_pwr={sl['pwr_sleep'].get('pwr_mw')}mW wake_faults={sl['wake_faults']}"
        )
    print(f"  Saved JSONL -> {out_path}")
    print(f"  Updated report -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
