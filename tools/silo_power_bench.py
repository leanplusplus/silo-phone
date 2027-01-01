#!/usr/bin/env python3
"""Zero-pip-dependency automated multi-state power benchmark harness for Silo EL2.

Drives MAX77779 CHGIN-suspend (`'EU'`) true battery-draw measurements across display,
CPU idle, DVFS, PCIe ASPM L1, Wi-Fi PM, and Battery Saver states on live Tensor G4
hardware (`komodo` / `stallion`), saves structured JSONL to `bench/power_results.jsonl`,
and prints an estimated battery-life comparison table.

Always restores normal awake / charging / idle / ASPM state in a `finally:` block.
"""

import argparse
import ctypes
import datetime
import json
import re
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
import tools.silo_ctl as sc

BOARD_SPEC = {
    "komodo": {"pid": 0x5110, "cap_mah": 5060, "name": "Pixel 9 Pro XL (komodo)"},
    "stallion": {"pid": 0x5111, "cap_mah": 5100, "name": "Pixel 10a (stallion)"},
}

BATT_DRAW_RE = re.compile(
    r"BATT_DRAW\s+reg=(0x[0-9a-fA-F]+)\s+orig=(0x[0-9a-fA-F]+)\s+susp=(0x[0-9a-fA-F]+)\s+"
    r"suspOk=(\d+)\s+ms=(\d+)\s+samples=(\d+)\s+screen=(\S+)\s+idle=(\S+)\s+"
    r"vcell=(\d+)mV\s+meanCurr=([+-]?\d+)mA\s+curr=([+-]?\d+)mA\s+"
    r"minCurr=([+-]?\d+)mA\s+maxCurr=([+-]?\d+)mA\s+avgCurr=([+-]?\d+)mA\s+"
    r"pwr=([+-]?\d+)mW\s+temp01=([+-]?\d+)\s+d01=(0x[0-9a-fA-F]+)\s+d02=(0x[0-9a-fA-F]+)\s+"
    r"restored=(0x[0-9a-fA-F]+)\s+restoreOk=(\d+)"
)


def git_sha() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"], cwd=str(REPO_ROOT), text=True
        ).strip()
    except Exception:
        return "unknown"


def parse_batt_draw(text: str) -> dict | None:
    m = BATT_DRAW_RE.search(text)
    if not m:
        return None
    mean_ma = int(m.group(10))
    pwr_mw = int(m.group(15))
    return {
        "orig": m.group(2),
        "susp_ok": m.group(4) == "1",
        "ms": int(m.group(5)),
        "samples": int(m.group(6)),
        "screen": m.group(7),
        "idle": m.group(8),
        "vcell_mv": int(m.group(9)),
        "mean_curr_ma": mean_ma,
        "abs_ma": abs(mean_ma),
        "min_curr_ma": int(m.group(12)),
        "max_curr_ma": int(m.group(13)),
        "pwr_mw": pwr_mw,
        "abs_mw": abs(pwr_mw),
        "temp_c": round(int(m.group(16)) / 10.0, 1),
        "restore_ok": m.group(20) == "1",
    }


def send_cmd(h, cmd: bytes, timeout_s: float = 6.0, initial_wait_s: float = 2.0) -> str:
    for attempt in range(3):
        try:
            return sc.send_payload_read_text(
                h, cmd, timeout_s=timeout_s, idle_stop_s=0.45, initial_wait_s=initial_wait_s
            ).strip()
        except Exception:
            if attempt == 2:
                raise
            time.sleep(0.4)
    return ""


def set_screen_state(h, want: str) -> None:
    es = send_cmd(h, b"Es", timeout_s=5.0, initial_wait_s=1.5)
    is_sleeping = "sleep=1" in es
    if want == "awake":
        if is_sleeping:
            send_cmd(h, b"EB", timeout_s=5.0, initial_wait_s=1.5)
        else:
            send_cmd(h, b"EB", timeout_s=5.0, initial_wait_s=1.5)
    elif want == "dimmed":
        if is_sleeping:
            send_cmd(h, b"EB", timeout_s=5.0, initial_wait_s=1.5)
            time.sleep(0.3)
        send_cmd(h, b"Eb", timeout_s=5.0, initial_wait_s=1.5)
    elif want == "sleeping":
        if not is_sleeping:
            send_cmd(h, b"z", timeout_s=5.0, initial_wait_s=1.5)
    time.sleep(0.6)


def measure_state(h, label: str, setup_cmds: list[bytes], screen: str, settle_s: float, repeats: int, cap_mah: int) -> dict:
    for c in setup_cmds:
        send_cmd(h, c, timeout_s=6.0, initial_wait_s=2.0)
        time.sleep(0.15)
    set_screen_state(h, screen)
    time.sleep(settle_s)
    runs = []
    for _ in range(repeats):
        out = send_cmd(h, b"EU", timeout_s=12.0, initial_wait_s=7.5)
        parsed = parse_batt_draw(out)
        if parsed and parsed["susp_ok"] and parsed["restore_ok"]:
            runs.append(parsed)
        time.sleep(0.4)
    if not runs:
        return {"label": label, "ok": False, "error": "no_valid_EU_samples"}
    avg_mw = round(sum(r["abs_mw"] for r in runs) / len(runs), 1)
    avg_ma = round(sum(r["abs_ma"] for r in runs) / len(runs), 1)
    vcell = round(sum(r["vcell_mv"] for r in runs) / len(runs), 1)
    temp_c = round(sum(r["temp_c"] for r in runs) / len(runs), 1)
    est_h = round(cap_mah / avg_ma, 1) if avg_ma > 0 else 0.0
    return {
        "label": label,
        "ok": True,
        "screen": runs[-1]["screen"],
        "idle": runs[-1]["idle"],
        "repeats": len(runs),
        "vcell_mv": vcell,
        "mean_ma": avg_ma,
        "mean_mw": avg_mw,
        "temp_c": temp_c,
        "est_hours": est_h,
        "runs": runs,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Automated multi-state MAX77779 power benchmark for Silo EL2")
    ap.add_argument("--board", choices=list(BOARD_SPEC.keys()), default="komodo")
    ap.add_argument("--repeats", type=int, default=2, help="Number of 4s EU samples per state")
    ap.add_argument("--out", default=str(REPO_ROOT / "bench" / "power_results.jsonl"))
    ap.add_argument("--self-test", action="store_true", help="Run offline parser self-test and exit")
    args = ap.parse_args()

    if args.self_test:
        sample = (
            "BATT_DRAW reg=0xbc orig=0x05 susp=0x00 suspOk=1 ms=4000 samples=8 "
            "screen=sleeping idle=wfet vcell=4294mV meanCurr=-187mA curr=-199mA "
            "minCurr=-200mA maxCurr=-178mA avgCurr=-91mA pwr=-802mW temp01=+343 "
            "d01=0xb8 d02=0x44 restored=0x05 restoreOk=1"
        )
        p = parse_batt_draw(sample)
        assert p is not None and p["abs_ma"] == 187 and p["abs_mw"] == 802 and p["restore_ok"]
        print("silo_power_bench.py --self-test: PASS")
        return 0

    spec = BOARD_SPEC[args.board]
    sc.PID = spec["pid"]
    ctx = ctypes.c_void_p()
    sc.lib_real.libusb_init(ctypes.byref(ctx))
    h, _ = sc.open_silo(ctx, timeout_s=10.0)

    # Disable auto-sleep during active states so measurements never race with the 60s timer
    results = []
    scenarios = [
        ("awake_100_wfet_wifi_pm0",    [b"Ea", b"E2", b"Ep", b"El", b"Ev"], "awake",    1.0),
        ("awake_100_wfet_wifi_pm2",    [b"Ea", b"E2", b"EP", b"El", b"Ev"], "awake",    1.0),
        ("dim_15_wfet_wifi_pm2",       [b"Ea", b"E2", b"EP", b"El", b"Ev"], "dimmed",   1.0),
        ("sleep_wfet_wifi_pm2_noL1",   [b"Ea", b"E2", b"EP", b"El", b"Ew"], "sleeping", 1.5),
        ("sleep_wfet_wifi_pm2_aspmL1", [b"Ea", b"E2", b"EP", b"EW", b"EL"], "sleeping", 1.5),
        ("sleep_cnthp_wfi_aspmL1",     [b"Ea", b"E3", b"EP", b"EW", b"EL"], "sleeping", 1.5),
        ("sleep_psci_suspend_aspmL1",  [b"Ea", b"E4", b"EP", b"EW", b"EL"], "sleeping", 1.5),
        ("sleep_battery_saver_wfet",   [b"Ea", b"E2", b"EP", b"EV"],        "sleeping", 1.5),
    ]

    print(f"=== Silo EL2 Power Benchmark: {spec['name']} ({spec['cap_mah']} mAh) ===", flush=True)
    try:
        for label, cmds, scr, settle in scenarios:
            res = measure_state(h, label, cmds, scr, settle, args.repeats, spec["cap_mah"])
            results.append(res)
            if res["ok"]:
                print(
                    f"  {label:30s} | {res['mean_ma']:6.1f} mA | {res['mean_mw']:7.1f} mW | "
                    f"est {res['est_hours']:5.1f} h | idle={res['idle']} v={res['vcell_mv']:.0f}mV T={res['temp_c']}C",
                    flush=True,
                )
            else:
                print(f"  {label:30s} | FAIL: {res.get('error')}", flush=True)
    finally:
        # Always restore clean awake state, wfet idle mode, auto-sleep ON, Battery Saver OFF
        try:
            send_cmd(h, b"E2")
            send_cmd(h, b"El")
            send_cmd(h, b"EW")
            send_cmd(h, b"Ev")
            send_cmd(h, b"EA")
            set_screen_state(h, "awake")
        except Exception:
            pass

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    record = {
        "ts": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "git_sha": git_sha(),
        "board": args.board,
        "cap_mah": spec["cap_mah"],
        "results": results,
    }
    with out_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(record) + "\n")
    print(f"\nAppended power benchmark record to {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
