#!/usr/bin/env python3
"""Unified live diagnostics dashboard for Netgate 6100 (SiloX86) and BPI-R4 (SiloEl2)."""

import argparse
import datetime
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import silo_bpi_auth as auth


def query_ng(host: str, port: int, sk: bytes, cmd: str, timeout: float = 8.0) -> str:
    return auth.send_simple_cmd(host, port, sk, cmd.encode(), timeout=timeout).rstrip("\r\n")


def render_once(ng_host: str, bpi_host: str, port: int, sk: bytes, timeout: float) -> None:
    ts = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    print(f"=== SILO DIAG @ {ts} ===")
    try:
        diag = query_ng(ng_host, port, sk, "DIAG", timeout=timeout)
        print(diag)
    except Exception as exc:
        print(f"Netgate 6100 ({ng_host}:{port}): unreachable ({exc})")

    print()
    print(f"--- BPI-R4 ({bpi_host}:{port}) ---")
    try:
        raw_gs = query_ng(bpi_host, port, sk, "GS", timeout=min(timeout, 4.0))
        j = json.loads(raw_gs)
        print(
            f"slot={j.get('slot')} state={j.get('upgrade_state')} "
            f"up={j.get('uptime_ms', 0) // 1000}s "
            f"eth_rx={j.get('eth_rx')} eth_tx={j.get('eth_tx')} "
            f"wan0={j.get('wan0_up')} wan1={j.get('wan1_up')} "
            f"wifi7={j.get('wifi7')} ssid='{j.get('wifi_ssid', '')}' "
            f"ch={j.get('wifi_ch')} sta={j.get('wifi_sta')} "
            f"heap={j.get('heap_live')}/{j.get('heap_peak')}B"
        )
        sfp = query_ng(bpi_host, port, sk, "SFP STATUS", timeout=min(timeout, 4.0))
        print(sfp)
    except Exception as exc:
        print(f"offline ({exc})")


def main() -> int:
    ap = argparse.ArgumentParser(description="Unified Silo Netgate 6100 + BPI-R4 diagnostics")
    ap.add_argument("--ng", default="192.168.2.216", help="Netgate 6100 management IP")
    ap.add_argument("--bpi", default="192.168.2.214", help="BPI-R4 management IP")
    ap.add_argument("--port", type=int, default=auth.DEFAULT_PORT)
    ap.add_argument("--key", default=auth.DEFAULT_KEY_PATH)
    ap.add_argument("--timeout", type=float, default=8.0)
    ap.add_argument("--watch", type=float, default=0.0, help="Poll interval in seconds (0 = once)")
    ap.add_argument("--blink", type=int, default=None, help="Blink Netgate 6100 port LED for 4s then restore auto")
    ap.add_argument("--cmd", default=None, help="Run a single raw command on Netgate 6100")
    args = ap.parse_args()

    sk, _ = auth.ensure_keypair(args.key)

    if args.blink is not None:
        print(query_ng(args.ng, args.port, sk, f"LED {args.blink} blink", timeout=args.timeout))
        try:
            time.sleep(4.0)
        finally:
            print(query_ng(args.ng, args.port, sk, f"LED {args.blink} auto", timeout=args.timeout))
        return 0

    if args.cmd is not None:
        print(query_ng(args.ng, args.port, sk, args.cmd, timeout=args.timeout))
        return 0

    if args.watch > 0:
        try:
            while True:
                render_once(args.ng, args.bpi, args.port, sk, args.timeout)
                print()
                time.sleep(args.watch)
        except KeyboardInterrupt:
            return 0
    else:
        render_once(args.ng, args.bpi, args.port, sk, args.timeout)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
