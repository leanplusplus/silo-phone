#!/usr/bin/env python3
"""Safe OTA staging & wuli cutover helper for Silo Netgate 6100 (router-6100).

Modes:
  --stage-ota [--host 192.168.2.216]
      Uploads build/netgate6100/EFI/BOOT/BOOTX64.EFI to the alternate slot
      while verifying router_on=False (safe BRIDGE mode; zero conflict with Alta).
  --apply-wuli --confirm-alta-disconnected [--host 192.168.2.216]
      Applies the exact wuli Alta Route10 replacement profile (Aeronet 10G Static /30,
      Claro DHCP, Starlink DHCP, LAN 192.168.2.1/23 pool .2.30-.3.252, direct DNS
      1.1.1.1/8.8.8.8, DNSPROXY OFF, STEER ON, all 7 Alta static DHCP reservations,
      WAN mgmt OFF, ROUTER ON, SAVE). Refuses to run without --confirm-alta-disconnected.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT_DIR = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import silo_bpi_auth as auth  # noqa: E402

DEFAULT_HOST = "192.168.2.216"
DEFAULT_PORT = 5112
DEFAULT_EFI = ROOT_DIR / "build/netgate6100/EFI/BOOT/BOOTX64.EFI"

WULI_STATIC_LEASES = [
    ("72:af:09:a5:01:b8", "192.168.2.80"),   # SLZB-MR3U-Lagoon
    ("52:78:7d:d0:45:04", "192.168.2.126"),  # SLZB-MR3U-Nursery
    ("ec:71:db:a6:ff:a9", "192.168.2.65"),   # reolink 16
    ("ec:71:db:4e:01:33", "192.168.2.84"),   # Reolink 15 front door
    ("ac:eb:e6:f1:73:dc", "192.168.3.245"),  # shelly smart plug
    ("fc:b2:14:9f:f8:f5", "192.168.2.81"),   # reserved unnamed
    ("32:93:91:c1:95:8f", "192.168.2.106"),  # reserved unnamed
]


def send_cmd(host: str, port: int, sk: bytes, cmd: str, timeout: float = 8.0) -> str:
    raw = auth.send_simple_cmd(host, port, sk, cmd.encode("ascii"), timeout=timeout, retries=2)
    return raw.strip()


def cmd_stage_ota(host: str, port: int, efi_path: Path, sk: bytes) -> int:
    if not efi_path.is_file():
        print(f"ERROR: missing EFI binary at {efi_path}", file=sys.stderr)
        return 1
    pre_os = auth.parse_ota_status(send_cmd(host, port, sk, "OS"))
    pre_rtr = json.loads(send_cmd(host, port, sk, "ROUTER JSON"))
    print(f"PRE: slot={pre_os.get('slot')} state={pre_os.get('upgrade_state')} router_on={pre_rtr.get('router_on')}")
    if pre_rtr.get("router_on") is not False:
        print("ABORT: router-6100 has router_on=True; refusing blind OTA while Alta may be live.", file=sys.stderr)
        return 2

    img_len = efi_path.stat().st_size
    print(f"Staging {efi_path} ({img_len} bytes) -> {host}:{port} alternate slot (safe BRIDGE mode)...")
    rc = auth.run_upgrade(host, port, sk, str(efi_path), allow_raw=True)
    if rc != 0:
        print(f"ERROR: OTA upgrade failed with exit code {rc}", file=sys.stderr)
        return rc
    final_os = auth.parse_ota_status(send_cmd(host, port, sk, "OS"))
    print(f"POST OS: {json.dumps(final_os, sort_keys=True)}")

    post_rtr = json.loads(send_cmd(host, port, sk, "ROUTER JSON"))
    wdt_out = send_cmd(host, port, sk, "WDT STATUS")
    print(f"POST WDT: {wdt_out}")
    print(
        f"POST ROUTER: router_on={post_rtr.get('router_on')} "
        f"lan={post_rtr.get('lan_ip')}/{post_rtr.get('lan_prefix')} "
        f"dns_proxy={post_rtr.get('dns_proxy_enabled')} "
        f"steer={post_rtr.get('syn_steer_enabled')} "
        f"wdt_active={post_rtr.get('wdt_active')} "
        f"wdt_base={post_rtr.get('wdt_tco_base')} "
        f"ports={len(post_rtr.get('ports', []))}"
    )
    if post_rtr.get("router_on") is not False:
        print("WARNING: post-OTA router_on is not False!", file=sys.stderr)
        return 3
    return 0


def cmd_apply_wuli(host: str, port: int, sk: bytes, confirmed: bool) -> int:
    if not confirmed:
        print(
            "REFUSED: --apply-wuli enables 192.168.2.1/23 DHCP + ROUTER ON. "
            "Disconnect Alta Route10 first and pass --confirm-alta-disconnected.",
            file=sys.stderr,
        )
        return 2
    cmds = [
        "ROUTER OFF",
        "ROUTER PORT 2 wan FORCE",       # OPT1 10G SFP+ -> Aeronet
        "ROUTER SFP 2 sr",               # FS SFP-10GSR-85-I fiber
        "ROUTER WANSTATIC 2 139.60.183.154 255.255.255.252 139.60.183.153 1.1.1.1",
        "ROUTER PORT 0 wan FORCE",       # WAN1 1G -> Claro DHCP
        "ROUTER WANDHCP 0",
        "ROUTER PORT 1 wan FORCE",       # WAN2 1G -> Starlink DHCP
        "ROUTER WANDHCP 1",
        "ROUTER PORT 3 lan FORCE",       # OPT2 10G SFP+ LAN
        "ROUTER SFP 3 da",
        "ROUTER PORT 4 lan FORCE",       # LAN1
        "ROUTER PORT 5 lan FORCE",       # LAN2
        "ROUTER PORT 6 lan FORCE",       # LAN3
        "ROUTER PORT 7 lan FORCE",       # LAN4
        "ROUTER WANPRIO 2 0 1",          # Aeronet > Claro > Starlink
        "ROUTER LAN 192.168.2.1/23 192.168.2.30 192.168.3.252",
        "ROUTER PROBE 1.1.1.1",
        "ROUTER DNS 1.1.1.1 8.8.8.8",
        "ROUTER DNSPROXY OFF",
        "ROUTER STEER ON",
        "ROUTER STATIC CLEAR",
    ]
    for mac, ip in WULI_STATIC_LEASES:
        cmds.append(f"ROUTER STATIC ADD {mac} {ip}")
    cmds.extend([
        "ROUTER MGMT WAN OFF FORCE",
        "ROUTER ON",
        "ROUTER SAVE",
    ])
    for c in cmds:
        resp = send_cmd(host, port, sk, c)
        print(f"  > {c}\n    {resp}")
        if " ERR " in resp or resp.startswith("ERR "):
            print(f"ABORT: command failed: {c} -> {resp}", file=sys.stderr)
            return 1
    print("DONE: wuli profile applied and saved to UEFI NVRAM. Reconnect on 192.168.2.1:5112.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--stage-ota", action="store_true")
    mode.add_argument("--apply-wuli", action="store_true")
    ap.add_argument("--confirm-alta-disconnected", action="store_true")
    ap.add_argument("--host", default=DEFAULT_HOST)
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    ap.add_argument("--efi", type=Path, default=DEFAULT_EFI)
    ap.add_argument("--key", default=auth.DEFAULT_KEY_PATH)
    args = ap.parse_args()

    sk, _pk = auth.ensure_keypair(args.key)
    if args.stage_ota:
        return cmd_stage_ota(args.host, args.port, args.efi, sk)
    return cmd_apply_wuli(args.host, args.port, sk, args.confirm_alta_disconnected)


if __name__ == "__main__":
    raise SystemExit(main())
