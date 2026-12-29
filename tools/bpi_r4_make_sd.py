#!/usr/bin/env python3
"""Builds and verifies a ready-to-flash Banana Pi BPI-R4 A/B Silo EL2 microSD image.

Starts from OpenWrt 24.10.8's official BPI-R4 SD image so the MBR/GPT (LBA 0..33),
official SD `bl2` preloader (LBA 34..8191), `factory` (LBA 9216..13311), and official
SD `fip` (LBA 13312..21503) remain intact, then writes:
- redundant `ubootenv` (LBA 8192 / 0x400000 & 0x440000): node-specific IP, `silo_node_id`,
  `bootargs=... silo_node=N`, 2-second TFTP override, and 3-strike A/B rollback
- `recovery`   (LBA 24576 / 0x6000): Slot B — Silo EL2 FIT image (`silo-bpi-r4.itb`)
- `production` (LBA 131072 / 0x20000): Slot A — Silo EL2 FIT image (`silo-bpi-r4.itb`)

Does NOT flash any block device.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import struct
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD = os.path.join(ROOT, "build")

SD_REF = os.path.join(BUILD, "openwrt-24.10.8-mediatek-filogic-bananapi_bpi-r4-sdcard.img")
ITB_PATH = os.path.join(BUILD, "silo-bpi-r4.itb")
OUT_IMG_DEFAULT = os.path.join(BUILD, "silo-bpi-r4-node2-sdcard.img")

LBA_BL2 = 34
LBA_UBOOTENV = 8192
LBA_FIP = 13312
LBA_RECOVERY = 24576      # Slot B (32 MiB)
LBA_PRODUCTION = 131072   # Slot A (448 MiB)

ENV_OFF_0 = LBA_UBOOTENV * 512           # 0x400000
ENV_OFF_1 = ENV_OFF_0 + 0x40000          # 0x440000
ENV_SIZE = 0x40000                       # 256 KiB per redundant copy

FIP_TOC_MAGIC = 0xAA640001
FDT_MAGIC = 0xD00DFEED
MAX_SLOT_BYTES = 0x4000 * 512            # 8 MiB direct mmc read window


def default_ip_for_node(node_id: int) -> str:
    return f"192.168.2.{214 + (node_id - 1) * 4}"


def make_sd_env_vars(node_id: int, ipaddr: str, serverip: str, bootfile: str) -> list[str]:
    return [
        f"ipaddr={ipaddr}",
        f"serverip={serverip}",
        "netmask=255.255.254.0",
        f"bootfile={bootfile}",
        f"bootargs=console=ttyS0,115200n1 pci=pcie_bus_perf silo_node={node_id}",
        f"silo_node_id={node_id}",
        "loadaddr=0x50000000",
        "bootconf=config-mt7988a-bananapi-bpi-r4",
        "bootconf_base=config-mt7988a-bananapi-bpi-r4",
        "bootconf_sd=mt7988a-bananapi-bpi-r4-sd",
        "bootconf_extra=",
        "part_default=production",
        "part_recovery=recovery",
        "bootled_pwr=green:status",
        "bootled_rec=blue:status",
        "netretry=no",
        "tftptimeout=1000",
        "tftptimeoutcountmax=2",
        "bootdelay=2",
        "bootmenu_delay=0",
        "boot_first=run bootcmd",
        "boot_default=run bootcmd",
        "bootmenu_0=Run default boot command.=run bootcmd",
        "silo_active_slot=A",
        "silo_pending_slot=B",
        "silo_upgrade_pending=0",
        "silo_bootcount=0",
        "bootlimit=3",
        "silo_min_rev=1",
        "silo_rollback_reason=",
        "boot_production=led $bootled_pwr on ; mmc dev 0 && mmc read $loadaddr 0x20000 0x4000 && bootm $loadaddr#$bootconf ; led $bootled_pwr off",
        "boot_recovery=led $bootled_rec on ; mmc dev 0 && mmc read $loadaddr 0x6000 0x4000 && bootm $loadaddr#$bootconf ; led $bootled_rec off",
        "boot_slot_A=run boot_production",
        "boot_slot_B=run boot_recovery",
        'boot_silo_slot=if test "$silo_target_slot" = "B" ; then run boot_slot_B ; else run boot_slot_A ; fi',
        "boot_sdmmc=run boot_production ; run boot_recovery",
        'boot_silo_ab=if test "$silo_upgrade_pending" = "1" ; then if itest $silo_bootcount -lt $bootlimit ; then setexpr silo_bootcount $silo_bootcount + 1 ; saveenv ; setenv silo_target_slot $silo_pending_slot ; run boot_silo_slot ; else setenv silo_upgrade_pending 0 ; setenv silo_bootcount 0 ; setenv silo_rollback_reason bootlimit ; saveenv ; setenv silo_target_slot $silo_active_slot ; run boot_silo_slot ; fi ; else setenv silo_target_slot $silo_active_slot ; run boot_silo_slot ; fi ; run boot_sdmmc',
        "boot_silo_tftp=led $bootled_rec on ; if tftpboot $loadaddr $bootfile ; then bootm $loadaddr#$bootconf ; fi ; led $bootled_rec off",
        "bootcmd=run boot_silo_tftp ; if pstore check ; then run boot_recovery ; else run boot_silo_ab ; fi",
    ]


def build_redund_env(vars_list: list[str], flags: int) -> bytes:
    payload = ("\x00".join(vars_list) + "\x00\x00").encode("ascii")
    data_len = ENV_SIZE - 5
    if len(payload) > data_len:
        raise ValueError(f"U-Boot env too large ({len(payload)} > {data_len})")
    data = payload + b"\x00" * (data_len - len(payload))
    crc = zlib.crc32(data) & 0xFFFFFFFF
    return struct.pack("<IB", crc, flags) + data


def parse_redund_env(blob: bytes) -> tuple[int, dict[str, str]]:
    if len(blob) != ENV_SIZE:
        raise ValueError(f"Bad env size {len(blob)} != {ENV_SIZE}")
    stored_crc, flags = struct.unpack_from("<IB", blob, 0)
    data = blob[5:]
    calc_crc = zlib.crc32(data) & 0xFFFFFFFF
    if stored_crc != calc_crc:
        raise ValueError(f"U-Boot env CRC mismatch: stored={stored_crc:#x} calc={calc_crc:#x}")
    end = data.find(b"\x00\x00")
    if end < 0:
        raise ValueError("U-Boot env missing NUL-NUL terminator")
    entries: dict[str, str] = {}
    for item in data[:end].decode("ascii").split("\x00"):
        if "=" in item:
            k, v = item.split("=", 1)
            entries[k] = v
    return flags, entries


def parse_gpt(img: bytes) -> dict[str, tuple[int, int]]:
    hdr = bytearray(img[512 : 512 + 92])
    sig, _rev, hsz, stored_hcrc, _res, _cur, _bak, _first, _last, _guid, part_lba, num_parts, part_sz, stored_pcrc = (
        struct.unpack("<8sIIIIQQQQ16sQIII", hdr)
    )
    if sig != b"EFI PART":
        raise ValueError(f"Bad GPT signature: {sig!r}")
    hdr[16:20] = b"\x00\x00\x00\x00"
    calc_hcrc = zlib.crc32(hdr[:hsz]) & 0xFFFFFFFF
    if stored_hcrc != calc_hcrc:
        raise ValueError(f"GPT header CRC mismatch: stored={stored_hcrc:#x} calc={calc_hcrc:#x}")
    part_bytes = img[part_lba * 512 : part_lba * 512 + num_parts * part_sz]
    calc_pcrc = zlib.crc32(part_bytes) & 0xFFFFFFFF
    if stored_pcrc != calc_pcrc:
        raise ValueError(f"GPT partition array CRC mismatch: stored={stored_pcrc:#x} calc={calc_pcrc:#x}")
    parts: dict[str, tuple[int, int]] = {}
    for i in range(num_parts):
        ent = part_bytes[i * part_sz : (i + 1) * part_sz]
        if all(b == 0 for b in ent[:16]):
            continue
        first, last, _attrs = struct.unpack("<QQQ", ent[32:56])
        name = ent[56:128].decode("utf-16le").rstrip("\x00")
        parts[name] = (first, last)
    return parts


def verify_sd_image(
    img_path: str,
    node_id: int,
    ipaddr: str,
    slot_a_path: str,
    slot_b_path: str,
) -> None:
    raw = open(img_path, "rb").read()
    parts = parse_gpt(raw)
    for name, exp_lba in (
        ("bl2", LBA_BL2),
        ("ubootenv", LBA_UBOOTENV),
        ("fip", LBA_FIP),
        ("recovery", LBA_RECOVERY),
        ("production", LBA_PRODUCTION),
    ):
        if name not in parts:
            raise SystemExit(f"VERIFY FAIL: missing GPT partition {name!r}")
        if parts[name][0] != exp_lba:
            raise SystemExit(f"VERIFY FAIL: partition {name!r} at LBA {parts[name][0]} != {exp_lba}")

    # Verify non-zero SD bl2 preloader
    bl2_first, bl2_last = parts["bl2"]
    bl2_sample = raw[bl2_first * 512 : (bl2_first + 64) * 512]
    assert any(b != 0 for b in bl2_sample), "VERIFY FAIL: SD bl2 preloader is all zeros"

    # Verify FIP magic
    fip_magic = struct.unpack_from("<I", raw, LBA_FIP * 512)[0]
    assert fip_magic == FIP_TOC_MAGIC, f"VERIFY FAIL: bad FIP magic 0x{fip_magic:08x}"

    # Verify redundant U-Boot environments
    f0, env0 = parse_redund_env(raw[ENV_OFF_0 : ENV_OFF_0 + ENV_SIZE])
    f1, env1 = parse_redund_env(raw[ENV_OFF_1 : ENV_OFF_1 + ENV_SIZE])
    assert f0 == 1 and f1 == 0, f"Unexpected env flags: {f0}, {f1}"
    assert env0 == env1, "Primary and redundant U-Boot env differ"
    assert env0.get("ipaddr") == ipaddr, f"Bad ipaddr: {env0.get('ipaddr')!r} != {ipaddr!r}"
    assert env0.get("silo_node_id") == str(node_id), f"Bad silo_node_id: {env0.get('silo_node_id')!r}"
    assert f"silo_node={node_id}" in env0.get("bootargs", ""), f"Missing silo_node={node_id} in bootargs"
    assert env0.get("boot_first") == "run bootcmd", "Missing boot_first=run bootcmd"
    assert env0.get("boot_default") == "run bootcmd", "Missing boot_default=run bootcmd"
    assert env0.get("tftptimeout") == "1000" and env0.get("tftptimeoutcountmax") == "2", "Missing 2s TFTP override"
    assert "boot_silo_tftp" in env0.get("bootcmd", "") and "boot_silo_ab" in env0.get("bootcmd", ""), "Bad bootcmd"

    # Verify Slot B (recovery) & Slot A (production)
    slot_a_ref = open(slot_a_path, "rb").read()
    slot_b_ref = open(slot_b_path, "rb").read()
    assert len(slot_a_ref) <= MAX_SLOT_BYTES, f"Slot A ({len(slot_a_ref)} B) exceeds 8 MiB window"
    assert len(slot_b_ref) <= MAX_SLOT_BYTES, f"Slot B ({len(slot_b_ref)} B) exceeds 8 MiB window"

    slot_b_img = raw[LBA_RECOVERY * 512 : LBA_RECOVERY * 512 + len(slot_b_ref)]
    slot_a_img = raw[LBA_PRODUCTION * 512 : LBA_PRODUCTION * 512 + len(slot_a_ref)]
    assert struct.unpack_from(">I", slot_b_img, 0)[0] == FDT_MAGIC, "Slot B bad FDT/FIT magic"
    assert struct.unpack_from(">I", slot_a_img, 0)[0] == FDT_MAGIC, "Slot A bad FDT/FIT magic"
    assert slot_b_img == slot_b_ref, "Slot B payload mismatch"
    assert slot_a_img == slot_a_ref, "Slot A payload mismatch"

    a_sha = hashlib.sha256(slot_a_ref).hexdigest()[:16]
    b_sha = hashlib.sha256(slot_b_ref).hexdigest()[:16]
    print(f"VERIFY PASS: {img_path} ({len(raw)} B / {len(raw) / (1024 * 1024):.1f} MiB)")
    print(f"  Node       : id={node_id} ip={ipaddr} mac=02:51:10:b4:{node_id - 1:02x}:01")
    print(f"  GPT        : OK (bl2@{LBA_BL2}, ubootenv@{LBA_UBOOTENV}, fip@{LBA_FIP}, recovery@{LBA_RECOVERY}, production@{LBA_PRODUCTION})")
    print(f"  SD bl2     : OK (LBA {bl2_first}..{bl2_last}, non-zero)")
    print(f"  FIP        : OK (magic=0x{fip_magic:08x})")
    print(f"  ubootenv   : OK (redundant CRC32 @ 0x{ENV_OFF_0:x}/0x{ENV_OFF_1:x}, bootargs={env0['bootargs']!r})")
    print(f"  Slot A     : OK ({len(slot_a_ref)} B, sha256={a_sha}..., LBA {LBA_PRODUCTION})")
    print(f"  Slot B     : OK ({len(slot_b_ref)} B, sha256={b_sha}..., LBA {LBA_RECOVERY})")


def main() -> int:
    ap = argparse.ArgumentParser(description="Build & verify BPI-R4 A/B Silo EL2 microSD image")
    ap.add_argument("--node-id", type=int, default=2, help="Silo BPI-R4 node ID (1..32, default 2)")
    ap.add_argument("--ipaddr", default=None, help="U-Boot/node IPv4 (default derived from --node-id)")
    ap.add_argument("--serverip", default="192.168.2.101", help="U-Boot TFTP server IP")
    ap.add_argument("--bootfile", default=None, help="U-Boot TFTP override filename")
    ap.add_argument("--slot-a", default=ITB_PATH, help="FIT image for Slot A (production)")
    ap.add_argument("--slot-b", default=None, help="FIT image for Slot B (recovery; defaults to --slot-a)")
    ap.add_argument("--out", default=OUT_IMG_DEFAULT, help="Output microSD image path")
    ap.add_argument("--verify-only", action="store_true", help="Only verify existing output image")
    args = ap.parse_args()

    if not (1 <= args.node_id <= 32):
        raise SystemExit(f"Invalid --node-id {args.node_id} (expected 1..32)")

    ipaddr = args.ipaddr or default_ip_for_node(args.node_id)
    bootfile = args.bootfile or ("silo-bpi-r4.itb" if args.node_id == 1 else f"silo-bpi-r4-{args.node_id}.itb")
    slot_a_path = args.slot_a
    slot_b_path = args.slot_b or slot_a_path

    if args.verify_only:
        verify_sd_image(args.out, args.node_id, ipaddr, slot_a_path, slot_b_path)
        return 0

    for p in (SD_REF, slot_a_path, slot_b_path):
        if not os.path.isfile(p):
            raise SystemExit(f"Missing required input: {p}")

    img = bytearray(open(SD_REF, "rb").read())
    parts = parse_gpt(img)

    slot_a_data = open(slot_a_path, "rb").read()
    slot_b_data = open(slot_b_path, "rb").read()

    if len(slot_a_data) > MAX_SLOT_BYTES:
        raise SystemExit(f"Slot A ({len(slot_a_data)} B) exceeds 8 MiB direct mmc read window")
    if len(slot_b_data) > MAX_SLOT_BYTES:
        raise SystemExit(f"Slot B ({len(slot_b_data)} B) exceeds 8 MiB direct mmc read window")

    for name, data in (("recovery", slot_b_data), ("production", slot_a_data)):
        first, last = parts[name]
        cap = (last - first + 1) * 512
        if len(data) > cap:
            raise SystemExit(f"{name} payload ({len(data)} B) exceeds partition capacity ({cap} B)")

    need_len = LBA_PRODUCTION * 512 + ((len(slot_a_data) + 65535) // 65536) * 65536
    if len(img) < need_len:
        img.extend(b"\x00" * (need_len - len(img)))

    env_vars = make_sd_env_vars(args.node_id, ipaddr, args.serverip, bootfile)
    env0 = build_redund_env(env_vars, 1)
    env1 = build_redund_env(env_vars, 0)

    img[ENV_OFF_0 : ENV_OFF_0 + ENV_SIZE] = env0
    img[ENV_OFF_1 : ENV_OFF_1 + ENV_SIZE] = env1
    img[LBA_RECOVERY * 512 : LBA_RECOVERY * 512 + len(slot_b_data)] = slot_b_data
    img[LBA_PRODUCTION * 512 : LBA_PRODUCTION * 512 + len(slot_a_data)] = slot_a_data

    with open(args.out, "wb") as f:
        f.write(img)

    print(
        f"Built {args.out} ({len(img) / (1024 * 1024):.1f} MiB, node={args.node_id}, ip={ipaddr}, "
        f"SlotA={len(slot_a_data)} B, SlotB={len(slot_b_data)} B, TFTP=2s override)"
    )
    verify_sd_image(args.out, args.node_id, ipaddr, slot_a_path, slot_b_path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
