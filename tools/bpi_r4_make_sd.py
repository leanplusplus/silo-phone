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
LBA_WIFI_BUNDLE = 196608  # SILOFW01 autonomous MT7996 firmware + AP config bundle (96 MiB)
WIFI_BUNDLE_MAX_BLOCKS = 16384

DEFAULT_FW_DIR = os.path.expanduser("~/.cache/silo/mt7996-fw")
FW_BLOB_FILES: list[tuple[int, str, bool]] = [
    (0, "mt7996_rom_patch_233.bin", True),
    (1, "mt7996_wm_233.bin", True),
    (2, "mt7996_wa_233.bin", True),
    (3, "mt7996_dsp.bin", False),
    (4, "mt7996_eeprom_233_2i5i6i.bin", False),
]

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


def build_wifi_bundle(
    psk: str,
    fw_dir: str = DEFAULT_FW_DIR,
    bw6g: int = 160,
    ch2g: int = 0,
    ch5g: int = 0,
    bw5g: int = 0,
    ch6g: int = 0,
) -> bytes:
    psk_b = psk.encode("ascii")
    if not (8 <= len(psk_b) <= 63) or b" " in psk_b:
        raise ValueError("PSK must be 8..63 printable ASCII bytes without spaces")
    eff_bw6 = 320 if bw6g >= 320 else 160
    hdr = bytearray()
    hdr += b"SILOFW01"
    hdr += struct.pack("<IIHBBHBB", 1, 3, eff_bw6, ch2g & 0xFF, ch5g & 0xFF, bw5g & 0xFFFF, ch6g & 0xFF, len(psk_b))
    hdr += psk_b + b"\x00" * (64 - len(psk_b))

    blobs_payload = bytearray()
    cur_off = 1
    for _bid, fname, required in FW_BLOB_FILES:
        fpath = os.path.join(fw_dir, fname)
        if not os.path.isfile(fpath):
            if required:
                raise FileNotFoundError(f"Missing required MT7996 firmware blob: {fpath}")
            hdr += struct.pack("<II", 0, 0) + b"\x00" * 32
            continue
        data = open(fpath, "rb").read()
        sha = hashlib.sha256(data).digest()
        n_blks = (len(data) + 511) // 512
        if cur_off + n_blks > WIFI_BUNDLE_MAX_BLOCKS:
            raise ValueError("MT7996 firmware bundle exceeds 8 MiB SILOFW01 window")
        hdr += struct.pack("<II", cur_off, len(data)) + sha
        padded = data + b"\x00" * (n_blks * 512 - len(data))
        blobs_payload += padded
        cur_off += n_blks

    assert len(hdr) == 288, f"Bad SILOFW01 body len {len(hdr)}"
    hdr += hashlib.sha256(bytes(hdr)).digest()
    hdr += b"\x00" * (512 - len(hdr))
    return bytes(hdr) + bytes(blobs_payload)


def verify_sd_image(
    img_path: str,
    node_id: int,
    ipaddr: str,
    slot_a_path: str,
    slot_b_path: str,
    expect_wifi_bundle: bool = False,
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
    wb_off = LBA_WIFI_BUNDLE * 512
    has_wb = len(raw) >= wb_off + 512 and raw[wb_off : wb_off + 8] == b"SILOFW01"
    if expect_wifi_bundle and not has_wb:
        raise SystemExit(f"VERIFY FAIL: missing SILOFW01 bundle at LBA {LBA_WIFI_BUNDLE}")
    if has_wb:
        wb_hdr = raw[wb_off : wb_off + 512]
        ver, flags, bw6g_v, ch2_v, ch5_v, bw5_v, ch6_v, psk_len = struct.unpack_from("<IIHBBHBB", wb_hdr, 8)
        assert ver == 1 and (flags & 3) == 3, f"Bad SILOFW01 ver/flags: {ver}/{flags}"
        assert 8 <= psk_len <= 63, f"Bad SILOFW01 psk_len: {psk_len}"
        assert hashlib.sha256(wb_hdr[:288]).digest() == wb_hdr[288:320], "SILOFW01 header SHA-256 mismatch"
        blob_cnt = 0
        blob_bytes = 0
        for k in range(5):
            lba_rel, blen = struct.unpack_from("<II", wb_hdr, 88 + k * 40)
            exp_sha = wb_hdr[88 + k * 40 + 8 : 88 + k * 40 + 40]
            if blen > 0:
                bstart = (LBA_WIFI_BUNDLE + lba_rel) * 512
                bdata = raw[bstart : bstart + blen]
                assert len(bdata) == blen and hashlib.sha256(bdata).digest() == exp_sha, f"SILOFW01 blob {k} SHA-256 mismatch"
                blob_cnt += 1
                blob_bytes += blen
        assert blob_cnt >= 3, f"SILOFW01 expected >=3 blobs, found {blob_cnt}"
        print(f"  SILOFW01   : OK ({blob_cnt} blobs, {blob_bytes} B @ LBA {LBA_WIFI_BUNDLE}, bw6g={bw6g_v} MHz, autostart=ON)")


def main() -> int:
    ap = argparse.ArgumentParser(description="Build & verify BPI-R4 A/B Silo EL2 microSD image")
    ap.add_argument("--node-id", type=int, default=2, help="Silo BPI-R4 node ID (1..32, default 2)")
    ap.add_argument("--ipaddr", default=None, help="U-Boot/node IPv4 (default derived from --node-id)")
    ap.add_argument("--serverip", default="192.168.2.101", help="U-Boot TFTP server IP")
    ap.add_argument("--bootfile", default=None, help="U-Boot TFTP override filename")
    ap.add_argument("--slot-a", default=ITB_PATH, help="FIT image for Slot A (production)")
    ap.add_argument("--slot-b", default=None, help="FIT image for Slot B (recovery; defaults to --slot-a)")
    ap.add_argument("--psk", default=None, help="Autonomous Wi-Fi passphrase to embed in SILOFW01 bundle")
    ap.add_argument("--psk-file", default=None, help="Path to passphrase file (e.g. ~/.silo/bpi_ap_psk) for SILOFW01 bundle")
    ap.add_argument("--fw-dir", default=DEFAULT_FW_DIR, help="Directory containing MT7996 firmware blobs")
    ap.add_argument("--bw6g", type=int, default=160, help="6 GHz channel width MHz for SILOFW01 autostart (160 or 320)")
    ap.add_argument("--ch2g", type=int, default=0, help="Optional 2.4 GHz channel override (0=auto per node)")
    ap.add_argument("--ch5g", type=int, default=0, help="Optional 5 GHz channel override (0=auto per node)")
    ap.add_argument("--bw5g", type=int, default=0, help="Optional 5 GHz bandwidth MHz override (0=auto per node)")
    ap.add_argument("--ch6g", type=int, default=0, help="Optional 6 GHz channel override (0=auto per node)")
    ap.add_argument("--out", default=OUT_IMG_DEFAULT, help="Output microSD image path")
    ap.add_argument("--verify-only", action="store_true", help="Only verify existing output image")
    args = ap.parse_args()

    if not (1 <= args.node_id <= 32):
        raise SystemExit(f"Invalid --node-id {args.node_id} (expected 1..32)")

    psk_val: str | None = args.psk
    if psk_val is None and args.psk_file:
        psk_path = os.path.expanduser(args.psk_file)
        if not os.path.isfile(psk_path):
            raise SystemExit(f"Missing --psk-file: {psk_path}")
        psk_val = open(psk_path, "r", encoding="utf-8").read().strip()

    ipaddr = args.ipaddr or default_ip_for_node(args.node_id)
    bootfile = args.bootfile or ("silo-bpi-r4.itb" if args.node_id == 1 else f"silo-bpi-r4-{args.node_id}.itb")
    slot_a_path = args.slot_a
    slot_b_path = args.slot_b or slot_a_path

    if args.verify_only:
        verify_sd_image(args.out, args.node_id, ipaddr, slot_a_path, slot_b_path, expect_wifi_bundle=bool(psk_val))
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

    wifi_bundle = b""
    if psk_val:
        wifi_bundle = build_wifi_bundle(
            psk=psk_val,
            fw_dir=os.path.expanduser(args.fw_dir),
            bw6g=args.bw6g,
            ch2g=args.ch2g,
            ch5g=args.ch5g,
            bw5g=args.bw5g,
            ch6g=args.ch6g,
        )

    need_len = LBA_PRODUCTION * 512 + ((len(slot_a_data) + 65535) // 65536) * 65536
    if wifi_bundle:
        wb_end = LBA_WIFI_BUNDLE * 512 + ((len(wifi_bundle) + 65535) // 65536) * 65536
        if wb_end > need_len:
            need_len = wb_end
    if len(img) < need_len:
        img.extend(b"\x00" * (need_len - len(img)))

    env_vars = make_sd_env_vars(args.node_id, ipaddr, args.serverip, bootfile)
    env0 = build_redund_env(env_vars, 1)
    env1 = build_redund_env(env_vars, 0)

    img[ENV_OFF_0 : ENV_OFF_0 + ENV_SIZE] = env0
    img[ENV_OFF_1 : ENV_OFF_1 + ENV_SIZE] = env1
    img[LBA_RECOVERY * 512 : LBA_RECOVERY * 512 + len(slot_b_data)] = slot_b_data
    img[LBA_PRODUCTION * 512 : LBA_PRODUCTION * 512 + len(slot_a_data)] = slot_a_data
    if wifi_bundle:
        img[LBA_WIFI_BUNDLE * 512 : LBA_WIFI_BUNDLE * 512 + len(wifi_bundle)] = wifi_bundle

    with open(args.out, "wb") as f:
        f.write(img)

    print(
        f"Built {args.out} ({len(img) / (1024 * 1024):.1f} MiB, node={args.node_id}, ip={ipaddr}, "
        f"SlotA={len(slot_a_data)} B, SlotB={len(slot_b_data)} B, SILOFW01={len(wifi_bundle)} B, TFTP=2s override)"
    )
    verify_sd_image(args.out, args.node_id, ipaddr, slot_a_path, slot_b_path, expect_wifi_bundle=bool(wifi_bundle))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
