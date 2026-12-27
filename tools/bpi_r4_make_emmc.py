#!/usr/bin/env python3
"""Builds and verifies a ready-to-flash Banana Pi BPI-R4 A/B eMMC image containing:
- GPT table  (LBA 0..33): matching OpenWrt 24.10.8 BPI-R4 eMMC/SD partition layout
- ubootenv   (LBA 8192 / 0x400000 & 0x440000): redundant U-Boot env with 2-second TFTP
             override (`silo-bpi-r4.itb`) before booting Slot A (`production`) with
             automatic fallback to Slot B (`recovery`)
- fip        (LBA 13312): official MT7988A TF-A BL31 + U-Boot eMMC FIP
- recovery   (LBA 24576): Slot B — Silo EL2 Pure-Lean ARM64 FIT image (`silo-bpi-r4.itb`)
- production (LBA 131072): Slot A — Silo EL2 Pure-Lean ARM64 FIT image (`silo-bpi-r4.itb`)

Also verifies the companion eMMC boot0 preloader (`openwrt-*-emmc-preloader.bin`) for
`/dev/mmcblk0boot0`. Does NOT flash any block device.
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
PRELOADER_PATH = os.path.join(BUILD, "openwrt-24.10.8-mediatek-filogic-bananapi_bpi-r4-emmc-preloader.bin")
FIP_PATH = os.path.join(BUILD, "openwrt-24.10.8-mediatek-filogic-bananapi_bpi-r4-emmc-bl31-uboot.fip")
ITB_PATH = os.path.join(BUILD, "silo-bpi-r4.itb")
OUT_IMG = os.path.join(BUILD, "silo-bpi-r4-emmc.img")

LBA_UBOOTENV = 8192
LBA_FIP = 13312
LBA_RECOVERY = 24576      # Slot B (32 MiB)
LBA_PRODUCTION = 131072   # Slot A (448 MiB)

ENV_OFF_0 = LBA_UBOOTENV * 512           # 0x400000
ENV_OFF_1 = ENV_OFF_0 + 0x40000          # 0x440000
ENV_SIZE = 0x40000                       # 256 KiB per redundant copy

FIP_TOC_MAGIC = 0xAA640001
FDT_MAGIC = 0xD00DFEED


def make_emmc_env_vars(ipaddr: str, serverip: str, bootfile: str) -> list[str]:
    """Redundant U-Boot env: 2s TFTP escape hatch + 3-strike A/B automatic rollback."""
    return [
        f"ipaddr={ipaddr}",
        f"serverip={serverip}",
        "netmask=255.255.254.0",
        f"bootfile={bootfile}",
        "loadaddr=0x50000000",
        "bootconf=config-mt7988a-bananapi-bpi-r4",
        "bootconf_base=config-mt7988a-bananapi-bpi-r4",
        "bootconf_emmc=mt7988a-bananapi-bpi-r4-emmc",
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
        "mmc_read_vol=mmc read $loadaddr $part_addr 0x100 && imszb $loadaddr image_size && test 0x$image_size -le 0x$part_size && mmc read $loadaddr 0x$part_addr 0x$image_size && setexpr filesize $image_size * 0x200",
        "emmc_read_production=part start mmc 0 $part_default part_addr && part size mmc 0 $part_default part_size && run mmc_read_vol",
        "emmc_read_recovery=part start mmc 0 $part_recovery part_addr && part size mmc 0 $part_recovery part_size && run mmc_read_vol",
        "boot_production=led $bootled_pwr on ; mmc dev 0 && mmc read $loadaddr 0x20000 0x4000 && bootm $loadaddr#$bootconf ; led $bootled_pwr off",
        "boot_recovery=led $bootled_rec on ; mmc dev 0 && mmc read $loadaddr 0x6000 0x4000 && bootm $loadaddr#$bootconf ; led $bootled_rec off",
        "boot_slot_A=run boot_production",
        "boot_slot_B=run boot_recovery",
        "boot_silo_slot=if test \"$silo_target_slot\" = \"B\" ; then run boot_slot_B ; else run boot_slot_A ; fi",
        "boot_emmc=run boot_production ; run boot_recovery",
        "boot_silo_ab=if test \"$silo_upgrade_pending\" = \"1\" ; then if itest $silo_bootcount -lt $bootlimit ; then setexpr silo_bootcount $silo_bootcount + 1 ; saveenv ; setenv silo_target_slot $silo_pending_slot ; run boot_silo_slot ; else setenv silo_upgrade_pending 0 ; setenv silo_bootcount 0 ; setenv silo_rollback_reason bootlimit ; saveenv ; setenv silo_target_slot $silo_active_slot ; run boot_silo_slot ; fi ; else setenv silo_target_slot $silo_active_slot ; run boot_silo_slot ; fi ; run boot_emmc",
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


def verify_emmc_image(
    img_path: str,
    fip_path: str = FIP_PATH,
    slot_a_path: str = ITB_PATH,
    slot_b_path: str = ITB_PATH,
    preloader_path: str = PRELOADER_PATH,
) -> None:
    raw = open(img_path, "rb").read()
    parts = parse_gpt(raw)
    for name, exp_lba in (
        ("ubootenv", LBA_UBOOTENV),
        ("fip", LBA_FIP),
        ("recovery", LBA_RECOVERY),
        ("production", LBA_PRODUCTION),
    ):
        if name not in parts:
            raise SystemExit(f"VERIFY FAIL: missing GPT partition {name!r}")
        if parts[name][0] != exp_lba:
            raise SystemExit(f"VERIFY FAIL: partition {name!r} at LBA {parts[name][0]} != {exp_lba}")

    # Verify redundant U-Boot environments
    f0, env0 = parse_redund_env(raw[ENV_OFF_0 : ENV_OFF_0 + ENV_SIZE])
    f1, env1 = parse_redund_env(raw[ENV_OFF_1 : ENV_OFF_1 + ENV_SIZE])
    assert f0 == 1 and f1 == 0, f"Unexpected env flags: {f0}, {f1}"
    assert env0 == env1, "Primary and redundant U-Boot env differ"
    assert env0.get("tftptimeout") == "1000" and env0.get("tftptimeoutcountmax") == "2", "Missing 2s TFTP override"
    assert env0.get("bootdelay") == "2", "Missing bootdelay=2"
    assert env0.get("boot_first") == "run bootcmd", "Missing boot_first=run bootcmd"
    assert env0.get("boot_default") == "run bootcmd", "Missing boot_default=run bootcmd"
    assert env0.get("bootmenu_delay") == "0", "Missing bootmenu_delay=0"
    assert env0.get("bootmenu_0") == "Run default boot command.=run bootcmd", "Missing bootmenu_0"
    assert env0.get("silo_active_slot") == "A", "Bad silo_active_slot"
    assert env0.get("silo_pending_slot") == "B", "Bad silo_pending_slot"
    assert env0.get("silo_upgrade_pending") == "0", "Bad silo_upgrade_pending"
    assert env0.get("silo_bootcount") == "0", "Bad silo_bootcount"
    assert env0.get("bootlimit") == "3", "Bad bootlimit"
    assert env0.get("silo_min_rev") == "1", "Bad silo_min_rev"
    assert "boot_silo_tftp" in env0.get("bootcmd", "") and "boot_silo_ab" in env0.get("bootcmd", ""), "Bad bootcmd"
    assert "silo_bootcount" in env0.get("boot_silo_ab", "") and "saveenv" in env0.get("boot_silo_ab", ""), "Bad boot_silo_ab"
    assert "mmc dev 0 && mmc read $loadaddr 0x20000 0x4000 && bootm $loadaddr#$bootconf ;" in env0.get("boot_production", ""), "Bad boot_production"
    assert "mmc dev 0 && mmc read $loadaddr 0x6000 0x4000 && bootm $loadaddr#$bootconf ;" in env0.get("boot_recovery", ""), "Bad boot_recovery"
    assert "bootm $loadaddr#$bootconf ;" in env0.get("boot_silo_tftp", ""), "Bad boot_silo_tftp bootm"
    assert env0.get("boot_emmc") == "run boot_production ; run boot_recovery", "Bad A/B boot_emmc order"
    assert env0.get("bootconf_emmc") == "mt7988a-bananapi-bpi-r4-emmc", "Bad bootconf_emmc"

    # Verify FIP
    fip_ref = open(fip_path, "rb").read()
    fip_img = raw[LBA_FIP * 512 : LBA_FIP * 512 + len(fip_ref)]
    fip_magic = struct.unpack_from("<I", fip_img, 0)[0]
    assert fip_magic == FIP_TOC_MAGIC, f"Bad FIP magic: {fip_magic:#x}"
    assert fip_img == fip_ref, "FIP payload mismatch"

    # Verify Slot B (recovery) & Slot A (production)
    slot_b_ref = open(slot_b_path, "rb").read()
    slot_a_ref = open(slot_a_path, "rb").read()
    slot_b_img = raw[LBA_RECOVERY * 512 : LBA_RECOVERY * 512 + len(slot_b_ref)]
    slot_a_img = raw[LBA_PRODUCTION * 512 : LBA_PRODUCTION * 512 + len(slot_a_ref)]
    assert len(slot_a_ref) <= 0x4000 * 512, f"Slot A ({len(slot_a_ref)} B) exceeds 8 MiB direct mmc read window"
    assert len(slot_b_ref) <= 0x4000 * 512, f"Slot B ({len(slot_b_ref)} B) exceeds 8 MiB direct mmc read window"
    assert struct.unpack_from(">I", slot_b_img, 0)[0] == FDT_MAGIC, "Slot B bad FDT/FIT magic"
    assert struct.unpack_from(">I", slot_a_img, 0)[0] == FDT_MAGIC, "Slot A bad FDT/FIT magic"
    assert slot_b_img == slot_b_ref, "Slot B payload mismatch"
    assert slot_a_img == slot_a_ref, "Slot A payload mismatch"

    # Verify companion boot0 preloader exists
    if not os.path.isfile(preloader_path):
        raise SystemExit(f"VERIFY FAIL: missing preloader {preloader_path}")
    pre_sha = hashlib.sha256(open(preloader_path, "rb").read()).hexdigest()[:16]
    a_sha = hashlib.sha256(slot_a_ref).hexdigest()[:16]
    b_sha = hashlib.sha256(slot_b_ref).hexdigest()[:16]

    print(f"VERIFY PASS: {img_path} ({len(raw)} B / {len(raw) // (1024 * 1024)} MiB)")
    print(f"  GPT        : OK (ubootenv@{LBA_UBOOTENV}, fip@{LBA_FIP}, recovery@{LBA_RECOVERY}, production@{LBA_PRODUCTION})")
    print(f"  ubootenv   : OK (redundant CRC32 @ 0x{ENV_OFF_0:x}/0x{ENV_OFF_1:x}, 2s TFTP -> 3-strike A/B rollback)")
    print(f"  FIP        : OK ({len(fip_ref)} B, magic=0x{fip_magic:08x})")
    print(f"  Slot A     : OK ({len(slot_a_ref)} B, sha256={a_sha}..., LBA {LBA_PRODUCTION})")
    print(f"  Slot B     : OK ({len(slot_b_ref)} B, sha256={b_sha}..., LBA {LBA_RECOVERY})")
    print(f"  boot0 pre  : OK ({os.path.getsize(preloader_path)} B, sha256={pre_sha}..., {os.path.basename(preloader_path)})")


def main() -> int:
    ap = argparse.ArgumentParser(description="Build & verify BPI-R4 A/B eMMC image with 2s TFTP override")
    ap.add_argument("--slot-a", default=ITB_PATH, help="FIT image for Slot A (production)")
    ap.add_argument("--slot-b", default=None, help="FIT image for Slot B (recovery; defaults to --slot-a)")
    ap.add_argument("--out", default=OUT_IMG, help="Output eMMC image path")
    ap.add_argument("--ipaddr", default="192.168.2.214", help="U-Boot TFTP client IP")
    ap.add_argument("--serverip", default="192.168.2.101", help="U-Boot TFTP server IP")
    ap.add_argument("--bootfile", default="silo-bpi-r4.itb", help="U-Boot TFTP override filename")
    ap.add_argument("--verify-only", action="store_true", help="Only verify existing output image")
    args = ap.parse_args()

    slot_a_path = args.slot_a
    slot_b_path = args.slot_b or slot_a_path

    if args.verify_only:
        verify_emmc_image(args.out, FIP_PATH, slot_a_path, slot_b_path, PRELOADER_PATH)
        return 0

    for p in (SD_REF, PRELOADER_PATH, FIP_PATH, slot_a_path, slot_b_path):
        if not os.path.isfile(p):
            raise SystemExit(f"Missing required input: {p}")

    gpt_header_and_table = open(SD_REF, "rb").read(34 * 512)
    parts = parse_gpt(gpt_header_and_table)

    fip_data = open(FIP_PATH, "rb").read()
    slot_a_data = open(slot_a_path, "rb").read()
    slot_b_data = open(slot_b_path, "rb").read()

    # Check partition size bounds
    def check_fit(name: str, data: bytes) -> None:
        first, last = parts[name]
        cap = (last - first + 1) * 512
        if len(data) > cap:
            raise SystemExit(f"{name} payload ({len(data)} B) exceeds partition capacity ({cap} B)")

    check_fit("fip", fip_data)
    check_fit("recovery", slot_b_data)
    check_fit("production", slot_a_data)

    env_vars = make_emmc_env_vars(args.ipaddr, args.serverip, args.bootfile)
    env0 = build_redund_env(env_vars, 1)
    env1 = build_redund_env(env_vars, 0)

    total_bytes = LBA_PRODUCTION * 512 + ((len(slot_a_data) + 65535) // 65536) * 65536
    img = bytearray(total_bytes)
    img[0 : len(gpt_header_and_table)] = gpt_header_and_table
    img[ENV_OFF_0 : ENV_OFF_0 + ENV_SIZE] = env0
    img[ENV_OFF_1 : ENV_OFF_1 + ENV_SIZE] = env1
    img[LBA_FIP * 512 : LBA_FIP * 512 + len(fip_data)] = fip_data
    img[LBA_RECOVERY * 512 : LBA_RECOVERY * 512 + len(slot_b_data)] = slot_b_data
    img[LBA_PRODUCTION * 512 : LBA_PRODUCTION * 512 + len(slot_a_data)] = slot_a_data

    with open(args.out, "wb") as f:
        f.write(img)

    print(
        f"Built {args.out} ({len(img) // (1024 * 1024)} MiB, FIP={len(fip_data)} B, "
        f"SlotA={len(slot_a_data)} B, SlotB={len(slot_b_data)} B, TFTP=2s override)"
    )
    verify_emmc_image(args.out, FIP_PATH, slot_a_path, slot_b_path, PRELOADER_PATH)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
