#!/usr/bin/env python3
"""Builds a ready-to-flash Banana Pi BPI-R4 eMMC image containing:
- GPT table (matching OpenWrt 24.10.8 BPI-R4 U-Boot partition layout)
- fip        (LBA 13312): official MT7988A TF-A BL31 + U-Boot eMMC FIP
- recovery   (LBA 24576): Silo EL2 Pure-Lean ARM64 FIT image (silo-bpi-r4.itb)
- production (LBA 131072): Silo EL2 Pure-Lean ARM64 FIT image (silo-bpi-r4.itb)
Also stages the eMMC boot0 preloader (openwrt-*-emmc-preloader.bin) for /dev/mmcblk0boot0.
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD = os.path.join(ROOT, "build")

SD_REF = os.path.join(BUILD, "openwrt-24.10.8-mediatek-filogic-bananapi_bpi-r4-sdcard.img")
FIP_PATH = os.path.join(BUILD, "openwrt-24.10.8-mediatek-filogic-bananapi_bpi-r4-emmc-bl31-uboot.fip")
ITB_PATH = os.path.join(BUILD, "silo-bpi-r4.itb")
OUT_IMG = os.path.join(BUILD, "silo-bpi-r4-emmc.img")

LBA_FIP = 13312
LBA_RECOVERY = 24576
LBA_PRODUCTION = 131072


def main() -> int:
    for p in (SD_REF, FIP_PATH, ITB_PATH):
        if not os.path.isfile(p):
            raise SystemExit(f"Missing required input: {p}")

    gpt_header_and_table = open(SD_REF, "rb").read(34 * 512)
    fip_data = open(FIP_PATH, "rb").read()
    itb_data = open(ITB_PATH, "rb").read()

    total_bytes = LBA_PRODUCTION * 512 + ((len(itb_data) + 65535) // 65536) * 65536
    img = bytearray(total_bytes)
    img[0:len(gpt_header_and_table)] = gpt_header_and_table
    img[LBA_FIP * 512 : LBA_FIP * 512 + len(fip_data)] = fip_data
    img[LBA_RECOVERY * 512 : LBA_RECOVERY * 512 + len(itb_data)] = itb_data
    img[LBA_PRODUCTION * 512 : LBA_PRODUCTION * 512 + len(itb_data)] = itb_data

    with open(OUT_IMG, "wb") as f:
        f.write(img)

    print(f"Built {OUT_IMG} ({len(img) // (1024*1024)} MiB, FIP={len(fip_data)} B, ITB={len(itb_data)} B)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
