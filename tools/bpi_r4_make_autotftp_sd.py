#!/usr/bin/env python3
"""Builds an OpenWrt 24.10.8 BPI-R4 microSD image with auto-TFTP U-Boot env at 0x400000/0x440000.

On every boot:
  - If the Mac TFTP server (192.168.2.101:69) is running, U-Boot downloads `silo-bpi-r4.itb`
    straight into RAM over Ethernet and executes `bootm $loadaddr#$bootconf#$bootconf_sd`.
  - If the Mac TFTP server is stopped, U-Boot automatically falls back to OpenWrt 24.10.8.
"""
import os
import struct
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILD = os.path.join(ROOT, "build")

SD_IN = os.path.join(BUILD, "openwrt-24.10.8-mediatek-filogic-bananapi_bpi-r4-sdcard.img")
SD_OUT = os.path.join(BUILD, "openwrt-24.10.8-autotftp-sdcard.img")

ENV_OFF_0 = 0x400000  # LBA 8192
ENV_OFF_1 = 0x440000  # LBA 8192 + 512
ENV_SIZE = 0x40000    # 256 KiB

# Base variables needed by OpenWrt's MT7988A SD U-Boot + our auto-TFTP bootcmd
ENV_VARS = [
    "ipaddr=192.168.2.214",
    "serverip=192.168.2.101",
    "netmask=255.255.254.0",
    "bootfile=silo-bpi-r4.itb",
    "loadaddr=0x50000000",
    "bootconf=config-mt7988a-bananapi-bpi-r4",
    "bootconf_sd=mt7988a-bananapi-bpi-r4-sd",
    "bootconf_extra=",
    "part_default=production",
    "part_recovery=recovery",
    "bootled_pwr=green:status",
    "bootled_rec=blue:status",
    "netretry=no",
    "bootdelay=2",
    "mmc_read_vol=mmc read $loadaddr $part_addr 0x100 && imszb $loadaddr image_size && test 0x$image_size -le 0x$part_size && mmc read $loadaddr 0x$part_addr 0x$image_size && setexpr filesize $image_size * 0x200",
    "sdmmc_read_production=part start mmc 0 $part_default part_addr && part size mmc 0 $part_default part_size && run mmc_read_vol",
    "sdmmc_read_recovery=part start mmc 0 $part_recovery part_addr && part size mmc 0 $part_recovery part_size && run mmc_read_vol",
    "boot_production=led $bootled_pwr on ; run sdmmc_read_production && bootm $loadaddr#$bootconf#$bootconf_sd#$bootconf_extra ; led $bootled_pwr off",
    "boot_recovery=led $bootled_rec on ; run sdmmc_read_recovery && bootm $loadaddr#$bootconf#$bootconf_sd#$bootconf_extra ; led $bootled_rec off",
    "boot_sdmmc=run boot_production ; run boot_recovery",
    "boot_silo_tftp=led $bootled_rec on ; if tftpboot $loadaddr $bootfile ; then bootm $loadaddr#$bootconf#$bootconf_sd ; fi ; led $bootled_rec off",
    "bootcmd=run boot_silo_tftp ; if pstore check ; then run boot_recovery ; else run boot_sdmmc ; fi",
]


def build_redund_env(vars_list: list[str], flags: int) -> bytes:
    payload = ("\x00".join(vars_list) + "\x00\x00").encode("ascii")
    data_len = ENV_SIZE - 5
    if len(payload) > data_len:
        raise ValueError("U-Boot env too large")
    data = payload + b"\x00" * (data_len - len(payload))
    crc = zlib.crc32(data) & 0xFFFFFFFF
    return struct.pack("<IB", crc, flags) + data


def main() -> int:
    raw = bytearray(open(SD_IN, "rb").read())
    env0 = build_redund_env(ENV_VARS, 1)
    env1 = build_redund_env(ENV_VARS, 0)
    raw[ENV_OFF_0 : ENV_OFF_0 + ENV_SIZE] = env0
    raw[ENV_OFF_1 : ENV_OFF_1 + ENV_SIZE] = env1
    open(SD_OUT, "wb").write(raw)
    print(f"Built {SD_OUT} ({len(raw) // (1024*1024)} MiB, redundant ubootenv @ 0x400000/0x440000)")
    print("  ipaddr=192.168.2.214  serverip=192.168.2.101  bootfile=silo-bpi-r4.itb")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
