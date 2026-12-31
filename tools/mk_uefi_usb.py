#!/usr/bin/env python3
"""Pure-Python GPT + spec-compliant FAT32 UEFI bootable image builder.

Modes:
  mk_uefi_usb.py <input.efi> <output.img>                  # 40 MiB live USB image
  mk_uefi_usb.py --install-flag <input.efi> <output.img>   # 40 MiB dual-boot installer USB
  mk_uefi_usb.py --mock-pfsense <output.img>               # 64 MiB mock internal pfSense ESP

Usage: mk_uefi_usb.py [--install-flag | --mock-pfsense] [<input.efi>] <output.img>
"""
import argparse
import os
import struct
import sys
import uuid
import zlib

SECTOR = 512
ESP_FIRST_LBA = 2048
RESERVED_SECTORS = 32
NUM_FATS = 2
SECTORS_PER_CLUSTER = 1

ESP_TYPE_GUID = uuid.UUID("C12A7328-F81F-11D2-BA4B-00A0C93EC93B").bytes_le
PFSENSE_SENTINEL = b"MZ" + b"\x00" * 62 + b"SILO_MOCK_PFSENSE_FREEBSD_LOADER_UNTOUCHED_V1\r\n"
DEF_SENTINEL = b"MZ" + b"\x00" * 62 + b"SILO_MOCK_INTERNAL_BOOTX64_UNTOUCHED_V1\r\n"


def fat32_entry(name11: bytes, attr: int, cluster: int, size: int) -> bytes:
    assert len(name11) == 11
    return struct.pack(
        "<11sBBBHHHHHHHI",
        name11,
        attr,
        0,                  # NTRes
        0,                  # CrtTimeTenth
        0,                  # CrtTime
        0x599C,             # CrtDate
        0x599C,             # LstAccDate
        (cluster >> 16) & 0xFFFF,
        0,                  # WrtTime
        0x599C,             # WrtDate
        cluster & 0xFFFF,
        size,
    )


def build_gpt_header(current_lba: int, backup_lba: int, part_entry_lba: int,
                     total_sectors: int, disk_guid: bytes, entries_crc: int) -> bytes:
    hdr = struct.pack(
        "<8sIIIIQQQQ16sQIII",
        b"EFI PART",
        0x00010000,          # Revision 1.0
        92,                  # HeaderSize
        0,                   # HeaderCRC32 placeholder
        0,                   # Reserved
        current_lba,
        backup_lba,
        34,                  # FirstUsableLBA
        total_sectors - 34,  # LastUsableLBA
        disk_guid,
        part_entry_lba,
        128,                 # NumberOfPartitionEntries
        128,                 # SizeOfPartitionEntry
        entries_crc,
    )
    crc = zlib.crc32(hdr) & 0xFFFFFFFF
    return hdr[:16] + struct.pack("<I", crc) + hdr[20:]


def build_gpt_fat32(out_path: str, total_mib: int, label: bytes,
                    disk_guid_str: str, files: dict[str, bytes]) -> None:
    """Builds a GPT + FAT32 disk image with strict >= 65,525 clusters.

    `files` maps paths relative to root (uppercase 8.3 components separated by `/`,
    e.g. "EFI/BOOT/BOOTX64.EFI" or "SILO_INSTALL.FLAG") to raw bytes.
    """
    total_sectors = (total_mib * 1024 * 1024) // SECTOR
    esp_last_lba = total_sectors - 2049
    esp_sectors = esp_last_lba - ESP_FIRST_LBA + 1
    fat_sectors = ((esp_sectors // 128) + 31) & ~31
    data_start_sector = RESERVED_SECTORS + NUM_FATS * fat_sectors
    data_clusters = (esp_sectors - data_start_sector) // SECTORS_PER_CLUSTER
    assert data_clusters >= 65525, f"FAT32 requires >= 65525 clusters, got {data_clusters}"

    img = bytearray(total_sectors * SECTOR)

    # 1. Protective MBR (LBA 0)
    img[446:462] = struct.pack(
        "<B3sB3sII", 0x00, b"\x00\x02\x00", 0xEE, b"\xFF\xFF\xFF", 1, total_sectors - 1
    )
    img[510:512] = b"\x55\xAA"

    # 2. Primary & Backup GPT
    disk_guid = uuid.UUID(disk_guid_str).bytes_le
    part_guid = uuid.UUID(disk_guid_str[:-1] + ("2" if disk_guid_str[-1] != "2" else "3")).bytes_le
    entries = bytearray(128 * 128)
    part_name = "EFI System Partition".encode("utf-16le").ljust(72, b"\x00")
    entries[0:128] = struct.pack(
        "<16s16sQQQ72s", ESP_TYPE_GUID, part_guid, ESP_FIRST_LBA, esp_last_lba, 0, part_name
    )
    entries_crc = zlib.crc32(entries) & 0xFFFFFFFF

    img[1 * SECTOR : 1 * SECTOR + 92] = build_gpt_header(
        1, total_sectors - 1, 2, total_sectors, disk_guid, entries_crc
    )
    img[2 * SECTOR : 2 * SECTOR + len(entries)] = entries

    bak_entries_lba = total_sectors - 33
    img[bak_entries_lba * SECTOR : bak_entries_lba * SECTOR + len(entries)] = entries
    img[(total_sectors - 1) * SECTOR : (total_sectors - 1) * SECTOR + 92] = build_gpt_header(
        total_sectors - 1, 1, bak_entries_lba, total_sectors, disk_guid, entries_crc
    )

    # 3. FAT32 BPB + FSInfo
    p_off = ESP_FIRST_LBA * SECTOR
    bpb = bytearray(SECTOR)
    bpb[0:3] = b"\xEB\x58\x90"
    bpb[3:11] = b"SILO6100"
    struct.pack_into(
        "<HBHBHHBHHHII", bpb, 11,
        SECTOR, SECTORS_PER_CLUSTER, RESERVED_SECTORS, NUM_FATS,
        0, 0, 0xF8, 0, 63, 255, ESP_FIRST_LBA, esp_sectors,
    )
    struct.pack_into(
        "<IHHIHH12sBBBI11s8s", bpb, 36,
        fat_sectors, 0, 0, 2, 1, 6, b"\x00" * 12,
        0x80, 0, 0x29, 0x61005112, label.ljust(11)[:11], b"FAT32   ",
    )
    bpb[510:512] = b"\x55\xAA"
    img[p_off : p_off + SECTOR] = bpb
    img[p_off + 6 * SECTOR : p_off + 7 * SECTOR] = bpb

    # Build directory tree & allocate clusters sequentially
    fat = bytearray(fat_sectors * SECTOR)
    def set_fat(cl: int, val: int) -> None:
        struct.pack_into("<I", fat, cl * 4, val & 0x0FFFFFFF)
    set_fat(0, 0x0FFFFFF8)
    set_fat(1, 0x0FFFFFFF)

    next_cl = 2
    def alloc_chain(n: int) -> int:
        nonlocal next_cl
        start = next_cl
        for i in range(n):
            c = next_cl + i
            set_fat(c, (c + 1) if i + 1 < n else 0x0FFFFFFF)
        next_cl += n
        return start

    def to_name83(comp: str) -> bytes:
        if "." in comp:
            stem, ext = comp.split(".", 1)
        else:
            stem, ext = comp, ""
        return (stem.upper().ljust(8)[:8] + ext.upper().ljust(3)[:3]).encode("ascii")

    def cluster_off(cl: int) -> int:
        return p_off + (data_start_sector + (cl - 2) * SECTORS_PER_CLUSTER) * SECTOR

    dir_clusters: dict[str, int] = {"": alloc_chain(1)}
    dir_entries: dict[str, bytearray] = {
        "": bytearray(fat32_entry(label.ljust(11)[:11], 0x08, 0, 0))
    }

    def ensure_dir(path: str) -> int:
        if path in dir_clusters:
            return dir_clusters[path]
        parts = path.split("/")
        parent = "/".join(parts[:-1])
        ensure_dir(parent)
        cl = alloc_chain(1)
        dir_clusters[path] = cl
        parent_cl = 0 if parent == "" else dir_clusters[parent]
        dir_entries[path] = bytearray(
            fat32_entry(b".          ", 0x10, cl, 0) +
            fat32_entry(b"..         ", 0x10, parent_cl, 0)
        )
        dir_entries[parent] += fat32_entry(to_name83(parts[-1]), 0x10, cl, 0)
        return cl

    for rel, content in files.items():
        parts = rel.split("/")
        parent = "/".join(parts[:-1])
        ensure_dir(parent)
        ncl = max(1, (len(content) + SECTOR - 1) // SECTOR)
        cl = alloc_chain(ncl)
        img[cluster_off(cl) : cluster_off(cl) + len(content)] = content
        dir_entries[parent] += fat32_entry(to_name83(parts[-1]), 0x20, cl, len(content))

    for dpath, dbytes in dir_entries.items():
        assert len(dbytes) <= SECTOR, f"directory {dpath} exceeded 1 sector"
        cl = dir_clusters[dpath]
        img[cluster_off(cl) : cluster_off(cl) + len(dbytes)] = dbytes

    # FSInfo (sector 1)
    used_clusters = next_cl - 2
    fsinfo = bytearray(SECTOR)
    struct.pack_into("<I", fsinfo, 0, 0x41615252)
    struct.pack_into("<I", fsinfo, 484, 0x61417272)
    struct.pack_into("<I", fsinfo, 488, data_clusters - used_clusters)
    struct.pack_into("<I", fsinfo, 492, next_cl)
    struct.pack_into("<I", fsinfo, 508, 0xAA550000)
    img[p_off + 1 * SECTOR : p_off + 2 * SECTOR] = fsinfo

    fat1_off = p_off + RESERVED_SECTORS * SECTOR
    fat2_off = fat1_off + fat_sectors * SECTOR
    img[fat1_off : fat1_off + len(fat)] = fat
    img[fat2_off : fat2_off + len(fat)] = fat

    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "wb") as f:
        f.write(img)

    print(
        f"mk_uefi_usb: wrote {out_path} ({len(img)} B, GPT+FAT32 clusters={data_clusters}, "
        f"files={len(files)})"
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--install-flag", action="store_true", help="Include \\SILO_INSTALL.FLAG for dual-boot install")
    ap.add_argument("--mock-pfsense", action="store_true", help="Generate 64 MiB mock internal pfSense ESP image")
    ap.add_argument("paths", nargs="+")
    args = ap.parse_args()

    if args.mock_pfsense:
        if len(args.paths) != 1:
            ap.error("--mock-pfsense expects <output.img>")
        build_gpt_fat32(
            args.paths[0],
            total_mib=64,
            label=b"EFI        ",
            disk_guid_str="51106100-5110-4E61-8086-000000000011",
            files={
                "EFI/FREEBSD/LOADER.EFI": PFSENSE_SENTINEL,
                "EFI/BOOT/BOOTX64.EFI": DEF_SENTINEL,
            },
        )
        return

    if len(args.paths) != 2:
        ap.error("expects <input.efi> <output.img>")
    efi_data = open(args.paths[0], "rb").read()
    files = {
        "EFI/BOOT/BOOTX64.EFI": efi_data,
        "STARTUP.NSH": b"\\EFI\\BOOT\\BOOTX64.EFI\r\n",
    }
    if args.install_flag:
        files["SILO_INS.FLG"] = b"SILO_INSTALL=1\r\n"
    build_gpt_fat32(
        args.paths[1],
        total_mib=40,
        label=b"SILO6100   ",
        disk_guid_str="51106100-5110-4E61-8086-000000000001",
        files=files,
    )


if __name__ == "__main__":
    main()
