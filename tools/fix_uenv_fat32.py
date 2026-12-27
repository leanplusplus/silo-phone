#!/usr/bin/env python3
"""In-place FAT16/FAT32 uEnv.txt restorer (works directly on /dev/rdiskXsY without mounting).

Uses strictly sector-aligned os.pread/os.pwrite so it works on macOS raw disk character
devices (/dev/rdisk14s5) as well as regular disk image files.
"""
from __future__ import annotations

import argparse
import os
import struct
import tempfile

PROVEN_UENV = (
    "# Silo EL2 auto-TFTP bootm (uses proven U-Boot bootm + 4096B FIT silo-bpi-r4.itb)\n"
    "ipaddr=192.168.2.214\n"
    "serverip=192.168.2.101\n"
    "netmask=255.255.254.0\n"
    "netretry=no\n"
    "tftptimeout=1000\n"
    "tftptimeoutcountmax=2\n"
    "newboot=if tftp 0x50000000 silo-bpi-r4.itb ; then bootm 0x50000000#config-mt7988a-bananapi-bpi-r4 ; fi ; "
    "run checkrd ; run setbootconf ; run buildargs ; setenv kernel bpi-r4.itb ; run loadkernel ; bootm ${kaddr}${bootconf}\n"
).encode("ascii")


def _pread_exact(fd: int, size: int, offset: int) -> bytes:
    buf = os.pread(fd, size, offset)
    if len(buf) != size:
        raise IOError(f"Short read at offset {offset}: got {len(buf)}/{size} B")
    return buf


def _pwrite_exact(fd: int, data: bytes, offset: int) -> None:
    n = os.pwrite(fd, data, offset)
    if n != len(data):
        raise IOError(f"Short write at offset {offset}: wrote {n}/{len(data)} B")


def parse_bpb(bpb: bytes) -> dict:
    if len(bpb) < 512 or bpb[510:512] != b"\x55\xaa":
        raise ValueError("Not a valid FAT boot sector (missing 0x55AA signature)")
    bytes_per_sec = struct.unpack_from("<H", bpb, 11)[0]
    sec_per_clus = bpb[13]
    rsvd_sec_cnt = struct.unpack_from("<H", bpb, 14)[0]
    num_fats = bpb[16]
    root_ent_cnt = struct.unpack_from("<H", bpb, 17)[0]
    fat_sz_16 = struct.unpack_from("<H", bpb, 22)[0]
    fat_sz_32 = struct.unpack_from("<I", bpb, 36)[0]
    root_clus = struct.unpack_from("<I", bpb, 44)[0]
    if bytes_per_sec not in (512, 1024, 2048, 4096) or sec_per_clus == 0:
        raise ValueError(f"Invalid BPB geometry: bps={bytes_per_sec}, spc={sec_per_clus}")
    fat_sz = fat_sz_16 if fat_sz_16 != 0 else fat_sz_32
    is_fat32 = (root_ent_cnt == 0 and fat_sz_16 == 0)
    root_dir_sectors = ((root_ent_cnt * 32) + (bytes_per_sec - 1)) // bytes_per_sec
    first_data_sec = rsvd_sec_cnt + num_fats * fat_sz + root_dir_sectors
    return {
        "is_fat32": is_fat32,
        "bytes_per_sec": bytes_per_sec,
        "sec_per_clus": sec_per_clus,
        "clus_bytes": bytes_per_sec * sec_per_clus,
        "rsvd_sec_cnt": rsvd_sec_cnt,
        "num_fats": num_fats,
        "fat_sz": fat_sz,
        "root_ent_cnt": root_ent_cnt,
        "root_dir_sectors": root_dir_sectors,
        "root_clus": root_clus,
        "first_data_sec": first_data_sec,
    }


def _fat32_next_cluster(fd: int, info: dict, clus: int) -> int:
    bps = info["bytes_per_sec"]
    fat_off = info["rsvd_sec_cnt"] * bps + clus * 4
    sec_off = (fat_off // bps) * bps
    sec = _pread_exact(fd, bps, sec_off)
    val = struct.unpack_from("<I", sec, fat_off - sec_off)[0] & 0x0FFFFFFF
    return val


def _root_dir_sector_offsets(fd: int, info: dict) -> list[int]:
    bps = info["bytes_per_sec"]
    offsets: list[int] = []
    if not info["is_fat32"]:
        start_sec = info["rsvd_sec_cnt"] + info["num_fats"] * info["fat_sz"]
        for s in range(info["root_dir_sectors"]):
            offsets.append((start_sec + s) * bps)
        return offsets
    clus = info["root_clus"]
    seen: set[int] = set()
    while 2 <= clus < 0x0FFFFFF8 and clus not in seen:
        seen.add(clus)
        first_sec = info["first_data_sec"] + (clus - 2) * info["sec_per_clus"]
        for s in range(info["sec_per_clus"]):
            offsets.append((first_sec + s) * bps)
        clus = _fat32_next_cluster(fd, info, clus)
    return offsets


def patch_uenv(path: str, payload: bytes = PROVEN_UENV, dry_run: bool = False) -> None:
    flags = os.O_RDONLY if dry_run else os.O_RDWR
    fd = os.open(path, flags)
    try:
        bpb = _pread_exact(fd, 512, 0)
        info = parse_bpb(bpb)
        bps = info["bytes_per_sec"]
        clus_bytes = info["clus_bytes"]
        if len(payload) > clus_bytes:
            raise ValueError(f"Payload ({len(payload)} B) exceeds single cluster ({clus_bytes} B)")

        fs_kind = "FAT32" if info["is_fat32"] else "FAT16"
        print(f"Opened {path}: {fs_kind}, bps={bps}, spc={info['sec_per_clus']}, clus={clus_bytes} B")

        target_loc: tuple[int, int, int, int] | None = None  # (sec_off, ent_off, first_clus, old_size)
        bak_found = False
        for sec_off in _root_dir_sector_offsets(fd, info):
            sec = _pread_exact(fd, bps, sec_off)
            for ent_off in range(0, bps, 32):
                first_b = sec[ent_off]
                if first_b == 0x00:
                    break
                if first_b == 0xE5:
                    continue
                attr = sec[ent_off + 11]
                if attr == 0x0F or (attr & 0x08):
                    continue
                name83 = sec[ent_off : ent_off + 11].upper()
                if name83 == b"UENV~1  BAK":
                    bak_found = True
                if name83 == b"UENV    TXT":
                    clus_hi = struct.unpack_from("<H", sec, ent_off + 20)[0] if info["is_fat32"] else 0
                    clus_lo = struct.unpack_from("<H", sec, ent_off + 26)[0]
                    first_clus = (clus_hi << 16) | clus_lo
                    old_size = struct.unpack_from("<I", sec, ent_off + 28)[0]
                    target_loc = (sec_off, ent_off, first_clus, old_size)
                    break
            if target_loc is not None:
                break

        if target_loc is None:
            raise FileNotFoundError("Root directory entry 'UENV    TXT' not found")

        sec_off, ent_off, first_clus, old_size = target_loc
        if first_clus < 2:
            raise ValueError(f"Invalid first cluster for uEnv.txt: {first_clus}")
        data_off = (info["first_data_sec"] + (first_clus - 2) * info["sec_per_clus"]) * bps
        old_data = _pread_exact(fd, clus_bytes, data_off)[: min(old_size, clus_bytes)]
        print(
            f"Found UENV    TXT: dir_sec=0x{sec_off:x}+0x{ent_off:x}, clus={first_clus} "
            f"(off=0x{data_off:x}), old_size={old_size} B (bak_present={bak_found})"
        )
        print(f"Old content ({len(old_data)} B): {old_data[:120]!r}...")
        if dry_run:
            print("Dry-run complete (no bytes written).")
            return

        # 1. Overwrite uEnv.txt data cluster (sector-aligned full cluster)
        padded = payload + b"\x00" * (clus_bytes - len(payload))
        _pwrite_exact(fd, padded, data_off)

        # 2. Update file size in the 32-byte directory entry (sector-aligned)
        sec_buf = bytearray(_pread_exact(fd, bps, sec_off))
        struct.pack_into("<I", sec_buf, ent_off + 28, len(payload))
        _pwrite_exact(fd, bytes(sec_buf), sec_off)
        os.fsync(fd)

        # 3. Readback verification
        rb_sec = _pread_exact(fd, bps, sec_off)
        rb_size = struct.unpack_from("<I", rb_sec, ent_off + 28)[0]
        rb_data = _pread_exact(fd, clus_bytes, data_off)[:rb_size]
        if rb_size != len(payload) or rb_data != payload:
            raise RuntimeError(f"Readback verification FAILED: rb_size={rb_size} != {len(payload)}")
        print(f"VERIFY PASS: uEnv.txt restored in-place ({rb_size} B, cluster {first_clus} @ 0x{data_off:x})")
    finally:
        os.close(fd)


def _make_synthetic_fat32(path: str, old_uenv: bytes) -> None:
    bps = 512
    spc = 8  # 4 KiB clusters
    rsvd = 32
    num_fats = 2
    fat_sz = 16
    first_data = rsvd + num_fats * fat_sz
    total_sec = first_data + 16 * spc
    img = bytearray(total_sec * bps)

    # Boot sector (BPB)
    img[0:3] = b"\xeb\x58\x90"
    img[3:11] = b"MSDOS5.0"
    struct.pack_into("<H", img, 11, bps)
    img[13] = spc
    struct.pack_into("<H", img, 14, rsvd)
    img[16] = num_fats
    struct.pack_into("<H", img, 17, 0)  # FAT32 root_ent_cnt = 0
    struct.pack_into("<H", img, 22, 0)  # FAT32 fat_sz_16 = 0
    struct.pack_into("<I", img, 32, total_sec)
    struct.pack_into("<I", img, 36, fat_sz)
    struct.pack_into("<I", img, 44, 2)  # root_clus = 2
    img[510:512] = b"\x55\xaa"

    # FAT tables: cluster 2 (root) = EOC, cluster 3 (uEnv.txt) = EOC, cluster 4 (uEnv.txt.bak) = EOC
    for f in range(num_fats):
        fo = (rsvd + f * fat_sz) * bps
        struct.pack_into("<IIIII", img, fo, 0x0FFFFFF8, 0x0FFFFFFF, 0x0FFFFFFF, 0x0FFFFFFF, 0x0FFFFFFF)

    # Root directory at cluster 2
    root_off = first_data * bps
    # Entry 0: UENV    TXT -> cluster 3
    img[root_off : root_off + 11] = b"UENV    TXT"
    img[root_off + 11] = 0x20
    struct.pack_into("<H", img, root_off + 20, 0)
    struct.pack_into("<H", img, root_off + 26, 3)
    struct.pack_into("<I", img, root_off + 28, len(old_uenv))
    # Entry 1: UENV~1  BAK -> cluster 4
    img[root_off + 32 : root_off + 43] = b"UENV~1  BAK"
    img[root_off + 43] = 0x20
    struct.pack_into("<H", img, root_off + 58, 4)
    struct.pack_into("<I", img, root_off + 60, len(PROVEN_UENV))

    # Cluster 3: broken old uEnv.txt
    c3_off = (first_data + (3 - 2) * spc) * bps
    img[c3_off : c3_off + len(old_uenv)] = old_uenv
    # Cluster 4: backup
    c4_off = (first_data + (4 - 2) * spc) * bps
    img[c4_off : c4_off + len(PROVEN_UENV)] = PROVEN_UENV

    with open(path, "wb") as f:
        f.write(img)


def run_self_test() -> int:
    with tempfile.NamedTemporaryFile(prefix="silo_fat32_test_", suffix=".img", delete=False) as tf:
        tmp_path = tf.name
    try:
        old_broken = b"newboot=fatload mmc 0:5 0x46000000 uImage_nodt && bootm 0x46000000 - 0x45f00000\n"
        _make_synthetic_fat32(tmp_path, old_broken)
        patch_uenv(tmp_path, PROVEN_UENV, dry_run=False)
        # Independent byte-level verification
        raw = open(tmp_path, "rb").read()
        info = parse_bpb(raw[:512])
        root_off = info["first_data_sec"] * 512
        sz = struct.unpack_from("<I", raw, root_off + 28)[0]
        c3_off = (info["first_data_sec"] + info["sec_per_clus"]) * 512
        assert sz == len(PROVEN_UENV), f"Size mismatch: {sz} != {len(PROVEN_UENV)}"
        assert raw[c3_off : c3_off + sz] == PROVEN_UENV, "Cluster payload mismatch"
        print(f"SELF-TEST PASS: synthetic FAT32 image patched & byte-verified ({sz} B)")
        return 0
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)


def main() -> int:
    ap = argparse.ArgumentParser(description="In-place FAT16/FAT32 uEnv.txt restorer for BPI-R4 microSD")
    ap.add_argument("device", nargs="?", help="Raw partition or image path (e.g. /dev/rdisk14s5)")
    ap.add_argument("--dry-run", action="store_true", help="Inspect only; do not write")
    ap.add_argument("--self-test", action="store_true", help="Run synthetic FAT32 patch + verify test")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()
    if not args.device:
        ap.error("Specify a device/image path (e.g. /dev/rdisk14s5) or --self-test")
    patch_uenv(args.device, PROVEN_UENV, dry_run=args.dry_run)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
