#!/usr/bin/env python3
"""Pack a raw ARM64 Linux Image into an Android Boot Image Header v4 (4096-byte page size),
with optional --ramdisk attachment and --wrap-el1-fb payload header wrapper."""
import argparse
import struct
import sys
from pathlib import Path

PAGE_SIZE = 4096
HEADER_SIZE_V4 = 1584  # boot_img_hdr_v4
EL1_FB_MAGIC = 0x46314C454F4C4953  # "SILOEL1F" little-endian
EL1_FB_HEADER_SIZE = 64


def align_page(data: bytes) -> bytes:
    rem = len(data) % PAGE_SIZE
    return data if rem == 0 else data + b"\x00" * (PAGE_SIZE - rem)


def fnv1a64(data: bytes) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for b in data:
        h ^= b
        h = (h * 1099511628211) & mask
    return h


def wrap_el1_fb(in_path: Path, out_path: Path) -> None:
    payload = in_path.read_bytes()
    digest = fnv1a64(payload)
    hdr = struct.pack("<QQQ40s", EL1_FB_MAGIC, len(payload), digest, b"\x00" * 40)
    assert len(hdr) == EL1_FB_HEADER_SIZE
    out_bytes = hdr + payload
    out_path.write_bytes(out_bytes)
    print(
        f"Wrote {out_path} ({len(out_bytes)} bytes; el1_fb={len(payload)} bytes, "
        f"fnv1a64=0x{digest:016x})"
    )


def main() -> None:
    if len(sys.argv) >= 2 and sys.argv[1] == "--wrap-el1-fb":
        if len(sys.argv) != 4:
            sys.exit("usage: mkbootv4.py --wrap-el1-fb <in.bin> <out.img>")
        wrap_el1_fb(Path(sys.argv[2]), Path(sys.argv[3]))
        return

    parser = argparse.ArgumentParser(
        description="Pack an ARM64 Image into an Android Boot Image v4."
    )
    parser.add_argument("kernel", help="Input ARM64 Image path")
    parser.add_argument("out", help="Output boot.img path")
    parser.add_argument("--ramdisk", help="Optional ramdisk image path", default=None)
    args = parser.parse_args()

    kernel = Path(args.kernel).read_bytes()
    if len(kernel) < 64 or kernel[0x38:0x3C] != b"ARMd":
        sys.exit("error: input is missing ARM64 Image magic 'ARMd' at offset 0x38")

    ramdisk = Path(args.ramdisk).read_bytes() if args.ramdisk else b""

    # struct boot_img_hdr_v4 (1584 bytes packed):
    #   8s magic, I kernel_size, I ramdisk_size, I os_version, I header_size,
    #   4I reserved, I header_version, 1536s cmdline, I signature_size
    hdr = struct.pack(
        "<8sIIII4II1536sI",
        b"ANDROID!",
        len(kernel),
        len(ramdisk),       # ramdisk_size
        0,                  # os_version (0 for GKI v4)
        HEADER_SIZE_V4,     # header_size = 1584
        0, 0, 0, 0,         # reserved[4]
        4,                  # header_version = 4
        b"",                # cmdline
        0,                  # signature_size
    )
    assert len(hdr) == HEADER_SIZE_V4

    boot_img = align_page(hdr) + align_page(kernel)
    if ramdisk:
        boot_img += align_page(ramdisk)
    Path(args.out).write_bytes(boot_img)
    if ramdisk:
        print(
            f"Wrote {args.out} ({len(boot_img)} bytes; kernel={len(kernel)} bytes, "
            f"ramdisk={len(ramdisk)} bytes, header v4)"
        )
    else:
        print(f"Wrote {args.out} ({len(boot_img)} bytes; kernel={len(kernel)} bytes, header v4)")


if __name__ == "__main__":
    main()
