#!/usr/bin/env python3
"""Verify ARM64 Linux Image header and build an external-data U-Boot FIT (.itb) image for BPI-R4.

Uses the exact 4096-byte external-data FIT format (`data-offset` / `data-size` after a 0x1000-byte
FDT header, identical to `mkimage -E -p 0x1000`) required by OpenWrt's MT7988A U-Boot `imszb`
initial 128 KiB read (`mmc read $loadaddr $part_addr 0x100 && imszb $loadaddr image_size`).
"""
import hashlib
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

ARM64_MAGIC = 0x644D5241  # "ARM\x64"
FIT_HDR_SIZE = 0x1000     # 4096 bytes (matches OpenWrt mkimage -E -p 0x1000)


def verify_arm64_image(img_path: str) -> int:
    data = open(img_path, "rb").read()
    if len(data) < 64:
        raise SystemExit(f"bpi_r4_pack: {img_path} too small ({len(data)} B)")
    magic = struct.unpack_from("<I", data, 0x38)[0]
    if magic != ARM64_MAGIC:
        raise SystemExit(f"bpi_r4_pack: bad ARM64 magic {magic:#x} (expected {ARM64_MAGIC:#x})")
    text_off, img_sz, flags = struct.unpack_from("<QQQ", data, 0x08)
    print(f"bpi_r4_pack: verified {img_path} ({len(data)} B, text_off={text_off:#x}, img_sz={img_sz:#x}, flags={flags:#x})")
    return len(data)


def _align4(n: int) -> int:
    return (n + 3) & ~3


def _hash_nodes(blob: bytes) -> str:
    crc = zlib.crc32(blob) & 0xFFFFFFFF
    sha1_words = struct.unpack(">5I", hashlib.sha1(blob).digest())
    sha1_cells = " ".join(f"0x{w:08x}" for w in sha1_words)
    return f"""
            hash-1 {{
                value = <0x{crc:08x}>;
                algo = "crc32";
            }};
            hash-2 {{
                value = <{sha1_cells}>;
                algo = "sha1";
            }};"""


def build_fit(img_path: str, out_itb: str, dtb_path: str | None = None) -> None:
    dtc = shutil.which("dtc") or "/opt/homebrew/bin/dtc"
    if not os.path.isfile(dtc):
        print("bpi_r4_pack: dtc not found; skipping FIT .itb generation", file=sys.stderr)
        return

    abs_img = os.path.abspath(img_path)
    kernel_blob = open(abs_img, "rb").read()

    if dtb_path is None:
        candidate = os.path.join(os.path.dirname(abs_img), "bpi-r4-live.dtb")
        if os.path.isfile(candidate):
            dtb_path = candidate

    ext_blobs: list[bytes] = []
    cur_off = 0

    def add_ext(blob: bytes) -> tuple[int, int]:
        nonlocal cur_off
        off = cur_off
        padded = blob + b"\x00" * (_align4(len(blob)) - len(blob))
        ext_blobs.append(padded)
        cur_off += len(padded)
        return off, len(blob)

    k_off, k_sz = add_ext(kernel_blob)

    fdt_node = ""
    fdt_ref = ""
    overlay_configs = ""
    if dtb_path and os.path.isfile(dtb_path):
        dtb_blob = open(dtb_path, "rb").read()
        f_off, f_sz = add_ext(dtb_blob)

        with tempfile.NamedTemporaryFile("w", suffix=".dts", delete=False) as otf:
            otf.write("/dts-v1/;\n/plugin/;\n/ {};\n")
            ov_dts = otf.name
        ov_dtbo = ov_dts + ".dtbo"
        try:
            subprocess.run([dtc, "-@", "-I", "dts", "-O", "dtb", "-o", ov_dtbo, ov_dts], check=True)
            ov_blob = open(ov_dtbo, "rb").read()
        finally:
            os.unlink(ov_dts)
            if os.path.isfile(ov_dtbo):
                os.unlink(ov_dtbo)
        ov_off, ov_sz = add_ext(ov_blob)

        fdt_node = f"""
        fdt-1 {{
            description = "Banana Pi BPI-R4 Device Tree";
            data-size = <0x{f_sz:x}>;
            data-offset = <0x{f_off:x}>;
            type = "flat_dt";
            load = <0x45f00000>;
            arch = "arm64";
            compression = "none";{_hash_nodes(dtb_blob)}
        }};
        fdt-ov-noop {{
            description = "No-op DT overlay for BPI-R4 SD/eMMC U-Boot bootconf";
            data-size = <0x{ov_sz:x}>;
            data-offset = <0x{ov_off:x}>;
            type = "flat_dt";
            arch = "arm64";
            compression = "none";{_hash_nodes(ov_blob)}
        }};"""
        fdt_ref = '\n            fdt = "fdt-1";'
        overlay_configs = """
        mt7988a-bananapi-bpi-r4-sd {
            description = "BPI-R4 SD overlay shim";
            fdt = "fdt-ov-noop";
        };
        mt7988a-bananapi-bpi-r4-emmc {
            description = "BPI-R4 eMMC overlay shim";
            fdt = "fdt-ov-noop";
        };"""

    its = f"""/dts-v1/;
/ {{
    description = "Silo EL2 Pure-Lean ARM64 OS for Banana Pi BPI-R4 (MT7988A)";
    #address-cells = <1>;
    images {{
        kernel-1 {{
            description = "Silo EL2 ARM64 Image";
            data-size = <0x{k_sz:x}>;
            data-offset = <0x{k_off:x}>;
            type = "kernel";
            arch = "arm64";
            os = "linux";
            compression = "none";
            load = <0x44000000>;
            entry = <0x44000000>;{_hash_nodes(kernel_blob)}
        }};{fdt_node}
    }};
    configurations {{
        default = "config-mt7988a-bananapi-bpi-r4";
        config-mt7988a-bananapi-bpi-r4 {{
            description = "Banana Pi BPI-R4 (MT7988A + MT7996 Wi-Fi 7)";
            kernel = "kernel-1";{fdt_ref}
        }};{overlay_configs}
    }};
}};
"""
    with tempfile.NamedTemporaryFile("w", suffix=".its", delete=False) as tf:
        tf.write(its)
        its_path = tf.name
    hdr_dtb = its_path + ".dtb"
    try:
        subprocess.run([dtc, "-S", str(FIT_HDR_SIZE), "-I", "dts", "-O", "dtb", "-o", hdr_dtb, its_path], check=True)
        hdr_bytes = open(hdr_dtb, "rb").read()
        if len(hdr_bytes) != FIT_HDR_SIZE:
            raise SystemExit(f"bpi_r4_pack: FIT header size {len(hdr_bytes)} != {FIT_HDR_SIZE}")
        with open(out_itb, "wb") as out:
            out.write(hdr_bytes)
            for b in ext_blobs:
                out.write(b)
        extra = f" + FDT {os.path.basename(dtb_path)}" if fdt_ref else ""
        print(f"bpi_r4_pack: built external-data U-Boot FIT {out_itb} (hdr={FIT_HDR_SIZE} B, total={os.path.getsize(out_itb)} B{extra})")
    finally:
        os.unlink(its_path)
        if os.path.isfile(hdr_dtb):
            os.unlink(hdr_dtb)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Usage: bpi_r4_pack.py <silo-bpi-r4.Image> [out.itb] [bpi-r4.dtb]")
    verify_arm64_image(sys.argv[1])
    if len(sys.argv) >= 3:
        build_fit(sys.argv[1], sys.argv[2], sys.argv[3] if len(sys.argv) >= 4 else None)
