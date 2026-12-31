#!/usr/bin/env python3
"""Helper for booting Silo EL2 on Banana Pi BPI-R4 via USB-A/microSD FAT32 or TFTP.

Usage:
  python3 tools/bpi_r4_boot_helper.py stage-usb <mount_dir>   # Stage Image + FIT .itb + U-Boot cmds onto FAT32 USB/SD
  python3 tools/bpi_r4_boot_helper.py tftp [--bind 0.0.0.0] [--port 69]  # Serve Image & .itb over RFC 1350/2348 TFTP
  python3 tools/bpi_r4_boot_helper.py console [--baud 115200] # Detect BPI-R4 USB-C UART0 (/dev/cu.usbmodem*)
  python3 tools/bpi_r4_boot_helper.py --self-test             # Offline self-test
"""
import argparse
import glob
import hashlib
import os
import shutil
import socket
import struct
import sys
import tempfile

ROOT_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
DEFAULT_IMAGE = os.path.join(ROOT_DIR, "build", "silo-bpi-r4.Image")
DEFAULT_ITB = os.path.join(ROOT_DIR, "build", "silo-bpi-r4.itb")
ARM64_MAGIC = 0x644D5241


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_arm64_image(path: str) -> int:
    if not os.path.isfile(path):
        raise SystemExit(f"Missing {path}. Build it first with: bash tools/build_bpi_r4.sh --armv80")
    with open(path, "rb") as f:
        hdr = f.read(64)
    if len(hdr) < 64:
        raise SystemExit(f"{path} is truncated ({len(hdr)} B)")
    magic = struct.unpack_from("<I", hdr, 0x38)[0]
    if magic != ARM64_MAGIC:
        raise SystemExit(f"{path} has bad ARM64 magic {magic:#x} (expected {ARM64_MAGIC:#x})")
    return os.path.getsize(path)


def uboot_instructions() -> str:
    return """# Banana Pi BPI-R4 U-Boot commands for Silo EL2

## 1. Boot from USB-A flash drive (FAT32 partition 1)
usb start
fatload usb 0:1 0x44000000 silo-bpi-r4.Image
booti 0x44000000 - $fdtcontroladdr

## 2. Boot FIT image from USB-A flash drive
usb start
fatload usb 0:1 0x44000000 silo-bpi-r4.itb
bootm 0x44000000#conf-bpi-r4

## 3. Boot from microSD / eMMC (FAT32 partition 1)
fatload mmc 0:1 0x44000000 silo-bpi-r4.Image
booti 0x44000000 - $fdtcontroladdr

## 4. Save unattended auto-boot from USB-A (fallback to microSD)
setenv bootcmd 'if usb start && fatload usb 0:1 0x44000000 silo-bpi-r4.Image; then booti 0x44000000 - $fdtcontroladdr; else fatload mmc 0:1 0x44000000 silo-bpi-r4.Image && booti 0x44000000 - $fdtcontroladdr; fi'
saveenv
"""


def cmd_stage_usb(mount_dir: str, image_path: str = DEFAULT_IMAGE, itb_path: str = DEFAULT_ITB) -> None:
    if not os.path.isdir(mount_dir):
        raise SystemExit(f"Mount directory not found: {mount_dir}")
    img_sz = verify_arm64_image(image_path)
    dst_img = os.path.join(mount_dir, "silo-bpi-r4.Image")
    shutil.copy2(image_path, dst_img)
    lines = [f"{sha256_file(dst_img)}  silo-bpi-r4.Image  ({img_sz} B)"]

    if os.path.isfile(itb_path):
        dst_itb = os.path.join(mount_dir, "silo-bpi-r4.itb")
        shutil.copy2(itb_path, dst_itb)
        lines.append(f"{sha256_file(dst_itb)}  silo-bpi-r4.itb  ({os.path.getsize(dst_itb)} B)")

    with open(os.path.join(mount_dir, "SHA256SUMS.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(mount_dir, "silo_uboot.txt"), "w", encoding="utf-8") as f:
        f.write(uboot_instructions())

    os.sync() if hasattr(os, "sync") else None
    print(f"Staged BPI-R4 boot files onto {mount_dir}:")
    for line in lines:
        print(f"  {line}")
    print("\nIn U-Boot on the BPI-R4 USB-C console:")
    print("  usb start")
    print("  fatload usb 0:1 0x44000000 silo-bpi-r4.Image")
    print("  booti 0x44000000 - $fdtcontroladdr")


def parse_tftp_rrq(pkt: bytes):
    if len(pkt) < 4 or struct.unpack_from("!H", pkt, 0)[0] != 1:
        return None
    parts = pkt[2:].split(b"\x00")
    if len(parts) < 2:
        return None
    filename = parts[0].decode("ascii", "replace")
    mode = parts[1].decode("ascii", "replace").lower()
    opts = {}
    i = 2
    while i + 1 < len(parts) and parts[i]:
        opts[parts[i].decode("ascii", "replace").lower()] = parts[i + 1].decode("ascii", "replace")
        i += 2
    return filename, mode, opts


def build_tftp_oack(blksize: int | None, tsize: int | None) -> bytes:
    out = bytearray(struct.pack("!H", 6))
    if blksize is not None:
        out.extend(b"blksize\x00" + str(blksize).encode("ascii") + b"\x00")
    if tsize is not None:
        out.extend(b"tsize\x00" + str(tsize).encode("ascii") + b"\x00")
    return bytes(out)


def serve_tftp_file(client_addr, data: bytes, opts: dict) -> None:
    blksize = 512
    oack_blk = None
    oack_tsize = None
    if "blksize" in opts:
        try:
            blksize = max(512, min(1468, int(opts["blksize"])))
            oack_blk = blksize
        except ValueError:
            pass
    if "tsize" in opts:
        oack_tsize = len(data)

    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.settimeout(2.0)
    try:
        if oack_blk is not None or oack_tsize is not None:
            oack = build_tftp_oack(oack_blk, oack_tsize)
            for _ in range(5):
                sock.sendto(oack, client_addr)
                try:
                    ack, _ = sock.recvfrom(512)
                    if len(ack) >= 4 and struct.unpack_from("!HH", ack, 0) == (4, 0):
                        break
                except socket.timeout:
                    continue

        total_blocks = (len(data) // blksize) + 1
        for block in range(1, total_blocks + 1):
            start = (block - 1) * blksize
            chunk = data[start : start + blksize]
            pkt = struct.pack("!HH", 3, block & 0xFFFF) + chunk
            acked = False
            for _ in range(6):
                sock.sendto(pkt, client_addr)
                try:
                    ack, _ = sock.recvfrom(512)
                    if len(ack) >= 4 and struct.unpack_from("!HH", ack, 0) == (4, block & 0xFFFF):
                        acked = True
                        break
                except socket.timeout:
                    continue
            if not acked:
                print(f"tftp: timeout at block {block}/{total_blocks} for {client_addr}", file=sys.stderr)
                return
        print(f"tftp: sent {len(data)} B ({total_blocks} blocks @ {blksize} B) to {client_addr[0]}:{client_addr[1]}")
    finally:
        sock.close()


def cmd_tftp(bind: str, port: int, once: bool = False) -> None:
    verify_arm64_image(DEFAULT_IMAGE)
    files = {"silo-bpi-r4.Image": DEFAULT_IMAGE}
    if os.path.isfile(DEFAULT_ITB):
        files["silo-bpi-r4.itb"] = DEFAULT_ITB

    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    sock.bind((bind, port))
    mode_tag = " [ONE-SHOT --once]" if once else ""
    print(f"TFTP server listening on {bind}:{port}{mode_tag} (serving {', '.join(files.keys())})", flush=True)
    while True:
        pkt, addr = sock.recvfrom(1500)
        parsed = parse_tftp_rrq(pkt)
        if not parsed:
            continue
        fname, _mode, opts = parsed
        base = os.path.basename(fname)
        if base not in files:
            err = struct.pack("!HH", 5, 1) + f"Not found: {base}\x00".encode("ascii")
            sock.sendto(err, addr)
            continue
        print(f"tftp: RRQ {base} from {addr[0]}:{addr[1]} opts={opts}", flush=True)
        serve_tftp_file(addr, open(files[base], "rb").read(), opts)
        if once:
            print("tftp: --once transfer complete; closing port 69 so next reset falls back to Debian.", flush=True)
            sock.close()
            return


def cmd_console(baud: int) -> None:
    devs = sorted(glob.glob("/dev/cu.usbmodem*") + glob.glob("/dev/cu.usbserial*") + glob.glob("/dev/cu.SLAB_USBtoUART*"))
    if not devs:
        print("No USB-C UART serial device detected (/dev/cu.usbmodem*).")
        print("Connect the BPI-R4 USB-C debug console port to your Mac and re-run.")
        return
    print("Detected USB-UART devices:")
    for d in devs:
        print(f"  {d}")
    print(f"\nAttach with:\n  screen {devs[0]} {baud}")


def self_test() -> None:
    with tempfile.TemporaryDirectory(prefix="bpi-r4-usb-test-") as td:
        fake_img = os.path.join(td, "fake.Image")
        hdr = bytearray(128)
        struct.pack_into("<I", hdr, 0x38, ARM64_MAGIC)
        open(fake_img, "wb").write(hdr)
        mount = os.path.join(td, "usb")
        os.makedirs(mount)
        cmd_stage_usb(mount, fake_img, os.path.join(td, "missing.itb"))
        assert os.path.isfile(os.path.join(mount, "silo-bpi-r4.Image"))
        assert os.path.isfile(os.path.join(mount, "SHA256SUMS.txt"))
        assert os.path.isfile(os.path.join(mount, "silo_uboot.txt"))

    rrq = struct.pack("!H", 1) + b"silo-bpi-r4.Image\x00octet\x00blksize\x001468\x00tsize\x000\x00"
    fn, mode, opts = parse_tftp_rrq(rrq)
    assert fn == "silo-bpi-r4.Image" and mode == "octet" and opts["blksize"] == "1468"
    oack = build_tftp_oack(1468, 9079304)
    assert struct.unpack_from("!H", oack, 0)[0] == 6 and b"1468" in oack and b"9079304" in oack
    print("bpi_r4_boot_helper.py --self-test: PASS")


def main() -> None:
    p = argparse.ArgumentParser(description="BPI-R4 Silo EL2 USB-A / microSD / TFTP boot helper")
    p.add_argument("--self-test", action="store_true")
    sub = p.add_subparsers(dest="cmd")
    p_stage = sub.add_parser("stage-usb", help="Copy Image + FIT .itb + U-Boot commands onto a mounted FAT32 USB/SD")
    p_stage.add_argument("mount_dir")
    p_tftp = sub.add_parser("tftp", help="Run built-in RFC 1350/2348 TFTP server for U-Boot tftpboot")
    p_tftp.add_argument("--bind", default="0.0.0.0")
    p_tftp.add_argument("--port", type=int, default=69)
    p_tftp.add_argument("--once", action="store_true", help="Exit immediately after serving one file")
    p_con = sub.add_parser("console", help="Detect BPI-R4 USB-C UART0 device (/dev/cu.usbmodem*)")
    p_con.add_argument("--baud", type=int, default=115200)
    args = p.parse_args()
    if args.self_test:
        self_test()
    elif args.cmd == "stage-usb":
        cmd_stage_usb(args.mount_dir)
    elif args.cmd == "tftp":
        cmd_tftp(args.bind, args.port, once=args.once)
    elif args.cmd == "console":
        cmd_console(args.baud)
    else:
        p.print_help()


if __name__ == "__main__":
    main()
