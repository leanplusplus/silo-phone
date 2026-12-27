#!/usr/bin/env python3
"""Host helper to fetch and dynamically upload MT7996 (BE14 Wi-Fi 7) firmware blobs
over BIP-340 authenticated TCP :5112 (`FW` command) to Silo EL2 on Banana Pi BPI-R4.

Keeps TFTP images small (~5.6 MB) by staging proprietary MediaTek blobs into DRAM
at 0x57000000 on demand:
  - slot 0 (0x57000000): mt7996_rom_patch.bin
  - slot 1 (0x57100000): mt7996_wm.bin
  - slot 2 (0x57500000): mt7996_wa.bin

Wire format (39-byte header + payload on authenticated :5112 session):
  b"FW" + u8(blob_id) + u32_le(length) + 32B(sha256) + <length bytes>
  blob_id=0xFE (len=0): query live MT7996/PCIe/FW status
  blob_id=0xFF (len=0): boot/load staged firmware via WFDMA0 TXQ_FWDL
"""
from __future__ import annotations

import argparse
import hashlib
import os
import socket
import struct
import sys
import threading
import time
import urllib.request

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import silo_bpi_auth  # noqa: E402

DEFAULT_FW_DIR = os.path.expanduser("~/.cache/silo/mt7996-fw")
LINUX_FW_BASE = (
    "https://gitlab.com/kernel-firmware/linux-firmware/-/raw/main/mediatek/mt7996"
)

FW_BLOBS: list[tuple[int, str, int]] = [
    (0, "mt7996_rom_patch.bin", 1 * 1024 * 1024),
    (1, "mt7996_wm.bin",        4 * 1024 * 1024),
    (2, "mt7996_wa.bin",        2 * 1024 * 1024),
]

FW_CMD_STATUS = 0xFE
FW_CMD_BOOT   = 0xFF
FW_HDR_STRUCT = struct.Struct("<2sBI32s")


def pack_fw_header(blob_id: int, data: bytes) -> bytes:
    digest = hashlib.sha256(data).digest() if data else (b"\x00" * 32)
    return FW_HDR_STRUCT.pack(b"FW", blob_id, len(data), digest)


def unpack_fw_header(hdr: bytes) -> tuple[int, int, bytes]:
    if len(hdr) != FW_HDR_STRUCT.size:
        raise ValueError(f"Expected {FW_HDR_STRUCT.size}-byte FW header, got {len(hdr)}")
    magic, blob_id, length, digest = FW_HDR_STRUCT.unpack(hdr)
    if magic != b"FW":
        raise ValueError(f"Bad FW magic: {magic!r}")
    return blob_id, length, digest


def recv_all_text(sock: socket.socket) -> str:
    chunks: list[bytes] = []
    while True:
        try:
            c = sock.recv(4096)
        except socket.timeout:
            break
        if not c:
            break
        chunks.append(c)
        if b"\n" in c:
            break
    return b"".join(chunks).decode("utf-8", errors="replace").strip()


def send_fw_command(
    host: str,
    port: int,
    sk: bytes,
    blob_id: int,
    data: bytes = b"",
    timeout: float = 30.0,
    pace_ms: float = 2.0,
) -> str:
    s = silo_bpi_auth.connect_authenticated(host, port, sk, timeout=timeout)
    try:
        try:
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass
        s.sendall(pack_fw_header(blob_id, data))
        if data:
            # Send in 1360-byte MSS-aligned chunks with gentle pacing for bare-metal PDMA RX
            view = memoryview(data)
            off = 0
            while off < len(data):
                end = min(len(data), off + 1360)
                s.sendall(view[off:end])
                off = end
                if pace_ms > 0 and off < len(data):
                    time.sleep(pace_ms / 1000.0)
        return recv_all_text(s)
    finally:
        s.close()


def cmd_fetch(fw_dir: str, force: bool) -> int:
    os.makedirs(fw_dir, exist_ok=True)
    for blob_id, name, max_sz in FW_BLOBS:
        dest = os.path.join(fw_dir, name)
        if os.path.isfile(dest) and not force:
            data = open(dest, "rb").read()
            print(f"[cached] slot={blob_id} {name}: {len(data)} bytes sha256={hashlib.sha256(data).hexdigest()[:16]}...")
            continue
        url = f"{LINUX_FW_BASE}/{name}"
        print(f"[fetch ] {url} -> {dest}")
        req = urllib.request.Request(url, headers={"User-Agent": "silo-bpi-r4-wifi-fw/1.0"})
        data = urllib.request.urlopen(req, timeout=30).read()
        if len(data) == 0 or len(data) > max_sz:
            raise RuntimeError(f"{name}: unexpected size {len(data)} (max {max_sz})")
        with open(dest, "wb") as f:
            f.write(data)
        print(f"[saved ] slot={blob_id} {name}: {len(data)} bytes sha256={hashlib.sha256(data).hexdigest()[:16]}...")
    return 0


def cmd_upload(host: str, port: int, sk: bytes, fw_dir: str, do_boot: bool, pace_ms: float) -> int:
    for blob_id, name, max_sz in FW_BLOBS:
        path = os.path.join(fw_dir, name)
        if not os.path.isfile(path):
            print(f"ERROR: missing {path} (run 'fetch' first)", file=sys.stderr)
            return 1
        data = open(path, "rb").read()
        if len(data) == 0 or len(data) > max_sz:
            print(f"ERROR: {name} size {len(data)} out of range (max {max_sz})", file=sys.stderr)
            return 1
        resp = send_fw_command(host, port, sk, blob_id, data, pace_ms=pace_ms)
        print(f"[slot {blob_id}] {name} ({len(data)} B) -> {resp}")
        if not resp.startswith("FW OK"):
            return 2

    if do_boot:
        resp = send_fw_command(host, port, sk, FW_CMD_BOOT, pace_ms=0.0)
        print(f"[boot  ] -> {resp}")
        if not resp.startswith("FW BOOT OK"):
            return 3
    return 0


def cmd_self_test() -> int:
    # 1. Verify 39-byte header pack/unpack roundtrip
    sample = b"\x00" * 27 + b"\x01" + b"\x00" * 68
    hdr = pack_fw_header(0, sample)
    assert len(hdr) == 39, f"bad header len {len(hdr)}"
    bid, length, digest = unpack_fw_header(hdr)
    assert bid == 0 and length == len(sample) and digest == hashlib.sha256(sample).digest()

    # 2. Verify full BIP-340 + FW upload + status + boot roundtrip against a local mock :5112 server
    sk = hashlib.sha256(b"silo-wifi-fw-selftest-sk").digest()
    pk = silo_bpi_auth.pubkey_from_seckey(sk)
    staged: dict[int, bytes] = {}

    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    port = srv.getsockname()[1]
    srv.listen(8)

    def serve(count: int) -> None:
        for _ in range(count):
            conn, _ = srv.accept()
            with conn:
                ch = hashlib.sha256(b"mock-ch").digest()
                conn.sendall(b"SILOAUTH" + ch)
                sig = silo_bpi_auth.recv_exact(conn, 64)
                assert silo_bpi_auth.bip340_verify(sig, ch, pk)
                conn.sendall(b"AUTH OK\n")
                h = silo_bpi_auth.recv_exact(conn, 39)
                b_id, b_len, b_sha = unpack_fw_header(h)
                if b_id == FW_CMD_STATUS:
                    conn.sendall(b"FW STATUS init=1 fw=1 ap=1 chip=0x00007996\n")
                elif b_id == FW_CMD_BOOT:
                    assert set(staged.keys()) == {0, 1, 2}
                    conn.sendall(b"FW BOOT OK qemu chip=0x00007996 rev=0x00008a00 blobs=3\n")
                else:
                    body = silo_bpi_auth.recv_exact(conn, b_len)
                    assert hashlib.sha256(body).digest() == b_sha
                    staged[b_id] = body
                    conn.sendall(f"FW OK {b_id} {b_len} regions=1\n".encode())

    t = threading.Thread(target=serve, args=(5,), daemon=True)
    t.start()
    try:
        for b_id, _, _ in FW_BLOBS:
            r = send_fw_command("127.0.0.1", port, sk, b_id, sample)
            assert r.startswith(f"FW OK {b_id} "), f"unexpected upload resp: {r}"
        r_boot = send_fw_command("127.0.0.1", port, sk, FW_CMD_BOOT)
        assert r_boot.startswith("FW BOOT OK "), f"unexpected boot resp: {r_boot}"
        r_st = send_fw_command("127.0.0.1", port, sk, FW_CMD_STATUS)
        assert r_st.startswith("FW STATUS "), f"unexpected status resp: {r_st}"
    finally:
        t.join(timeout=5.0)
        srv.close()

    print("bpi_r4_wifi_fw self-test: PASS")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="BPI-R4 MT7996 Wi-Fi 7 firmware fetcher & :5112 uploader")
    ap.add_argument("--key", default=silo_bpi_auth.DEFAULT_KEY_PATH)
    ap.add_argument("--host", default=silo_bpi_auth.DEFAULT_HOST)
    ap.add_argument("--port", type=int, default=silo_bpi_auth.DEFAULT_PORT)
    ap.add_argument("--dir", default=DEFAULT_FW_DIR, help="Local MT7996 firmware directory")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p_fetch = sub.add_parser("fetch", help="Download MT7996 firmware blobs from linux-firmware")
    p_fetch.add_argument("--force", action="store_true")
    p_up = sub.add_parser("upload", help="Upload all 3 MT7996 blobs over BIP-340 :5112")
    p_up.add_argument("--no-boot", action="store_true", help="Stage only; do not send FW boot (0xFF)")
    p_up.add_argument("--pace-ms", type=float, default=2.0, help="Inter-chunk pacing in ms (default 2.0)")
    sub.add_parser("boot", help="Send FW boot (0xFF) for already-staged blobs")
    sub.add_parser("status", help="Query MT7996/PCIe/FW status (FW 0xFE)")
    sub.add_parser("self-test", help="Run offline wire-format + mock BIP-340 :5112 self-test")
    args = ap.parse_args()

    if args.cmd == "self-test":
        return cmd_self_test()
    if args.cmd == "fetch":
        return cmd_fetch(args.dir, args.force)

    sk, _ = silo_bpi_auth.ensure_keypair(args.key)
    if args.cmd == "status":
        print(send_fw_command(args.host, args.port, sk, FW_CMD_STATUS))
        return 0
    if args.cmd == "boot":
        resp = send_fw_command(args.host, args.port, sk, FW_CMD_BOOT)
        print(resp)
        return 0 if resp.startswith("FW BOOT OK") else 3
    if args.cmd == "upload":
        return cmd_upload(args.host, args.port, sk, args.dir, do_boot=not args.no_boot, pace_ms=args.pace_ms)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
