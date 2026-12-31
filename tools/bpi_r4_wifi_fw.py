#!/usr/bin/env python3
"""Host helper to fetch and dynamically upload MT7996 (BE14 Wi-Fi 7) firmware blobs
over BIP-340 authenticated TCP :5112 (`FW` command) to Silo EL2 on Banana Pi BPI-R4.

Keeps TFTP images small (~5.6 MB) by staging proprietary MediaTek MT7996-233
(BE14: MT7995AV + MT7976CN + MT7977IAN) blobs into DRAM at 0x57000000 on demand:
  - slot 0 (0x57000000): mt7996_rom_patch_233.bin
  - slot 1 (0x57100000): mt7996_wm_233.bin
  - slot 2 (0x57500000): mt7996_wa_233.bin
  - slot 3 (0x57700000): mt7996_dsp.bin
  - slot 4 (0x577F0000): mt7996_eeprom_233_2i5i6i.bin

Wire format (39-byte header + payload on authenticated :5112 session):
  b"FW" + u8(blob_id) + u32_le(length) + 32B(sha256) + <length bytes>
  blob_id=0xFE (len=0): query live MT7996/PCIe/FW status
  blob_id=0xFF (len=0): boot/load staged firmware via WFDMA0 TXQ_FWDL
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import socket
import struct
import sys
import tempfile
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
KERNEL_FW_BASE = (
    "https://git.kernel.org/pub/scm/linux/kernel/git/firmware/linux-firmware.git/plain/mediatek/mt7996"
)

FW_BLOBS: list[tuple[int, str, int, bool]] = [
    (0, "mt7996_rom_patch_233.bin",     1 * 1024 * 1024, True),
    (1, "mt7996_wm_233.bin",            4 * 1024 * 1024, True),
    (2, "mt7996_wa_233.bin",            2 * 1024 * 1024, True),
    (3, "mt7996_dsp.bin",               960 * 1024,      False),
    (4, "mt7996_eeprom_233_2i5i6i.bin", 16 * 1024,       False),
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
            if pace_ms > 0:
                time.sleep(pace_ms / 1000.0)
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


def fetch_blob(name: str, max_sz: int, dest: str) -> bytes:
    last_err: Exception | None = None
    for base in (LINUX_FW_BASE, KERNEL_FW_BASE):
        url = f"{base}/{name}"
        print(f"[fetch ] {url} -> {dest}")
        req = urllib.request.Request(url, headers={"User-Agent": "silo-bpi-r4-wifi-fw/1.0"})
        try:
            data = urllib.request.urlopen(req, timeout=30).read()
            if len(data) == 0 or len(data) > max_sz:
                raise RuntimeError(f"{name}: unexpected size {len(data)} (max {max_sz})")
            os.makedirs(os.path.dirname(dest), exist_ok=True)
            with open(dest, "wb") as f:
                f.write(data)
            return data
        except Exception as exc:
            last_err = exc
    raise RuntimeError(f"Failed to fetch {name}: {last_err}")


def cmd_fetch(fw_dir: str, force: bool) -> int:
    os.makedirs(fw_dir, exist_ok=True)
    for blob_id, name, max_sz, _required in FW_BLOBS:
        dest = os.path.join(fw_dir, name)
        if os.path.isfile(dest) and not force:
            data = open(dest, "rb").read()
            print(f"[cached] slot={blob_id} {name}: {len(data)} bytes sha256={hashlib.sha256(data).hexdigest()[:16]}...")
            continue
        data = fetch_blob(name, max_sz, dest)
        print(f"[saved ] slot={blob_id} {name}: {len(data)} bytes sha256={hashlib.sha256(data).hexdigest()[:16]}...")
    return 0


def cmd_upload(host: str, port: int, sk: bytes, fw_dir: str, do_boot: bool, pace_ms: float) -> int:
    for blob_id, name, max_sz, required in FW_BLOBS:
        path = os.path.join(fw_dir, name)
        if not os.path.isfile(path):
            if blob_id in (0, 1, 2, 4):
                try:
                    fetch_blob(name, max_sz, path)
                except Exception as exc:
                    if not required:
                        print(f"[skip  ] slot={blob_id} {name} auto-fetch failed ({exc})")
                        continue
                    print(f"ERROR: missing {path} and auto-fetch failed ({exc})", file=sys.stderr)
                    return 1
            elif not required:
                print(f"[skip  ] slot={blob_id} {name} not cached (optional)")
                continue
            else:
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


def send_ap_command(
    host: str,
    port: int,
    sk: bytes,
    payload: bytes,
    timeout: float = 30.0,
) -> str:
    s = silo_bpi_auth.connect_authenticated(host, port, sk, timeout=timeout)
    try:
        try:
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass
        s.sendall(payload)
        return recv_all_text(s)
    finally:
        s.close()


def format_ap_start_cmd(
    channel: int,
    ssid: str,
    psk: str,
    bw: int | None = None,
    mode: str | None = None,
    no_addba: bool = False,
    sec: str | None = None,
    band: str | None = None,
) -> bytes:
    if not (1 <= channel <= 233):
        raise ValueError(f"Invalid Wi-Fi channel {channel} (expected 1..233)")
    if not (1 <= len(ssid) <= 32) or any(c.isspace() for c in ssid):
        raise ValueError("SSID must be 1..32 ASCII chars with no whitespace")
    if not (8 <= len(psk) <= 63) or any(c.isspace() for c in psk):
        raise ValueError("PSK must be 8..63 ASCII chars with no whitespace")
    if bw is not None and bw not in (20, 40, 80, 160, 320):
        raise ValueError(f"Invalid Wi-Fi bandwidth {bw} (expected 20/40/80/160/320)")
    if mode is not None and mode not in ("be", "ax"):
        raise ValueError(f"Invalid Wi-Fi mode {mode!r} (expected 'be' or 'ax')")
    if sec is not None and sec not in ("wpa2", "sae"):
        raise ValueError(f"Invalid Wi-Fi security {sec!r} (expected 'wpa2' or 'sae')")
    if band is not None and band not in ("2g", "5g", "6g"):
        raise ValueError(f"Invalid Wi-Fi band {band!r} (expected '2g', '5g', or '6g')")
    use_sae = sec == "sae"
    is_6g = band == "6g"
    if no_addba or use_sae or is_6g:
        parts = ["AP", "START", str(channel), ssid, psk, str(bw or 0), mode or "be"]
        if no_addba:
            parts.append("noaddba")
        if use_sae:
            parts.append("sae")
        if is_6g:
            parts.append("6g")
        return (" ".join(parts) + "\n").encode("ascii")
    if mode is not None:
        return f"AP START {channel} {ssid} {psk} {bw or 0} {mode}\n".encode("ascii")
    if bw is not None:
        return f"AP START {channel} {ssid} {psk} {bw}\n".encode("ascii")
    return f"AP START {channel} {ssid} {psk}\n".encode("ascii")


def format_ap_triband_cmd(
    psk: str,
    bw6g: int = 160,
    ch2g: int = 0,
    ch5g: int = 0,
    bw5g: int = 0,
    ch6g: int = 0,
) -> bytes:
    if not (8 <= len(psk) <= 63) or " " in psk or not psk.isascii():
        raise ValueError("PSK must be 8..63 printable ASCII chars without spaces")
    if bw6g not in (160, 320):
        raise ValueError(f"Invalid 6 GHz bandwidth {bw6g} (expected 160 or 320)")
    if ch2g or ch5g or bw5g or ch6g:
        return f"AP TRIBAND {psk} {bw6g} {ch2g} {ch5g} {bw5g} {ch6g}\n".encode("ascii")
    return f"AP TRIBAND {psk} {bw6g}\n".encode("ascii")


def format_ap_persist_cmd(
    psk: str,
    bw6g: int = 160,
    ch2g: int = 0,
    ch5g: int = 0,
    bw5g: int = 0,
    ch6g: int = 0,
) -> bytes:
    if not (8 <= len(psk) <= 63) or " " in psk or not psk.isascii():
        raise ValueError("PSK must be 8..63 printable ASCII chars without spaces")
    if bw6g not in (160, 320):
        raise ValueError(f"Invalid 6 GHz bandwidth {bw6g} (expected 160 or 320)")
    if ch2g or ch5g or bw5g or ch6g:
        return f"AP PERSIST {psk} {bw6g} {ch2g} {ch5g} {bw5g} {ch6g}\n".encode("ascii")
    return f"AP PERSIST {psk} {bw6g}\n".encode("ascii")


def format_ap_ba_cmd(direction: str, enable: int, win: int = 64) -> bytes:
    if direction not in ("tx", "rx"):
        raise ValueError(f"Invalid BA direction {direction!r}")
    if enable not in (0, 1):
        raise ValueError(f"Invalid BA enable {enable}")
    if not (1 <= win <= 256):
        raise ValueError(f"Invalid BA window {win}")
    return f"AP BA {direction} {enable} {win}\n".encode("ascii")


def format_ap_rfcr_cmd(rfcr_hex: str) -> bytes:
    val = int(rfcr_hex, 16)
    if not (0 <= val <= 0xFFFFFFFF):
        raise ValueError(f"Invalid RFCR value {rfcr_hex!r}")
    return f"AP RFCR {val:08x}\n".encode("ascii")


def format_ap_addba_cmd(tid: int = 0, win: int = 64) -> bytes:
    if not (0 <= tid <= 7):
        raise ValueError(f"Invalid TID {tid}")
    if not (1 <= win <= 256):
        raise ValueError(f"Invalid BA window {win}")
    return f"AP ADDBA {tid} {win}\n".encode("ascii")


def parse_fw_status(line: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for tok in line.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = v
    return out


def parse_ap_status(raw: str) -> dict:
    return json.loads(raw.strip())


def cmd_ap_start(
    host: str,
    port: int,
    sk: bytes,
    fw_dir: str,
    ssid: str,
    psk: str,
    channel: int,
    skip_fw_upload: bool,
    pace_ms: float,
    bw: int | None = None,
    mode: str | None = None,
    no_addba: bool = False,
    sec: str | None = None,
    band: str | None = None,
) -> int:
    ap_cmd = format_ap_start_cmd(channel, ssid, psk, bw=bw, mode=mode, no_addba=no_addba, sec=sec, band=band)
    if not skip_fw_upload:
        fw_line = send_fw_command(host, port, sk, FW_CMD_STATUS, pace_ms=0.0)
        fw_info = parse_fw_status(fw_line)
        print(f"[fw    ] {fw_line}")
        if fw_info.get("fw") != "1":
            rc = cmd_upload(host, port, sk, fw_dir, do_boot=True, pace_ms=pace_ms)
            if rc != 0:
                return rc
    resp = send_ap_command(host, port, sk, ap_cmd)
    print(f"[ap    ] -> {resp}")
    return 0 if resp.startswith("AP START OK") else 4


def cmd_ap_triband(
    host: str,
    port: int,
    sk: bytes,
    fw_dir: str,
    psk: str,
    bw6g: int,
    skip_fw_upload: bool,
    pace_ms: float,
    ch2g: int = 0,
    ch5g: int = 0,
    bw5g: int = 0,
    ch6g: int = 0,
) -> int:
    ap_cmd = format_ap_triband_cmd(psk, bw6g=bw6g, ch2g=ch2g, ch5g=ch5g, bw5g=bw5g, ch6g=ch6g)
    if not skip_fw_upload:
        fw_line = send_fw_command(host, port, sk, FW_CMD_STATUS, pace_ms=0.0)
        fw_info = parse_fw_status(fw_line)
        print(f"[fw    ] {fw_line}")
        if fw_info.get("fw") != "1":
            rc = cmd_upload(host, port, sk, fw_dir, do_boot=True, pace_ms=pace_ms)
            if rc != 0:
                return rc
    resp = send_ap_command(host, port, sk, ap_cmd)
    print(f"[ap    ] -> {resp}")
    return 0 if resp.startswith("AP TRIBAND OK") else 4


def cmd_ap_persist(
    host: str,
    port: int,
    sk: bytes,
    fw_dir: str,
    psk: str,
    bw6g: int,
    skip_fw_upload: bool,
    pace_ms: float,
    ch2g: int = 0,
    ch5g: int = 0,
    bw5g: int = 0,
    ch6g: int = 0,
) -> int:
    persist_cmd = format_ap_persist_cmd(psk, bw6g=bw6g, ch2g=ch2g, ch5g=ch5g, bw5g=bw5g, ch6g=ch6g)
    if not skip_fw_upload:
        fw_line = send_fw_command(host, port, sk, FW_CMD_STATUS, pace_ms=0.0)
        fw_info = parse_fw_status(fw_line)
        print(f"[fw    ] {fw_line}")
        # Always stage the 5 blobs if patch/wm/wa aren't staged in RAM (e.g. after reboot without SD bundle)
        if fw_info.get("patch", "0") == "0" or fw_info.get("wm", "0") == "0" or fw_info.get("wa", "0") == "0":
            do_boot = fw_info.get("fw") != "1"
            rc = cmd_upload(host, port, sk, fw_dir, do_boot=do_boot, pace_ms=pace_ms)
            if rc != 0:
                return rc
    resp = send_ap_command(host, port, sk, persist_cmd, timeout=90.0)
    print(f"[persist] -> {resp}")
    return 0 if resp.startswith("AP PERSIST OK") else 4


def cmd_self_test() -> int:
    # 1. Verify 39-byte header pack/unpack roundtrip
    sample = b"\x00" * 27 + b"\x01" + b"\x00" * 68
    hdr = pack_fw_header(0, sample)
    assert len(hdr) == 39, f"bad header len {len(hdr)}"
    bid, length, digest = unpack_fw_header(hdr)
    assert bid == 0 and length == len(sample) and digest == hashlib.sha256(sample).digest()

    # 2. Verify AP command formatting & validation
    assert format_ap_start_cmd(6, "silo-test-ap", "testpass123") == b"AP START 6 silo-test-ap testpass123\n"
    assert format_ap_start_cmd(36, "silo-5g", "testpass123") == b"AP START 36 silo-5g testpass123\n"
    assert format_ap_start_cmd(36, "silo-5g", "testpass123", bw=160) == b"AP START 36 silo-5g testpass123 160\n"
    assert format_ap_start_cmd(100, "silo-5g", "testpass123", bw=160, mode="ax") == b"AP START 100 silo-5g testpass123 160 ax\n"
    assert format_ap_start_cmd(100, "silo-5g", "testpass123", bw=160, mode="ax", no_addba=True) == b"AP START 100 silo-5g testpass123 160 ax noaddba\n"
    assert format_ap_start_cmd(100, "silo-5g", "testpass123", bw=160, mode="be", sec="sae") == b"AP START 100 silo-5g testpass123 160 be sae\n"
    assert format_ap_start_cmd(37, "silo-6g", "testpass123", bw=320, mode="be", sec="sae", band="6g") == b"AP START 37 silo-6g testpass123 320 be sae 6g\n"
    assert format_ap_ba_cmd("tx", 1, 64) == b"AP BA tx 1 64\n"
    assert format_ap_ba_cmd("rx", 0, 32) == b"AP BA rx 0 32\n"
    assert format_ap_rfcr_cmd("0000e002") == b"AP RFCR 0000e002\n"
    assert format_ap_addba_cmd(0, 64) == b"AP ADDBA 0 64\n"
    for bad_args in (
        (0, "ok", "testpass123"),
        (6, "bad ssid", "testpass123"),
        (6, "ok", "short"),
    ):
        try:
            format_ap_start_cmd(*bad_args)
            raise AssertionError(f"Expected ValueError for {bad_args}")
        except ValueError:
            pass
    assert parse_fw_status("FW STATUS init=1 fw=0 ap=0 chip=0x00007990")["fw"] == "0"

    # 3. Verify full BIP-340 + FW auto-upload + boot + AP START/STATUS/STOP loopback
    sk = hashlib.sha256(b"silo-wifi-fw-selftest-sk").digest()
    pk = silo_bpi_auth.pubkey_from_seckey(sk)
    staged: dict[int, bytes] = {}
    fw_booted = {"v": False}
    ap_state = {
        "active": False,
        "ssid": "",
        "channel": 0,
        "bssid": "02:51:10:b4:00:02",
        "sta_count": 0,
        "rx_frames": 0,
        "tx_frames": 0,
        "bridged_rx": 0,
        "bridged_tx": 0,
    }

    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    port = srv.getsockname()[1]
    srv.listen(16)

    def serve(count: int) -> None:
        for _ in range(count):
            conn, _ = srv.accept()
            with conn:
                ch = hashlib.sha256(b"mock-ch").digest()
                conn.sendall(b"SILOAUTH" + ch)
                sig = silo_bpi_auth.recv_exact(conn, 64)
                assert silo_bpi_auth.bip340_verify(sig, ch, pk)
                conn.sendall(b"AUTH OK\n")
                head2 = silo_bpi_auth.recv_exact(conn, 2)
                if head2 == b"FW":
                    h = head2 + silo_bpi_auth.recv_exact(conn, 37)
                    b_id, b_len, b_sha = unpack_fw_header(h)
                    if b_id == FW_CMD_STATUS:
                        fw_flag = 1 if fw_booted["v"] else 0
                        conn.sendall(f"FW STATUS init=1 fw={fw_flag} ap=0 chip=0x00007990\n".encode())
                    elif b_id == FW_CMD_BOOT:
                        assert set(staged.keys()) == {0, 1, 2, 3, 4}
                        assert len(staged[4]) == 7680 and staged[4][:2] == b"\x90\x79"
                        fw_booted["v"] = True
                        conn.sendall(b"FW BOOT OK qemu chip=0x00007990 rev=0x00008b00 blobs=5\n")
                    else:
                        body = silo_bpi_auth.recv_exact(conn, b_len)
                        assert hashlib.sha256(body).digest() == b_sha
                        staged[b_id] = body
                        conn.sendall(f"FW OK {b_id} {b_len} regions=1\n".encode())
                elif head2 == b"AP":
                    line = (head2 + conn.recv(512)).decode("ascii").strip()
                    if line.startswith("AP START "):
                        parts = line.split()
                        assert len(parts) in (5, 6, 7, 8, 9, 10), f"bad AP START: {line}"
                        ap_state["channel"] = int(parts[2])
                        ap_state["ssid"] = parts[3]
                        ap_state["active"] = True
                        conn.sendall(
                            f"AP START OK ssid={ap_state['ssid']} ch={ap_state['channel']} bssid={ap_state['bssid']}\n".encode()
                        )
                    elif line == "AP STATUS":
                        conn.sendall((json.dumps(ap_state) + "\n").encode())
                    elif line == "AP STOP":
                        ap_state["active"] = False
                        conn.sendall(b"AP STOP OK\n")
                    else:
                        conn.sendall(b"AP ERR unknown\n")
                else:
                    raise AssertionError(f"unexpected cmd prefix {head2!r}")

    with tempfile.TemporaryDirectory(prefix="silo_fw_test_") as tmp_dir:
        eeprom_sample = b"\x90\x79" + b"\x00" * (7680 - 2)
        for bid_i, name, _, _ in FW_BLOBS:
            with open(os.path.join(tmp_dir, name), "wb") as f:
                f.write(eeprom_sample if bid_i == 4 else sample)
        # 1 FW STATUS (fw=0) + 5 uploads + 1 FW BOOT + 1 AP START + 1 AP STATUS + 1 AP STOP = 10
        t = threading.Thread(target=serve, args=(10,), daemon=True)
        t.start()
        try:
            rc = cmd_ap_start(
                "127.0.0.1", port, sk, tmp_dir, "silo-test-ap", "testpass123", 6, False, 0.0
            )
            assert rc == 0, f"cmd_ap_start failed rc={rc}"
            st = parse_ap_status(send_ap_command("127.0.0.1", port, sk, b"AP STATUS\n"))
            assert st["active"] is True and st["ssid"] == "silo-test-ap" and st["channel"] == 6
            r_stop = send_ap_command("127.0.0.1", port, sk, b"AP STOP\n")
            assert r_stop == "AP STOP OK", f"unexpected stop resp: {r_stop!r}"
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
    p_ap = sub.add_parser("ap-start", help="Auto-upload/boot FW if needed, then start Wi-Fi 7 AP bridge")
    p_ap.add_argument("--ssid", required=True, help="AP SSID (1..32 ASCII chars, no spaces)")
    p_ap.add_argument("--psk", required=True, help="WPA2-PSK passphrase (8..63 ASCII chars, no spaces)")
    p_ap.add_argument("--channel", type=int, default=6, help="Wi-Fi channel (default 6)")
    p_ap.add_argument("--bw", type=int, choices=[20, 40, 80, 160, 320], default=None, help="Channel bandwidth MHz (default auto)")
    p_ap.add_argument("--mode", choices=["be", "ax"], default=None, help="Wi-Fi mode: be (Wi-Fi 7, default) or ax (Wi-Fi 6)")
    p_ap.add_argument("--sec", choices=["wpa2", "sae"], default="wpa2", help="Security mode: wpa2 (default) or sae (WPA3-SAE + PMF)")
    p_ap.add_argument("--band", choices=["2g", "5g", "6g"], default=None, help="Radio band: 2g, 5g (default auto), or 6g (Band 2)")
    p_ap.add_argument("--no-addba", action="store_true", help="Skip sending ADDBA_REQ at EAPOL-4 (A/B test)")
    p_ap.add_argument("--skip-fw-upload", action="store_true", help="Do not check/upload MT7996 firmware first")
    p_ap.add_argument("--pace-ms", type=float, default=2.0, help="Inter-chunk pacing in ms for FW upload")
    p_tb = sub.add_parser("ap-triband", help="Start concurrent tri-band AP (fralex-2g + fralex-next)")
    p_tb.add_argument("--psk", required=True, help="Passphrase (8..63 ASCII chars, no spaces)")
    p_tb.add_argument("--bw6g", type=int, choices=[160, 320], default=160, help="6 GHz channel width MHz (default 160)")
    p_tb.add_argument("--ch2g", type=int, default=0, help="Optional 2.4 GHz channel override (0=auto per node)")
    p_tb.add_argument("--ch5g", type=int, default=0, help="Optional 5 GHz channel override (0=auto per node)")
    p_tb.add_argument("--bw5g", type=int, default=0, help="Optional 5 GHz width MHz override (0=auto per node)")
    p_tb.add_argument("--ch6g", type=int, default=0, help="Optional 6 GHz channel override (0=auto per node)")
    p_tb.add_argument("--skip-fw-upload", action="store_true", help="Do not check/upload MT7996 firmware first")
    p_tb.add_argument("--pace-ms", type=float, default=2.0, help="Inter-chunk pacing in ms for FW upload")
    p_ps = sub.add_parser("ap-persist", help="Persist MT7996 firmware + autonomous tri-band AP config to microSD (SILOFW01)")
    p_ps.add_argument("--psk", required=True, help="Passphrase (8..63 ASCII chars, no spaces)")
    p_ps.add_argument("--bw6g", type=int, choices=[160, 320], default=160, help="6 GHz channel width MHz (default 160)")
    p_ps.add_argument("--ch2g", type=int, default=0, help="Optional 2.4 GHz channel override (0=auto per node)")
    p_ps.add_argument("--ch5g", type=int, default=0, help="Optional 5 GHz channel override (0=auto per node)")
    p_ps.add_argument("--bw5g", type=int, default=0, help="Optional 5 GHz width MHz override (0=auto per node)")
    p_ps.add_argument("--ch6g", type=int, default=0, help="Optional 6 GHz channel override (0=auto per node)")
    p_ps.add_argument("--skip-fw-upload", action="store_true", help="Do not check/upload MT7996 firmware first")
    p_ps.add_argument("--pace-ms", type=float, default=2.0, help="Inter-chunk pacing in ms for FW upload")
    sub.add_parser("ap-stop", help="Stop Wi-Fi 7 AP bridge (AP STOP)")
    sub.add_parser("ap-status", help="Query Wi-Fi 7 AP bridge JSON status (AP STATUS)")
    p_ba = sub.add_parser("ba-set", help="Program STA 1 TID 0 Block Ack session (AP BA)")
    p_ba.add_argument("--dir", choices=["tx", "rx"], required=True)
    p_ba.add_argument("--en", type=int, choices=[0, 1], required=True)
    p_ba.add_argument("--win", type=int, default=64)
    p_rfcr = sub.add_parser("rfcr-set", help="Set active band MT_WF_RFCR hex mask (AP RFCR)")
    p_rfcr.add_argument("hex_val", help="32-bit hex RFCR value (e.g. 0000e002 or 000ee802)")
    p_addba = sub.add_parser("addba-send", help="Send fresh ADDBA_REQ to active STA (AP ADDBA)")
    p_addba.add_argument("--tid", type=int, default=0)
    p_addba.add_argument("--win", type=int, default=64)
    p_tune = sub.add_parser("ap-tune", help="Tune live TX doorbell kick threshold and coalesce timer (AP TUNE)")
    p_tune.add_argument("--kick", type=int, required=True, help="TX doorbell kick threshold in frames (1..512)")
    p_tune.add_argument("--coalesce-us", type=int, required=True, help="TX doorbell coalesce timeout in microseconds (0..10000)")
    sub.add_parser("sfp-status", help="Query BPI-R4 10GBASE-R SFP+ cages, GPIOs, and XGMAC/USXGMII status")
    p_sfp_init = sub.add_parser("sfp-init", help="Initialize bare-metal 10GBASE-R SFP+ port (gmac 1=SFP2 LAN/GDMA2, 2=SFP1 WAN/GDMA3)")
    p_sfp_init.add_argument("--gmac", type=int, choices=[1, 2], required=True)
    p_sfp_br = sub.add_parser("sfp-bridge", help="Switch Wi-Fi 7 bridge Ethernet port (1=GDMA1 RJ45, 2=GDMA2 SFP2 LAN, 15=GDMA3 SFP1 WAN)")
    p_sfp_br.add_argument("--fport", type=int, choices=[1, 2, 15], required=True)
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
    if args.cmd == "ap-start":
        return cmd_ap_start(
            args.host,
            args.port,
            sk,
            args.dir,
            args.ssid,
            args.psk,
            args.channel,
            args.skip_fw_upload,
            args.pace_ms,
            bw=args.bw,
            mode=args.mode,
            no_addba=args.no_addba,
            sec=args.sec,
            band=args.band,
        )
    if args.cmd == "ap-triband":
        return cmd_ap_triband(
            args.host,
            args.port,
            sk,
            args.dir,
            args.psk,
            args.bw6g,
            args.skip_fw_upload,
            args.pace_ms,
            ch2g=args.ch2g,
            ch5g=args.ch5g,
            bw5g=args.bw5g,
            ch6g=args.ch6g,
        )
    if args.cmd == "ap-persist":
        return cmd_ap_persist(
            args.host,
            args.port,
            sk,
            args.dir,
            args.psk,
            args.bw6g,
            args.skip_fw_upload,
            args.pace_ms,
            ch2g=args.ch2g,
            ch5g=args.ch5g,
            bw5g=args.bw5g,
            ch6g=args.ch6g,
        )
    if args.cmd == "ap-stop":
        resp = send_ap_command(args.host, args.port, sk, b"AP STOP\n")
        print(resp)
        return 0 if resp.startswith("AP STOP OK") else 4
    if args.cmd == "ap-status":
        print(send_ap_command(args.host, args.port, sk, b"AP STATUS\n"))
        return 0
    if args.cmd == "ba-set":
        resp = send_ap_command(args.host, args.port, sk, format_ap_ba_cmd(args.dir, args.en, args.win))
        print(resp)
        return 0 if resp.startswith("AP BA OK") else 4
    if args.cmd == "rfcr-set":
        resp = send_ap_command(args.host, args.port, sk, format_ap_rfcr_cmd(args.hex_val))
        print(resp)
        return 0 if resp.startswith("AP RFCR OK") else 4
    if args.cmd == "addba-send":
        resp = send_ap_command(args.host, args.port, sk, format_ap_addba_cmd(args.tid, args.win))
        print(resp)
        return 0 if resp.startswith("AP ADDBA OK") else 4
    if args.cmd == "ap-tune":
        resp = send_ap_command(args.host, args.port, sk, f"AP TUNE {args.kick} {args.coalesce_us}\n".encode("ascii"))
        print(resp)
        return 0 if resp.startswith("AP TUNE OK") else 4
    if args.cmd == "sfp-status":
        resp = send_ap_command(args.host, args.port, sk, b"SFP STATUS\n")
        print(resp)
        return 0 if resp.startswith("SFP STATUS") else 4
    if args.cmd == "sfp-init":
        resp = send_ap_command(args.host, args.port, sk, f"SFP INIT {args.gmac}\n".encode("ascii"))
        print(resp)
        return 0 if resp.startswith("SFP INIT OK") else 4
    if args.cmd == "sfp-bridge":
        resp = send_ap_command(args.host, args.port, sk, f"SFP BRIDGE {args.fport}\n".encode("ascii"))
        print(resp)
        return 0 if resp.startswith("SFP BRIDGE OK") else 4
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
