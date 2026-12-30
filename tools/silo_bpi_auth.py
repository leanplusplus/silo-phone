#!/usr/bin/env python3
"""BIP-340 secp256k1 Schnorr authentication & :5112 remote-control client for BPI-R4 Silo EL2.

Pure Python stdlib (no external crypto packages required).
Keypair stored at ~/.config/silo/bpi-r4.key (32-byte hex secret, mode 0600).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import secrets
import socket
import struct
import sys
import threading
import time

FDT_MAGIC = 0xD00DFEED

# secp256k1 curve parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

DEFAULT_KEY_PATH = os.path.expanduser("~/.config/silo/bpi-r4.key")
DEFAULT_HOST = os.environ.get("SILO_BPI_R4_HOST", "192.168.2.214")
DEFAULT_PORT = 5112


def _point_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and y1 != y2:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 * pow(2 * y1, P - 2, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, P - 2, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def _point_mul(p, n: int):
    r = None
    addend = p
    while n > 0:
        if n & 1:
            r = _point_add(r, addend)
        addend = _point_add(addend, addend)
        n >>= 1
    return r


def _tagged_hash(tag: str, msg: bytes) -> bytes:
    th = hashlib.sha256(tag.encode("utf-8")).digest()
    return hashlib.sha256(th + th + msg).digest()


def pubkey_from_seckey(sk: bytes) -> bytes:
    d0 = int.from_bytes(sk, "big")
    if not (1 <= d0 < N):
        raise ValueError("Invalid secp256k1 secret key")
    pt = _point_mul(G, d0)
    assert pt is not None
    return pt[0].to_bytes(32, "big")


def bip340_sign(sk: bytes, msg32: bytes, aux32: bytes | None = None) -> bytes:
    if len(sk) != 32 or len(msg32) != 32:
        raise ValueError("sk and msg32 must be 32 bytes")
    if aux32 is None:
        aux32 = secrets.token_bytes(32)
    d0 = int.from_bytes(sk, "big")
    pt = _point_mul(G, d0)
    assert pt is not None
    d = d0 if (pt[1] % 2 == 0) else (N - d0)
    pk = pt[0].to_bytes(32, "big")
    t = bytes(a ^ b for a, b in zip(d.to_bytes(32, "big"), _tagged_hash("BIP0340/aux", aux32)))
    rand = _tagged_hash("BIP0340/nonce", t + pk + msg32)
    k0 = int.from_bytes(rand, "big") % N
    if k0 == 0:
        raise RuntimeError("nonce k0 == 0")
    R = _point_mul(G, k0)
    assert R is not None
    k = k0 if (R[1] % 2 == 0) else (N - k0)
    rx = R[0].to_bytes(32, "big")
    e = int.from_bytes(_tagged_hash("BIP0340/challenge", rx + pk + msg32), "big") % N
    s = (k + e * d) % N
    return rx + s.to_bytes(32, "big")


def bip340_verify(sig64: bytes, msg32: bytes, pk32: bytes) -> bool:
    if len(sig64) != 64 or len(msg32) != 32 or len(pk32) != 32:
        return False
    px = int.from_bytes(pk32, "big")
    if px >= P:
        return False
    y_sq = (pow(px, 3, P) + 7) % P
    y = pow(y_sq, (P + 1) // 4, P)
    if pow(y, 2, P) != y_sq:
        return False
    P_pt = (px, y if (y % 2 == 0) else (P - y))
    r = int.from_bytes(sig64[:32], "big")
    s = int.from_bytes(sig64[32:], "big")
    if r >= P or s >= N:
        return False
    e = int.from_bytes(_tagged_hash("BIP0340/challenge", sig64[:32] + pk32 + msg32), "big") % N
    sG = _point_mul(G, s)
    eP = _point_mul(P_pt, e)
    neg_eP = None if eP is None else (eP[0], P - eP[1])
    R = _point_add(sG, neg_eP)
    return R is not None and (R[1] % 2 == 0) and R[0] == r


def ensure_keypair(key_path: str = DEFAULT_KEY_PATH) -> tuple[bytes, bytes]:
    if os.path.isfile(key_path):
        sk = bytes.fromhex(open(key_path, "r").read().strip())
        return sk, pubkey_from_seckey(sk)
    os.makedirs(os.path.dirname(key_path), mode=0o700, exist_ok=True)
    sk = secrets.token_bytes(32)
    fd = os.open(key_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        f.write(sk.hex() + "\n")
    return sk, pubkey_from_seckey(sk)


def recv_exact(sock: socket.socket, n: int) -> bytes:
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise ConnectionError(f"EOF after {len(buf)}/{n} bytes")
        buf.extend(chunk)
    return bytes(buf)


def connect_authenticated(
    host: str, port: int, sk: bytes, timeout: float = 5.0, retries: int = 4
) -> socket.socket:
    last_err: Exception | None = None
    for attempt in range(retries):
        s: socket.socket | None = None
        try:
            s = socket.create_connection((host, port), timeout=timeout)
            s.settimeout(timeout)
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            hello = recv_exact(s, 40)
            if hello[:8] != b"SILOAUTH":
                raise RuntimeError(f"Unexpected hello magic: {hello[:8]!r}")
            challenge = hello[8:40]
            sig = bip340_sign(sk, challenge)
            s.sendall(sig)
            resp = b""
            while b"\n" not in resp and len(resp) < 64:
                chunk = s.recv(64)
                if not chunk:
                    break
                resp += chunk
            if not resp.startswith(b"AUTH OK"):
                raise PermissionError(f"BPI-R4 auth rejected: {resp!r}")
            return s
        except PermissionError:
            if s is not None:
                s.close()
            raise
        except (TimeoutError, ConnectionError, OSError) as exc:
            if s is not None:
                s.close()
            last_err = exc
            if attempt + 1 < retries:
                time.sleep(0.25 * (attempt + 1))
    assert last_err is not None
    raise last_err


def upload_signed_ota(
    host: str,
    port: int,
    sk: bytes,
    img: bytes,
    chunk_size: int = 1360,
    pace_ms: float = 1.5,
    tamper_sig: bool = False,
    resp_timeout: float = 30.0,
) -> str:
    digest = hashlib.sha256(img).digest()
    sig = bip340_sign(sk, digest)
    if tamper_sig:
        sig = bytes([sig[0] ^ 0x01]) + sig[1:]
    s = connect_authenticated(host, port, sk)
    try:
        s.settimeout(resp_timeout)
        hdr = b"GO" + struct.pack("<I", len(img)) + sig
        s.sendall(hdr)
        if pace_ms > 0:
            time.sleep(pace_ms / 1000.0)
        off = 0
        while off < len(img):
            s.sendall(img[off : off + chunk_size])
            off += chunk_size
            if pace_ms > 0 and off < len(img):
                time.sleep(pace_ms / 1000.0)
        resp = b""
        while b"\n" not in resp and len(resp) < 256:
            c = s.recv(256)
            if not c:
                break
            resp += c
        return resp.decode("utf-8", errors="replace")
    finally:
        s.close()


def send_simple_cmd(
    host: str, port: int, sk: bytes, cmd: bytes, timeout: float = 10.0, retries: int = 4
) -> str:
    s = connect_authenticated(host, port, sk, timeout=min(timeout, 5.0), retries=retries)
    try:
        s.settimeout(timeout)
        s.sendall(cmd)
        chunks = []
        while True:
            c = s.recv(4096)
            if not c:
                break
            chunks.append(c)
            c_strip = cmd.strip()
            if (
                b"\n" in c
                and c_strip not in (b"GL", b"DIAG", b"PEERS", b"NIC", b"PCI", b"ROUTER STATUS", b"ROUTER JSON")
                and not c_strip.startswith(b"SFPPHY")
            ):
                break
        return b"".join(chunks).decode("utf-8", errors="replace")
    finally:
        s.close()


def build_policy_cmd(
    mgmt: int | None = None, wan: int | None = None, wifi7: int | None = None
) -> bytes:
    parts = ["OP"]
    if mgmt is not None:
        parts.append(f"mgmt={1 if mgmt else 0}")
    if wan is not None:
        parts.append(f"wan={1 if wan else 0}")
    if wifi7 is not None:
        parts.append(f"wifi7={1 if wifi7 else 0}")
    return " ".join(parts).encode("ascii")


def parse_ota_status(raw: str) -> dict:
    return json.loads(raw.strip())


def run_upgrade(
    host: str,
    port: int,
    sk: bytes,
    image_path: str,
    chunk_size: int = 1360,
    pace_ms: float = 1.5,
    no_reboot: bool = False,
    no_wait: bool = False,
    commit_now: bool = False,
    wait_timeout: float = 120.0,
    allow_raw: bool = False,
) -> int:
    img = open(image_path, "rb").read()
    if len(img) < 64:
        raise SystemExit(f"upgrade: image too small ({len(img)} B)")
    magic = struct.unpack_from(">I", img, 0)[0]
    if not allow_raw and magic != FDT_MAGIC:
        raise SystemExit(
            f"upgrade: {image_path} is not a FIT (.itb) image (magic=0x{magic:08x}, expected 0x{FDT_MAGIC:08x}; pass --allow-raw to override)"
        )

    pre = parse_ota_status(send_simple_cmd(host, port, sk, b"OS"))
    prev_slot = pre.get("slot", "A")
    target_slot = pre.get("inactive_slot", "B" if prev_slot == "A" else "A")
    print(f"[1/4] Pre-upgrade: slot={prev_slot} target={target_slot} state={pre.get('upgrade_state')}")

    t0 = time.monotonic()
    go_resp = upload_signed_ota(host, port, sk, img, chunk_size=chunk_size, pace_ms=pace_ms, resp_timeout=60.0)
    print(f"[2/4] Staged {len(img)} B in {time.monotonic() - t0:.2f}s -> {go_resp.strip()}")
    if not go_resp.startswith("OTA OK"):
        return 1

    ga_cmd = b"GA NOREBOOT" if no_reboot else b"GA"
    ga_resp = send_simple_cmd(host, port, sk, ga_cmd, timeout=60.0)
    print(f"[3/4] Apply ({ga_cmd.decode()}) -> {ga_resp.strip()}")
    if not ga_resp.startswith("OTA APPLY OK"):
        return 1

    if no_reboot or no_wait:
        return 0

    print(f"[4/4] Waiting for BPI-R4 to reboot into Slot {target_slot} (timeout={int(wait_timeout)}s)...")
    time.sleep(3.0)
    deadline = time.monotonic() + wait_timeout
    last_st: dict | None = None
    while time.monotonic() < deadline:
        try:
            st = parse_ota_status(send_simple_cmd(host, port, sk, b"OS", timeout=3.0, retries=1))
            last_st = st
            slot = st.get("slot")
            state = st.get("upgrade_state")
            if slot == target_slot:
                if state == "COMMITTED":
                    print(f"UPGRADE COMPLETE: slot={slot} state=COMMITTED boot_count={st.get('boot_count')}")
                    return 0
                if commit_now:
                    oc_resp = send_simple_cmd(host, port, sk, b"OC")
                    print(f"Manual commit -> {oc_resp.strip()}")
                    if oc_resp.startswith("OTA COMMIT OK"):
                        st2 = parse_ota_status(send_simple_cmd(host, port, sk, b"OS"))
                        print(f"UPGRADE COMPLETE: slot={st2.get('slot')} state={st2.get('upgrade_state')}")
                        return 0
                    return 1
            elif slot == prev_slot and state == "ROLLED_BACK":
                print(
                    f"UPGRADE ROLLED BACK: slot={slot} reason={st.get('rollback_reason')!r}",
                    file=sys.stderr,
                )
                return 1
        except Exception:
            pass
        time.sleep(2.0)

    print(f"UPGRADE TIMEOUT waiting for Slot {target_slot} commit (last={last_st})", file=sys.stderr)
    return 1


def _run_wire_selftest(sk: bytes, pk: bytes) -> None:
    """Loopback test verifying OS/OP/GO/GA/OC/OR wire framing & BIP-340 challenge-response."""
    assert build_policy_cmd() == b"OP"
    assert build_policy_cmd(mgmt=1, wan=0, wifi7=1) == b"OP mgmt=1 wan=0 wifi7=1"
    assert build_policy_cmd(wan=1) == b"OP wan=1"

    state = {
        "slot": "A",
        "inactive_slot": "B",
        "upgrade_state": "COMMITTED",
        "upgrade_pending": False,
        "boot_count": 0,
        "min_rev": 1,
        "wdt_armed": True,
        "rollback_reason": "",
        "ota_ready": False,
        "ota_len": 0,
        "policy": {"eth": True, "mgmt": False, "wan": False, "wifi7": False, "commit_delay_ms": 30000, "rollback_grace_ms": 90000},
    }
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", 0))
    port = srv.getsockname()[1]
    srv.listen(8)
    stop = threading.Event()

    def serve() -> None:
        srv.settimeout(0.2)
        while not stop.is_set():
            try:
                conn, _ = srv.accept()
            except TimeoutError:
                continue
            with conn:
                conn.settimeout(2.0)
                ch = secrets.token_bytes(32)
                conn.sendall(b"SILOAUTH" + ch)
                sig = recv_exact(conn, 64)
                if not bip340_verify(sig, ch, pk):
                    conn.sendall(b"AUTH ERR\n")
                    continue
                conn.sendall(b"AUTH OK\n")
                first = conn.recv(4096)
                if first.startswith(b"OS"):
                    conn.sendall((json.dumps(state) + "\n").encode("utf-8"))
                elif first.startswith(b"OP"):
                    for tok in first.decode("ascii").split()[1:]:
                        k, v = tok.split("=", 1)
                        state["policy"][k] = (v == "1")
                    p = state["policy"]
                    conn.sendall(
                        f"OTA POLICY OK eth=1 mgmt={int(p['mgmt'])} wan={int(p['wan'])} wifi7={int(p['wifi7'])}\n".encode("ascii")
                    )
                elif first.startswith(b"GO"):
                    while len(first) < 70:
                        first += conn.recv(4096)
                    ln = struct.unpack_from("<I", first, 2)[0]
                    osig = first[6:70]
                    buf = bytearray(first[70:])
                    while len(buf) < ln:
                        buf.extend(conn.recv(4096))
                    ok = bip340_verify(osig, hashlib.sha256(bytes(buf[:ln])).digest(), pk)
                    if ok:
                        state["ota_ready"] = True
                        state["ota_len"] = ln
                        conn.sendall(f"OTA OK {ln}\n".encode("ascii"))
                    else:
                        conn.sendall(b"OTA ERR sig\n")
                elif first.startswith(b"GA"):
                    state["slot"], state["inactive_slot"] = state["inactive_slot"], state["slot"]
                    state["upgrade_state"] = "PENDING"
                    state["upgrade_pending"] = True
                    conn.sendall(f"OTA APPLY OK slot={state['slot']} len={state['ota_len']}\n".encode("ascii"))
                elif first.startswith(b"OC"):
                    state["upgrade_state"] = "COMMITTED"
                    state["upgrade_pending"] = False
                    conn.sendall(f"OTA COMMIT OK slot={state['slot']}\n".encode("ascii"))
                elif first.startswith(b"OR"):
                    state["slot"], state["inactive_slot"] = state["inactive_slot"], state["slot"]
                    state["upgrade_state"] = "ROLLED_BACK"
                    state["rollback_reason"] = "MANUAL"
                    conn.sendall(f"OTA ROLLBACK OK slot={state['slot']}\n".encode("ascii"))

    th = threading.Thread(target=serve, daemon=True)
    th.start()
    try:
        st0 = parse_ota_status(send_simple_cmd("127.0.0.1", port, sk, b"OS"))
        assert st0["slot"] == "A" and st0["upgrade_state"] == "COMMITTED"
        pol = send_simple_cmd("127.0.0.1", port, sk, build_policy_cmd(mgmt=1, wan=1, wifi7=0))
        assert pol.strip() == "OTA POLICY OK eth=1 mgmt=1 wan=1 wifi7=0"
        fake_fit = struct.pack(">I", FDT_MAGIC) + b"\x00" * 2044
        assert upload_signed_ota("127.0.0.1", port, sk, fake_fit, pace_ms=0.0, tamper_sig=True).startswith("OTA ERR sig")
        assert upload_signed_ota("127.0.0.1", port, sk, fake_fit, pace_ms=0.0).strip() == "OTA OK 2048"
        assert send_simple_cmd("127.0.0.1", port, sk, b"GA NOREBOOT").strip() == "OTA APPLY OK slot=B len=2048"
        assert send_simple_cmd("127.0.0.1", port, sk, b"OC").strip() == "OTA COMMIT OK slot=B"
        assert send_simple_cmd("127.0.0.1", port, sk, b"OR NOREBOOT").strip() == "OTA ROLLBACK OK slot=A"
    finally:
        stop.set()
        th.join(timeout=2.0)
        srv.close()


def main() -> int:
    ap = argparse.ArgumentParser(description="BPI-R4 Silo EL2 authenticated :5112 tool")
    ap.add_argument("--key", default=DEFAULT_KEY_PATH)
    ap.add_argument("--host", default=DEFAULT_HOST)
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("keygen", help="Ensure ~/.config/silo/bpi-r4.key exists and print pubkey")
    sub.add_parser("self-test", help="Verify BIP-340 sign/verify and A/B OTA wire commands")
    sub.add_parser("status", help="Fetch live JSON telemetry (GS)")
    sub.add_parser("logs", help="Fetch virtual UART boot log (GL)")
    sub.add_parser("router", help="Fetch Router.statusLine (J)")
    sub.add_parser("reboot", help="Send authenticated PSCI reboot (RB)")
    sub.add_parser("ota-status", help="Fetch A/B upgrade lifecycle JSON (OS)")
    sub.add_parser("commit", help="Manually commit active/pending slot (OC)")
    p_rb = sub.add_parser("rollback", help="Roll back to previous slot (OR)")
    p_rb.add_argument("--no-reboot", action="store_true", help="Flip UbootEnv without PSCI reboot (OR NOREBOOT)")
    p_pol = sub.add_parser("ota-policy", help="Query or update UpgradeHealthPolicy (OP)")
    p_pol.add_argument("--mgmt", type=int, choices=(0, 1), default=None)
    p_pol.add_argument("--wan", type=int, choices=(0, 1), default=None)
    p_pol.add_argument("--wifi7", type=int, choices=(0, 1), default=None)
    p_ota = sub.add_parser("ota", help="Stage signed image in RAM over :5112 (GO)")
    p_ota.add_argument("image")
    p_ota.add_argument("--chunk-size", type=int, default=1360)
    p_ota.add_argument("--pace-ms", type=float, default=1.5)
    p_ota.add_argument("--tamper-sig", action="store_true", help="Flip 1 bit of signature (negative test)")
    p_ota.add_argument("--timeout", type=float, default=30.0)
    p_upg = sub.add_parser("upgrade", help="Full A/B upgrade: sign -> GO -> GA -> wait -> verify commit")
    p_upg.add_argument("image", help="Path to FIT image (e.g. build/silo-bpi-r4.itb)")
    p_upg.add_argument("--chunk-size", type=int, default=1360)
    p_upg.add_argument("--pace-ms", type=float, default=1.5)
    p_upg.add_argument("--no-reboot", action="store_true", help="Apply to inactive eMMC slot without rebooting")
    p_upg.add_argument("--no-wait", action="store_true", help="Do not wait for post-reboot commit")
    p_upg.add_argument("--commit-now", action="store_true", help="Send OC immediately once new slot boots")
    p_upg.add_argument("--wait-timeout", type=float, default=120.0)
    p_upg.add_argument("--allow-raw", action="store_true", help="Allow non-FIT image")
    p_sign = sub.add_parser("sign-challenge", help="Sign 32-byte hex challenge (used by DeskPilot)")
    p_sign.add_argument("challenge_hex")
    p_cmd = sub.add_parser("cmd", help="Send a raw authenticated command")
    p_cmd.add_argument("raw_cmd")
    p_cmd.add_argument("--timeout", type=float, default=15.0)
    args = ap.parse_args()

    sk, pk = ensure_keypair(args.key)
    if args.cmd == "keygen":
        print(f"KEY_PATH={args.key}")
        print(f"PUBKEY_HEX={pk.hex()}")
        return 0
    if args.cmd == "self-test":
        msg = hashlib.sha256(b"silo-bpi-r4-auth-test").digest()
        sig = bip340_sign(sk, msg)
        assert bip340_verify(sig, msg, pk), "valid sig failed"
        bad = bytes([sig[0] ^ 1]) + sig[1:]
        assert not bip340_verify(bad, msg, pk), "tampered sig accepted"
        _run_wire_selftest(sk, pk)
        print(f"BIP-340 + A/B OTA wire self-test: PASS (pubkey={pk.hex()[:16]}...)")
        return 0
    if args.cmd == "sign-challenge":
        ch = bytes.fromhex(args.challenge_hex.strip())
        print(bip340_sign(sk, ch).hex())
        return 0

    if args.cmd == "ota":
        img = open(args.image, "rb").read()
        resp = upload_signed_ota(
            args.host,
            args.port,
            sk,
            img,
            chunk_size=args.chunk_size,
            pace_ms=args.pace_ms,
            tamper_sig=args.tamper_sig,
            resp_timeout=args.timeout,
        )
        print(resp, end="")
        return 0 if (resp.startswith("OTA OK") or (args.tamper_sig and resp.startswith("OTA ERR sig"))) else 1

    if args.cmd == "status":
        print(send_simple_cmd(args.host, args.port, sk, b"GS"), end="")
        return 0
    if args.cmd == "cmd":
        print(send_simple_cmd(args.host, args.port, sk, args.raw_cmd.encode(), timeout=args.timeout), end="")
        return 0
    if args.cmd == "ota-status":
        print(send_simple_cmd(args.host, args.port, sk, b"OS"), end="")
        return 0
    if args.cmd == "commit":
        resp = send_simple_cmd(args.host, args.port, sk, b"OC")
        print(resp, end="")
        return 0 if resp.startswith("OTA COMMIT OK") else 1
    if args.cmd == "rollback":
        cmd = b"OR NOREBOOT" if args.no_reboot else b"OR"
        resp = send_simple_cmd(args.host, args.port, sk, cmd)
        print(resp, end="")
        return 0 if resp.startswith("OTA ROLLBACK OK") else 1
    if args.cmd == "ota-policy":
        cmd = build_policy_cmd(args.mgmt, args.wan, args.wifi7)
        resp = send_simple_cmd(args.host, args.port, sk, cmd)
        print(resp, end="")
        return 0 if resp.startswith("OTA POLICY OK") else 1
    if args.cmd == "upgrade":
        return run_upgrade(
            args.host,
            args.port,
            sk,
            args.image,
            chunk_size=args.chunk_size,
            pace_ms=args.pace_ms,
            no_reboot=args.no_reboot,
            no_wait=args.no_wait,
            commit_now=args.commit_now,
            wait_timeout=args.wait_timeout,
            allow_raw=args.allow_raw,
        )

    s = connect_authenticated(args.host, args.port, sk)
    try:
        if args.cmd == "logs":
            s.sendall(b"GL")
            chunks = []
            while True:
                c = s.recv(4096)
                if not c:
                    break
                chunks.append(c)
            print(b"".join(chunks).decode("utf-8", errors="replace"), end="")
        elif args.cmd == "router":
            s.sendall(b"J")
            print(s.recv(4096).decode("utf-8", errors="replace"), end="")
        elif args.cmd == "reboot":
            s.sendall(b"RB")
            print(s.recv(1024).decode("utf-8", errors="replace"), end="")
    finally:
        s.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
