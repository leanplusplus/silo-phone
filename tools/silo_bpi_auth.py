#!/usr/bin/env python3
"""BIP-340 secp256k1 Schnorr authentication & :5112 remote-control client for BPI-R4 Silo EL2.

Pure Python stdlib (no external crypto packages required).
Keypair stored at ~/.config/silo/bpi-r4.key (32-byte hex secret, mode 0600).
"""
from __future__ import annotations

import argparse
import hashlib
import os
import secrets
import socket
import struct
import sys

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


def connect_authenticated(host: str, port: int, sk: bytes, timeout: float = 5.0) -> socket.socket:
    s = socket.create_connection((host, port), timeout=timeout)
    s.settimeout(timeout)
    hello = recv_exact(s, 40)
    if hello[:8] != b"SILOAUTH":
        s.close()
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
        s.close()
        raise PermissionError(f"BPI-R4 auth rejected: {resp!r}")
    return s


def main() -> int:
    ap = argparse.ArgumentParser(description="BPI-R4 Silo EL2 authenticated :5112 tool")
    ap.add_argument("--key", default=DEFAULT_KEY_PATH)
    ap.add_argument("--host", default=DEFAULT_HOST)
    ap.add_argument("--port", type=int, default=DEFAULT_PORT)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("keygen", help="Ensure ~/.config/silo/bpi-r4.key exists and print pubkey")
    sub.add_parser("self-test", help="Verify BIP-340 sign/verify roundtrip")
    sub.add_parser("status", help="Fetch live JSON telemetry (GS)")
    sub.add_parser("logs", help="Fetch virtual UART boot log (GL)")
    sub.add_parser("router", help="Fetch Router.statusLine (J)")
    sub.add_parser("reboot", help="Send authenticated PSCI reboot (RB)")
    p_ota = sub.add_parser("ota", help="Upload signed silo-bpi-r4.Image over :5112")
    p_ota.add_argument("image")
    p_sign = sub.add_parser("sign-challenge", help="Sign 32-byte hex challenge (used by DeskPilot)")
    p_sign.add_argument("challenge_hex")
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
        print(f"BIP-340 self-test: PASS (pubkey={pk.hex()[:16]}...)")
        return 0
    if args.cmd == "sign-challenge":
        ch = bytes.fromhex(args.challenge_hex.strip())
        print(bip340_sign(sk, ch).hex())
        return 0

    s = connect_authenticated(args.host, args.port, sk)
    try:
        if args.cmd == "status":
            s.sendall(b"GS")
            print(s.recv(4096).decode("utf-8", errors="replace"), end="")
        elif args.cmd == "logs":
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
        elif args.cmd == "ota":
            img = open(args.image, "rb").read()
            digest = hashlib.sha256(img).digest()
            sig = bip340_sign(sk, digest)
            s.sendall(b"GO" + struct.pack("<I", len(img)) + sig)
            s.sendall(img)
            print(s.recv(1024).decode("utf-8", errors="replace"), end="")
    finally:
        s.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
