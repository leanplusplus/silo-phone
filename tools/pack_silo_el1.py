#!/usr/bin/env python3
"""Pack a freestanding ARM64 EL1 binary with a canonical SILO_MANIFEST TLV into a SILOEL1F image."""

import argparse
import struct
import sys

SILO_EL1F_MAGIC = 0x46314C454F4C4953  # "SILOEL1F" LE
WINNOW_TAG_MAGIC = 0x3130574F4E4E4957  # "WINNOW01" LE
WX_META_MAGIC = 0x58574C53  # "SLWX" LE (4 KiB W^X segment bounds in hdr[40..56])
MANIFEST_MAGIC = b"SLMN0001"
MANIFEST_VERSION = 1
TLV_TYPE_APP_ID = 0x0001
TLV_TYPE_USES = 0x0002
TLV_TYPE_SIG = 0x0003         # 32-byte keyed BLAKE3-256 signature over el1_bin + preceding manifest bytes
TLV_TYPE_WHIR_PROOF = 0x0004  # WHIR ManifestV2 proof hook payload

# Spec-exact BLAKE3-256 constants (matches SiloNet/Sdv2Auth.lean bit-for-bit)
_B3_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
_B3_MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_B3_MASK32 = 0xFFFFFFFF
_B3_CHUNK_START = 1
_B3_CHUNK_END = 2
_B3_PARENT = 4
_B3_ROOT = 8
_B3_KEYED_HASH = 16


def _b3_rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & _B3_MASK32


def _b3_g(s: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & _B3_MASK32
    s[d] = _b3_rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _B3_MASK32
    s[b] = _b3_rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _B3_MASK32
    s[d] = _b3_rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _B3_MASK32
    s[b] = _b3_rotr(s[b] ^ s[c], 7)


def _b3_compress(cv: list[int], block_bytes: bytes, counter: int, block_len: int, flags: int) -> list[int]:
    m = list(struct.unpack("<16I", block_bytes.ljust(64, b"\x00")))
    s = list(cv) + list(_B3_IV[:4]) + [counter & _B3_MASK32, (counter >> 32) & _B3_MASK32, block_len, flags]
    for r in range(7):
        _b3_g(s, 0, 4,  8, 12, m[0],  m[1])
        _b3_g(s, 1, 5,  9, 13, m[2],  m[3])
        _b3_g(s, 2, 6, 10, 14, m[4],  m[5])
        _b3_g(s, 3, 7, 11, 15, m[6],  m[7])
        _b3_g(s, 0, 5, 10, 15, m[8],  m[9])
        _b3_g(s, 1, 6, 11, 12, m[10], m[11])
        _b3_g(s, 2, 7,  8, 13, m[12], m[13])
        _b3_g(s, 3, 4,  9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in _B3_MSG_PERM]
    return [s[i] ^ s[i + 8] for i in range(8)]


def _blake3_core(base_cv: list[int], base_flags: int, data: bytes) -> bytes:
    def chunk_out(chunk: bytes, counter: int):
        cv = list(base_cv)
        if not chunk:
            return (cv, b"", counter, 0, base_flags | _B3_CHUNK_START | _B3_CHUNK_END)
        n_blks = (len(chunk) + 63) // 64
        for i in range(n_blks):
            blk = chunk[i * 64 : (i + 1) * 64]
            fl = base_flags | (_B3_CHUNK_START if i == 0 else 0)
            if i == n_blks - 1:
                return (cv, blk, counter, len(blk), fl | _B3_CHUNK_END)
            cv = _b3_compress(cv, blk, counter, len(blk), fl)

    def parent_out(left_cv: list[int], right_cv: list[int]):
        blk = struct.pack("<8I8I", *left_cv, *right_cv)
        return (list(base_cv), blk, 0, 64, base_flags | _B3_PARENT)

    def chaining(out) -> list[int]:
        cv, blk, ctr, blen, fl = out
        return _b3_compress(cv, blk, ctr, blen, fl)

    def root_bytes(out) -> bytes:
        cv, blk, ctr, blen, fl = out
        return struct.pack("<8I", *_b3_compress(cv, blk, ctr, blen, fl | _B3_ROOT))

    if len(data) <= 1024:
        return root_bytes(chunk_out(data, 0))
    stack: list[list[int]] = []
    pos = 0
    chunk_idx = 0
    while pos < len(data):
        chunk = data[pos : pos + 1024]
        pos += len(chunk)
        out = chunk_out(chunk, chunk_idx)
        if pos == len(data):
            while stack:
                out = parent_out(stack.pop(), chaining(out))
            return root_bytes(out)
        new_cv = chaining(out)
        total = chunk_idx + 1
        while (total & 1) == 0:
            new_cv = chaining(parent_out(stack.pop(), new_cv))
            total >>= 1
        stack.append(new_cv)
        chunk_idx += 1
    raise AssertionError("unreachable")


def blake3_hash256(data: bytes) -> bytes:
    return _blake3_core(list(_B3_IV), 0, data)


def blake3_keyed_hash256(key32: bytes, data: bytes) -> bytes:
    if len(key32) != 32:
        raise ValueError(f"BLAKE3 key must be 32 bytes, got {len(key32)}")
    return _blake3_core(list(struct.unpack("<8I", key32)), _B3_KEYED_HASH, data)

CAP_BITS = {
    "auth": 0,
    "auth.session": 0,
    "auth.signIn": 0,
    "keychain": 2,
    "keychain.get": 2,
    "keychain.set": 2,
    "keychain.add": 2,
    "keychain.delete": 2,
    "keychain.clear": 2,
    "keychain.protect": 2,
    "keychain.attributes": 2,
    "key": 3,
    "key.create": 3,
    "key.public": 3,
    "key.publicKey": 3,
    "key.agree": 3,
    "key.sign": 3,
    "key.delete": 3,
    "key.info": 3,
    "http.get": 4,
    "http.request": 5,
    "ble": 6,
    "ble.state": 6,
    "ble.scan": 6,
    "ble.connect": 6,
    "ble.subscribe": 6,
    "ble.write": 6,
    "ble.read": 6,
    "ble.close": 6,
    "random.bytes": 7,
    "clock.now": 8,
    "timezone": 9,
    "clock.timezone": 9,
    "audio": 10,
    "audio.open": 10,
    "audio.setRoute": 10,
    "audio.setGain": 10,
    "audio.close": 10,
    "camera": 11,
    "camera.list": 11,
    "camera.open": 11,
    "camera.acquireFrame": 11,
    "camera.releaseFrame": 11,
    "camera.captureStill": 11,
    "camera.close": 11,
    "fb.flip": 12,
    "device": 13,
    "conditions": 14,
    "appearance": 15,
    "build": 16,
    "clipboard": 17,
    "document": 18,
    "mac": 19,
    "pick": 20,
    "calendar": 21,
    "documents": 22,
    "paths": 23,
    "exclude-from-backup": 24,
    "app": 25,
    "open": 26,
    "bgtask": 27,
    "cloudkit": 28,
    "push": 29,
    "enclave": 30,
    "enclave.seal": 30,
    "enclave.unseal": 30,
    "bitcoin": 48,
    "bitcoin.info": 48,
    "bitcoin.create": 48,
    "bitcoin.import": 48,
    "bitcoin.showWords": 48,
    "bitcoin.erase": 48,
    "bitcoin.sign": 48,
    "bitcoin.result": 48,
    "bitcoin.payIntent": 48,
}


def cap_mask_from_uses(uses: list[str]) -> int:
    mask = 0
    for u in uses:
        if u == "http.*":
            mask |= (1 << 4) | (1 << 5)
        elif u == "clock.*":
            mask |= (1 << 8) | (1 << 9)
        elif u.endswith(".*"):
            fam = u[:-2]
            bit = CAP_BITS.get(fam)
            if bit is not None:
                mask |= 1 << bit
        else:
            bit = CAP_BITS.get(u)
            if bit is not None:
                mask |= 1 << bit
    return mask


def encode_tlv(ty: int, payload: bytes) -> bytes:
    return struct.pack("<HH", ty, len(payload)) + payload


def encode_manifest(
    app_id: str,
    uses: list[str],
    *,
    el1_bin: bytes = b"",
    blake3_key: bytes | None = None,
    whir_proof: bytes | None = None,
) -> bytes:
    app_bytes = app_id.encode("utf-8")
    if not app_bytes or len(app_bytes) > 0xFFFF:
        raise ValueError(f"Invalid app_id: {app_id!r}")
    mask = cap_mask_from_uses(uses)
    flags = mask & 0xFFFFFFFF
    tlv_payload = bytearray(encode_tlv(TLV_TYPE_APP_ID, app_bytes))
    tlv_count = 1
    for u in uses:
        tlv_payload += encode_tlv(TLV_TYPE_USES, u.encode("utf-8"))
        tlv_count += 1
    if whir_proof is not None:
        tlv_payload += encode_tlv(TLV_TYPE_WHIR_PROOF, whir_proof)
        tlv_count += 1
    sig_extra = (4 + 32) if blake3_key is not None else 0
    if blake3_key is not None:
        tlv_count += 1
    total_len = 32 + len(tlv_payload) + sig_extra
    hdr = (
        MANIFEST_MAGIC
        + struct.pack(
            "<IIQIHH",
            MANIFEST_VERSION,
            total_len,
            mask,
            flags,
            len(app_bytes),
            tlv_count,
        )
    )
    assert len(hdr) == 32
    prefix = el1_bin + bytes(hdr) + bytes(tlv_payload)
    if blake3_key is not None:
        sig32 = blake3_keyed_hash256(blake3_key, prefix)
        tlv_payload += encode_tlv(TLV_TYPE_SIG, sig32)
    return bytes(hdr) + bytes(tlv_payload)


def fnv1a64(data: bytes) -> int:
    h = 14695981039346656037
    mask = 0xFFFFFFFFFFFFFFFF
    for b in data:
        h ^= b
        h = (h * 1099511628211) & mask
    return h


def extract_elf_wx_bounds(elf_path: str) -> tuple[int, int, int]:
    """Extract 4 KiB-aligned (rx_end, ro_end, rw_end) offsets from a freestanding PIE EL1 ELF."""
    elf = open(elf_path, "rb").read()
    e_shoff, = struct.unpack_from("<Q", elf, 40)
    e_shentsize, e_shnum = struct.unpack_from("<HH", elf, 58)
    secs = [struct.unpack_from("<IIQQQQIIQQ", elf, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    syms: dict[str, int] = {}
    for s in secs:
        if s[1] == 2:  # SHT_SYMTAB
            st = secs[s[6]][4]
            for o in range(s[4], s[4] + s[5], s[9]):
                sn, _, _, shndx, sval, _ = struct.unpack_from("<IBBHQQ", elf, o)
                if shndx != 0 and sn != 0:
                    nm = elf[st + sn:elf.index(b"\x00", st + sn)].decode("utf-8", "replace")
                    if nm.startswith("_el1_"):
                        syms[nm] = sval
    if "_el1_rx_end" in syms and "_el1_ro_end" in syms and "_el1_rw_end" in syms:
        rx_end, ro_end, rw_end = syms["_el1_rx_end"], syms["_el1_ro_end"], syms["_el1_rw_end"]
    elif "_el1_text_end" in syms and "_el1_data_start" in syms and "_el1_bss_end" in syms:
        rx_end, ro_end, rw_end = syms["_el1_text_end"], syms["_el1_data_start"], syms["_el1_bss_end"]
    elif "_el1_bss_start" in syms and "_el1_bss_end" in syms:
        bss_page = syms["_el1_bss_start"] & ~0xFFF
        rx_end = bss_page
        ro_end = bss_page
        rw_end = (syms["_el1_bss_end"] + 0xFFF) & ~0xFFF
    else:
        raise ValueError(f"Could not find W^X segment symbols in {elf_path}")
    for lbl, v in [("rx_end", rx_end), ("ro_end", ro_end), ("rw_end", rw_end)]:
        if (v & 0xFFF) != 0:
            raise ValueError(f"{elf_path}: {lbl}=0x{v:x} is not 4 KiB aligned")
    if not (0 < rx_end <= ro_end <= rw_end):
        raise ValueError(f"{elf_path}: invalid W^X bounds rx=0x{rx_end:x} ro=0x{ro_end:x} rw=0x{rw_end:x}")
    return rx_end, ro_end, rw_end


def run_self_test() -> int:
    assert blake3_hash256(b"").hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    assert blake3_hash256(b"abc").hex() == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
    b1025 = bytes((i % 251) for i in range(1025))
    assert blake3_hash256(b1025).hex() == "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
    key = bytes(range(32))
    assert blake3_keyed_hash256(key, b"abc").hex() == "6da54495d8152f2bcba87bd7282df70901cdb66b4448ed5f4c7bd2852b8b5532"
    assert blake3_keyed_hash256(key, b1025).hex() == "82223147a9b804a0c3f9a921b8d8aee250d1a51bb76be72152e6d5e8f27349b3"
    el1_bin = bytes.fromhex("14000000deadbeef")
    whir_hook = bytes.fromhex("5748495201020304")
    man = encode_manifest("silo.net.dns", [], el1_bin=el1_bin, blake3_key=key, whir_proof=whir_hook)
    mag, ver, tlen, _, _, _, tcnt = struct.unpack_from("<8sIIQIHH", man, 0)
    assert mag == MANIFEST_MAGIC and ver == 1 and tlen == len(man) and tcnt == 3
    # Verify trailing TLV_TYPE_SIG matches blake3_keyed_hash256(key, el1_bin + man[:-36])
    sig_ty, sig_len = struct.unpack_from("<HH", man, len(man) - 36)
    assert sig_ty == TLV_TYPE_SIG and sig_len == 32
    assert man[-32:] == blake3_keyed_hash256(key, el1_bin + man[:-36])
    print("pack_silo_el1.py --self-test: PASS (BLAKE3-256 KATs, TLV_TYPE_SIG, TLV_TYPE_WHIR_PROOF)")
    return 0


def main() -> int:
    if "--self-test" in sys.argv[1:]:
        return run_self_test()
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True, help="Input raw EL1 binary")
    ap.add_argument("--out", required=True, help="Output SILOEL1F image")
    ap.add_argument("--elf", default="", help="Optional ELF to embed 4 KiB W^X segment bounds")
    ap.add_argument("--app-id", default="", help="App ID for SILO_MANIFEST TLV")
    ap.add_argument("--uses", default="", help="Comma-separated capability uses")
    ap.add_argument("--blake3-key", default="", help="Optional 64-hex 32-byte key to append TLV_TYPE_SIG (0x0003)")
    ap.add_argument("--whir-proof", default="", help="Optional path to WHIR ManifestV2 proof payload for TLV_TYPE_WHIR_PROOF (0x0004)")
    ap.add_argument("--tag", default="", help="Optional tag (e.g. WINNOW01)")
    ap.add_argument("--max-bytes", type=int, default=0x00380000, help="Max payload bytes")
    ap.add_argument("--self-test", action="store_true", help="Run offline BLAKE3 & TLV self-test")
    args = ap.parse_args()

    el1_bin = open(args.bin, "rb").read()
    if not el1_bin:
        sys.stderr.write(f"Empty input binary: {args.bin}\n")
        return 1

    b3_key = None
    if args.blake3_key:
        b3_key = bytes.fromhex(args.blake3_key.strip())
        if len(b3_key) != 32:
            raise ValueError(f"--blake3-key must be 32 bytes (64 hex chars), got {len(b3_key)}")
    whir_bytes = open(args.whir_proof, "rb").read() if args.whir_proof else None

    tlv = b""
    man_off = 0
    man_len = 0
    if args.app_id:
        uses = [u.strip() for u in args.uses.split(",") if u.strip()]
        tlv = encode_manifest(args.app_id, uses, el1_bin=el1_bin, blake3_key=b3_key, whir_proof=whir_bytes)
        man_off = len(el1_bin)
        man_len = len(tlv)
    elif b3_key is not None or whir_bytes is not None:
        sys.stderr.write("--blake3-key / --whir-proof require --app-id\n")
        return 1

    payload = el1_bin + tlv
    if len(payload) > args.max_bytes:
        sys.stderr.write(f"Payload too large: {len(payload)} > {args.max_bytes}\n")
        return 1

    tag_val = 0
    if args.tag == "WINNOW01":
        tag_val = WINNOW_TAG_MAGIC
    elif args.tag:
        b = args.tag.encode("ascii")
        if len(b) > 8:
            raise ValueError("tag > 8 bytes")
        tag_val = int.from_bytes(b.ljust(8, b"\x00"), "little")

    if args.elf:
        rx_end, ro_end, rw_end = extract_elf_wx_bounds(args.elf)
        tail24 = struct.pack("<IIII8s", WX_META_MAGIC, rx_end, ro_end, rw_end, b"\x00" * 8)
    else:
        rx_end = ro_end = rw_end = 0
        tail24 = b"\x00" * 24

    h = fnv1a64(payload)
    hdr = struct.pack(
        "<QQQQII24s",
        SILO_EL1F_MAGIC,
        len(payload),
        h,
        tag_val,
        man_off,
        man_len,
        tail24,
    )
    assert len(hdr) == 64
    open(args.out, "wb").write(hdr + payload)
    wx_str = f" wx=0x{rx_end:x}/0x{ro_end:x}/0x{rw_end:x}" if args.elf else ""
    sig_str = " b3sig=YES" if b3_key is not None else ""
    whir_str = f" whir={len(whir_bytes)}B" if whir_bytes is not None else ""
    print(
        f"Wrote {args.out} ({64 + len(payload)} B, bin={len(el1_bin)} B, "
        f"manifest={man_len} B, app={args.app_id or 'none'}, fnv1a64=0x{h:016x}{wx_str}{sig_str}{whir_str})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
