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


def encode_manifest(app_id: str, uses: list[str]) -> bytes:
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
    total_len = 32 + len(tlv_payload)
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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True, help="Input raw EL1 binary")
    ap.add_argument("--out", required=True, help="Output SILOEL1F image")
    ap.add_argument("--elf", default="", help="Optional ELF to embed 4 KiB W^X segment bounds")
    ap.add_argument("--app-id", default="", help="App ID for SILO_MANIFEST TLV")
    ap.add_argument("--uses", default="", help="Comma-separated capability uses")
    ap.add_argument("--tag", default="", help="Optional tag (e.g. WINNOW01)")
    ap.add_argument("--max-bytes", type=int, default=0x00380000, help="Max payload bytes")
    args = ap.parse_args()

    el1_bin = open(args.bin, "rb").read()
    if not el1_bin:
        sys.stderr.write(f"Empty input binary: {args.bin}\n")
        return 1

    tlv = b""
    man_off = 0
    man_len = 0
    if args.app_id:
        uses = [u.strip() for u in args.uses.split(",") if u.strip()]
        tlv = encode_manifest(args.app_id, uses)
        man_off = len(el1_bin)
        man_len = len(tlv)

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
    print(
        f"Wrote {args.out} ({64 + len(payload)} B, bin={len(el1_bin)} B, "
        f"manifest={man_len} B, app={args.app_id or 'none'}, fnv1a64=0x{h:016x}{wx_str})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
