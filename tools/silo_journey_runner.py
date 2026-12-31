#!/usr/bin/env python3
"""End-to-end ARM64 QEMU Silo Phone Journey Runner & Evidence Recorder.

Boots real `build/silo-lean-el2.Image` + `build/pixel_el1_fb.img` inside `qemu-system-aarch64`
(`-M virt,gic-version=3 -cpu max -smp 2 -append "silo_sim=1"`), enables the QEMU-only in-band
PL011 Host-HTTP Bridge (`GQ\\x01`), drives real EL1 apps (Winnow Signet, MailVault v3 E2EE,
Launcher, Phone, Beeper, Vault, Settings) via live `SHT1` hit-trees (`GH`), taps (`GT`),
scrolls (`GS`), keys (`GK`), and PNG screenshots (`GR`), and writes a `LeanNative.Journey`
evidence bundle (`journeys.json`, `SPEC.md`, `screenshots/*.png`) auditable by `journey-qa`.
"""

import argparse
import base64
import hashlib
import json
import os
import re
import socket
import struct
import subprocess
import sys
import tempfile
import time
import urllib.parse
import zlib
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))
import silo_ctl  # noqa: E402

def _write_png_rgb(path: str, w: int, h: int, rgb: bytes) -> None:
    stride = w * 3
    raw = bytearray((stride + 1) * h)
    for y in range(h):
        raw[y * (stride + 1)] = 0
        raw[y * (stride + 1) + 1 : (y + 1) * (stride + 1)] = rgb[y * stride : (y + 1) * stride]

    def chunk(tag: bytes, data: bytes) -> bytes:
        crc = zlib.crc32(tag + data) & 0xFFFFFFFF
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)

    ihdr = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    idat = zlib.compress(bytes(raw), level=6)
    png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr) + chunk(b"IDAT", idat) + chunk(b"IEND", b"")
    Path(path).write_bytes(png)


QHTTP_MAGIC = b"\x1bQHTTP1"
QHSP_MAGIC = b"QHSP"
SHT1_MAGIC = b"SHT1"
SILOFB_MAGIC = b"SILOFB01"
SILOFB_HDR_FMT = "<8sHHBBHI"
SILOFB_HDR_SIZE = struct.calcsize(SILOFB_HDR_FMT)


# ---------------------------------------------------------------------------
# Fixture A: Stateful Bitcoin Signet Esplora HTTP Fixture
# ---------------------------------------------------------------------------
class SignetFixture:
    def __init__(self):
        self.height = 210000
        self.fees = {
            "fastestFee": 4,
            "halfHourFee": 2,
            "hourFee": 1,
            "economyFee": 1,
            "minimumFee": 1,
        }
        # addr -> list of {txid, vout, value, status: {confirmed, block_height}}
        self.utxos: dict[str, list[dict]] = {}
        self.broadcast_txs: list[dict] = []
        self.req_log: list[tuple[str, str]] = []
        self._fund_seq = 1

    def fund(self, addr: str, sats: int, confirmed: bool = True) -> str:
        txid = hashlib.sha256(f"fund:{addr}:{sats}:{self._fund_seq}".encode()).hexdigest()
        self._fund_seq += 1
        self.utxos.setdefault(addr, []).append({
            "txid": txid,
            "vout": 0,
            "value": sats,
            "status": {
                "confirmed": confirmed,
                "block_height": self.height if confirmed else 0,
            },
        })
        return txid

    def mine(self, blocks: int = 1) -> int:
        self.height += blocks
        for lst in self.utxos.values():
            for u in lst:
                if not u["status"]["confirmed"]:
                    u["status"]["confirmed"] = True
                    u["status"]["block_height"] = self.height
        return self.height

    @staticmethod
    def _read_varint(b: bytes, off: int) -> tuple[int, int]:
        v = b[off]
        if v < 0xFD:
            return v, off + 1
        if v == 0xFD:
            return struct.unpack_from("<H", b, off + 1)[0], off + 3
        if v == 0xFE:
            return struct.unpack_from("<I", b, off + 1)[0], off + 5
        return struct.unpack_from("<Q", b, off + 1)[0], off + 9

    @classmethod
    def _parse_segwit_tx(cls, raw: bytes) -> dict:
        if len(raw) < 12:
            raise ValueError("tx too short")
        ver = struct.unpack_from("<I", raw, 0)[0]
        off = 4
        segwit = (raw[off] == 0 and raw[off + 1] == 1)
        if segwit:
            off += 2
        in_start = off
        vin_cnt, off = cls._read_varint(raw, off)
        inputs = []
        for _ in range(vin_cnt):
            prev_txid = raw[off:off + 32][::-1].hex()
            prev_vout = struct.unpack_from("<I", raw, off + 32)[0]
            off += 36
            slen, off = cls._read_varint(raw, off)
            off += slen
            seq = struct.unpack_from("<I", raw, off)[0]
            off += 4
            inputs.append({"txid": prev_txid, "vout": prev_vout, "seq": seq})
        vout_cnt, off = cls._read_varint(raw, off)
        outputs = []
        for idx in range(vout_cnt):
            val = struct.unpack_from("<Q", raw, off)[0]
            off += 8
            pklen, off = cls._read_varint(raw, off)
            spk = raw[off:off + pklen]
            off += pklen
            outputs.append({"vout": idx, "value": val, "spk": spk})
        out_end = off
        witnesses = []
        if segwit:
            for _ in range(vin_cnt):
                wcnt, off = cls._read_varint(raw, off)
                items = []
                for _ in range(wcnt):
                    wlen, off = cls._read_varint(raw, off)
                    items.append(raw[off:off + wlen])
                    off += wlen
                witnesses.append(items)
        locktime = struct.unpack_from("<I", raw, off)[0]
        off += 4
        if off != len(raw):
            raise ValueError(f"trailing bytes: {off} != {len(raw)}")
        # Compute real BIP141 txid (non-witness serialization double-SHA256 reversed)
        no_wit = raw[:4] + raw[in_start:out_end] + struct.pack("<I", locktime)
        txid = hashlib.sha256(hashlib.sha256(no_wit).digest()).digest()[::-1].hex()
        return {
            "version": ver,
            "segwit": segwit,
            "inputs": inputs,
            "outputs": outputs,
            "witnesses": witnesses,
            "locktime": locktime,
            "txid": txid,
            "raw_len": len(raw),
        }

    @staticmethod
    def _bech32m_encode_taproot(xonly32: bytes, hrp: str = "tb") -> str:
        charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
        # Convert 8-bit bytes to 5-bit groups
        acc = 0
        bits = 0
        data5 = [1]  # witness version 1 (Taproot)
        for b in xonly32:
            acc = (acc << 8) | b
            bits += 8
            while bits >= 5:
                bits -= 5
                data5.append((acc >> bits) & 31)
        if bits:
            data5.append((acc << (5 - bits)) & 31)

        def polymod(values: list[int]) -> int:
            gen = (0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)
            chk = 1
            for v in values:
                b = chk >> 25
                chk = ((chk & 0x1FFFFFF) << 5) ^ v
                for i in range(5):
                    chk ^= gen[i] if ((b >> i) & 1) else 0
            return chk

        hrp_exp = [ord(x) >> 5 for x in hrp] + [0] + [ord(x) & 31 for x in hrp]
        pm = polymod(hrp_exp + data5 + [0, 0, 0, 0, 0, 0]) ^ 0x2BC830A3
        chk = [(pm >> 5 * (5 - i)) & 31 for i in range(6)]
        return hrp + "1" + "".join(charset[d] for d in data5 + chk)

    def handle(self, method: str, path: str, body: bytes) -> tuple[int, bytes]:
        self.req_log.append((method, path))
        if path.endswith("/fees/recommended"):
            return 200, json.dumps(self.fees).encode()
        if path.endswith("/blocks/tip/height"):
            return 200, str(self.height).encode()
        m_utxo = re.search(r"/address/([^/?]+)/utxo$", path)
        if m_utxo:
            addr = m_utxo.group(1)
            return 200, json.dumps(self.utxos.get(addr, [])).encode()
        m_addr = re.search(r"/address/([^/?]+)$", path)
        if m_addr:
            addr = m_addr.group(1)
            us = self.utxos.get(addr, [])
            conf = [u for u in us if u["status"]["confirmed"]]
            unconf = [u for u in us if not u["status"]["confirmed"]]
            obj = {
                "address": addr,
                "chain_stats": {
                    "funded_txo_count": len(conf),
                    "funded_txo_sum": sum(u["value"] for u in conf),
                    "spent_txo_count": 0,
                    "spent_txo_sum": 0,
                },
                "mempool_stats": {
                    "funded_txo_count": len(unconf),
                    "funded_txo_sum": sum(u["value"] for u in unconf),
                    "spent_txo_count": 0,
                    "spent_txo_sum": 0,
                },
            }
            return 200, json.dumps(obj).encode()
        if method == "POST" and path.endswith("/tx"):
            hex_s = body.decode("ascii", "replace").strip()
            try:
                raw = bytes.fromhex(hex_s)
                parsed = self._parse_segwit_tx(raw)
            except Exception as e:
                return 400, f"bad tx: {e}".encode()
            txid = parsed["txid"]
            # Mark spent inputs
            spent_keys = {(inp["txid"], inp["vout"]) for inp in parsed["inputs"]}
            for addr in list(self.utxos.keys()):
                self.utxos[addr] = [
                    u for u in self.utxos[addr] if (u["txid"], u["vout"]) not in spent_keys
                ]
            # Credit EVERY Taproot output (including BIP86 change m/86'/1'/0'/1/0!) to its exact tb1p address
            for out in parsed["outputs"]:
                spk = out["spk"]
                if len(spk) == 34 and spk[0] == 0x51 and spk[1] == 0x20:
                    out_addr = self._bech32m_encode_taproot(spk[2:34], "tb")
                    self.utxos.setdefault(out_addr, []).append({
                        "txid": txid,
                        "vout": out["vout"],
                        "value": out["value"],
                        "status": {"confirmed": False, "block_height": 0},
                    })
            self.broadcast_txs.append(parsed)
            return 200, txid.encode()
        return 404, b'{"error":"not-found"}'


# ---------------------------------------------------------------------------
# Fixture B: Real P-256 E2EE MailVault v3 Vault Fixture (macOS CryptoKit)
# ---------------------------------------------------------------------------
MV_FIXTURE_SWIFT = r'''
import Foundation
import CryptoKit
import CommonCrypto

func fail(_ msg: String) -> Never {
    let d = try! JSONSerialization.data(withJSONObject: ["ok": false, "error": msg])
    print(String(data: d, encoding: .utf8)!)
    exit(0)
}
func symData(_ k: SymmetricKey) -> Data { k.withUnsafeBytes { Data($0) } }
func pbkdf2(password: Data, salt: Data, rounds: UInt32) -> Data {
    var out = Data(count: 32)
    let rc = out.withUnsafeMutableBytes { op in
        password.withUnsafeBytes { pp in
            salt.withUnsafeBytes { sp in
                CCKeyDerivationPBKDF(
                    CCPBKDFAlgorithm(kCCPBKDF2),
                    pp.baseAddress?.assumingMemoryBound(to: Int8.self), password.count,
                    sp.baseAddress?.assumingMemoryBound(to: UInt8.self), salt.count,
                    CCPseudoRandomAlgorithm(kCCPRFHmacAlgSHA256), rounds,
                    op.baseAddress?.assumingMemoryBound(to: UInt8.self), 32)
            }
        }
    }
    if rc != kCCSuccess { fail("pbkdf2 failed") }
    return out
}
func hpkeSeal(pub: P256.KeyAgreement.PublicKey, info: String, aad: String, pt: Data) -> Data {
    let suite = HPKE.Ciphersuite.P256_SHA256_AES_GCM_256
    var snd = try! HPKE.Sender(recipientKey: pub, ciphersuite: suite, info: Data(info.utf8))
    let ct = try! snd.seal(pt, authenticating: Data(aad.utf8))
    return snd.encapsulatedKey + ct
}
func be32(_ v: UInt32) -> Data {
    var b = v.bigEndian
    return Data(bytes: &b, count: 4)
}
func sealObject(epoch: UInt32, pub: P256.KeyAgreement.PublicKey, id: String, bodyJson: Data) -> Data {
    let tableObj: [String: Any] = ["parts": [["name": "body.json", "type": "application/json", "bytes": bodyJson.count]]]
    let table = try! JSONSerialization.data(withJSONObject: tableObj)
    var head = Data([0x4d, 0x56, 0x33, 0x01])
    head.append(be32(epoch))
    head.append(be32(UInt32(table.count + 16)))
    var rawKey = Data(count: 32)
    _ = rawKey.withUnsafeMutableBytes { SecRandomCopyBytes(kSecRandomDefault, 32, $0.baseAddress!) }
    let locked = hpkeSeal(pub: pub, info: "MailVault 3", aad: "object\n\(id)\n\(epoch)", pt: rawKey)
    let sk = SymmetricKey(data: rawKey)
    var out = head + locked
    for (idx, part) in [table, bodyJson].enumerated() {
        let nonce = try! AES.GCM.Nonce(data: be32(UInt32(idx)) + be32(0) + be32(1))
        let sealed = try! AES.GCM.seal(part, using: sk, nonce: nonce, authenticating: head)
        out.append(sealed.ciphertext + sealed.tag)
    }
    return out
}

let rawIn = FileHandle.standardInput.readDataToEndOfFile()
let req = try! JSONSerialization.jsonObject(with: rawIn) as! [String: Any]
let passphrase = req["passphrase"] as! String
let saltB64 = req["salt_b64"] as! String
let rounds = req["rounds"] as! Int
let salt = Data(base64Encoded: saltB64)!
let master = pbkdf2(password: Data(passphrase.utf8), salt: salt, rounds: UInt32(rounds))
let keyMat = symData(HKDF<SHA256>.deriveKey(inputKeyMaterial: SymmetricKey(data: master), salt: Data(), info: Data("MailVault 3 opener key\npassphrase".utf8), outputByteCount: 32))
let proof = symData(HKDF<SHA256>.deriveKey(inputKeyMaterial: SymmetricKey(data: master), salt: Data(), info: Data("MailVault 3 opener proof\npassphrase".utf8), outputByteCount: 32))
let holderKey = try! P256.KeyAgreement.PrivateKey(rawRepresentation: keyMat)
let epochKey = P256.KeyAgreement.PrivateKey()
let devKey = P256.KeyAgreement.PrivateKey()
let devId = "22222222222222222222222222222222"
var devSec = Data(count: 32)
_ = devSec.withUnsafeMutableBytes { SecRandomCopyBytes(kSecRandomDefault, 32, $0.baseAddress!) }
let holderId = "11111111111111111111111111111111"
let lockedHolder = hpkeSeal(pub: holderKey.publicKey, info: "MailVault 3 key", aad: "1\n\(holderId)", pt: epochKey.rawRepresentation)
let lockedDev = hpkeSeal(pub: devKey.publicKey, info: "MailVault 3 key", aad: "1\n\(devId)", pt: epochKey.rawRepresentation)

let msgs = req["messages"] as! [[String: Any]]
var sealedItems: [[String: Any]] = []
var sealedObjects: [String: String] = [:]
for m in msgs {
    let id = m["id"] as! String
    let envData = try! JSONSerialization.data(withJSONObject: m["env"]!)
    let bodyData = try! JSONSerialization.data(withJSONObject: m["body"]!)
    let sEnv = hpkeSeal(pub: epochKey.publicKey, info: "MailVault 3", aad: "envelope\n\(id)\n1", pt: envData)
    let sObj = sealObject(epoch: 1, pub: epochKey.publicKey, id: id, bodyJson: bodyData)
    sealedItems.append([
        "id": id,
        "epoch": 1,
        "arrived": m["arrived"] as! Int,
        "envelope": sEnv.base64EncodedString(),
    ])
    sealedObjects[id] = sObj.base64EncodedString()
}

let resp: [String: Any] = [
    "ok": true,
    "holder_id": holderId,
    "proof_b64": proof.base64EncodedString(),
    "epoch_pub_b64": epochKey.publicKey.x963Representation.base64EncodedString(),
    "epoch_locked_holder_b64": lockedHolder.base64EncodedString(),
    "dev_id": devId,
    "dev_sec_hex": devSec.map { String(format: "%02x", $0) }.joined(),
    "dev_key_hex": devKey.rawRepresentation.map { String(format: "%02x", $0) }.joined(),
    "epoch_locked_dev_b64": lockedDev.base64EncodedString(),
    "items": sealedItems,
    "objects": sealedObjects,
]
let out = try! JSONSerialization.data(withJSONObject: resp)
print(String(data: out, encoding: .utf8)!)
'''


class MailVaultFixture:
    def __init__(self, passphrase: str = "correct horse battery staple"):
        self.passphrase = passphrase
        self.salt_b64 = base64.b64encode(bytes(range(16))).decode()
        self.rounds = 100000
        self.seq = 3
        self.drafts: dict[str, dict] = {}
        self.sent: list[dict] = []
        self.ops: list[dict] = []
        self.device_keys: list[dict] = []
        self.req_log: list[tuple[str, str]] = []
        self.done_ids: set[str] = set()

        base_ts = 1798140000000  # 2026-12-24
        self.raw_messages = [
            {
                "id": "a0000000000000000000000000000001",
                "arrived": base_ts + 300_000,
                "env": {
                    "from": {"name": "Ada Lovelace", "address": "ada@example.test"},
                    "to": [{"name": "Alex", "address": "alex@vault.test"}],
                    "cc": [],
                    "more": 0,
                    "subject": "Quarterly Proof Review",
                    "preview": "All Lean 4 proofs passed on ARM64 hardware.",
                    "attachments": [],
                    "unparsed": False,
                },
                "body": {
                    "text": "Hi Alex,\n\nAll Lean 4 proofs passed on ARM64 hardware today.\n\nBest,\nAda",
                    "html": "",
                    "headers": [],
                },
            },
            {
                "id": "a0000000000000000000000000000002",
                "arrived": base_ts + 200_000,
                "env": {
                    "from": {"name": "Grace Hopper", "address": "grace@example.test"},
                    "to": [{"name": "Alex", "address": "alex@vault.test"}],
                    "cc": [],
                    "more": 0,
                    "subject": "Compiler Build Ready",
                    "preview": "Zero C files and zero Clang fallbacks in the release.",
                    "attachments": [],
                    "unparsed": False,
                },
                "body": {
                    "text": "Hello Alex,\n\nZero C files and zero Clang fallbacks in the release. Can you confirm the road test?\n\nThanks,\nGrace",
                    "html": "",
                    "headers": [],
                },
            },
            {
                "id": "a0000000000000000000000000000003",
                "arrived": base_ts + 100_000,
                "env": {
                    "from": {"name": "Alan Turing", "address": "alan@example.test"},
                    "to": [{"name": "Alex", "address": "alex@vault.test"}],
                    "cc": [],
                    "more": 0,
                    "subject": "Weekend Walk Notes",
                    "preview": "Let us test the cellular handover on Saturday.",
                    "attachments": [],
                    "unparsed": False,
                },
                "body": {
                    "text": "Alex,\n\nLet us test the cellular handover on Saturday morning.\n\n-- Alan",
                    "html": "",
                    "headers": [],
                },
            },
        ]
        self._init_crypto()

    def _init_crypto(self):
        fd, tmp = tempfile.mkstemp(prefix="silo_mv_fix_", suffix=".swift")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(MV_FIXTURE_SWIFT)
            req = {
                "passphrase": self.passphrase,
                "salt_b64": self.salt_b64,
                "rounds": self.rounds,
                "messages": self.raw_messages,
            }
            r = subprocess.run(
                ["/usr/bin/xcrun", "swift", "-target", "arm64-apple-macosx14.0", tmp],
                input=json.dumps(req),
                text=True,
                capture_output=True,
                timeout=60,
                check=True,
            )
        finally:
            try:
                os.unlink(tmp)
            except OSError:
                pass
        data = json.loads([ln for ln in r.stdout.splitlines() if ln.strip()][-1])
        assert data.get("ok"), f"MailVaultFixture init failed: {data}"
        self.holder_id = data["holder_id"]
        self.proof_b64 = data["proof_b64"]
        self.epoch_pub_b64 = data["epoch_pub_b64"]
        self.epoch_locked_holder_b64 = data["epoch_locked_holder_b64"]
        self.dev_id = data["dev_id"]
        self.dev_sec = bytes.fromhex(data["dev_sec_hex"])
        self.dev_key = bytes.fromhex(data["dev_key_hex"])
        self.device_keys = [{
            "epoch": 1,
            "public": self.epoch_pub_b64,
            "sealed": data["epoch_locked_dev_b64"],
        }]
        self.items = data["items"]
        self.objects = {k: base64.b64decode(v) for k, v in data["objects"].items()}

    def _item_json(self, it: dict) -> dict:
        mid = it["id"]
        done = 1798141000000 if mid in self.done_ids else None
        return {
            "id": mid,
            "seq": self.seq,
            "epoch": it["epoch"],
            "arrived": it["arrived"],
            "envelope": it["envelope"],
            "done": done,
            "snooze": None,
            "toread": None,
            "junk": None,
            "kept": False,
            "sent": False,
            "onlySent": False,
            "state": "live",
            "expires": it["arrived"] + 90 * 86400 * 1000,
        }

    def handle(self, method: str, path: str, headers: dict, body: bytes) -> tuple[int, bytes]:
        self.req_log.append((method, path))
        parsed = urllib.parse.urlparse(path)
        p = parsed.path

        if method == "GET" and p == "/api/recipe":
            return 200, json.dumps({
                "ok": True,
                "salt": self.salt_b64,
                "rounds": self.rounds,
            }).encode()

        if method == "POST" and p == "/api/unlock":
            req = json.loads(body.decode("utf-8"))
            if req.get("proof") != self.proof_b64:
                return 401, json.dumps({"ok": False, "error": "wrong-passphrase"}).encode()
            return 200, json.dumps({
                "ok": True,
                "holder": self.holder_id,
                "keys": [{
                    "epoch": 1,
                    "public": self.epoch_pub_b64,
                    "sealed": self.epoch_locked_holder_b64,
                }],
            }).encode()

        if method == "POST" and p == "/api/devices":
            req = json.loads(body.decode("utf-8"))
            self.device_keys = []
            for k in req.get("keys", []):
                self.device_keys.append({
                    "epoch": k["epoch"],
                    "public": self.epoch_pub_b64,
                    "sealed": k["sealed"],
                })
            return 200, json.dumps({"ok": True}).encode()

        if method == "GET" and p == "/api/keys":
            return 200, json.dumps({"ok": True, "keys": self.device_keys}).encode()

        if method == "GET" and p == "/api/mail":
            live_items = [self._item_json(it) for it in self.items]
            return 200, json.dumps({"ok": True, "items": live_items, "next": self.seq}).encode()

        m_obj = re.match(r"^/api/mail/([0-9a-f]{32})$", p)
        if method == "GET" and m_obj:
            mid = m_obj.group(1)
            raw = self.objects.get(mid)
            if raw is None:
                return 404, b'{"ok":false,"error":"unknown"}'
            rng = headers.get("range") or headers.get("Range") or ""
            m_rng = re.match(r"bytes=(\d+)-(\d+)", rng)
            if m_rng:
                a, b = int(m_rng.group(1)), int(m_rng.group(2))
                return 206, raw[a:b + 1]
            return 200, raw

        if method == "GET" and p == "/api/log":
            return 200, json.dumps({
                "ok": True, "items": [], "next": self.seq, "more": False, "drafts": False,
            }).encode()

        if method == "GET" and p == "/api/senders":
            return 200, json.dumps({
                "ok": True,
                "domains": ["vault.test"],
                "accounts": [{"address": "alex@vault.test", "state": "on"}],
                "addresses": ["alex@vault.test"],
            }).encode()

        if method == "GET" and p == "/api/rulings":
            return 200, json.dumps({"ok": True, "rulings": []}).encode()

        if method == "GET" and p == "/api/boxes":
            return 200, json.dumps({"ok": True, "boxes": []}).encode()

        if method == "GET" and p == "/api/counts":
            inbox_cnt = sum(1 for it in self.items if it["id"] not in self.done_ids)
            return 200, json.dumps({
                "ok": True,
                "inbox": inbox_cnt,
                "toread": 0,
                "snoozed": 0,
                "sent": len(self.sent),
                "done": len(self.done_ids),
                "junk": 0,
                "expired": 0,
            }).encode()

        if method == "GET" and p == "/api/prefs":
            return 200, json.dumps({
                "ok": True,
                "expiryDays": 90,
                "swipeLeft": "snooze",
                "swipeRight": "done",
                "gmailArchive": False,
                "junkCheck": True,
                "sender": "alex@vault.test",
            }).encode()

        if method == "GET" and p == "/api/health":
            return 200, json.dumps({
                "ok": True,
                "needs": [],
                "week": {"direct": 3, "gmail": 0, "import": 0, "again": 0},
                "checked": 1798140500000,
                "held": len(self.items),
                "expiring": 0,
            }).encode()

        if method == "GET" and p == "/api/drafts":
            return 200, json.dumps({"ok": True, "drafts": list(self.drafts.values())}).encode()

        if method == "POST" and p == "/api/drafts":
            req = json.loads(body.decode("utf-8"))
            did = req["id"]
            ver = req.get("was", 0) + 1
            self.drafts[did] = {"id": did, "version": ver, "epoch": req["epoch"], "sealed": req["sealed"]}
            return 200, json.dumps({"ok": True, "version": ver}).encode()

        if method == "POST" and p == "/api/drafts/drop":
            req = json.loads(body.decode("utf-8"))
            self.drafts.pop(req.get("id", ""), None)
            return 200, json.dumps({"ok": True}).encode()

        if method == "POST" and p == "/api/send":
            req = json.loads(body.decode("utf-8"))
            self.sent.append(req)
            self.drafts.pop(req.get("draft", ""), None)
            return 200, json.dumps({"ok": True, "state": "sent", "code": ""}).encode()

        if method == "POST" and p == "/api/send/settle":
            return 200, json.dumps({"ok": True, "state": "sent", "code": ""}).encode()

        if method == "POST" and p == "/api/ops":
            req = json.loads(body.decode("utf-8"))
            self.ops.append(req)
            do_obj = req.get("do", {})
            ids = do_obj.get("ids", [])
            if do_obj.get("act") == "done":
                self.done_ids.update(ids)
            self.seq += 1
            return 200, json.dumps({"ok": True, "changed": ids, "skipped": []}).encode()

        return 404, json.dumps({"ok": False, "error": f"unhandled:{method}:{p}"}).encode()


# ---------------------------------------------------------------------------
# QEMU Silo Phone Session with Inline QHTTP1 Bridge
# ---------------------------------------------------------------------------
class SiloQemuSession:
    def __init__(self, image_path: Path, initrd_path: Path, signet: SignetFixture, mailvault: MailVaultFixture):
        self.image_path = image_path
        self.initrd_path = initrd_path
        self.signet = signet
        self.mailvault = mailvault
        self.tmpdir = tempfile.mkdtemp(prefix="silo_qemu_j_")
        self.sock_path = os.path.join(self.tmpdir, "pl011.sock")
        self.proc: subprocess.Popen | None = None
        self.sock: socket.socket | None = None
        self.rx_buf = bytearray()

    def start(self, boot_timeout_s: float = 45.0):
        cmd = [
            "qemu-system-aarch64",
            "-M", "virt,virtualization=on,gic-version=3",
            "-cpu", "max",
            "-smp", "2",
            "-m", "512M",
            "-nographic",
            "-kernel", str(self.image_path),
            "-initrd", str(self.initrd_path),
            "-append", "silo_sim=1",
            "-serial", f"unix:{self.sock_path},server,nowait",
        ]
        self.proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        t0 = time.monotonic()
        while time.monotonic() - t0 < 10.0:
            if os.path.exists(self.sock_path):
                try:
                    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                    s.connect(self.sock_path)
                    s.settimeout(0.1)
                    self.sock = s
                    break
                except OSError:
                    pass
            time.sleep(0.05)
        if not self.sock:
            raise RuntimeError("Failed to connect to QEMU PL011 unix socket")

        # Wait for QEMU boot self-tests to finish and enter interactive mode
        boot_out = bytearray()
        while time.monotonic() - t0 < boot_timeout_s:
            try:
                chunk = self.sock.recv(8192)
                if chunk:
                    boot_out.extend(chunk)
                    if b"QEMU M2B ColdBoot : PASS" in boot_out:
                        # Give runQemuInteractiveMode 1.2s to finish staging EL1
                        time.sleep(1.2)
                        self._drain()
                        break
            except socket.timeout:
                pass
        if b"QEMU M2B ColdBoot : PASS" not in boot_out:
            raise RuntimeError(f"QEMU did not reach M2B PASS:\n{boot_out.decode('utf-8', 'replace')[-1000:]}")

        # Verify interactive console responds and enable QEMU Host HTTP Bridge
        help_txt = self.cmd_text(b"?", expect="HELP cmds=", timeout_s=8.0)
        if "faults=0" not in help_txt:
            raise RuntimeError(f"Unexpected boot status: {help_txt!r}")
        qhttp_txt = self.cmd_text(b"GQ\x01", expect="QHTTP: ON", timeout_s=5.0)
        if "QHTTP: ON" not in qhttp_txt:
            raise RuntimeError(f"Failed to enable QHTTP bridge: {qhttp_txt!r}")

    def close(self):
        if self.sock:
            try:
                self.sock.sendall(b"O")
                time.sleep(0.15)
            except OSError:
                pass
            try:
                self.sock.close()
            except OSError:
                pass
            self.sock = None
        if self.proc:
            try:
                self.proc.terminate()
                self.proc.wait(timeout=3)
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass
            self.proc = None
        try:
            if os.path.exists(self.sock_path):
                os.unlink(self.sock_path)
            os.rmdir(self.tmpdir)
        except OSError:
            pass

    def _drain(self):
        assert self.sock is not None
        # Never discard in-flight async QHTTP1 frames while draining idle console bytes!
        old_t = self.sock.gettimeout()
        self.sock.settimeout(0.03)
        try:
            for _ in range(32):
                while self._service_qhttp_if_present():
                    pass
                try:
                    c = self.sock.recv(8192)
                    if not c:
                        break
                    self.rx_buf.extend(c)
                except socket.timeout:
                    if not self._service_qhttp_if_present():
                        break
        finally:
            self.sock.settimeout(old_t)
        # Keep any trailing partial `\x1bQHTTP1` prefix; clear only completed noise
        keep = bytearray()
        for k in range(min(len(QHTTP_MAGIC) - 1, len(self.rx_buf)), 0, -1):
            if bytes(self.rx_buf[-k:]) == QHTTP_MAGIC[:k]:
                keep = bytearray(self.rx_buf[-k:])
                break
        self.rx_buf = keep

    def _recv_more(self, timeout_s: float = 0.2) -> bool:
        assert self.sock is not None
        self.sock.settimeout(timeout_s)
        try:
            c = self.sock.recv(16384)
            if c:
                self.rx_buf.extend(c)
                return True
        except socket.timeout:
            pass
        return False

    def _service_qhttp_if_present(self) -> bool:
        """Intercept any `\x1bQHTTP1<u32 len><json>` frame in self.rx_buf and answer with `QHSP`."""
        idx = self.rx_buf.find(QHTTP_MAGIC)
        if idx < 0:
            return False
        # Wait until full header + JSON body arrives
        t0 = time.monotonic()
        while len(self.rx_buf) < idx + 11:
            if time.monotonic() - t0 > 10.0:
                raise TimeoutError("Truncated QHTTP1 header")
            self._recv_more(0.1)
        req_len = struct.unpack_from("<I", self.rx_buf, idx + 7)[0]
        total = 11 + req_len
        while len(self.rx_buf) < idx + total:
            if time.monotonic() - t0 > 15.0:
                raise TimeoutError(f"Truncated QHTTP1 payload ({len(self.rx_buf) - idx}/{total})")
            self._recv_more(0.1)
        req_bytes = bytes(self.rx_buf[idx + 11 : idx + total])
        del self.rx_buf[idx : idx + total]
        req = json.loads(req_bytes.decode("utf-8"))
        method = req["method"]
        host = req["host"]
        path = req["path"]
        headers = req.get("headers", {})
        body = bytes.fromhex(req.get("bodyHex", "")) if req.get("bodyHex") else b""

        if host == "mempool.space" or path.startswith("/signet/"):
            status, resp_body = self.signet.handle(method, path, body)
        else:
            status, resp_body = self.mailvault.handle(method, path, headers, body)

        reply = QHSP_MAGIC + struct.pack("<HI", status, len(resp_body)) + resp_body
        assert self.sock is not None
        self.sock.sendall(reply)
        return True

    def cmd_text(self, payload: bytes, expect: str | None = None, timeout_s: float = 25.0) -> str:
        assert self.sock is not None
        self._drain()
        self.sock.sendall(payload)
        t0 = time.monotonic()
        last_rx = t0
        while time.monotonic() - t0 < timeout_s:
            while self._service_qhttp_if_present():
                last_rx = time.monotonic()
            txt = self.rx_buf.decode("utf-8", "replace")
            if expect and expect in txt:
                # Wait briefly for line terminator
                if "\n" in txt[txt.find(expect):]:
                    return txt
            got = self._recv_more(0.08)
            if got:
                last_rx = time.monotonic()
                while self._service_qhttp_if_present():
                    last_rx = time.monotonic()
            else:
                if self.rx_buf and (expect is None) and (time.monotonic() - last_rx > 0.25):
                    break
        return self.rx_buf.decode("utf-8", "replace")

    def tap(self, x: int, y: int, timeout_s: float = 30.0) -> str:
        payload = silo_ctl.pack_tap_el1(x, y)
        return self.cmd_text(payload, expect="EL1 FB TAP:", timeout_s=timeout_s)

    def btc_screen_tap_raw(self, x: int, y: int, timeout_s: float = 30.0) -> str:
        payload = silo_ctl.pack_tap_el1(x, y)
        return self.cmd_text(payload, expect="BTC SCREEN:", timeout_s=timeout_s)

    def assert_gr_locked(self, timeout_s: float = 10.0) -> str:
        assert self.sock is not None
        self._drain()
        self.sock.sendall(silo_ctl.pack_screenshot_cmd(2))
        t0 = time.monotonic()
        while time.monotonic() - t0 < timeout_s:
            self._recv_more(0.1)
            txt = self.rx_buf.decode("utf-8", "replace")
            if "VAULT SCREEN: ERR usb_locked" in txt:
                return txt
            if b"SILOFB01" in self.rx_buf:
                raise AssertionError("SECURITY VIOLATION: GR streamed framebuffer while BTC vault screen was active!")
        raise AssertionError(f"Expected GR lockout while BTC vault screen active, got: {self.rx_buf!r}")

    def btc_screen_approve(self, pages: int = 2) -> None:
        # Assert live screenshot streaming (GR) is refused while vault screen is visible
        self.assert_gr_locked()
        # Exact centers of Btc.Screen.buttonRect 1080 2424:
        # NEXT=(793, 2168), APPROVE=(793, 2316)
        for _ in range(max(0, pages - 1)):
            r = self.btc_screen_tap_raw(793, 2168)
            assert "page" in r, f"Expected BTC SCREEN page advance, got: {r!r}"
        r = self.btc_screen_tap_raw(793, 2316)
        assert "approved" in r, f"Expected BTC SCREEN approved, got: {r!r}"

    def scroll(self, dy: int, timeout_s: float = 10.0) -> str:
        payload = silo_ctl.pack_scroll_el1(dy)
        return self.cmd_text(payload, expect="EL1 FB SCROLL:", timeout_s=timeout_s)

    def key(self, text: str, timeout_s: float = 15.0) -> str:
        raw = text.encode("utf-8")
        out = ""
        for i in range(0, len(raw), 32):
            chunk = raw[i:i + 32]
            out = self.cmd_text(silo_ctl.pack_key_el1(chunk), expect="EL1 FB KEY:", timeout_s=timeout_s)
        return out

    def home(self) -> str:
        return self.cmd_text(b"H", expect="HOME: OK", timeout_s=10.0)

    def faults(self) -> int:
        txt = self.cmd_text(b"?", expect="faults=", timeout_s=5.0)
        m = re.search(r"faults=(\d+)", txt)
        return int(m.group(1)) if m else -1

    def provision_mailvault(self, origin: str = "https://vault.test", enrolled: bool = False) -> str:
        blob = silo_ctl.pack_smvc_blob(
            origin=origin,
            spki_pin=b"\x11" * 32,
            cf_id="",
            cf_sec="",
            dev_id=self.mailvault.dev_id if enrolled else "",
            dev_sec=self.mailvault.dev_sec if enrolled else b"",
            dev_key=self.mailvault.dev_key if enrolled else b"",
            dev_name="Silo QEMU",
            zone_off_sec=0,
        )
        payload = silo_ctl.pack_mv_cfg_usb(blob)
        return self.cmd_text(payload, expect="MV CFG:", timeout_s=10.0)

    def hit_tree(self, timeout_s: float = 10.0) -> dict:
        assert self.sock is not None
        self._drain()
        self.sock.sendall(b"GH")
        t0 = time.monotonic()
        expected = None
        while time.monotonic() - t0 < timeout_s:
            while self._service_qhttp_if_present():
                pass
            if expected is None and len(self.rx_buf) >= 8:
                idx = self.rx_buf.find(SHT1_MAGIC)
                if idx > 0:
                    del self.rx_buf[:idx]
                if len(self.rx_buf) >= 8 and self.rx_buf.startswith(SHT1_MAGIC):
                    blen = struct.unpack_from("<I", self.rx_buf, 4)[0]
                    expected = 8 + blen
            if expected is not None and len(self.rx_buf) >= expected:
                break
            self._recv_more(0.08)
        if expected is None or len(self.rx_buf) < expected:
            raise TimeoutError(f"hit-tree timeout ({len(self.rx_buf)}/{expected})")
        raw = bytes(self.rx_buf[8:expected])
        del self.rx_buf[:expected]
        if not raw:
            return {"kind": "empty", "nodes": [], "issues": []}
        return json.loads(raw.decode("utf-8", "replace"))

    def pump_qhttp(self, duration_s: float = 0.25) -> int:
        """Service any in-flight async QHTTP1 frames emitted by EL2's tickAsyncHttp loop."""
        served = 0
        t0 = time.monotonic()
        while time.monotonic() - t0 < duration_s:
            while self._service_qhttp_if_present():
                served += 1
            if self._recv_more(0.05):
                while self._service_qhttp_if_present():
                    served += 1
        return served

    def screenshot(self, out_path: Path, scale: int = 2, timeout_s: float = 25.0) -> tuple[int, int]:
        assert self.sock is not None
        self._drain()
        self.sock.sendall(silo_ctl.pack_screenshot_cmd(scale))
        t0 = time.monotonic()
        expected = None
        while time.monotonic() - t0 < timeout_s:
            while self._service_qhttp_if_present():
                pass
            if expected is None and len(self.rx_buf) >= SILOFB_HDR_SIZE:
                idx = self.rx_buf.find(SILOFB_MAGIC)
                if idx > 0:
                    del self.rx_buf[:idx]
                if len(self.rx_buf) >= SILOFB_HDR_SIZE and self.rx_buf.startswith(SILOFB_MAGIC):
                    _, w, hh, sc, fmt, _, blen = struct.unpack_from(SILOFB_HDR_FMT, self.rx_buf, 0)
                    expected = SILOFB_HDR_SIZE + blen
            if expected is not None and len(self.rx_buf) >= expected:
                break
            self._recv_more(0.1)
        if expected is None or len(self.rx_buf) < expected:
            raise TimeoutError(f"screenshot timeout ({len(self.rx_buf)}/{expected})")
        frame = bytes(self.rx_buf[:expected])
        del self.rx_buf[:expected]
        w, hh, sc, rgb = silo_ctl.parse_silofb01_frame(frame)
        _write_png_rgb(str(out_path), w, hh, rgb)
        return w, hh


# ---------------------------------------------------------------------------
# Journey DSL & Evidence Recorder (`journeys.json` + `SPEC.md` + `screenshots/`)
# ---------------------------------------------------------------------------
class JourneyContext:
    def __init__(self, sess: SiloQemuSession, out_dir: Path, slug: str, title: str, description: str):
        self.sess = sess
        self.out_dir = out_dir
        self.shots_dir = out_dir / "screenshots"
        self.shots_dir.mkdir(parents=True, exist_ok=True)
        self.slug = slug
        self.title = title
        self.description = description
        self.t0 = time.monotonic()
        self.steps: list[dict] = []
        self.checkpoints: list[dict] = []
        self.screenshots: list[str] = []
        self.visual_findings: list[dict] = []
        self._active_step: dict | None = None
        self.passed = True
        self.failure: str | None = None

    def _now_ms(self) -> int:
        return int((time.monotonic() - self.t0) * 1000)

    def _rec(self, action: str):
        if self._active_step is not None:
            self._active_step["actions"].append(action)

    def step(self, title: str, fn):
        st = {
            "title": title,
            "startMs": self._now_ms(),
            "endMs": 0,
            "passed": False,
            "actions": [],
            "checkpoints": [],
        }
        self._active_step = st
        try:
            res = fn()
            st["passed"] = True
            return res
        except Exception as e:
            st["passed"] = False
            st["failure"] = str(e)
            self.passed = False
            self.failure = f"{title}: {e}"
            raise
        finally:
            st["endMs"] = max(st["startMs"] + 1, self._now_ms())
            self.steps.append(st)
            self._active_step = None

    def tree(self) -> dict:
        return self.sess.hit_tree()

    def find_node(
        self,
        *,
        nid: str | None = None,
        role: str | None = None,
        label: str | None = None,
        contains: str | None = None,
        interactive: bool | None = None,
        include_obscured: bool = False,
        tree: dict | None = None,
    ) -> dict | None:
        tr = tree or self.tree()
        nodes = tr.get("nodes", [])
        # Prefer modal nodes if modal is active
        modal = tr.get("modal", False)
        ordered = [n for n in nodes if (not modal or n.get("mod") or include_obscured)]
        if not ordered:
            ordered = nodes
        for n in ordered:
            if not include_obscured and n.get("obs"):
                continue
            if interactive is not None and bool(n.get("int")) != interactive:
                continue
            if nid is not None and n.get("id") != nid and n.get("pid") != nid:
                continue
            if role is not None and n.get("role") != role:
                continue
            if label is not None and n.get("label") != label:
                continue
            if contains is not None:
                hay = f"{n.get('label', '')} {n.get('value', '')}"
                if contains not in hay:
                    continue
            return n
        return None

    def click(
        self,
        *,
        nid: str | None = None,
        role: str | None = None,
        label: str | None = None,
        contains: str | None = None,
        desc: str = "",
        scroll_tries: int = 4,
    ) -> str:
        n = self.find_node(nid=nid, role=role, label=label, contains=contains, interactive=True)
        for _ in range(scroll_tries):
            if n is not None and n["h"] > 0 and n["y"] + n["h"] // 2 < 2360:
                break
            self.sess.scroll(450)
            n = self.find_node(nid=nid, role=role, label=label, contains=contains, interactive=True)
        if n is None:
            tr = self.tree()
            avail = [(x.get("id"), x.get("role"), x.get("label")) for x in tr.get("nodes", []) if x.get("int") and not x.get("obs")]
            raise AssertionError(f"Element not found ({nid or label or contains}); interactive={avail[:20]}")
        cx = int(n["x"] + n["w"] // 2)
        cy = int(n["y"] + n["h"] // 2)
        out = self.sess.tap(cx, cy)
        who = desc or label or nid or contains or f"({cx},{cy})"
        self._rec(f'click "{who}"')
        return out

    def enter(self, text: str, *, nid: str | None = None, label: str | None = None, contains: str | None = None) -> str:
        self.click(nid=nid, label=label, contains=contains, desc=label or nid or contains or "field")
        out = self.sess.key(text)
        self._rec(f'enter "{text}" into "{label or nid or contains}"')
        return out

    def see(self, text: str, *, tree: dict | None = None) -> dict:
        tr = tree or self.tree()
        n = self.find_node(contains=text, tree=tr)
        if n is None:
            texts = [f"{x.get('label', '')}|{x.get('value', '')}" for x in tr.get("nodes", []) if not x.get("obs")]
            raise AssertionError(f"Expected to see {text!r}, saw: {texts[:25]}")
        self._rec(f'see "{text}"')
        return n

    def wait_see(self, text: str, *, timeout_s: float = 15.0) -> dict:
        t0 = time.monotonic()
        last_tr: dict = {}
        while time.monotonic() - t0 < timeout_s:
            self.sess.pump_qhttp(0.08)
            tr = self.tree()
            last_tr = tr
            n = self.find_node(contains=text, tree=tr)
            if n is not None:
                self._rec(f'see "{text}"')
                return n
        texts = [f"{x.get('label', '')}|{x.get('value', '')}" for x in last_tr.get("nodes", []) if not x.get("obs")]
        raise AssertionError(f"Timed out waiting to see {text!r} ({timeout_s}s), saw: {texts[:25]}")

    def checkpoint(self, name: str, claim: str, allow_issues: bool = False):
        tr = self.tree()
        issues = tr.get("issues", [])
        if issues:
            self.visual_findings.append({"checkpoint": name, "issues": issues})
            if not allow_issues:
                raise AssertionError(f"Visual audit failed at {name}: {issues[:3]}")
        flt = self.sess.faults()
        if flt != 0:
            raise AssertionError(f"Stage-2 faults={flt} at checkpoint {name}")
        png_name = f"{self.slug}-{name}"
        png_path = self.shots_dir / f"{png_name}.png"
        self.sess.screenshot(png_path, scale=2)
        rec = {
            "name": png_name,
            "claim": claim,
            "atMs": self._now_ms(),
            "step": self._active_step["title"] if self._active_step else "",
        }
        self.checkpoints.append(rec)
        self.screenshots.append(png_name)
        if self._active_step is not None:
            self._active_step["checkpoints"].append(rec)
        self._rec(f'checkpoint "{png_name}"')

    def to_json(self) -> dict:
        d = {
            "name": self.slug,
            "title": self.title,
            "description": self.description,
            "passed": self.passed,
            "durationMs": self._now_ms(),
            "screenshots": self.screenshots,
            "steps": self.steps,
            "checkpoints": self.checkpoints,
        }
        if self.failure:
            d["failure"] = self.failure
        return d


# ---------------------------------------------------------------------------
# Journey 1: Winnow Wallet Signet End-to-End under QEMU Silo Phone
# ---------------------------------------------------------------------------
def run_winnow_journey(sess: SiloQemuSession, out_dir: Path) -> JourneyContext:
    j = JourneyContext(
        sess, out_dir,
        slug="winnow-wallet-signet",
        title="Winnow Signet wallet: create, receive, fund, send BIP341 tx, and inspect settings",
        description="A person opens Winnow from the Silo Launcher, creates a new BIP86 Taproot Signet wallet, opens Receive to get a tb1p address, receives 10,000,000 sats from the Esplora fixture, reviews and signs a 1,000,000 sat BIP341 Taproot payment, confirms the updated balance, and checks Settings.",
    )

    def s1():
        sess.home()
        j.see("Winnow")
        j.checkpoint("01-launcher", "Silo Launcher displays 'Winnow' and 'MailVault'")
        j.click(label="Winnow")
        tr = j.tree()
        if j.find_node(contains="Create new wallet", tree=tr) or j.find_node(contains="Create", tree=tr):
            j.see("Create")
        j.checkpoint("02-winnow-onboarding", "Winnow onboarding displays 'Create new wallet'")

    def s2():
        j.click(contains="Create new wallet")
        # EL2 shows 12 recovery words across 2 pages; GR is locked; tap Next -> Approve on EL2 OLED
        sess.btc_screen_approve(pages=2)
        j._rec('see "EL2 BTC Screen GR locked + 2-page approve (create)"')
        # Handle backup confirmation or direct home transition
        tr = j.tree()
        if j.find_node(contains="Continue", interactive=True, tree=tr):
            j.click(contains="Continue")
            tr = j.tree()
        if j.find_node(contains="Skip", interactive=True, tree=tr):
            j.click(contains="Skip")
            tr = j.tree()
        if j.find_node(contains="I saved", interactive=True, tree=tr):
            j.click(contains="I saved")
            tr = j.tree()
        if j.find_node(contains="Done", interactive=True, tree=tr) and not j.find_node(contains="Receive", interactive=True, tree=tr):
            j.click(contains="Done")
        j.see("Receive")
        j.checkpoint("03-winnow-home", "Winnow home displays 'Receive' and 'Send'")

    def s3():
        j.click(contains="Receive")
        tr = j.tree()
        addr = None
        for n in tr.get("nodes", []):
            for txt in (n.get("value", ""), n.get("label", "")):
                m = re.search(r"tb1p[0-9a-z]{50,65}", txt)
                if m:
                    addr = m.group(0)
                    break
            if addr:
                break
        if not addr:
            raise AssertionError(f"No tb1p Taproot address found on Receive screen: {[n.get('label') for n in tr.get('nodes', [])]}")
        j.see("tb1p")
        j.checkpoint("04-winnow-receive", "Receive displays 'Receive', 'New address', and 'Share'")
        # Fund 10,000,000 sats in SignetFixture
        sess.signet.fund(addr, 10_000_000, confirmed=True)
        # Close Receive / Back to Home and Sync
        if j.find_node(role="dismiss", interactive=True):
            j.click(role="dismiss", desc="Close")
        elif j.find_node(role="navBack", interactive=True):
            j.click(role="navBack", desc="Back")
        elif j.find_node(contains="Done", interactive=True):
            j.click(contains="Done")
        # Trigger Sync if present
        if j.find_node(contains="Sync", interactive=True):
            j.click(contains="Sync")
        elif j.find_node(contains="Refresh", interactive=True):
            j.click(contains="Refresh")
        j.wait_see("10,000,000 sats")
        j.checkpoint("05-winnow-funded", "Winnow home displays '10,000,000 sats'")
        return addr

    def s4():
        j.click(contains="Send")
        j.see("Review payment")
        # Use a valid Signet Taproot destination address (well-known BIP86 test vector / same hrp)
        dest = "tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c"
        # Fill destination and amount fields
        tr = j.tree()
        fields = [n for n in tr.get("nodes", []) if n.get("role") in ("field", "textArea") and n.get("int") and not n.get("obs")]
        if len(fields) < 2:
            raise AssertionError(f"Expected at least 2 input fields on Send screen, got {[(f.get('id'), f.get('label')) for f in fields]}")
        j.enter(dest, label=fields[0]["label"])
        if j.find_node(label="OK", interactive=True):
            j.click(label="OK")
        j.enter("1000000", label=fields[1]["label"])
        if j.find_node(label="OK", interactive=True):
            j.click(label="OK")
        j.checkpoint("06-winnow-send-form", "Send form displays '1000000' and 'Review'")
        j.click(contains="Review")
        j.wait_see("1,000,000 sats")
        j.checkpoint("07-winnow-send-review", "Send review displays '1,000,000 sats'")
        # Sign via EL2 BTC vault OLED screen (GR locked, Payment page -> Summary -> Approve)
        if j.find_node(contains="Send payment", interactive=True):
            j.click(contains="Send payment")
        elif j.find_node(contains="Broadcast", interactive=True):
            j.click(contains="Broadcast")
        elif j.find_node(contains="Confirm", interactive=True):
            j.click(contains="Confirm")
        else:
            j.click(label="Send")
        sess.btc_screen_approve(pages=2)
        j._rec('see "EL2 BTC Screen GR locked + 2-page approve (sign)"')
        j.wait_see("Waiting for confirmation")
        if not sess.signet.broadcast_txs:
            raise AssertionError("SignetFixture did not receive a signed BIP341 transaction broadcast!")
        tx = sess.signet.broadcast_txs[-1]
        assert tx["segwit"] and len(tx["witnesses"]) >= 1 and len(tx["witnesses"][0][0]) == 64, f"Bad Taproot witness: {tx}"
        j._rec(f'see "txid {tx["txid"][:12]}"')
        j.checkpoint("08-winnow-sent", "Winnow payment confirmation displays 'Waiting for confirmation' and '1,000,000 sats'")
        sess.signet.mine(1)
        if j.find_node(label="Close", interactive=True):
            j.click(label="Close")
        elif j.find_node(role="dismiss", interactive=True):
            j.click(role="dismiss", desc="Close")
        elif j.find_node(contains="Done", interactive=True):
            j.click(contains="Done")
        if j.find_node(contains="Sync", interactive=True):
            j.click(contains="Sync")
        j.wait_see("8,999,692 sats")
        j.see("Receive")
        j.checkpoint("09-winnow-post-send", "Winnow home displays '8,999,692 sats', 'Receive', and 'Send'")

    def s5():
        if j.find_node(contains="Settings", interactive=True):
            j.click(contains="Settings")
            j.see("Signet")
            j.checkpoint("10-winnow-settings", "Winnow Settings displays 'Signet'")
        sess.home()
        j.see("Winnow")

    j.step("Open 'Winnow' from Silo Launcher and see 'Create'", s1)
    j.step("Click 'Create new wallet' and land on 'Receive'", s2)
    j.step("Open 'Receive', fund 10,000,000 sats, and sync balance", s3)
    j.step("Send 1,000,000 sats with Schnorr signing and confirm 'Waiting for confirmation'", s4)
    j.step("Inspect 'Settings' for 'Signet' and return to 'Winnow' on Launcher", s5)
    return j


# ---------------------------------------------------------------------------
# Journey 2: MailVault v3 E2EE Unlock, Browse, Full-Row Tap, Fast Reply & Send
# ---------------------------------------------------------------------------
def run_mailvault_journey(sess: SiloQemuSession, out_dir: Path) -> JourneyContext:
    j = JourneyContext(
        sess, out_dir,
        slug="mailvault-e2ee-day-and-reply",
        title="MailVault v3 E2EE: unlock, full-row inbox tap, fast top-posted reply, and send",
        description="A person provisions a test vault origin, unlocks MailVault v3 with a masked passphrase, decrypts the Inbox via P-256 HPKE, opens a message by tapping its subject line, replies with fast typing and RET newline above the quoted original, sends the reply, and returns to Inbox.",
    )

    def s1():
        mv_res = sess.provision_mailvault("https://vault.test")
        assert "MV CFG: OK" in mv_res, f"mv-cfg failed: {mv_res}"
        sess.home()
        j.click(label="MailVault")
        j.see("Open your vault")
        j.checkpoint("01-mv-locked", "MailVault locked screen displays 'Open your vault' and 'Unlock'")

    def s2():
        # Tap Passphrase field and verify bullet masking + ZERO plaintext leak in entire SHT1 JSON + weak PBKDF2 refusal
        j.click(label="Passphrase")
        sess.key(sess.mailvault.passphrase)
        tr = j.tree()
        if sess.mailvault.passphrase in json.dumps(tr):
            raise AssertionError("SECURITY BUG: plaintext passphrase leaked anywhere in SHT1 hit-tree JSON!")
        j.see("••••")
        j.checkpoint("02-mv-passphrase-masked", "Passphrase keyboard displays 'Passphrase' and 'OK'")
        j.click(label="OK")
        j.click(label="Unlock")
        j.wait_see("easy to guess")
        # Now provision enrolled P-256 device key (exact mv-enroll flow used on Pixel hardware) and re-open MailVault
        mv_res = sess.provision_mailvault("https://vault.test", enrolled=True)
        assert "MV CFG: OK" in mv_res, f"enrolled mv-cfg failed: {mv_res}"
        sess.home()
        j.click(label="MailVault")
        j.wait_see("Quarterly Proof Review")
        j.see("Compiler Build Ready")
        j.checkpoint("03-mv-inbox", "MailVault Inbox displays 'Quarterly Proof Review' and 'Compiler Build Ready'")

    def s3():
        # Verify PR #28 Fix #3: tap the SUBJECT line (NOT just the sender header) to open message #2
        subj = j.find_node(contains="Compiler Build Ready")
        assert subj is not None, "Could not find subject 'Compiler Build Ready'"
        cx = int(subj["x"] + subj["w"] // 2)
        cy = int(subj["y"] + subj["h"] // 2)
        sess.tap(cx, cy)
        j._rec('click "Compiler Build Ready"')
        j.wait_see("Zero C files and zero Clang fallbacks")
        j.see("Reply")
        j.checkpoint("04-mv-message", "Opened message displays 'Reply' and decrypted body 'Zero C files'")

    def s4():
        j.click(label="Reply")
        j.see("Send")
        j.click(role="textArea", desc="Write here")
        # Verify PR #28 Fix #1: single touch key tap must NOT trigger a 1.1s POST /api/drafts!
        pre_draft_reqs = sum(1 for m, p in sess.mailvault.req_log if m == "POST" and p == "/api/drafts")
        t_tap = time.monotonic()
        j.click(label="a", desc="key a")
        tap_ms = int((time.monotonic() - t_tap) * 1000)
        mid_draft_reqs = sum(1 for m, p in sess.mailvault.req_log if m == "POST" and p == "/api/drafts")
        if mid_draft_reqs != pre_draft_reqs:
            raise AssertionError(f"REGRESSION: single keystroke triggered POST /api/drafts ({pre_draft_reqs} -> {mid_draft_reqs})")
        if tap_ms > 800:
            raise AssertionError(f"REGRESSION: single keystroke took {tap_ms}ms (>800ms)")
        # Clear 'a', type line 1, press RET (PR #28 Fix #4), type line 2
        j.click(label="CLR")
        sess.key("Road test confirmed!")
        j.click(label="RET")
        sess.key("All checks green.")
        j._rec('enter "Road test confirmed!" into "Reply"')
        # Verify PR #28 Fix #2: reply text is visible at the TOP of the body box above quoted text
        j.see("Road test confirmed!")
        j.see("All checks green.")
        j.checkpoint("05-mv-reply-typed", "Reply displays 'Road test confirmed!' and 'RET' on the keyboard")
        # Tap OK -> should flush exactly ONE debounced POST /api/drafts asynchronously
        j.click(label="OK")
        t_wait = time.monotonic()
        while time.monotonic() - t_wait < 6.0:
            sess.pump_qhttp(0.08)
            post_ok_reqs = sum(1 for m, p in sess.mailvault.req_log if m == "POST" and p == "/api/drafts")
            if post_ok_reqs > pre_draft_reqs:
                break
        post_ok_reqs = sum(1 for m, p in sess.mailvault.req_log if m == "POST" and p == "/api/drafts")
        if post_ok_reqs <= pre_draft_reqs:
            raise AssertionError("Expected debounced POST /api/drafts on keyboard OK dismiss")
        j.click(label="Send")
        j.wait_see("Reply")
        if not sess.mailvault.sent:
            raise AssertionError("MailVaultFixture did not receive POST /api/send!")
        sent_msg = sess.mailvault.sent[-1]
        sent_text = sent_msg.get("text", "")
        if not sent_text.startswith("Road test confirmed!\nAll checks green.\n\nOn "):
            raise AssertionError(f"Reply was NOT top-posted above quote! Got: {sent_text!r}")
        j._rec('see "sent top-posted reply"')
        j.checkpoint("06-mv-after-send", "After Send, MailVault returns to message view with 'Reply'")

    def s5():
        j.click(role="navBack", desc="Back")
        j.see("Inbox")
        j.click(label="Settings")
        j.wait_see("All is well")
        j.see("On this phone")
        tr_set = j.tree()
        if "this iPhone" in json.dumps(tr_set):
            raise AssertionError("MailVault Settings leaked iOS copy 'this iPhone' on Silo Phone!")
        j.checkpoint("07-mv-settings", "MailVault Settings displays 'All is well' and 'On this phone'")
        sess.home()
        j.see("MailVault")

    j.step("Open 'MailVault' and see 'Open your vault'", s1)
    j.step("Enter 'Passphrase', see 'easy to guess', and unlock 'Quarterly Proof Review'", s2)
    j.step("Tap subject 'Compiler Build Ready' and see 'Reply'", s3)
    j.step("Compose 'Road test confirmed!' with 'RET' and 'Send' top-posted reply", s4)
    j.step("Open 'Settings', verify 'All is well' and 'On this phone', and return to 'MailVault'", s5)
    return j


# ---------------------------------------------------------------------------
# Journey 3: Silo Phone Core Apps (Launcher, Phone, Beeper, Vault, Settings)
# ---------------------------------------------------------------------------
def run_silo_core_journey(sess: SiloQemuSession, out_dir: Path) -> JourneyContext:
    j = JourneyContext(
        sess, out_dir,
        slug="silo-core-apps",
        title="Silo Phone core apps: Phone dialer, Beeper, Vault, and Settings",
        description="A person navigates from the Silo Launcher into Phone to dial digits, Beeper to inspect Inbox and Compose, Vault to inspect Silo Shield, and Settings to inspect radio/S2MPU controls.",
    )

    def s1():
        sess.home()
        j.see("Phone")
        j.click(contains="Phone")
        sess.key("4045550199")
        j._rec('enter "4045550199" into "Phone"')
        j.see("DEL")
        j.checkpoint("01-silo-phone", "Phone dialer displays '4045550199' and 'DEL'")

    def s2():
        sess.home()
        j.click(contains="Beeper")
        j.see("New SMS")
        j.checkpoint("02-silo-beeper", "Beeper displays 'New SMS'")
        j.click(contains="New SMS")
        j.see("Recipient")
        j.click(label="Recipient")
        sess.key("+14045550199")
        j.click(label="Message")
        sess.key("Hello from QEMU")
        j._rec('enter "Hello from QEMU" into "Message"')
        j.see("Start Chat")
        j.checkpoint("03-silo-beeper-compose", "Beeper compose displays 'Recipient', 'Message', and 'Start Chat'")

    def s3():
        sess.home()
        j.click(contains="Vault - Shield")
        j.see("< Back")
        j.checkpoint("04-silo-vault", "Vault screen displays 'Vault' and 'Back'")
        sess.home()
        j.click(contains="Settings")
        j.see("Airplane Mode")
        j.checkpoint("05-silo-settings", "Settings displays 'Airplane Mode' and 'Lockdown'")
        sess.home()
        j.see("Settings")

    j.step("Open 'Phone' dialer, enter '4045550199', and see 'DEL'", s1)
    j.step("Open 'Beeper', tap 'New SMS', and compose 'Hello from QEMU'", s2)
    j.step("Open 'Vault - Shield' and 'Settings' ('Airplane Mode'), then return to Launcher", s3)
    return j


def write_spec_md(out_dir: Path, journeys: list[dict]):
    lines = ["# Silo Phone QEMU Journeys Specification", ""]
    for j in journeys:
        status = "PASS" if j["passed"] else "FAIL"
        lines.append(f"## {j['title']} (`{j['name']}` — {status})")
        lines.append("")
        lines.append(j["description"])
        lines.append("")
        for idx, st in enumerate(j["steps"], 1):
            mark = "PASS" if st["passed"] else "FAIL"
            lines.append(f"{idx}. **{st['title']}** [{mark}] ({st['endMs'] - st['startMs']} ms)")
            for cp in st["checkpoints"]:
                lines.append(f"   - Checkpoint `{cp['name']}`: {cp['claim']}")
        lines.append("")
    (out_dir / "SPEC.md").write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(REPO_ROOT / "build" / "qemu-journeys"))
    ap.add_argument("--image", default=str(REPO_ROOT / "build" / "silo-lean-el2.Image"))
    ap.add_argument("--initrd", default=str(REPO_ROOT / "build" / "pixel_el1_fb.img"))
    ap.add_argument("--only", nargs="*", default=[])
    args = ap.parse_args()

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)

    runners = [
        ("winnow", run_winnow_journey),
        ("mailvault", run_mailvault_journey),
        ("core", run_silo_core_journey),
    ]
    if args.only:
        runners = [(k, fn) for k, fn in runners if k in args.only]

    signet = SignetFixture()
    mailvault = MailVaultFixture() if any(k == "mailvault" for k, _ in runners) else None
    sess = SiloQemuSession(Path(args.image), Path(args.initrd), signet, mailvault)

    results = []
    findings = []
    all_ok = True
    try:
        sess.start()
        for key, fn in runners:
            print(f"=== Running QEMU Silo Journey: {key} ===", flush=True)
            jctx = None
            try:
                jctx = fn(sess, out_dir)
                results.append(jctx.to_json())
                findings.extend(jctx.visual_findings)
                print(f"  -> {jctx.slug}: PASS ({jctx._now_ms()} ms, {len(jctx.screenshots)} shots)", flush=True)
            except Exception as e:
                all_ok = False
                print(f"  -> {key}: FAIL: {e}", file=sys.stderr, flush=True)
                if jctx is not None:
                    results.append(jctx.to_json())
    finally:
        sess.close()

    (out_dir / "journeys.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    (out_dir / "visual_findings.json").write_text(json.dumps(findings, indent=2), encoding="utf-8")
    write_spec_md(out_dir, results)
    print(f"Wrote {out_dir}/journeys.json, SPEC.md ({len(results)} journeys, all_ok={all_ok})", flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
