# SPDX-License-Identifier: AGPL-3.0-or-later
"""Bitcoin, a second time, to check the vault against. Written from the BIPs with nothing taken from this repository
or from winnow-lean, and slow on purpose: affine points and big numbers. For tests only; it leaks everything.

`python3 tools/btc_check.py` runs it against the vectors published with the BIPs.
"""

import hashlib
import hmac
import struct
from dataclasses import dataclass

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


# ---- secp256k1 ------------------------------------------------------------------------------------------------------

def add(a, b):
    if a is None or b is None:
        return a or b
    if a[0] == b[0]:
        if (a[1] + b[1]) % P == 0:
            return None
        slope = 3 * a[0] * a[0] * pow(2 * a[1], -1, P)
    else:
        slope = (b[1] - a[1]) * pow(b[0] - a[0], -1, P)
    x = (slope * slope - a[0] - b[0]) % P
    return x, (slope * (a[0] - x) - a[1]) % P


def times(k, point=G):
    out = None
    while k:
        if k & 1:
            out = add(out, point)
        point = add(point, point)
        k >>= 1
    return out


def lift_x(x):
    """The point with this x and an even y (BIP 340)."""
    square = (pow(x, 3, P) + 7) % P
    y = pow(square, (P + 1) // 4, P)
    if x >= P or y * y % P != square:
        raise ValueError("not the x of a point")
    return x, y if y % 2 == 0 else P - y


def b32(n):
    return n.to_bytes(32, "big")


def num(data):
    return int.from_bytes(data, "big")


def sha256(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    return sha256(sha256(tag) * 2 + data)


# ---- BIP 340 --------------------------------------------------------------------------------------------------------

def verify(key, message, signature):
    if len(key) != 32 or len(signature) != 64:
        return False
    r, s = num(signature[:32]), num(signature[32:])
    if r >= P or s >= N:
        return False
    try:
        point = lift_x(num(key))
    except ValueError:
        return False
    e = num(tagged(b"BIP0340/challenge", signature[:32] + key + message)) % N
    got = add(times(s), times(N - e, point))
    return got is not None and got[1] % 2 == 0 and got[0] == r


# ---- BIP 39, BIP 32, BIP 86 -----------------------------------------------------------------------------------------

HARD = 0x80000000


@dataclass
class Node:
    """A private key and its chain code."""
    secret: int
    chain: bytes

    def public(self):
        x, y = times(self.secret)
        return bytes([2 + y % 2]) + b32(x)

    def child(self, i):
        data = (b"\0" + b32(self.secret) if i >= HARD else self.public()) + struct.pack(">I", i)
        out = hmac.new(self.chain, data, hashlib.sha512).digest()
        return Node((num(out[:32]) + self.secret) % N, out[32:])


def seed_of(words):
    return hashlib.pbkdf2_hmac("sha512", " ".join(words).encode(), b"mnemonic", 2048)


def entropy_of(words, table):
    """The bytes the words stand for; None if their checksum is wrong. `table` is the list of 2048 words."""
    bits = "".join(format(table.index(w), "011b") for w in words)
    size = len(bits) * 32 // 33
    entropy = int(bits[:size], 2).to_bytes(size // 8, "big")
    check = format(sha256(entropy)[0], "08b")[:len(bits) - size]
    return entropy if bits[size:] == check else None


class Wallet:
    """The account m/86'/1'/0' of these words, and every secret on the way to it."""

    def __init__(self, words):
        self.seed = seed_of(words)
        top = hmac.new(b"Bitcoin seed", self.seed, hashlib.sha512).digest()
        self.path = [Node(num(top[:32]), top[32:])]
        for i in (86 | HARD, 1 | HARD, HARD):
            self.path.append(self.path[-1].child(i))
        self.account = self.path[-1]

    def leaf(self, change, index):
        return self.account.child(1 if change else 0).child(index)

    def output_key(self, change, index):
        """BIP 86: the internal key, tweaked with a commitment to no scripts."""
        point = lift_x(times(self.leaf(change, index).secret)[0])
        return b32(add(point, times(num(tagged(b"TapTweak", b32(point[0])))))[0])

    def script(self, change, index):
        return b"\x51\x20" + self.output_key(change, index)

    def address(self, change=False, index=0):
        return address_of(self.script(change, index))

    def secrets(self, leaves):
        """Everything that must never leave the vault, as bytes, by name."""
        out = {"seed": self.seed}
        for name, node in zip(("master", "m/86'", "m/86'/1'", "account"), self.path):
            out[name + " key"] = b32(node.secret)
        for change, index in leaves:
            d = self.leaf(change, index).secret
            x, y = times(d)
            even = d if y % 2 == 0 else N - d
            tweaked = (even + num(tagged(b"TapTweak", b32(x)))) % N
            for what, k in ("key", d), ("even key", even), ("tweaked key", tweaked), ("other tweaked key", N - tweaked):
                out[f"{what} {int(change)}/{index}"] = b32(k)
        return out


# ---- BIP 173 and BIP 350 --------------------------------------------------------------------------------------------

LETTERS = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"


def polymod(values):
    c = 1
    for v in values:
        top, c = c >> 25, (c & 0x1FFFFFF) << 5 ^ v
        for i, g in enumerate((0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)):
            c ^= g if top >> i & 1 else 0
    return c


def address_of(script, prefix="tb"):
    """The address of a version 0 or version 1 witness script."""
    version, program = script[0] - 0x50 if script[0] else 0, script[2:]
    assert script[1] == len(program) and version in (0, 1)
    bits = "".join(format(b, "08b") for b in program)
    bits += "0" * (-len(bits) % 5)
    values = [version] + [int(bits[i:i + 5], 2) for i in range(0, len(bits), 5)]
    head = [ord(c) >> 5 for c in prefix] + [0] + [ord(c) & 31 for c in prefix]
    check = polymod(head + values + [0] * 6) ^ (0x2BC830A3 if version else 1)
    return prefix + "1" + "".join(LETTERS[v] for v in values + [check >> 5 * (5 - i) & 31 for i in range(6)])


# ---- Transactions and BIP 341 ---------------------------------------------------------------------------------------

@dataclass
class Transaction:
    version: int
    inputs: list       # (txid as displayed, vout, script of the input, sequence)
    outputs: list      # (sats, script)
    witnesses: list
    lock_time: int
    txid: str


def compact(n):
    return bytes([n]) if n < 253 else b"\xfd" + struct.pack("<H", n)


def read_transaction(raw):
    """Strict: a transaction with witnesses, and not one byte more."""
    at = 0

    def take(n):
        nonlocal at
        assert at + n <= len(raw), "cut short"
        at += n
        return raw[at - n:at]

    def count():
        n = take(1)[0]
        assert n < 254, "too many"
        return struct.unpack("<H", take(2))[0] if n == 253 else n

    version = struct.unpack("<I", take(4))[0]
    assert take(2) == b"\0\1", "no witnesses"
    start = at
    inputs = [(take(32)[::-1].hex(), *struct.unpack("<I", take(4)), take(count()), *struct.unpack("<I", take(4)))
              for _ in range(count())]
    outputs = [(*struct.unpack("<Q", take(8)), take(count())) for _ in range(count())]
    body = raw[start:at]
    witnesses = [[take(count()) for _ in range(count())] for _ in inputs]
    lock = take(4)
    assert at == len(raw), "bytes left over"
    txid = sha256(sha256(raw[:4] + body + lock))[::-1].hex()
    return Transaction(version, inputs, outputs, witnesses, struct.unpack("<I", lock)[0], txid)


def sighash(tx, i, spent):
    """BIP 341, key path, SIGHASH_DEFAULT. `spent`: the (sats, script) of every coin, in the order of the inputs."""
    joined = lambda parts: sha256(b"".join(parts))
    message = b"\0" + b"\0" + struct.pack("<II", tx.version, tx.lock_time)
    message += joined(bytes.fromhex(t)[::-1] + struct.pack("<I", v) for t, v, _, _ in tx.inputs)
    message += joined(struct.pack("<Q", sats) for sats, _ in spent)
    message += joined(compact(len(s)) + s for _, s in spent)
    message += joined(struct.pack("<I", q) for *_, q in tx.inputs)
    message += joined(struct.pack("<Q", sats) + compact(len(s)) + s for sats, s in tx.outputs)
    message += b"\0" + struct.pack("<I", i)
    return tagged(b"TapSighash", message)


def signatures_hold(tx, spent):
    """Each input has one signature, right for the coin that is spent there."""
    return len(tx.inputs) == len(spent) and all(
        script[:2] == b"\x51\x20" and len(witness) == 1 and verify(script[2:], sighash(tx, i, spent), witness[0])
        for i, ((_, script), witness) in enumerate(zip(spent, tx.witnesses)))


# ---- Published vectors ----------------------------------------------------------------------------------------------

def self_test():
    h = bytes.fromhex
    about = ["abandon"] * 11 + ["about"]
    assert seed_of(about).hex().startswith("5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc1")
    w = Wallet(about)
    # BIP 86 gives its vectors for mainnet, m/86'/0'/0'
    main = Wallet.__new__(Wallet)
    main.account = w.path[0].child(86 | HARD).child(HARD).child(HARD)
    assert address_of(main.script(False, 0), "bc") == "bc1p5cyxnuxmeuwuvkwfem96lqzszd02n6xdcjrs20cac6yqjjwudpxqkedrcr"
    assert address_of(main.script(False, 1), "bc") == "bc1p4qhjn9zdvkux4e44uhx8tc55attvtyu358kutcqkudyccelu0was9fqzwh"
    assert address_of(main.script(True, 0), "bc") == "bc1p3qkhfews2uk44qtvauqyr2ttdsw7svhkl9nkm9s9c3x4ax5h60wqwruhk7"
    assert address_of(h("0014751e76e8199196d454941c45d1b3a323f1433bd6")) == "tb1qw508d6qejxtdg4y5r3zarvary0c5xw7kxpjzsx"
    # BIP 340, vectors 0, 1 and 5 (a public key that is not on the curve)
    assert verify(h("F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9"), bytes(32), h(
        "E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215"
        "25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0"))
    key = h("DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659")
    message = h("243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89")
    signature = h("6896BD60EEAE296DB48A229FF71DFE071BDE413E6D43F917DC8DCF8C78DE3341"
                  "8906D11AC976ABCCB20B091292BFF4EA897EFCB639EA871CFA95F6DE339E4B0A")
    assert verify(key, message, signature) and not verify(key, message[::-1], signature)
    assert not verify(h("EEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34"), message, signature)


self_test()

if __name__ == "__main__":
    print("btc_check: the published vectors hold")
