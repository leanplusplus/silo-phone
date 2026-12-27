# SPDX-License-Identifier: AGPL-3.0-or-later
"""The phone in QEMU, for tests: its finger, its screen and its memory, all from the outside.

The image that runs is the one that ships. A test sees the screen by copying the panel's memory out of QEMU, and
touches it through the console's `GT`, which in QEMU stands for the glass. Nothing is added to EL2 for the test.
"""

import json
import os
import re
import select
import socket
import struct
import subprocess
import tempfile
import threading
import time
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WIDTH, HEIGHT = 1080, 2424

PANEL = 0x46800000        # Hal.mintDefaultFbSurface
SCRATCH = 0x46400000      # EL2's scratch pages, with the log that `P` gives out
SHARED = 0x4C000000       # what the app and EL2 share: the request rings are in here
SHARED_SIZE = 0x00200000
GUEST = 0x4E000000        # the app's own memory
GUEST_SIZE = 0x04000000
REQUESTS, ANSWERS = 0x70000, 0xA0000   # the two rings: 8 slots of 16 KiB behind a page of heads and tails
CAP_CALL = 0x200


class Debugger:
    """QEMU's gdb port: stop the app at one instruction, read and write memory. The image knows nothing of it."""

    def __init__(self, path):
        self.sock = connect(path)
        self.rest = b""
        self.ask("?")
        self.ask("Qqemu.PhyMemMode:1")     # addresses are the machine's, not the app's

    def send(self, text):
        data = text.encode("latin-1")
        self.sock.sendall(b"$" + data + b"#%02x" % (sum(data) & 0xFF))

    def receive(self, timeout=None):
        """The next packet, or None if there is none in time."""
        end = None if timeout is None else time.time() + timeout
        while True:
            m = re.search(rb"\$([^#]*)#..", self.rest, re.S)
            if m:
                self.rest = self.rest[m.end():]
                self.sock.sendall(b"+")
                return m.group(1).decode("latin-1")
            left = None if end is None else max(0, end - time.time())
            if not select.select([self.sock], [], [], left)[0]:
                return None
            more = self.sock.recv(65536)
            if not more:
                raise EOFError("QEMU is gone")
            self.rest += more

    def ask(self, text):
        self.send(text)
        return self.receive()

    def go(self):
        self.send("vCont;c")

    def pause(self):
        self.sock.sendall(b"\x03")
        return self.receive()

    def register(self, n):
        return int.from_bytes(bytes.fromhex(self.ask("p%x" % n)), "little")

    def set_register(self, n, value):
        assert self.ask("P%x=%s" % (n, value.to_bytes(8, "little").hex())) == "OK"

    def read(self, at, size):
        out = b""
        while len(out) < size:
            out += bytes.fromhex(self.ask("m%x,%x" % (at + len(out), min(1024, size - len(out)))))
        return out

    def write(self, at, data):
        for i in range(0, len(data), 1024):
            part = data[i:i + 1024]
            assert self.ask("M%x,%x:%s" % (at + i, len(part), part.hex())) == "OK"


def connect(path):
    for _ in range(200):
        try:
            s = socket.socket(socket.AF_UNIX)
            s.connect(path)
            return s
        except OSError:
            s.close()
            time.sleep(0.05)
    raise OSError("QEMU did not open " + path)


# ---- What is on the screen ------------------------------------------------------------------------------------------

def pixel(colour):
    return struct.pack("<I", colour)


class Fonts:
    """The two fonts the phone draws with: EL2's 8x8 letters and the app's Lato. A text is a set of points, each
    either full ink or no ink; half-tones are left out."""

    def __init__(self):
        oled = (ROOT / "SiloEl2/Oled.lean").read_text()
        table = oled[oled.index("def fontRows64"):]
        self.vault = [int(x, 16) for x in re.findall(r"^  0x([0-9A-F]{16})", table, re.M)[:96]]
        lato = (ROOT / "SiloEl1/FontAtlas.lean").read_text()
        text = re.search(r'def atlasData : String := "((?:[^"\\]|\\.)*)"', lato).group(1)
        self.atlas = re.sub(r"\\(.)", r"\1", text)
        self.metrics = [[int(x, 16) for x in re.findall(r"0x([0-9A-F]{16})", part.split("]")[0])]
                        for part in re.split(r"def metrics\d : Array UInt64 := #\[", lato)[1:]]

    def vault_glyph(self, char):
        word = self.vault[ord(char) - 0x20]
        return [(word >> (56 - 8 * r)) & 0xFF for r in range(8)]

    def app_mask(self, text, size):
        slots = [{0xB7: 95, 0x2022: 96, 0x2014: 97, 0x2019: 7}.get(ord(ch), ord(ch) - 0x20) for ch in text]
        placed, pen, right, top, bottom = [], 0, 0, 99, 0
        for slot in slots:
            m = self.metrics[size][slot]
            advance, xoff, yoff = m & 0x7F, (m >> 7 & 0x3F) - 16, m >> 13 & 0x7F
            w, h, off, n = m >> 20 & 0x7F, m >> 27 & 0x7F, m >> 34 & 0x3FFFF, m >> 52 & 0xFFF
            points = []
            for ch in self.atlas[off:off + n]:
                b = ord(ch)
                points += [0] * (b - 0x1F) if b <= 0x4F else [15] * (b - 0x4F) if b <= 0x6D else [b - 0x6E]
            placed.append((pen + xoff, yoff, w, h, points))
            if w and h:
                right = pen + xoff + w
                top, bottom = min(top, yoff), max(bottom, yoff + h)
            pen += advance
        mask = [[0] * right for _ in range(bottom - top)]
        for x0, y0, w, h, points in placed:
            for i, a in enumerate(points[:w * h]):
                x, y = x0 + i % w, y0 - top + i // w
                if a and 0 <= x < right:
                    mask[y][x] = max(mask[y][x], a)
        return mask


FONTS = Fonts()
APP_INKS = [0xFFFFFFFF, 0xFFF8FAFC, 0xFFCBD5E1, 0xFF94A3B8, 0xFF60A5FA, 0xFF64748B, 0xFFF87171, 0xFF4ADE80, 0xFFFBBF24,
            0xFF86EFAC, 0xFFFCA5A5, 0xFFFDE047, 0xFF93C5FD]
WHITE, GREY, GOLD, NIGHT = 0xFFF8FAFC, 0xFFA3B1C6, 0xFFF2B84B, 0xFF0B0E14
SLATE, RED, GREEN = 0xFF334155, 0xFFB91C1C, 0xFF15803D
# Ink, paper, and how far the paper surely reaches past the text on both sides; None: five eighths of a letter
VAULT_COLOURS = [(WHITE, NIGHT, None), (GREY, NIGHT, None), (GOLD, NIGHT, None), (NIGHT, GOLD, 12), (WHITE, SLATE, 8),
                 (WHITE, RED, 12), (WHITE, GREEN, 12)]


class Picture:
    """The panel at one moment."""

    def __init__(self, data):
        self.data = data

    def is_black(self):
        """Nothing is left below the top bar, not even in the bytes a person cannot see."""
        below = self.data[152 * WIDTH * 4:]
        return below.count(pixel(0xFF000000)) == len(below) // 4

    def find_mask(self, mask, ink):
        """Where this text stands in this colour, with nothing before or behind it: the corner of its mask."""
        ink, full, run = pixel(ink), [], (0, 0, 0)
        # No space between two words is as wide as this.
        bare = [y * WIDTH + x for y in range(len(mask)) for x in (*range(-11, 0), *range(len(mask[0]), len(mask[0]) + 11))]
        for y, row in enumerate(mask):
            full += [y * WIDTH + x for x, a in enumerate(row) if a == 15]
            bare += [y * WIDTH + x for x, a in enumerate(row) if a == 0]
            for m in re.finditer(rb"\x0f+", bytes(row)):
                run = max(run, (len(m[0]), y, m.start()))
        # Look for the longest stroke first, then at the rest
        length, y, x = run
        stroke, solid, at = ink * length, re.compile(b"(?:%s)*" % re.escape(ink)), 0
        while (at := self.data.find(stroke, at)) >= 0:
            if at % 4:
                at += 1
                continue
            end = solid.match(self.data, at).end()
            corner = at // 4 - x - y * WIDTH
            if self.data[at - 4:at] != ink and end - at == 4 * length and 0 <= corner < len(self.data) // 4 - len(mask) * WIDTH:
                is_ink = lambda p: self.data[4 * (corner + p):4 * (corner + p) + 4] == ink
                if all(map(is_ink, full)) and not any(map(is_ink, bare)):
                    return corner % WIDTH, corner // WIDTH
            at = end
        return None

    def find_app(self, text):
        """The middle of a line of text of the app, or None. The whole line: "Sync" is not found in "Tap Sync to ..."."""
        for size in range(4):
            mask = FONTS.app_mask(text, size)
            for ink in APP_INKS:
                if at := self.find_mask(mask, ink):
                    return at[0] + len(mask[0]) // 2, at[1] + len(mask) // 2
        return None

    def find_vault(self, text, scales=(4, 6, 5, 3, 8)):
        """The corner of a text of the vault's, and its scale, or None. The whole text: "8 sats" is not found in
        "308 sats"."""
        for scale in scales:
            for ink, paper, margin in VAULT_COLOURS:
                side = pixel(paper) * (5 * scale if margin is None else margin)
                rows = [side + b"".join(pixel(ink if FONTS.vault_glyph(ch)[r] >> (7 - c) & 1 else paper) * scale
                                        for ch in text for c in range(8)) + side for r in range(8)]
                best = max(range(8), key=lambda r: rows[r].count(pixel(ink)))
                at = self.data.find(rows[best])
                while at >= 0:
                    top = at - best * scale * WIDTH * 4
                    if at % 4 == 0 and top >= 0 and all(self.data.startswith(rows[y // scale], top + y * WIDTH * 4)
                                                        for y in range(8 * scale)):
                        corner = (top + len(side)) // 4
                        return corner % WIDTH, corner // WIDTH, scale
                    at = self.data.find(rows[best], at + 4)
        return None

    def read_vault(self, x, y, scale, ink):
        """The letters that stand in a row from here on, up to the first blank."""
        out = ""
        while x + 8 * scale <= WIDTH:
            rows = []
            for r in range(8):
                bits = 0
                for c in range(8):
                    p = 4 * ((y + r * scale + scale // 2) * WIDTH + x + c * scale + scale // 2)
                    bits = bits << 1 | (self.data[p:p + 4] == pixel(ink))
                rows.append(bits)
            if not any(rows):
                break
            word = int.from_bytes(bytes(rows), "big")
            out += chr(0x20 + FONTS.vault.index(word)) if word in FONTS.vault else "?"
            x += 8 * scale
        return out

    def words(self):
        """The recovery words on the vault's screen, read as a person does: behind each gold number, one word."""
        first = self.find_vault("1", (4,))
        if not first:
            return []
        # Two columns, with half of the words in each
        for rows, pitch in (6, 128), (12, 92):
            out = []
            for i in range(2 * rows):
                x, y = first[0] + 480 * (i // rows), first[1] + pitch * (i % rows)
                number = str(i + 1)
                if self.read_vault(x + 32 - 32 * len(number), y, 4, GOLD) != number:
                    break
                out.append(self.read_vault(x + 64, y - 4, 5, WHITE))
            else:
                return out
        return []

    def save(self, path, scale=2):
        w, h = WIDTH // scale, HEIGHT // scale
        raw = bytearray()
        for y in range(h):
            line = self.data[y * scale * WIDTH * 4:(y * scale + 1) * WIDTH * 4]
            rgb = bytearray(3 * w)
            rgb[0::3], rgb[1::3], rgb[2::3] = (line[k::4 * scale][:w] for k in (2, 1, 0))
            raw += b"\0" + rgb
        chunk = lambda tag, d: struct.pack(">I", len(d)) + tag + d + struct.pack(">I", zlib.crc32(tag + d))
        Path(path).write_bytes(b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)) +
                               chunk(b"IDAT", zlib.compress(bytes(raw))) + chunk(b"IEND", b""))


# ---- The phone ------------------------------------------------------------------------------------------------------

class Phone:
    last_picture = None         # of a test that stopped half-way

    def __init__(self, app, image="build/silo-lean-el2.Image", more=()):
        self.dir = tempfile.TemporaryDirectory(prefix="phone")
        path = lambda name: os.path.join(self.dir.name, name)
        self.heard = bytearray()          # every byte the phone ever sent
        self.qemu = subprocess.Popen(
            ["qemu-system-aarch64", "-M", "virt,virtualization=on,gic-version=3", "-cpu", "max", "-smp", "4",
             "-m", "2G", "-display", "none", "-kernel", str(ROOT / image), "-initrd", str(ROOT / app),
             "-append", "silo_sim=1", "-serial", f"unix:{path('uart')},server=on,wait=on",
             "-qmp", f"unix:{path('qmp')},server=on,wait=off", "-gdb", f"unix:{path('gdb')},server=on,wait=off", *more],
            stdin=subprocess.DEVNULL)
        self.uart = connect(path("uart"))
        self.qmp = connect(path("qmp")).makefile("rw")
        self.qmp.readline()
        self.tell("qmp_capabilities")
        self.gdb_path = path("gdb")
        log = self.listen(until=b"Interactive PL011 protocol ready.", limit=180) + self.listen()
        assert b"protocol ready" in log, "the phone did not start:\n" + log[-6000:].decode("latin-1")

    def tell(self, command, **arguments):
        self.qmp.write(json.dumps({"execute": command, "arguments": arguments}) + "\n")
        self.qmp.flush()
        while True:
            answer = json.loads(self.qmp.readline())
            if "return" in answer:
                return answer["return"]
            assert "error" not in answer, answer

    def memory(self, at, size):
        path = os.path.join(self.dir.name, "memory")
        self.tell("pmemsave", val=at, size=size, filename=path)
        return Path(path).read_bytes()

    def app_pages(self):
        """The pages the app can reach: all that are in the table EL2 gave to the processor for it."""
        base = int(re.search(rb"Load PA +: (0x\w+)", self.heard).group(1), 16)
        symbols = subprocess.run(["nm", str(ROOT / "build/silo-lean-el2.elf")], capture_output=True, text=True, check=True).stdout
        top = base + int(re.search(r"^(\w+) \w g_s2_l1_pool$", symbols, re.M).group(1), 16)

        def pages(table, step):
            for word in struct.unpack("<512Q", self.memory(table, 4096)):
                if word & 1:
                    at = word & 0xFFFFFFFFF000
                    if step == 4096 or not word & 2:            # a page, or a block of many
                        yield from range(at, at + step, 4096)
                    else:
                        yield from pages(at, step // 512)
        return set(pages(top, 2**30))

    def picture(self):
        return Picture(self.memory(PANEL, WIDTH * HEIGHT * 4))

    def listen(self, quiet=0.3, until=None, limit=30):
        """What the phone says until it has been silent for a while, or `until` was in it."""
        out, start = bytearray(), time.time()
        while time.time() - start < limit:
            if select.select([self.uart], [], [], quiet)[0]:
                data = self.uart.recv(65536)
                if not data:
                    break
                out += data
                self.heard += data
                if until and until in out:
                    break
            elif not until:
                break
        return bytes(out)

    def send(self, data, until=b"\n", limit=60):
        self.uart.sendall(data)
        return self.listen(until=until, limit=limit).decode("latin-1")

    def tap(self, x, y):
        return self.send(b"GT" + struct.pack("<HH", x, y))

    def finger_down(self, x, y):
        """The finger comes down, or moves, and stays. `tap` lifts it: at the place it is given."""
        return self.send(b"GT" + struct.pack("<HH", x | 0x8000, y))

    def vault_is_up(self):
        """Its gold band is where otherwise the status bar is."""
        return self.memory(PANEL, 4) == pixel(GOLD)

    def until(self, what, limit=20):
        """Waits until `what()` says something, and returns that."""
        end = time.time() + limit
        while time.time() < end:
            if got := what():
                return got
            time.sleep(0.01)
        raise AssertionError("it did not happen in %d s" % limit)

    def on_app(self, text, limit=10):
        """Where the app shows this text."""
        try:
            return self.until(lambda: self.picture().find_app(text), limit)
        except AssertionError:
            raise AssertionError("not on the app's screen: " + text) from None

    def tap_app(self, text):
        """Taps on a text of the app's."""
        answer = self.tap(*self.on_app(text))
        self.listen(quiet=0.1)
        return answer

    def press(self, label, page_age=0.8):
        """Presses a button of the vault's, once the page has been there for a while."""
        x, y, _ = self.until(lambda: self.picture().find_vault(label, (5,)))
        time.sleep(page_age)
        self.tap(x + 20, y + 20)
        time.sleep(0.1)

    def type(self, text):
        for part in re.findall(rb"[^\t\r]{1,32}|[\t\r]", text.encode()):       # tab and return are keys of their own
            self.send(b"GK" + struct.pack("<H", len(part)) + part)

    def pin(self, digits):
        return self.send(b"GU" + bytes([len(digits)]) + digits.encode())

    def close(self):
        self.qemu.kill()
        self.qemu.wait()
        self.uart.close()
        self.dir.cleanup()

    def __enter__(self):
        return self

    def __exit__(self, trouble, *_):
        try:
            if trouble and self.qemu.poll() is None:
                Phone.last_picture = self.picture()
        finally:
            self.close()


class Network(threading.Thread):
    """What the app finds on the internet. EL2 handles the app's request as it always does; in QEMU it has a few
    fixed answers and no network. Before the app reads the answer, it is replaced by the one of `site`.

    `site(method, url, body)` returns the status and the body."""

    def __init__(self, phone, site, app_elf="build/winnow_el1.elf"):
        super().__init__(daemon=True)
        self.gdb, self.site, self.asked = Debugger(phone.gdb_path), site, None
        symbols = subprocess.run(["nm", str(ROOT / app_elf)], capture_output=True, text=True, check=True).stdout
        # `el1_call_hvc` is two instructions. At the first, `hvc`, the request is in the ring; EL2 wipes it there.
        # At the second, `ret`, there is the answer.
        self.hvc = GUEST + int(re.search(r"^(\w+) T el1_call_hvc$", symbols, re.M).group(1), 16)
        self.breakpoint("Z", self.hvc)
        self.gdb.go()
        self.start()

    def breakpoint(self, kind, at):
        assert self.gdb.ask("%s0,%x,4" % (kind, at)) == "OK"

    def run(self):
        try:
            while True:
                stop = self.gdb.receive()
                self.gdb.ask("Hg" + re.search(r"thread:([^;]+)", stop).group(1))
                before = self.gdb.register(32) == self.hvc
                if before:
                    self.asked = self.request() if self.gdb.register(0) == CAP_CALL else None
                elif self.asked:
                    self.answer(*self.asked)
                self.breakpoint("z" if before else "Z", self.hvc)
                self.breakpoint("Z" if before else "z", self.hvc + 4)
                self.gdb.go()
        except (EOFError, OSError):
            pass            # the phone was switched off

    def slot(self, ring):
        head = struct.unpack("<I", self.gdb.read(SHARED + ring, 4))[0]
        return SHARED + ring + 4096 + (head - 1) % 8 * 16384

    def request(self):
        """The app's newest request, if it is one for the network."""
        slot = self.slot(REQUESTS)
        size, _, ident = struct.unpack("<IIQ", self.gdb.read(slot, 16))
        if b'"name":"http.' not in self.gdb.read(slot + 64, 64):
            return None
        return ident, json.loads(self.gdb.read(slot + 64, size))["args"]

    def answer(self, ident, args):
        status, body = self.site(args.get("method", "GET"), args["url"], args.get("bodyText", ""))
        text = json.dumps({"id": ident, "result": {"status": status, "body": body.encode().hex()}}).encode()
        self.gdb.write(self.slot(ANSWERS), struct.pack("<I", len(text)))
        self.gdb.write(self.slot(ANSWERS) + 64, text)
