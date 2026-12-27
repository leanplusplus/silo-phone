#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# QEMU test of a Lean panic in the running system, with the real EL2 image and the real MailVault app:
#   1. MailVault panics on a tap: EL2 must load it again from the start, and never send the next tap
#      into the memory the panic left behind.
#   2. MailVault panics again as soon as it is loaded again: the launcher must come up.
#   3. EL2 itself panics: it must print the crash report and stop the machine (on a phone: crash
#      screen, then fastboot), not freeze.
# The panics are put in by changing one instruction of a copy of each image. Needs
# `tools/build_mailvault_el1.sh` and then `tools/build_el2.sh` (with LEAN_SILICON) to have run.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"
mkdir -p build/livepanic
for f in build/silo-lean-el2.elf build/silo-lean-el2.Image build/mailvault_el1.elf build/mailvault_el1.img \
         build/pixel_el1_fb.img; do
  [[ -f "$f" ]] || { echo "test_live_panic.sh: missing $f (run build_mailvault_el1.sh and build_el2.sh first)" >&2; exit 2; }
done

python3 - <<'PY'
import os, re, select, socket, struct, subprocess, sys, time

FAILED = 0


def check(name, ok, detail=""):
    global FAILED
    FAILED += not ok
    print(("PASS: " if ok else "FAIL: ") + name + ("" if ok else f" -- {detail}"))


def symbols(elf):
    out = subprocess.run(["nm", elf], capture_output=True, text=True, check=True).stdout
    return {p[2]: int(p[0], 16) for p in (l.split() for l in out.splitlines()) if len(p) == 3}


def panic_at_start(img, base, syms, name):
    """Makes function `name` jump to the runtime's overflow panic."""
    at = next(v for k, v in syms.items() if k.endswith("_" + name))
    off = (syms["lean_internal_panic_overflow"] - at) // 4
    struct.pack_into("<I", img, base + at, 0x14000000 | (off & 0x3FFFFFF))


def fnv1a64(data):
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & (2**64 - 1)
    return h


class Phone:
    def __init__(self, kernel, initrd):
        self.sock = "build/livepanic/uart.sock"  # relative: a socket path must be short
        self.p = subprocess.Popen(
            ["qemu-system-aarch64", "-M", "virt,virtualization=on,gic-version=3", "-cpu", "max", "-smp", "4",
             "-m", "2G", "-display", "none", "-serial", f"unix:{self.sock},server=on,wait=off",
             "-append", "silo_sim=1", "-kernel", kernel, "-initrd", initrd], stdin=subprocess.DEVNULL)
        self.s = socket.socket(socket.AF_UNIX)
        for _ in range(200):
            try:
                self.s.connect(self.sock)
                break
            except OSError:
                time.sleep(0.05)
        self.boot = self.read(180, b"protocol ready")
        time.sleep(4)
        self.read(1)

    def read(self, secs, until=None):
        buf, t0 = b"", time.time()
        while time.time() - t0 < secs:
            if select.select([self.s], [], [], 0.2)[0]:
                c = self.s.recv(65536)
                if not c:
                    break
                buf += c
                if until and until in buf:
                    break
        return buf.decode("utf-8", "replace")

    def cmd(self, data, secs=40, until=b"\n"):
        self.s.sendall(data)
        r = self.read(secs, until)
        print("   ", data[:2].decode(), "->", r.strip()[:160])
        return r

    def close(self):
        self.p.kill()
        self.p.wait()
        self.s.close()
        if os.path.exists(self.sock):
            os.unlink(self.sock)


def picture(reply):
    m = re.search(r" fb=(0x[0-9a-f]+)", reply)
    return m.group(1) if m else None


def nodes(text):
    """How many things are on the app's screen: 11 on the first one, more with the keyboard open"""
    m = re.search(r" nodes=(\d+)", text)
    return int(m.group(1)) if m else None


END = b"<EOF>\n"  # with the end of the line, or the next command takes that for its answer
LOOK, TAP = b"GS" + struct.pack("<h", 0), b"GT" + struct.pack("<HH", 300, 700)
TAB = b"GK" + struct.pack("<H", 1) + b"\t"  # opens the keyboard

print("1. MailVault panics on a tap...")
clean = open("build/mailvault_el1.img", "rb").read()


def broken_mailvault(name):
    img = bytearray(clean)
    plen = struct.unpack_from("<Q", img, 8)[0]
    panic_at_start(img, 64, symbols("build/mailvault_el1.elf"), name)
    struct.pack_into("<Q", img, 16, fnv1a64(img[64:64 + plen]))
    return img


open("build/livepanic/mailvault.img", "wb").write(broken_mailvault("Host_handleTap"))
ph = Phone("build/silo-lean-el2.Image", "build/livepanic/mailvault.img")
try:
    first = picture(ph.cmd(LOOK))
    ph.cmd(TAB)
    moved = picture(ph.cmd(LOOK))
    check("the app runs and takes keys before the panic", first and moved and first != moved, (first, moved))
    tap = ph.cmd(TAP)
    after = picture(ph.cmd(LOOK))
    # not the same picture as at first: the network has come up since then
    check("after the panic the app is back at its first screen, not in the old memory",
          after != moved and nodes(tap) == nodes(ph.boot), (nodes(ph.boot), tap))
    log = ph.cmd(b"P", 30, END)
    check("EL2 says that the app stopped", "MailVault v3 EL1 stopped on an error" in log, "no such line in the log")
    ph.cmd(TAB)
    again = picture(ph.cmd(LOOK))
    check("and takes keys again", again not in (None, after), again)
finally:
    ph.close()

print("2. MailVault, opened from the launcher, panics each time it is loaded...")
el2 = bytearray(open("build/silo-lean-el2.Image", "rb").read())
at = el2.find(clean)  # the copy EL2 loads
assert at > 0, "MailVault is not in the EL2 image"
el2[at:at + len(clean)] = broken_mailvault("host_warm_event")
open("build/livepanic/el2.Image", "wb").write(el2)
ph = Phone("build/livepanic/el2.Image", "build/pixel_el1_fb.img")
try:
    launcher = picture(ph.cmd(LOOK))
    ph.cmd(b"GT" + struct.pack("<HH", 540, 770))  # the MailVault button
    log = ph.cmd(b"P", 30, END)
    after = picture(ph.cmd(LOOK))
    check("the launcher comes up again", "stopped again; back to the launcher" in log and after == launcher,
          (launcher, after))
finally:
    ph.close()

print("3. EL2 panics...")
el2 = bytearray(open("build/silo-lean-el2.Image", "rb").read())
panic_at_start(el2, 0, symbols("build/silo-lean-el2.elf"), "Core_handleEl1Scroll")
open("build/livepanic/el2.Image", "wb").write(el2)
ph = Phone("build/livepanic/el2.Image", "build/mailvault_el1.img")
try:
    ph.s.sendall(LOOK)
    out = ph.read(30)
    try:
        ph.p.wait(5)
    except subprocess.TimeoutExpired:
        pass
    check("a panic in EL2 prints the crash report", "Unknown/UDF" in out, out[-200:])
    check("and does not leave the machine frozen", ph.p.poll() is not None, "still running")
finally:
    ph.close()

print("=== LIVE PANIC TEST " + ("FAILED ===" if FAILED else "PASSED ==="))
sys.exit(1 if FAILED else 0)
PY
