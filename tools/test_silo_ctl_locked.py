#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Test of what `silo_ctl.py` does when the phone is at the PIN screen: it must say so at once, and fail.

No phone, USB or real fastboot is used. A small program on a socket plays the phone, and a script plays `fastboot`.
"""
import os
import pathlib
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
LOCKED = "ERR locked: enter the PIN first"
ANSWERS = {b"P": b"PONG\nthe boot log\n<EOF>\n", b"EZ": b"FAULTS 0\n", b"F": b"FASTBOOT_REBOOT\n"}
checks = failed = 0


class Phone:
    """Answers one connection after another. As the real one, it answers a refused command only after a pause."""

    def __init__(self, path, locked, fastboot_flag):
        self.locked, self.flag = locked, fastboot_flag
        self.server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.server.bind(str(path))
        self.server.listen(4)
        threading.Thread(target=self.run, daemon=True).start()

    def run(self):
        while True:
            try:
                conn, _ = self.server.accept()
            except OSError:
                return
            with conn:
                self.talk(conn)

    def talk(self, conn):
        conn.settimeout(0.5)
        got = b""
        while True:
            try:
                more = conn.recv(65536)
            except TimeoutError:
                more = None
            except OSError:
                return
            if more:
                got += more
                continue
            if got == b"F" and not self.locked:   # with or without somebody who waits for the answer
                self.flag.touch()
            if more is not None:
                return
            if got:
                conn.sendall(LOCKED.encode() + b"\n" if self.locked else ANSWERS.get(got, b"?\n"))
            got = b""


def run(args, locked, in_fastboot=False):
    """Exit code (none after 10 s), seconds and output of one command, and what it asked `fastboot` for"""
    with tempfile.TemporaryDirectory() as d:
        tmp = pathlib.Path(d)
        flag, asked = tmp / "in_fastboot", tmp / "asked"
        if in_fastboot:
            flag.touch()
        fake = tmp / "fastboot"
        fake.write_text(f'#!/bin/sh\necho "$*" >> {asked}\n[ -e {flag} ] && echo "TESTPHONE fastboot"\nexit 0\n')
        fake.chmod(0o755)
        phone = Phone(tmp / "usb", locked, flag)
        env = {k: v for k, v in os.environ.items() if not k.startswith("SILO_")}
        env.update(PATH=f"{tmp}:{env['PATH']}", ANDROID_SERIAL="TESTPHONE", SILO_QEMU_SOCK=str(tmp / "usb"))
        start = time.monotonic()
        try:
            p = subprocess.run([sys.executable, str(HERE / "silo_ctl.py"), *args], env=env, cwd=tmp,
                               stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=10)
            rc, out = p.returncode, p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            rc, out = None, ""
        phone.server.close()
        return rc, time.monotonic() - start, out, asked.read_text() if asked.exists() else ""


def check(name, ok, seen):
    global checks, failed
    checks += 1
    failed += not ok
    print(("PASS: " if ok else "FAIL: ") + name + ("" if ok else f"\n      {seen}"))


def main():
    sys.path.insert(0, str(HERE))
    import silo_ctl

    with tempfile.TemporaryDirectory() as d:
        app, boot = pathlib.Path(d) / "app.img", pathlib.Path(d) / "boot.img"
        code = bytes(i * 7 & 255 for i in range(6000))
        app.write_bytes(struct.pack("<QQQ40s", silo_ctl.EL1_FB_MAGIC, len(code), silo_ctl._fnv1a64(code), b"") + code)
        kernel = bytearray(16384)
        struct.pack_into("<I", kernel, 56, 0x644D5241)
        boot.write_bytes(boot_image(bytes(kernel)))
        for args in (["log"], ["faults"], ["reboot-fb"], ["deploy", "x.img"], ["dialer"], ["cell-up"],
                     ["screenshot", "x.png"], ["load-el1-fb", str(app)], ["ota-boot-b", str(boot)], ["send", "?"]):
            rc, sec, out, asked = run(args, locked=True)
            check(f"locked, {args[0]}: says so and fails at once",
                  rc == 1 and sec < 6 and LOCKED in out and "unlock-pin" in out and "Traceback" not in out
                  and "boot x.img" not in asked, f"rc={rc} after {sec:.1f} s: {out!r}")
        rc, sec, out, asked = run(["deploy", "x.img"], locked=True, in_fastboot=True)
        check("deploy to a phone that then asks for the PIN: no log, and no success",
              rc == 1 and sec < 6 and LOCKED in out and "boot x.img" in asked, f"rc={rc} after {sec:.1f} s: {out!r}")
    for args, want in ((["log"], "the boot log"), (["faults"], "FAULTS 0"), (["reboot-fb"], "Fastboot ready"),
                       (["deploy", "x.img"], "the boot log")):
        rc, sec, out, asked = run(args, locked=False)
        check(f"open, {args[0]}: works as before", rc == 0 and want in out, f"rc={rc} after {sec:.1f} s: {out!r}")
    print(f"=== SILO_CTL LOCKED TEST {'FAILED' if failed else 'PASSED'}: {checks} checks, {failed} failed ===")
    return 1 if failed else 0


def boot_image(kernel):
    """An Android boot image with this kernel and nothing else"""
    return struct.pack("<8sII24xI", b"ANDROID!", len(kernel), 0, 4).ljust(4096, b"\0") + kernel


if __name__ == "__main__":
    raise SystemExit(main())
