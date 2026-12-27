# SPDX-License-Identifier: AGPL-3.0-or-later
"""The vault's Bitcoin signer from the outside, for `tools/test_btc_wallet.sh`.

Each part starts its own phone. The words are read from the picture, as a person reads them, and everything that must
follow from them is worked out by `btc_check.py`: the addresses, the digests, and every byte that must not turn up
anywhere else.
"""

import hashlib
import hmac
import json
import os
import random
import re
import struct
import subprocess
import sys
import time
import traceback
from pathlib import Path

import btc_check as btc
from qemu_phone import (ANSWERS, CAP_CALL, GUEST, GUEST_SIZE, PANEL, REQUESTS, ROOT, SCRATCH, SHARED, SHARED_SIZE,
                        Debugger, Network, Phone)

SHIPPED = "build/silo-lean-el2.Image"
WITH_FLASH = "build/wallettest/with_flash.Image"
WINNOW = "build/winnow_el1.img"
FAKE_WINNOW = "build/wallettest/as_winnow.img"
OTHER_APP = "build/wallettest/as_other.img"
PICTURES = ROOT / "build/wallettest/pictures"
UP = "ERR the vault's screen is up"
PIN = "246810"

TABLE = re.search(r'def text : String :=\s*"(.*?)"', (ROOT / "SiloEl2/Btc/Words.lean").read_text(), re.S).group(1)
TABLE = re.sub(r"\\\n\s*", "", TABLE)
WORDS = [TABLE[i:i + 8].strip() for i in range(0, len(TABLE), 8)]
# The list of BIP 39 as published, whatever the repository says
assert hashlib.sha256(("\n".join(WORDS) + "\n").encode()).hexdigest() == \
    "2f5eed53a4727b4bf8880d8f3f199efc90e58503646d9ff8eff3a2ed3b24dbda"

failures = 0


def check(what, ok, more=""):
    global failures
    failures += not ok
    print(("PASS " if ok else "FAIL ") + what + (f": {more}" if more and not ok else ""), flush=True)
    return ok


def keep(picture, name):
    PICTURES.mkdir(parents=True, exist_ok=True)
    picture.save(PICTURES / (name + ".png"))


def random_words(n=12):
    entropy = os.urandom(n // 3 * 4)
    bits = "".join(format(b, "08b") for b in entropy) + format(btc.sha256(entropy)[0], "08b")[:n // 3]
    return [WORDS[int(bits[i:i + 11], 2)] for i in range(0, len(bits), 11)]


# ---- Where secrets must not be --------------------------------------------------------------------------------------

LEAVES = [(change, i) for change in (False, True) for i in range(3)]


def look_for_secrets(phone, *wallets, leaves=LEAVES, app_knew_the_words=False):
    """In all that the phone ever sent, in the log it keeps, and in all the app can read. `wallets` are lists of words."""
    phone.uart.sendall(b"P")
    phone.listen(until=b"<EOF>\n")
    places = {"the serial line": bytes(phone.heard), "the log's memory": phone.memory(SCRATCH, 0x100000),
              "the shared pages": phone.memory(SHARED, 0x100000), "the app's memory": phone.memory(GUEST, GUEST_SIZE)}
    check("(the search sees what the phone sent and what the app has)",
          b"PONG" in places["the serial line"] and b'"result"' in places["the shared pages"])
    found = []
    for words in wallets:
        wallet = btc.Wallet(words)
        secrets = wallet.secrets(leaves) | {"entropy": btc.entropy_of(words, WORDS)}
        for place, data in places.items():
            lower = data.lower()
            for name, secret in secrets.items():
                # In bytes from either end, for a number may lie in memory with its last byte first; and in hex
                forms = [secret, secret[::-1], secret.hex().encode(), secret[::-1].hex().encode()]
                if any(form in (data if i < 2 else lower) for i, form in enumerate(forms)):
                    found.append(name + " in " + place)
            if app_knew_the_words and place == "the app's memory":
                continue
            for three in zip(words, words[1:], words[2:]):
                if re.search(rb"[^a-z]{1,8}".join(w.encode() for w in three), lower):
                    found.append("words in " + place)
                    break
    check("no words, entropy, seed or key in the log, the serial line or the app's memory", not found, found)


# ---- The app with bad intentions ------------------------------------------------------------------------------------

ORDERS = GUEST + 0x800000
CALL, LOAD, STORE = 1, 2, 3
REFUSED_READ = 0xFA017 << 44


class BadApp:
    """The test's own app. It says and does whatever it is told, one step at a time."""

    def __init__(self, phone):
        self.phone, self.gdb, self.ident = phone, Debugger(phone.gdb_path), 100
        self.gdb.go()

    def stopped(self, work):
        self.gdb.pause()
        try:
            return work()
        finally:
            self.gdb.go()

    def word(self, at, size=4):
        return int.from_bytes(self.gdb.read(at, size), "little")

    def put(self, texts, size=None):
        """Requests into the ring, as they are."""
        head = self.word(SHARED + REQUESTS)
        for text in texts:
            slot = SHARED + REQUESTS + 4096 + head % 8 * 16384
            head = (head + 1) % 2**32
            self.gdb.write(slot, struct.pack("<IIQ", len(text) if size is None else size, 0, 0))
            self.gdb.write(slot + 64, text[:16320])
        self.gdb.write(SHARED + REQUESTS, struct.pack("<I", head))

    def take(self):
        """The answers that have come."""
        head, tail = self.word(SHARED + ANSWERS), self.word(SHARED + ANSWERS + 64)
        out = []
        while tail != head:
            slot = SHARED + ANSWERS + 4096 + tail % 8 * 16384
            out.append(json.loads(self.gdb.read(slot + 64, self.word(slot)) or b"null"))
            tail = (tail + 1) % 2**32
        self.gdb.write(SHARED + ANSWERS + 64, struct.pack("<I", tail))
        return out

    def order(self, orders):
        self.gdb.write(ORDERS, b"".join(struct.pack("<6Q", kind, *more, *[0] * (5 - len(more)))
                                        for kind, *more in orders) + bytes(48))

    def results(self, n):
        return [self.word(ORDERS + 48 * i + 40, 8) for i in range(n)]

    def step(self, orders, texts=(), size=None):
        """One step of the app: what came of the orders, and the answers of the vault."""
        self.stopped(lambda: (self.put(texts, size), self.order(orders)))
        answer = self.phone.tap(500, 1000)
        assert answer.startswith("EL1 FB TAP") and " rc=1 " in answer, answer
        return self.stopped(lambda: (self.results(len(orders)), self.take()))

    def request(self, name, args):
        self.ident += 1
        return json.dumps({"id": self.ident, "name": name, "args": args}, separators=(",", ":")).encode()

    def raw(self, *texts, size=None):
        """Sends texts, all in one step, and returns the results."""
        return [a.get("result") for a in self.step([(CALL, CAP_CALL)], texts, size)[1]]

    def call(self, name, **args):
        return self.raw(self.request(name, args))[0]

    def outcome(self, ticket):
        return self.call("bitcoin.result", ticket=ticket)

    def screen_gone(self):
        self.phone.until(lambda: not self.phone.vault_is_up())
        self.phone.listen(quiet=0.2)

    def approve(self, ticket, button="Approve"):
        self.phone.press(button)
        self.screen_gone()
        return self.outcome(ticket)

    def new_wallet(self):
        ticket = self.call("bitcoin.create")["ticket"]
        words = self.phone.until(lambda: self.phone.picture().words())
        assert self.approve(ticket, "Saved") == {"ok": True, "state": "approved"}
        return words


def coin(n, sats, change=False, index=0):
    return {"txid": hashlib.sha256(b"coin %d" % n).hexdigest(), "vout": n, "sats": sats, "change": change, "index": index}


STRANGER = btc.Wallet(["legal", "winner", "thank", "year", "wave", "sausage", "worth", "useful", "legal", "winner",
                       "thank", "yellow"])


def pay(i, sats):
    return {"script": STRANGER.script(False, i).hex(), "sats": sats}


def shows_address(picture, address):
    """In groups of four, which a person compares one by one."""
    groups = [address[i:i + 4] for i in range(0, len(address), 4)]
    return all(picture.find_vault(g, (6, 5, 4)) for g in groups)


def money(sats):
    return "%d.%08d BTC" % divmod(sats, 10**8)


# ---- The real app ---------------------------------------------------------------------------------------------------

class Signet:
    """The network the app talks to: the coins of the test, and what the app sent out."""

    def __init__(self):
        self.coins, self.sent, self.asked = {}, [], []

    def __call__(self, method, url, body):
        assert url.startswith("https://mempool.space/signet/api/"), url
        what = url.split("/api/")[1]
        if method == "POST" and what == "tx":
            self.sent.append(body)
            return 200, btc.read_transaction(bytes.fromhex(body)).txid
        if what == "blocks/tip/height":
            return 200, "250000"
        if what == "v1/fees/recommended":
            return 200, '{"fastestFee":3,"halfHourFee":2,"hourFee":1,"minimumFee":1}'
        address = re.fullmatch(r"address/(\w+)/utxo", what)
        if method == "GET" and address:
            self.asked.append(address[1])
            return 200, json.dumps([{"txid": t, "vout": v, "status": {"confirmed": True, "block_height": 249000}, "value": s}
                                    for t, v, s in self.coins.get(address[1], [])], separators=(",", ":"))
        return 404, "no"


def app_shows_address(phone, address):
    """In one line or in two."""
    picture = phone.picture()
    return picture.find_app(address) is not None or any(
        picture.find_app(address[:n]) and picture.find_app(address[n:]) for n in range(len(address) - 1, 40, -1))


def receive_address_is(phone, address):
    phone.tap_app("Receive")
    phone.on_app("Copy")
    ok = app_shows_address(phone, address)
    keep(phone.picture(), "app_receive")
    phone.tap_app("Close")
    return ok


def type_payment(phone, address, sats):
    phone.tap_app("Send")
    phone.tap_app("Bitcoin address")
    phone.type(address + "\t")
    phone.type(str(sats) + "\r")
    phone.tap_app("Review payment")
    phone.on_app("Send payment")


def part_app():
    """The real app: a wallet, its address, a payment, and one that is declined."""
    with Phone(WINNOW, SHIPPED) as phone:
        phone.tap_app("Create new wallet")
        check("without a PIN no wallet is made, and the app says why",
              not phone.vault_is_up() and phone.on_app("Set a storage PIN first. Without one the phone cannot keep a wallet") is not None)
        keep(phone.picture(), "app_no_pin")
        phone.pin(PIN)

        phone.tap_app("Create new wallet")
        first = phone.until(lambda: phone.picture().words())
        keep(phone.picture(), "vault_words")
        check("the vault shows twelve words with a right checksum",
              len(first) == 12 and btc.entropy_of(first, WORDS) is not None, first)

        refused = {"GR": b"GR\x02", "GK": b"GK\x01\x00a", "GU": b"GU\x06111111", "GS": b"GS\x10\x00", "V": b"V", "N": b"N"}
        for name, command in refused.items():
            answer = phone.send(command, limit=5)
            check(f"while they are there the console command {name} is refused", answer.strip() == UP, repr(answer[:60]))
        phone.uart.sendall(b"P")
        log = phone.listen(until=b"<EOF>\n")
        check("the log can be read, and has none of the words in a row",
              b"PONG" in log and not re.search(rb"\W+".join(w.encode() for w in first[:2]), log))
        check("and the words are still there", phone.picture().words() == first)

        phone.press("Cancel")
        phone.until(lambda: not phone.vault_is_up())
        phone.on_app("Create new wallet", 20)
        check("after Cancel the app has no wallet", True)

        phone.tap_app("Create new wallet")
        words = phone.until(lambda: phone.picture().words())
        check("a second try shows other words", words != first and len(words) == 12)
        phone.press("Saved")
        phone.on_app("Receive", 20)
        wallet = btc.Wallet(words)
        check("after Saved the app has a wallet", True)
        check("the app shows the address that follows from the words", receive_address_is(phone, wallet.address()))

        # Two coins on the first address and one on the change address: 150,000 + 70,000 + 80,000 sats
        signet = Signet()
        coins = [("a1" * 32, 1, 150000, False), ("b2" * 32, 0, 70000, False), ("c3" * 32, 7, 80000, True)]
        for t, v, s, change in coins:
            signet.coins.setdefault(wallet.address(change), []).append((t, v, s))
        Network(phone, signet)
        phone.tap_app("Sync")
        phone.on_app("300,000 sats", 20)
        check("the app looks for coins at the wallet's own addresses, and only there",
              set(signet.asked) == {wallet.address(), wallet.address(True)}, signet.asked)
        keep(phone.picture(), "app_balance")

        to, sats = STRANGER.address(False, 7), 240000
        type_payment(phone, to, sats)
        keep(phone.picture(), "app_review")
        phone.tap_app("Send payment")
        phone.until(phone.vault_is_up)
        phone.until(lambda: phone.picture().find_vault("Approve", (5,)))
        screen = phone.picture()
        keep(screen, "vault_payment")
        check("before anybody approved nothing went out", not signet.sent)
        phone.press("Approve")
        phone.until(lambda: signet.sent)
        tx = btc.read_transaction(bytes.fromhex(signet.sent[0]))
        known = {(t, v): (s, wallet.script(change, 0)) for t, v, s, change in coins}
        spent = [known.get((t, v)) for t, v, _, _ in tx.inputs]
        check("the transaction spends the wallet's coins, each once", None not in spent and
              len({(t, v) for t, v, _, _ in tx.inputs}) == len(tx.inputs) == 3)
        check("every signature is right, by BIP 341 and BIP 340", btc.signatures_hold(tx, spent))
        fee = sum(s for s, _ in spent) - sum(s for s, _ in tx.outputs)
        back = 300000 - sats - fee
        check("it pays the person that was named, and the rest goes back to the wallet",
              sorted(tx.outputs) == sorted([(sats, STRANGER.script(False, 7)), (back, wallet.script(True, 0))]), tx.outputs)
        check("version 2, no scripts, replaceable, not before the block that was shown",
              tx.version == 2 and tx.lock_time == 250000 and all(s == b"" and q == 0xFFFFFFFD for _, _, s, q in tx.inputs))
        check("the vault's screen had shown that address, and those sums",
              shows_address(screen, to) and all(screen.find_vault(money(x)) for x in (sats, fee, back, sats + fee)) and
              screen.find_vault("Not before block 250,000"), fee)
        phone.on_app("Waiting for confirmation", 20)
        keep(phone.picture(), "app_sent")
        phone.tap_app("Close")

        phone.tap_app("Sync")
        phone.on_app("300,000 sats", 20)
        type_payment(phone, to, 1000)
        phone.tap_app("Send payment")
        phone.press("Decline")
        phone.until(lambda: not phone.vault_is_up())
        phone.on_app("You declined", 20)
        keep(phone.picture(), "app_declined")
        check("a declined payment is not sent, and the app says so", len(signet.sent) == 1)
        look_for_secrets(phone, first, words)


# ---- The finger and the clock ---------------------------------------------------------------------------------------

def part_finger():
    """When a touch counts, and what happens if nobody comes."""
    with Phone(FAKE_WINNOW, SHIPPED) as phone:
        phone.pin(PIN)
        app = BadApp(phone)
        first = app.new_wallet()

        def ask():
            """A payment is on the screen. Returns its ticket, and where Decline and Approve are."""
            ticket = app.call("bitcoin.sign", inputs=[coin(1, 50000)], outputs=[pay(0, 49000)], lockTime=0)["ticket"]
            phone.until(phone.vault_is_up)
            return ticket

        def middle(label):
            x, y, scale = phone.until(lambda: phone.picture().find_vault(label, (5,)))
            return x + 4 * scale * len(label), y + 4 * scale

        def still_asking(ticket):
            time.sleep(0.3)
            return phone.vault_is_up()

        ticket = ask()
        no, yes = middle("Decline"), middle("Approve")
        phone.press("Decline")
        app.screen_gone()
        check("Decline: the app hears that it was declined, and gets nothing",
              app.outcome(ticket) == {"ok": True, "state": "declined"})
        check("a ticket is gone once its answer was read", app.outcome(ticket).get("code") == "unknownTicket")

        # The clock is started before the page can be there, so the touch is early for sure if it takes less than 700 ms.
        for i in range(10):
            start = time.time()
            ticket = ask()
            phone.finger_down(*yes)
            took = time.time() - start
            if took < 0.7:
                break
            phone.tap(1, 1)
            phone.press("Decline")
            app.screen_gone()
            app.outcome(ticket)
        check("(the finger came down in the first 700 ms)", took < 0.7, took)
        time.sleep(1)
        phone.tap(*yes)
        check("a finger that came too early presses nothing, however long it stays", still_asking(ticket))
        phone.finger_down(*yes)
        phone.tap(500, 1700)
        check("down on Approve and up beside it: nothing", still_asking(ticket))
        phone.finger_down(*yes)
        phone.tap(*no)
        check("down on Approve and up on Decline: nothing", still_asking(ticket))
        phone.finger_down(*no)
        phone.tap(*yes)
        check("down on Decline and up on Approve: nothing", still_asking(ticket))
        phone.finger_down(500, 1700)
        phone.finger_down(*yes)
        phone.tap(*yes)
        check("down beside Approve and up on it: nothing", still_asking(ticket))
        phone.finger_down(*yes)
        phone.finger_down(500, 1700)
        phone.finger_down(*yes)
        check("a finger on Approve does nothing as long as it is there", still_asking(ticket))
        phone.tap(*yes)
        app.screen_gone()
        got = app.outcome(ticket)
        check("and when it is lifted there the payment is approved", got.get("state") == "approved" and "tx" in got, got)

        start = time.time()
        ticket = ask()
        time.sleep(110)
        check("after 110 seconds the vault still asks", phone.vault_is_up())
        phone.until(lambda: not phone.vault_is_up(), 30)
        check("after two minutes it has given up", 118 < time.time() - start < 126, time.time() - start)
        check("the screen is black afterwards", phone.picture().is_black())
        phone.listen()
        check("and the payment is declined", app.outcome(ticket) == {"ok": True, "state": "declined"})
        look_for_secrets(phone, first)


# ---- Several pages, many coins, two requests ------------------------------------------------------------------------

def part_pages():
    """The largest payment there is, page by page, and one request at a time."""
    with Phone(FAKE_WINNOW, SHIPPED) as phone:
        phone.pin(PIN)
        app = BadApp(phone)
        words = app.new_wallet()
        wallet = btc.Wallet(words)
        info = app.call("bitcoin.info")
        check("the vault gives out the public half of m/86'/1'/0', and that is all", info == {
            "ok": True, "exists": True, "network": "signet", "busy": False, "publicKey": wallet.account.public().hex(),
            "chainCode": wallet.account.chain.hex()}, info)

        coins = [coin(n, 10000 + n, change=n % 3 == 0, index=n % 5 * 1000) for n in range(64)]
        payments = [pay(i, 100000 + i) for i in range(4)]
        total = sum(c["sats"] for c in coins)
        fee = 9000
        rest = total - fee - sum(p["sats"] for p in payments)
        outputs = payments[:2] + [{"changeIndex": 12, "sats": rest}] + payments[2:]
        sign = app.request("bitcoin.sign", {"inputs": coins, "outputs": outputs, "lockTime": 0})
        first, second, third, waiting = app.raw(sign, app.request("bitcoin.create", {}), sign,
                                                app.request("bitcoin.info", {}))
        ticket = first["ticket"]
        check("while the person is being asked every other request gets `busy`",
              second["code"] == third["code"] == "busy" and waiting["busy"] is True)

        phone.until(lambda: phone.picture().find_vault("Page 1 of 4"))
        pictures = []
        for page in range(1, 5):
            picture = phone.until(lambda: (p := phone.picture()).find_vault(f"Page {page} of 4") and p)
            pictures.append(picture)
            keep(picture, f"vault_page_{page}")
            check(f"page {page} shows payment {page}", shows_address(picture, STRANGER.address(False, page - 1)) and
                  picture.find_vault(money(100000 + page - 1)))
            if page < 4:
                time.sleep(0.8)
                phone.tap(820, 2200)          # where Approve is on the last page
                time.sleep(0.2)
                check(f"page {page} has no Approve, and a touch where it will be does nothing",
                      picture.find_vault("Approve") is None and phone.vault_is_up() and
                      phone.picture().find_vault(f"Page {page} of 4"))
                phone.press("Next")
        check("the last page has the fee, the change and the sum", all(
            pictures[3].find_vault(money(x)) for x in (fee, rest, total - rest)))
        phone.press("Back")
        check("Back goes back", phone.until(lambda: phone.picture().find_vault("Page 3 of 4")))
        phone.press("Next")
        phone.until(lambda: phone.picture().find_vault("Page 4 of 4"))
        done = app.approve(ticket)
        tx = btc.read_transaction(bytes.fromhex(done["tx"]))
        spent = [(c["sats"], wallet.script(c["change"], c["index"])) for c in coins]
        check("64 coins: each is spent, in the order of the request",
              [(t, v) for t, v, _, _ in tx.inputs] == [(c["txid"], c["vout"]) for c in coins])
        check("64 signatures: every one is right, by BIP 341 and BIP 340", btc.signatures_hold(tx, spent))
        check("the outputs are those of the request", tx.outputs == [
            (o["sats"], bytes.fromhex(o["script"]) if "script" in o else wallet.script(True, 12)) for o in outputs])
        check("and so is the transaction's id", done["txid"] == tx.txid)

        # Change far away: a wallet that restores the words looks at the first addresses only
        for index in 999, 1000, 2**31 - 1:
            ticket = app.call("bitcoin.sign", inputs=[coin(1, 500000)], lockTime=0,
                              outputs=[pay(0, 300000), {"changeIndex": index, "sats": 199000}])["ticket"]
            phone.until(lambda: phone.picture().find_vault("Approve", (5,)))        # the button is drawn last
            picture = phone.picture()
            keep(picture, f"vault_change_{index}")
            said = [picture.find_vault(t) is not None for t in (
                f"To your address number {index:,}", "Other wallets may not find", "it from your recovery words.")]
            check(f"change to address {index}: the screen " + ("says how far away that is" if index >= 1000 else "says no more"),
                  picture.find_vault("Back to you") and said == [index >= 1000] * 3, said)
            app.approve(ticket, "Decline")

        # An answer that nobody reads
        ticket = app.call("bitcoin.showWords")["ticket"]
        shown = phone.until(lambda: phone.picture().words())
        check("the words can be shown again, and are the same", shown == words)
        phone.press("Done")
        app.screen_gone()
        check("afterwards the screen is black", phone.picture().is_black())
        later = app.call("bitcoin.showWords")["ticket"]
        phone.press("Done")
        app.screen_gone()
        check("an answer that nobody read gives way to the next request", later != ticket and
              app.outcome(ticket)["code"] == "unknownTicket" and app.outcome(later)["state"] == "approved")

        # Another wallet, from words the app was given
        ticket = app.call("bitcoin.erase")["ticket"]
        check("Erase shows whose wallet it is", phone.until(lambda: shows_address(phone.picture(), wallet.address())))
        phone.until(lambda: phone.picture().find_vault("Erase", (5,)))         # the button is drawn last
        keep(phone.picture(), "vault_erase")
        app.approve(ticket, "Erase")
        check("after Erase there is no wallet", app.call("bitcoin.info")["exists"] is False and
              app.call("bitcoin.showWords")["code"] == "noWallet")
        for n in 24, 12:
            old = random_words(n)
            ticket = app.call("bitcoin.import", words=" ".join(old))["ticket"]
            phone.until(phone.vault_is_up)
            check(f"{n} words: before the person agrees the vault shows their first address",
                  phone.until(lambda: shows_address(phone.picture(), btc.Wallet(old).address())))
            keep(phone.picture(), f"vault_restore_{n}")
            app.approve(ticket, "Restore")
            info = app.call("bitcoin.info")
            check(f"{n} words: then their wallet is there",
                  info.get("publicKey") == btc.Wallet(old).account.public().hex(), info)
            ticket = app.call("bitcoin.showWords")["ticket"]
            check(f"{n} words: and the vault shows the same words",
                  phone.until(lambda: phone.picture().words()) == old)
            app.approve(ticket, "Done")
            if n == 24:
                app.approve(app.call("bitcoin.erase")["ticket"], "Erase")
            look_for_secrets(phone, words, old)


# ---- Bad intentions -------------------------------------------------------------------------------------------------

def part_hostile():
    """An app that calls itself Winnow and tries everything."""
    with Phone(FAKE_WINNOW, SHIPPED) as phone:
        app = BadApp(phone)
        check("without a PIN: no wallet, and no import", app.call("bitcoin.create")["code"] == "noPin" and
              app.call("bitcoin.import", words=" ".join(random_words()))["code"] == "noPin")
        phone.pin(PIN)
        check("without a wallet there is nothing to show, erase or sign with", all(
            app.call(name, **args)["code"] == "noWallet" for name, args in (
                ("bitcoin.showWords", {}), ("bitcoin.erase", {}),
                ("bitcoin.sign", dict(inputs=[coin(1, 5000)], outputs=[pay(0, 4000)], lockTime=0)))))

        # While the words are up: requests and orders put into the app's memory from outside, and the console
        ticket = app.call("bitcoin.create")["ticket"]
        words = phone.until(lambda: phone.picture().words())
        app.stopped(lambda: (app.put([app.request("bitcoin.info", {}), app.request("bitcoin.result", {"ticket": ticket})]),
                             app.order([(CALL, 5, 1, 176, 1080 << 16 | 2424), (LOAD, PANEL + 1000000), (CALL, CAP_CALL)])))
        phone.type("hello")
        time.sleep(1)
        check("requests that are posted while the words are up wait, for no app runs",
              app.stopped(app.take) == [] and phone.picture().words() == words)
        phone.press("Cancel")
        app.screen_gone()
        phone.until(lambda: app.stopped(lambda: app.word(ORDERS + 96)) == 0)        # the last order is done
        (frame, stolen, _), answers = app.stopped(lambda: (app.results(3), app.take()))
        check("they are answered when the screen is gone, and there is no wallet",
              [a["result"].get("exists", a["result"].get("state")) for a in answers] == [False, "declined"], answers)
        check("the app finds the screen black and cannot read it", phone.picture().is_black() and
              stolen == REFUSED_READ and frame == 1, hex(stolen))

        words = app.new_wallet()
        wallet = btc.Wallet(words)
        places = {"the display": PANEL, "its middle": PANEL + 5000000, "its end": PANEL + 1080 * 2424 * 4 - 8,
                  "EL2's log": SCRATCH, "EL2's code": 0x40080000, "EL2's data": 0x41000000, "another guest": 0x52000000,
                  "the 32 MiB before the shared pages": 0x4A000000, "the page after them": SHARED + SHARED_SIZE,
                  "the page before the app's own": GUEST - 4096}
        read, _ = app.step([(LOAD, at) for at in places.values()])
        check("the app can read neither the display nor EL2's memory", read == [REFUSED_READ] * len(places),
              dict(zip(places, map(hex, read))))
        extra = phone.app_pages() ^ ({*range(SHARED, SHARED + SHARED_SIZE, 4096)} | {*range(GUEST, GUEST + GUEST_SIZE, 4096)})
        check("EL2's table for the app has its 64 MiB, the 2 MiB it shares with EL2, and no other page", not extra,
              f"{len(extra)} pages differ, from {min(extra, default=0):#x} to {max(extra, default=0):#x}")
        app.step([(STORE, PANEL, 2**64 - 1)])
        check("nor write on the display", phone.picture().is_black())

        # The old words' place in the app's keychain
        for service in "com.btcswift.app", "", "winnow_nv", "__el2_btc__":
            got = [app.call("keychain." + verb, service=service, key="signet_mnemonic", value="a b c")
                   for verb in ("get", "set", "get", "add", "attributes", "protect", "get", "delete")]
            check(f"keychain: `signet_mnemonic` in service {service!r} can be neither read nor made",
                  all(g.get("status") == -25300 for g in got), got)
        got = app.call("keychain.get", service="wallet", key="entropy", hex=True)
        check("keychain: the vault's own entry is not in it", got.get("status") == -25300, got)

        one = dict(inputs=[coin(1, 50000)], outputs=[pay(0, 49000)], lockTime=0)

        def but(**changes):
            return {**one, **changes}

        def input_but(**changes):
            return but(inputs=[{**coin(1, 50000), **changes}])

        def without(d, name):
            return {k: v for k, v in d.items() if k != name}

        big = 21 * 10**14
        cases = {
            "65 inputs": but(inputs=[coin(n, 1000) for n in range(65)]), "no inputs": but(inputs=[]),
            "no outputs": but(outputs=[]), "6 outputs": but(outputs=[pay(i, 1000) for i in range(6)]),
            "5 payments": but(outputs=[pay(i, 1000) for i in range(5)]),
            "two change outputs": but(outputs=[pay(0, 1000), {"changeIndex": 0, "sats": 20000}, {"changeIndex": 1, "sats": 28000}]),
            "the same coin twice": but(inputs=[coin(1, 50000), coin(1, 50000)]),
            "more out than in": but(outputs=[pay(0, 50001)]), "a payment of nothing": but(outputs=[pay(0, 0)]),
            "a coin of nothing": input_but(sats=0), "a coin above 21 million": input_but(sats=big + 1),
            "coins above 21 million together": but(inputs=[coin(1, big), coin(2, big)]),
            "sums that would wrap around": but(outputs=[pay(0, 2**63), pay(1, 2**63), pay(2, 49000)]),
            "a fee above 1000 sat/vB": but(inputs=[coin(1, 10**7)]), "a lock time that is a date": but(lockTime=500000000),
            "a lock time above 32 bits": but(lockTime=2**32), "a lock time in text": but(lockTime="0"),
            "no lock time": without(one, "lockTime"), "an extra field": but(note=1),
            "sats in text": input_but(sats="50000"), "negative sats": input_but(sats=-50000),
            "sats with a fraction": input_but(sats=50000.5), "sats above 64 bits": input_but(sats=2**64 + 50000),
            "a vout above 32 bits": input_but(vout=2**32), "an index above 32 bits": input_but(index=2**32),
            "a hardened index": input_but(index=2**31), "change as a number": input_but(change=1),
            "change as null": input_but(change=None), "a short txid": input_but(txid="ab" * 31),
            "a long txid": input_but(txid="ab" * 33), "a txid that is not hex": input_but(txid="zz" * 32),
            "a txid of odd length": input_but(txid="ab" * 31 + "a"), "an input that is a list": but(inputs=[[1]]),
            "inputs that are an object": but(inputs={}), "an input without a vout": but(inputs=[without(coin(1, 50000), "vout")]),
            "an input with an extra field": input_but(key="00"), "an output for both": but(outputs=[{**pay(0, 49000), "changeIndex": 0}]),
            "a script of no kind": but(outputs=[{"script": "51", "sats": 49000}]),
            "an OP_RETURN": but(outputs=[{"script": "6a0474657374", "sats": 49000}]),
            "a script with a byte too many": but(outputs=[{"script": pay(0, 1)["script"] + "00", "sats": 49000}]),
            "a script of 43 bytes": but(outputs=[{"script": "51" * 43, "sats": 49000}]),
            "an empty script": but(outputs=[{"script": "", "sats": 49000}]),
            "a hardened change index": but(outputs=[pay(0, 1000), {"changeIndex": 2**31, "sats": 48000}]),
            "arguments that are a list": [one], "arguments that are text": json.dumps(one), "null": None}
        for what, args in cases.items():
            got = app.raw(app.request("bitcoin.sign", args))[0]
            check("refused: " + what, (got.get("code") or got.get("kind")) in ("malformed", "badPayment") and
                  "ticket" not in got and not phone.vault_is_up(), got)

        plain = json.dumps(one, separators=(",", ":")).encode()
        ask = lambda args, name=b"bitcoin.sign": b'{"id":7,"name":"' + name + b'","args":' + args + b"}"
        texts = {
            "a field twice": ask(plain[:-1] + b',"lockTime":0}'), "sats twice": ask(plain.replace(b'"sats":49000', b'"sats":1,"sats":49000')),
            "args twice": b'{"id":7,"name":"bitcoin.sign","args":{},"args":' + plain + b"}",
            "the name twice": b'{"id":7,"name":"bitcoin.info","name":"bitcoin.sign","args":' + plain + b"}",
            "cut short": ask(plain)[:-20], "something behind it": ask(plain) + b"{}", "an exponent": ask(plain.replace(b"49000", b"49e3")),
            "zeros in front": ask(plain.replace(b"49000", b"049000")), "a bare minus": ask(plain.replace(b"49000", b"-")),
            "a NUL": ask(plain.replace(b"lockTime", b"lock\0ime")), "a call with another case": ask(b"{}", b"Bitcoin.erase"),
            "a call that is only a name": ask(b"{}", b"bitcoin"), "a call that does not exist": ask(b"{}", b"bitcoin.privateKey"),
            "the words by another name": ask(b"{}", b"bitcoin.exportWords"), "arguments where none belong": ask(b'{"force":true}', b"bitcoin.erase"),
            "a deep nest": ask(b"[" * 5000 + b"]" * 5000), "text without an end": b'{"id":7,"name":"bitcoin.' + b"a" * 16000,
            "nothing at all": b" ", "zeros": bytes(16320), "no JSON": os.urandom(4000), "a lone surrogate": ask(b'{"words":"\\ud800"}', b"bitcoin.import")}
        for what, text in texts.items():
            got = app.raw(text)
            said = got[0] if got else {}
            check("refused, as text: " + what, not phone.vault_is_up() and "ticket" not in said and "exists" not in said and
                  said.get("ok") is not True, got)
        app.raw(ask(plain), size=2**32 - 1)
        app.raw(b"x", size=0)
        check("a length that is a lie asks nobody", not phone.vault_is_up())

        def spoil(at, value):
            old = app.word(at)
            app.gdb.write(at, struct.pack("<I", value))
            return old
        for what, at, value in ("a head far ahead", SHARED + REQUESTS, 0x7FFFFFFF), ("no magic", SHARED + REQUESTS + 128, 0):
            old = app.stopped(lambda: spoil(at, value))
            app.step([(CALL, CAP_CALL)])
            app.stopped(lambda: spoil(at, old))
            check(f"a ring with {what} asks nobody, and afterwards the vault still answers",
                  not phone.vault_is_up() and app.call("bitcoin.info")["exists"] is True)

        random.seed(1)                          # the same nonsense each time
        good, wrong = ask(plain), []
        for _ in range(400):
            text = bytearray(good)
            for _ in range(random.randint(1, 3)):
                at = random.randrange(20, len(text))
                text[at:at + random.randint(0, 2)] = bytes(random.choices(b'{}[]",:0123456789truefalsn\\ \0\xff', k=random.randint(0, 2)))
            wrong.append(bytes(text))
        strange = asked = 0
        for i in range(len(wrong)):
            got = app.raw(wrong[i])
            if got and got[0] and "ticket" in got[0]:
                # Still a clear request: then what is asked must be what the text says
                asked += 1
                said = json.loads(wrong[i])["args"]
                paid = said["outputs"][0]
                picture = phone.until(lambda: (p := phone.picture()).find_vault("Decline", (5,)) and p)
                strange += not (picture.find_vault(money(paid["sats"])) and
                                shows_address(picture, btc.address_of(bytes.fromhex(paid["script"]))))
                phone.press("Decline")
                app.screen_gone()
            else:
                strange += phone.vault_is_up()
        check(f"400 requests with a few letters changed: refused, or shown as they are ({asked} of them)", strange == 0, strange)

        app.raw(app.request("bitcoin.sign", one))
        phone.press("Decline")
        app.screen_gone()
        ticket = app.call("bitcoin.sign", **one)["ticket"]
        phone.press("Approve")
        app.screen_gone()
        guesses = app.raw(*[app.request("bitcoin.result", {"ticket": t}) for t in (0, 1, ticket + 1, ticket - 1, 2**53)])
        check("a wrong ticket gets no answer, and takes nothing from the right one",
              [g.get("code") for g in guesses] == ["unknownTicket"] * 5 and app.outcome(ticket).get("state") == "approved", guesses)
        check("a ticket cannot be guessed: it is below 2^53, and high", 2**32 < ticket < 2**53, ticket)
        for what, bad in {"a wrong last word": wallet_words_off(words), "11 words": words[:11], "capitals": [w.upper() for w in words],
                          "two spaces": [" ".join(words[:6]) + " "] + words[6:], "nothing": []}.items():
            got = app.call("bitcoin.import", words=" ".join(bad))
            check("import refused: " + what, got["code"] in ("badWords", "walletExists") and not phone.vault_is_up(), got)
        got = app.call("bitcoin.create")
        check("a second wallet is refused", got["code"] == "walletExists")
        info = app.call("bitcoin.info")
        check("after all of that it is still the same wallet", info["publicKey"] == wallet.account.public().hex())
        app.step([])
        look_for_secrets(phone, words, app_knew_the_words=True)

    with Phone(OTHER_APP, SHIPPED) as phone:
        phone.pin(PIN)
        app = BadApp(phone)
        for name in "info", "create", "showWords", "erase", "import", "sign", "result":
            args = {"import": {"words": " ".join(words)}, "sign": one, "result": {"ticket": 1}}.get(name, {})
            got = app.call("bitcoin." + name, **args)
            check(f"another app: bitcoin.{name} is denied", got.get("kind") == "denied" and not phone.vault_is_up(), got)
        got = app.call("keychain.get", service="com.btcswift.app", key="signet_mnemonic")
        check("another app: no `signet_mnemonic`", got.get("status") == -25300, got)


def wallet_words_off(words):
    """The same words with a last one that makes the checksum wrong."""
    return next(bad for w in WORDS if btc.entropy_of(bad := words[:11] + [w], WORDS) is None)


# ---- Flash ----------------------------------------------------------------------------------------------------------

DISK, DISK_SIZE = 0x61000000, 341 * 4096
DISK_ID = struct.pack("<QQ", 0x1111222233334444, 0x5555666677778888)
SLOTS = [(340 - s) * 4096 for s in (0, 1)]        # the two snapshots, at the end of `klog`


def chacha_block(key, counter, nonce):
    start = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574, *struct.unpack("<8I", key), counter, *struct.unpack("<3I", nonce)]
    s = start[:]
    for _ in range(10):
        for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                           (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
            for x, y, z, n in (a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7):
                s[x] = (s[x] + s[y]) & 0xFFFFFFFF
                s[z] = ((s[z] ^ s[x]) << n | (s[z] ^ s[x]) >> 32 - n) & 0xFFFFFFFF
    return struct.pack("<16I", *((a + b) & 0xFFFFFFFF for a, b in zip(s, start)))


def chacha(key, nonce, data):
    """RFC 8439."""
    pad = b"".join(chacha_block(key, 1 + i, nonce) for i in range(len(data) // 64 + 1))
    return bytes(a ^ b for a, b in zip(data, pad))


def poly1305(key, head, text):
    once = chacha_block(key[0], 0, key[1])
    r, s = int.from_bytes(once[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF, int.from_bytes(once[16:32], "little")
    padded = lambda b: b + bytes(-len(b) % 16)
    data, sum_ = padded(head) + padded(text) + struct.pack("<QQ", len(head), len(text)), 0
    for i in range(0, len(data), 16):
        sum_ = (sum_ + int.from_bytes(data[i:i + 16] + b"\1", "little")) * r % (2**130 - 5)
    return ((sum_ + s) % 2**128).to_bytes(16, "little")


def flash_key(pin):
    root = hashlib.pbkdf2_hmac("sha256", pin.encode(), b"SILO_NV2_PIN_PBKDF2_V1" + DISK_ID, 4096)
    prk = hmac.new(DISK_ID, root, hashlib.sha256).digest()
    return hmac.new(prk, b"SILO_NV2_CHACHA20_POLY1305_V1\1", hashlib.sha256).digest()


def old_snapshot(words, pin, seq=3):
    """The settings as the build before this one saved them, with the wallet's words in them."""
    text = lambda b: struct.pack("<H", len(b)) + b
    plain = struct.pack("<IHH", 0x43564E53, 1, 32 | 128) + bytes(16) + struct.pack("<HBB", 23373, 0, 0) + bytes(4)
    plain += struct.pack("<HH", 5060, 0) + bytes(8) + struct.pack("<I", 5) + text(b"") * 10
    plain += struct.pack("<I", 0) + text(" ".join(words).encode()) + text(b"") * 2
    plain += struct.pack("<IIH", 0, 0, 0) + text(b"") * 10
    nonce = struct.pack("<I", seq) + os.urandom(8)
    head = b"SILO_NV2" + struct.pack("<II", 2, seq) + nonce + struct.pack("<I", len(plain))
    sealed = chacha(flash_key(pin), nonce, plain)
    return (head + sealed).ljust(4080, b"\0") + poly1305((flash_key(pin), nonce), head, sealed)


def open_snapshot(block, pin):
    """The settings in a block of the flash, or None."""
    if block[:8] != b"SILO_NV2":
        return None
    head, nonce, size = block[:32], block[16:28], struct.unpack("<I", block[28:32])[0]
    sealed = block[32:32 + size]
    assert poly1305((flash_key(pin), nonce), head, sealed) == block[4080:], "the seal is broken"
    return chacha(flash_key(pin), nonce, sealed)


def new_disk(snapshot=None):
    disk = bytearray(DISK_SIZE)
    disk[4096:4096 + 92] = (b"EFI PART" + bytes(48) + DISK_ID + struct.pack("<QII", 2, 4, 128)).ljust(92, b"\0")
    entry = struct.pack("<QQQQQQQ", 1, 2, 0, 0, 40, 340, 0) + "klog".encode("utf-16-le")
    disk[8192:8192 + len(entry)] = entry
    if snapshot:
        disk[SLOTS[0]:SLOTS[0] + 4096] = snapshot
    return bytes(disk)


def phone_with(disk, app=WINNOW):
    path = ROOT / f"build/wallettest/disk_{os.getpid()}"
    path.write_bytes(disk)
    phone = Phone(app, WITH_FLASH, ["-device", f"loader,file={path},addr={DISK:#x},force-raw=on"])
    path.unlink()
    return phone


def nothing_in_clear(disk, words):
    wallet = btc.Wallet(words)
    secrets = [*wallet.secrets(LEAVES).values(), btc.entropy_of(words, WORDS), " ".join(words[:3]).encode()]
    return not any(form in disk for s in secrets for form in (s, s[::-1], s.hex().encode()))


def part_flash():
    """The wallet of an older build, restarts, and what an erased wallet leaves behind."""
    assert open_snapshot(old_snapshot(["a", "b"], PIN), PIN)
    old = random_words()
    address = btc.Wallet(old).address()
    with phone_with(new_disk(old_snapshot(old, PIN))) as phone:
        phone.tap_app("Create new wallet")
        check("an old phone, before the PIN: no new wallet can be made over the old one", not phone.vault_is_up())
        check("a wrong PIN opens nothing", "ERR wrong_pin" in phone.pin("111111"))
        check("the right one does", "OK unlocked" in phone.pin(PIN))
        phone.listen()
        check("the words of the older build are the wallet now, with the same address", receive_address_is(phone, address))
        look_for_secrets(phone, old)
        disk = phone.memory(DISK, DISK_SIZE)

    fake = lambda disk: phone_with(disk, FAKE_WINNOW)
    with fake(disk) as phone:
        phone.pin(PIN)
        app = BadApp(phone)
        ticket = app.call("bitcoin.showWords")["ticket"]
        check("after a restart the vault shows those words", phone.until(lambda: phone.picture().words()) == old)
        app.approve(ticket, "Done")
        held = [open_snapshot(disk[at:at + 4096], PIN) for at in SLOTS]
        app.approve(app.call("bitcoin.erase")["ticket"], "Erase")
        disk = phone.memory(DISK, DISK_SIZE)
    both = [open_snapshot(disk[at:at + 4096], PIN) for at in SLOTS]
    pair = " ".join(old[:2]).encode()
    check("the snapshots had the old words, and after Erase neither has them", all(pair in (h or b"") for h in held) and
          all(b and pair not in b for b in both))
    with fake(disk) as phone:
        phone.pin(PIN)
        app = BadApp(phone)
        check("and after a restart the wallet is still gone", app.call("bitcoin.info")["exists"] is False)

    with phone_with(new_disk()) as phone:
        phone.tap_app("Create new wallet")
        check("a new phone without a PIN: no wallet", not phone.vault_is_up() and
              phone.on_app("Set a storage PIN first. Without one the phone cannot keep a wallet"))
        phone.pin(PIN)
        phone.tap_app("Create new wallet")
        words = phone.until(lambda: phone.picture().words())
        before = phone.memory(DISK, DISK_SIZE)
        # Setting the PIN has saved the settings once, so there are snapshots, but without a wallet.
        held = [open_snapshot(before[at:at + 4096], PIN) for at in SLOTS]
        check("before Saved none of the words is on the flash", len(words) == 12 and
              all(h and words[0].encode() + b" " + words[1].encode() not in h for h in held) and nothing_in_clear(before, words))
        phone.press("Saved")
        phone.on_app("Receive", 20)
        disk = phone.memory(DISK, DISK_SIZE)
    held = [open_snapshot(disk[at:at + 4096], PIN) for at in SLOTS]
    check("after Saved they are in both snapshots, and only sealed", all(h and " ".join(words).encode() in h for h in held) and
          nothing_in_clear(disk, words))
    with phone_with(disk) as phone:
        phone.pin(PIN)
        phone.listen()
        check("a restart later the address is the same", receive_address_is(phone, btc.Wallet(words).address()))
        look_for_secrets(phone, words)


PARTS = {name[5:]: f for name, f in list(globals().items()) if name.startswith("part_")}


def main():
    if len(sys.argv) == 2:
        try:
            PARTS[sys.argv[1]]()
        except Exception:
            if Phone.last_picture:
                keep(Phone.last_picture, "stopped_in_" + sys.argv[1])
            check("this part came to its end", False, "\n" + traceback.format_exc())
        return failures != 0
    for old in PICTURES.glob("*.png"):
        old.unlink()
    # The parts do not touch each other, so they run side by side.
    runs = {name: subprocess.Popen([sys.executable, __file__, name], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   text=True) for name in PARTS}
    bad = []
    for name, run in runs.items():
        out, _ = run.communicate()
        print(f"--- {name}: {PARTS[name].__doc__}\n{out}", flush=True)
        if run.returncode != 0:
            bad.append(name)
    print("=== BITCOIN WALLET TEST " + ("FAILED: " + ", ".join(bad) if bad else "PASSED") + " ===")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
