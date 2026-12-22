#!/usr/bin/env python3
"""Offline host visual & interactive verification harness for SiloEl1.WireRender + FontAtlas.

Executes the REAL Lean 4 `SiloEl1.FontAtlas` and `SiloEl1.WireRender` code via
`lake env lean --run`, captures the exact draw command stream (`fillRect`,
`blendRect`, `blendGlyph`) plus verbatim `FontAtlas.atlasData`, runs Lean-side
`auditVisual` + `hitTestAction` + scroll + blend bit-exact unit assertions, and
rasterizes crisp PNG previews using the exact integer 4-bit alpha RLE algorithm
from `el1_lean/El1NativeHal.lean` (zero floating point, zero PIL dependency).
"""

import argparse
import json
import os
import struct
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path


def write_png_rgb(path: Path, width: int, height: int, rgb_bytes: bytearray) -> None:
    """Write an 8-bit RGB PNG using only Python stdlib (struct + zlib)."""
    stride = width * 3
    raw = bytearray((stride + 1) * height)
    dst = 0
    src = 0
    for _ in range(height):
        raw[dst] = 0  # filter type None
        raw[dst + 1 : dst + 1 + stride] = rgb_bytes[src : src + stride]
        dst += stride + 1
        src += stride

    def chunk(tag: bytes, data: bytes) -> bytes:
        crc = zlib.crc32(tag + data) & 0xFFFFFFFF
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    idat = zlib.compress(bytes(raw), level=6)
    png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr) + chunk(b"IDAT", idat) + chunk(b"IEND", b"")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(png)


def decor(**kw):
    d = {
        "tone": "standard", "mono": False, "badge": False, "centered": False,
        "symbol": "", "chevron": False, "swipe": "none", "selected": False,
        "menu": False, "key": "", "pointer": "", "selectable": False,
    }
    d.update(kw)
    return d


def j_text(s, style="body", dec=None, nid=""):
    o = {"t": "text", "s": s, "style": style}
    if dec: o["decor"] = dec
    if nid: o["id"] = nid
    return o


def j_btn(label, role="plain", enabled=True, dec=None, nid=""):
    o = {"t": "button", "label": label, "role": role, "enabled": enabled}
    if dec: o["decor"] = dec
    if nid: o["id"] = nid
    return o


def j_row(cs, dec=None, nid=""):
    o = {"t": "row", "c": cs}
    if dec: o["decor"] = dec
    if nid: o["id"] = nid
    return o


def j_col(cs, dec=None, nid=""):
    o = {"t": "col", "c": cs}
    if dec: o["decor"] = dec
    if nid: o["id"] = nid
    return o


def j_list(cs, nid=""):
    o = {"t": "list", "c": cs}
    if nid: o["id"] = nid
    return o


def j_section(header, footer, cs, nid=""):
    o = {"t": "section", "header": header, "footer": footer, "c": cs}
    if nid: o["id"] = nid
    return o


def j_labeled(label, value, dec=None, nid=""):
    o = {"t": "labeled", "label": label, "value": value}
    if dec: o["decor"] = dec
    if nid: o["id"] = nid
    return o


def j_input(kind, label, placeholder, value, submits=False, nid=""):
    o = {"t": "input", "kind": kind, "label": label, "placeholder": placeholder, "value": value, "submits": submits}
    if nid: o["id"] = nid
    return o


def j_screen(title, cs, back=False, refreshable=False, large_title=True, depth=0):
    return {
        "t": "screen", "title": title, "back": back, "refreshable": refreshable,
        "largeTitle": large_title, "depth": depth, "c": cs,
    }


def j_toolbar(cs, placement="trailing"):
    return {"t": "toolbar", "placement": placement, "c": cs}


def j_spacer():
    return {"t": "spacer"}


def j_divider():
    return {"t": "divider"}


def j_icon(name, dec=None):
    o = {"t": "icon", "name": name}
    if dec: o["decor"] = dec
    return o


def j_toggle(label, on, nid=""):
    o = {"t": "toggle", "label": label, "on": on}
    if nid: o["id"] = nid
    return o


def j_picker(label, options, selected, nid=""):
    o = {"t": "picker", "label": label, "options": options, "selected": selected}
    if nid: o["id"] = nid
    return o


def j_stepper(label, value, lo, hi, detail="", nid=""):
    o = {"t": "stepper", "label": label, "value": value, "lo": lo, "hi": hi, "detail": detail}
    if nid: o["id"] = nid
    return o


def j_disclosure(title, expanded, cs, nid=""):
    o = {"t": "disclosure", "title": title, "expanded": expanded, "c": cs}
    if nid: o["id"] = nid
    return o


def j_sheet(title, cs, dismissable=True, large_title=False, size="large"):
    return {
        "t": "sheet", "title": title, "dismissable": dismissable,
        "largeTitle": large_title, "size": size, "c": cs,
    }


def j_qr(text):
    return {"t": "qr", "text": text}


def mailvault_row(mid, sender, subject, preview, time_str, label="", to_read=False, marks=""):
    """Exact Wire JSON structure emitted by MailVault's `MV.rowView` including hidden `rowActions`."""
    top_children = [
        j_btn(sender, "plain", True, decor(chevron=True), f"open-{mid}"),
        j_spacer(),
    ]
    if label:
        top_children.append(j_text(label, "caption2", decor(tone="negative")))
    if to_read:
        top_children.append(j_text("to read", "caption2", decor(tone="tint", symbol="bookmark.fill")))
    top_children.append(j_text(time_str, "caption2", decor(tone="secondary")))

    col_children = [
        j_row(top_children),
        j_text(subject, "subheadline"),
    ]
    if preview:
        col_children.append(j_text(preview, "caption", decor(tone="secondary")))
    if marks:
        col_children.append(j_text(marks, "caption2", decor(tone="secondary")))

    # Hidden swipe / menu row actions (MUST be skipped by WireRender, matching App/View.lean!)
    col_children.extend([
        j_btn("Done", "plain", True, decor(menu=True, swipe="leading", tone="positive", symbol="checkmark"), f"done-{mid}"),
        j_btn("Snooze", "plain", True, decor(menu=True, swipe="trailing", tone="warning", symbol="clock"), f"snooze-{mid}"),
        j_btn("Expire now", "plain", True, decor(menu=True, swipe="none", tone="negative", symbol="trash"), f"expire-{mid}"),
    ])
    return j_col(col_children, nid=f"mail-{mid}")


def build_mailvault_inbox_json() -> dict:
    """Realistic synthetic MailVault v3 Inbox matching `MV.view` + `MailVaultEl1.adaptForSilo`."""
    rows = [
        mailvault_row(
            "m1", "Ada Lovelace",
            "Notes on the Analytical Engine compiler pass",
            "Attached the revised tables and verification checks for tomorrow's session.",
            "10:42", to_read=True, marks="📎 · kept",
        ),
        mailvault_row(
            "m2", "Security Notices",
            "New device key verified for MailVault Epoch 14",
            "Hardware P-256 enclave key registered via RFC 9180 HPKE seal.",
            "09:15", marks="kept",
        ),
        mailvault_row(
            "m3", "Linus Review Bot",
            "Re: ARM64 Stage-2 page table alignment check",
            "All 18 invariant assertions passed on 4 KiB granule hardware targets.",
            "Yesterday", marks="expires in 6d",
        ),
        mailvault_row(
            "m4", "Promo Sender",
            "Limited time offer — verify your mailbox",
            "Click here to confirm external relay delivery preferences.",
            "Dec 18", label="spam",
        ),
    ]
    section_items = []
    for idx, r in enumerate(rows):
        if idx > 0:
            section_items.append(j_divider())
        section_items.append(r)
    section_items.append(j_divider())
    section_items.append(j_btn("Older mail", "plain", True, nid="older"))

    return j_screen(
        "Inbox",
        [
            j_toolbar([j_btn("Sync", "plain"), j_btn("Silo", "plain")]),
            j_row([
                j_btn("Search", "secondary"),
                j_btn("Write", "secondary"),
                j_btn("Settings", "secondary"),
            ]),
            j_col([
                j_row([
                    j_text("1 looks like spam or phishing", "footnote", nid="labelled"),
                    j_spacer(),
                    j_btn("Move 1 to Junk", "plain", True, nid="move-to-junk"),
                ]),
                j_text("4 messages · encrypted vault synced", "caption2", decor(tone="secondary"), nid="status"),
            ]),
            j_list([
                j_section("INBOX", "Messages expire automatically after 90 days unless kept.", section_items),
            ]),
        ],
        back=False,
        refreshable=True,
        large_title=True,
    )


def build_mailvault_locked_kbd_json() -> dict:
    """Realistic MailVault Locked + On-Screen QWERTY Keyboard matching `MV.lockedView` + `MailVaultEl1.kbdSection`."""
    kbd_rows = [
        ["1", "2", "3", "4", "5", "6", "7", "8", "9", "0"],
        ["q", "w", "e", "r", "t", "y", "u", "i", "o", "p"],
        ["a", "s", "d", "f", "g", "h", "j", "k", "l"],
        ["Aa", "z", "x", "c", "v", "b", "n", "m", "<="],
        ["SYM", "SPC", "CLR", "OK"],
    ]
    kbd_wire_rows = [
        j_row([j_btn(k, "primary" if k == "OK" else "secondary") for k in row])
        for row in kbd_rows
    ]
    return j_screen(
        "MailVault",
        [
            j_toolbar([j_btn("Silo", "plain")]),
            j_col([
                j_row([j_icon("lock.shield", decor(tone="tint")), j_text("Open your vault", "title")]),
                j_input("plain", "Vault address", "https://vault.example.test", "https://vault.example.test", False, "origin"),
                j_input("secure", "Passphrase", "Passphrase", "correct-horse-battery", True, "passphrase"),
                j_btn("Unlock", "primary", True, nid="unlock"),
                j_text("The mail on this device is kept, sealed. The passphrase opens it again.", "footnote", decor(tone="secondary")),
            ]),
            j_section(
                "Connection & Setup",
                "",
                [
                    j_labeled("Wi-Fi", "Connected", decor(badge=True, tone="positive")),
                    j_labeled("Vault Config", "https://vault.example.test"),
                ],
            ),
            j_section(
                "Passphrase: *********************_",
                "Aa/aa: case | SYM/abc: symbols | <=: del",
                kbd_wire_rows,
            ),
        ],
        back=False,
        large_title=True,
    )


def winnow_payment_row(txid, direction_arrow, title, label, status, amount_str, tone):
    return j_row([
        j_icon(direction_arrow, decor(tone=tone)),
        j_col([
            j_btn(title, "plain", True, decor(chevron=True), f"pay-{txid}"),
            j_text(f"{label} · {status}", "caption", decor(tone="secondary")),
        ]),
        j_spacer(),
        j_text(amount_str, "body", decor(tone=tone)),
    ])


def build_winnow_home_json(with_receive_sheet: bool = False) -> dict:
    """Realistic synthetic Winnow Signet Home matching `WinnowApp/Home.lean` + `WinnowEl1.injectBackToSilo`."""
    children = [
        j_toolbar([j_btn("Settings", "plain"), j_btn("Silo", "plain")]),
        j_list([
            j_section(
                "",
                "",
                [
                    j_btn("Signet Wallet", "plain", True, decor(symbol="person.crop.circle"), "wallet-name"),
                    j_col([
                        j_text("Balance", "caption", decor(tone="secondary")),
                        j_text("148,500 sats", "largeTitle", nid="balance"),
                        j_row([
                            j_row([
                                j_icon("checkmark.circle", decor(tone="positive")),
                                j_text("Up to date · block 241,890", "caption", decor(tone="secondary")),
                            ]),
                            j_spacer(),
                            j_text("Signet · test coins", "caption", decor(badge=True, tone="warning"), "network-tag"),
                        ]),
                    ]),
                ],
            ),
            j_section(
                "",
                "",
                [
                    j_row([
                        j_btn("Receive", "secondary", True, decor(symbol="arrow.down.left"), "receive-btn"),
                        j_btn("Send", "primary", True, decor(symbol="arrow.up.right"), "send-btn"),
                    ]),
                ],
            ),
            j_section(
                "Activity",
                "",
                [
                    winnow_payment_row("tx1", "arrow.down.left", "Signet Faucet", "Test coins", "Confirmed", "+100,000 sats", "positive"),
                    j_divider(),
                    winnow_payment_row("tx2", "arrow.up.right", "Alice Taproot", "Coffee demo", "Confirmed", "-12,500 sats", "negative"),
                    j_divider(),
                    winnow_payment_row("tx3", "arrow.down.left", "Channel Refund", "Invoice 04", "Pending", "+61,000 sats", "positive"),
                ],
            ),
            j_section(
                "Network & Fee Controls",
                "Each network has its own wallet. Signet uses test coins with no value.",
                [
                    j_disclosure(
                        "Signet Preferences",
                        True,
                        [
                            j_picker("Network", ["Signet", "Testnet4"], 0, "net-picker"),
                            j_divider(),
                            j_toggle("Auto-sync over Wi-Fi", True, "wifi-toggle"),
                            j_divider(),
                            j_stepper("Fee rate", 2, 1, 50, "2 sat/vB", "fee-stepper"),
                        ],
                        "signet-prefs",
                    ),
                ],
            ),
        ]),
    ]
    if with_receive_sheet:
        children.append(
            j_sheet(
                "Receive Signet Bitcoin",
                [
                    j_qr("bitcoin:tb1p0exampletaprootaddress9q8w7e6r5t4y3u2i1o0p9a8s7d6f"),
                    j_labeled("Address", "tb1p0example...d6f", decor(mono=True)),
                    j_text("Only send Signet test coins to this BIP86 Taproot address.", "caption", decor(tone="secondary", centered=True)),
                    j_row([
                        j_btn("Fresh address", "secondary", True, nid="fresh-addr"),
                        j_btn("Copy address", "primary", True, nid="copy-addr"),
                    ]),
                ],
                dismissable=True,
                size="large",
            )
        )
    return j_screen("Winnow", children, back=False, large_title=True)


def make_lean_harness(cases_path: Path, out_dir: Path) -> str:
    return f'''import SiloEl1.FontAtlas
import SiloEl1.WireRender

open SiloEl1 SiloEl1.WireRender

private def toSignedI64 (u : UInt64) : Int :=
  if u >= 0x8000000000000000 then -((0x10000000000000000 - u.toNat : Nat) : Int)
  else (u.toNat : Int)

private def renderOne (name : String) (w h : Nat) (jsonPath : System.FilePath)
    (focusPath : Option (List Nat)) (outCmdPath : System.FilePath) : IO RenderState := do
  let json ← IO.FS.readFile jsonPath
  let cmdsRef ← IO.mkRef (#[] : Array String)
  let b : Backend := {{
    width := w
    height := h
    fillRect := fun x y rw rh col => do
      cmdsRef.modify (·.push s!"F {{x}} {{y}} {{rw}} {{rh}} {{col.toNat}}")
    blendRect := fun x y rw rh col alpha => do
      cmdsRef.modify (·.push s!"B {{x}} {{y}} {{rw}} {{rh}} {{col.toNat}} {{alpha.toNat}}")
    blendGlyph := fun gx gy cx0 cy0 cx1 cy1 _atlas off len gw fg => do
      cmdsRef.modify (·.push s!"G {{toSignedI64 gx}} {{toSignedI64 gy}} {{cx0}} {{cy0}} {{cx1}} {{cy1}} {{off.toNat}} {{len.toNat}} {{gw.toNat}} {{fg.toNat}}")
  }}
  let st0 := setFocus (WireRender.init (Config.forViewport w h true)) focusPath
  match ← renderJson b st0 json with
  | .error e => throw (IO.userError s!"renderJson failed for {{name}}: {{e}}")
  | .ok st =>
    let issues := auditVisual st
    let cmds ← cmdsRef.get
    IO.FS.writeFile outCmdPath ("\\n".intercalate cmds.toList ++ "\\n")
    IO.println s!"CASE {{name}} {{w}}x{{h}} nodes={{st.nodes.size}} glyphs={{st.glyphCount}} cmds={{cmds.size}} issues={{issues.size}} maxScroll={{st.maxScrollY.toNat}}"
    for iss in issues do
      IO.println s!"  ISSUE [{{iss.kind}}] {{iss.label}}: {{iss.detail}} rect=({{toSignedI64 iss.rect.x}},{{toSignedI64 iss.rect.y}},{{toSignedI64 iss.rect.w}},{{toSignedI64 iss.rect.h}})"
    if issues.size > 0 then
      throw (IO.userError s!"auditVisual reported {{issues.size}} issue(s) on {{name}}")
    return st

private def centerOf (r : Rect) : S64 × S64 :=
  (r.x + r.w / 2, r.y + r.h / 2)

private def findNodeByLabel (st : RenderState) (lbl : String) : Option HitNode :=
  st.nodes.find? (fun n => n.label == lbl && !n.obscured)

private def findNodeByRole (st : RenderState) (role : String) : Option HitNode :=
  st.nodes.find? (fun n => n.role == role && !n.obscured)

def main : IO Unit := do
  -- 1. Dump verbatim FontAtlas.atlasData for bit-exact host rasterization
  IO.FS.writeFile "{out_dir}/atlas_data.txt" FontAtlas.atlasData

  -- 2. Verify FontAtlas integer blend4Argb & blend8Argb vectors
  let b0 := FontAtlas.blend4Argb 0xFF0B1120 0xFFF8FAFC 0
  let b15 := FontAtlas.blend4Argb 0xFF0B1120 0xFFF8FAFC 15
  let b8 := FontAtlas.blend4Argb 0xFF000000 0xFFFFFFFF 8
  if b0 != 0xFF0B1120 || b15 != 0xFFF8FAFC || b8 != 0xFF888888 then
    throw (IO.userError s!"blend4Argb vector mismatch: b0={{b0}} b15={{b15}} b8={{b8}}")
  IO.println s!"BLEND_CHECK OK b0={{b0}} b8={{b8}} b15={{b15}}"

  -- 3. Render all MailVault & Winnow screens at 1080x2424 and 1344x2992
  let stMv1080 ← renderOne "mailvault_1080x2424" 1080 2424 "{cases_path}/mailvault_inbox.json" none "{out_dir}/mailvault_1080x2424.cmds"
  let _        ← renderOne "mailvault_1344x2992" 1344 2992 "{cases_path}/mailvault_inbox.json" none "{out_dir}/mailvault_1344x2992.cmds"
  let stKbd    ← renderOne "mailvault_kbd_1080x2424" 1080 2424 "{cases_path}/mailvault_kbd.json" (some [1, 2]) "{out_dir}/mailvault_kbd_1080x2424.cmds"
  let stWin1080 ← renderOne "winnow_1080x2424" 1080 2424 "{cases_path}/winnow_home.json" none "{out_dir}/winnow_1080x2424.cmds"
  let _         ← renderOne "winnow_1344x2992" 1344 2992 "{cases_path}/winnow_home.json" none "{out_dir}/winnow_1344x2992.cmds"
  let stSheet   ← renderOne "winnow_sheet_1080x2424" 1080 2424 "{cases_path}/winnow_sheet.json" none "{out_dir}/winnow_sheet_1080x2424.cmds"

  -- 4. Interactive hitTestAction + scroll unit tests
  -- 4a. MailVault toolbar "Silo" click
  let some siloNode := findNodeByLabel stMv1080 "Silo" | throw (IO.userError "missing Silo node")
  let (sx, sy) := centerOf siloNode.frame
  match hitTestAction stMv1080 sx sy with
  | .click [0, 1] => IO.println "HIT_TEST mailvault.Silo => click [0, 1] OK"
  | _ => throw (IO.userError "unexpected Silo hitTestAction")

  -- 4b. MailVault locked secure input openKeyboard
  let some pwNode := findNodeByRole stKbd "secureField" | throw (IO.userError "missing secureField")
  let (px, py) := centerOf pwNode.frame
  match hitTestAction stKbd px py with
  | .openKeyboard [1, 2] "" true => IO.println "HIT_TEST mailvault.passphrase => openKeyboard [1, 2] secure=true OK"
  | _ => throw (IO.userError "unexpected secureField hitTestAction")

  -- 4c. MailVault keyboard OK button + scrollFocusedAndKbdIntoView
  let dummyB : Backend := {{
    width := 1080, height := 2424,
    fillRect := fun _ _ _ _ _ => pure (),
    blendRect := fun _ _ _ _ _ _ => pure (),
    blendGlyph := fun _ _ _ _ _ _ _ _ _ _ _ => pure ()
  }}
  let stScrolled ← scrollFocusedAndKbdIntoView dummyB stKbd
  IO.println s!"SCROLL_KBD_TEST ok scrollY={{stScrolled.scrollY.toNat}} maxScrollY={{stScrolled.maxScrollY.toNat}}"

  -- 4d. Winnow toggle, picker, stepper (+/-), disclosure
  let some togNode := findNodeByRole stWin1080 "toggle" | throw (IO.userError "missing toggle")
  let (tx, ty) := centerOf togNode.frame
  match hitTestAction stWin1080 tx ty with
  | .toggle _ false => IO.println "HIT_TEST winnow.toggle => toggle false OK"
  | _ => throw (IO.userError "unexpected toggle hitTestAction")

  let some pickNode := findNodeByRole stWin1080 "picker" | throw (IO.userError "missing picker")
  let (pkx, pky) := centerOf pickNode.frame
  match hitTestAction stWin1080 pkx pky with
  | .select _ 1 => IO.println "HIT_TEST winnow.picker => select 1 OK"
  | _ => throw (IO.userError "unexpected picker hitTestAction")

  -- Scroll down on winnow_1080x2424 so stepper at bottom enters visible viewport!
  let (stWinScrolled, moved) ← applyScroll dummyB stWin1080 186
  if !moved || stWinScrolled.scrollY.toNat != 186 then
    throw (IO.userError s!"expected applyScroll to move 186px, got moved={{moved}} scrollY={{stWinScrolled.scrollY.toNat}}")
  IO.println s!"SCROLL_TEST winnow_1080 => scrollY={{stWinScrolled.scrollY.toNat}} OK"
  let some stepNode := findNodeByRole stWinScrolled "stepper" | throw (IO.userError "missing stepper")
  let (mx, my) := centerOf stepNode.minusRect
  let (plx, ply) := centerOf stepNode.plusRect
  match hitTestAction stWinScrolled mx my, hitTestAction stWinScrolled plx ply with
  | .select _ 1, .select _ 3 => IO.println "HIT_TEST winnow.stepper => minus=1 plus=3 OK"
  | _, _ => throw (IO.userError "unexpected stepper hitTestAction")

  -- 4e. Winnow modal sheet Close button -> dismiss, background button -> none (obscured)
  let some closeNode := findNodeByRole stSheet "dismiss" | throw (IO.userError "missing modal dismiss")
  let (cx, cy) := centerOf closeNode.frame
  match hitTestAction stSheet cx cy with
  | .dismiss _ => IO.println "HIT_TEST winnow.sheet.Close => dismiss OK"
  | _ => throw (IO.userError "unexpected modal dismiss hitTestAction")
  -- Tap background toolbar Silo location while modal is active -> must be obscured!
  let some bgSilo := stSheet.nodes.find? (fun n => n.label == "Silo") | throw (IO.userError "missing bg Silo")
  if !bgSilo.obscured then throw (IO.userError "expected bg Silo to be obscured by modal")
  let (bsx, bsy) := centerOf bgSilo.frame
  match hitTestAction stSheet bsx bsy with
  | .none => IO.println "HIT_TEST winnow.sheet.obscured_bg => none OK"
  | _ => throw (IO.userError "background node should not be hit while modal active")

  IO.println "ALL_LEAN_CHECKS_PASS"
'''


def rasterize_cmds_to_png(
    width: int, height: int, atlas_bytes: bytes, cmds_path: Path, out_png: Path
) -> None:
    """Execute Lean's draw commands with the EXACT integer alpha formula from El1NativeHal.lean."""
    fb = bytearray(width * height * 3)
    row_stride = width * 3

    def fill_rect(x: int, y: int, rw: int, rh: int, col: int) -> None:
        x0 = max(0, x)
        y0 = max(0, y)
        x1 = min(width, x + rw)
        y1 = min(height, y + rh)
        if x1 <= x0 or y1 <= y0:
            return
        r = (col >> 16) & 0xFF
        g = (col >> 8) & 0xFF
        b = col & 0xFF
        span = bytes((r, g, b)) * (x1 - x0)
        span_len = (x1 - x0) * 3
        off = y0 * row_stride + x0 * 3
        for _ in range(y0, y1):
            fb[off : off + span_len] = span
            off += row_stride

    def blend_rect(x: int, y: int, rw: int, rh: int, col: int, alpha: int) -> None:
        if alpha == 0:
            return
        if alpha >= 255:
            fill_rect(x, y, rw, rh, col)
            return
        x0 = max(0, x)
        y0 = max(0, y)
        x1 = min(width, x + rw)
        y1 = min(height, y + rh)
        if x1 <= x0 or y1 <= y0:
            return
        sr = (col >> 16) & 0xFF
        sg = (col >> 8) & 0xFF
        sb = col & 0xFF
        inv = 255 - alpha
        # Exact El1NativeHal.lean blend8Rgb: (sr * a + dr * inv + 127) // 255
        sr_a = sr * alpha + 127
        sg_a = sg * alpha + 127
        sb_a = sb * alpha + 127
        # Precompute 256-entry LUT per channel for instant C-speed blending
        lut_r = bytes((sr_a + d * inv) // 255 for d in range(256))
        lut_g = bytes((sg_a + d * inv) // 255 for d in range(256))
        lut_b = bytes((sb_a + d * inv) // 255 for d in range(256))
        for yy in range(y0, y1):
            base = yy * row_stride + x0 * 3
            end = yy * row_stride + x1 * 3
            fb[base:end:3] = fb[base:end:3].translate(lut_r)
            fb[base + 1 : end : 3] = fb[base + 1 : end : 3].translate(lut_g)
            fb[base + 2 : end : 3] = fb[base + 2 : end : 3].translate(lut_b)

    def blend_glyph(gx: int, gy: int, cx0: int, cy0: int, cx1: int, cy1: int,
                    off: int, length: int, gw: int, fg: int) -> None:
        if gw == 0 or length == 0:
            return
        cx0 = max(0, cx0)
        cy0 = max(0, cy0)
        cx1 = min(width, cx1)
        cy1 = min(height, cy1)
        if cx1 <= cx0 or cy1 <= cy0:
            return
        sr = (fg >> 16) & 0xFF
        sg = (fg >> 8) & 0xFF
        sb = fg & 0xFF
        end = off + length
        idx = off
        px = 0
        py = 0
        while idx < end:
            b = atlas_bytes[idx]
            idx += 1
            if b < 0x50:
                run = (b - 0x20) + 1
                total = px + run
                if total < gw:
                    px = total
                else:
                    py += total // gw
                    px = total % gw
            elif b < 0x6E:
                run = (b - 0x50) + 1
                for _ in range(run):
                    dx = gx + px
                    dy = gy + py
                    if cx0 <= dx < cx1 and cy0 <= dy < cy1:
                        p = dy * row_stride + dx * 3
                        fb[p] = sr
                        fb[p + 1] = sg
                        fb[p + 2] = sb
                    px += 1
                    if px >= gw:
                        px = 0
                        py += 1
            else:
                a4 = (b - 0x6E) & 0xF
                if a4 > 0:
                    dx = gx + px
                    dy = gy + py
                    if cx0 <= dx < cx1 and cy0 <= dy < cy1:
                        p = dy * row_stride + dx * 3
                        if a4 >= 15:
                            fb[p] = sr
                            fb[p + 1] = sg
                            fb[p + 2] = sb
                        else:
                            inv = 15 - a4
                            # Exact El1NativeHal.lean blend4Rgb: ((sr*a4 + dr*inv + 7) * 4369) >> 16
                            fb[p] = ((sr * a4 + fb[p] * inv + 7) * 4369) >> 16
                            fb[p + 1] = ((sg * a4 + fb[p + 1] * inv + 7) * 4369) >> 16
                            fb[p + 2] = ((sb * a4 + fb[p + 2] * inv + 7) * 4369) >> 16
                px += 1
                if px >= gw:
                    px = 0
                    py += 1

    with cmds_path.open("r", encoding="utf-8") as f:
        for line in f:
            parts = line.split()
            if not parts:
                continue
            op = parts[0]
            if op == "F":
                fill_rect(int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5]))
            elif op == "B":
                blend_rect(int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), int(parts[5]), int(parts[6]))
            elif op == "G":
                blend_glyph(
                    int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]),
                    int(parts[5]), int(parts[6]), int(parts[7]), int(parts[8]),
                    int(parts[9]), int(parts[10]),
                )

    write_png_rgb(out_png, width, height, fb)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parent.parent))
    ap.add_argument("--out-dir", required=True)
    args = ap.parse_args()

    repo = Path(args.repo).resolve()
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="silo-wire-verify-") as td:
        tmp = Path(td)
        (tmp / "mailvault_inbox.json").write_text(json.dumps(build_mailvault_inbox_json()), encoding="utf-8")
        (tmp / "mailvault_kbd.json").write_text(json.dumps(build_mailvault_locked_kbd_json()), encoding="utf-8")
        (tmp / "winnow_home.json").write_text(json.dumps(build_winnow_home_json(False)), encoding="utf-8")
        (tmp / "winnow_sheet.json").write_text(json.dumps(build_winnow_home_json(True)), encoding="utf-8")

        lean_file = tmp / "VerifyHost.lean"
        lean_file.write_text(make_lean_harness(tmp, tmp), encoding="utf-8")

        print(f"Running Lean WireRender verification in {repo} ...")
        res = subprocess.run(
            ["lake", "env", "lean", "--run", str(lean_file)],
            cwd=str(repo),
            text=True,
            capture_output=True,
        )
        print(res.stdout)
        if res.stderr:
            print(res.stderr, file=sys.stderr)
        if res.returncode != 0:
            print(f"Lean harness failed with exit code {res.returncode}", file=sys.stderr)
            return res.returncode

        atlas_bytes = (tmp / "atlas_data.txt").read_bytes()
        specs = [
            ("mailvault_1080x2424", 1080, 2424),
            ("mailvault_1344x2992", 1344, 2992),
            ("mailvault_kbd_1080x2424", 1080, 2424),
            ("winnow_1080x2424", 1080, 2424),
            ("winnow_1344x2992", 1344, 2992),
            ("winnow_sheet_1080x2424", 1080, 2424),
        ]
        for name, w, h in specs:
            out_png = out_dir / f"{name}.png"
            rasterize_cmds_to_png(w, h, atlas_bytes, tmp / f"{name}.cmds", out_png)
            print(f"Wrote {out_png} ({out_png.stat().st_size:,} bytes)")

    return 0


if __name__ == "__main__":
    sys.exit(main())
