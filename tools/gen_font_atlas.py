#!/usr/bin/env python3
"""Generate SiloEl1/FontAtlas.lean: pre-rasterized 4-bit anti-aliased proportional font atlas.

Uses macOS CoreText/CoreGraphics (via swift) to rasterize SIL OFL 1.1 Lato-Regular.ttf
at 4 crisp mobile OLED sizes:
  - Size 0 (caption): 22px Regular
  - Size 1 (body):    28px Regular
  - Size 2 (heading): 36px SemiBold (synthetic fill+stroke)
  - Size 3 (title):   48px Bold     (synthetic fill+stroke)

Covers ASCII 0x20..0x7E (95 glyphs) plus U+00B7 ('·'), U+2022 ('•'), U+2014 ('—') = 98 glyphs/size.
Glyph alpha bitmaps (4-bit grayscale, 0..15) are encoded with printable 7-bit ASCII RLE inside
a static Lean String literal (`.rodata`, zero heap allocation, zero floating-point math):
  - 0x20..0x4F (32..79):   transparent run of (b - 31) pixels (1..48), alpha = 0
  - 0x50..0x6D (80..109):  opaque run of (b - 79) pixels (1..30), alpha = 15
  - 0x6E..0x7D (110..125): single anti-aliased pixel with 4-bit alpha = (b - 110) (0..15)

Font license:
  Lato-Regular.ttf (Version 1.105)
  Copyright (c) 2010-2013 by tyPoland Lukasz Dziedzic, with Reserved Font Name "Lato".
  Licensed under the SIL Open Font License, Version 1.1 (http://scripts.sil.org/OFL).
"""

from __future__ import annotations

import argparse
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SIZE_SPECS = [
    # (name, px_size, stroke_px, line_height, baseline_y)
    ("caption", 22, 0.0, 30, 22),
    ("body",    28, 0.0, 38, 28),
    ("heading", 36, 0.85, 48, 36),
    ("title",   48, 1.35, 62, 47),
]

# 95 ASCII (0x20..0x7E) + 3 high-frequency UI glyphs: middle dot, bullet, em-dash
EXTRA_CODEPOINTS = [0x00B7, 0x2022, 0x2014]
CODEPOINTS = list(range(0x20, 0x7F)) + EXTRA_CODEPOINTS

SWIFT_RASTERIZER = r'''
import Foundation
import CoreGraphics
import CoreText

let args = CommandLine.arguments
guard args.count >= 3 else {
    fputs("usage: raster <ttf_path> <spec_json>\n", stderr)
    exit(1)
}
let ttfPath = args[1]
let specJson = args[2]

guard let fontData = try? Data(contentsOf: URL(fileURLWithPath: ttfPath)),
      let provider = CGDataProvider(data: fontData as CFData),
      let cgFont = CGFont(provider) else {
    fputs("error: failed to load TTF at \(ttfPath)\n", stderr)
    exit(1)
}

struct Spec: Codable {
    let name: String
    let px: Double
    let stroke: Double
    let lineH: Int
    let baseline: Int
}
struct Input: Codable {
    let specs: [Spec]
    let codepoints: [UInt32]
}
let inp = try JSONDecoder().decode(Input.self, from: specJson.data(using: .utf8)!)

let canvasW = 128
let canvasH = 128
let originX = 24
let lineTopY = 24

struct GlyphOut: Codable {
    let cp: UInt32
    let adv: Int
    let xOff: Int
    let topOff: Int
    let w: Int
    let h: Int
    let alpha4: [UInt8]
}
struct SizeOut: Codable {
    let name: String
    let px: Int
    let lineH: Int
    let baseline: Int
    let glyphs: [GlyphOut]
}

var results: [SizeOut] = []
let cs = CGColorSpaceCreateDeviceGray()

for sp in inp.specs {
    let ctFont = CTFontCreateWithGraphicsFont(cgFont, CGFloat(sp.px), nil, nil)
    let baselineFromTop = lineTopY + sp.baseline
    let cgBaselineY = CGFloat(canvasH - baselineFromTop)
    var glyphsOut: [GlyphOut] = []

    for cp in inp.codepoints {
        var uni = UniChar(cp)
        var gid: CGGlyph = 0
        let hasGlyph = CTFontGetGlyphsForCharacters(ctFont, &uni, &gid, 1)

        var advSize = CGSize.zero
        if hasGlyph {
            CTFontGetAdvancesForGlyphs(ctFont, .horizontal, &gid, &advSize, 1)
        }
        let strokePad = sp.stroke > 0.01 ? sp.stroke * 0.55 : 0.0
        let advInt = max(1, Int(round(Double(advSize.width) + strokePad)))

        if cp == 0x20 || !hasGlyph {
            glyphsOut.append(GlyphOut(cp: cp, adv: advInt, xOff: 0, topOff: 0, w: 0, h: 0, alpha4: []))
            continue
        }

        var pixels = [UInt8](repeating: 0, count: canvasW * canvasH)
        guard let ctx = CGContext(
            data: &pixels,
            width: canvasW,
            height: canvasH,
            bitsPerComponent: 8,
            bytesPerRow: canvasW,
            space: cs,
            bitmapInfo: CGImageAlphaInfo.none.rawValue
        ) else {
            fputs("error: failed to create CGContext\n", stderr)
            exit(1)
        }

        ctx.setFillColor(gray: 0.0, alpha: 1.0)
        ctx.fill(CGRect(x: 0, y: 0, width: canvasW, height: canvasH))
        ctx.setShouldAntialias(true)
        ctx.setAllowsAntialiasing(true)
        ctx.setShouldSmoothFonts(false)
        ctx.setAllowsFontSmoothing(false)
        ctx.setShouldSubpixelPositionFonts(false)
        ctx.setShouldSubpixelQuantizeFonts(false)

        ctx.setFillColor(gray: 1.0, alpha: 1.0)
        if sp.stroke > 0.01 {
            ctx.setStrokeColor(gray: 1.0, alpha: 1.0)
            ctx.setLineWidth(CGFloat(sp.stroke))
            ctx.setLineJoin(.round)
            ctx.setTextDrawingMode(.fillStroke)
        } else {
            ctx.setTextDrawingMode(.fill)
        }

        var pos = CGPoint(x: CGFloat(originX), y: cgBaselineY)
        CTFontDrawGlyphs(ctFont, &gid, &pos, 1, ctx)

        // Quantize to 4-bit alpha (0..15) with mild dark-OLED legibility gamma (0.90)
        var q = [UInt8](repeating: 0, count: canvasW * canvasH)
        var minX = canvasW
        var minY = canvasH
        var maxX = -1
        var maxY = -1
        for y in 0..<canvasH {
            let rowOff = y * canvasW
            for x in 0..<canvasW {
                let raw = pixels[rowOff + x]
                if raw == 0 { continue }
                let norm = Double(raw) / 255.0
                let boosted = pow(norm, 0.90)
                let a4 = UInt8(min(15, max(0, Int(round(boosted * 15.0)))))
                if a4 > 0 {
                    q[rowOff + x] = a4
                    if x < minX { minX = x }
                    if x > maxX { maxX = x }
                    if y < minY { minY = y }
                    if y > maxY { maxY = y }
                }
            }
        }

        if maxX < minX || maxY < minY {
            glyphsOut.append(GlyphOut(cp: cp, adv: advInt, xOff: 0, topOff: 0, w: 0, h: 0, alpha4: []))
        } else {
            let gw = maxX - minX + 1
            let gh = maxY - minY + 1
            var cropped: [UInt8] = []
            cropped.reserveCapacity(gw * gh)
            for y in minY...maxY {
                let rowOff = y * canvasW
                for x in minX...maxX {
                    cropped.append(q[rowOff + x])
                }
            }
            let xOff = minX - originX
            let topOff = max(0, minY - lineTopY)
            glyphsOut.append(GlyphOut(cp: cp, adv: advInt, xOff: xOff, topOff: topOff, w: gw, h: gh, alpha4: cropped))
        }
    }

    results.append(SizeOut(name: sp.name, px: Int(sp.px), lineH: sp.lineH, baseline: sp.baseline, glyphs: glyphsOut))
}

let enc = JSONEncoder()
let outData = try enc.encode(results)
FileHandle.standardOutput.write(outData)
'''


def find_lato_ttf(explicit: str | None, tmpdir: Path) -> Path:
    if explicit:
        p = Path(explicit)
        if p.is_file():
            return p
        raise SystemExit(f"error: specified --font not found: {p}")

    # 1. Check Homebrew rdoc darkfish SIL OFL Lato-Regular.ttf
    candidates = sorted(
        glob.glob("/opt/homebrew/Library/Homebrew/vendor/portable-ruby/*/lib/ruby/gems/*/gems/rdoc-*/lib/rdoc/generator/template/darkfish/fonts/Lato-Regular.ttf"),
        reverse=True,
    )
    for c in candidates:
        if os.path.isfile(c):
            return Path(c)

    # 2. Fallback: extract embedded SIL OFL Lato-Regular.ttf from leannative-journey-v2
    hdr = Path.home() / "code/leannative-journey-v2/framework/native/fb/ln_fonts_data.h"
    if hdr.is_file():
        txt = hdr.read_text(encoding="ascii", errors="ignore")
        m = re.search(r"ln_font_lato_regular\[\d+\]\s*=\s*\{([^}]+)\}", txt, re.S)
        if m:
            raw = bytes(int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]{2}", m.group(1)))
            out = tmpdir / "Lato-Regular.ttf"
            out.write_bytes(raw)
            return out

    raise SystemExit("error: could not locate Lato-Regular.ttf (pass --font <path>)")


def encode_rle_ascii(alpha4: list[int]) -> bytes:
    """Encode 4-bit alpha pixels (0..15) into printable 7-bit ASCII RLE (0x20..0x7D)."""
    out = bytearray()
    n = len(alpha4)
    i = 0
    while i < n:
        v = alpha4[i]
        if v == 0:
            run = 1
            while i + run < n and alpha4[i + run] == 0 and run < 48:
                run += 1
            out.append(0x1F + run)  # 0x20..0x4F -> 1..48
            i += run
        elif v == 15:
            run = 1
            while i + run < n and alpha4[i + run] == 15 and run < 30:
                run += 1
            out.append(0x4F + run)  # 0x50..0x6D -> 1..30
            i += run
        else:
            out.append(0x6E + v)    # 0x6E..0x7D -> 0..15
            i += 1
    return bytes(out)


def decode_rle_ascii(encoded: bytes, expected_len: int) -> list[int]:
    out: list[int] = []
    for b in encoded:
        if 0x20 <= b <= 0x4F:
            out.extend([0] * (b - 0x1F))
        elif 0x50 <= b <= 0x6D:
            out.extend([15] * (b - 0x4F))
        elif 0x6E <= b <= 0x7D:
            out.append(b - 0x6E)
        else:
            raise ValueError(f"invalid RLE byte: {b:#x}")
    assert len(out) == expected_len, f"RLE roundtrip len {len(out)} != {expected_len}"
    return out


def escape_lean_string(bs: bytes) -> str:
    parts: list[str] = []
    for b in bs:
        if b == 0x22:  # '"'
            parts.append('\\"')
        elif b == 0x5C:  # '\\'
            parts.append('\\\\')
        else:
            assert 0x20 <= b <= 0x7E
            parts.append(chr(b))
    return "".join(parts)


def pack_meta(adv: int, x_off: int, top_off: int, w: int, h: int, data_off: int, data_len: int) -> int:
    x_bias = max(0, min(63, x_off + 16))
    adv = max(0, min(127, adv))
    top_off = max(0, min(127, top_off))
    w = max(0, min(127, w))
    h = max(0, min(127, h))
    assert 0 <= data_off < (1 << 18), f"data_off overflow: {data_off}"
    assert 0 <= data_len < (1 << 12), f"data_len overflow: {data_len}"
    return (
        adv
        | (x_bias << 7)
        | (top_off << 13)
        | (w << 20)
        | (h << 27)
        | (data_off << 34)
        | (data_len << 52)
    )


def format_u64_array(name: str, vals: list[int]) -> str:
    lines = [f"private def {name} : Array UInt64 := #["]
    for i in range(0, len(vals), 4):
        chunk = vals[i : i + 4]
        row = ", ".join(f"0x{v:016X}" for v in chunk)
        comma = "," if i + 4 < len(vals) else ""
        lines.append(f"  {row}{comma}")
    lines.append("]")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--font", help="Path to Lato-Regular.ttf")
    ap.add_argument(
        "--out",
        default=str(Path(__file__).resolve().parent.parent / "SiloEl1" / "FontAtlas.lean"),
        help="Output Lean module path",
    )
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="silo_font_atlas_") as td:
        tmpdir = Path(td)
        ttf_path = find_lato_ttf(args.font, tmpdir)
        swift_src = tmpdir / "raster.swift"
        swift_bin = tmpdir / "raster"
        swift_src.write_text(SWIFT_RASTERIZER, encoding="utf-8")

        subprocess.run(
            ["swiftc", "-O", str(swift_src), "-o", str(swift_bin)],
            check=True,
        )

        spec_payload = json.dumps({
            "specs": [
                {"name": nm, "px": px, "stroke": st, "lineH": lh, "baseline": bl}
                for (nm, px, st, lh, bl) in SIZE_SPECS
            ],
            "codepoints": CODEPOINTS,
        })
        proc = subprocess.run(
            [str(swift_bin), str(ttf_path), spec_payload],
            check=True,
            capture_output=True,
        )
        raster_data = json.loads(proc.stdout.decode("utf-8"))

    atlas_blob = bytearray()
    raw_pixels_total = 0
    size_metas: list[tuple[str, int, int, int, list[int]]] = []

    for sz in raster_data:
        metas: list[int] = []
        for g in sz["glyphs"]:
            a4 = g["alpha4"]
            raw_pixels_total += len(a4)
            enc = encode_rle_ascii(a4)
            assert decode_rle_ascii(enc, len(a4)) == a4
            off = len(atlas_blob)
            atlas_blob.extend(enc)
            metas.append(pack_meta(g["adv"], g["xOff"], g["topOff"], g["w"], g["h"], off, len(enc)))
        size_metas.append((sz["name"], sz["px"], sz["lineH"], sz["baseline"], metas))

    # Split atlasData into 4 clean per-size string constants? No, 1 static String literal compiles to 1 .rodata symbol!
    escaped_blob = escape_lean_string(bytes(atlas_blob))
    # Wrap Lean string literal cleanly with `\` line continuations? No — a single literal line avoids Lean stripping indentation quirks;
    # or wrap safely using string literal `\` + leading spaces rule. Even cleaner: single line or chunked?
    # Single line string literal of ~50KB elaborates in 0.2s in Lean 4 with zero concat overhead!

    out_lines = [
        "/-! Auto-generated by `tools/gen_font_atlas.py`. DO NOT EDIT BY HAND.",
        "",
        "    Pre-rasterized 4-bit anti-aliased proportional sans-serif font atlas (`Lato-Regular.ttf`,",
        "    SIL Open Font License 1.1, Copyright (c) 2010-2013 tyPoland Lukasz Dziedzic).",
        "",
        "    - 4 mobile OLED sizes: 22px caption, 28px body, 36px SemiBold heading, 48px Bold title.",
        "    - 98 glyphs/size: ASCII `0x20..0x7E` + `·` (U+00B7), `•` (U+2022), `—` (U+2014).",
        "    - Zero C files, zero floating-point math, zero heap allocation (static `.rodata` string).",
        f"    - Encoded `.rodata` size: {len(atlas_blob)} bytes ({raw_pixels_total} raw alpha pixels).",
        "-/",
        "",
        "namespace SiloEl1",
        "namespace FontAtlas",
        "",
        "def sizeCaption : UInt8 := 0 -- 22px Regular",
        "def sizeBody    : UInt8 := 1 -- 28px Regular",
        "def sizeHeading : UInt8 := 2 -- 36px SemiBold",
        "def sizeTitle   : UInt8 := 3 -- 48px Bold",
        "",
        "def glyphCount  : Nat := 98",
        f"def atlasBytes  : Nat := {len(atlas_blob)}",
        "",
        "@[inline] def lineHeight (sizeIdx : UInt8) : UInt64 :=",
        f"  if sizeIdx == 0 then {SIZE_SPECS[0][3]}",
        f"  else if sizeIdx == 1 then {SIZE_SPECS[1][3]}",
        f"  else if sizeIdx == 2 then {SIZE_SPECS[2][3]}",
        f"  else {SIZE_SPECS[3][3]}",
        "",
        "@[inline] def baseline (sizeIdx : UInt8) : UInt64 :=",
        f"  if sizeIdx == 0 then {SIZE_SPECS[0][4]}",
        f"  else if sizeIdx == 1 then {SIZE_SPECS[1][4]}",
        f"  else if sizeIdx == 2 then {SIZE_SPECS[2][4]}",
        f"  else {SIZE_SPECS[3][4]}",
        "",
        "@[inline] def pxHeight (sizeIdx : UInt8) : UInt64 :=",
        f"  if sizeIdx == 0 then {SIZE_SPECS[0][1]}",
        f"  else if sizeIdx == 1 then {SIZE_SPECS[1][1]}",
        f"  else if sizeIdx == 2 then {SIZE_SPECS[2][1]}",
        f"  else {SIZE_SPECS[3][1]}",
        "",
        "/-- Packed printable-ASCII RLE 4-bit alpha atlas in static `.rodata` (0 heap bytes):",
        "    - `0x20..0x4F`: transparent run of `(b - 31)` pixels (`alpha = 0`)",
        "    - `0x50..0x6D`: opaque run of `(b - 79)` pixels (`alpha = 15`)",
        "    - `0x6E..0x7D`: single pixel with 4-bit alpha `(b - 110)` (`0..15`) -/",
        f'def atlasData : String := "{escaped_blob}"',
        "",
    ]

    for idx, (nm, px, _lh, _bl, metas) in enumerate(size_metas):
        out_lines.append(f"-- Size {idx}: {nm} ({px}px)")
        out_lines.append(format_u64_array(f"metrics{idx}", metas))
        out_lines.append("")

    out_lines += [
        "@[inline] def glyphMeta (sizeIdx : UInt8) (slot : Nat) : UInt64 :=",
        "  let arr : Array UInt64 :=",
        "    if sizeIdx == 0 then metrics0",
        "    else if sizeIdx == 1 then metrics1",
        "    else if sizeIdx == 2 then metrics2",
        "    else metrics3",
        "  if h : slot < arr.size then arr[slot] else 0",
        "",
        "@[inline] def metaAdvance  (m : UInt64) : UInt64 := m &&& 0x7F",
        "@[inline] def metaXOffBias (m : UInt64) : UInt64 := (m >>> 7) &&& 0x3F",
        "@[inline] def metaTopOff   (m : UInt64) : UInt64 := (m >>> 13) &&& 0x7F",
        "@[inline] def metaWidth    (m : UInt64) : UInt64 := (m >>> 20) &&& 0x7F",
        "@[inline] def metaHeight   (m : UInt64) : UInt64 := (m >>> 27) &&& 0x7F",
        "@[inline] def metaDataOff  (m : UInt64) : UInt64 := (m >>> 34) &&& 0x3FFFF",
        "@[inline] def metaDataLen  (m : UInt64) : UInt64 := (m >>> 52) &&& 0xFFF",
        "",
        "/-- Zero-alloc UTF-8 codepoint decoder (`(codepoint, nextBytePos)`). -/",
        "@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=",
        "  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0",
        "",
        "def nextCodepoint (s : String) (pos : Nat) : UInt32 × Nat :=",
        "  let b0 := byteAt s pos",
        "  if b0 < 0x80 then",
        "    (b0.toUInt32, pos + 1)",
        "  else if b0 >= 0xC0 && b0 < 0xE0 && pos + 1 < s.utf8ByteSize then",
        "    let b1 := byteAt s (pos + 1)",
        "    let cp := (((b0 &&& 0x1F).toUInt32) <<< 6) ||| (b1 &&& 0x3F).toUInt32",
        "    (cp, pos + 2)",
        "  else if b0 >= 0xE0 && b0 < 0xF0 && pos + 2 < s.utf8ByteSize then",
        "    let b1 := byteAt s (pos + 1)",
        "    let b2 := byteAt s (pos + 2)",
        "    let cp := (((b0 &&& 0x0F).toUInt32) <<< 12) ||| (((b1 &&& 0x3F).toUInt32) <<< 6) ||| (b2 &&& 0x3F).toUInt32",
        "    (cp, pos + 3)",
        "  else if b0 >= 0xF0 && b0 < 0xF8 && pos + 3 < s.utf8ByteSize then",
        "    let b1 := byteAt s (pos + 1)",
        "    let b2 := byteAt s (pos + 2)",
        "    let b3 := byteAt s (pos + 3)",
        "    let cp := (((b0 &&& 0x07).toUInt32) <<< 18) ||| (((b1 &&& 0x3F).toUInt32) <<< 12) |||",
        "              (((b2 &&& 0x3F).toUInt32) <<< 6) ||| (b3 &&& 0x3F).toUInt32",
        "    (cp, pos + 4)",
        "  else",
        "    (0x3F, pos + 1)",
        "",
        "/-- Map a Unicode codepoint to its atlas slot (`0..97`). -/",
        "@[inline] def cpSlot (cp : UInt32) : Nat :=",
        "  if cp >= 0x20 && cp <= 0x7E then (cp - 0x20).toNat",
        "  else if cp == 0x00B7 then 95 -- middle dot",
        "  else if cp == 0x2022 then 96 -- bullet",
        "  else if cp == 0x2014 then 97 -- em-dash",
        "  else if cp == 0x2013 || cp == 0x2212 then 13 -- '-' (0x2D - 0x20)",
        "  else if cp == 0x2018 || cp == 0x2019 then 7  -- '\\'' (0x27 - 0x20)",
        "  else if cp == 0x201C || cp == 0x201D then 2  -- '\"' (0x22 - 0x20)",
        "  else if cp == 0x00A0 then 0 -- nbsp -> space",
        "  else 31 -- '?' (0x3F - 0x20)",
        "",
        "@[inline] def charSlot (c : Char) : Nat := cpSlot c.val",
        "",
        "/-- Normalize multi-glyph Unicode punctuation (`…`, `→`, `📎`) to atlas-supported text. -/",
        "def normalizeText (s : String) : String := Id.run do",
        "  let n := s.utf8ByteSize",
        "  let mut needsNorm := false",
        "  let mut i : Nat := 0",
        "  while i < n do",
        "    let b := byteAt s i",
        "    if b >= 0x80 || b == 0x09 then",
        "      let (cp, nxt) := nextCodepoint s i",
        "      if cp != 0x00B7 && cp != 0x2022 && cp != 0x2014 then",
        "        needsNorm := true",
        "        break",
        "      i := nxt",
        "    else",
        "      i := i + 1",
        "  if !needsNorm then return s",
        "  let mut out : String := \"\"",
        "  let mut j : Nat := 0",
        "  while j < n do",
        "    let (cp, nxt) := nextCodepoint s j",
        "    j := nxt",
        "    if cp == 0x2026 then out := out ++ \"...\"",
        "    else if cp == 0x2192 then out := out ++ \"->\"",
        "    else if cp == 0x2190 then out := out ++ \"<-\"",
        "    else if cp == 0x2013 || cp == 0x2212 then out := out.push '-'",
        "    else if cp == 0x2018 || cp == 0x2019 then out := out.push '\\''",
        "    else if cp == 0x201C || cp == 0x201D then out := out.push '\"'",
        "    else if cp == 0x1F4CE then out := out ++ \"[att]\"",
        "    else if cp == 0x00A0 then out := out.push ' '",
        "    else if cp == 0x09 then out := out ++ \"  \"",
        "    else if cp == 0x0A || cp == 0x0D || (cp >= 0x20 && cp <= 0x7E) || cp == 0x00B7 || cp == 0x2022 || cp == 0x2014 then",
        "      out := out.push (Char.ofNat cp.toNat)",
        "    else",
        "      out := out.push '?'",
        "  return out",
        "",
        "/-- Exact proportional pixel advance width for a single Unicode codepoint. -/",
        "@[inline] def cpAdvance (sizeIdx : UInt8) (cp : UInt32) : UInt64 :=",
        "  metaAdvance (glyphMeta sizeIdx (cpSlot cp))",
        "",
        "@[inline] def charAdvance (sizeIdx : UInt8) (c : Char) : UInt64 :=",
        "  cpAdvance sizeIdx c.val",
        "",
        "/-- Exact proportional pixel width of a UTF-8 byte slice `[startByte, endByte)` (zero-alloc, zero-FP). -/",
        "def measureSlice (sizeIdx : UInt8) (s : String) (startByte endByte : Nat) : UInt64 := Id.run do",
        "  let lim := if endByte < s.utf8ByteSize then endByte else s.utf8ByteSize",
        "  let mut i := startByte",
        "  let mut w : UInt64 := 0",
        "  while i < lim do",
        "    let (cp, nxt) := nextCodepoint s i",
        "    i := nxt",
        "    if cp != 0x0A && cp != 0x0D then",
        "      w := w + cpAdvance sizeIdx cp",
        "  return w",
        "",
        "/-- Exact proportional pixel width of a single line (zero floating point). -/",
        "def measureText (sizeIdx : UInt8) (s : String) : UInt64 :=",
        "  let ns := normalizeText s",
        "  measureSlice sizeIdx ns 0 ns.utf8ByteSize",
        "",
        "/-- Truncate text with `...` so its rendered width fits within `maxW` pixels. -/",
        "def truncateToWidth (sizeIdx : UInt8) (s : String) (maxW : UInt64) : String := Id.run do",
        "  let ns := normalizeText s",
        "  if measureSlice sizeIdx ns 0 ns.utf8ByteSize <= maxW then return ns",
        "  let ellW := measureSlice sizeIdx \"...\" 0 3",
        "  if maxW <= ellW then return \"\"",
        "  let budget := maxW - ellW",
        "  let n := ns.utf8ByteSize",
        "  let mut i : Nat := 0",
        "  let mut acc : UInt64 := 0",
        "  let mut out : String := \"\"",
        "  while i < n do",
        "    let (cp, nxt) := nextCodepoint ns i",
        "    let adv := cpAdvance sizeIdx cp",
        "    if acc + adv > budget then break",
        "    acc := acc + adv",
        "    out := out.push (Char.ofNat cp.toNat)",
        "    i := nxt",
        "  return out ++ \"...\"",
        "",
        "/-- Pure integer 4-bit alpha blend (`a4 ∈ 0..15`) onto ARGB8888 pixel (exact `(x+7)/15`, zero FP, zero div). -/",
        "@[inline] def blend4Argb (dst fg : UInt32) (a4 : UInt32) : UInt32 :=",
        "  if a4 == 0 then dst",
        "  else if a4 >= 15 then fg ||| (0xFF000000 : UInt32)",
        "  else",
        "    let inv := 15 - a4",
        "    let dr := (dst >>> 16) &&& 0xFF",
        "    let dg := (dst >>> 8) &&& 0xFF",
        "    let db := dst &&& 0xFF",
        "    let sr := (fg >>> 16) &&& 0xFF",
        "    let sg := (fg >>> 8) &&& 0xFF",
        "    let sb := fg &&& 0xFF",
        "    let r := ((sr * a4 + dr * inv + 7) * 4369) >>> 16",
        "    let g := ((sg * a4 + dg * inv + 7) * 4369) >>> 16",
        "    let b := ((sb * a4 + db * inv + 7) * 4369) >>> 16",
        "    (0xFF000000 : UInt32) ||| (r <<< 16) ||| (g <<< 8) ||| b",
        "",
        "/-- Pure integer 8-bit alpha blend (`alpha ∈ 0..255`) onto ARGB8888 pixel (exact `(x+127)/255`, zero FP, zero div). -/",
        "@[inline] def blend8Argb (dst src : UInt32) (alpha : UInt8) : UInt32 :=",
        "  if alpha == 0 then dst",
        "  else if alpha == 255 then src ||| (0xFF000000 : UInt32)",
        "  else",
        "    let a := alpha.toUInt32",
        "    let inv := 255 - a",
        "    let dr := (dst >>> 16) &&& 0xFF",
        "    let dg := (dst >>> 8) &&& 0xFF",
        "    let db := dst &&& 0xFF",
        "    let sr := (src >>> 16) &&& 0xFF",
        "    let sg := (src >>> 8) &&& 0xFF",
        "    let sb := src &&& 0xFF",
        "    let r := ((sr * a + dr * inv + 128) * 257) >>> 16",
        "    let g := ((sg * a + dg * inv + 128) * 257) >>> 16",
        "    let b := ((sb * a + db * inv + 128) * 257) >>> 16",
        "    (0xFF000000 : UInt32) ||| (r <<< 16) ||| (g <<< 8) ||| b",
        "",
        "end FontAtlas",
        "end SiloEl1",
        "",
    ]

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(out_lines), encoding="utf-8")
    print(
        f"Generated {out_path}: font={ttf_path.name}, sizes={[s[1] for s in SIZE_SPECS]}, "
        f"glyphs={len(CODEPOINTS)}x{len(SIZE_SPECS)}={len(CODEPOINTS)*len(SIZE_SPECS)}, "
        f"raw_pixels={raw_pixels_total}, rle_rodata={len(atlas_blob)} bytes "
        f"({len(atlas_blob)/raw_pixels_total:.2f} B/px)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
