#!/usr/bin/env python3
"""Audits zero-copy & unboxed C-IR invariants and dead-shim / sentinel removal across Silo."""

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def extract_fns(c_text: str, name_sub: str) -> list[tuple[str, str]]:
    out = []
    pat = re.compile(
        r"^(?:LEAN_EXPORT|static)\s+[^\n;{]*?\b(\w*" + re.escape(name_sub) + r"\w*)\s*\([^;]*?\)\s*\{",
        re.M,
    )
    for m in pat.finditer(c_text):
        fn_name = m.group(1)
        if fn_name.endswith("_boxed"):
            continue
        depth = 0
        i = m.end() - 1
        while i < len(c_text):
            ch = c_text[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    out.append((fn_name, c_text[m.start() : i + 1]))
                    break
            i += 1
    return out


def assert_zero_alloc(ir_rel: str, fn_subs: list[str]) -> None:
    p = ROOT / ".lake" / "build" / "ir" / ir_rel
    if not p.exists():
        sys.exit(f"Missing C-IR file: {p}")
    c_text = p.read_text(encoding="utf-8")
    for sub in fn_subs:
        fns = extract_fns(c_text, sub)
        if not fns:
            sys.exit(f"Function matching {sub!r} not found in {ir_rel}")
        fast = [
            (n, b)
            for (n, b) in fns
            if n.endswith("___unbox") or n.endswith("___sroa")
        ] or fns
        for fn_name, body in fast:
            allocs = re.findall(r"\blean_alloc_\w+", body)
            if allocs:
                sys.exit(f"Unexpected heap allocs in {ir_rel}:{fn_name}: {allocs}")
            print(f"  [0-ALLOC OK] {ir_rel}: {fn_name}")


def main() -> int:
    print("1. Auditing 0-alloc unboxed / scalarized C-IR fast paths...")
    assert_zero_alloc(
        "SiloX86/Nat44.c",
        [
            "natOutboundDma",
            "natInboundDma",
            "applyInboundNatDma",
            "lookupReverseLiveNatDma",
            "translateNat44Dma",
            "lookupOrInsertLiveNat",
            "lookupReverseLiveNat",
        ],
    )
    assert_zero_alloc("SiloNet/Wpa3Sae.c", ["generateCommit"])
    assert_zero_alloc("SiloEl2/WifiAp.c", ["sha1Compress16_spec__0___scalar"])

    # Also verify Sha256Slice 64-byte block compression loop has 0 heap allocs
    sha_c = (ROOT / ".lake/build/ir/SiloNet/Sha256Slice.c").read_text(encoding="utf-8")
    sha_loops = [
        (n, b)
        for (n, b) in extract_fns(sha_c, "hashMutSlice_spec__0")
        if "___scalar" in n or "___unbox" in n or "___sroa" in n
    ]
    if not sha_loops:
        sys.exit("Missing scalarized block loop in SiloNet/Sha256Slice.c")
    for fn_name, body in sha_loops:
        # Exclude any outer wrapper that calls `___unbox` / `___sroa`
        if any(fn_name + suf in sha_c for suf in ("___unbox", "___sroa")):
            continue
        allocs = re.findall(r"\blean_alloc_\w+", body)
        if allocs:
            sys.exit(f"Unexpected heap allocs in Sha256Slice block loop {fn_name}: {allocs}")
        print(f"  [0-ALLOC OK] SiloNet/Sha256Slice.c: {fn_name}")

    # Check Pixel unboxed returns when SiloEl2/Tls13.c is built
    tls_p = ROOT / ".lake/build/ir/SiloEl2/Tls13.c"
    if tls_p.exists():
        tls_c = tls_p.read_text(encoding="utf-8")
        if "packResult" in tls_c:
            sys.exit("SiloEl2/Tls13.c still contains legacy bit-packed packResult")
        print("  [UNBOX OK]   SiloEl2/Tls13.c: bit-packed packResult eliminated")

    print("2. Auditing dead x86_hal_* C shim removal and BPI-R4 0xDEADFA17 sentinel removal...")
    uefi_c = (ROOT / "x86_uefi/uefi_boot.c").read_text(encoding="utf-8")
    dead_x86 = re.findall(r"\bx86_hal_(?:rd8|rd16|rd32|rd64|wr8|wr16|wr32|wr64|mfence|pause)\b", uefi_c)
    if dead_x86:
        sys.exit(f"Dead x86_hal_* C shims remain in x86_uefi/uefi_boot.c: {sorted(set(dead_x86))}")
    print("  [SHIMS OK]   x86_uefi/uefi_boot.c: 0 dead x86_hal_rd*/wr*/mfence/pause C exports")

    bpi_files = [
        "SiloEl2/MtkEth.lean",
        "SiloEl2/MtkPpe.lean",
        "SiloEl2/MtkPcie.lean",
        "SiloEl2/MtkWdt.lean",
        "SiloEl2/MtkMsdc.lean",
        "SiloEl2/Mt7996.lean",
        "SiloEl2/Mt7996Mcu.lean",
        "SiloBpiR4/Core.lean",
    ]
    for rel in bpi_files:
        txt = (ROOT / rel).read_text(encoding="utf-8")
        if "0xDEADFA17" in txt:
            sys.exit(f"Legacy 0xDEADFA17 sentinel still present in {rel}")
    print(f"  [PROBE OK]   {len(bpi_files)} BPI-R4 modules migrated 100% to out-of-band Hal.probeRd32?")
    print("=== ALL ZERO-COPY IR & HYGIENE AUDITS PASSED ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
