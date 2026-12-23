#!/usr/bin/env python3
"""Single-source-of-truth ABI struct layout generator for Silo EL2.

Generates:
  - SiloEl2/AbiLayouts.lean   (Lean 4 offset constants + compile-time decide proofs)
  - el2/abi_layouts_check.h   (C11 structs + _Static_assert(offsetof/sizeof) checks)

Run:
  python3 tools/gen_abi_layouts.py
  cc -std=c11 -Wall -Wextra -Werror -fsyntax-only -x c el2/abi_layouts_check.h
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import List, Tuple

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class Field:
    c_type: str
    c_name: str
    lean_name: str
    size: int
    align: int
    array_len: int = 1


@dataclass(frozen=True)
class StructLayout:
    c_struct: str
    lean_ns: str
    doc: str
    fields: List[Field]
    expected_size: int
    defined_in_hal_c: bool = False


def compute_offsets(layout: StructLayout) -> Tuple[List[Tuple[Field, int]], int]:
    off = 0
    max_align = 1
    out: List[Tuple[Field, int]] = []
    for f in layout.fields:
        if f.align > max_align:
            max_align = f.align
        rem = off % f.align
        if rem != 0:
            off += f.align - rem
        out.append((f, off))
        off += f.size * f.array_len
    rem = off % max_align
    if rem != 0:
        off += max_align - rem
    if off != layout.expected_size:
        raise ValueError(
            f"{layout.c_struct}: computed sizeof={off:#x} != expected {layout.expected_size:#x}"
        )
    return out, off


LAYOUTS: List[StructLayout] = [
    StructLayout(
        c_struct="el2_el1_ret_ctx",
        lean_ns="El1RetCtxLayout",
        doc="EL2->EL1 callee-saved return context (`el2/el2_hal.c`, `el2/El2NativeHal.lean`, `pixel_boot.S`).",
        expected_size=0x70,
        defined_in_hal_c=True,
        fields=[
            Field("uint64_t", "x19_to_x28", "offX19ToX28", 8, 8, array_len=10),
            Field("uint64_t", "fp",         "offFp",       8, 8),
            Field("uint64_t", "lr",         "offLr",       8, 8),
            Field("uint64_t", "sp",         "offSp",       8, 8),
            Field("uint64_t", "active",     "offActive",   8, 8),
        ],
    ),
    StructLayout(
        c_struct="el2_vcpu_ctx",
        lean_ns="VcpuCtxLayout",
        doc="Preemptive SMP vCPU context (`struct el2_vcpu_ctx` in `el2/el2_hal.c` & `pixel_boot.S`).",
        expected_size=0x1E0,
        defined_in_hal_c=True,
        fields=[
            Field("uint64_t", "x",           "offRegs",       8, 8, array_len=31),
            Field("uint64_t", "elr_el2",     "offElr",        8, 8),
            Field("uint64_t", "spsr_el2",    "offSpsr",       8, 8),
            Field("uint64_t", "sp_el1",      "offSpEl1",      8, 8),
            Field("uint64_t", "cptr_el2",    "offCptr",       8, 8),
            Field("uint64_t", "vttbr_el2",   "offVttbr",      8, 8),
            Field("uint64_t", "vmid",        "offVmid",       8, 8),
            Field("uint64_t", "cpacr_el1",   "offCpacr",      8, 8),
            Field("uint64_t", "sctlr_el1",   "offSctlr1",     8, 8),
            Field("uint64_t", "hcr_el2",     "offHcr",        8, 8),
            Field("uint64_t", "sp_el0",      "offSpEl0",      8, 8),
            Field("uint64_t", "tpidr_el1",   "offTpidr1",     8, 8),
            Field("uint64_t", "state",       "offState",      8, 8),
            Field("uint64_t", "core_id",     "offCoreId",     8, 8),
            Field("uint64_t", "wake_tick",   "offWakeTick",   8, 8),
            Field("uint64_t", "exit_code",   "offExitCode",   8, 8),
            Field("uint64_t", "ticks_run",   "offTicksRun",   8, 8),
            Field("uint64_t", "enable_neon", "offEnableNeon", 8, 8),
            Field("uint64_t", "vbar_el1",    "offVbar1",      8, 8),
            Field("uint64_t", "elr_el1",     "offElr1",       8, 8),
            Field("uint64_t", "spsr_el1",    "offSpsr1",      8, 8),
            Field("uint64_t", "esr_el1",     "offEsr1",       8, 8),
            Field("uint64_t", "far_el1",     "offFar1",       8, 8),
            Field("uint64_t", "tpidr_el0",   "offTpidr0",     8, 8),
            Field("uint64_t", "ich_lr0",     "offIchLr0",     8, 8),
            Field("uint64_t", "ich_vmcr",    "offIchVmcr",    8, 8),
            Field("uint64_t", "ttbr0_el1",   "offTtbr0El1",   8, 8),
            Field("uint64_t", "tcr_el1",     "offTcrEl1",     8, 8),
            Field("uint64_t", "mair_el1",    "offMairEl1",    8, 8),
            Field("uint64_t", "rsvd_ctx",    "offRsvdCtx",    8, 8),
        ],
    ),
    StructLayout(
        c_struct="ufs_utrd",
        lean_ns="UfsUtrdLayout",
        doc="JEDEC UFSHCI UTP Transfer Request Descriptor (UTRD, 32 bytes).",
        expected_size=0x20,
        fields=[
            Field("uint32_t", "header_dw0",      "offHeaderDw0",   4, 4),
            Field("uint32_t", "header_dw1",      "offHeaderDw1",   4, 4),
            Field("uint32_t", "ocs",             "offOcs",         4, 4),
            Field("uint32_t", "header_dw3",      "offHeaderDw3",   4, 4),
            Field("uint32_t", "ucd_ba_lo",       "offUcdBaLo",     4, 4),
            Field("uint32_t", "ucd_ba_hi",       "offUcdBaHi",     4, 4),
            Field("uint32_t", "rsp_upiu_len_off","offRspLenOff",   4, 4),
            Field("uint32_t", "prdt_len_off",    "offPrdtLenOff",  4, 4),
        ],
    ),
    StructLayout(
        c_struct="ufs_prdt_entry",
        lean_ns="UfsPrdtLayout",
        doc="JEDEC UFSHCI Physical Region Description Table entry (PRDT, 16 bytes).",
        expected_size=0x10,
        fields=[
            Field("uint32_t", "base_addr_lo", "offBaseAddrLo", 4, 4),
            Field("uint32_t", "base_addr_hi", "offBaseAddrHi", 4, 4),
            Field("uint32_t", "reserved",     "offReserved",   4, 4),
            Field("uint32_t", "byte_count",   "offByteCount",  4, 4),
        ],
    ),
    StructLayout(
        c_struct="ufs_upiu_cmd",
        lean_ns="UfsUpiuCmdLayout",
        doc="JEDEC UFS Command/Query Request UPIU (32-byte header + CDB/TSF).",
        expected_size=0x20,
        fields=[
            Field("uint32_t", "dw0_txn_flags_lun_tag", "offDw0", 4, 4),
            Field("uint32_t", "dw1_cmdset_qfunc",      "offDw1", 4, 4),
            Field("uint32_t", "dw2_ehs_data_len",      "offDw2", 4, 4),
            Field("uint32_t", "dw3_exp_xfer_or_qop",   "offDw3", 4, 4),
            Field("uint32_t", "dw4_cdb0_or_tsf0",      "offDw4", 4, 4),
            Field("uint32_t", "dw5_cdb1_or_tsf1",      "offDw5", 4, 4),
            Field("uint32_t", "dw6_cdb2_or_tsf2",      "offDw6", 4, 4),
            Field("uint32_t", "dw7_cdb3_or_tsf3",      "offDw7", 4, 4),
        ],
    ),
    StructLayout(
        c_struct="ufs_upiu_rsp",
        lean_ns="UfsUpiuRspLayout",
        doc="JEDEC UFS Response/Query Response UPIU with SCSI fixed sense fields (48 bytes).",
        expected_size=0x30,
        fields=[
            Field("uint32_t", "dw0_txn_flags_lun_tag", "offDw0",       4, 4),
            Field("uint32_t", "dw1_resp_status",       "offDw1",       4, 4),
            Field("uint32_t", "dw2_ehs_data_len",      "offDw2",       4, 4),
            Field("uint32_t", "dw3_residual_cnt",      "offDw3",       4, 4),
            Field("uint32_t", "dw4_tsf0",              "offDw4",       4, 4),
            Field("uint32_t", "dw5_tsf1",              "offDw5",       4, 4),
            Field("uint32_t", "dw6_tsf2",              "offDw6",       4, 4),
            Field("uint32_t", "dw7_tsf3",              "offDw7",       4, 4),
            Field("uint32_t", "sense_len_hdr",         "offSenseHdr",  4, 4),
            Field("uint32_t", "sense_key_word",        "offSenseKey",  4, 4),
            Field("uint32_t", "sense_info_word",       "offSenseInfo", 4, 4),
            Field("uint32_t", "sense_asc_word",        "offSenseAsc",  4, 4),
        ],
    ),
    StructLayout(
        c_struct="ufs_gpt_header",
        lean_ns="GptHeaderLayout",
        doc="UEFI GPT Header (LBA 1, 96-byte 8-byte-aligned prefix; spec headerSize=92).",
        expected_size=0x60,
        fields=[
            Field("uint32_t", "sig_lo",            "offSigLo",        4, 4),
            Field("uint32_t", "sig_hi",            "offSigHi",        4, 4),
            Field("uint32_t", "revision",          "offRevision",     4, 4),
            Field("uint32_t", "header_size",       "offHeaderSize",   4, 4),
            Field("uint32_t", "header_crc32",      "offHeaderCrc32",  4, 4),
            Field("uint32_t", "reserved",          "offReserved",     4, 4),
            Field("uint64_t", "my_lba",            "offMyLba",        8, 8),
            Field("uint64_t", "alternate_lba",     "offAltLba",       8, 8),
            Field("uint64_t", "first_usable_lba",  "offFirstUsable",  8, 8),
            Field("uint64_t", "last_usable_lba",   "offLastUsable",   8, 8),
            Field("uint64_t", "disk_guid_lo",      "offDiskGuidLo",   8, 8),
            Field("uint64_t", "disk_guid_hi",      "offDiskGuidHi",   8, 8),
            Field("uint64_t", "part_entry_lba",    "offPartEntLba",   8, 8),
            Field("uint32_t", "num_part_entries",  "offNumEntries",   4, 4),
            Field("uint32_t", "sizeof_part_entry", "offEntrySize",    4, 4),
            Field("uint32_t", "part_array_crc32",  "offPartArrCrc32", 4, 4),
            Field("uint32_t", "pad_tail",          "offPadTail",      4, 4),
        ],
    ),
    StructLayout(
        c_struct="ufs_gpt_entry",
        lean_ns="GptEntryLayout",
        doc="UEFI GPT Partition Entry (128 bytes).",
        expected_size=0x80,
        fields=[
            Field("uint64_t", "type_guid_lo",   "offTypeGuidLo",   8, 8),
            Field("uint64_t", "type_guid_hi",   "offTypeGuidHi",   8, 8),
            Field("uint64_t", "unique_guid_lo", "offUniqueGuidLo", 8, 8),
            Field("uint64_t", "unique_guid_hi", "offUniqueGuidHi", 8, 8),
            Field("uint64_t", "first_lba",      "offFirstLba",     8, 8),
            Field("uint64_t", "last_lba",       "offLastLba",      8, 8),
            Field("uint64_t", "attributes",     "offAttributes",   8, 8),
            Field("uint16_t", "part_name",      "offPartName",     2, 2, array_len=36),
        ],
    ),
]


def emit_lean() -> str:
    lines: List[str] = [
        "/-! AUTO-GENERATED by `tools/gen_abi_layouts.py` — DO NOT EDIT BY HAND.",
        "",
        "    Checked ABI struct layouts shared between Lean (`SiloEl2.Scheduler`, `SiloEl2.Ufs`),",
        "    C (`el2/el2_hal.c`, `el2/abi_layouts_check.h`), and ARM64 assembly (`pixel_boot.S`).",
        "    Every offset and struct size is verified both by Lean `decide` proofs below and by",
        "    C11 `_Static_assert(offsetof(...) == ...)` in `el2/abi_layouts_check.h`.",
        "-/",
        "",
        "namespace SiloEl2",
        "",
        "namespace AbiLayouts",
        "",
    ]

    for layout in LAYOUTS:
        computed, total_sz = compute_offsets(layout)
        lines.append(f"-- {layout.doc}")
        lines.append(f"namespace {layout.lean_ns}")
        lines.append(f"def structSize : UInt64 := 0x{total_sz:03X}")
        for f, off in computed:
            lines.append(f"def {f.lean_name:<16} : UInt64 := 0x{off:03X}")
        # Compile-time alignment and non-overlap theorem
        conds = []
        for idx, (f, off) in enumerate(computed):
            conds.append(f"{f.lean_name} % {f.align} = 0")
            end_off = off + f.size * f.array_len
            if idx + 1 < len(computed):
                nxt_f, _ = computed[idx + 1]
                conds.append(f"{f.lean_name} + {f.size * f.array_len} ≤ {nxt_f.lean_name}")
            else:
                conds.append(f"{f.lean_name} + {f.size * f.array_len} ≤ structSize")
        lines.append("")
        lines.append("theorem layout_valid :")
        lines.append("    " + " ∧\n    ".join(conds) + " := by")
        lines.append("  decide")
        lines.append(f"end {layout.lean_ns}")
        lines.append("")

    lines.append("end AbiLayouts")
    lines.append("")
    lines.append("end SiloEl2")
    lines.append("")
    return "\n".join(lines)


def emit_c_header() -> str:
    lines: List[str] = [
        "/* AUTO-GENERATED by tools/gen_abi_layouts.py — DO NOT EDIT BY HAND.",
        " *",
        " * Validates every Lean ABI struct offset against C11 struct layouts via",
        " * _Static_assert(offsetof(...) == ...) and _Static_assert(sizeof(...) == ...).",
        " */",
        "#ifndef SILO_EL2_ABI_LAYOUTS_CHECK_H",
        "#define SILO_EL2_ABI_LAYOUTS_CHECK_H",
        "",
        "#include <stddef.h>",
        "#include <stdint.h>",
        "",
    ]

    for layout in LAYOUTS:
        computed, total_sz = compute_offsets(layout)
        if layout.defined_in_hal_c:
            lines.append("#ifndef SILO_EL2_HAL_DEFINES_CTX_STRUCTS")
        lines.append(f"struct {layout.c_struct} {{")
        for f, off in computed:
            arr = f"[{f.array_len}]" if f.array_len > 1 else ""
            lines.append(f"    {f.c_type} {f.c_name}{arr}; /* 0x{off:03X} */")
        lines.append("};")
        if layout.defined_in_hal_c:
            lines.append("#endif /* !SILO_EL2_HAL_DEFINES_CTX_STRUCTS */")
        lines.append("")
        lines.append(
            f'_Static_assert(sizeof(struct {layout.c_struct}) == 0x{total_sz:03X}u, '
            f'"sizeof(struct {layout.c_struct}) mismatch with SiloEl2.AbiLayouts");'
        )
        for f, off in computed:
            lines.append(
                f'_Static_assert(offsetof(struct {layout.c_struct}, {f.c_name}) == 0x{off:03X}u, '
                f'"offsetof({layout.c_struct}.{f.c_name}) mismatch with SiloEl2.AbiLayouts");'
            )
        lines.append("")

    lines.append("#endif /* SILO_EL2_ABI_LAYOUTS_CHECK_H */")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    lean_path = ROOT / "SiloEl2" / "AbiLayouts.lean"
    c_path = ROOT / "el2" / "abi_layouts_check.h"
    lean_path.write_text(emit_lean(), encoding="utf-8")
    c_path.write_text(emit_c_header(), encoding="utf-8")
    print(f"Generated {lean_path.relative_to(ROOT)} and {c_path.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
