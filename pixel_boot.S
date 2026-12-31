.section .text.head, "ax"
.global _image_start
.global _start_el2
.global el2_enter_el1
.global el2_call_el1
.global el2_return_from_el1
.global el2_psci_system_off
.global el2_enable_dit
.global el2_enable_mmu_caches
.global el2_install_stage2
.global el2_dcache_clean_range
.global el2_dcache_civac_range
.global el2_dcache_cvau_range
.global el2_memzero_fast
.global el2_memcpy_fast
.global el2_fnv1a64_fast
.global el2_sha256_blocks_fast
.global el2_debayer_raw10_304x228
.global el2_ic_iallu
.global el2_smc4_raw
.global el2_smc8_raw
.global el2_probe_read32
.global el2_probe_write32
.global el2_guard_enter
.global el2_guard_leave
.global el2_guard_is_active
.global el2_debug_trigger_udf
.global el2_kexec_trampoline
.global el2_kexec_trampoline_end
.global el2_psci_call
.global el2_secondary_entry
.global el2_secondary_entry_pa
.global el2_mark_lean_ready
.global el2_crash_frame
.global el2_idle_wait
.global el2_hyp_lock
.global el2_hyp_unlock
.global el2_hyp_lock_owner
.global g_hyp_lock_stats
.global el2_vcpu_try_wake
.global el2_tlbi_vmid
.global el2_call_vcpu
.global el2_wfi_wait
.global el2_read_isar2
.global el2_read_icc_sre_el2
.global el2_read_icc_pmr_el1
.global el2_write_icc_pmr_el1
.global el2_read_icc_igrpen1_el1
.global el2_write_icc_igrpen1_el1
.global el2_read_icc_hppir1_el1
.global el2_read_mpidr_el1
.global el2_read_cnthp_ctl
.global el2_write_cnthp_ctl
.global el2_write_cnthp_cval
.global el2_enable_icc_sre_el2
.global el2_spin_wait
.global el2_wfet_wait
.global el2_wfi_once
.global el2_wfit_once
.global el2_fatal_halt
.global el2_read_hcr_el2
.global el2_write_hcr_el2
.global el2_read_daif
.global el2_write_daif
.global el2_irq_mask
.global el2_irq_unmask
.global el2_read_cntvct

/* ============================================================================
 * Standard 64-byte ARM64 Linux Image Header (required by Pixel ABL & QEMU -kernel)
 * ============================================================================ */
_image_start:
    b _start_el2                    /* 0x00: code0 */
    .word 0                         /* 0x04: code1 */
    .quad 0x00080000                /* 0x08: text_offset (512 KiB) */
    .quad _image_end - _image_start /* 0x10: image_size (includes .bss & stack) */
    .quad 0x000000000000000A        /* 0x18: flags = LE, 4K pages, load anywhere */
    .quad 0                         /* 0x20: res2 */
    .quad 0                         /* 0x28: res3 */
    .quad 0                         /* 0x30: res4 */
    .word 0x644d5241                /* 0x38: magic "ARM\x64" */
    .word 0                         /* 0x3c: res5 */

.section .text.boot, "ax"
_start_el2:
    /* Save x0 = FDT physical address from bootloader (ABL / U-Boot / QEMU) BEFORE clobbering x0 */
    mov x20, x0

    /* Mask interrupts and tag Core 0 via tpidr_el2 (only when actually booted at EL2) */
    msr daifset, #0xf
    mrs x1, CurrentEL
    lsr x1, x1, #2
    cmp x1, #2
    b.ne 0f
    msr tpidr_el2, xzr
0:
    /* Compute actual runtime load address via PC-relative ADR */
    adr x19, _image_start

    /* On low-DRAM boards (BPI-R4 / QEMU: runtimeBase < 0x80000000), write "S1LO" + CurrentEL + fdtPa to 0x58000000 */
    movz x2, #0x8000, lsl #16
    cmp x19, x2
    b.hs 01f
    movz x2, #0x5800, lsl #16
    movz x3, #0x3153            /* "S1" */
    movk x3, #0x4f4c, lsl #16   /* "LO" */
    str w3, [x2]
    str w1, [x2, #4]            /* record CurrentEL (2 = EL2, 1 = EL1) */
    str x20, [x2, #8]           /* record fdtPa from U-Boot */
    dc civac, x2
    dsb sy
01:

    /* Apply R_AARCH64_RELATIVE (type 1027) relocations in .rela.dyn */
    adrp x1, _rela_start
    add  x1, x1, :lo12:_rela_start
    adrp x2, _rela_end
    add  x2, x2, :lo12:_rela_end
1:
    cmp x1, x2
    b.hs 2f
    ldp x3, x4, [x1]        /* x3 = r_offset, x4 = r_info */
    ldr x5, [x1, #16]       /* x5 = r_addend */
    and x4, x4, #0xffffffff
    cmp x4, #1027           /* R_AARCH64_RELATIVE */
    b.ne 3f
    add x6, x19, x5
    str x6, [x19, x3]
3:
    add x1, x1, #24
    b 1b
2:
    /* Zero .bss */
    adrp x1, _bss_start
    add  x1, x1, :lo12:_bss_start
    adrp x2, _bss_end
    add  x2, x2, :lo12:_bss_end
4:
    cmp x1, x2
    b.hs 5f
    str xzr, [x1], #8
    b 4b
5:
    /* Set up stack (PC-relative) */
    adrp x0, _el2_stack_top
    add  x0, x0, :lo12:_el2_stack_top
    mov sp, x0

    /* Only install VBAR_EL2 if we actually booted at EL2 */
    mrs x0, CurrentEL
    lsr x0, x0, #2
    cmp x0, #2
    b.ne 6f
    adrp x0, el2_vectors
    add  x0, x0, :lo12:el2_vectors
    msr vbar_el2, x0
    msr cntvoff_el2, xzr            /* ensure CNTVCT_EL0 == CNTPCT_EL0 for WFET */
    isb
6:
    /* Call pixel_main(fdt_pa, runtime_base) */
    mov x0, x20
    mov x1, x19
    bl pixel_main

park_core:
    wfe
    b park_core

/* Enable PSTATE.DIT if ID_AA64PFR0_EL1.DIT [51:48] != 0 */
el2_enable_dit:
    mrs x0, id_aa64pfr0_el1
    ubfx x0, x0, #48, #4
    cbz x0, 1f
    .inst 0xd503415f        /* msr DIT, #1 */
    isb
    mov x0, #1
    ret
1:
    mov x0, #0
    ret

/* void el2_enable_mmu_caches(uint64_t l1_phys, uint64_t tcr_el2)
 * Enables EL2 Stage-1 identity MMU + L1/L2 Data & Instruction Caches.
 * Attr0 = Device-nGnRnE (0x00), Attr1 = Normal WB-WA (0xFF), Attr2 = Normal NC (0x44). */
el2_enable_mmu_caches:
    dsb sy
    movz x2, #0xFF00
    movk x2, #0x0044, lsl #16       /* Attr0=0x00 Device-nGnRnE, Attr1=0xFF WB-WA, Attr2=0x44 Normal NC */
    msr mair_el2, x2
    msr tcr_el2, x1
    msr ttbr0_el2, x0
    isb
    tlbi alle2
    ic iallu
    dsb sy
    isb
    mrs x2, sctlr_el2
    mov x3, #0x1005                 /* I (bit 12) | C (bit 2) | M (bit 0) */
    orr x2, x2, x3
    bic x2, x2, #(1 << 19)          /* clear WXN */
    bic x2, x2, #(1 << 1)           /* clear A (allow unaligned normal accesses) */
    msr sctlr_el2, x2
    isb
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_dcache_clean_range(uint64_t start, uint64_t size) */
el2_dcache_clean_range:
    add x1, x0, x1
    and x0, x0, #~63
1:
    cmp x0, x1
    b.hs 2f
    dc cvac, x0
    add x0, x0, #64
    b 1b
2:
    dsb sy
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_dcache_civac_range(uint64_t start, uint64_t size) */
el2_dcache_civac_range:
    add x1, x0, x1
    and x0, x0, #~63
1:
    cmp x0, x1
    b.hs 2f
    dc civac, x0
    add x0, x0, #64
    b 1b
2:
    dsb sy
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_dcache_cvau_range(uint64_t start, uint64_t size) — clean to PoU (keeps lines warm in L2/L3!) */
el2_dcache_cvau_range:
    add x1, x0, x1
    and x0, x0, #~63
1:
    cmp x0, x1
    b.hs 2f
    dc cvau, x0
    add x0, x0, #64
    b 1b
2:
    dsb ish
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_memzero_fast(uint64_t dst, uint64_t len) — 64 B/iter stp xzr,xzr */
el2_memzero_fast:
    cbz x1, 4f
    cmp x1, #64
    b.lo 3f
1:
    tst x0, #15
    b.eq 2f
    strb wzr, [x0], #1
    sub x1, x1, #1
    b 1b
2:
    cmp x1, #64
    b.lo 3f
    stp xzr, xzr, [x0], #16
    stp xzr, xzr, [x0], #16
    stp xzr, xzr, [x0], #16
    stp xzr, xzr, [x0], #16
    sub x1, x1, #64
    b 2b
3:
    cbz x1, 4f
    strb wzr, [x0], #1
    subs x1, x1, #1
    b.ne 3b
4:
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_memcpy_fast(uint64_t dst, uint64_t src, uint64_t len) — non-overlapping forward 64B/8B/1B */
el2_memcpy_fast:
    cbz x2, 4f
    orr x3, x0, x1
    tst x3, #7
    b.ne 3f
1:
    cmp x2, #64
    b.lo 2f
    ldp x3, x4, [x1], #16
    stp x3, x4, [x0], #16
    ldp x5, x6, [x1], #16
    stp x5, x6, [x0], #16
    ldp x3, x4, [x1], #16
    stp x3, x4, [x0], #16
    ldp x5, x6, [x1], #16
    stp x5, x6, [x0], #16
    sub x2, x2, #64
    b 1b
2:
    cmp x2, #8
    b.lo 3f
    ldr x3, [x1], #8
    str x3, [x0], #8
    sub x2, x2, #8
    b 2b
3:
    cbz x2, 4f
    ldrb w3, [x1], #1
    strb w3, [x0], #1
    subs x2, x2, #1
    b.ne 3b
4:
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* uint64_t el2_fnv1a64_fast(uint64_t pa, uint64_t len) */
el2_fnv1a64_fast:
    movz x2, #0x2325
    movk x2, #0x8422, lsl #16
    movk x2, #0x9ce4, lsl #32
    movk x2, #0xcbf2, lsl #48
    movz x3, #0x01b3
    movk x3, #0x0100, lsl #32
    cbz x1, 2f
1:
    ldrb w4, [x0], #1
    eor x2, x2, x4
    mul x2, x2, x3
    subs x1, x1, #1
    b.ne 1b
2:
    mov x0, x2
    ret

/* void el2_sha256_blocks_fast(uint64_t workPa, uint64_t blkPa, uint64_t numBlocks, uint64_t kBase)
 * Pure scalar ARM64 SHA-256 compression (zero FP/NEON regs, handles aligned & unaligned blkPa).
 * Layout: workPa[0..255] = W[0..63] u32 LE scratch, workPa[0x100..0x11F] = H[0..7] u32 LE state.
 * Returns x0 = 1 (Lean 4 Unit = lean_box(0)). */
el2_sha256_blocks_fast:
    cbz x2, .Lsha_empty
    sub sp, sp, #96
    stp x19, x20, [sp, #0]
    stp x21, x22, [sp, #16]
    stp x23, x24, [sp, #32]
    stp x25, x26, [sp, #48]
    stp x27, x28, [sp, #64]
    stp x29, x30, [sp, #80]
    mov x19, x0                     /* workPa */
    mov x20, x1                     /* blkPa */
    mov x21, x2                     /* numBlocks */
    mov x22, x3                     /* kBase (g_sha256_k) */
    add x15, x19, #0x100            /* &H[0] */

.Lsha_block:
    /* 1. Load 16 big-endian u32 words -> W[0..15] */
    mov x5, #0
    tst x20, #3
    b.ne .Lsha_load_unaligned
.Lsha_load_aligned:
    ldr w4, [x20, x5]
    rev w4, w4
    str w4, [x19, x5]
    add x5, x5, #4
    cmp x5, #64
    b.lo .Lsha_load_aligned
    b .Lsha_expand_init
.Lsha_load_unaligned:
    add x6, x20, x5
    ldrb w7, [x6, #0]
    ldrb w8, [x6, #1]
    ldrb w9, [x6, #2]
    ldrb w10, [x6, #3]
    orr w7, w8, w7, lsl #8
    orr w7, w9, w7, lsl #8
    orr w7, w10, w7, lsl #8
    str w7, [x19, x5]
    add x5, x5, #4
    cmp x5, #64
    b.lo .Lsha_load_unaligned

.Lsha_expand_init:
    /* 2. Expand W[16..63] */
    mov x5, #64
.Lsha_expand:
    sub x6, x5, #60
    ldr w7, [x19, x6]               /* W[i-15] */
    ror w8, w7, #7
    ror w9, w7, #18
    eor w8, w8, w9
    eor w8, w8, w7, lsr #3          /* s0 */
    sub x6, x5, #8
    ldr w7, [x19, x6]               /* W[i-2] */
    ror w9, w7, #17
    ror w10, w7, #19
    eor w9, w9, w10
    eor w9, w9, w7, lsr #10         /* s1 */
    sub x6, x5, #64
    ldr w7, [x19, x6]               /* W[i-16] */
    sub x6, x5, #28
    ldr w10, [x19, x6]              /* W[i-7] */
    add w7, w7, w8
    add w7, w7, w10
    add w7, w7, w9
    str w7, [x19, x5]
    add x5, x5, #4
    cmp x5, #256
    b.lo .Lsha_expand

    /* 3. Load state H[0..7] -> a..h = w23, w24, w25, w26, w27, w28, w13, w14 */
    ldp w23, w24, [x15, #0]
    ldp w25, w26, [x15, #8]
    ldp w27, w28, [x15, #16]
    ldp w13, w14, [x15, #24]

    /* 4. 64 compression rounds */
    mov x5, #0
.Lsha_round:
    ldr w6, [x19, x5]               /* W[i] */
    ldr w7, [x22, x5]               /* K[i] */
    add w6, w6, w7
    add w6, w6, w14                 /* h + K[i] + W[i] */
    ror w7, w27, #6
    ror w8, w27, #11
    eor w7, w7, w8
    ror w8, w27, #25
    eor w7, w7, w8                  /* S1 */
    add w6, w6, w7
    and w7, w27, w28                /* e & f */
    bic w8, w13, w27                /* (~e) & g */
    eor w7, w7, w8                  /* ch */
    add w6, w6, w7                  /* t1 */
    ror w7, w23, #2
    ror w8, w23, #13
    eor w7, w7, w8
    ror w8, w23, #22
    eor w7, w7, w8                  /* S0 */
    and w8, w23, w24                /* a & b */
    and w9, w23, w25                /* a & c */
    eor w8, w8, w9
    and w9, w24, w25                /* b & c */
    eor w8, w8, w9                  /* maj */
    add w7, w7, w8                  /* t2 */
    mov w14, w13                    /* h = g */
    mov w13, w28                    /* g = f */
    mov w28, w27                    /* f = e */
    add w27, w26, w6                /* e = d + t1 */
    mov w26, w25                    /* d = c */
    mov w25, w24                    /* c = b */
    mov w24, w23                    /* b = a */
    add w23, w6, w7                 /* a = t1 + t2 */
    add x5, x5, #4
    cmp x5, #256
    b.lo .Lsha_round

    /* 5. Accumulate into H[0..7] */
    ldp w6, w7, [x15, #0]
    add w6, w6, w23
    add w7, w7, w24
    stp w6, w7, [x15, #0]
    ldp w6, w7, [x15, #8]
    add w6, w6, w25
    add w7, w7, w26
    stp w6, w7, [x15, #8]
    ldp w6, w7, [x15, #16]
    add w6, w6, w27
    add w7, w7, w28
    stp w6, w7, [x15, #16]
    ldp w6, w7, [x15, #24]
    add w6, w6, w13
    add w7, w7, w14
    stp w6, w7, [x15, #24]

    add x20, x20, #64
    subs x21, x21, #1
    b.ne .Lsha_block

    ldp x19, x20, [sp, #0]
    ldp x21, x22, [sp, #16]
    ldp x23, x24, [sp, #32]
    ldp x25, x26, [sp, #48]
    ldp x27, x28, [sp, #64]
    ldp x29, x30, [sp, #80]
    add sp, sp, #96
.Lsha_empty:
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_debayer_raw10_304x228(uint64_t cfgPa)
 * Pure-scalar ARM64 MIPI RAW10 -> ARGB8888 (3x3 or 4x4) viewfinder + optional RGB24 dump.
 * Zero FP/NEON regs, strictly byte-safe loads, returns x0 = 1 (Lean 4 Unit). */
el2_debayer_raw10_304x228:
    sub sp, sp, #96
    stp x19, x20, [sp, #0]
    stp x21, x22, [sp, #16]
    stp x23, x24, [sp, #32]
    stp x25, x26, [sp, #48]
    stp x27, x28, [sp, #64]
    stp x29, x30, [sp, #80]

    ldp x19, x20, [x0, #0]          /* x19=srcRawPa, x20=fbBase */
    ldp x21, x22, [x0, #16]         /* x21=fbStrideBytes, x22=dstX */
    ldp x23, x24, [x0, #32]         /* x23=dstY, x24=rMulQ12 */
    ldp x25, x26, [x0, #48]         /* x25=gMulQ12, x26=bMulQ12 */
    ldp x27, x28, [x0, #64]         /* x27=flags, x28=dumpRgbPa */

    mov x16, #0                     /* rIdx = 0..227 */
.Ldeb_row:
    /* sx = (4 + ((227 - rIdx) * 1876) / 227) & ~1 (trims 2-px MIPI sensor edge border) */
    mov x0, #227
    sub x1, x0, x16
    mov x2, #1876
    mul x1, x1, x2
    udiv x1, x1, x0
    add x1, x1, #4
    bic x1, x1, #1
    lsr x15, x1, #2
    add x15, x15, x15, lsl #2       /* boff = (sx >> 2) * 5 */
    ubfx x14, x1, #1, #1            /* k = (sx >> 1) & 1 */

    /* dy = dstY + rIdx * scaleU (4 if bit0 else 3) */
    tst x27, #1
    b.eq .Ldeb_dy3
    add x0, x23, x16, lsl #2
    b .Ldeb_dy_ok
.Ldeb_dy3:
    add x0, x16, x16, lsl #1
    add x0, x23, x0
.Ldeb_dy_ok:
    mul x0, x0, x21
    add x0, x0, x22, lsl #2
    add x13, x20, x0                /* r0Pa */
    add x12, x13, x21               /* r1Pa */
    add x11, x12, x21               /* r2Pa */
    add x10, x11, x21               /* r3Pa */

    mov x17, #0                     /* bx = 0..303 */
.Ldeb_col:
    /* sy0 = (4 + ((isFront ? (303 - bx) : bx) * 1066) / 303) & ~1 (trims 2-line MIPI telemetry edge) */
    mov x0, #303
    tst x27, #2
    b.eq .Ldeb_sy_rear
    sub x1, x0, x17
    b .Ldeb_sy_mul
.Ldeb_sy_rear:
    mov x1, x17
.Ldeb_sy_mul:
    mov x2, #1066
    mul x1, x1, x2
    udiv x1, x1, x0
    add x1, x1, #4
    bic x1, x1, #1
    cmp x1, #620
    b.eq .Ldeb_sy_fix
    cmp x1, #622
    b.ne .Ldeb_sy_ok
.Ldeb_sy_fix:
    mov x1, #618
.Ldeb_sy_ok:
    mov x2, #2400
    mul x1, x1, x2
    add x1, x19, x1
    add x1, x1, x15                 /* x1 = row0 + boff */
    add x8, x1, #2400               /* x8 = row1 + boff */

    /* Unpack 2x2 RAW10 from row0 (x1) & row1 (x8) */
    ldrb w4, [x1, #4]
    ldrb w9, [x8, #4]
    cbnz x14, .Ldeb_k1
    ldrb w0, [x1, #0]
    ldrb w2, [x1, #1]
    ubfx w5, w4, #0, #2
    ubfx w6, w4, #2, #2
    orr w0, w5, w0, lsl #2          /* p00 */
    orr w1, w6, w2, lsl #2          /* p01 */
    ldrb w2, [x8, #0]
    ldrb w3, [x8, #1]
    ubfx w5, w9, #0, #2
    ubfx w6, w9, #2, #2
    orr w2, w5, w2, lsl #2          /* p10 */
    orr w3, w6, w3, lsl #2          /* p11 */
    b .Ldeb_ped
.Ldeb_k1:
    ldrb w0, [x1, #2]
    ldrb w2, [x1, #3]
    ubfx w5, w4, #4, #2
    ubfx w6, w4, #6, #2
    orr w0, w5, w0, lsl #2          /* p00 */
    orr w1, w6, w2, lsl #2          /* p01 */
    ldrb w2, [x8, #2]
    ldrb w3, [x8, #3]
    ubfx w5, w9, #4, #2
    ubfx w6, w9, #6, #2
    orr w2, w5, w2, lsl #2          /* p10 */
    orr w3, w6, w3, lsl #2          /* p11 */

.Ldeb_ped:
    tst x27, #8                     /* colorbar? ped=0 else 64 */
    mov w7, #64
    csel w7, wzr, w7, ne
    subs w0, w0, w7
    csel w0, w0, wzr, hi
    subs w1, w1, w7
    csel w1, w1, wzr, hi
    subs w2, w2, w7
    csel w2, w2, wzr, hi
    subs w3, w3, w7
    csel w3, w3, wzr, hi

    /* CFA select: greenDiag00 (bit2) => R=q01, G=(q00+q11)>>1, B=q10; else R=q00, G=(q01+q10)>>1, B=q11 */
    tst x27, #4
    b.eq .Ldeb_rggb
    add w4, w0, w3
    lsr w4, w4, #1                  /* G */
    mov w0, w1                      /* R */
    mov w1, w4                      /* G */
    /* B already in w2 */
    b .Ldeb_scale
.Ldeb_rggb:
    add w1, w1, w2
    lsr w1, w1, #1                  /* G */
    mov w2, w3                      /* B */
    /* R already in w0 */

.Ldeb_scale:
    mov x4, #255
    mul x0, x0, x24
    lsr x0, x0, #12
    cmp x0, x4
    csel x0, x4, x0, hi
    mul x1, x1, x25
    lsr x1, x1, #12
    cmp x1, x4
    csel x1, x4, x1, hi
    mul x2, x2, x26
    lsr x2, x2, #12
    cmp x2, x4
    csel x2, x4, x2, hi

    mov w5, #0xFF000000
    orr w5, w5, w0, lsl #16
    orr w5, w5, w1, lsl #8
    orr w5, w5, w2                  /* w5 = ARGB8888 (upper 32b zeroed) */

    tst x27, #1
    b.eq .Ldeb_wr3
    orr x6, x5, x5, lsl #32
    stp x6, x6, [x13], #16
    stp x6, x6, [x12], #16
    stp x6, x6, [x11], #16
    stp x6, x6, [x10], #16
    b .Ldeb_dump
.Ldeb_wr3:
    str w5, [x13, #0]
    str w5, [x13, #4]
    str w5, [x13, #8]
    add x13, x13, #12
    str w5, [x12, #0]
    str w5, [x12, #4]
    str w5, [x12, #8]
    add x12, x12, #12
    str w5, [x11, #0]
    str w5, [x11, #4]
    str w5, [x11, #8]
    add x11, x11, #12

.Ldeb_dump:
    tst x27, #16
    b.eq .Ldeb_next_col
    strb w0, [x28], #1
    strb w1, [x28], #1
    strb w2, [x28], #1

.Ldeb_next_col:
    add x17, x17, #1
    cmp x17, #304
    b.lo .Ldeb_col

    add x16, x16, #1
    cmp x16, #228
    b.lo .Ldeb_row

    ldp x19, x20, [sp, #0]
    ldp x21, x22, [sp, #16]
    ldp x23, x24, [sp, #32]
    ldp x25, x26, [sp, #48]
    ldp x27, x28, [sp, #64]
    ldp x29, x30, [sp, #80]
    add sp, sp, #96
    mov x0, #1                      /* Lean 4 Unit = lean_box(0) */
    ret

/* void el2_ic_iallu(void) */
el2_ic_iallu:
    dsb sy
    ic iallu
    dsb sy
    isb
    mov x0, #1
    ret

/* void el2_install_stage2(uint64_t vttbr, uint64_t vtcr) */
el2_install_stage2:
    msr vttbr_el2, x0
    msr vtcr_el2, x1
    dsb ish
    isb
    tlbi vmalls12e1is
    dsb ish
    isb
    mov x0, #1
    ret

/* void el2_tlbi_vmid(uint64_t vttbr) */
el2_tlbi_vmid:
    mrs x1, vttbr_el2
    msr vttbr_el2, x0
    isb
    tlbi vmalls12e1is
    dsb ish
    isb
    msr vttbr_el2, x1
    isb
    mov x0, #1
    ret

/* void el2_hyp_lock(void) — ARM64 ldaxr/stlxr spinlock guarding EL2 Lean heap & RC,
 * with per-core cache-line-padded contention telemetry (zero CNTPCT overhead when uncontended). */
el2_hyp_lock:
    adrp  x0, el2_hyp_spinlock
    add   x0, x0, :lo12:el2_hyp_spinlock
    mov   w2, #1
.Llock_fast:
    ldaxr w1, [x0]
    cbnz  w1, .Llock_cont_enter
    stlxr w3, w2, [x0]
    cbnz  w3, .Llock_fast
    mrs   x1, tpidr_el2
    and   x1, x1, #3
    adrp  x2, el2_hyp_lock_owner
    add   x2, x2, :lo12:el2_hyp_lock_owner
    str   x1, [x2]
    adrp  x4, g_hyp_lock_stats
    add   x4, x4, :lo12:g_hyp_lock_stats
    add   x4, x4, x1, lsl #6
    ldr   x5, [x4, #0]
    add   x5, x5, #1
    str   x5, [x4, #0]
    dmb   ish
    mov   x0, #1
    ret
.Llock_cont_enter:
    clrex
    mrs   x6, cntpct_el0
.Llock_cont_wfe:
    wfe
.Llock_cont_retry:
    ldaxr w1, [x0]
    cbnz  w1, .Llock_cont_wfe
    stlxr w3, w2, [x0]
    cbnz  w3, .Llock_cont_retry
    mrs   x7, cntpct_el0
    sub   x7, x7, x6
    mrs   x1, tpidr_el2
    and   x1, x1, #3
    adrp  x2, el2_hyp_lock_owner
    add   x2, x2, :lo12:el2_hyp_lock_owner
    str   x1, [x2]
    adrp  x4, g_hyp_lock_stats
    add   x4, x4, :lo12:g_hyp_lock_stats
    add   x4, x4, x1, lsl #6
    ldr   x5, [x4, #0]
    add   x5, x5, #1
    str   x5, [x4, #0]
    ldr   x5, [x4, #8]
    add   x5, x5, #1
    str   x5, [x4, #8]
    ldr   x5, [x4, #16]
    add   x5, x5, x7
    str   x5, [x4, #16]
    dmb   ish
    mov   x0, #1
    ret

/* uint64_t el2_vcpu_try_wake(uint64_t vcpu_pa)
 * Atomically transitions vcpu_ctx.state (+0x150) from stateBlocked (3) to stateReady (1).
 * Returns 1 if woken (3 -> 1), 0 otherwise. */
el2_vcpu_try_wake:
    add   x1, x0, #0x150
    mov   x4, #1
1:
    ldaxr x2, [x1]
    cmp   x2, #3
    b.ne  2f
    stlxr w3, x4, [x1]
    cbnz  w3, 1b
    dmb   ish
    mov   x0, #1
    ret
2:
    clrex
    mov   x0, #0
    ret

/* void el2_hyp_unlock(void) */
el2_hyp_unlock:
    adrp x1, el2_hyp_lock_owner
    add  x1, x1, :lo12:el2_hyp_lock_owner
    mov  x2, #-1
    str  x2, [x1]
    dmb  ish
    adrp x0, el2_hyp_spinlock
    add  x0, x0, :lo12:el2_hyp_spinlock
    stlr wzr, [x0]
    dsb  ish
    sev
    mov  x0, #1
    ret

/* void el2_wfi_wait(void) — race-free WFI (wakes with DAIF.I=1 & HCR_EL2.IMO=1, then drains/EOIs IRQ) */
el2_wfi_wait:
    dsb sy
    isb
    wfi
    msr daifclr, #2
    isb
    msr daifset, #2
    isb
    mov x0, #1
    ret

/* uint64_t el2_secondary_entry_pa(void) */
el2_secondary_entry_pa:
    adrp x0, el2_secondary_entry
    add  x0, x0, :lo12:el2_secondary_entry
    ret

/* void el2_enter_el1(uint64_t entry, uint64_t sp_el1, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) */
el2_enter_el1:
    mov x6, #3
    msr cnthctl_el2, x6
    msr cntvoff_el2, xzr
    msr cptr_el2, xzr

    /* Enable EL1 FP/SIMD (CPACR_EL1.FPEN bits [21:20] = 0b11) */
    mov x6, #(3 << 20)
    msr cpacr_el1, x6

    /* I=1, C=1, Stage-1 M=0 (cacheable WB-WA via HCR_EL2.DC=1) */
    ldr x6, =0x30d01804
    msr sctlr_el1, x6

    /* HCR_EL2: RW (31) | TSC (19, trap SMC) | DC (12, default cacheable) | IMO (4) | FMO (3) | SWIO (1) | VM (0) */
    ldr x6, =0x8008101B
    msr hcr_el2, x6

    msr sp_el1, x1
    msr elr_el2, x0

    mov x6, #0x3c5          /* EL1h, DAIF masked */
    msr spsr_el2, x6

    /* Pass runtime arguments to position-independent EL1 guest in x0..x3 */
    mov x19, x2
    mov x20, x3
    mov x21, x4
    mov x22, x5
    bl  el2_hyp_unlock_if_smp
    mov x0, x19
    mov x1, x20
    mov x2, x21
    mov x3, x22
    isb
    eret

/* uint64_t el2_call_el1(struct el2_el1_ret_ctx *ctx, uint64_t entry, uint64_t sp_el1,
 *                       uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) */
el2_call_el1:
    stp x19, x20, [x0, #0]
    stp x21, x22, [x0, #16]
    stp x23, x24, [x0, #32]
    stp x25, x26, [x0, #48]
    stp x27, x28, [x0, #64]
    stp x29, x30, [x0, #80]
    mov x7, sp
    str x7, [x0, #96]
    mov x7, #1
    str x7, [x0, #104]
    dsb sy

    mov x7, #3
    msr cnthctl_el2, x7
    msr cntvoff_el2, xzr
    msr cptr_el2, xzr

    mov x7, #(3 << 20)
    msr cpacr_el1, x7

    ldr x7, =0x30d01804
    msr sctlr_el1, x7

    ldr x7, =0x8008101B
    msr hcr_el2, x7

    msr sp_el1, x2
    msr elr_el2, x1

    mov x7, #0x3c5          /* EL1h, DAIF masked */
    msr spsr_el2, x7

    mov x19, x3
    mov x20, x4
    mov x21, x5
    mov x22, x6
    bl  el2_hyp_unlock_if_smp
    mov x0, x19
    mov x1, x20
    mov x2, x21
    mov x3, x22
    isb
    eret

/* uint64_t el2_call_vcpu(struct el2_el1_ret_ctx *ret_ctx, struct el2_vcpu_ctx *vcpu) */
el2_call_vcpu:
    stp x19, x20, [x0, #0]
    stp x21, x22, [x0, #16]
    stp x23, x24, [x0, #32]
    stp x25, x26, [x0, #48]
    stp x27, x28, [x0, #64]
    stp x29, x30, [x0, #80]
    mov x7, sp
    str x7, [x0, #96]
    mov x7, #1
    str x7, [x0, #104]
    dsb sy

    mov x19, x1
    bl  el2_hyp_unlock_if_smp

    mov x2, #3
    msr cnthctl_el2, x2
    msr cntvoff_el2, xzr

    ldr x2, [x19, #0x108]   /* sp_el1 */
    msr sp_el1, x2
    ldr x2, [x19, #0x110]   /* cptr_el2 */
    msr cptr_el2, x2
    ldr x2, [x19, #0x118]   /* vttbr_el2 */
    msr vttbr_el2, x2
    ldr x2, [x19, #0x128]   /* cpacr_el1 */
    msr cpacr_el1, x2
    ldr x2, [x19, #0x130]   /* sctlr_el1 */
    msr sctlr_el1, x2
    ldr x2, [x19, #0x138]   /* hcr_el2 */
    msr hcr_el2, x2
    ldr x2, [x19, #0x140]   /* sp_el0 */
    msr sp_el0, x2
    ldr x2, [x19, #0x148]   /* tpidr_el1 */
    msr tpidr_el1, x2
    ldr x2, [x19, #0x180]   /* vbar_el1 */
    msr vbar_el1, x2
    ldr x2, [x19, #0x188]   /* elr_el1 */
    msr elr_el1, x2
    ldr x2, [x19, #0x190]   /* spsr_el1 */
    msr spsr_el1, x2
    ldr x2, [x19, #0x1A8]   /* tpidr_el0 */
    msr tpidr_el0, x2
    ldr x2, [x19, #0x1B8]   /* ich_vmcr */
    cbz x2, 1f
    msr S3_4_C12_C11_7, x2  /* ICH_VMCR_EL2 */
    ldr x2, [x19, #0x1B0]   /* ich_lr0 */
    msr S3_4_C12_C12_0, x2  /* ICH_LR0_EL2 */
1:
    ldr x2, [x19, #0x0F8]   /* elr_el2 */
    msr elr_el2, x2
    ldr x2, [x19, #0x100]   /* spsr_el2 */
    msr spsr_el2, x2
    isb

    ldp x0,  x1,  [x19, #0x000]
    ldp x2,  x3,  [x19, #0x010]
    ldp x4,  x5,  [x19, #0x020]
    ldp x6,  x7,  [x19, #0x030]
    ldp x8,  x9,  [x19, #0x040]
    ldp x10, x11, [x19, #0x050]
    ldp x12, x13, [x19, #0x060]
    ldp x14, x15, [x19, #0x070]
    ldp x16, x17, [x19, #0x080]
    ldr x18,      [x19, #0x090]
    ldp x20, x21, [x19, #0x0A0]
    ldp x22, x23, [x19, #0x0B0]
    ldp x24, x25, [x19, #0x0C0]
    ldp x26, x27, [x19, #0x0D0]
    ldp x28, x29, [x19, #0x0E0]
    ldr x30,      [x19, #0x0F0]
    ldr x19,      [x19, #0x098]
    eret

/* void el2_return_from_el1(struct el2_el1_ret_ctx *ctx, uint64_t ret_val) */
el2_return_from_el1:
    str xzr, [x0, #104]
    dsb sy
    ldp x19, x20, [x0, #0]
    ldp x21, x22, [x0, #16]
    ldp x23, x24, [x0, #32]
    ldp x25, x26, [x0, #48]
    ldp x27, x28, [x0, #64]
    ldp x29, x30, [x0, #80]
    ldr x7, [x0, #96]
    mov sp, x7
    mov x0, x1
    ret

el2_psci_system_off:
    ldr x0, =0x84000008
    smc #0
1:
    wfe
    b 1b

/* uint64_t el2_psci_call(uint64_t fid, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t use_hvc) */
el2_psci_call:
    cbnz x4, 1f
    smc #0
    ret
1:
    hvc #0
    ret

/* Secondary CPUs (Cores 1..3) EL2 entry target passed to PSCI_CPU_ON_64.
 * PSCI_CPU_ON_64 delivers context_id (1, 2, or 3) in x0. */
el2_secondary_entry:
    msr  daifset, #0xf
    and  x0, x0, #3
    cbnz x0, .Lsec_cpu_ok
    mov  x0, #1
.Lsec_cpu_ok:
    msr  tpidr_el2, x0
    cmp  x0, #2
    b.eq .Lsec_cpu2
    cmp  x0, #3
    b.eq .Lsec_cpu3
    adrp x1, _el2_cpu1_stack_top
    add  x1, x1, :lo12:_el2_cpu1_stack_top
    b    .Lsec_sp_ready
.Lsec_cpu2:
    adrp x1, _el2_cpu2_stack_top
    add  x1, x1, :lo12:_el2_cpu2_stack_top
    b    .Lsec_sp_ready
.Lsec_cpu3:
    adrp x1, _el2_cpu3_stack_top
    add  x1, x1, :lo12:_el2_cpu3_stack_top
.Lsec_sp_ready:
    mov  x19, x0                    /* save cpuId across leaf asm setup */
    mov  x20, x1                    /* save _el2_cpuN_stack_top */
    adrp x1, el2_vectors
    add  x1, x1, :lo12:el2_vectors
    msr  vbar_el2, x1
    msr  cntvoff_el2, xzr
    isb
    /* Invalidate top 4 KiB of this core's EL2 stack in DSU L3 before enabling MMU/D-cache
       so warm PSCI_CPU_OFF -> PSCI_CPU_ON cycles never see stale cache lines. */
    sub  x2, x20, #4096
1:
    dc   civac, x2
    add  x2, x2, #64
    cmp  x2, x20
    b.lo 1b
    dsb  sy
    /* Enable EL2 MMU + caches BEFORE first stack store in el2_secondary_main prologue! */
    adrp x2, g_sec_mmu_l1_pa
    add  x2, x2, :lo12:g_sec_mmu_l1_pa
    ldr  x0, [x2]
    adrp x2, g_sec_tcr_el2
    add  x2, x2, :lo12:g_sec_tcr_el2
    ldr  x1, [x2]
    cbz  x0, 2f
    cbz  x1, 2f
    bl   el2_enable_mmu_caches
2:
    mov  sp, x20
    mov  x0, x19
    isb
    bl   el2_secondary_main
    b    park_core

/* uint64_t el2_smc4_raw(uint64_t fid, uint64_t arg1, uint64_t arg2, uint64_t arg3) */
el2_smc4_raw:
    mov x4, xzr
    mov x5, xzr
    mov x6, xzr
    mov x7, xzr
    smc #0
    ret

/* void el2_smc8_raw(uint64_t *regs8) — SMCCC 8-register SMC (x0..x7 in/out) */
el2_smc8_raw:
    stp x19, x30, [sp, #-16]!
    mov x19, x0
    ldp x0, x1, [x19, #0]
    ldp x2, x3, [x19, #16]
    ldp x4, x5, [x19, #32]
    ldp x6, x7, [x19, #48]
    smc #0
    stp x0, x1, [x19, #0]
    stp x2, x3, [x19, #16]
    stp x4, x5, [x19, #32]
    stp x6, x7, [x19, #48]
    ldp x19, x30, [sp], #16
    ret

/* Fault-tolerant MMIO read/write for live hardware exploration (returns 0xDEADFA17 on Sync/SError abort!)
 * uint32_t el2_probe_read32(uint64_t addr) */
el2_probe_read32:
    adrp x2, el2_probe_resume_pc
    add  x2, x2, :lo12:el2_probe_resume_pc
    adr  x3, 1f
    str  x3, [x2]
    dsb  sy
    msr  daifclr, #4            /* unmask SError (A bit) during guarded probe */
    isb
    ldr  w0, [x0]
    dsb  sy
    isb
    msr  daifset, #4
    isb
    str  xzr, [x2]
    ret
1:
    msr  daifset, #4
    isb
    adrp x2, el2_probe_resume_pc
    add  x2, x2, :lo12:el2_probe_resume_pc
    str  xzr, [x2]
    movz x0, #0xFA17
    movk x0, #0xDEAD, lsl #16
    movk x0, #0x0001, lsl #32   /* bit 32 = out-of-band SError/DataAbort fault tag */
    ret

/* uint32_t el2_probe_write32(uint64_t addr, uint32_t val) -> 0=OK, 1=FAULT */
el2_probe_write32:
    adrp x2, el2_probe_resume_pc
    add  x2, x2, :lo12:el2_probe_resume_pc
    adr  x3, 2f
    str  x3, [x2]
    dsb  sy
    msr  daifclr, #4
    isb
    str  w1, [x0]
    dsb  sy
    isb
    msr  daifset, #4
    isb
    str  xzr, [x2]
    mov  w0, #0
    ret
2:
    msr  daifset, #4
    isb
    adrp x2, el2_probe_resume_pc
    add  x2, x2, :lo12:el2_probe_resume_pc
    str  xzr, [x2]
    mov  w0, #1
    ret

.section .bss
.balign 16
_el2_cpu1_stack_bottom:
    .space 65536
_el2_cpu1_stack_top:
.balign 16
_el2_cpu2_stack_bottom:
    .space 65536
_el2_cpu2_stack_top:
.balign 16
_el2_cpu3_stack_bottom:
    .space 65536
_el2_cpu3_stack_top:
.balign 8
el2_probe_resume_pc:
    .quad 0
el2_active_guard_ptr:
    .quad 0
el2_in_panic:
    .quad 0
el2_lean_ready:
    .quad 0
.balign 64
el2_hyp_spinlock:
    .word 0
    .word 0
.balign 64
el2_hyp_lock_owner:
    .quad 0xFFFFFFFFFFFFFFFF
.balign 64
g_hyp_lock_stats:
    .space 256                  /* 4 cores x 64 B: +0x00 acq, +0x08 contend, +0x10 wait_ticks, +0x18 fast_hvc */
.balign 16
el2_panic_stack_bottom:
    .space 16384
el2_panic_stack_top:
.balign 16
el2_crash_frame:
    .space 640
.section .text.boot, "ax"

/* uint64_t el2_mark_lean_ready(void) */
el2_mark_lean_ready:
    adrp x0, el2_lean_ready
    add  x0, x0, :lo12:el2_lean_ready
    mov  x1, #1
    str  x1, [x0]
    dsb  sy
    mov  x0, #1
    ret

/* int el2_guard_enter(struct el2_guard_ctx *ctx) -> returns 0 on arm, 1 on trapped return! */
el2_guard_enter:
    stp x19, x20, [x0, #0]
    stp x21, x22, [x0, #16]
    stp x23, x24, [x0, #32]
    stp x25, x26, [x0, #48]
    stp x27, x28, [x0, #64]
    stp x29, x30, [x0, #80]
    mov x9, sp
    str x9, [x0, #96]
    mrs x9, daif
    str x9, [x0, #104]
    str xzr, [x0, #112]
    adrp x9, el2_active_guard_ptr
    add  x9, x9, :lo12:el2_active_guard_ptr
    str  x0, [x9]
    dsb  sy
    msr  daifclr, #4            /* unmask SError so async aborts trap inside guarded window */
    isb
    mov  x0, #0
    ret

/* void el2_guard_leave(struct el2_guard_ctx *ctx) */
el2_guard_leave:
    dsb  sy                     /* drain pending async bus aborts while guard is still armed */
    isb
    msr  daifset, #4
    isb
    adrp x9, el2_active_guard_ptr
    add  x9, x9, :lo12:el2_active_guard_ptr
    str  xzr, [x9]
    dsb  sy
    ldr  x9, [x0, #104]
    msr  daif, x9
    isb
    ret

/* uint64_t el2_guard_is_active(void) */
el2_guard_is_active:
    adrp x9, el2_active_guard_ptr
    add  x9, x9, :lo12:el2_active_guard_ptr
    ldr  x0, [x9]
    cmp  x0, #0
    cset x0, ne
    ret

/* void el2_debug_trigger_udf(void) -> deterministic EL2 Sync trap self-test */
el2_debug_trigger_udf:
    .inst 0x00000000
    ret

/* void el2_kexec_trampoline(uint64_t src_pa, uint64_t dst_pa, uint64_t img_len,
 *                           uint64_t fdt_pa, uint64_t clean_dst_len)
 * Position-independent, stack-free, literal-free EL2 kexec trampoline (copied to 0x87410000). */
el2_kexec_trampoline:
    msr  daifset, #0xf
    mov  x5, x1
    add  x6, x1, x4
    and  x5, x5, #~63
1:
    cmp  x5, x6
    b.hs 2f
    dc   civac, x5
    add  x5, x5, #64
    b    1b
2:
    dsb  sy
    mrs  x5, sctlr_el2
    bic  x5, x5, #1
    bic  x5, x5, #4
    bic  x5, x5, #(1 << 12)
    msr  sctlr_el2, x5
    dsb  sy
    isb
    tlbi alle2
    dsb  sy
    isb

    mov  x5, #(1 << 31)
    msr  hcr_el2, x5
    isb

    mov  x7, x1
    mov  x5, xzr
3:
    cmp  x5, x2
    b.hs 4f
    ldr  x6, [x0, x5]
    str  x6, [x1, x5]
    add  x5, x5, #8
    b    3b
4:
    dsb  sy
    ic   iallu
    dsb  sy
    isb

    mov  x0, x3
    mov  x1, xzr
    mov  x2, xzr
    mov  x3, xzr
    br   x7
el2_kexec_trampoline_end:

/* void el2_idle_wait(uint64_t ticks)
 * Sleeps in low-power CNTHCTL_EL2.EVNTEN event-stream WFE until CNTPCT_EL0 advances by ticks
 * (zero GICD/GICR MMIO so powered-off secondary core redistributors cannot stall the bus). */
el2_idle_wait:
    mrs  x6, cntpct_el0
    mrs  x3, cnthctl_el2
    bic  x4, x3, #(1 << 17)         /* EVNTIS=0: use CNTPCT_EL0[EVNTI] directly */
    bic  x4, x4, #(1 << 3)          /* EVNTDIR=0: 0->1 edge */
    bic  x4, x4, #(0xF << 4)        /* clear EVNTI[7:4] */
    orr  x4, x4, #(1 << 2)          /* EVNTEN=1 */
    orr  x4, x4, #(0xE << 4)        /* EVNTI=14 (~1.3ms period at 24.576MHz) */
    msr  cnthctl_el2, x4
    isb
3:
    mrs  x5, cntpct_el0
    sub  x5, x5, x6
    cmp  x5, x0
    b.hs 4f
    wfe
    b    3b
4:
    msr  cnthctl_el2, x3
    isb
    ret

/* uint64_t el2_read_isar2(void) — reads ID_AA64ISAR2_EL1 (S3_0_C0_C6_2) */
el2_read_isar2:
    .inst 0xd5380640        /* mrs x0, id_aa64isar2_el1 */
    ret

/* uint64_t el2_read_mpidr_el1(void) */
el2_read_mpidr_el1:
    mrs  x0, mpidr_el1
    ret

/* uint64_t el2_read_icc_sre_el2(void) */
el2_read_icc_sre_el2:
    .inst 0xd53cc9a0        /* mrs x0, icc_sre_el2 */
    ret

/* uint64_t el2_enable_icc_sre_el2(void) — sets SRE=1 (bit 0) and reads back */
el2_enable_icc_sre_el2:
    .inst 0xd53cc9a0        /* mrs x0, icc_sre_el2 */
    orr  x0, x0, #1
    .inst 0xd51cc9a0        /* msr icc_sre_el2, x0 */
    isb
    .inst 0xd53cc9a0        /* mrs x0, icc_sre_el2 */
    ret

/* uint64_t el2_read_icc_pmr_el1(void) */
el2_read_icc_pmr_el1:
    .inst 0xd5384600        /* mrs x0, icc_pmr_el1 */
    ret

/* void el2_write_icc_pmr_el1(uint64_t v) */
el2_write_icc_pmr_el1:
    .inst 0xd5184600        /* msr icc_pmr_el1, x0 */
    isb
    mov x0, #1
    ret

/* uint64_t el2_read_icc_igrpen1_el1(void) */
el2_read_icc_igrpen1_el1:
    .inst 0xd538cce0        /* mrs x0, icc_igrpen1_el1 */
    ret

/* void el2_write_icc_igrpen1_el1(uint64_t v) */
el2_write_icc_igrpen1_el1:
    .inst 0xd518cce0        /* msr icc_igrpen1_el1, x0 */
    isb
    mov x0, #1
    ret

/* uint64_t el2_read_icc_hppir1_el1(void) */
el2_read_icc_hppir1_el1:
    .inst 0xd538cc40        /* mrs x0, icc_hppir1_el1 */
    ret

/* uint64_t el2_read_cnthp_ctl(void) */
el2_read_cnthp_ctl:
    .inst 0xd53ce220        /* mrs x0, cnthp_ctl_el2 */
    ret

/* void el2_write_cnthp_ctl(uint64_t v) */
el2_write_cnthp_ctl:
    .inst 0xd51ce220        /* msr cnthp_ctl_el2, x0 */
    isb
    mov x0, #1
    ret

/* void el2_write_cnthp_cval(uint64_t v) */
el2_write_cnthp_cval:
    .inst 0xd51ce240        /* msr cnthp_cval_el2, x0 */
    isb
    mov x0, #1
    ret

/* void el2_wfi_once(void) — single WFI with barrier (caller must arm wake timer + HCR_EL2.IMO=1!) */
el2_wfi_once:
    dsb  sy
    isb
    .inst 0xd503207f        /* wfi */
    isb
    mov  x0, #1
    ret

/* void el2_fatal_halt(void) — mask all DAIF interrupts and halt unconditionally */
el2_fatal_halt:
    msr  daifset, #0xf
    dsb  sy
    isb
1:
    .inst 0xd503207f        /* wfi */
    b    1b

/* void el2_wfit_once(uint64_t vct_deadline) — WFIT with unconditional CNTVCT timeout backstop (FEAT_WFxT) */
el2_wfit_once:
    dsb  sy
    isb
    .inst 0xd5031020        /* wfit x0 */
    isb
    mov  x0, #1
    ret

/* uint64_t el2_read_hcr_el2(void) */
el2_read_hcr_el2:
    mrs  x0, hcr_el2
    ret

/* void el2_write_hcr_el2(uint64_t v) */
el2_write_hcr_el2:
    msr  hcr_el2, x0
    isb
    mov  x0, #1
    ret

/* uint64_t el2_read_daif(void) */
el2_read_daif:
    mrs  x0, daif
    ret

/* void el2_write_daif(uint64_t v) */
el2_write_daif:
    msr  daif, x0
    isb
    mov  x0, #1
    ret

/* void el2_irq_mask(void) — mask DAIF.I without touching D/A/F */
el2_irq_mask:
    msr  daifset, #2
    isb
    mov  x0, #1
    ret

/* void el2_irq_unmask(void) — unmask DAIF.I without touching D/A/F */
el2_irq_unmask:
    msr  daifclr, #2
    isb
    mov  x0, #1
    ret

/* uint64_t el2_read_cntvct(void) */
el2_read_cntvct:
    isb
    mrs  x0, cntvct_el0
    ret

/* void el2_spin_wait(uint64_t ticks) — baseline busy-spin wait (idleMode=0) */
el2_spin_wait:
    cbz  x0, 2f
    mrs  x1, cntpct_el0
    movz x3, #0xFFFF
    movk x3, #0x0FFF, lsl #16   /* safety cap so spin can never hang */
1:
    mrs  x2, cntpct_el0
    sub  x2, x2, x1
    cmp  x2, x0
    b.hs 2f
    subs x3, x3, #1
    b.ne 1b
2:
    ret

/* void el2_wfet_wait(uint64_t ticks)
 * ARMv9.2 FEAT_WFxT low-power timed wait when ID_AA64ISAR2_EL1.WFxT[3:0] >= 2;
 * falls back cleanly to el2_idle_wait (CNTHCTL_EL2.EVNTEN + WFE) if absent.
 * Uses CNTVCT_EL0 because WFET architecturally compares against CNTVCT_EL0. */
el2_wfet_wait:
    cbz  x0, 2f
    .inst 0xd5380641        /* mrs x1, id_aa64isar2_el1 */
    and  x1, x1, #0xf
    cmp  x1, #2
    b.lo el2_idle_wait
    isb
    mrs  x2, cntvct_el0
    add  x3, x2, x0
    cmp  x3, x2
    b.lo el2_spin_wait      /* guard against 64-bit deadline wrap */
    movz x4, #0xFFFF
    movk x4, #0x00FF, lsl #16   /* safety cap against runaway SEV spam */
1:
    isb
    mrs  x1, cntvct_el0
    sub  x5, x1, x2
    cmp  x5, x0
    b.hs 2f
    .inst 0xd5031003        /* wfet x3 */
    subs x4, x4, #1
    b.ne 1b
2:
    ret

/* ============================================================================
 * EL2 Exception Vector Table (2 KiB aligned)
 * ============================================================================ */
.section .text.vectors, "ax"
.balign 0x800
el2_vectors:
    .balign 0x80
    b el2_curr_sync
    .balign 0x80
    b el2_curr_irq_entry
    .balign 0x80
    b el2_unexpected_fiq
    .balign 0x80
    b el2_curr_serror

    .balign 0x80
    b el2_curr_sync
    .balign 0x80
    b el2_curr_irq_entry
    .balign 0x80
    b el2_unexpected_fiq
    .balign 0x80
    b el2_curr_serror

    .balign 0x80
    b el2_lower_sync_entry
    .balign 0x80
    b el2_lower_irq_entry
    .balign 0x80
    b el2_unexpected
    .balign 0x80
    b el2_unexpected

    .balign 0x80
    b el2_curr_sync
    .balign 0x80
    b el2_unexpected_irq
    .balign 0x80
    b el2_unexpected_fiq
    .balign 0x80
    b el2_curr_serror

el2_curr_sync:
    mov x11, #1
    b el2_curr_fault_common

el2_curr_serror:
    mov x11, #2

el2_curr_fault_common:
    /* Preserve el2_probe_resume_pc fast-path for intentional probe read/write! */
    adrp x9, el2_probe_resume_pc
    add  x9, x9, :lo12:el2_probe_resume_pc
    ldr  x10, [x9]
    cbz  x10, 1f
    str  xzr, [x9]
    msr  elr_el2, x10
    isb
    eret
1:
    /* Recoverable debug Crash Guard: unwind cleanly back to el2_guard_enter() caller! */
    adrp x9, el2_active_guard_ptr
    add  x9, x9, :lo12:el2_active_guard_ptr
    ldr  x10, [x9]
    cbz  x10, el2_unexpected_vec
    str  xzr, [x9]
    dsb  sy

    mov  x12, #1
    str  x12, [x10, #112]           /* trapped = 1 */
    str  x11, [x10, #120]           /* vec_kind (1=SYNC, 2=SERROR) */
    mrs  x12, esr_el2
    str  x12, [x10, #128]
    mrs  x12, elr_el2
    str  x12, [x10, #136]
    mrs  x12, far_el2
    str  x12, [x10, #144]
    mrs  x13, spsr_el2
    str  x13, [x10, #152]
    str  x30, [x10, #160]
    mov  x12, sp
    str  x12, [x10, #168]

    ldr  x12, [x10, #104]           /* saved DAIF */
    and  x12, x12, #0x3c0
    bic  x13, x13, #0x3c0
    orr  x13, x13, x12
    msr  spsr_el2, x13
    ldr  x12, [x10, #88]            /* saved x30 */
    msr  elr_el2, x12

    ldr  x12, [x10, #96]            /* saved sp */
    tst  x13, #1
    b.eq 2f
    mov  sp, x12
    b    3f
2:
    msr  sp_el0, x12
3:
    ldp  x19, x20, [x10, #0]
    ldp  x21, x22, [x10, #16]
    ldp  x23, x24, [x10, #32]
    ldp  x25, x26, [x10, #48]
    ldp  x27, x28, [x10, #64]
    ldp  x29, x30, [x10, #80]
    mov  x0, #1
    isb
    eret

el2_unexpected_irq:
    mov x11, #5
    b el2_unexpected_vec

el2_unexpected_fiq:
    mov x11, #6
    b el2_unexpected_vec

el2_unexpected:
    mov x11, #0
el2_unexpected_vec:
    msr  daifset, #0xf
    isb
    mrs  x9, tpidr_el2
    cbz  x9, 0f
    /* Secondary core (CPU 1..3) EL2 fault: never touch Core 0 panic state or reboot to fastboot;
       switch to matching CPU1..3 stack and let el2_panic_ext clear g_cpu_online[cpu],
       unlock el2_hyp_lock if owned, and call PSCI_CPU_OFF. */
    mov  x4, sp
    mov  x3, x30
    mov  x5, x11
    mrs  x0, esr_el2
    mrs  x1, elr_el2
    mrs  x2, far_el2
    and  x9, x9, #3
    cmp  x9, #2
    b.eq .Lsec_fault_cpu2
    cmp  x9, #3
    b.eq .Lsec_fault_cpu3
    adrp x9, _el2_cpu1_stack_top
    add  x9, x9, :lo12:_el2_cpu1_stack_top
    b    .Lsec_fault_sp
.Lsec_fault_cpu2:
    adrp x9, _el2_cpu2_stack_top
    add  x9, x9, :lo12:_el2_cpu2_stack_top
    b    .Lsec_fault_sp
.Lsec_fault_cpu3:
    adrp x9, _el2_cpu3_stack_top
    add  x9, x9, :lo12:_el2_cpu3_stack_top
.Lsec_fault_sp:
    mov  sp, x9
    bl   el2_panic_ext
    b    park_core
0:
    adrp x9, el2_in_panic
    add  x9, x9, :lo12:el2_in_panic
    ldr  x10, [x9]
    add  x10, x10, #1
    str  x10, [x9]
    dsb  sy
    cmp  x10, #1
    b.ne el2_emergency_fastboot

    adrp x9, el2_crash_frame
    add  x9, x9, :lo12:el2_crash_frame
    stp  x0,  x1,  [x9, #0x000]
    stp  x2,  x3,  [x9, #0x010]
    stp  x4,  x5,  [x9, #0x020]
    stp  x6,  x7,  [x9, #0x030]
    stp  x8,  x9,  [x9, #0x040]
    stp  x10, x11, [x9, #0x050]
    stp  x12, x13, [x9, #0x060]
    stp  x14, x15, [x9, #0x070]
    stp  x16, x17, [x9, #0x080]
    stp  x18, x19, [x9, #0x090]
    stp  x20, x21, [x9, #0x0A0]
    stp  x22, x23, [x9, #0x0B0]
    stp  x24, x25, [x9, #0x0C0]
    stp  x26, x27, [x9, #0x0D0]
    stp  x28, x29, [x9, #0x0E0]
    str  x30,      [x9, #0x0F0]
    mov  x10, sp
    str  x10,      [x9, #0x0F8]

    mrs  x12, esr_el2
    str  x12, [x9, #0x100]
    mrs  x12, elr_el2
    str  x12, [x9, #0x108]
    mrs  x12, far_el2
    str  x12, [x9, #0x110]
    mrs  x12, spsr_el2
    str  x12, [x9, #0x118]
    mrs  x12, hpfar_el2
    str  x12, [x9, #0x120]
    mrs  x12, sctlr_el2
    str  x12, [x9, #0x128]
    mrs  x12, tcr_el2
    str  x12, [x9, #0x130]
    mrs  x12, hcr_el2
    str  x12, [x9, #0x138]
    mrs  x12, vttbr_el2
    str  x12, [x9, #0x140]
    mrs  x12, mpidr_el1
    str  x12, [x9, #0x148]
    mrs  x12, cntpct_el0
    str  x12, [x9, #0x150]
    str  x11, [x9, #0x158]

    adrp x12, _image_start
    add  x12, x12, :lo12:_image_start
    str  x12, [x9, #0x160]

    movz x15, #0x8000, lsl #16
    cmp  x12, x15
    b.lo 1f
    mov  x13, x15
    movz x14, #0xE800, lsl #16
    b    2f
1:
    movz x13, #0x4000, lsl #16
    movz x14, #0x6000, lsl #16
2:
    /* Capture up to 16 stack qwords [sp + 0..120] within RAM bounds */
    mov  x15, xzr
    tst  x10, #7
    b.ne 4f
    sub  x16, x14, #8
3:
    cmp  x15, #16
    b.hs 4f
    cmp  x10, x13
    b.lo 4f
    cmp  x10, x16
    b.hi 4f
    ldr  x17, [x10], #8
    add  x18, x9, #0x178
    str  x17, [x18, x15, lsl #3]
    add  x15, x15, #1
    b    3b
4:
    str  x15, [x9, #0x168]

    /* Capture up to 16 x29 frame-pointer backtrace return addresses within RAM bounds */
    mov  x15, xzr
    mov  x10, x29
    sub  x16, x14, #16
5:
    cmp  x15, #16
    b.hs 6f
    tst  x10, #7
    b.ne 6f
    cmp  x10, x13
    b.lo 6f
    cmp  x10, x16
    b.hi 6f
    ldp  x17, x18, [x10]
    cbz  x18, 6f
    add  x12, x9, #0x1F8
    str  x18, [x12, x15, lsl #3]
    add  x15, x15, #1
    cmp  x17, x10
    b.ls 6f
    mov  x10, x17
    b    5b
6:
    str  x15, [x9, #0x170]

    /* Switch to dedicated 16 KiB panic stack */
    adrp x10, el2_panic_stack_top
    add  x10, x10, :lo12:el2_panic_stack_top
    mov  sp, x10
    mov  x29, xzr

    /* Disarm Core 0 WDT, snapshot SMP/lock owner state, and clear g_smp_enabled
       so CrashDump OLED/USB recovery never deadlocks on el2_hyp_lock. */
    mov  x19, x9
    bl   el2_panic_quiesce_core0
    mov  x9, x19

    adrp x10, el2_lean_ready
    add  x10, x10, :lo12:el2_lean_ready
    ldr  x10, [x10]
    cbz  x10, 7f

    mov  x0, x9
    bl   silo_el2_panic_handler
    b    el2_emergency_fastboot
7:
    ldr  x0, [x9, #0x100]
    ldr  x1, [x9, #0x108]
    ldr  x2, [x9, #0x110]
    ldr  x3, [x9, #0x0F0]
    ldr  x4, [x9, #0x0F8]
    ldr  x5, [x9, #0x158]
    bl   el2_panic_ext

el2_emergency_fastboot:
    adrp x10, _image_start
    add  x10, x10, :lo12:_image_start
    movz x11, #0x8000, lsl #16
    cmp  x10, x11
    b.lo el2_psci_system_off

    movz x0, #0x0504
    movk x0, #0x8200, lsl #16
    movz x1, #0x0810
    movk x1, #0x1546, lsl #16
    mov  x2, #1
    mov  x3, #0xFC
    smc  #0

    movz x0, #0x0009
    movk x0, #0x8400, lsl #16
    mov  x1, xzr
    mov  x2, xzr
    mov  x3, xzr
    smc  #0

    movz x0, #0x0012
    movk x0, #0xC400, lsl #16
    mov  x1, xzr
    mov  x2, xzr
    mov  x3, xzr
    smc  #0
    b    park_core

el2_curr_irq_entry:
    sub sp, sp, #192
    stp x0,  x1,  [sp, #0]
    stp x2,  x3,  [sp, #16]
    stp x4,  x5,  [sp, #32]
    stp x6,  x7,  [sp, #48]
    stp x8,  x9,  [sp, #64]
    stp x10, x11, [sp, #80]
    stp x12, x13, [sp, #96]
    stp x14, x15, [sp, #112]
    stp x16, x17, [sp, #128]
    str x18,      [sp, #144]
    stp x29, x30, [sp, #152]
    mrs x0, elr_el2
    mrs x1, spsr_el2
    stp x0, x1,   [sp, #168]

    bl el2_handle_curr_irq
    cbnz x0, .Lcurr_irq_wdt_panic

    ldp x0, x1,   [sp, #168]
    msr elr_el2, x0
    msr spsr_el2, x1
    ldp x0,  x1,  [sp, #0]
    ldp x2,  x3,  [sp, #16]
    ldp x4,  x5,  [sp, #32]
    ldp x6,  x7,  [sp, #48]
    ldp x8,  x9,  [sp, #64]
    ldp x10, x11, [sp, #80]
    ldp x12, x13, [sp, #96]
    ldp x14, x15, [sp, #112]
    ldp x16, x17, [sp, #128]
    ldr x18,      [sp, #144]
    ldp x29, x30, [sp, #152]
    add sp, sp, #192
    eret

.Lcurr_irq_wdt_panic:
    ldp x0, x1,   [sp, #168]
    msr elr_el2, x0
    msr spsr_el2, x1
    ldp x0,  x1,  [sp, #0]
    ldp x2,  x3,  [sp, #16]
    ldp x4,  x5,  [sp, #32]
    ldp x6,  x7,  [sp, #48]
    ldp x8,  x9,  [sp, #64]
    ldp x10, x11, [sp, #80]
    ldp x12, x13, [sp, #96]
    ldp x14, x15, [sp, #112]
    ldp x16, x17, [sp, #128]
    ldr x18,      [sp, #144]
    ldp x29, x30, [sp, #152]
    add sp, sp, #192
    mov x11, #7
    b el2_unexpected_vec

el2_lower_sync_entry:
    sub sp, sp, #288
    stp x0,  x1,  [sp, #0]
    stp x2,  x3,  [sp, #16]
    stp x4,  x5,  [sp, #32]
    stp x6,  x7,  [sp, #48]
    stp x8,  x9,  [sp, #64]
    stp x10, x11, [sp, #80]
    stp x12, x13, [sp, #96]
    stp x14, x15, [sp, #112]
    stp x16, x17, [sp, #128]
    stp x18, x19, [sp, #144]
    stp x20, x21, [sp, #160]
    stp x22, x23, [sp, #176]
    stp x24, x25, [sp, #192]
    stp x26, x27, [sp, #208]
    stp x28, x29, [sp, #224]
    str x30,      [sp, #240]

    mrs x0, elr_el2
    mrs x1, spsr_el2
    stp x0, x1, [sp, #248]
    mrs x2, sp_el1
    str x2,     [sp, #264]

    mov x0, sp
    bl el2_handle_lower_sync

    ldr x2,     [sp, #264]
    msr sp_el1, x2
    ldp x0, x1, [sp, #248]
    msr elr_el2, x0
    msr spsr_el2, x1

    ldp x0,  x1,  [sp, #0]
    ldp x2,  x3,  [sp, #16]
    ldp x4,  x5,  [sp, #32]
    ldp x6,  x7,  [sp, #48]
    ldp x8,  x9,  [sp, #64]
    ldp x10, x11, [sp, #80]
    ldp x12, x13, [sp, #96]
    ldp x14, x15, [sp, #112]
    ldp x16, x17, [sp, #128]
    ldp x18, x19, [sp, #144]
    ldp x20, x21, [sp, #160]
    ldp x22, x23, [sp, #176]
    ldp x24, x25, [sp, #192]
    ldp x26, x27, [sp, #208]
    ldp x28, x29, [sp, #224]
    ldr x30,      [sp, #240]
    add sp, sp, #288
    eret

el2_lower_irq_entry:
    sub sp, sp, #288
    stp x0,  x1,  [sp, #0]
    stp x2,  x3,  [sp, #16]
    stp x4,  x5,  [sp, #32]
    stp x6,  x7,  [sp, #48]
    stp x8,  x9,  [sp, #64]
    stp x10, x11, [sp, #80]
    stp x12, x13, [sp, #96]
    stp x14, x15, [sp, #112]
    stp x16, x17, [sp, #128]
    stp x18, x19, [sp, #144]
    stp x20, x21, [sp, #160]
    stp x22, x23, [sp, #176]
    stp x24, x25, [sp, #192]
    stp x26, x27, [sp, #208]
    stp x28, x29, [sp, #224]
    str x30,      [sp, #240]

    mrs x0, elr_el2
    mrs x1, spsr_el2
    stp x0, x1, [sp, #248]
    mrs x2, sp_el1
    str x2,     [sp, #264]

    mov x0, sp
    bl el2_handle_lower_irq

    ldr x2,     [sp, #264]
    msr sp_el1, x2
    ldp x0, x1, [sp, #248]
    msr elr_el2, x0
    msr spsr_el2, x1

    ldp x0,  x1,  [sp, #0]
    ldp x2,  x3,  [sp, #16]
    ldp x4,  x5,  [sp, #32]
    ldp x6,  x7,  [sp, #48]
    ldp x8,  x9,  [sp, #64]
    ldp x10, x11, [sp, #80]
    ldp x12, x13, [sp, #96]
    ldp x14, x15, [sp, #112]
    ldp x16, x17, [sp, #128]
    ldp x18, x19, [sp, #144]
    ldp x20, x21, [sp, #160]
    ldp x22, x23, [sp, #176]
    ldp x24, x25, [sp, #192]
    ldp x26, x27, [sp, #208]
    ldp x28, x29, [sp, #224]
    ldr x30,      [sp, #240]
    add sp, sp, #288
    eret

.section .text.el2_embed_el1, "ax"
.globl el2_hal_embed_el1_start
el2_hal_embed_el1_start:
    adrp x0, silo_embedded_el1_start
    add  x0, x0, :lo12:silo_embedded_el1_start
    ret

.globl el2_hal_embed_el1_end
el2_hal_embed_el1_end:
    adrp x0, silo_embedded_el1_end
    add  x0, x0, :lo12:silo_embedded_el1_end
    ret

.section .text.el2_embed_winnow, "ax"
.globl el2_hal_embed_winnow_start
el2_hal_embed_winnow_start:
    adrp x0, silo_embedded_winnow_start
    add  x0, x0, :lo12:silo_embedded_winnow_start
    ret

.globl el2_hal_embed_winnow_end
el2_hal_embed_winnow_end:
    adrp x0, silo_embedded_winnow_end
    add  x0, x0, :lo12:silo_embedded_winnow_end
    ret

.globl el2_hal_embed_mailvault_start
el2_hal_embed_mailvault_start:
    adrp x0, silo_embedded_mailvault_start
    add  x0, x0, :lo12:silo_embedded_mailvault_start
    ret

.globl el2_hal_embed_mailvault_end
el2_hal_embed_mailvault_end:
    adrp x0, silo_embedded_mailvault_end
    add  x0, x0, :lo12:silo_embedded_mailvault_end
    ret

.section .text.el2_embed_net_tls, "ax"
.globl el2_hal_embed_net_tls_start
el2_hal_embed_net_tls_start:
    adrp x0, silo_embedded_net_tls_start
    add  x0, x0, :lo12:silo_embedded_net_tls_start
    ret

.globl el2_hal_embed_net_tls_end
el2_hal_embed_net_tls_end:
    adrp x0, silo_embedded_net_tls_end
    add  x0, x0, :lo12:silo_embedded_net_tls_end
    ret

.section .text.el2_embed_voice, "ax"
.globl el2_hal_embed_voice_start
el2_hal_embed_voice_start:
    adrp x0, silo_embedded_voice_start
    add  x0, x0, :lo12:silo_embedded_voice_start
    ret

.globl el2_hal_embed_voice_end
el2_hal_embed_voice_end:
    adrp x0, silo_embedded_voice_end
    add  x0, x0, :lo12:silo_embedded_voice_end
    ret

.section .text.el2_embed_wifi, "ax"
.globl el2_hal_embed_wifi_start
el2_hal_embed_wifi_start:
    adrp x0, silo_embedded_wifi_start
    add  x0, x0, :lo12:silo_embedded_wifi_start
    ret

.globl el2_hal_embed_wifi_end
el2_hal_embed_wifi_end:
    adrp x0, silo_embedded_wifi_end
    add  x0, x0, :lo12:silo_embedded_wifi_end
    ret

.section .text.el2_embed_modem, "ax"
.globl el2_hal_embed_modem_start
el2_hal_embed_modem_start:
    adrp x0, silo_embedded_modem_start
    add  x0, x0, :lo12:silo_embedded_modem_start
    ret

.globl el2_hal_embed_modem_end
el2_hal_embed_modem_end:
    adrp x0, silo_embedded_modem_end
    add  x0, x0, :lo12:silo_embedded_modem_end
    ret

.section .text.el2_embed_media, "ax"
.globl el2_hal_embed_media_start
el2_hal_embed_media_start:
    adrp x0, silo_embedded_media_start
    add  x0, x0, :lo12:silo_embedded_media_start
    ret

.globl el2_hal_embed_media_end
el2_hal_embed_media_end:
    adrp x0, silo_embedded_media_end
    add  x0, x0, :lo12:silo_embedded_media_end
    ret

.section .text.el2_embed_phone, "ax"
.globl el2_hal_embed_phone_start
el2_hal_embed_phone_start:
    adrp x0, silo_embedded_phone_start
    add  x0, x0, :lo12:silo_embedded_phone_start
    ret

.globl el2_hal_embed_phone_end
el2_hal_embed_phone_end:
    adrp x0, silo_embedded_phone_end
    add  x0, x0, :lo12:silo_embedded_phone_end
    ret

.section .text.el2_embed_beeper, "ax"
.globl el2_hal_embed_beeper_start
el2_hal_embed_beeper_start:
    adrp x0, silo_embedded_beeper_start
    add  x0, x0, :lo12:silo_embedded_beeper_start
    ret

.globl el2_hal_embed_beeper_end
el2_hal_embed_beeper_end:
    adrp x0, silo_embedded_beeper_end
    add  x0, x0, :lo12:silo_embedded_beeper_end
    ret

.section .text.el2_embed_vault, "ax"
.globl el2_hal_embed_vault_start
el2_hal_embed_vault_start:
    adrp x0, silo_embedded_vault_start
    add  x0, x0, :lo12:silo_embedded_vault_start
    ret

.globl el2_hal_embed_vault_end
el2_hal_embed_vault_end:
    adrp x0, silo_embedded_vault_end
    add  x0, x0, :lo12:silo_embedded_vault_end
    ret

.section .text.el2_embed_settings, "ax"
.globl el2_hal_embed_settings_start
el2_hal_embed_settings_start:
    adrp x0, silo_embedded_settings_start
    add  x0, x0, :lo12:silo_embedded_settings_start
    ret

.globl el2_hal_embed_settings_end
el2_hal_embed_settings_end:
    adrp x0, silo_embedded_settings_end
    add  x0, x0, :lo12:silo_embedded_settings_end
    ret

.section .rodata.embed_el1, "a"
.balign 64
.globl silo_embedded_el1_start
.globl silo_embedded_el1_end
silo_embedded_el1_start:
#ifdef SILO_EMBED_EL1_IMG
    .incbin SILO_EMBED_EL1_IMG
#endif
silo_embedded_el1_end:

.section .rodata.embed_winnow, "a"
.balign 64
.globl silo_embedded_winnow_start
.globl silo_embedded_winnow_end
silo_embedded_winnow_start:
#ifdef SILO_EMBED_WINNOW_IMG
    .incbin SILO_EMBED_WINNOW_IMG
#endif
silo_embedded_winnow_end:

.section .rodata.embed_net_tls, "a"
.balign 64
.globl silo_embedded_net_tls_start
.globl silo_embedded_net_tls_end
silo_embedded_net_tls_start:
#ifdef SILO_EMBED_NET_TLS_IMG
    .incbin SILO_EMBED_NET_TLS_IMG
#endif
silo_embedded_net_tls_end:

.section .rodata.embed_voice, "a"
.balign 64
.globl silo_embedded_voice_start
.globl silo_embedded_voice_end
silo_embedded_voice_start:
#ifdef SILO_EMBED_VOICE_IMG
    .incbin SILO_EMBED_VOICE_IMG
#endif
silo_embedded_voice_end:

.section .rodata.embed_wifi, "a"
.balign 64
.globl silo_embedded_wifi_start
.globl silo_embedded_wifi_end
silo_embedded_wifi_start:
#ifdef SILO_EMBED_WIFI_IMG
    .incbin SILO_EMBED_WIFI_IMG
#endif
silo_embedded_wifi_end:

.section .rodata.embed_modem, "a"
.balign 64
.globl silo_embedded_modem_start
.globl silo_embedded_modem_end
silo_embedded_modem_start:
#ifdef SILO_EMBED_MODEM_IMG
    .incbin SILO_EMBED_MODEM_IMG
#endif
silo_embedded_modem_end:

.section .rodata.embed_media, "a"
.balign 64
.globl silo_embedded_media_start
.globl silo_embedded_media_end
silo_embedded_media_start:
#ifdef SILO_EMBED_MEDIA_IMG
    .incbin SILO_EMBED_MEDIA_IMG
#endif
silo_embedded_media_end:

.section .rodata.embed_phone, "a"
.balign 64
.globl silo_embedded_phone_start
.globl silo_embedded_phone_end
silo_embedded_phone_start:
#ifdef SILO_EMBED_PHONE_IMG
    .incbin SILO_EMBED_PHONE_IMG
#endif
silo_embedded_phone_end:

.section .rodata.embed_beeper, "a"
.balign 64
.globl silo_embedded_beeper_start
.globl silo_embedded_beeper_end
silo_embedded_beeper_start:
#ifdef SILO_EMBED_BEEPER_IMG
    .incbin SILO_EMBED_BEEPER_IMG
#endif
silo_embedded_beeper_end:

.section .rodata.embed_vault, "a"
.balign 64
.globl silo_embedded_vault_start
.globl silo_embedded_vault_end
silo_embedded_vault_start:
#ifdef SILO_EMBED_VAULT_IMG
    .incbin SILO_EMBED_VAULT_IMG
#endif
silo_embedded_vault_end:

.section .rodata.embed_settings, "a"
.balign 64
.globl silo_embedded_settings_start
.globl silo_embedded_settings_end
silo_embedded_settings_start:
#ifdef SILO_EMBED_SETTINGS_IMG
    .incbin SILO_EMBED_SETTINGS_IMG
#endif
silo_embedded_settings_end:

.section .rodata.embed_mailvault, "a"
.balign 64
.globl silo_embedded_mailvault_start
.globl silo_embedded_mailvault_end
silo_embedded_mailvault_start:
#ifdef SILO_EMBED_MAILVAULT_IMG
    .incbin SILO_EMBED_MAILVAULT_IMG
#endif
silo_embedded_mailvault_end:
