.section .text.entry, "ax"
.global _el1_start
.global guest_hvc4
.global guest_hvc_yield_neon
.global guest_dcache_civac
.global guest_read_cntpct
.global media_neon_debayer_16px_quads
.extern media_guest_boot

/* Freestanding Zero-C PIE EL1 MediaGuest Entry Point (NEON/FP Enabled!)
 *   x0 = silo_secret_addr
 *   x1 = shared_region_base
 *   x2 = guest_base
 *   x3 = guest_limit
 */
_el1_start:
    mov x20, x0
    mov x21, x1
    mov x22, x2
    mov x23, x3

    /* Defensively enable EL1 FP/SIMD (CPACR_EL1.FPEN bits [21:20] = 0b11) */
    mrs x0, cpacr_el1
    orr x0, x0, #(3 << 20)
    msr cpacr_el1, x0
    isb

    adr x19, _el1_start

    /* Apply R_AARCH64_RELATIVE (type 1027) relocations in .rela.dyn */
    adrp x1, _el1_rela_start
    add  x1, x1, :lo12:_el1_rela_start
    adrp x2, _el1_rela_end
    add  x2, x2, :lo12:_el1_rela_end
1:
    cmp x1, x2
    b.hs 2f
    ldp x3, x4, [x1]
    ldr x5, [x1, #16]
    and x4, x4, #0xffffffff
    cmp x4, #1027
    b.ne 3f
    add x6, x19, x5
    str x6, [x19, x3]
3:
    add x1, x1, #24
    b 1b
2:
    /* Zero 8-byte aligned .bss */
    adrp x1, _el1_bss_start
    add  x1, x1, :lo12:_el1_bss_start
    adrp x2, _el1_bss_end
    add  x2, x2, :lo12:_el1_bss_end
4:
    cmp x1, x2
    b.hs 5f
    str xzr, [x1], #8
    b 4b
5:
    mov x0, x20
    mov x1, x21
    mov x2, x22
    mov x3, x23
    bl media_guest_boot

6:
    wfe
    b 6b

guest_hvc4:
    hvc #0
    ret

/* Spill callee-saved NEON v8..v15 on MediaGuest's stack across HVC_YIELD */
guest_hvc_yield_neon:
    sub sp, sp, #128
    stp q8,  q9,  [sp, #0]
    stp q10, q11, [sp, #32]
    stp q12, q13, [sp, #64]
    stp q14, q15, [sp, #96]
    mov x0, #7
    mov x1, #0
    mov x2, #0
    mov x3, #0
    hvc #0
    ldp q14, q15, [sp, #96]
    ldp q12, q13, [sp, #64]
    ldp q10, q11, [sp, #32]
    ldp q8,  q9,  [sp, #0]
    add sp, sp, #128
    ret

guest_dcache_civac:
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
    ret

guest_read_cntpct:
    mrs x0, cntpct_el0
    ret

/* 1-Pass ARM64 NEON Kernel: 16 source RAW10 pixels (20 B/row x 2 rows) -> 8 ARGB8888 pixels + AE/AWB sums
 *   x0 = row0 (const uint8_t *)
 *   x1 = row1 (const uint8_t *)
 *   x2 = dst  (uint32_t *)
 *   x3 = bayer_order & 3
 *   x4 = ae_shift_signed (-2, -1, 0, +1)
 *   x5 = awb_gains_packed ((gain_r_q8 << 32) | (gain_g_q8 << 16) | gain_b_q8)
 *   x6 = sums_out_pa (uint64_t[3]: sum_r, sum_g, sum_b — accumulated in place)
 */
.section .text.media_neon_debayer_16px_quads, "ax"
.balign 16
media_neon_debayer_16px_quads:
    sub sp, sp, #128
    stp q8,  q9,  [sp, #0]
    stp q10, q11, [sp, #32]
    stp q12, q13, [sp, #64]
    stp q14, q15, [sp, #96]

    adrp x7, .Lk_raw10_high_idx
    add  x7, x7, :lo12:.Lk_raw10_high_idx
    ldr  q24, [x7, #0]
    ldr  q25, [x7, #16]
    ldr  q26, [x7, #32]
    ldr  q27, [x7, #48]

    /* Unpack 16 RAW10 pixels from row0 -> v4.8h (0..7), v5.8h (8..15) */
    ldr  w9,  [x0, #0]
    ldr  w10, [x0, #4]
    ldr  w11, [x0, #8]
    ldr  w12, [x0, #12]
    ldr  w13, [x0, #16]
    ins  v0.s[0], w9
    ins  v0.s[1], w10
    ins  v0.s[2], w11
    ins  v0.s[3], w12
    fmov s1, w13
    tbl  v2.16b, {v0.16b, v1.16b}, v24.16b
    tbl  v3.16b, {v0.16b, v1.16b}, v25.16b
    ushl v3.16b, v3.16b, v26.16b
    and  v3.16b, v3.16b, v27.16b
    uxtl  v4.8h, v2.8b
    shl   v4.8h, v4.8h, #2
    uxtl  v8.8h, v3.8b
    orr   v4.16b, v4.16b, v8.16b
    uxtl2 v5.8h, v2.16b
    shl   v5.8h, v5.8h, #2
    uxtl2 v9.8h, v3.16b
    orr   v5.16b, v5.16b, v9.16b

    /* Unpack 16 RAW10 pixels from row1 -> v6.8h (0..7), v7.8h (8..15) */
    ldr  w9,  [x1, #0]
    ldr  w10, [x1, #4]
    ldr  w11, [x1, #8]
    ldr  w12, [x1, #12]
    ldr  w13, [x1, #16]
    ins  v0.s[0], w9
    ins  v0.s[1], w10
    ins  v0.s[2], w11
    ins  v0.s[3], w12
    fmov s1, w13
    tbl  v2.16b, {v0.16b, v1.16b}, v24.16b
    tbl  v3.16b, {v0.16b, v1.16b}, v25.16b
    ushl v3.16b, v3.16b, v26.16b
    and  v3.16b, v3.16b, v27.16b
    uxtl  v6.8h, v2.8b
    shl   v6.8h, v6.8h, #2
    uxtl  v8.8h, v3.8b
    orr   v6.16b, v6.16b, v8.16b
    uxtl2 v7.8h, v2.16b
    shl   v7.8h, v7.8h, #2
    uxtl2 v9.8h, v3.16b
    orr   v7.16b, v7.16b, v9.16b

    /* De-interleave 8 2x2 Bayer quads: v16=p00, v17=p01, v18=p10, v19=p11 */
    uzp1 v16.8h, v4.8h, v5.8h
    uzp2 v17.8h, v4.8h, v5.8h
    uzp1 v18.8h, v6.8h, v7.8h
    uzp2 v19.8h, v6.8h, v7.8h

    /* Select CFA channels -> v0=R, v1=G0, v2=G1, v3=B */
    and  w3, w3, #3
    cmp  w3, #0
    b.ne 1f
    mov  v0.16b, v16.16b
    mov  v1.16b, v17.16b
    mov  v2.16b, v18.16b
    mov  v3.16b, v19.16b
    b    4f
1:
    cmp  w3, #1
    b.ne 2f
    mov  v0.16b, v17.16b
    mov  v1.16b, v16.16b
    mov  v2.16b, v19.16b
    mov  v3.16b, v18.16b
    b    4f
2:
    cmp  w3, #2
    b.ne 3f
    mov  v0.16b, v18.16b
    mov  v1.16b, v16.16b
    mov  v2.16b, v19.16b
    mov  v3.16b, v17.16b
    b    4f
3:
    mov  v0.16b, v19.16b
    mov  v1.16b, v17.16b
    mov  v2.16b, v18.16b
    mov  v3.16b, v16.16b
4:
    /* G = (G0 + G1) >> 1 */
    add  v1.8h, v1.8h, v2.8h
    ushr v1.8h, v1.8h, #1

    /* Unpack Q8 AWB gains from x5 and broadcast */
    ubfx x9,  x5, #32, #16
    ubfx x10, x5, #16, #16
    and  x11, x5, #0xffff
    dup  v20.8h, w9
    dup  v21.8h, w10
    dup  v22.8h, w11
    dup  v23.8h, w4

    umull  v4.4s, v0.4h, v20.4h
    umull2 v5.4s, v0.8h, v20.8h
    ushr   v4.4s, v4.4s, #8
    ushr   v5.4s, v5.4s, #8
    uqxtn  v0.4h, v4.4s
    uqxtn2 v0.8h, v5.4s

    umull  v4.4s, v1.4h, v21.4h
    umull2 v5.4s, v1.8h, v21.8h
    ushr   v4.4s, v4.4s, #8
    ushr   v5.4s, v5.4s, #8
    uqxtn  v1.4h, v4.4s
    uqxtn2 v1.8h, v5.4s

    umull  v4.4s, v3.4h, v22.4h
    umull2 v5.4s, v3.8h, v22.8h
    ushr   v4.4s, v4.4s, #8
    ushr   v5.4s, v5.4s, #8
    uqxtn  v3.4h, v4.4s
    uqxtn2 v3.8h, v5.4s

    /* Apply AE shift (-2, -1, 0, +1) and saturating narrow to 8-bit */
    ushl   v0.8h, v0.8h, v23.8h
    ushl   v1.8h, v1.8h, v23.8h
    ushl   v3.8h, v3.8h, v23.8h

    uqxtn  v10.8b, v3.8h  /* B */
    uqxtn  v11.8b, v1.8h  /* G */
    uqxtn  v12.8b, v0.8h  /* R */
    movi   v13.8b, #0xff  /* A */
    st4    {v10.8b, v11.8b, v12.8b, v13.8b}, [x2]

    /* Single-pass AE/AWB channel accumulation into [x6 + 0/8/16] */
    uaddlv h14, v12.8b
    uaddlv h15, v11.8b
    uaddlv h16, v10.8b
    umov   w9,  v14.h[0]
    umov   w10, v15.h[0]
    umov   w11, v16.h[0]

    ldr  x12, [x6, #0]
    ldr  x13, [x6, #8]
    ldr  x14, [x6, #16]
    add  x12, x12, x9
    add  x13, x13, x10
    add  x14, x14, x11
    str  x12, [x6, #0]
    str  x13, [x6, #8]
    str  x14, [x6, #16]

    ldp q14, q15, [sp, #96]
    ldp q12, q13, [sp, #64]
    ldp q10, q11, [sp, #32]
    ldp q8,  q9,  [sp, #0]
    add sp, sp, #128
    ret

.section .rodata.raw10_tables, "a"
.balign 16
.Lk_raw10_high_idx:
    .byte 0, 1, 2, 3,  5, 6, 7, 8,  10, 11, 12, 13,  15, 16, 17, 18
.Lk_raw10_lsb_idx:
    .byte 4, 4, 4, 4,  9, 9, 9, 9,  14, 14, 14, 14,  19, 19, 19, 19
.Lk_raw10_lsb_sh:
    .byte 0, 254, 252, 250,  0, 254, 252, 250,  0, 254, 252, 250,  0, 254, 252, 250
.Lk_raw10_mask3:
    .byte 3, 3, 3, 3,  3, 3, 3, 3,  3, 3, 3, 3,  3, 3, 3, 3
