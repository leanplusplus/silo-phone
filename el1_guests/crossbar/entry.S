.section .text.entry, "ax"
.global _el1_start
.global xb_hvc4
.global xb_asm_dmb
.global xb_asm_dcache_civac
.global xb_asm_cntpct
.global xb_asm_illegal_write32
.extern xb_el1_boot

/* Freestanding ARM64 PIE EL1 Entry Point (Crossbar NAT / DNS Guests)
 *   x0 = arg0 / nat_base (target for DNS Stage-2 fault isolation test)
 *   x1 = ring_base (guest's own disjoint SPSC Rx/Tx ring pair IPA)
 *   x2 = guest_base
 *   x3 = guest_limit
 */
_el1_start:
    mov x20, x0
    mov x21, x1
    mov x22, x2
    mov x23, x3

    adr x19, _el1_start

    /* Apply R_AARCH64_RELATIVE (type 1027) relocations in .rela.dyn */
    adrp x1, _el1_rela_start
    add  x1, x1, :lo12:_el1_rela_start
    adrp x2, _el1_rela_end
    add  x2, x2, :lo12:_el1_rela_end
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
    adrp x0, _el1_vectors
    add  x0, x0, :lo12:_el1_vectors
    msr  vbar_el1, x0
    isb

    mov x0, x20
    mov x1, x21
    mov x2, x22
    mov x3, x23
    bl xb_el1_boot

6:
    wfe
    b 6b

/* uint64_t xb_hvc4(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) */
xb_hvc4:
    hvc #0
    ret

/* void xb_asm_dmb(void) */
xb_asm_dmb:
    dmb ish
    ret

/* void xb_asm_dcache_civac(uint64_t addr, uint64_t len) */
xb_asm_dcache_civac:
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

/* uint64_t xb_asm_cntpct(void) */
xb_asm_cntpct:
    mrs x0, cntpct_el0
    ret

/* void xb_asm_illegal_write32(uint64_t addr, uint32_t val)
 * Intentionally writes to `addr` to provoke a hardware ARM64 Stage-2 Data Abort (EC=0x24). */
xb_asm_illegal_write32:
    str w1, [x0]
    dsb sy
    ret

.balign 2048
_el1_vectors:
    .rept 16
    b .Lexc_trap
    .balign 128
    .endr

.Lexc_trap:
    mrs x1, esr_el1
    and x1, x1, #0xffffffff
    mov x9, #0xee000000
    orr x1, x1, x9
    mov x0, #4              /* SILO_HVC_EXIT */
    mov x2, #0
    mov x3, #0
    hvc #0
    b 6b
