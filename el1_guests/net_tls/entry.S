.section .text.entry, "ax"
.global _el1_start
.global guest_hvc4
.global guest_dcache_civac
.global guest_read_cntpct
.extern net_tls_el1_boot
.extern net_tls_el1_exc_panic

/* Freestanding Zero-C ARM64 PIE EL1 Entry Point (NetGuest + TlsProxyGuest)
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
    bl net_tls_el1_boot

6:
    wfe
    b 6b

/* uint64_t guest_hvc4(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) */
guest_hvc4:
    hvc #0
    ret

/* void guest_dcache_civac(uint64_t addr, uint64_t len) */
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

/* uint64_t guest_read_cntpct(void) */
guest_read_cntpct:
    mrs x0, cntpct_el0
    ret

.balign 2048
_el1_vectors:
    .rept 16
    b .Lexc_trap
    .balign 128
    .endr

.Lexc_trap:
    sub sp, sp, #64
    stp x0, x1, [sp, #0]
    stp x19, x22, [sp, #16]
    stp x23, x30, [sp, #32]
    mrs x0, esr_el1
    mrs x1, elr_el1
    mrs x2, far_el1
    mov x3, sp
    bl net_tls_el1_exc_panic
    b 6b
