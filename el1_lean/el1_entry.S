.section .text.entry, "ax"
.global _el1_start
.global el1_call_hvc
.global el1_call_smc
.global el1_try_steal_ram
.global el1_dcache_civac
.global el1_read_current_el
.extern el1_lean_main

/* PIE Zero-C EL1 Guest Entry Point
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
    bl el1_lean_main

6:
    wfe
    b 6b

/* uint64_t el1_call_hvc(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) */
el1_call_hvc:
    hvc #0
    ret

/* uint64_t el1_call_smc(uint64_t fid) */
el1_call_smc:
    smc #0
    ret

/* Single exact 32-bit LDR targeting x0 so EL2 Stage-2 abort handler can advance ELR cleanly */
el1_try_steal_ram:
    ldr x0, [x0]
    ret

/* void el1_dcache_civac(uint64_t addr, uint64_t len) */
el1_dcache_civac:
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

/* uint64_t el1_read_current_el(void) */
el1_read_current_el:
    mrs x0, CurrentEL
    lsr x0, x0, #2
    ret
