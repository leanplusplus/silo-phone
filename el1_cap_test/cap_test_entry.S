.section .text.entry, "ax"
.global _el1_start
.extern cap_test_el1_main

_el1_start:
    mov x20, x0
    mov x21, x1
    mov x22, x2
    mov x23, x3

    adr x19, _el1_start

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
    bl cap_test_el1_main

6:
    wfe
    b 6b
