/* Real-mode SIPI -> 32-bit Protected Mode -> 64-bit Long Mode AP Trampoline
 *
 * Linked as a flat position-independent binary and copied to a 4 KiB-aligned
 * physical page `tramp_pa < 0x9F000`. Core 0 patches the mailbox at
 * `tramp_pa + 0xF00` before issuing INIT-SIPI-SIPI via LAPIC ICR.
 *
 * Mailbox layout at offset 0xF00 from tramp_pa:
 *   +0x00 (8B): kernel CR3 (PML4 physical address, < 4 GiB, low 12 bits = 0)
 *   +0x08 (8B): 64-bit C entry RIP (`x86_r3_ap_entry`, MS x64 ABI)
 *   +0x10 (8B): 64-bit per-CPU kernel stack top (16-byte aligned)
 *   +0x18 (8B): logical CPU index (1..3) -> passed in RCX
 *   +0x20 (8B): opaque boot arg          -> passed in RDX
 *   +0x28 (8B): AP alive flag (written by AP right after entering C)
 *   +0x30 (6B): GDTR (limit: u16, base: u32) pointing to tramp_pa + 0xF80
 *   +0x38 (4B): tramp_pa (u32)
 *   +0x40 (6B): far pointer to pm32_entry (offset: u32, sel: u16 = 0x08)
 *   +0x48 (6B): far pointer to lm64_entry (offset: u32, sel: u16 = 0x18)
 *   +0x80 (32B): bootstrap GDT (0x00=null, 0x08=code32, 0x10=data32, 0x18=code64)
 *
 * Exported fixed offsets at byte 0x00..0x07 are avoided; instead, Core 0 reads
 * a tiny header table stored immediately at offset 0x0008 after a 5-byte jmp:
 *   +0x00: jmp _tramp_real_start (short jmp)
 *   +0x04 (u32): offset of pm32_entry
 *   +0x08 (u32): offset of lm64_entry
 */
.section .text.tramp, "ax"
.globl _tramp_start
_tramp_start:
.code16
    jmp _tramp_real_start
    .balign 4
    .long _tramp_pm32 - _tramp_start
    .long _tramp_lm64 - _tramp_start

.balign 16
_tramp_real_start:
    cli
    cld
    movw %cs, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %ss
    movw $0x0EF0, %sp

    /* Load bootstrap GDTR from mailbox +0x30 */
    lgdtl %ds:0x0F30

    /* Enter 32-bit Protected Mode (CR0.PE = 1) */
    movl %cr0, %eax
    orl  $0x00000001, %eax
    movl %eax, %cr0

    /* Indirect far jump to _tramp_pm32 (sel 0x08) */
    ljmpl *%ds:0x0F40

.balign 16
.code32
_tramp_pm32:
    movw $0x10, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %fs
    movw %ax, %gs
    movw %ax, %ss

    /* Compute physical tramp_pa in %ebx (position-independent) */
    call 1f
1:
    popl %ebx
    subl $(1b - _tramp_start), %ebx

    /* Enable PAE (CR4.PAE = bit 5) */
    movl %cr4, %eax
    orl  $0x00000020, %eax
    movl %eax, %cr4

    /* Load kernel CR3 (PML4 PA < 4 GiB) from mailbox +0x00 */
    movl 0x0F00(%ebx), %eax
    movl %eax, %cr3

    /* Set IA32_EFER.LME (bit 8) | IA32_EFER.NXE (bit 11) */
    movl $0xC0000080, %ecx
    rdmsr
    orl  $0x00000900, %eax
    wrmsr

    /* Enable paging + write-protect + protected mode (CR0.PG | CR0.WP | CR0.PE) */
    movl %cr0, %eax
    orl  $0x80010001, %eax
    movl %eax, %cr0

    /* Indirect far jump to _tramp_lm64 (sel 0x18) */
    ljmpl *0x0F48(%ebx)

.balign 16
.code64
_tramp_lm64:
    movw $0x10, %ax
    movw %ax, %ds
    movw %ax, %es
    movw %ax, %fs
    movw %ax, %gs
    movw %ax, %ss

    /* RIP-relative base of tramp_pa */
    leaq _tramp_start(%rip), %rbx

    /* Load per-CPU 64-bit kernel stack top (16-byte aligned) */
    movq 0x0F10(%rbx), %rsp
    andq $-16, %rsp

    /* MS x64 ABI arguments: RCX = cpu_idx, RDX = boot_arg, 32-byte shadow space */
    movq 0x0F18(%rbx), %rcx
    movq 0x0F20(%rbx), %rdx
    movq 0x0F08(%rbx), %rax
    subq $32, %rsp
    call *%rax

2:
    cli
    hlt
    jmp 2b
