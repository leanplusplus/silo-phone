/* Asymmetric 4-Core SMP + Ring-3 per-app CR3/PCID Sandbox Runtime (x86_64)
 *
 * Host ABI: Microsoft x64 (`x86_64-unknown-windows`), freestanding.
 * Guest ABI: System V AMD64 ELF PIE (`x86_64-unknown-elf`), zero cross-ABI calls.
 *
 * Responsibilities:
 *   1. Build kernel identity-mapped 4-level page table (supervisor-only U=0,
 *      2 MiB pages covering [0, 4 GiB)).
 *   2. Bring up AP cores 1..3 via LAPIC INIT-SIPI-SIPI using real-mode trampoline
 *      below 0x9F000 into 64-bit long mode with per-CPU GDT/TSS/stack, shared IDT
 *      (vec 6 #UD, vec 13 #GP, vec 14 #PF, vec 0x80 DPL=3 clean exit), EFER.NXE=1,
 *      and CR4.PCIDE=1 when CPUID leaf 1 ECX bit 17 is set.
 *   3. Build strict 4 KiB W^X per-app CR3 page tables for App 1 (DNS, Core 1) and
 *      App 2 (Telemetry, Core 2), mapping ONLY their own ELF segments, stack, and
 *      own 0x48000 SPSC ring pair with U=1. All kernel/MMIO/sentinel/peer pages
 *      are U=0 (supervisor-only).
 *   4. Provide `x86_r3_verify_isolation(appId)` page-table walker proving:
 *      - Zero user RWX PTEs (`U=1 && RW=1 && NX=0`)
 *      - Zero user huge pages (`U=1 && PS=1`)
 *      - Zero overlap between App 1 and App 2 user physical pages
 *      - Zero user mapping of Core 0 NAT sentinel or kernel RAM
 *   5. Enter Ring-3 via IRETQ; catch #PF/#GP/#UD/INT 0x80 on per-CPU TSS RSP0,
 *      record fault metadata, restore kernel CR3, and return cleanly to AP PAUSE
 *      loop with zero impact on Core 0 or other APs.
 */
#include <stdint.h>
#include <stddef.h>
#include "lean/lean.h"
#include "smp_ring3.h"
#include "smp_trampoline_blob.h"

extern void * memset(void * dst, int c, size_t n);
extern void * memcpy(void * dst, const void * src, size_t n);

extern uint64_t x86_hal_lapic_base(void);
extern uint64_t x86_hal_cpu_count(void);
extern uint64_t x86_hal_ap_lapic_id(uint32_t i);
extern uint64_t x86_hal_smp_trampoline_pa(void);
extern uint64_t x86_hal_r3_arena_pa(void);
extern uint64_t x86_hal_r3_arena_size(void);
extern uint64_t x86_hal_tsc_khz(void);

/* PTE flags */
#define PTE_P    (1ULL << 0)
#define PTE_RW   (1ULL << 1)
#define PTE_U    (1ULL << 2)
#define PTE_PS   (1ULL << 7)
#define PTE_NX   (1ULL << 63)
#define PTE_ADDR_MASK 0x000FFFFFFFFFF000ULL

/* AP mailbox commands */
#define AP_CMD_NONE 0ULL
#define AP_CMD_RUN  1ULL
#define AP_CMD_STOP 2ULL

/* Per-CPU GDT/TSS structures */
typedef struct __attribute__((packed)) {
    uint32_t reserved0;
    uint64_t rsp0;
    uint64_t rsp1;
    uint64_t rsp2;
    uint64_t reserved1;
    uint64_t ist1;
    uint64_t ist2;
    uint64_t ist3;
    uint64_t ist4;
    uint64_t ist5;
    uint64_t ist6;
    uint64_t ist7;
    uint64_t reserved2;
    uint16_t reserved3;
    uint16_t iopb_offset;
} x86_tss64_t;

typedef struct __attribute__((packed)) {
    uint16_t off_lo;
    uint16_t selector;
    uint8_t  ist;
    uint8_t  type_attr;
    uint16_t off_mid;
    uint32_t off_hi;
    uint32_t reserved;
} x86_idt_entry_t;

typedef struct __attribute__((packed)) {
    uint16_t limit;
    uint64_t base;
} x86_desc_ptr_t;

/* Global state */
static uint64_t g_lapic_base     = 0xFEE00000ULL;
static uint64_t g_cpu_count      = 1ULL;
static uint64_t g_ap_lapic_ids[X86_R3_MAX_CPUS];
static uint64_t g_tramp_pa       = 0ULL;
static uint64_t g_arena_pa       = 0ULL;
static uint64_t g_arena_size     = 0ULL;
static uint64_t g_sentinel_pa    = 0ULL;
static uint64_t g_kernel_pml4_pa = 0ULL;
static uint64_t g_bsp_cr3        = 0ULL;
static uint64_t g_pcid_supported = 0ULL;
static uint64_t g_smp_inited     = 0ULL;
static uint64_t g_online_mask    = 1ULL; /* CPU 0 online */

static volatile uint64_t g_ap_cmd[X86_R3_MAX_CPUS];
static volatile uint64_t g_ap_target_app[X86_R3_MAX_CPUS];
static volatile uint64_t g_ap_online[X86_R3_MAX_CPUS];
static volatile uint64_t g_ap_stopped[X86_R3_MAX_CPUS];
static volatile uint64_t g_ap_dispatches[X86_R3_MAX_CPUS];

static x86_r3_app_slot_t g_app_slot[X86_R3_MAX_APPS];
static x86_saved_ctx_t   g_cpu_ctx[X86_R3_MAX_CPUS];

/* Per-CPU kernel stacks (16 KiB each, 16-byte aligned) */
static uint8_t g_cpu_kstack[X86_R3_MAX_CPUS][16384] __attribute__((aligned(4096)));
/* Per-CPU GDT (7 entries = 56 bytes, slot 5+6 hold 16-byte TSS descriptor) */
static uint64_t g_cpu_gdt[X86_R3_MAX_CPUS][8] __attribute__((aligned(16)));
/* Per-CPU 64-bit TSS */
static x86_tss64_t g_cpu_tss[X86_R3_MAX_CPUS] __attribute__((aligned(16)));
/* Shared 256-entry IDT */
static x86_idt_entry_t g_idt[256] __attribute__((aligned(16)));

/* Scratch array for overlap verification (max 512 user pages per app) */
#define MAX_AUDIT_PAGES 512u
static uint64_t g_audit_pa_buf[2][MAX_AUDIT_PAGES];
static uint8_t  g_audit_rw_buf[2][MAX_AUDIT_PAGES];

/* ============================================================================
 * Inline CPU Primitives
 * ============================================================================ */

static inline uint64_t r3_rdtsc(void) {
    uint32_t lo, hi;
    __asm__ __volatile__("rdtsc" : "=a"(lo), "=d"(hi));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static inline void r3_mfence(void) {
    __asm__ __volatile__("mfence" ::: "memory");
}

static inline void r3_pause(void) {
    __asm__ __volatile__("pause" ::: "memory");
}

static inline uint64_t r3_read_cr3(void) {
    uint64_t v;
    __asm__ __volatile__("mov %%cr3, %0" : "=r"(v));
    return v;
}

static inline void r3_write_cr3(uint64_t v) {
    __asm__ __volatile__("mov %0, %%cr3" :: "r"(v) : "memory");
}

static inline uint64_t r3_read_cr4(void) {
    uint64_t v;
    __asm__ __volatile__("mov %%cr4, %0" : "=r"(v));
    return v;
}

static inline void r3_write_cr4(uint64_t v) {
    __asm__ __volatile__("mov %0, %%cr4" :: "r"(v) : "memory");
}

static inline void r3_cpuid(uint32_t leaf, uint32_t *eax, uint32_t *ebx, uint32_t *ecx, uint32_t *edx) {
    __asm__ __volatile__("cpuid"
        : "=a"(*eax), "=b"(*ebx), "=c"(*ecx), "=d"(*edx)
        : "a"(leaf), "c"(0u));
}

static void r3_delay_us(uint64_t us) {
    uint64_t khz = x86_hal_tsc_khz();
    if (khz == 0ULL) khz = 2200000ULL;
    uint64_t ticks = (us * khz) / 1000ULL;
    uint64_t start = r3_rdtsc();
    while ((r3_rdtsc() - start) < ticks) {
        r3_pause();
    }
}

static inline void lapic_wr32(uint32_t reg, uint32_t val) {
    *(volatile uint32_t *)(uintptr_t)(g_lapic_base + (uint64_t)reg) = val;
}

static inline uint32_t lapic_rd32(uint32_t reg) {
    return *(volatile uint32_t *)(uintptr_t)(g_lapic_base + (uint64_t)reg);
}

/* ============================================================================
 * Assembly ISR Stubs & Ring-3 Enter / Fault Longjmp
 * ============================================================================ */

__attribute__((naked)) void x86_r3_isr_ud(void) {
    __asm__ __volatile__(
        "pushq $0\n\t"
        "pushq $6\n\t"
        "jmp x86_r3_isr_common\n\t"
    );
}

__attribute__((naked)) void x86_r3_isr_gp(void) {
    __asm__ __volatile__(
        "pushq $13\n\t"
        "jmp x86_r3_isr_common\n\t"
    );
}

__attribute__((naked)) void x86_r3_isr_pf(void) {
    __asm__ __volatile__(
        "pushq $14\n\t"
        "jmp x86_r3_isr_common\n\t"
    );
}

__attribute__((naked)) void x86_r3_isr_int80(void) {
    __asm__ __volatile__(
        "pushq $0\n\t"
        "pushq $0x80\n\t"
        "jmp x86_r3_isr_common\n\t"
    );
}

__attribute__((naked)) void x86_r3_isr_common(void) {
    __asm__ __volatile__(
        "pushq %rax\n\t"
        "pushq %rbx\n\t"
        "pushq %rcx\n\t"
        "pushq %rdx\n\t"
        "pushq %rbp\n\t"
        "pushq %rsi\n\t"
        "pushq %rdi\n\t"
        "pushq %r8\n\t"
        "pushq %r9\n\t"
        "pushq %r10\n\t"
        "pushq %r11\n\t"
        "pushq %r12\n\t"
        "pushq %r13\n\t"
        "pushq %r14\n\t"
        "pushq %r15\n\t"
        "movw $0x10, %ax\n\t"
        "movw %ax, %ds\n\t"
        "movw %ax, %es\n\t"
        "movq %rsp, %rcx\n\t"
        "movq %cr2, %rdx\n\t"
        "subq $32, %rsp\n\t"
        "call x86_r3_fault_dispatch\n\t"
        "1: cli\n\t"
        "hlt\n\t"
        "jmp 1b\n\t"
    );
}

__attribute__((naked, noreturn)) void x86_r3_longjmp(const x86_saved_ctx_t *ctx) {
    /* MS x64 ABI: RCX = ctx */
    __asm__ __volatile__(
        "movq 0x00(%rcx), %rbx\n\t"
        "movq 0x08(%rcx), %rbp\n\t"
        "movq 0x10(%rcx), %rdi\n\t"
        "movq 0x18(%rcx), %rsi\n\t"
        "movq 0x20(%rcx), %r12\n\t"
        "movq 0x28(%rcx), %r13\n\t"
        "movq 0x30(%rcx), %r14\n\t"
        "movq 0x38(%rcx), %r15\n\t"
        "movq 0x40(%rcx), %rsp\n\t"
        "movq 0x48(%rcx), %rdx\n\t"
        "movl $1, %eax\n\t"
        "jmp *%rdx\n\t"
    );
}

__attribute__((naked)) int x86_r3_setjmp_and_iretq(x86_saved_ctx_t *save, const x86_r3_entry_regs_t *uregs) {
    /* MS x64 ABI: RCX = save, RDX = uregs */
    __asm__ __volatile__(
        "movq %rbx, 0x00(%rcx)\n\t"
        "movq %rbp, 0x08(%rcx)\n\t"
        "movq %rdi, 0x10(%rcx)\n\t"
        "movq %rsi, 0x18(%rcx)\n\t"
        "movq %r12, 0x20(%rcx)\n\t"
        "movq %r13, 0x28(%rcx)\n\t"
        "movq %r14, 0x30(%rcx)\n\t"
        "movq %r15, 0x38(%rcx)\n\t"
        "leaq 8(%rsp), %rax\n\t"
        "movq %rax, 0x40(%rcx)\n\t"
        "movq 0(%rsp), %rax\n\t"
        "movq %rax, 0x48(%rcx)\n\t"
        /* Switch CR3 to target app sandbox (PCID flush bit 63 = 0) */
        "movq 0x00(%rdx), %rax\n\t"
        "movq %rax, %cr3\n\t"
        /* Prepare user data segments */
        "movw $0x1B, %ax\n\t"
        "movw %ax, %ds\n\t"
        "movw %ax, %es\n\t"
        /* Push IRETQ frame: SS, RSP, RFLAGS, CS, RIP */
        "pushq $0x1B\n\t"
        "pushq 0x10(%rdx)\n\t"
        "pushq $0x0000000000000002\n\t"
        "pushq $0x23\n\t"
        "pushq 0x08(%rdx)\n\t"
        /* Load SysV entry arguments into RDI, RSI, RDX, RCX */
        "movq 0x18(%rdx), %rdi\n\t"
        "movq 0x20(%rdx), %rsi\n\t"
        "movq 0x30(%rdx), %rcx\n\t"
        "movq 0x28(%rdx), %rdx\n\t"
        /* Clear remaining GPRs so zero kernel state leaks to Ring-3 */
        "xorq %rax, %rax\n\t"
        "xorq %rbx, %rbx\n\t"
        "xorq %rbp, %rbp\n\t"
        "xorq %r8,  %r8\n\t"
        "xorq %r9,  %r9\n\t"
        "xorq %r10, %r10\n\t"
        "xorq %r11, %r11\n\t"
        "xorq %r12, %r12\n\t"
        "xorq %r13, %r13\n\t"
        "xorq %r14, %r14\n\t"
        "xorq %r15, %r15\n\t"
        "iretq\n\t"
    );
}

static uint64_t identify_cpu_from_rsp(uint64_t sp) {
    for (uint64_t c = 0ULL; c < X86_R3_MAX_CPUS; c++) {
        uint64_t lo = (uint64_t)(uintptr_t)&g_cpu_kstack[c][0];
        uint64_t hi = lo + sizeof(g_cpu_kstack[c]);
        if (sp >= lo && sp < hi) {
            return c;
        }
    }
    return 0ULL;
}

void x86_r3_fault_dispatch(const x86_trap_frame_t *tf, uint64_t cr2) {
    uint64_t cpu = identify_cpu_from_rsp((uint64_t)(uintptr_t)tf);
    uint64_t app_id = g_ap_target_app[cpu];

    /* Restore kernel CR3 immediately (PCID 0, flush TLB) */
    if (g_kernel_pml4_pa != 0ULL) {
        r3_write_cr3(g_kernel_pml4_pa);
    }

    if (app_id > 0ULL && app_id < X86_R3_MAX_APPS) {
        x86_r3_app_slot_t *slot = &g_app_slot[app_id];
        slot->fault_vec  = tf->vec;
        slot->fault_cr2  = cr2;
        slot->fault_rip  = tf->rip;
        slot->fault_err  = tf->err;
        slot->fault_core = cpu;
        if (tf->vec == 0x80ULL) {
            slot->exit_code = tf->rdi;
        } else {
            slot->exit_code = 0xE6000000ULL | (tf->vec & 0xFFULL);
        }
        r3_mfence();
        slot->state = X86_R3_STATE_EXITED;
        r3_mfence();
    }

    x86_r3_longjmp(&g_cpu_ctx[cpu]);
}

/* ============================================================================
 * Per-CPU GDT, 64-bit TSS, and Shared IDT Setup
 * ============================================================================ */

static void set_idt_gate(uint32_t vec, uint64_t handler, uint8_t dpl) {
    x86_idt_entry_t *e = &g_idt[vec];
    e->off_lo    = (uint16_t)(handler & 0xFFFFULL);
    e->selector  = X86_SEL_KCODE;
    e->ist       = 0u;
    e->type_attr = (uint8_t)(0x8Eu | ((dpl & 3u) << 5)); /* Present Interrupt Gate */
    e->off_mid   = (uint16_t)((handler >> 16) & 0xFFFFULL);
    e->off_hi    = (uint32_t)((handler >> 32) & 0xFFFFFFFFULL);
    e->reserved  = 0u;
}

static void init_shared_idt(void) {
    memset(g_idt, 0, sizeof(g_idt));
    set_idt_gate(6u,    (uint64_t)(uintptr_t)x86_r3_isr_ud,    0u);
    set_idt_gate(13u,   (uint64_t)(uintptr_t)x86_r3_isr_gp,    0u);
    set_idt_gate(14u,   (uint64_t)(uintptr_t)x86_r3_isr_pf,    0u);
    set_idt_gate(0x80u, (uint64_t)(uintptr_t)x86_r3_isr_int80, 3u);
}

static void load_cpu_gdt_tss_idt(uint64_t cpu) {
    uint64_t *gdt = g_cpu_gdt[cpu];
    x86_tss64_t *tss = &g_cpu_tss[cpu];
    memset(gdt, 0, sizeof(g_cpu_gdt[cpu]));
    memset(tss, 0, sizeof(*tss));

    uint64_t kstack_top = ((uint64_t)(uintptr_t)&g_cpu_kstack[cpu][0] + sizeof(g_cpu_kstack[cpu])) & ~0xFULL;
    tss->rsp0 = kstack_top;
    tss->iopb_offset = (uint16_t)sizeof(*tss);

    gdt[0] = 0x0000000000000000ULL; /* Null */
    gdt[1] = 0x00AF9A000000FFFFULL; /* 0x08: Kernel 64-bit Code (DPL=0, L=1) */
    gdt[2] = 0x00CF92000000FFFFULL; /* 0x10: Kernel 64-bit Data (DPL=0, RW) */
    gdt[3] = 0x00CFF2000000FFFFULL; /* 0x18: User 64-bit Data   (DPL=3, RW) */
    gdt[4] = 0x00AFFA000000FFFFULL; /* 0x20: User 64-bit Code   (DPL=3, L=1) */

    uint64_t tss_base = (uint64_t)(uintptr_t)tss;
    uint64_t tss_lim  = (uint64_t)(sizeof(*tss) - 1u);
    gdt[5] = (tss_lim & 0xFFFFULL) |
             ((tss_base & 0xFFFFFFULL) << 16) |
             (0x89ULL << 40) | /* Present, DPL=0, Available 64-bit TSS */
             (((tss_lim >> 16) & 0xFULL) << 48) |
             (((tss_base >> 24) & 0xFFULL) << 56);
    gdt[6] = (tss_base >> 32) & 0xFFFFFFFFULL;

    x86_desc_ptr_t gdtr;
    gdtr.limit = (uint16_t)(7u * 8u - 1u);
    gdtr.base  = (uint64_t)(uintptr_t)gdt;

    x86_desc_ptr_t idtr;
    idtr.limit = (uint16_t)(sizeof(g_idt) - 1u);
    idtr.base  = (uint64_t)(uintptr_t)g_idt;

    __asm__ __volatile__(
        "lgdt %0\n\t"
        "pushq $0x08\n\t"
        "leaq 1f(%%rip), %%rax\n\t"
        "pushq %%rax\n\t"
        "lretq\n\t"
        "1:\n\t"
        "movw $0x10, %%ax\n\t"
        "movw %%ax, %%ds\n\t"
        "movw %%ax, %%es\n\t"
        "movw %%ax, %%fs\n\t"
        "movw %%ax, %%gs\n\t"
        "movw %%ax, %%ss\n\t"
        "movw $0x28, %%ax\n\t"
        "ltr %%ax\n\t"
        "lidt %1\n\t"
        :
        : "m"(gdtr), "m"(idtr)
        : "rax", "memory"
    );
}

/* ============================================================================
 * 4-Level Page Table Builder (Kernel U=0 + Per-App 4 KiB W^X)
 * ============================================================================ */

static uint64_t pt_alloc_from(uint64_t base_pa, uint64_t *used_pages, uint64_t max_pages) {
    if (*used_pages >= max_pages) return 0ULL;
    uint64_t pa = base_pa + (*used_pages) * 4096ULL;
    (*used_pages)++;
    memset((void *)(uintptr_t)pa, 0, 4096u);
    return pa;
}

static uint64_t build_identity_4g(uint64_t pt_base_pa, uint64_t *used_pages, uint64_t max_pages, uint64_t parent_u_flag) {
    uint64_t pml4_pa = pt_alloc_from(pt_base_pa, used_pages, max_pages);
    uint64_t pdpt_pa = pt_alloc_from(pt_base_pa, used_pages, max_pages);
    if (pml4_pa == 0ULL || pdpt_pa == 0ULL) return 0ULL;
    uint64_t *pml4 = (uint64_t *)(uintptr_t)pml4_pa;
    uint64_t *pdpt = (uint64_t *)(uintptr_t)pdpt_pa;
    pml4[0] = pdpt_pa | PTE_P | PTE_RW | parent_u_flag;
    for (uint64_t g = 0ULL; g < 4ULL; g++) {
        uint64_t pd_pa = pt_alloc_from(pt_base_pa, used_pages, max_pages);
        if (pd_pa == 0ULL) return 0ULL;
        uint64_t *pd = (uint64_t *)(uintptr_t)pd_pa;
        pdpt[g] = pd_pa | PTE_P | PTE_RW | parent_u_flag;
        uint64_t gb_base = g << 30;
        for (uint64_t m = 0ULL; m < 512ULL; m++) {
            uint64_t pa = gb_base + (m << 21);
            /* All kernel/MMIO/sentinel/peer regions are supervisor-only (U=0) */
            pd[m] = pa | PTE_P | PTE_RW | PTE_PS;
        }
    }
    return pml4_pa;
}

static int map_user_4k_page(uint64_t pml4_pa, uint64_t pt_base_pa, uint64_t *used_pages, uint64_t max_pages,
                            uint64_t pa, uint64_t user_flags) {
    uint64_t pml4_i = (pa >> 39) & 0x1FFULL;
    uint64_t pdpt_i = (pa >> 30) & 0x1FFULL;
    uint64_t pd_i   = (pa >> 21) & 0x1FFULL;
    uint64_t pt_i   = (pa >> 12) & 0x1FFULL;

    uint64_t *pml4 = (uint64_t *)(uintptr_t)pml4_pa;
    if ((pml4[pml4_i] & PTE_P) == 0ULL) return -1;
    uint64_t *pdpt = (uint64_t *)(uintptr_t)(pml4[pml4_i] & PTE_ADDR_MASK);
    if ((pdpt[pdpt_i] & PTE_P) == 0ULL) return -1;
    uint64_t *pd = (uint64_t *)(uintptr_t)(pdpt[pdpt_i] & PTE_ADDR_MASK);

    uint64_t *pt = NULL;
    if ((pd[pd_i] & PTE_PS) != 0ULL) {
        /* Split 2 MiB supervisor huge page into 512 x 4 KiB supervisor-only pages */
        uint64_t pt_pa = pt_alloc_from(pt_base_pa, used_pages, max_pages);
        if (pt_pa == 0ULL) return -2;
        pt = (uint64_t *)(uintptr_t)pt_pa;
        uint64_t base_2m = pa & ~0x1FFFFFULL;
        for (uint64_t k = 0ULL; k < 512ULL; k++) {
            pt[k] = (base_2m + (k << 12)) | PTE_P | PTE_RW | PTE_NX; /* U=0 supervisor-only */
        }
        pd[pd_i] = pt_pa | PTE_P | PTE_RW | PTE_U; /* Allow walk to U=1 leaf PTEs */
    } else if ((pd[pd_i] & PTE_P) != 0ULL) {
        pt = (uint64_t *)(uintptr_t)(pd[pd_i] & PTE_ADDR_MASK);
    } else {
        return -3;
    }

    pt[pt_i] = (pa & PTE_ADDR_MASK) | user_flags;
    return 0;
}

static int apply_pie_relocs(uint64_t app_base, const uint8_t *elf_bytes, uint64_t elf_len,
                            uint64_t rw_start, uint64_t rw_end) {
    /* Walk ELF64 SHT_RELA sections and apply R_X86_64_RELATIVE (type 8) */
    if (elf_len < 64ULL) return -1;
    if (elf_bytes[0] != 0x7Fu || elf_bytes[1] != 'E' || elf_bytes[2] != 'L' || elf_bytes[3] != 'F') return -2;
    uint64_t shoff = 0ULL;
    uint16_t shent = 0u, shnum = 0u;
    memcpy(&shoff, elf_bytes + 40u, 8u);
    memcpy(&shent, elf_bytes + 58u, 2u);
    memcpy(&shnum, elf_bytes + 60u, 2u);
    if (shoff == 0ULL || shent < 64u || shoff + (uint64_t)shnum * (uint64_t)shent > elf_len) return -3;

    for (uint16_t i = 0u; i < shnum; i++) {
        const uint8_t *sh = elf_bytes + shoff + (uint64_t)i * (uint64_t)shent;
        uint32_t sh_type = 0u;
        uint64_t r_shoff = 0ULL, r_shsz = 0ULL, r_entsz = 0ULL;
        memcpy(&sh_type, sh + 4u, 4u);
        memcpy(&r_shoff, sh + 24u, 8u);
        memcpy(&r_shsz,  sh + 32u, 8u);
        memcpy(&r_entsz, sh + 56u, 8u);
        if (sh_type == 4u /* SHT_RELA */ && r_entsz == 24u) {
            if (r_shoff + r_shsz > elf_len) return -4;
            for (uint64_t o = 0ULL; o + 24ULL <= r_shsz; o += 24ULL) {
                uint64_t r_off = 0ULL, r_info = 0ULL;
                int64_t  r_add = 0;
                memcpy(&r_off,  elf_bytes + r_shoff + o,       8u);
                memcpy(&r_info, elf_bytes + r_shoff + o + 8u,  8u);
                memcpy(&r_add,  elf_bytes + r_shoff + o + 16u, 8u);
                uint32_t r_type = (uint32_t)(r_info & 0xFFFFFFFFULL);
                if (r_type != 8u /* R_X86_64_RELATIVE */) return -5;
                if (r_off < rw_start || r_off + 8ULL > rw_end) return -6;
                uint64_t val = (uint64_t)((int64_t)app_base + r_add);
                memcpy((void *)(uintptr_t)(app_base + r_off), &val, 8u);
            }
        }
    }
    return 0;
}

/* ============================================================================
 * Page-Table Isolation Walker
 * ============================================================================ */

static int collect_user_pages(uint64_t pml4_pa, uint64_t *out_pa, uint8_t *out_rw,
                              uint64_t *out_count, uint64_t *out_rwx, uint64_t *out_huge) {
    *out_count = 0ULL;
    *out_rwx   = 0ULL;
    *out_huge  = 0ULL;
    if (pml4_pa == 0ULL) return -1;
    const uint64_t *pml4 = (const uint64_t *)(uintptr_t)pml4_pa;
    for (uint64_t i4 = 0ULL; i4 < 512ULL; i4++) {
        uint64_t e4 = pml4[i4];
        if ((e4 & PTE_P) == 0ULL || (e4 & PTE_U) == 0ULL) continue;
        const uint64_t *pdpt = (const uint64_t *)(uintptr_t)(e4 & PTE_ADDR_MASK);
        for (uint64_t i3 = 0ULL; i3 < 512ULL; i3++) {
            uint64_t e3 = pdpt[i3];
            if ((e3 & PTE_P) == 0ULL || (e3 & PTE_U) == 0ULL) continue;
            if ((e3 & PTE_PS) != 0ULL) { (*out_huge)++; continue; }
            const uint64_t *pd = (const uint64_t *)(uintptr_t)(e3 & PTE_ADDR_MASK);
            for (uint64_t i2 = 0ULL; i2 < 512ULL; i2++) {
                uint64_t e2 = pd[i2];
                if ((e2 & PTE_P) == 0ULL || (e2 & PTE_U) == 0ULL) continue;
                if ((e2 & PTE_PS) != 0ULL) { (*out_huge)++; continue; }
                const uint64_t *pt = (const uint64_t *)(uintptr_t)(e2 & PTE_ADDR_MASK);
                for (uint64_t i1 = 0ULL; i1 < 512ULL; i1++) {
                    uint64_t e1 = pt[i1];
                    if ((e1 & PTE_P) == 0ULL || (e1 & PTE_U) == 0ULL) continue;
                    uint64_t pa = e1 & PTE_ADDR_MASK;
                    int is_rw = ((e1 & PTE_RW) != 0ULL);
                    int is_nx = ((e1 & PTE_NX) != 0ULL);
                    if (is_rw && !is_nx) {
                        (*out_rwx)++;
                    }
                    if (*out_count < MAX_AUDIT_PAGES) {
                        out_pa[*out_count] = pa;
                        out_rw[*out_count] = (uint8_t)(is_rw ? 1u : 0u);
                        (*out_count)++;
                    } else {
                        return -2;
                    }
                }
            }
        }
    }
    return 0;
}

static uint64_t verify_isolation_internal(uint64_t app_id) {
    if (app_id == 0ULL || app_id >= X86_R3_MAX_APPS) return 0ULL;
    x86_r3_app_slot_t *slot = &g_app_slot[app_id];
    if (slot->pml4_pa == 0ULL) return 0ULL;

    uint64_t n0 = 0ULL, rwx0 = 0ULL, huge0 = 0ULL;
    if (collect_user_pages(slot->pml4_pa, g_audit_pa_buf[0], g_audit_rw_buf[0],
                           &n0, &rwx0, &huge0) != 0) {
        slot->audit_ok = 0ULL;
        return 0ULL;
    }

    uint64_t bad_pa = 0ULL, sent_map = 0ULL;
    for (uint64_t i = 0ULL; i < n0; i++) {
        uint64_t pa = g_audit_pa_buf[0][i];
        if (pa == g_sentinel_pa) sent_map++;
        int in_app  = (pa >= slot->app_base  && pa < slot->app_base  + slot->app_span);
        int in_ring = (pa >= slot->ring_base && pa < slot->ring_base + slot->ring_span);
        if (!in_app && !in_ring) {
            bad_pa++;
        }
    }

    uint64_t shared_rw = 0ULL;
    uint64_t peer_overlap = 0ULL;
    uint64_t cr3_disjoint = (slot->pml4_pa != g_kernel_pml4_pa && slot->pml4_pa != g_bsp_cr3) ? 1ULL : 0ULL;
    for (uint64_t pid = 1ULL; pid < X86_R3_MAX_APPS; pid++) {
        if (pid == app_id || g_app_slot[pid].pml4_pa == 0ULL) continue;
        if (g_app_slot[pid].pml4_pa == slot->pml4_pa) cr3_disjoint = 0ULL;
        uint64_t n1 = 0ULL, rwx1 = 0ULL, huge1 = 0ULL;
        if (collect_user_pages(g_app_slot[pid].pml4_pa, g_audit_pa_buf[1], g_audit_rw_buf[1],
                               &n1, &rwx1, &huge1) == 0) {
            for (uint64_t i = 0ULL; i < n0; i++) {
                for (uint64_t j = 0ULL; j < n1; j++) {
                    if (g_audit_pa_buf[0][i] == g_audit_pa_buf[1][j]) {
                        peer_overlap++;
                        if (g_audit_rw_buf[0][i] && g_audit_rw_buf[1][j]) {
                            shared_rw++;
                        }
                    }
                }
            }
        }
    }

    slot->audit_user_pages      = n0;
    slot->audit_rwx_pages       = rwx0;
    slot->audit_huge_user       = huge0;
    slot->audit_bad_pa          = bad_pa;
    slot->audit_sentinel_mapped = sent_map;
    slot->audit_shared_rw       = shared_rw;

    uint64_t ok = (n0 > 0ULL && rwx0 == 0ULL && huge0 == 0ULL &&
                   bad_pa == 0ULL && sent_map == 0ULL &&
                   peer_overlap == 0ULL && shared_rw == 0ULL && cr3_disjoint == 1ULL) ? 1ULL : 0ULL;
    slot->audit_ok = ok;
    return ok;
}

/* ============================================================================
 * AP Core Entry Point & Idle Dispatch Loop
 * ============================================================================ */

static void x86_r3_enter_app(uint64_t cpu, uint64_t app_id) {
    if (app_id == 0ULL || app_id >= X86_R3_MAX_APPS) return;
    x86_r3_app_slot_t *slot = &g_app_slot[app_id];
    if (slot->pml4_pa == 0ULL) return;

    slot->state = X86_R3_STATE_RUNNING;
    slot->dispatches++;
    g_ap_dispatches[cpu]++;
    r3_mfence();

    uint64_t cr3 = slot->pml4_pa;
    if (g_pcid_supported) {
        cr3 |= (slot->pcid & 0xFFFULL);
    }

    x86_r3_entry_regs_t uregs;
    uregs.cr3 = cr3;
    uregs.rip = slot->app_base + slot->entry_off;
    uregs.rsp = slot->app_base + X86_R3_APP_STACK_TOP;
    uregs.rdi = slot->ring_base;
    uregs.rsi = slot->sentinel_pa;
    uregs.rdx = slot->app_base;
    uregs.rcx = slot->app_base + slot->app_span;

    /* Returns 1 via x86_r3_longjmp after #PF/#GP/#UD/INT 0x80 */
    (void)x86_r3_setjmp_and_iretq(&g_cpu_ctx[cpu], &uregs);
}

void x86_r3_ap_entry(uint64_t cpu_idx, uint64_t unused) {
    (void)unused;
    if (cpu_idx == 0ULL || cpu_idx >= X86_R3_MAX_CPUS) {
        for (;;) { __asm__ __volatile__("cli; hlt" ::: "memory"); }
    }

    /* Install per-CPU GDT, 64-bit TSS, and shared IDT */
    load_cpu_gdt_tss_idt(cpu_idx);

    /* Enable CR4.PCIDE when supported (CR3[11:0] is already 0) */
    if (g_pcid_supported) {
        r3_write_cr4(r3_read_cr4() | (1ULL << 17));
    }

    /* Acknowledge online to BSP */
    *(volatile uint64_t *)(uintptr_t)(g_tramp_pa + 0x0F28ULL) = 1ULL;
    g_ap_online[cpu_idx] = 1ULL;
    r3_mfence();

    /* Idle PAUSE loop awaiting Core 0 dispatch commands */
    for (;;) {
        uint64_t cmd = g_ap_cmd[cpu_idx];
        if (cmd == AP_CMD_RUN) {
            uint64_t app_id = g_ap_target_app[cpu_idx];
            g_ap_cmd[cpu_idx] = AP_CMD_NONE;
            r3_mfence();
            x86_r3_enter_app(cpu_idx, app_id);
        } else if (cmd == AP_CMD_STOP) {
            g_ap_cmd[cpu_idx] = AP_CMD_NONE;
            g_ap_stopped[cpu_idx] = 1ULL;
            r3_mfence();
            for (;;) { __asm__ __volatile__("cli; hlt" ::: "memory"); }
        }
        r3_pause();
    }
}

/* ============================================================================
 * Exported Lean HAL Functions for SiloX86/Sandbox.lean
 * ============================================================================ */

static void lapic_wait_icr_idle(void) {
    for (uint32_t i = 0u; i < 100000u; i++) {
        if ((lapic_rd32(0x300u) & (1u << 12)) == 0u) break;
        r3_pause();
    }
}

static int start_single_ap(uint64_t cpu_idx, uint64_t apic_id) {
    uint8_t *tramp = (uint8_t *)(uintptr_t)g_tramp_pa;
    memset(tramp, 0, 4096u);
    memcpy(tramp, g_smp_trampoline_bin, sizeof(g_smp_trampoline_bin));

    uint32_t pm32_off = 0u, lm64_off = 0u;
    memcpy(&pm32_off, tramp + 4u, 4u);
    memcpy(&lm64_off, tramp + 8u, 4u);

    uint64_t tpa = g_tramp_pa;
    uint64_t kstack_top = ((uint64_t)(uintptr_t)&g_cpu_kstack[cpu_idx][0] + sizeof(g_cpu_kstack[cpu_idx])) & ~0xFULL;

    /* Mailbox at tramp_pa + 0xF00 */
    *(volatile uint64_t *)(tramp + 0x0F00u) = g_kernel_pml4_pa;
    *(volatile uint64_t *)(tramp + 0x0F08u) = (uint64_t)(uintptr_t)x86_r3_ap_entry;
    *(volatile uint64_t *)(tramp + 0x0F10u) = kstack_top;
    *(volatile uint64_t *)(tramp + 0x0F18u) = cpu_idx;
    *(volatile uint64_t *)(tramp + 0x0F20u) = 0ULL;
    *(volatile uint64_t *)(tramp + 0x0F28u) = 0ULL;

    /* 32-bit GDTR at +0xF30 pointing to bootstrap GDT at +0xF80 */
    uint16_t gdt_lim = 31u;
    uint32_t gdt_base = (uint32_t)(tpa + 0x0F80ULL);
    memcpy(tramp + 0x0F30u, &gdt_lim, 2u);
    memcpy(tramp + 0x0F32u, &gdt_base, 4u);

    uint32_t tpa32 = (uint32_t)tpa;
    memcpy(tramp + 0x0F38u, &tpa32, 4u);

    /* Far pointer to pm32 (+0xF40) and lm64 (+0xF48) */
    uint32_t pm32_abs = (uint32_t)(tpa + (uint64_t)pm32_off);
    uint16_t sel32 = 0x08u;
    memcpy(tramp + 0x0F40u, &pm32_abs, 4u);
    memcpy(tramp + 0x0F44u, &sel32, 2u);

    uint32_t lm64_abs = (uint32_t)(tpa + (uint64_t)lm64_off);
    uint16_t sel64 = 0x18u;
    memcpy(tramp + 0x0F48u, &lm64_abs, 4u);
    memcpy(tramp + 0x0F4Cu, &sel64, 2u);

    /* Bootstrap GDT at +0xF80 */
    uint64_t *bgdt = (uint64_t *)(tramp + 0x0F80u);
    bgdt[0] = 0x0000000000000000ULL; /* Null */
    bgdt[1] = 0x00CF9A000000FFFFULL; /* 0x08: 32-bit Code */
    bgdt[2] = 0x00CF92000000FFFFULL; /* 0x10: 32-bit Data */
    bgdt[3] = 0x00AF9A000000FFFFULL; /* 0x18: 64-bit Code */

    g_ap_online[cpu_idx] = 0ULL;
    r3_mfence();

    uint8_t sipi_vec = (uint8_t)((tpa >> 12) & 0xFFULL);

    /* INIT IPI */
    lapic_wait_icr_idle();
    lapic_wr32(0x310u, (uint32_t)(apic_id << 24));
    lapic_wr32(0x300u, 0x00004500u); /* INIT, Level Assert */
    r3_delay_us(10000ULL);

    /* First SIPI */
    lapic_wait_icr_idle();
    lapic_wr32(0x310u, (uint32_t)(apic_id << 24));
    lapic_wr32(0x300u, 0x00004600u | (uint32_t)sipi_vec);
    r3_delay_us(500ULL);

    for (uint32_t w = 0u; w < 50u; w++) {
        if (g_ap_online[cpu_idx] != 0ULL) return 1;
        r3_delay_us(200ULL);
    }

    /* Second SIPI */
    lapic_wait_icr_idle();
    lapic_wr32(0x310u, (uint32_t)(apic_id << 24));
    lapic_wr32(0x300u, 0x00004600u | (uint32_t)sipi_vec);

    for (uint32_t w = 0u; w < 250u; w++) {
        if (g_ap_online[cpu_idx] != 0ULL) return 1;
        r3_delay_us(200ULL);
    }
    return 0;
}

LEAN_EXPORT uint64_t x86_r3_init_smp(void) {
    if (g_smp_inited) return g_online_mask;

    g_lapic_base = x86_hal_lapic_base();
    if (g_lapic_base == 0ULL) g_lapic_base = 0xFEE00000ULL;
    g_cpu_count  = x86_hal_cpu_count();
    if (g_cpu_count == 0ULL) g_cpu_count = 1ULL;
    if (g_cpu_count > X86_R3_MAX_CPUS) g_cpu_count = X86_R3_MAX_CPUS;
    for (uint32_t i = 0u; i < X86_R3_MAX_CPUS; i++) {
        g_ap_lapic_ids[i] = x86_hal_ap_lapic_id(i);
    }
    g_tramp_pa   = x86_hal_smp_trampoline_pa();
    g_arena_pa   = x86_hal_r3_arena_pa();
    g_arena_size = x86_hal_r3_arena_size();
    if (g_tramp_pa == 0ULL || g_arena_pa == 0ULL || g_arena_size < 0x400000ULL) {
        return 0ULL;
    }

    g_sentinel_pa = g_arena_pa + X86_R3_SENTINEL_OFF;
    g_bsp_cr3 = r3_read_cr3() & PTE_ADDR_MASK;

    uint32_t eax = 0u, ebx = 0u, ecx = 0u, edx = 0u;
    r3_cpuid(1u, &eax, &ebx, &ecx, &edx);
    g_pcid_supported = ((ecx & (1u << 17)) != 0u) ? 1ULL : 0ULL;

    init_shared_idt();
    memset(g_app_slot, 0, sizeof(g_app_slot));

    /* Pre-assign disjoint per-app PT slices inside [0x300000, 0x400000) */
    uint64_t pt_pool = g_arena_pa + X86_R3_PT_POOL_OFF;
    uint64_t kpt_used = 0ULL;
    g_kernel_pml4_pa = build_identity_4g(pt_pool, &kpt_used, 16ULL, 0ULL);
    if (g_kernel_pml4_pa == 0ULL) return 0ULL;

    g_app_slot[1].app_id       = 1ULL;
    g_app_slot[1].assigned_cpu = 1ULL;
    g_app_slot[1].pcid         = 1ULL;
    g_app_slot[1].app_base     = g_arena_pa + X86_R3_APP1_BASE_OFF;
    g_app_slot[1].app_span     = X86_R3_APP_SPAN;
    g_app_slot[1].ring_base    = g_arena_pa + X86_XB_DNS_RX_OFF;
    g_app_slot[1].ring_span    = X86_XB_PAIR_BYTES;
    g_app_slot[1].sentinel_pa  = g_sentinel_pa;
    g_app_slot[1].pt_base_pa   = pt_pool + 16ULL * 4096ULL; /* 32 pages for App 1 */

    g_app_slot[2].app_id       = 2ULL;
    g_app_slot[2].assigned_cpu = 2ULL;
    g_app_slot[2].pcid         = 2ULL;
    g_app_slot[2].app_base     = g_arena_pa + X86_R3_APP2_BASE_OFF;
    g_app_slot[2].app_span     = X86_R3_APP_SPAN;
    g_app_slot[2].ring_base    = g_arena_pa + X86_XB_MON_RX_OFF;
    g_app_slot[2].ring_span    = X86_XB_PAIR_BYTES;
    g_app_slot[2].sentinel_pa  = 0ULL; /* Telemetry doesn't need sentinel arg */
    g_app_slot[2].pt_base_pa   = pt_pool + 48ULL * 4096ULL; /* 32 pages for App 2 */

    /* Determine BSP APIC ID and bring up all other APs up to cpu_count */
    uint32_t bsp_apic = lapic_rd32(0x20u) >> 24;
    g_online_mask = 1ULL;
    uint64_t next_cpu = 1ULL;
    for (uint64_t i = 0ULL; i < g_cpu_count && next_cpu < X86_R3_MAX_CPUS; i++) {
        uint64_t aid = g_ap_lapic_ids[i];
        if (aid == (uint64_t)bsp_apic) continue;
        if (start_single_ap(next_cpu, aid)) {
            g_online_mask |= (1ULL << next_cpu);
        }
        next_cpu++;
    }

    g_smp_inited = 1ULL;
    return g_online_mask;
}

LEAN_EXPORT uint64_t x86_r3_arena_pa(void)       { return g_arena_pa; }
LEAN_EXPORT uint64_t x86_r3_sentinel_pa(void)    { return g_sentinel_pa; }
LEAN_EXPORT uint64_t x86_r3_pcid_enabled(void)   { return g_pcid_supported; }
LEAN_EXPORT uint64_t x86_r3_kernel_pml4(void)    { return g_kernel_pml4_pa; }
LEAN_EXPORT uint64_t x86_r3_online_mask(void)    { return g_online_mask; }

LEAN_EXPORT uint64_t x86_r3_online_count(void) {
    uint64_t c = 0ULL;
    for (uint64_t i = 0ULL; i < X86_R3_MAX_CPUS; i++) {
        if ((g_online_mask & (1ULL << i)) != 0ULL) c++;
    }
    return c;
}

LEAN_EXPORT uint64_t x86_r3_stage_app(uint64_t app_id, uint64_t bin_ptr, uint64_t bin_len,
                                      uint64_t elf_ptr, uint64_t elf_len,
                                      uint64_t rx_end, uint64_t ro_end, uint64_t rw_end,
                                      uint64_t entry_off) {
    if (app_id == 0ULL || app_id >= X86_R3_MAX_APPS) return 0ULL;
    x86_r3_app_slot_t *slot = &g_app_slot[app_id];
    if (slot->app_base == 0ULL || bin_len > slot->app_span) return 0ULL;
    if ((rx_end & 0xFFFULL) || (ro_end & 0xFFFULL) || (rw_end & 0xFFFULL)) return 0ULL;
    if (!(rx_end <= ro_end && ro_end <= rw_end)) return 0ULL;

    /* Wipe entire 1 MiB guest physical region (fresh clean state on hot restart) */
    memset((void *)(uintptr_t)slot->app_base, 0, (size_t)slot->app_span);
    memcpy((void *)(uintptr_t)slot->app_base, (const void *)(uintptr_t)bin_ptr, (size_t)bin_len);

    /* Apply R_X86_64_RELATIVE PIE relocations inside [rw_start, rw_end) */
    if (apply_pie_relocs(slot->app_base, (const uint8_t *)(uintptr_t)elf_ptr, elf_len, ro_end, rw_end) != 0) {
        return 0ULL;
    }

    /* Rebuild strict 4 KiB W^X CR3 page tables from scratch */
    slot->pt_used = 0ULL;
    uint64_t pml4_pa = build_identity_4g(slot->pt_base_pa, &slot->pt_used, 32ULL, PTE_U);
    if (pml4_pa == 0ULL) return 0ULL;

    uint64_t stack_bot = X86_R3_APP_STACK_TOP - X86_R3_APP_STACK_SIZE;
    if (rw_end >= stack_bot) return 0ULL; /* Guard page + heap must fit below stack */

    /* Map RX pages: [0, rx_end) -> P | U (no RW, no NX) */
    for (uint64_t off = 0ULL; off < rx_end; off += 4096ULL) {
        if (map_user_4k_page(pml4_pa, slot->pt_base_pa, &slot->pt_used, 32ULL,
                             slot->app_base + off, PTE_P | PTE_U) != 0) return 0ULL;
    }
    /* Map RO pages: [rx_end, ro_end) -> P | U | NX */
    for (uint64_t off = rx_end; off < ro_end; off += 4096ULL) {
        if (map_user_4k_page(pml4_pa, slot->pt_base_pa, &slot->pt_used, 32ULL,
                             slot->app_base + off, PTE_P | PTE_U | PTE_NX) != 0) return 0ULL;
    }
    /* Map RW pages (.got, .data, .bss + heap): [ro_end, stack_bot - 4096) -> P | U | RW | NX */
    for (uint64_t off = ro_end; off + 4096ULL < stack_bot; off += 4096ULL) {
        if (map_user_4k_page(pml4_pa, slot->pt_base_pa, &slot->pt_used, 32ULL,
                             slot->app_base + off, PTE_P | PTE_U | PTE_RW | PTE_NX) != 0) return 0ULL;
    }
    /* Leave [stack_bot - 4096, stack_bot) as U=0 guard page! */
    /* Map RW/NX Stack: [stack_bot, X86_R3_APP_STACK_TOP) -> P | U | RW | NX */
    for (uint64_t off = stack_bot; off < X86_R3_APP_STACK_TOP; off += 4096ULL) {
        if (map_user_4k_page(pml4_pa, slot->pt_base_pa, &slot->pt_used, 32ULL,
                             slot->app_base + off, PTE_P | PTE_U | PTE_RW | PTE_NX) != 0) return 0ULL;
    }
    /* Map ONLY this App's own 0x48000 SPSC ring pair -> P | U | RW | NX */
    for (uint64_t off = 0ULL; off < slot->ring_span; off += 4096ULL) {
        if (map_user_4k_page(pml4_pa, slot->pt_base_pa, &slot->pt_used, 32ULL,
                             slot->ring_base + off, PTE_P | PTE_U | PTE_RW | PTE_NX) != 0) return 0ULL;
    }

    slot->pml4_pa   = pml4_pa;
    slot->rx_end    = rx_end;
    slot->ro_end    = ro_end;
    slot->rw_end    = rw_end;
    slot->entry_off = entry_off;
    slot->fault_vec = 0ULL;
    slot->fault_cr2 = 0ULL;
    slot->fault_rip = 0ULL;
    slot->fault_err = 0ULL;
    slot->fault_core = 0ULL;
    slot->exit_code = 0ULL;
    r3_mfence();
    slot->state = X86_R3_STATE_READY;
    return 1ULL;
}

LEAN_EXPORT uint64_t x86_r3_verify_isolation(uint64_t app_id) {
    return verify_isolation_internal(app_id);
}

LEAN_EXPORT uint64_t x86_r3_audit_rwx(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].audit_rwx_pages : 999ULL;
}
LEAN_EXPORT uint64_t x86_r3_audit_shared_rw(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].audit_shared_rw : 999ULL;
}
LEAN_EXPORT uint64_t x86_r3_audit_user_pages(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].audit_user_pages : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_app_pml4(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].pml4_pa : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_app_state(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].state : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_app_exit_code(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].exit_code : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_app_fault_vec(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].fault_vec : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_app_fault_cr2(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].fault_cr2 : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_app_fault_core(uint64_t app_id) {
    return (app_id < X86_R3_MAX_APPS) ? g_app_slot[app_id].fault_core : 0ULL;
}
LEAN_EXPORT uint64_t x86_r3_core_dispatches(uint64_t cpu) {
    return (cpu < X86_R3_MAX_CPUS) ? g_ap_dispatches[cpu] : 0ULL;
}

LEAN_EXPORT uint64_t x86_r3_launch_app(uint64_t app_id) {
    if (app_id == 0ULL || app_id >= X86_R3_MAX_APPS) return 0ULL;
    x86_r3_app_slot_t *slot = &g_app_slot[app_id];
    uint64_t cpu = slot->assigned_cpu;
    if (cpu == 0ULL || cpu >= X86_R3_MAX_CPUS || !g_ap_online[cpu]) return 0ULL;
    if (slot->state != X86_R3_STATE_READY && slot->state != X86_R3_STATE_EXITED) return 0ULL;
    g_ap_target_app[cpu] = app_id;
    r3_mfence();
    g_ap_cmd[cpu] = AP_CMD_RUN;
    r3_mfence();
    return 1ULL;
}

LEAN_EXPORT uint64_t x86_r3_stop_all_aps(void) {
    for (uint64_t c = 1ULL; c < X86_R3_MAX_CPUS; c++) {
        if (g_ap_online[c]) {
            g_ap_cmd[c] = AP_CMD_STOP;
        }
    }
    r3_mfence();
    for (uint32_t w = 0u; w < 200u; w++) {
        int all_done = 1;
        for (uint64_t c = 1ULL; c < X86_R3_MAX_CPUS; c++) {
            if (g_ap_online[c] && !g_ap_stopped[c]) all_done = 0;
        }
        if (all_done) return 1ULL;
        r3_delay_us(500ULL);
    }
    return 0ULL;
}
