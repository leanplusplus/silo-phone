#ifndef SILO_X86_SMP_RING3_H
#define SILO_X86_SMP_RING3_H

#include <stdint.h>

#define X86_R3_MAX_CPUS      4u
#define X86_R3_MAX_APPS      4u /* slots 1 = DNS, 2 = Telemetry (slot 0 unused/host) */

#define X86_R3_STATE_EMPTY   0u
#define X86_R3_STATE_READY   1u
#define X86_R3_STATE_RUNNING 2u
#define X86_R3_STATE_EXITED  3u

/* Exact SiloNet.Crossbar ring arena offsets */
#define X86_XB_RING_MAGIC       0x53584252u
#define X86_XB_RING_SLOTS       64u
#define X86_XB_RING_HDR_BYTES   4096u
#define X86_XB_SLOT_STRIDE      2048u
#define X86_XB_RING_ALLOC_STR   0x024000u
#define X86_XB_PAIR_BYTES       0x048000u
#define X86_XB_DNS_RX_OFF       0x048000u
#define X86_XB_DNS_TX_OFF       0x06C000u
#define X86_XB_MON_RX_OFF       0x090000u
#define X86_XB_MON_TX_OFF       0x0B4000u
#define X86_XB_ARENA_USED       0x0D8000u

/* Layout inside the 4 MiB Ring-3 arena (`r3_arena_pa`) */
#define X86_R3_SENTINEL_OFF     0x0D8000ULL /* 4 KiB Core 0 supervisor-only NAT sentinel */
#define X86_R3_APP1_BASE_OFF    0x100000ULL /* 1 MiB App 1 (DNS on Core 1) */
#define X86_R3_APP2_BASE_OFF    0x200000ULL /* 1 MiB App 2 (Telemetry on Core 2) */
#define X86_R3_APP_SPAN         0x100000ULL
#define X86_R3_APP_STACK_TOP    0x0FF000ULL /* top of usable stack inside 1 MiB */
#define X86_R3_APP_STACK_SIZE   0x010000ULL /* 64 KiB RW/NX stack */
#define X86_R3_PT_POOL_OFF      0x300000ULL /* 1 MiB (256 x 4 KiB) page-table pool */
#define X86_R3_PT_POOL_SIZE     0x100000ULL

/* Selectors in per-CPU GDT */
#define X86_SEL_KCODE 0x08u
#define X86_SEL_KDATA 0x10u
#define X86_SEL_UDATA 0x1Bu /* 0x18 | RPL 3 */
#define X86_SEL_UCODE 0x23u /* 0x20 | RPL 3 */
#define X86_SEL_TSS   0x28u

typedef struct {
    volatile uint64_t state;
    volatile uint64_t exit_code;
    volatile uint64_t fault_vec;
    volatile uint64_t fault_cr2;
    volatile uint64_t fault_rip;
    volatile uint64_t fault_err;
    volatile uint64_t fault_core;
    volatile uint64_t dispatches;
    uint64_t app_id;
    uint64_t assigned_cpu;
    uint64_t pcid;
    uint64_t app_base;
    uint64_t app_span;
    uint64_t ring_base;
    uint64_t ring_span;
    uint64_t sentinel_pa;
    uint64_t pml4_pa;
    uint64_t pt_base_pa; /* dedicated 16-page PT slice for this app */
    uint64_t pt_used;
    uint64_t rx_end;
    uint64_t ro_end;
    uint64_t rw_end;
    uint64_t entry_off;
    /* Last audit results */
    uint64_t audit_ok;
    uint64_t audit_user_pages;
    uint64_t audit_rwx_pages;
    uint64_t audit_huge_user;
    uint64_t audit_bad_pa;
    uint64_t audit_sentinel_mapped;
    uint64_t audit_shared_rw;
} x86_r3_app_slot_t;

typedef struct {
    uint64_t r15, r14, r13, r12, r11, r10, r9, r8;
    uint64_t rdi, rsi, rbp, rdx, rcx, rbx, rax;
    uint64_t vec, err;
    uint64_t rip, cs, rflags, rsp, ss;
} x86_trap_frame_t;

typedef struct {
    uint64_t rbx, rbp, rdi, rsi, r12, r13, r14, r15, rsp, rip;
} x86_saved_ctx_t;

typedef struct {
    uint64_t cr3;
    uint64_t rip;
    uint64_t rsp;
    uint64_t rdi;
    uint64_t rsi;
    uint64_t rdx;
    uint64_t rcx;
} x86_r3_entry_regs_t;

#endif /* SILO_X86_SMP_RING3_H */
