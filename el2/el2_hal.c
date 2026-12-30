/* Minimal Freestanding ARM64 EL2 Hardware Abstraction Layer
 *
 * Bridges pixel_boot.S + hardware MMIO/caches/Stage-2/GICv3/CNTHP/SMP/kexec to
 * Pure Lean 4 EL2 (`SiloEl2Core` compiled with lean4-stack-v4).
 */
#include <stdint.h>
#include <stddef.h>
#include "lean/lean.h"

extern uint8_t _image_end[];

/* From pixel_boot.S */
extern uint64_t el2_enable_dit(void);
extern void     el2_enable_mmu_caches(uint64_t l1_phys, uint64_t tcr_el2);
extern void     el2_dcache_clean_range(uint64_t start, uint64_t size);
extern void     el2_dcache_civac_range(uint64_t start, uint64_t size);
extern void     el2_install_stage2(uint64_t vttbr, uint64_t vtcr);
extern void     el2_tlbi_vmid(uint64_t vttbr);
extern void     el2_enter_el1(uint64_t entry, uint64_t sp_el1, uint64_t a0,
                              uint64_t a1, uint64_t a2, uint64_t a3);
extern uint64_t el2_call_el1(void * ctx, uint64_t entry, uint64_t sp_el1,
                             uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);
extern uint64_t el2_call_vcpu(void * ctx, void * vcpu);
extern void     el2_return_from_el1(void * ctx, uint64_t ret_val) __attribute__((noreturn));
extern uint64_t el2_psci_call(uint64_t fid, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t use_hvc);
extern uint64_t el2_smc4_raw(uint64_t fid, uint64_t a1, uint64_t a2, uint64_t a3);
extern uint32_t el2_probe_read32(uint64_t addr);
extern uint32_t el2_probe_write32(uint64_t addr, uint32_t val);
extern void     el2_smc8_raw(uint64_t * regs);
extern void     el2_psci_system_off(void) __attribute__((noreturn));
extern void     el2_kexec_trampoline(void);
extern void     el2_kexec_trampoline_end(void);
extern void     el2_idle_wait(uint64_t ticks);
extern void     el2_wfi_wait(void);
extern void     el2_hyp_lock(void);
extern void     el2_hyp_unlock(void);
extern uint64_t el2_secondary_entry_pa(void);
extern uint64_t el2_read_isar2(void);
extern uint64_t el2_read_mpidr_el1(void);
extern uint64_t el2_read_icc_sre_el2(void);
extern uint64_t el2_enable_icc_sre_el2(void);
extern uint64_t el2_read_icc_pmr_el1(void);
extern void     el2_write_icc_pmr_el1(uint64_t v);
extern uint64_t el2_read_icc_igrpen1_el1(void);
extern void     el2_write_icc_igrpen1_el1(uint64_t v);
extern uint64_t el2_read_icc_hppir1_el1(void);
extern uint64_t el2_read_cnthp_ctl(void);
extern void     el2_write_cnthp_ctl(uint64_t v);
extern void     el2_write_cnthp_cval(uint64_t v);
extern void     el2_spin_wait(uint64_t ticks);
extern void     el2_wfet_wait(uint64_t ticks);
extern void     el2_wfi_once(void);
extern void     el2_wfit_once(uint64_t vct_deadline);
extern void     el2_fatal_halt(void) __attribute__((noreturn));
extern uint64_t el2_read_hcr_el2(void);
extern void     el2_write_hcr_el2(uint64_t v);
extern uint64_t el2_read_daif(void);
extern void     el2_write_daif(uint64_t v);
extern uint64_t el2_read_cntvct(void);

/* Pure-Lean EL2 entrypoints (compiled from SiloEl2.Core or SiloBpiR4.Core via Lake) */
#ifndef SILO_EL2_INIT_FN
#define SILO_EL2_INIT_FN initialize_silo_SiloEl2_Core
#endif
extern lean_object * SILO_EL2_INIT_FN(uint8_t builtin);
extern void          silo_el2_lean_main(uint64_t fdt_pa, uint64_t runtime_base);
extern void          silo_el2_lean_trap(uint64_t tf_pa, uint64_t esr, uint64_t far);

/* Weak hooks implemented by SiloEl2.Stage2 / SiloEl2.Scheduler when linked */
__attribute__((weak)) void    silo_el2_apply_guest_wx(uint64_t entry_pa) { (void)entry_pa; }
__attribute__((weak)) void    silo_el2_lean_irq(uint64_t tf_pa, uint64_t intid) { (void)tf_pa; (void)intid; }
__attribute__((weak)) void    silo_el2_secondary_init(uint64_t cpu_id) { (void)cpu_id; }
__attribute__((weak)) int64_t silo_el2_secondary_schedule(uint64_t cpu_id) { (void)cpu_id; return -2; }

/* Static 4 KiB-aligned page tables, Multi-VMID Stage-2 L1/L2/L3 pools, and vCPU contexts */
#define EL2_MAX_VMIDS   8u
#define EL2_S2_L2_POOL  16u
#define EL2_S2_L3_POOL  256u
#define EL2_MAX_VCPUS   8u

static uint64_t g_el2_mmu_l1[512]                __attribute__((aligned(4096)));
static uint64_t g_el2_mmu_l2_gb3[512]            __attribute__((aligned(4096)));
static uint64_t g_s2_l1_pool[EL2_MAX_VMIDS][512] __attribute__((aligned(4096)));
static uint64_t g_s2_l2_pool[EL2_S2_L2_POOL][512] __attribute__((aligned(4096)));
static uint64_t g_s2_l3_pool[EL2_S2_L3_POOL][512] __attribute__((aligned(4096)));
static uint8_t  g_el2_heap[4194304]              __attribute__((aligned(16)));
static uint8_t  g_el2_scratch[32768]             __attribute__((aligned(4096)));
static uint8_t  g_usb_dma_arena[16384]           __attribute__((aligned(4096)));

struct el2_el1_ret_ctx {
    uint64_t x19_to_x28[10];
    uint64_t fp;
    uint64_t lr;
    uint64_t sp;
    uint64_t active;
};

struct el2_vcpu_ctx {
    uint64_t x[31];       /* 0x000 .. 0x0F0 */
    uint64_t elr_el2;     /* 0x0F8 */
    uint64_t spsr_el2;    /* 0x100 */
    uint64_t sp_el1;      /* 0x108 */
    uint64_t cptr_el2;    /* 0x110 */
    uint64_t vttbr_el2;   /* 0x118 */
    uint64_t vmid;        /* 0x120 */
    uint64_t cpacr_el1;   /* 0x128 */
    uint64_t sctlr_el1;   /* 0x130 */
    uint64_t hcr_el2;     /* 0x138 */
    uint64_t sp_el0;      /* 0x140 */
    uint64_t tpidr_el1;   /* 0x148 */
    uint64_t state;       /* 0x150 */
    uint64_t core_id;     /* 0x158 */
    uint64_t wake_tick;   /* 0x160 */
    uint64_t exit_code;   /* 0x168 */
    uint64_t ticks_run;   /* 0x170 */
    uint64_t enable_neon; /* 0x178 */
    uint64_t vbar_el1;    /* 0x180 */
    uint64_t elr_el1;     /* 0x188 */
    uint64_t spsr_el1;    /* 0x190 */
    uint64_t esr_el1;     /* 0x198 */
    uint64_t far_el1;     /* 0x1A0 */
    uint64_t tpidr_el0;   /* 0x1A8 */
    uint64_t ich_lr0;     /* 0x1B0 */
    uint64_t ich_vmcr;    /* 0x1B8 */
    uint64_t ttbr0_el1;   /* 0x1C0 */
    uint64_t tcr_el1;     /* 0x1C8 */
    uint64_t mair_el1;    /* 0x1D0 */
    uint64_t rsvd_ctx;    /* 0x1D8 */
};

#define SILO_EL2_HAL_DEFINES_CTX_STRUCTS 1
#include "abi_layouts_check.h"

static struct el2_el1_ret_ctx g_el1_ret_ctx[4];
static struct el2_vcpu_ctx    g_el2_vcpu_ctx[EL2_MAX_VCPUS] __attribute__((aligned(64)));

static volatile uint64_t g_smp_enabled        = 0ULL;
static volatile uint64_t g_cpu_online[4]      = { 1ULL, 0ULL, 0ULL, 0ULL };
static volatile uint64_t g_sec_mmu_l1_pa      = 0ULL;
static volatile uint64_t g_sec_tcr_el2        = 0ULL;
static volatile uint64_t g_sec_vtcr_el2       = 0ULL;
static volatile uint64_t g_timer_irq_count[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
static volatile uint64_t g_curr_irq_fired[4]  = { 0ULL, 0ULL, 0ULL, 0ULL };

static inline uint64_t read_cpu_id(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, tpidr_el2" : "=r"(v));
    return v;
}

#ifndef LEAN_SILICON_NATIVE_HAL
__attribute__((weak)) void el2_hyp_unlock_if_smp(void) {
    if (__atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE) != 0ULL) {
        el2_hyp_unlock();
    }
}

__attribute__((weak)) void el2_hyp_lock_if_smp(void) {
    if (__atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE) != 0ULL) {
        el2_hyp_lock();
    }
}
#endif /* !LEAN_SILICON_NATIVE_HAL */

/* ----------------------------------------------------------------------------
 * Volatile MMIO / RAM Read-Write Primitives (ERASED BaseIO ABI)
 * ---------------------------------------------------------------------------- */

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT uint8_t el2_hal_rd8(uint64_t pa) {
    return *(volatile const uint8_t *)(uintptr_t)pa;
}
LEAN_EXPORT uint16_t el2_hal_rd16(uint64_t pa) {
    return *(volatile const uint16_t *)(uintptr_t)pa;
}
LEAN_EXPORT uint32_t el2_hal_rd32(uint64_t pa) {
    return *(volatile const uint32_t *)(uintptr_t)pa;
}
LEAN_EXPORT uint64_t el2_hal_rd64(uint64_t pa) {
    return *(volatile const uint64_t *)(uintptr_t)pa;
}

LEAN_EXPORT lean_object * el2_hal_wr8(uint64_t pa, uint8_t v) {
    *(volatile uint8_t *)(uintptr_t)pa = v;
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_wr16(uint64_t pa, uint16_t v) {
    *(volatile uint16_t *)(uintptr_t)pa = v;
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_wr32(uint64_t pa, uint32_t v) {
    *(volatile uint32_t *)(uintptr_t)pa = v;
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_wr64(uint64_t pa, uint64_t v) {
    *(volatile uint64_t *)(uintptr_t)pa = v;
    return lean_box(0);
}

/* ----------------------------------------------------------------------------
 * Bulk ByteArray <-> Physical RAM Transfers & Zero/Move
 * ---------------------------------------------------------------------------- */

LEAN_EXPORT lean_object * el2_hal_read_bytes(uint64_t pa, uint32_t len) {
    lean_obj_res arr = lean_alloc_sarray(1u, (size_t)len, (size_t)len);
    const volatile uint8_t * src = (const volatile uint8_t *)(uintptr_t)pa;
    uint8_t * dst = lean_sarray_cptr(arr);
    uint32_t i = 0u;
    if (((pa & 7ULL) == 0ULL) && (((uintptr_t)dst & 7ULL) == 0ULL)) {
        const volatile uint64_t * s64 = (const volatile uint64_t *)(uintptr_t)pa;
        uint64_t * d64 = (uint64_t *)dst;
        uint32_t n64 = len >> 3;
        for (uint32_t k = 0u; k < n64; k++) d64[k] = s64[k];
        i = n64 << 3;
    } else if (((pa & 3ULL) == 0ULL) && (((uintptr_t)dst & 3ULL) == 0ULL)) {
        const volatile uint32_t * s32 = (const volatile uint32_t *)(uintptr_t)pa;
        uint32_t * d32 = (uint32_t *)dst;
        uint32_t n32 = len >> 2;
        for (uint32_t k = 0u; k < n32; k++) d32[k] = s32[k];
        i = n32 << 2;
    }
    for (; i < len; i++) {
        dst[i] = src[i];
    }
    return arr;
}

LEAN_EXPORT lean_object * el2_hal_write_bytes(uint64_t pa, b_lean_obj_arg ba, uint32_t off, uint32_t len) {
    volatile uint8_t * dst = (volatile uint8_t *)(uintptr_t)pa;
    const uint8_t * base = lean_sarray_cptr((lean_object *)ba);
    size_t sz = lean_sarray_size(ba);
    if ((size_t)off <= sz && (size_t)len <= sz - (size_t)off) {
        const uint8_t * src = base + (size_t)off;
        uint32_t i = 0u;
        if (((pa & 7ULL) == 0ULL) && (((uintptr_t)src & 7ULL) == 0ULL)) {
            volatile uint64_t * d64 = (volatile uint64_t *)(uintptr_t)pa;
            const uint64_t * s64 = (const uint64_t *)src;
            uint32_t n64 = len >> 3;
            for (uint32_t k = 0u; k < n64; k++) d64[k] = s64[k];
            i = n64 << 3;
        } else if (((pa & 3ULL) == 0ULL) && (((uintptr_t)src & 3ULL) == 0ULL)) {
            volatile uint32_t * d32 = (volatile uint32_t *)(uintptr_t)pa;
            const uint32_t * s32 = (const uint32_t *)src;
            uint32_t n32 = len >> 2;
            for (uint32_t k = 0u; k < n32; k++) d32[k] = s32[k];
            i = n32 << 2;
        }
        for (; i < len; i++) {
            dst[i] = src[i];
        }
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * el2_hal_memzero(uint64_t pa, uint64_t len) {
    uint64_t i = 0ULL;
    if ((pa & 7ULL) == 0ULL)
        for (; i + 8ULL <= len; i += 8ULL) *(volatile uint64_t *)(uintptr_t)(pa + i) = 0ULL;
    for (; i < len; i++) *(volatile uint8_t *)(uintptr_t)(pa + i) = 0u;
    return lean_box(0);
}

LEAN_EXPORT lean_object * el2_hal_memmove(uint64_t dst, uint64_t src, uint64_t len) {
    uint64_t i = 0ULL;
    if (dst == src || len == 0ULL) return lean_box(0);
    if (dst < src || (dst - src >= len)) {
        uint8_t * d = (uint8_t *)(uintptr_t)dst;
        const uint8_t * s = (const uint8_t *)(uintptr_t)src;
        if (len >= 16ULL && (dst > src || (src - dst >= 8ULL))) {
            while (((uintptr_t)d & 7ULL) != 0ULL) {
                *d++ = *s++;
                len--;
            }
            uint64_t shift = (uint64_t)((uintptr_t)s & 7ULL);
            if (shift == 0ULL) {
                uint64_t * d64 = (uint64_t *)d;
                const uint64_t * s64 = (const uint64_t *)s;
                uint64_t n64 = len >> 3;
                uint64_t k = 0ULL;
                for (; k + 4ULL <= n64; k += 4ULL) {
                    uint64_t a0 = s64[k];
                    uint64_t a1 = s64[k + 1ULL];
                    uint64_t a2 = s64[k + 2ULL];
                    uint64_t a3 = s64[k + 3ULL];
                    d64[k]        = a0;
                    d64[k + 1ULL] = a1;
                    d64[k + 2ULL] = a2;
                    d64[k + 3ULL] = a3;
                }
                for (; k < n64; k++) d64[k] = s64[k];
                uint64_t done = n64 << 3;
                d += done;
                s += done;
                len -= done;
            } else {
                /* Shift-combine two aligned 64-bit reads into one aligned 64-bit write (4x unrolled
                   for Cortex-A73 DRAM MLP): zero unaligned accesses, full 64-bit throughput. */
                uint64_t * d64 = (uint64_t *)d;
                const uint64_t * s64 = (const uint64_t *)((uintptr_t)s & ~7ULL);
                uint32_t rsh = (uint32_t)(shift << 3);
                uint32_t lsh = 64u - rsh;
                uint64_t n64 = len >> 3;
                uint64_t prev = s64[0];
                uint64_t k = 0ULL;
                for (; k + 4ULL <= n64; k += 4ULL) {
                    uint64_t n1 = s64[k + 1ULL];
                    uint64_t n2 = s64[k + 2ULL];
                    uint64_t n3 = s64[k + 3ULL];
                    uint64_t n4 = s64[k + 4ULL];
                    d64[k]        = (prev >> rsh) | (n1 << lsh);
                    d64[k + 1ULL] = (n1   >> rsh) | (n2 << lsh);
                    d64[k + 2ULL] = (n2   >> rsh) | (n3 << lsh);
                    d64[k + 3ULL] = (n3   >> rsh) | (n4 << lsh);
                    prev = n4;
                }
                for (; k < n64; k++) {
                    uint64_t next = s64[k + 1ULL];
                    d64[k] = (prev >> rsh) | (next << lsh);
                    prev = next;
                }
                uint64_t done = n64 << 3;
                d += done;
                s += done;
                len -= done;
            }
        }
        for (i = 0ULL; i < len; i++) d[i] = s[i];
    } else {
        for (i = len; i > 0ULL; i--) ((uint8_t *)(uintptr_t)dst)[i - 1ULL] = ((const uint8_t *)(uintptr_t)src)[i - 1ULL];
    }
    return lean_box(0);
}

LEAN_EXPORT uint64_t el2_hal_fnv1a64(uint64_t pa, uint64_t len) {
    const uint8_t * p = (const uint8_t *)(uintptr_t)pa;
    uint64_t h = 14695981039346656037ULL;
    const uint64_t prime = 1099511628211ULL;
    while (len > 0ULL && (((uintptr_t)p & 7ULL) != 0ULL)) {
        h ^= (uint64_t)(*p++);
        h *= prime;
        len--;
    }
    while (len >= 8ULL) {
        uint64_t w = *(const uint64_t *)p;
        h ^= (w & 0xFFULL);         h *= prime;
        h ^= ((w >> 8)  & 0xFFULL); h *= prime;
        h ^= ((w >> 16) & 0xFFULL); h *= prime;
        h ^= ((w >> 24) & 0xFFULL); h *= prime;
        h ^= ((w >> 32) & 0xFFULL); h *= prime;
        h ^= ((w >> 40) & 0xFFULL); h *= prime;
        h ^= ((w >> 48) & 0xFFULL); h *= prime;
        h ^= (w >> 56);             h *= prime;
        p += 8ULL;
        len -= 8ULL;
    }
    while (len > 0ULL) {
        h ^= (uint64_t)(*p++);
        h *= prime;
        len--;
    }
    return h;
}
#endif /* !LEAN_SILICON_NATIVE_HAL */

/* ----------------------------------------------------------------------------
 * Static Page-Table Base PAs, Multi-VMID Pools & vCPU Telemetry
 * ---------------------------------------------------------------------------- */

LEAN_EXPORT uint64_t el2_hal_mmu_l1_pa(void)       { return (uint64_t)(uintptr_t)g_el2_mmu_l1; }
LEAN_EXPORT uint64_t el2_hal_mmu_l2_gb3_pa(void)   { return (uint64_t)(uintptr_t)g_el2_mmu_l2_gb3; }
LEAN_EXPORT uint64_t el2_hal_s2_l1_pa(void)        { return (uint64_t)(uintptr_t)g_s2_l1_pool[0]; }
LEAN_EXPORT uint64_t el2_hal_s2_l2_pa(void)        { return (uint64_t)(uintptr_t)g_s2_l2_pool[0]; }
LEAN_EXPORT uint64_t el2_hal_s2_l1_base_pa(void)   { return (uint64_t)(uintptr_t)g_s2_l1_pool; }
LEAN_EXPORT uint64_t el2_hal_s2_l2_pool_pa(void)   { return (uint64_t)(uintptr_t)g_s2_l2_pool; }
LEAN_EXPORT uint64_t el2_hal_s2_l3_pool_pa(void)   { return (uint64_t)(uintptr_t)g_s2_l3_pool; }
LEAN_EXPORT uint64_t el2_hal_vcpu_ctx_pa(void)     { return (uint64_t)(uintptr_t)g_el2_vcpu_ctx; }
LEAN_EXPORT uint64_t el2_hal_vcpu_ctx_stride(void) { return (uint64_t)sizeof(struct el2_vcpu_ctx); }
LEAN_EXPORT uint64_t el2_hal_ret_ctx_active(void)  { return g_el1_ret_ctx[read_cpu_id() & 3ULL].active; }
#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT uint64_t el2_hal_heap_live(void)       { return (uint64_t)ln_uk_heap_live_bytes(); }
LEAN_EXPORT uint64_t el2_hal_heap_peak(void)       { return (uint64_t)ln_uk_heap_peak_bytes(); }
#endif
LEAN_EXPORT uint64_t el2_hal_scratch_pa(void)      { return (uint64_t)(uintptr_t)g_el2_scratch; }
LEAN_EXPORT uint64_t el2_hal_usb_dma_pa(void)      { return (uint64_t)(uintptr_t)g_usb_dma_arena; }

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT uint64_t el2_hal_smc4(uint64_t fid, uint64_t a1, uint64_t a2, uint64_t a3) {
    return el2_smc4_raw(fid, a1, a2, a3);
}
LEAN_EXPORT uint32_t el2_hal_probe_rd32(uint64_t pa) { return el2_probe_read32(pa); }
LEAN_EXPORT uint32_t el2_hal_probe_wr32(uint64_t pa, uint32_t v) { return el2_probe_write32(pa, v); }
LEAN_EXPORT uint64_t el2_hal_smc8(uint64_t pa) { el2_smc8_raw((uint64_t *)(uintptr_t)pa); return *(volatile uint64_t *)(uintptr_t)pa; }
LEAN_EXPORT uint64_t el2_hal_psci_call(uint64_t fid, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t use_hvc) {
    return el2_psci_call(fid, a1, a2, a3, use_hvc);
}
#endif

/* ----------------------------------------------------------------------------
 * System Registers, Cache/Memory Barriers, SMP Lock, GICv3 & CNTHP
 * ---------------------------------------------------------------------------- */

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT uint64_t el2_hal_cntpct(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, cntpct_el0" : "=r"(v));
    return v;
}

LEAN_EXPORT uint64_t el2_hal_cntfrq(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, cntfrq_el0" : "=r"(v));
    return v ? v : 24576000ULL;
}

LEAN_EXPORT uint64_t el2_hal_mmfr0(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, id_aa64mmfr0_el1" : "=r"(v));
    return v;
}

LEAN_EXPORT uint64_t el2_hal_pfr0(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, id_aa64pfr0_el1" : "=r"(v));
    return v;
}

LEAN_EXPORT uint64_t el2_hal_mpidr(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, mpidr_el1" : "=r"(v));
    return v;
}

LEAN_EXPORT uint64_t el2_hal_current_el(void) {
    uint64_t v = 0ULL;
    __asm__ __volatile__("mrs %0, CurrentEL" : "=r"(v));
    return (v >> 2) & 3ULL;
}
#else
extern uint64_t el2_hal_cntpct(void);
extern uint64_t el2_hal_cntfrq(void);
#endif

LEAN_EXPORT uint64_t el2_hal_cpu_id(void) {
    return read_cpu_id() & 3ULL;
}

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT lean_object * el2_hal_idle_wait(uint64_t t) {
    uint64_t smp = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
    if (smp) el2_hyp_unlock();
    el2_idle_wait(t);
    if (smp) el2_hyp_lock();
    return lean_box(0);
}

LEAN_EXPORT lean_object * el2_hal_wfi_wait(void) {
    uint64_t smp = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
    if (smp) el2_hyp_unlock();
    el2_wfi_wait();
    if (smp) el2_hyp_lock();
    return lean_box(0);
}
LEAN_EXPORT uint64_t el2_hal_read_isar2(void) { return el2_read_isar2(); }
LEAN_EXPORT uint64_t el2_hal_read_icc_sre_el2(void) { return el2_read_icc_sre_el2(); }
LEAN_EXPORT lean_object * el2_hal_spin_wait(uint64_t t) {
    uint64_t smp = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
    if (smp) el2_hyp_unlock();
    el2_spin_wait(t);
    if (smp) el2_hyp_lock();
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_wfet_wait(uint64_t t) {
    uint64_t smp = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
    if (smp) el2_hyp_unlock();
    el2_wfet_wait(t);
    if (smp) el2_hyp_lock();
    return lean_box(0);
}

/* ----------------------------------------------------------------------------
 * CNTHP_EL2 + GICv3 PPI 26 Wake-up Timer & PSCI CPU_SUSPEND (0xC4000001)
 * (Ported to pure Lean in SiloEl2/Gicv3.lean; retained here only for Clang fallback)
 * ---------------------------------------------------------------------------- */

#define GICD_BASE_TENSOR 0x10400000ULL
#define GICR_BASE_TENSOR 0x10440000ULL
#define GICD_BASE_QEMU   0x08000000ULL
#define GICR_BASE_QEMU   0x080A0000ULL
#define GICR_STRIDE      0x00020000ULL
#define GIC_PPI_CNTHP    26u
#define GIC_PPI_MASK     (1u << GIC_PPI_CNTHP)
#define PROBE_FAULT      0xDEADFA17u
#define PSCI_FEATURES_ID 0x8400000AULL
#define PSCI_SUSPEND_ID  0xC4000001ULL

static int32_t  g_wfi_verified = 0;       /* 0=untested, 1=verified, -1=unavailable */
static uint32_t g_wfi_need_gicd_en = 0u;  /* 1 only if GICD EnableGrp1A needed for PPI 26 */
static uint64_t g_wfi_count = 0ULL;
static uint64_t g_wfi_last_diag = 0ULL;
static uint64_t g_psci_count = 0ULL;
static uint64_t g_psci_last_ret = 0ULL;
static uint64_t g_psci_feat_cached = 0xFFFFFFFFFFFFFFFFULL;
static uint64_t g_psci_feat_probed = 0ULL;
static uint64_t g_gicr_found_pa = 0ULL;

struct gic_timer_save {
    uint64_t gicd_base;
    uint64_t gicr_base;
    uint64_t sgi_base;
    uint32_t orig_gicd_ctlr;
    uint32_t gicd_modified;
    uint32_t orig_igroup0;
    uint32_t orig_igmod0;
    uint32_t igmod_valid;
    uint32_t orig_iprio_w;
    uint32_t orig_isen0;
    uint64_t orig_pmr;
    uint64_t orig_igrp1;
    uint64_t orig_cnthp_ctl;
    uint64_t orig_hcr_el2;
    uint64_t orig_daif;
    uint32_t hcr_modified;
};

static uint64_t el2_gic_find_self_gicr(uint64_t gicr_start) {
    if (g_gicr_found_pa != 0ULL) return g_gicr_found_pa;
    uint64_t mpidr = el2_read_mpidr_el1();
    uint32_t my_aff = (uint32_t)((mpidr & 0x00FFFFFFULL) | ((mpidr >> 8) & 0xFF000000ULL));
    uint64_t base = gicr_start;
    for (uint32_t i = 0u; i < 16u; i++) {
        uint32_t pidr2 = el2_probe_read32(base + 0xFFE8ULL);
        if (pidr2 == PROBE_FAULT) return 0ULL;
        uint32_t arch = (pidr2 >> 4) & 0xFu;
        if (arch < 3u || arch > 4u) return 0ULL;
        uint32_t typer_lo = el2_probe_read32(base + 0x0008ULL);
        uint32_t typer_hi = el2_probe_read32(base + 0x000CULL);
        if (typer_lo == PROBE_FAULT || typer_hi == PROBE_FAULT) return 0ULL;
        if (typer_hi == my_aff) {
            g_gicr_found_pa = base;
            return base;
        }
        if ((typer_lo & (1u << 4)) != 0u) break; /* Last bit */
        base += ((typer_lo & (1u << 1)) != 0u) ? 0x00040000ULL : GICR_STRIDE; /* VLPIS -> 256 KiB */
    }
    return 0ULL;
}

static uint32_t el2_gic_cnthp_selfcheck(const struct gic_timer_save * s, uint32_t * out_istat, uint32_t * out_ispend) {
    uint64_t now = el2_hal_cntpct();
    el2_write_cnthp_cval(now + 1ULL);
    el2_write_cnthp_ctl(1ULL);
    __asm__ __volatile__("dsb sy\n isb" ::: "memory");
    uint32_t istat = 0u;
    for (uint32_t i = 0u; i < 4096u; i++) {
        if ((el2_read_cnthp_ctl() & 4ULL) != 0ULL) { istat = 1u; break; }
    }
    uint32_t hppir = 0x3FFu;
    uint32_t ispend = 0u;
    if (istat) {
        for (uint32_t i = 0u; i < 512u; i++) {
            hppir = (uint32_t)(el2_read_icc_hppir1_el1() & 0xFFFFFFULL);
            ispend = el2_probe_read32(s->sgi_base + 0x0200ULL);
            if (hppir == GIC_PPI_CNTHP) break;
        }
    }
    el2_write_cnthp_ctl(0ULL);
    (void)el2_probe_write32(s->sgi_base + 0x0280ULL, GIC_PPI_MASK);
    *out_istat = istat;
    *out_ispend = ispend;
    return hppir;
}

static uint64_t el2_gic_timer_prepare(uint8_t is_qemu, struct gic_timer_save * s) {
    s->gicd_base = is_qemu ? GICD_BASE_QEMU : GICD_BASE_TENSOR;
    uint64_t gicr_start = is_qemu ? GICR_BASE_QEMU : GICR_BASE_TENSOR;
    s->gicr_base = 0ULL;
    s->sgi_base = 0ULL;
    s->gicd_modified = 0u;
    s->igmod_valid = 0u;
    s->hcr_modified = 0u;
    s->orig_hcr_el2 = 0ULL;
    s->orig_daif = 0ULL;

    uint32_t gicd_ctlr = el2_probe_read32(s->gicd_base + 0x0000ULL);
    if (gicd_ctlr == PROBE_FAULT) return 0x12ULL;
    s->orig_gicd_ctlr = gicd_ctlr;

    uint64_t gicr = el2_gic_find_self_gicr(gicr_start);
    if (gicr == 0ULL) return 0x10ULL;
    s->gicr_base = gicr;
    s->sgi_base = gicr + 0x10000ULL;

    uint32_t waker = el2_probe_read32(gicr + 0x0014ULL);
    if (waker == PROBE_FAULT) return 0x13ULL;
    if ((waker & 2u) != 0u) {
        if (el2_probe_write32(gicr + 0x0014ULL, waker & ~2u) != 0u) return 0x13ULL;
        uint32_t ok = 0u;
        for (uint32_t i = 0u; i < 10000u; i++) {
            uint32_t w = el2_probe_read32(gicr + 0x0014ULL);
            if (w == PROBE_FAULT) return 0x13ULL;
            if ((w & 4u) == 0u) { ok = 1u; break; }
        }
        if (!ok) return 0x13ULL;
    }

    uint64_t sre = el2_enable_icc_sre_el2();
    if ((sre & 1ULL) == 0ULL) return 0x14ULL;

    s->orig_cnthp_ctl = el2_read_cnthp_ctl();
    s->orig_pmr = el2_read_icc_pmr_el1();
    s->orig_igrp1 = el2_read_icc_igrpen1_el1();

    s->orig_igroup0 = el2_probe_read32(s->sgi_base + 0x0080ULL);
    s->orig_iprio_w = el2_probe_read32(s->sgi_base + 0x0418ULL);
    s->orig_isen0   = el2_probe_read32(s->sgi_base + 0x0100ULL);
    if (s->orig_igroup0 == PROBE_FAULT || s->orig_iprio_w == PROBE_FAULT || s->orig_isen0 == PROBE_FAULT) {
        return 0x15ULL;
    }
    uint32_t igmod = el2_probe_read32(s->sgi_base + 0x0D00ULL);
    if (igmod != PROBE_FAULT) {
        s->orig_igmod0 = igmod;
        s->igmod_valid = 1u;
    }

    el2_write_cnthp_ctl(0ULL);
    /* Mask stale ABL PPIs/SGIs (e.g. PPI 30 CNTP_EL0 left pending at priority 0x00)
     * during our sleep window so ONLY PPI 26 (CNTHP_EL2) can wake WFI/PSCI! */
    uint32_t other_en = s->orig_isen0 & ~GIC_PPI_MASK;
    if (other_en != 0u) {
        (void)el2_probe_write32(s->sgi_base + 0x0180ULL, other_en); /* GICR_ICENABLER0 */
    }
    /* Configure PPI 26 as Non-secure Group 1, priority 0x20, enabled */
    (void)el2_probe_write32(s->sgi_base + 0x0080ULL, s->orig_igroup0 | GIC_PPI_MASK);
    if (s->igmod_valid && (s->orig_igmod0 & GIC_PPI_MASK) != 0u) {
        (void)el2_probe_write32(s->sgi_base + 0x0D00ULL, s->orig_igmod0 & ~GIC_PPI_MASK);
    }
    uint32_t new_prio = (s->orig_iprio_w & 0xFF00FFFFu) | 0x00200000u;
    (void)el2_probe_write32(s->sgi_base + 0x0418ULL, new_prio);
    (void)el2_probe_write32(s->sgi_base + 0x0280ULL, GIC_PPI_MASK); /* clear stale pending */
    (void)el2_probe_write32(s->sgi_base + 0x0100ULL, GIC_PPI_MASK); /* enable PPI 26 */

    /* Leave GICD_CTLR untouched by default so stale ABL SPIs cannot wake WFI/PSCI;
     * only enable GICD Group 1 NS if previously proved necessary for PPI 26. */
    if (g_wfi_need_gicd_en != 0u && (gicd_ctlr & 0x2u) == 0u) {
        if (el2_probe_write32(s->gicd_base + 0x0000ULL, gicd_ctlr | 0x2u) == 0u) {
            s->gicd_modified = 1u;
        }
    }
    el2_write_icc_pmr_el1(0xFFULL);
    el2_write_icc_igrpen1_el1(1ULL);
    /* Architecturally at Non-Secure EL2, physical Group 1 NS IRQs only wake EL2 WFI
     * when targeted to EL2 (HCR_EL2.IMO == 1). Keep DAIF.I/F masked so WFI wakes cleanly
     * to the next instruction without jumping into el2_unexpected_irq! */
    s->orig_daif = el2_read_daif();
    el2_write_daif(s->orig_daif | 0xC0ULL); /* mask I (bit 7) + F (bit 6) */
    s->orig_hcr_el2 = el2_read_hcr_el2();
    if ((s->orig_hcr_el2 & (1ULL << 4)) == 0ULL) {
        el2_write_hcr_el2(s->orig_hcr_el2 | (1ULL << 4)); /* HCR_EL2.IMO = 1 */
        s->hcr_modified = 1u;
    }
    __asm__ __volatile__("dsb sy\n isb" ::: "memory");

    /* One-time hardware self-check: verify CNTHP_EL2 PPI 26 reaches ICC_HPPIR1_EL1
     * before ever entering WFI or PSCI CPU_SUSPEND (prevents hang if GIC route blocked). */
    if (g_wfi_verified == 0) {
        uint32_t istat = 0u, ispend = 0u;
        uint32_t hppir = el2_gic_cnthp_selfcheck(s, &istat, &ispend);
        if (istat && hppir != GIC_PPI_CNTHP && (gicd_ctlr & 0x2u) == 0u) {
            /* Retry once with GICD Group 1 NS enabled if PPI needed GICD enable */
            if (el2_probe_write32(s->gicd_base + 0x0000ULL, gicd_ctlr | 0x2u) == 0u) {
                s->gicd_modified = 1u;
                __asm__ __volatile__("dsb sy\n isb" ::: "memory");
                hppir = el2_gic_cnthp_selfcheck(s, &istat, &ispend);
                if (istat && hppir == GIC_PPI_CNTHP) {
                    g_wfi_need_gicd_en = 1u;
                }
            }
        }
        uint32_t gd_now = el2_probe_read32(s->gicd_base + 0x0000ULL);
        g_wfi_last_diag = ((uint64_t)hppir & 0xFFFFULL) |
                          (((uint64_t)((ispend >> GIC_PPI_CNTHP) & 1u)) << 16) |
                          (((uint64_t)istat) << 17) |
                          (((uint64_t)(gd_now & 0xFFu)) << 24) |
                          (((uint64_t)(s->orig_gicd_ctlr & 0xFFu)) << 32);
        if (istat && hppir == GIC_PPI_CNTHP) {
            g_wfi_verified = 1;
        } else {
            g_wfi_verified = -1;
        }
    }
    if (g_wfi_verified < 0) return 0x20ULL;
    return 0ULL;
}

static void el2_gic_timer_restore(const struct gic_timer_save * s) {
    el2_write_cnthp_ctl(s->orig_cnthp_ctl);
    if (s->sgi_base != 0ULL) {
        (void)el2_probe_write32(s->sgi_base + 0x0280ULL, GIC_PPI_MASK);
        if ((s->orig_isen0 & GIC_PPI_MASK) == 0u) {
            (void)el2_probe_write32(s->sgi_base + 0x0180ULL, GIC_PPI_MASK); /* ICENABLER0 */
        }
        (void)el2_probe_write32(s->sgi_base + 0x0418ULL, s->orig_iprio_w);
        (void)el2_probe_write32(s->sgi_base + 0x0080ULL, s->orig_igroup0);
        if (s->igmod_valid && (s->orig_igmod0 & GIC_PPI_MASK) != 0u) {
            (void)el2_probe_write32(s->sgi_base + 0x0D00ULL, s->orig_igmod0);
        }
        uint32_t other_en = s->orig_isen0 & ~GIC_PPI_MASK;
        if (other_en != 0u) {
            (void)el2_probe_write32(s->sgi_base + 0x0100ULL, other_en); /* restore ABL PPIs/SGIs */
        }
    }
    el2_write_icc_igrpen1_el1(s->orig_igrp1);
    el2_write_icc_pmr_el1(s->orig_pmr);
    if (s->hcr_modified) {
        el2_write_hcr_el2(s->orig_hcr_el2);
    }
    if (s->orig_daif != 0ULL) {
        el2_write_daif(s->orig_daif);
    }
    if (s->gicd_modified) {
        (void)el2_probe_write32(s->gicd_base + 0x0000ULL, s->orig_gicd_ctlr);
    }
    __asm__ __volatile__("dsb sy\n isb" ::: "memory");
}

LEAN_EXPORT uint64_t el2_hal_wfi_timer_wait(uint8_t is_qemu, uint64_t ticks) {
    if (ticks == 0ULL) return 0ULL;
    struct gic_timer_save sv;
    uint64_t rc = el2_gic_timer_prepare(is_qemu, &sv);
    if (rc != 0ULL) {
        if (sv.sgi_base != 0ULL) el2_gic_timer_restore(&sv);
        return rc;
    }
    uint32_t has_wfxt = ((el2_read_isar2() & 0xFULL) >= 2ULL) ? 1u : 0u;
    uint64_t margin = el2_hal_cntfrq() / 100ULL; /* 10ms WFIT safety backstop beyond CNTHP deadline */
    if (margin == 0ULL) margin = 245760ULL;
    uint64_t start = el2_hal_cntpct();
    uint64_t deadline = start + ticks;
    for (uint32_t tries = 0u; tries < 16u; tries++) {
        uint64_t now = el2_hal_cntpct();
        if (now - start >= ticks) break;
        uint64_t rem = ticks - (now - start);
        el2_write_cnthp_cval(deadline);
        el2_write_cnthp_ctl(1ULL);
        if (has_wfxt != 0u) {
            uint64_t vnow = el2_read_cntvct();
            uint64_t vdl = vnow + rem + margin;
            if (vdl >= vnow) {
                el2_wfit_once(vdl);
            } else {
                el2_wfi_once();
            }
        } else {
            el2_wfi_once();
        }
        el2_write_cnthp_ctl(0ULL);
        (void)el2_probe_write32(sv.sgi_base + 0x0280ULL, GIC_PPI_MASK);
        g_wfi_count++;
    }
    el2_gic_timer_restore(&sv);
    uint64_t elapsed = el2_hal_cntpct() - start;
    if (elapsed < ticks) el2_wfet_wait(ticks - elapsed);
    return 0ULL;
}

static uint64_t el2_probe_psci_suspend_feat(void) {
    if (!g_psci_feat_probed) {
        g_psci_feat_cached = el2_psci_call(PSCI_FEATURES_ID, PSCI_SUSPEND_ID, 0ULL, 0ULL, 0ULL);
        g_psci_feat_probed = 1ULL;
    }
    return g_psci_feat_cached;
}

LEAN_EXPORT uint64_t el2_hal_psci_suspend_wait(uint8_t is_qemu, uint64_t ticks) {
    if (ticks == 0ULL) return 0ULL;
    uint64_t feat = el2_probe_psci_suspend_feat();
    if ((int64_t)feat < 0) return 0x30ULL; /* PSCI CPU_SUSPEND unsupported */

    struct gic_timer_save sv;
    uint64_t rc = el2_gic_timer_prepare(is_qemu, &sv);
    if (rc != 0ULL) {
        if (sv.sgi_base != 0ULL) el2_gic_timer_restore(&sv);
        return 0x31ULL; /* Refuse CPU_SUSPEND without verified wake timer */
    }
    uint64_t start = el2_hal_cntpct();
    uint64_t deadline = start + ticks;
    uint64_t ret = 0ULL;
    for (uint32_t tries = 0u; tries < 4u; tries++) {
        uint64_t now = el2_hal_cntpct();
        if (now - start >= ticks) break;
        el2_write_cnthp_cval(deadline);
        el2_write_cnthp_ctl(1ULL);
        __asm__ __volatile__("dsb sy\n isb" ::: "memory");

        /* StateType=0 (retention/standby) resumes cleanly at next instruction after SMC #0 */
        ret = el2_psci_call(PSCI_SUSPEND_ID, 0ULL, 0ULL, 0ULL, 0ULL);
        el2_write_cnthp_ctl(0ULL);
        (void)el2_probe_write32(sv.sgi_base + 0x0280ULL, GIC_PPI_MASK);
        g_psci_last_ret = ret;
        g_psci_count++;
        if (ret != 0ULL) break;
    }
    el2_gic_timer_restore(&sv);
    if (ret != 0ULL) return 0x32ULL;
    uint64_t elapsed = el2_hal_cntpct() - start;
    if (elapsed < ticks) el2_wfet_wait(ticks - elapsed);
    return 0ULL;
}

LEAN_EXPORT uint64_t el2_hal_gicv3_diag_word(uint8_t is_qemu, uint32_t idx) {
    uint64_t gicd = is_qemu ? GICD_BASE_QEMU : GICD_BASE_TENSOR;
    uint64_t gicr_start = is_qemu ? GICR_BASE_QEMU : GICR_BASE_TENSOR;
    uint64_t gicr = (g_gicr_found_pa != 0ULL) ? g_gicr_found_pa : gicr_start;
    switch (idx) {
    case 0u:  return (uint64_t)el2_probe_read32(gicd + 0x0000ULL);        /* GICD_CTLR */
    case 1u:  return (uint64_t)el2_probe_read32(gicd + 0x0004ULL);        /* GICD_TYPER */
    case 2u:  return (uint64_t)el2_probe_read32(gicr + 0x0008ULL);        /* GICR_TYPER lo */
    case 3u:  return (uint64_t)el2_probe_read32(gicr + 0x0014ULL);        /* GICR_WAKER */
    case 4u:  return (uint64_t)el2_probe_read32(gicr + 0xFFE8ULL);        /* GICR_PIDR2 */
    case 5u:  return (uint64_t)el2_probe_read32(gicr + 0x10080ULL);       /* GICR_IGROUPR0 */
    case 6u:  return (uint64_t)el2_probe_read32(gicr + 0x10100ULL);       /* GICR_ISENABLER0 */
    case 7u:  return el2_read_icc_sre_el2();
    case 8u:  return ((el2_read_icc_sre_el2() & 1ULL) != 0ULL) ? el2_read_icc_pmr_el1() : (uint64_t)PROBE_FAULT;
    case 9u:  return ((el2_read_icc_sre_el2() & 1ULL) != 0ULL) ? el2_read_icc_igrpen1_el1() : (uint64_t)PROBE_FAULT;
    case 10u: return ((el2_read_icc_sre_el2() & 1ULL) != 0ULL) ? el2_read_icc_hppir1_el1() : (uint64_t)PROBE_FAULT;
    case 11u: return (uint64_t)(int64_t)g_wfi_verified;
    case 12u: return g_wfi_last_diag;
    case 13u: return g_wfi_count;
    case 14u: return el2_probe_psci_suspend_feat();
    case 15u: return g_psci_last_ret;
    case 16u: return g_psci_count;
    case 17u: return g_gicr_found_pa;
    default:  return 0ULL;
    }
}

LEAN_EXPORT lean_object * el2_hal_dmb(void) {
    __asm__ __volatile__("dmb ish" ::: "memory");
    return lean_box(0);
}

LEAN_EXPORT lean_object * el2_hal_dsb_isb(void) {
    __asm__ __volatile__("dsb sy\n isb" ::: "memory");
    return lean_box(0);
}
#endif /* !LEAN_SILICON_NATIVE_HAL */

LEAN_EXPORT lean_object * el2_hal_ic_iallu(void) {
    __asm__ __volatile__("dsb sy\n ic iallu\n dsb sy\n isb" ::: "memory");
    return lean_box(0);
}

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT uint64_t el2_hal_enable_dit(void) { return el2_enable_dit(); }
LEAN_EXPORT lean_object * el2_hal_dcache_clean(uint64_t pa, uint64_t sz) { el2_dcache_clean_range(pa, sz); return lean_box(0); }
LEAN_EXPORT lean_object * el2_hal_dcache_civac(uint64_t pa, uint64_t sz) { el2_dcache_civac_range(pa, sz); return lean_box(0); }
#endif

LEAN_EXPORT lean_object * el2_hal_enable_mmu(uint64_t l1_pa, uint64_t tcr) {
    g_sec_mmu_l1_pa = l1_pa;
    g_sec_tcr_el2 = tcr;
    el2_dcache_clean_range((uint64_t)(uintptr_t)&g_sec_mmu_l1_pa, 64ULL);
    el2_dcache_clean_range((uint64_t)(uintptr_t)&g_sec_tcr_el2, 64ULL);
    el2_enable_mmu_caches(l1_pa, tcr);
    return lean_box(0);
}

LEAN_EXPORT lean_object * el2_hal_install_stage2(uint64_t vttbr, uint64_t vtcr) {
    g_sec_vtcr_el2 = vtcr;
    el2_dcache_clean_range((uint64_t)(uintptr_t)&g_sec_vtcr_el2, 64ULL);
    el2_install_stage2(vttbr, vtcr);
    return lean_box(0);
}

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT lean_object * el2_hal_tlbi_vmid(uint64_t vttbr) {
    el2_tlbi_vmid(vttbr);
    return lean_box(0);
}

LEAN_EXPORT lean_object * el2_hal_hyp_lock(void)   { el2_hyp_lock();   return lean_box(0); }
LEAN_EXPORT lean_object * el2_hal_hyp_unlock(void) { el2_hyp_unlock(); return lean_box(0); }
#endif

LEAN_EXPORT lean_object * el2_hal_smp_set_enabled(uint64_t en) {
    uint64_t prev = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
    if (en != 0ULL && prev == 0ULL) {
        el2_hyp_lock();
        __atomic_store_n(&g_smp_enabled, 1ULL, __ATOMIC_RELEASE);
        el2_dcache_clean_range((uint64_t)(uintptr_t)&g_smp_enabled, 64ULL);
    } else if (en == 0ULL && prev != 0ULL) {
        __atomic_store_n(&g_smp_enabled, 0ULL, __ATOMIC_RELEASE);
        el2_hyp_unlock();
    }
    return lean_box(0);
}

LEAN_EXPORT uint64_t el2_hal_smp_is_enabled(void) {
    return __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
}

LEAN_EXPORT uint64_t el2_hal_cpu_online(uint64_t cpu) {
    return __atomic_load_n(&g_cpu_online[cpu & 3ULL], __ATOMIC_ACQUIRE);
}

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT uint64_t el2_hal_secondary_entry_pa(void) {
    return el2_secondary_entry_pa();
}
#endif

/* GICv3 & CNTHP System Register Accessors */
#ifndef LEAN_SILICON_NATIVE_HAL
#define DEFINE_SYSREG_RD(fn_name, reg_str) \
LEAN_EXPORT uint64_t fn_name(void) { \
    uint64_t v = 0ULL; \
    __asm__ __volatile__("mrs %0, " reg_str : "=r"(v)); \
    return v; \
}
#else
#define DEFINE_SYSREG_RD(fn_name, reg_str) extern uint64_t fn_name(void);
#endif

#define DEFINE_SYSREG_WR(fn_name, reg_str) \
LEAN_EXPORT lean_object * fn_name(uint64_t v) { \
    __asm__ __volatile__("msr " reg_str ", %0\n isb" :: "r"(v) : "memory"); \
    return lean_box(0); \
}

DEFINE_SYSREG_RD(el2_hal_rd_vttbr,   "vttbr_el2")
DEFINE_SYSREG_WR(el2_hal_wr_vttbr,   "vttbr_el2")
DEFINE_SYSREG_RD(el2_hal_rd_cptr,    "cptr_el2")
DEFINE_SYSREG_WR(el2_hal_wr_cptr,    "cptr_el2")
DEFINE_SYSREG_RD(el2_hal_rd_cpacr,   "cpacr_el1")
DEFINE_SYSREG_WR(el2_hal_wr_cpacr,   "cpacr_el1")
DEFINE_SYSREG_RD(el2_hal_rd_sctlr1,  "sctlr_el1")
DEFINE_SYSREG_WR(el2_hal_wr_sctlr1,  "sctlr_el1")
DEFINE_SYSREG_RD(el2_hal_rd_hcr,     "hcr_el2")
DEFINE_SYSREG_WR(el2_hal_wr_hcr,     "hcr_el2")
DEFINE_SYSREG_RD(el2_hal_rd_sp_el0,  "sp_el0")
DEFINE_SYSREG_WR(el2_hal_wr_sp_el0,  "sp_el0")
DEFINE_SYSREG_RD(el2_hal_rd_tpidr1,  "tpidr_el1")
DEFINE_SYSREG_WR(el2_hal_wr_tpidr1,  "tpidr_el1")
DEFINE_SYSREG_RD(el2_hal_rd_vbar1,   "vbar_el1")
DEFINE_SYSREG_WR(el2_hal_wr_vbar1,   "vbar_el1")
DEFINE_SYSREG_RD(el2_hal_rd_elr1,    "elr_el1")
DEFINE_SYSREG_WR(el2_hal_wr_elr1,    "elr_el1")
DEFINE_SYSREG_RD(el2_hal_rd_spsr1,   "spsr_el1")
DEFINE_SYSREG_WR(el2_hal_wr_spsr1,   "spsr_el1")
DEFINE_SYSREG_RD(el2_hal_rd_tpidr0,  "tpidr_el0")
DEFINE_SYSREG_WR(el2_hal_wr_tpidr0,  "tpidr_el0")

DEFINE_SYSREG_RD(el2_hal_rd_icc_sre2,    "S3_4_C12_C9_5")
DEFINE_SYSREG_WR(el2_hal_wr_icc_sre2,    "S3_4_C12_C9_5")
DEFINE_SYSREG_WR(el2_hal_wr_icc_sre1,    "S3_0_C12_C12_5")
DEFINE_SYSREG_WR(el2_hal_wr_icc_pmr1,    "S3_0_C4_C6_0")
DEFINE_SYSREG_WR(el2_hal_wr_icc_bpr1,    "S3_0_C12_C12_3")
DEFINE_SYSREG_WR(el2_hal_wr_icc_ctlr1,   "S3_0_C12_C12_4")
DEFINE_SYSREG_WR(el2_hal_wr_icc_igrpen1, "S3_0_C12_C12_7")
DEFINE_SYSREG_RD(el2_hal_rd_icc_iar1,    "S3_0_C12_C12_0")
DEFINE_SYSREG_WR(el2_hal_wr_icc_eoir1,   "S3_0_C12_C12_1")
DEFINE_SYSREG_WR(el2_hal_wr_icc_sgi1r,   "S3_0_C12_C11_5")

DEFINE_SYSREG_WR(el2_hal_wr_ich_hcr,     "S3_4_C12_C11_0")
DEFINE_SYSREG_RD(el2_hal_rd_ich_vtr,     "S3_4_C12_C11_1")
DEFINE_SYSREG_RD(el2_hal_rd_ich_vmcr,    "S3_4_C12_C11_7")
DEFINE_SYSREG_WR(el2_hal_wr_ich_vmcr,    "S3_4_C12_C11_7")
DEFINE_SYSREG_RD(el2_hal_rd_ich_lr0,     "S3_4_C12_C12_0")
DEFINE_SYSREG_WR(el2_hal_wr_ich_lr0,     "S3_4_C12_C12_0")
DEFINE_SYSREG_RD(el2_hal_rd_ich_lr1,     "S3_4_C12_C12_1")
DEFINE_SYSREG_WR(el2_hal_wr_ich_lr1,     "S3_4_C12_C12_1")
DEFINE_SYSREG_RD(el2_hal_rd_ich_lr2,     "S3_4_C12_C12_2")
DEFINE_SYSREG_WR(el2_hal_wr_ich_lr2,     "S3_4_C12_C12_2")
DEFINE_SYSREG_RD(el2_hal_rd_ich_lr3,     "S3_4_C12_C12_3")
DEFINE_SYSREG_WR(el2_hal_wr_ich_lr3,     "S3_4_C12_C12_3")

DEFINE_SYSREG_RD(el2_hal_rd_cnthp_tval,  "S3_4_C14_C2_0")
DEFINE_SYSREG_WR(el2_hal_wr_cnthp_tval,  "S3_4_C14_C2_0")
DEFINE_SYSREG_RD(el2_hal_rd_cnthp_ctl,   "S3_4_C14_C2_1")
DEFINE_SYSREG_WR(el2_hal_wr_cnthp_ctl,   "S3_4_C14_C2_1")

LEAN_EXPORT uint64_t el2_hal_timer_irq_count(uint64_t cpu) {
    return __atomic_load_n(&g_timer_irq_count[cpu & 3ULL], __ATOMIC_ACQUIRE);
}

LEAN_EXPORT lean_object * el2_hal_reset_timer_irq_count(uint64_t cpu) {
    __atomic_store_n(&g_timer_irq_count[cpu & 3ULL], 0ULL, __ATOMIC_RELEASE);
    __atomic_store_n(&g_curr_irq_fired[cpu & 3ULL], 0ULL, __ATOMIC_RELEASE);
    return lean_box(0);
}

LEAN_EXPORT uint64_t el2_hal_curr_irq_fired(uint64_t cpu) {
    return __atomic_load_n(&g_curr_irq_fired[cpu & 3ULL], __ATOMIC_ACQUIRE);
}

extern volatile uint64_t g_hyp_lock_stats[32];
extern uint64_t el2_vcpu_try_wake(uint64_t vcpu_pa);
static volatile uint64_t g_fast_live_smp = 0ULL;
static volatile uint64_t g_fast_svc_mask = 0x1FULL;
static volatile uint64_t g_cpu_sgi1r[4] = {0ULL, 0ULL, 0ULL, 0ULL};
static volatile uint64_t g_fast_db_cfg[8] = {0ULL, 0ULL, 0xFFULL, 0ULL, 0xFFULL, 0ULL, 0ULL, 0ULL};

static inline uint64_t encode_sgi1r0(uint64_t mp) {
    uint64_t aff0 = mp & 0xFULL;
    uint64_t aff1 = (mp >> 8) & 0xFFULL;
    uint64_t aff2 = (mp >> 16) & 0xFFULL;
    uint64_t aff3 = (mp >> 32) & 0xFFULL;
    return (aff3 << 48) | (aff2 << 32) | (aff1 << 16) | (1ULL << aff0);
}

LEAN_EXPORT uint64_t el2_hal_hyp_lock_acq(uint64_t cpu) {
    return __atomic_load_n(&g_hyp_lock_stats[(cpu & 3ULL) * 8ULL + 0ULL], __ATOMIC_ACQUIRE);
}
LEAN_EXPORT uint64_t el2_hal_hyp_lock_contend(uint64_t cpu) {
    return __atomic_load_n(&g_hyp_lock_stats[(cpu & 3ULL) * 8ULL + 1ULL], __ATOMIC_ACQUIRE);
}
LEAN_EXPORT uint64_t el2_hal_hyp_lock_wait_ticks(uint64_t cpu) {
    return __atomic_load_n(&g_hyp_lock_stats[(cpu & 3ULL) * 8ULL + 2ULL], __ATOMIC_ACQUIRE);
}
LEAN_EXPORT uint64_t el2_hal_fast_hvc_count(uint64_t cpu) {
    return __atomic_load_n(&g_hyp_lock_stats[(cpu & 3ULL) * 8ULL + 3ULL], __ATOMIC_ACQUIRE);
}
LEAN_EXPORT lean_object * el2_hal_reset_hyp_lock_stats(void) {
    for (size_t i = 0; i < 32; i++) g_hyp_lock_stats[i] = 0ULL;
    __asm__ __volatile__("dmb ish" ::: "memory");
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_fast_set_live_smp(uint64_t en) {
    __atomic_store_n(&g_fast_live_smp, en ? 1ULL : 0ULL, __ATOMIC_RELEASE);
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_fast_set_svc_mask(uint64_t mask) {
    __atomic_store_n(&g_fast_svc_mask, mask & 0x1FULL, __ATOMIC_RELEASE);
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_fast_db_set_kill_switch(uint64_t ks) {
    if (ks) __atomic_store_n(&g_fast_db_cfg[0], 0ULL, __ATOMIC_RELEASE);
    __atomic_store_n(&g_fast_db_cfg[1], ks ? 1ULL : 0ULL, __ATOMIC_RELEASE);
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_fast_db_set_vmid_masks(uint64_t wifi_mask, uint64_t modem_mask) {
    __atomic_store_n(&g_fast_db_cfg[2], modem_mask, __ATOMIC_RELEASE);
    __atomic_store_n(&g_fast_db_cfg[4], wifi_mask, __ATOMIC_RELEASE);
    return lean_box(0);
}
LEAN_EXPORT lean_object * el2_hal_fast_db_arm_modem(uint64_t armed, uint64_t db_pa) {
    if (armed && db_pa) {
        __atomic_store_n(&g_fast_db_cfg[3], db_pa, __ATOMIC_RELEASE);
        __atomic_store_n(&g_fast_db_cfg[0], 1ULL, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&g_fast_db_cfg[0], 0ULL, __ATOMIC_RELEASE);
    }
    return lean_box(0);
}

/* EL1 / vCPU Entry & Kexec Transitions */
#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT lean_object * el2_hal_enter_el1(uint64_t entry, uint64_t sp,
                                            uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
    silo_el2_apply_guest_wx(entry);
    el2_enter_el1(entry, sp, a0, a1, a2, a3);
    return lean_box(0);
}
#endif

LEAN_EXPORT uint64_t el2_hal_call_el1(uint64_t entry, uint64_t sp,
                                      uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
    silo_el2_apply_guest_wx(entry);
    uint64_t cpu = read_cpu_id() & 3ULL;
    return el2_call_el1(&g_el1_ret_ctx[cpu], entry, sp, a0, a1, a2, a3);
}

LEAN_EXPORT lean_object * el2_hal_return_el1(uint64_t ret_val) {
    uint64_t cpu = read_cpu_id() & 3ULL;
    if (g_el1_ret_ctx[cpu].active != 0ULL) {
        el2_return_from_el1(&g_el1_ret_ctx[cpu], ret_val);
    }
    return lean_box(0);
}

LEAN_EXPORT uint64_t el2_hal_call_vcpu(uint64_t slot) {
    uint64_t cpu = read_cpu_id() & 3ULL;
    return el2_call_vcpu(&g_el1_ret_ctx[cpu], &g_el2_vcpu_ctx[slot & 7ULL]);
}

LEAN_EXPORT lean_object * el2_hal_return_vcpu(uint64_t ret_val) {
    uint64_t cpu = read_cpu_id() & 3ULL;
    if (g_el1_ret_ctx[cpu].active != 0ULL) {
        el2_return_from_el1(&g_el1_ret_ctx[cpu], ret_val);
    }
    return lean_box(0);
}

#ifndef LEAN_SILICON_NATIVE_HAL
LEAN_EXPORT lean_object * el2_hal_psci_off(void) {
    el2_psci_system_off();
}
#endif

LEAN_EXPORT lean_object * el2_hal_kexec_jump(uint64_t src_pa, uint64_t dst_pa,
                                             uint64_t img_len, uint64_t fdt_pa, uint64_t clean_len) {
    const uint8_t * tsrc = (const uint8_t *)(uintptr_t)el2_kexec_trampoline;
    size_t tsz = (size_t)((const uint8_t *)(uintptr_t)el2_kexec_trampoline_end - tsrc);
    uint8_t * tdst = (uint8_t *)(uintptr_t)0x87410000ULL;
    for (size_t i = 0u; i < tsz; i++) tdst[i] = tsrc[i];
    el2_dcache_civac_range(src_pa, (img_len + 63ULL) & ~63ULL);
    el2_dcache_civac_range(0x87400000ULL, 4096ULL);
    el2_dcache_civac_range(0x87410000ULL, 4096ULL);
    __asm__ __volatile__("dsb sy\n ic iallu\n dsb sy\n isb" ::: "memory");
    typedef void __attribute__((noreturn)) (*tramp_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
    ((tramp_t)(uintptr_t)0x87410000ULL)(src_pa, dst_pa, (img_len + 7ULL) & ~7ULL, fdt_pa, clean_len);
}

/* ----------------------------------------------------------------------------
 * Entrypoints Referenced by pixel_boot.S
 * ---------------------------------------------------------------------------- */

void pixel_main(uint64_t fdt_pa, uint64_t runtime_base) {
    ln_uk_heap_init((uintptr_t)g_el2_heap, (uintptr_t)(g_el2_heap + sizeof(g_el2_heap)));
    lean_object * r = SILO_EL2_INIT_FN(1u);
    if (r) lean_dec(r);
    silo_el2_lean_main(fdt_pa, runtime_base);
    for (;;) __asm__ __volatile__("wfe" ::: "memory");
}

static inline void inc_fast_hvc(void) {
    uint64_t cpu = read_cpu_id() & 3ULL;
    g_hyp_lock_stats[cpu * 8ULL + 3ULL] += 1ULL;
}

static int try_fast_hvc(uint64_t * tf, uint64_t esr) {
    if (((esr >> 26) & 0x3FULL) != 0x16ULL) return 0;
    uint64_t op = tf[0];
    if (op == 0ULL) {
        tf[0] = 0ULL;
        inc_fast_hvc();
        return 1;
    }
    if (op <= 3ULL) {
        tf[0] = 0xFFFFFFFFFFFFFFFFULL;
        inc_fast_hvc();
        return 1;
    }
    if (op == 9ULL) {
        uint64_t cnt = 0ULL, frq = 0ULL;
        __asm__ __volatile__("mrs %0, cntpct_el0" : "=r"(cnt));
        __asm__ __volatile__("mrs %0, cntfrq_el0" : "=r"(frq));
        if (!frq) frq = 24576000ULL;
        tf[0] = (cnt * 1000ULL) / frq;
        inc_fast_hvc();
        return 1;
    }
    if (op == 0x0207ULL) {
        uint64_t vttbr = 0ULL;
        __asm__ __volatile__("mrs %0, vttbr_el2" : "=r"(vttbr));
        uint64_t cur_vmid = (vttbr >> 48) & 0xFFULL;
        uint64_t cur_cpu = read_cpu_id() & 3ULL;
        uint64_t mask = 1ULL |
            (__atomic_load_n(&g_cpu_online[1], __ATOMIC_ACQUIRE) ? 2ULL : 0ULL) |
            (__atomic_load_n(&g_cpu_online[2], __ATOMIC_ACQUIRE) ? 4ULL : 0ULL) |
            (__atomic_load_n(&g_cpu_online[3], __ATOMIC_ACQUIRE) ? 8ULL : 0ULL);
        uint64_t live = __atomic_load_n(&g_fast_live_smp, __ATOMIC_ACQUIRE) ? 1ULL : 0ULL;
        uint64_t ks = __atomic_load_n(&g_fast_db_cfg[1], __ATOMIC_ACQUIRE) ? 1ULL : 0ULL;
        uint64_t sm = __atomic_load_n(&g_fast_svc_mask, __ATOMIC_ACQUIRE) & 0x1FULL;
        tf[0] = mask | (cur_vmid << 4) | (cur_cpu << 12) | (live << 16) | (ks << 17) | (sm << 24);
        inc_fast_hvc();
        return 1;
    }
    if (op == 0x0204ULL && tf[1] == 0ULL) {
        if (__atomic_load_n(&g_fast_db_cfg[0], __ATOMIC_ACQUIRE) != 0ULL) {
            uint64_t ks = __atomic_load_n(&g_fast_db_cfg[1], __ATOMIC_ACQUIRE);
            uint64_t vmask = g_fast_db_cfg[2];
            uint64_t db_pa = g_fast_db_cfg[3];
            uint64_t vttbr = 0ULL;
            __asm__ __volatile__("mrs %0, vttbr_el2" : "=r"(vttbr));
            uint64_t cur_vmid = (vttbr >> 48) & 0xFFULL;
            if (ks == 0ULL && db_pa != 0ULL && cur_vmid < 64ULL && ((vmask >> cur_vmid) & 1ULL)) {
                uint32_t db_val = tf[2] ? (uint32_t)tf[2] : (tf[3] ? (uint32_t)tf[3] : 1u);
                *(volatile uint32_t *)(uintptr_t)db_pa = db_val;
                __asm__ __volatile__("dsb sy" ::: "memory");
                uint32_t rb = *(volatile uint32_t *)(uintptr_t)db_pa;
                if (rb != 0xFFFFFFFFu) {
                    tf[0] = 1ULL;
                    inc_fast_hvc();
                    return 1;
                }
                __atomic_store_n(&g_fast_db_cfg[0], 0ULL, __ATOMIC_RELEASE);
            }
        }
        return 0;
    }
    if (op == 0x0206ULL && __atomic_load_n(&g_fast_live_smp, __ATOMIC_ACQUIRE) != 0ULL) {
        uint64_t vttbr = 0ULL;
        __asm__ __volatile__("mrs %0, vttbr_el2" : "=r"(vttbr));
        uint64_t cur_vmid = (vttbr >> 48) & 0xFFULL;
        uint64_t target = tf[1];
        if (cur_vmid >= 2ULL && cur_vmid <= 6ULL && target >= 2ULL && target <= 6ULL) {
            uint64_t sm = __atomic_load_n(&g_fast_svc_mask, __ATOMIC_ACQUIRE);
            uint64_t bit = (target == 2ULL) ? 1ULL : (target == 3ULL) ? 2ULL :
                           (target == 4ULL) ? 4ULL : (target == 5ULL) ? 16ULL : 8ULL;
            if ((sm & bit) && g_el2_vcpu_ctx[target].vmid == target) {
                uint64_t woken = el2_vcpu_try_wake((uint64_t)(uintptr_t)&g_el2_vcpu_ctx[target]);
                if (woken) {
                    uint64_t pref = (target == 4ULL || target == 5ULL) ? 2ULL : (target == 6ULL ? 3ULL : 1ULL);
                    uint64_t tgt = (pref != 1ULL && __atomic_load_n(&g_cpu_online[pref], __ATOMIC_ACQUIRE)) ? pref : 1ULL;
                    uint64_t cur_cpu = read_cpu_id() & 3ULL;
                    if (tgt != cur_cpu && __atomic_load_n(&g_cpu_online[tgt], __ATOMIC_ACQUIRE)) {
                        uint64_t sgi1r = __atomic_load_n(&g_cpu_sgi1r[tgt], __ATOMIC_ACQUIRE);
                        if (sgi1r) {
                            __asm__ __volatile__("dsb sy\n msr S3_0_C12_C11_5, %0\n isb" :: "r"(sgi1r) : "memory");
                        }
                    }
                }
                tf[0] = woken;
                inc_fast_hvc();
                return 1;
            }
        }
    }
    return 0;
}

void el2_handle_lower_sync(uint64_t * tf) {
    uint64_t esr = 0ULL, far = 0ULL;
    __asm__ __volatile__("mrs %0, esr_el2" : "=r"(esr));
    if (try_fast_hvc(tf, esr)) return;
    __asm__ __volatile__("mrs %0, far_el2" : "=r"(far));
    uint64_t smp = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
    if (smp) el2_hyp_lock();
    silo_el2_lean_trap((uint64_t)(uintptr_t)tf, esr, far);
    if (smp) el2_hyp_unlock();
}

void el2_handle_lower_irq(uint64_t * tf) {
    uint64_t iar = 0ULL;
    __asm__ __volatile__("mrs %0, S3_0_C12_C12_0" : "=r"(iar));
    uint32_t intid = (uint32_t)(iar & 0xFFFFFFULL);
    uint64_t cpu = read_cpu_id() & 3ULL;
    if (intid == 26u) {
        uint64_t ctl = 2ULL;
        __asm__ __volatile__("msr S3_4_C14_C2_1, %0\n isb" :: "r"(ctl) : "memory");
        __atomic_add_fetch(&g_timer_irq_count[cpu], 1ULL, __ATOMIC_RELAXED);
    }
    if (intid < 1020u) {
        __asm__ __volatile__("msr S3_0_C12_C12_1, %0\n isb" :: "r"(iar) : "memory");
        uint64_t smp = __atomic_load_n(&g_smp_enabled, __ATOMIC_ACQUIRE);
        if (smp) el2_hyp_lock();
        silo_el2_lean_irq((uint64_t)(uintptr_t)tf, (uint64_t)intid);
        if (smp) el2_hyp_unlock();
    }
}

void el2_handle_curr_irq(void) {
    uint64_t iar = 0ULL;
    __asm__ __volatile__("mrs %0, S3_0_C12_C12_0" : "=r"(iar));
    uint32_t intid = (uint32_t)(iar & 0xFFFFFFULL);
    uint64_t cpu = read_cpu_id() & 3ULL;
    if (intid == 26u) {
        uint64_t ctl = 2ULL;
        __asm__ __volatile__("msr S3_4_C14_C2_1, %0\n isb" :: "r"(ctl) : "memory");
        __atomic_add_fetch(&g_timer_irq_count[cpu], 1ULL, __ATOMIC_RELAXED);
        __atomic_store_n(&g_curr_irq_fired[cpu], 1ULL, __ATOMIC_RELEASE);
    }
    if (intid < 1020u) {
        __asm__ __volatile__("msr S3_0_C12_C12_1, %0\n isb" :: "r"(iar) : "memory");
    }
}

extern volatile uint64_t el2_hyp_lock_owner;

void el2_panic_ext(uint64_t esr, uint64_t elr, uint64_t far,
                   uint64_t lr, uint64_t sp, uint64_t vec_kind) {
    (void)esr; (void)elr; (void)far; (void)lr; (void)sp; (void)vec_kind;
    uint64_t cpu = read_cpu_id() & 3ULL;
    if (cpu != 0ULL) {
        __atomic_store_n(&g_cpu_online[cpu], 0ULL, __ATOMIC_RELEASE);
        __asm__ __volatile__("dsb ish\n sev" ::: "memory");
        if (el2_hyp_lock_owner == cpu) {
            el2_hyp_unlock();
        }
        (void)el2_psci_call(0x84000002ULL, 0ULL, 0ULL, 0ULL, 0ULL);
    }
    /* Persist crash breadcrumb across warm reset at PA 0x463F0000 (magic "SILOCRSH") */
    volatile uint64_t *bc = (volatile uint64_t *)0x463F0000ULL;
    bc[0] = 0x53494C4F43525348ULL;
    bc[1] = 1ULL; /* kind = EXC */
    bc[2] = esr;
    bc[3] = elr;
    bc[4] = far;
    bc[5] = lr;
    bc[6] = (uint64_t)ln_uk_heap_live_bytes();
    bc[7] = (uint64_t)ln_uk_heap_peak_bytes();
    __asm__ __volatile__(
        "dc civac, %0\n"
        "dsb sy\n"
        :: "r"(0x463F0000ULL) : "memory");
    el2_fatal_halt();
}

void el2_secondary_main(uint64_t cpu_id) {
    (void)el2_enable_dit();
    if (g_sec_mmu_l1_pa != 0ULL && g_sec_tcr_el2 != 0ULL) {
        el2_enable_mmu_caches(g_sec_mmu_l1_pa, g_sec_tcr_el2);
    }
    if (g_sec_vtcr_el2 != 0ULL) {
        el2_install_stage2(0ULL, g_sec_vtcr_el2);
    }

    el2_hyp_lock();
    silo_el2_secondary_init(cpu_id);
    uint64_t cpu_idx = cpu_id & 3ULL;
    uint64_t mp = 0ULL;
    __asm__ __volatile__("mrs %0, mpidr_el1" : "=r"(mp));
    __atomic_store_n(&g_cpu_sgi1r[cpu_idx], encode_sgi1r0(mp), __ATOMIC_RELEASE);
    __atomic_store_n(&g_cpu_online[cpu_idx], 1ULL, __ATOMIC_RELEASE);
    __asm__ __volatile__("dsb ish\n sev" ::: "memory");

    for (;;) {
        int64_t vcpu_idx = silo_el2_secondary_schedule(cpu_id);
        if (vcpu_idx >= 0 && vcpu_idx < (int64_t)EL2_MAX_VCPUS) {
            el2_call_vcpu(&g_el1_ret_ctx[cpu_idx], &g_el2_vcpu_ctx[vcpu_idx]);
        } else if (vcpu_idx == -2) {
            __atomic_store_n(&g_cpu_online[cpu_idx], 0ULL, __ATOMIC_RELEASE);
            __asm__ __volatile__("dsb ish\n sev" ::: "memory");
            uint64_t ctl = 2ULL;
            __asm__ __volatile__("msr S3_4_C14_C2_1, %0\n isb" :: "r"(ctl) : "memory");
            el2_hyp_unlock();
            (void)el2_psci_call(0x84000002ULL, 0ULL, 0ULL, 0ULL, 0ULL);
            break;
        } else {
            el2_hyp_unlock();
            el2_wfi_wait();
            el2_hyp_lock();
        }
    }
    for (;;) __asm__ __volatile__("wfe" ::: "memory");
}
