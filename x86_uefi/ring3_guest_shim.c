/* Freestanding x86_64 SysV-ELF Ring-3 Guest Shim for Silo Crossbar Apps
 *
 * Strictly zero calls to host code. All I/O occurs over the guest's own
 * CR3-mapped SiloNet.Crossbar SPSC ring pair using MFENCE/PAUSE.
 * Clean exit uses `INT 0x80` (DPL=3 trap gate) with exit code in RDI.
 * Poison DNS test performs a direct memory write to the Core 0 NAT sentinel
 * address passed in RSI -> triggers real x86 hardware #PF (vector 14).
 */
#include <stdint.h>
#include <stddef.h>
#include "lean/lean.h"

#define R3_MAX_FRAME_BYTES 1536u

extern uint8_t _r3_bss_end[];
extern void    ln_uk_heap_init(uintptr_t start, uintptr_t end);

extern lean_object * r3_lean_init(uint8_t builtin);
extern uint64_t      r3_guest_main(void);

static uint64_t g_r3_ring_base = 0ULL;
static uint64_t g_r3_sentinel  = 0ULL;

/* Minimal entry point in .text.entry (SysV ABI: RDI=ring_base, RSI=sentinel, RDX=app_base, RCX=app_limit) */
__attribute__((naked, section(".text.entry")))
void _r3_start(void) {
    __asm__ __volatile__(
        "andq $-16, %rsp\n\t"
        "call r3_guest_boot\n\t"
        "movq %rax, %rdi\n\t"
        "int $0x80\n\t"
        "1: pause\n\t"
        "jmp 1b\n\t"
    );
}

static inline void r3_int80_exit(uint64_t code) {
    __asm__ __volatile__(
        "movq %0, %%rdi\n\t"
        "int $0x80\n\t"
        :
        : "r"(code)
        : "rdi", "memory"
    );
}

static inline uint64_t r3_cpu_rdtsc(void) {
    uint32_t lo, hi;
    __asm__ __volatile__("rdtsc" : "=a"(lo), "=d"(hi));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}

LEAN_EXPORT uint64_t x86_r3g_ring_base(void) { return g_r3_ring_base; }
LEAN_EXPORT uint64_t x86_r3g_sentinel(void)  { return g_r3_sentinel; }

LEAN_EXPORT uint16_t x86_r3g_rd16(uint64_t off) {
    return *(volatile uint16_t *)(uintptr_t)(g_r3_ring_base + off);
}

LEAN_EXPORT lean_object * x86_r3g_wr16(uint64_t off, uint16_t v) {
    *(volatile uint16_t *)(uintptr_t)(g_r3_ring_base + off) = v;
    return lean_box(0);
}

LEAN_EXPORT uint32_t x86_r3g_rd32(uint64_t off) {
    return *(volatile uint32_t *)(uintptr_t)(g_r3_ring_base + off);
}

LEAN_EXPORT lean_object * x86_r3g_wr32(uint64_t off, uint32_t v) {
    *(volatile uint32_t *)(uintptr_t)(g_r3_ring_base + off) = v;
    return lean_box(0);
}

LEAN_EXPORT uint64_t x86_r3g_rd64(uint64_t off) {
    return *(volatile uint64_t *)(uintptr_t)(g_r3_ring_base + off);
}

LEAN_EXPORT lean_object * x86_r3g_wr64(uint64_t off, uint64_t v) {
    *(volatile uint64_t *)(uintptr_t)(g_r3_ring_base + off) = v;
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_r3g_read_frame(uint64_t slot_off, uint32_t len) {
    if (len > R3_MAX_FRAME_BYTES) len = R3_MAX_FRAME_BYTES;
    lean_obj_res arr = lean_alloc_sarray(1u, (size_t)len, (size_t)len);
    uint8_t * dst = lean_sarray_cptr(arr);
    const volatile uint8_t * src = (const volatile uint8_t *)(uintptr_t)(g_r3_ring_base + slot_off);
    for (uint32_t i = 0u; i < len; i++) {
        dst[i] = src[i];
    }
    return arr;
}

LEAN_EXPORT lean_object * x86_r3g_write_frame(uint64_t slot_off, b_lean_obj_arg frame) {
    size_t sz = lean_sarray_size(frame);
    if (sz > R3_MAX_FRAME_BYTES) sz = R3_MAX_FRAME_BYTES;
    const uint8_t * src = lean_sarray_cptr((lean_object *)frame);
    volatile uint8_t * dst = (volatile uint8_t *)(uintptr_t)(g_r3_ring_base + slot_off);
    for (size_t i = 0u; i < sz; i++) {
        dst[i] = src[i];
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_r3g_mfence(void) {
    __asm__ __volatile__("mfence" ::: "memory");
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_r3g_pause(void) {
    __asm__ __volatile__("pause" ::: "memory");
    return lean_box(0);
}

LEAN_EXPORT uint64_t x86_r3g_rdtsc(void) {
    return r3_cpu_rdtsc();
}

LEAN_EXPORT lean_object * x86_r3g_exit(uint64_t code) {
    r3_int80_exit(code);
    for (;;) {
        __asm__ __volatile__("pause" ::: "memory");
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_r3g_trigger_illegal_write(uint64_t addr) {
    /* Intentional write to supervisor-only Core 0 NAT sentinel -> hardware #PF (vec 14) */
    *(volatile uint32_t *)(uintptr_t)addr = 0xBAD0DEADu;
    return lean_box(0);
}

extern lean_obj_res ln_uk_lean_string_to_utf8_borrowed(b_lean_obj_arg s);

/* Lean 4.38 String.toUTF8 takes an owned lean_obj_arg; ln_unikernel_rt.c is borrowed. */
LEAN_EXPORT lean_obj_res lean_string_to_utf8(lean_obj_arg s) {
    lean_obj_res r = ln_uk_lean_string_to_utf8_borrowed(s);
    lean_dec(s);
    return r;
}

/* Freestanding String.splitOnAux used by SiloNet.Crossbar.encodeDnsName. */
LEAN_EXPORT lean_object * l_String_splitOnAux(
    b_lean_obj_arg s, b_lean_obj_arg sep,
    b_lean_obj_arg b_obj, b_lean_obj_arg i_obj, b_lean_obj_arg j_obj,
    lean_obj_arg r) {
    (void)b_obj; (void)i_obj; (void)j_obj;
    if (!lean_is_scalar(r)) lean_dec(r);
    const char * str = lean_string_cstr(s);
    size_t slen = lean_string_size(s);
    if (slen > 0u) slen--;
    const char * p = lean_string_cstr(sep);
    size_t plen = lean_string_size(sep);
    if (plen > 0u) plen--;
    if (plen == 0u) {
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_inc(s);
        lean_ctor_set(cell, 0, s);
        lean_ctor_set(cell, 1, lean_box(0));
        return cell;
    }
    size_t starts[64], lens[64], count = 0u;
    size_t cur = 0u, pos = 0u;
    while (pos + plen <= slen && count < 63u) {
        size_t k = 0u;
        while (k < plen && str[pos + k] == p[k]) k++;
        if (k == plen) {
            starts[count] = cur;
            lens[count] = pos - cur;
            count++;
            pos += plen;
            cur = pos;
        } else {
            pos++;
        }
    }
    if (count < 64u) {
        starts[count] = cur;
        lens[count] = slen - cur;
        count++;
    }
    lean_object * acc = lean_box(0);
    for (size_t idx = count; idx > 0u; idx--) {
        lean_object * part = lean_mk_string_from_bytes(str + starts[idx - 1u], lens[idx - 1u]);
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, part);
        lean_ctor_set(cell, 1, acc);
        acc = cell;
    }
    return acc;
}

/* Freestanding lean_array_fget / lean_array_fset for bounded Ring-3 arrays (SiloApps.DnsApp). */
LEAN_EXPORT lean_obj_res lean_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) {
    size_t idx = lean_unbox(i);
    lean_object * v = lean_array_uget_borrowed(a, idx);
    lean_inc(v);
    return v;
}

LEAN_EXPORT lean_obj_res lean_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    size_t idx = lean_unbox(i);
    size_t sz = lean_array_size(a);
    if (lean_is_exclusive(a)) {
        lean_array_uset(a, idx, v);
        return a;
    }
    lean_object * r = lean_mk_empty_array_with_capacity(lean_box(sz));
    for (size_t k = 0u; k < sz; k++) {
        lean_object * elem;
        if (k == idx) {
            elem = v;
        } else {
            elem = lean_array_uget_borrowed(a, k);
            lean_inc(elem);
        }
        r = lean_array_push(r, elem);
    }
    lean_dec_ref(a);
    return r;
}

uint64_t r3_guest_boot(uint64_t ring_base, uint64_t sentinel_pa, uint64_t app_base, uint64_t app_limit) {
    (void)app_base;
    g_r3_ring_base = ring_base;
    g_r3_sentinel  = sentinel_pa;

    uintptr_t cur_sp = 0u;
    __asm__ __volatile__("mov %%rsp, %0" : "=r"(cur_sp));

    uintptr_t heap_start = ((uintptr_t)_r3_bss_end + (uintptr_t)4095u) & ~(uintptr_t)4095u;
    uintptr_t heap_end = (cur_sp > heap_start + (uintptr_t)32768u)
        ? (cur_sp - (uintptr_t)16384u)
        : (uintptr_t)app_limit;
    if (heap_end <= heap_start) {
        heap_end = (uintptr_t)app_limit;
    }
    ln_uk_heap_init(heap_start, heap_end);

    lean_object * init_res = r3_lean_init(1u);
    if (init_res) lean_dec(init_res);

    uint64_t rc = r3_guest_main();
    r3_int80_exit(rc);
    return rc;
}
