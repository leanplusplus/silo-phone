/* Freestanding EL1 Crossbar Ring Shim for Pure Lean 4 NAT & DNS Guests
 *
 * Provides trapless SPSC ring access over the guest's own Stage-2 mapped
 * ring pair (zero HVCs during packet processing), plus CNTPCT, dmb ish,
 * cache maintenance, optional console output, and the intentional illegal
 * write trigger used by the DNS poison-query Stage-2 fault isolation proof.
 */
#include <stdint.h>
#include <stddef.h>
#include "lean/lean.h"

#define XB_HVC_EXIT          4ULL
#define XB_HVC_YIELD         7ULL
#define XB_HVC_CONSOLE_WRITE 10ULL
#define XB_MAX_FRAME_BYTES   1536u
#define XB_CON_BUF_MAX       512u

extern uint8_t  _el1_bss_end[];
extern void     ln_uk_heap_init(uintptr_t start, uintptr_t end);
extern uint64_t xb_hvc4(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2);
extern void     xb_asm_dmb(void);
extern void     xb_asm_dcache_civac(uint64_t addr, uint64_t len);
extern uint64_t xb_asm_cntpct(void);
extern void     xb_asm_illegal_write32(uint64_t addr, uint32_t val);

extern lean_object * xb_lean_init(uint8_t builtin);
extern uint64_t      xb_guest_main(void);

static uint64_t g_xb_arg0      = 0ULL;
static uint64_t g_xb_ring_base = 0ULL;
static uint8_t  g_xb_con_buf[XB_CON_BUF_MAX];

LEAN_EXPORT uint64_t xb_ring_base(void) {
    return g_xb_ring_base;
}

LEAN_EXPORT uint64_t xb_arg0(void) {
    return g_xb_arg0;
}

LEAN_EXPORT uint64_t xb_nat_base(void) {
    return g_xb_arg0;
}

LEAN_EXPORT uint16_t xb_rd16(uint64_t off) {
    return *(volatile uint16_t *)(uintptr_t)(g_xb_ring_base + off);
}

LEAN_EXPORT lean_object * xb_wr16(uint64_t off, uint16_t v) {
    *(volatile uint16_t *)(uintptr_t)(g_xb_ring_base + off) = v;
    return lean_box(0);
}

LEAN_EXPORT uint32_t xb_rd32(uint64_t off) {
    return *(volatile uint32_t *)(uintptr_t)(g_xb_ring_base + off);
}

LEAN_EXPORT lean_object * xb_wr32(uint64_t off, uint32_t v) {
    *(volatile uint32_t *)(uintptr_t)(g_xb_ring_base + off) = v;
    return lean_box(0);
}

LEAN_EXPORT uint64_t xb_rd64(uint64_t off) {
    return *(volatile uint64_t *)(uintptr_t)(g_xb_ring_base + off);
}

LEAN_EXPORT lean_object * xb_wr64(uint64_t off, uint64_t v) {
    *(volatile uint64_t *)(uintptr_t)(g_xb_ring_base + off) = v;
    return lean_box(0);
}

LEAN_EXPORT lean_object * xb_read_frame(uint64_t slot_off, uint32_t len) {
    if (len > XB_MAX_FRAME_BYTES) len = XB_MAX_FRAME_BYTES;
    lean_obj_res arr = lean_alloc_sarray(1u, (size_t)len, (size_t)len);
    uint8_t * dst = lean_sarray_cptr(arr);
    const volatile uint8_t * src = (const volatile uint8_t *)(uintptr_t)(g_xb_ring_base + slot_off);
    for (uint32_t i = 0u; i < len; i++) {
        dst[i] = src[i];
    }
    return arr;
}

LEAN_EXPORT lean_object * xb_write_frame(uint64_t slot_off, b_lean_obj_arg frame) {
    size_t sz = lean_sarray_size(frame);
    if (sz > XB_MAX_FRAME_BYTES) sz = XB_MAX_FRAME_BYTES;
    const uint8_t * src = lean_sarray_cptr(frame);
    volatile uint8_t * dst = (volatile uint8_t *)(uintptr_t)(g_xb_ring_base + slot_off);
    for (size_t i = 0u; i < sz; i++) {
        dst[i] = src[i];
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * xb_dmb(void) {
    xb_asm_dmb();
    return lean_box(0);
}

LEAN_EXPORT lean_object * xb_dcache_civac(uint64_t off, uint64_t len) {
    xb_asm_dcache_civac(g_xb_ring_base + off, len);
    return lean_box(0);
}

LEAN_EXPORT uint64_t xb_cntpct(void) {
    return xb_asm_cntpct();
}

LEAN_EXPORT lean_object * xb_yield(void) {
    (void)xb_hvc4(XB_HVC_YIELD, 0ULL, 0ULL, 0ULL);
    return lean_box(0);
}

LEAN_EXPORT lean_object * xb_exit(uint64_t code) {
    (void)xb_hvc4(XB_HVC_EXIT, code, 0ULL, 0ULL);
    return lean_box(0);
}

LEAN_EXPORT lean_object * xb_console_puts(b_lean_obj_arg s) {
    size_t sz = lean_string_size(s);
    if (sz <= 1u) return lean_box(0);
    size_t len = sz - 1u;
    const char * src = lean_string_cstr(s);
    size_t off = 0u;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk > XB_CON_BUF_MAX) chunk = XB_CON_BUF_MAX;
        for (size_t i = 0u; i < chunk; i++) {
            g_xb_con_buf[i] = (uint8_t)src[off + i];
        }
        (void)xb_hvc4(XB_HVC_CONSOLE_WRITE, (uint64_t)(uintptr_t)g_xb_con_buf, (uint64_t)chunk, 0ULL);
        off += chunk;
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * xb_trigger_illegal_write(uint64_t addr) {
    xb_asm_illegal_write32(addr, 0xBAD0DEADu);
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

void xb_el1_boot(uint64_t arg0, uint64_t ring_base, uint64_t guest_base, uint64_t guest_limit) {
    (void)guest_base;
    g_xb_arg0      = arg0;
    g_xb_ring_base = ring_base;

    uintptr_t cur_sp = 0u;
    __asm__ __volatile__("mov %0, sp" : "=r"(cur_sp));

    uintptr_t heap_start = ((uintptr_t)_el1_bss_end + (uintptr_t)4095u) & ~(uintptr_t)4095u;
    uintptr_t heap_end = (cur_sp > heap_start + (uintptr_t)32768u)
        ? (cur_sp - (uintptr_t)16384u)
        : (uintptr_t)guest_limit;
    if (heap_end <= heap_start) {
        heap_end = (uintptr_t)guest_limit;
    }
    ln_uk_heap_init(heap_start, heap_end);

    lean_object * init_res = xb_lean_init(1u);
    if (init_res) lean_dec(init_res);

    uint64_t rc = xb_guest_main();
    (void)xb_hvc4(XB_HVC_EXIT, rc, 0ULL, 0ULL);
    for (;;) {
        __asm__ __volatile__("wfe" ::: "memory");
    }
}
