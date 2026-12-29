/* Pure ARMv8.0-A (Cortex-A73, zero-LSE) link shims for the Clang-compiled
 * EL2 fallback path (tools/build_bpi_r4.sh --armv80).
 */
#include "lnpp3_unikernel_compat.h"
#include <stddef.h>
#include <stdint.h>

/* Static empty ByteArray matching lean_sarray_object layout */
static lean_sarray_object g_silo_empty_bytearray = {
    .m_header = { .m_rc = 0, .m_cs_sz = 0, .m_other = 1, .m_tag = 248 /* LeanScalarArray */ },
    .m_size = 0,
    .m_capacity = 0,
};
lean_object * l_ByteArray_empty = (lean_object *)&g_silo_empty_bytearray;

lean_obj_res lean_nat_pow(b_lean_obj_arg base, b_lean_obj_arg exp) {
    size_t b = lean_unbox(base);
    size_t e = lean_unbox(exp);
    size_t r = 1;
    while (e > 0) {
        if (e & 1u) r *= b;
        b *= b;
        e >>= 1;
    }
    return lean_box(r);
}

lean_obj_res lean_array_fget(b_lean_obj_arg a, b_lean_obj_arg i) {
    lean_object * r = lean_array_fget_borrowed(a, i);
    lean_inc(r);
    return r;
}

lean_obj_res lean_array_get(b_lean_obj_arg def_val, b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a)) {
            lean_object * r = lean_array_uget_borrowed(a, idx);
            lean_inc(r);
            return r;
        }
    }
    lean_inc(def_val);
    return def_val;
}

lean_obj_res lean_array_fset(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    return lean_array_uset(a, lean_unbox(i), v);
}

lean_obj_res lean_byte_array_copy_slice(
    b_lean_obj_arg src, b_lean_obj_arg src_off,
    lean_obj_arg dest, b_lean_obj_arg dest_off,
    b_lean_obj_arg len, uint8_t exact) {
    size_t s_off = lean_unbox(src_off);
    size_t d_off = lean_unbox(dest_off);
    size_t n = lean_unbox(len);
    size_t s_sz = lean_sarray_size(src);
    if (s_off >= s_sz) return dest;
    if (n > s_sz - s_off) n = s_sz - s_off;
    size_t d_sz = lean_sarray_size(dest);
    if (d_off > d_sz) d_off = d_sz;
    size_t new_sz = d_off + n;
    if (new_sz < d_sz) new_sz = d_sz;
    size_t cap = exact ? new_sz : (new_sz > lean_sarray_capacity(dest) ? new_sz * 2 : lean_sarray_capacity(dest));
    lean_object * out;
    if (lean_is_exclusive(dest) && lean_sarray_capacity(dest) >= new_sz) {
        out = dest;
    } else {
        out = lean_copy_sarray(dest, cap);
    }
    const uint8_t * sp = lean_sarray_cptr((lean_object *)src) + s_off;
    uint8_t * dp = lean_sarray_cptr(out) + d_off;
    for (size_t k = 0; k < n; k++) dp[k] = sp[k];
    lean_sarray_set_size(out, new_sz);
    return out;
}

lean_obj_res l_ByteArray_extract(b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg e) {
    size_t start = lean_unbox(b);
    size_t stop = lean_unbox(e);
    size_t sz = lean_sarray_size(a);
    if (stop > sz) stop = sz;
    if (start >= stop) {
        lean_object * r = lean_alloc_sarray(1, 0, 0);
        return r;
    }
    size_t n = stop - start;
    lean_object * r = lean_alloc_sarray(1, n, n);
    const uint8_t * sp = lean_sarray_cptr((lean_object *)a) + start;
    uint8_t * dp = lean_sarray_cptr(r);
    for (size_t k = 0; k < n; k++) dp[k] = sp[k];
    return r;
}

lean_obj_res lean_obj_tag_nat(b_lean_obj_arg o) {
    return lean_box((size_t)lean_obj_tag(o));
}

lean_obj_res lean_string_push(lean_obj_arg s, uint32_t c) {
    char buf[5];
    size_t n = 0;
    if (c < 0x80u) {
        buf[0] = (char)c;
        n = 1;
    } else if (c < 0x800u) {
        buf[0] = (char)(0xC0u | (c >> 6));
        buf[1] = (char)(0x80u | (c & 0x3Fu));
        n = 2;
    } else if (c < 0x10000u) {
        buf[0] = (char)(0xE0u | (c >> 12));
        buf[1] = (char)(0x80u | ((c >> 6) & 0x3Fu));
        buf[2] = (char)(0x80u | (c & 0x3Fu));
        n = 3;
    } else {
        buf[0] = (char)(0xF0u | (c >> 18));
        buf[1] = (char)(0x80u | ((c >> 12) & 0x3Fu));
        buf[2] = (char)(0x80u | ((c >> 6) & 0x3Fu));
        buf[3] = (char)(0x80u | (c & 0x3Fu));
        n = 4;
    }
    lean_object * tail = lean_mk_string_from_bytes(buf, n);
    lean_object * r = lean_string_append(s, tail);
    lean_dec(tail);
    return r;
}

extern lean_obj_res ln_uk_lean_string_to_utf8_borrowed(b_lean_obj_arg s);

/* Lean 4.38 String.toByteArray / String.toUTF8 takes an owned lean_obj_arg s,
 * whereas ln_unikernel_rt.c implements Lean 4.35's borrowed signature. */
lean_obj_res lean_string_to_utf8(lean_obj_arg s) {
    lean_obj_res r = ln_uk_lean_string_to_utf8_borrowed(s);
    lean_dec(s);
    return r;
}

lean_obj_res el2_hal_dcache_cvau(uint64_t pa, uint64_t sz) {
    uint64_t p = pa & ~(uint64_t)63u;
    uint64_t end = pa + sz;
    for (; p < end; p += 64u) {
        __asm__ volatile("dc cvau, %0" :: "r"(p) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    p = pa & ~(uint64_t)63u;
    for (; p < end; p += 64u) {
        __asm__ volatile("ic ivau, %0" :: "r"(p) : "memory");
    }
    __asm__ volatile("dsb ish\n\tisb" ::: "memory");
    return lean_box(0);
}

static const uint32_t g_armv80_sha256_k[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

lean_obj_res el2_hal_sha256_blocks(uint64_t work_pa, uint64_t blk_pa, uint64_t num_blocks) {
    volatile uint32_t * h = (volatile uint32_t *)(uintptr_t)work_pa;
    const uint8_t * blk = (const uint8_t *)(uintptr_t)blk_pa;
    uint32_t w[64];
    for (uint64_t bi = 0; bi < num_blocks; bi++, blk += 64u) {
        for (unsigned i = 0; i < 16u; i++) {
            w[i] = ((uint32_t)blk[4u*i] << 24) | ((uint32_t)blk[4u*i+1u] << 16)
                 | ((uint32_t)blk[4u*i+2u] << 8) | (uint32_t)blk[4u*i+3u];
        }
        for (unsigned i = 16u; i < 64u; i++) {
            uint32_t s0 = rotr32(w[i-15u], 7) ^ rotr32(w[i-15u], 18) ^ (w[i-15u] >> 3);
            uint32_t s1 = rotr32(w[i-2u], 17) ^ rotr32(w[i-2u], 19) ^ (w[i-2u] >> 10);
            w[i] = w[i-16u] + s0 + w[i-7u] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
        for (unsigned i = 0; i < 64u; i++) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + g_armv80_sha256_k[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    return lean_box(0);
}

lean_obj_res el2_hal_debayer_raw10_fast(uint64_t cfg_pa) {
    (void)cfg_pa;
    return lean_box(0);
}
