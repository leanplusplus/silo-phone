/* Freestanding Lean++ v4.38.0-lnpp.3 runtime link shims for SiloX86 UEFI image */
#include "lnpp3_unikernel_compat.h"
#include <stddef.h>
#include <stdint.h>

extern void * memcpy(void * dst, const void * src, size_t n);
extern void * memmove(void * dst, const void * src, size_t n);

/* Static empty ByteArray matching lean_sarray_object layout */
static lean_sarray_object g_silo_x86_empty_bytearray = {
    .m_header = { .m_rc = 0, .m_cs_sz = 0, .m_other = 1, .m_tag = 248 /* LeanScalarArray */ },
    .m_size = 0,
    .m_capacity = 0,
};
lean_object * l_ByteArray_empty = (lean_object *)&g_silo_x86_empty_bytearray;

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

lean_obj_res lean_array_uget(b_lean_obj_arg a, size_t i) {
    lean_object * r = lean_array_uget_borrowed(a, i);
    lean_inc(r);
    return r;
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

lean_obj_res lean_array_mk(lean_obj_arg l) {
    lean_object * r = lean_mk_empty_array_with_capacity(lean_box(0));
    lean_object * cur = l;
    while (!lean_is_scalar(cur)) {
        lean_object * head = lean_ctor_get(cur, 0);
        lean_object * tail = lean_ctor_get(cur, 1);
        lean_inc(head);
        lean_inc(tail);
        lean_dec(cur);
        r = lean_array_push(r, head);
        cur = tail;
    }
    return r;
}

lean_obj_res l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_obj_arg arr, lean_obj_arg l) {
    lean_object * r = arr;
    lean_object * cur = l;
    while (!lean_is_scalar(cur)) {
        lean_object * head = lean_ctor_get(cur, 0);
        lean_object * tail = lean_ctor_get(cur, 1);
        lean_inc(head);
        lean_inc(tail);
        lean_dec(cur);
        r = lean_array_push(r, head);
        cur = tail;
    }
    return r;
}

lean_obj_res l_Array_ofFn___redArg(lean_obj_arg n_obj, lean_obj_arg f) {
    size_t n = lean_unbox(n_obj);
    lean_dec(n_obj);
    lean_object * r = lean_mk_empty_array_with_capacity(lean_box(n));
    for (size_t i = 0; i < n; i++) {
        lean_inc(f);
        lean_object * v = lean_apply_1(f, lean_box(i));
        r = lean_array_push(r, v);
    }
    lean_dec(f);
    return r;
}

lean_obj_res l_ByteArray_toList(b_lean_obj_arg a) {
    size_t sz = lean_sarray_size(a);
    const uint8_t * p = lean_sarray_cptr((lean_object *)a);
    lean_object * l = lean_box(0);
    for (size_t i = sz; i > 0; i--) {
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_box((size_t)p[i - 1]));
        lean_ctor_set(cell, 1, l);
        l = cell;
    }
    return l;
}

lean_obj_res l_String_toListImpl(lean_obj_arg s) {
    const uint8_t * p = (const uint8_t *)lean_string_cstr(s);
    size_t sz = lean_string_size(s);
    if (sz > 0) sz--;
    /* Collect codepoints forwards into a small temp list, then reverse */
    lean_object * rev = lean_box(0);
    size_t i = 0;
    while (i < sz) {
        uint32_t cp;
        uint8_t b0 = p[i];
        if ((b0 & 0x80u) == 0u) {
            cp = b0; i += 1;
        } else if ((b0 & 0xE0u) == 0xC0u && i + 1 < sz) {
            cp = ((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(p[i + 1] & 0x3Fu); i += 2;
        } else if ((b0 & 0xF0u) == 0xE0u && i + 2 < sz) {
            cp = ((uint32_t)(b0 & 0x0Fu) << 12) | ((uint32_t)(p[i + 1] & 0x3Fu) << 6) | (uint32_t)(p[i + 2] & 0x3Fu); i += 3;
        } else if ((b0 & 0xF8u) == 0xF0u && i + 3 < sz) {
            cp = ((uint32_t)(b0 & 0x07u) << 18) | ((uint32_t)(p[i + 1] & 0x3Fu) << 12) | ((uint32_t)(p[i + 2] & 0x3Fu) << 6) | (uint32_t)(p[i + 3] & 0x3Fu); i += 4;
        } else {
            cp = b0; i += 1;
        }
        lean_object * cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_box((size_t)cp));
        lean_ctor_set(cell, 1, rev);
        rev = cell;
    }
    lean_dec(s);
    lean_object * out = lean_box(0);
    while (!lean_is_scalar(rev)) {
        lean_object * head = lean_ctor_get(rev, 0);
        lean_object * tail = lean_ctor_get(rev, 1);
        lean_ctor_set(rev, 1, out);
        lean_inc(head);
        lean_dec(head);
        out = rev;
        rev = tail;
    }
    return out;
}

lean_obj_res lean_byte_array_copy_slice(
    b_lean_obj_arg src, lean_obj_arg src_off,
    lean_obj_arg dest, lean_obj_arg dest_off,
    lean_obj_arg len, uint8_t exact) {
    size_t s_off = lean_unbox(src_off);
    size_t d_off = lean_unbox(dest_off);
    size_t n = lean_unbox(len);
    lean_dec(src_off);
    lean_dec(dest_off);
    lean_dec(len);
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
        const uint8_t * sp = lean_sarray_cptr((lean_object *)src) + s_off;
        uint8_t * dp = lean_sarray_cptr(out) + d_off;
        if (n > 0u) memmove(dp, sp, n);
    } else {
        out = lean_alloc_sarray(1u, d_sz, cap);
        if (d_sz > 0u) memcpy(lean_sarray_cptr(out), lean_sarray_cptr(dest), d_sz);
        const uint8_t * sp = lean_sarray_cptr((lean_object *)src) + s_off;
        uint8_t * dp = lean_sarray_cptr(out) + d_off;
        if (n > 0u) memcpy(dp, sp, n);
        lean_dec(dest);
    }
    lean_sarray_set_size(out, new_sz);
    return out;
}

lean_obj_res l_ByteArray_extract(b_lean_obj_arg a, lean_obj_arg b, b_lean_obj_arg e) {
    size_t start = lean_unbox(b);
    size_t stop = lean_unbox(e);
    lean_dec(b);
    size_t sz = lean_sarray_size(a);
    if (stop > sz) stop = sz;
    if (start >= stop) {
        return lean_alloc_sarray(1, 0, 0);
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

/* Freestanding Init.System.Volatile & Init.Data.MutByteSlice link shims */
lean_obj_res initialize_Init_System_Volatile(uint8_t builtin) {
    (void)builtin;
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res initialize_Init_Data_MutByteSlice(uint8_t builtin) {
    (void)builtin;
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res l_MutByteSlice_zeroLoop(uint64_t addr, uint32_t rem) {
    while (rem >= 8u) {
        *(uint64_t *)(uintptr_t)addr = 0u;
        addr += 8u;
        rem -= 8u;
    }
    while (rem > 0u) {
        *(uint8_t *)(uintptr_t)addr = 0u;
        addr += 1u;
        rem -= 1u;
    }
    return lean_box(0);
}

/* Additional freestanding shims for SiloNet + SiloApps linked into SiloX86 UEFI image */
__attribute__((weak)) uint8_t l_UInt64_decEq(uint64_t a, uint64_t b) { return a == b ? 1 : 0; }
__attribute__((weak)) lean_obj_res l_UInt64_decEq___boxed(lean_obj_arg a, lean_obj_arg b) {
    uint64_t av = lean_unbox_uint64(a), bv = lean_unbox_uint64(b);
    lean_dec(a); lean_dec(b);
    return lean_box(av == bv ? 1 : 0);
}

__attribute__((weak)) lean_obj_res l_instDecidableEqUInt16___boxed(lean_obj_arg a, lean_obj_arg b) {
    uint16_t av = (uint16_t)lean_unbox(a), bv = (uint16_t)lean_unbox(b);
    return lean_box(av == bv ? 1 : 0);
}

__attribute__((weak)) uint8_t l_Option_instDecidableEq___redArg(lean_obj_arg eqInst, lean_obj_arg a, lean_obj_arg b) {
    uint8_t r = 0;
    if (lean_is_scalar(a) && lean_is_scalar(b)) {
        r = 1;
        lean_dec(eqInst);
    } else if (!lean_is_scalar(a) && !lean_is_scalar(b)) {
        lean_object * av = lean_ctor_get(a, 0); lean_inc(av);
        lean_object * bv = lean_ctor_get(b, 0); lean_inc(bv);
        lean_object * res = lean_apply_2(eqInst, av, bv);
        r = lean_unbox(res) ? 1 : 0;
        lean_dec(a); lean_dec(b);
    } else {
        lean_dec(eqInst);
        lean_dec(a); lean_dec(b);
    }
    return r;
}

__attribute__((weak)) uint8_t l_List_beq___redArg(lean_obj_arg beqInst, lean_obj_arg a, lean_obj_arg b) {
    while (!lean_is_scalar(a) && !lean_is_scalar(b)) {
        lean_object * ah = lean_ctor_get(a, 0); lean_inc(ah);
        lean_object * bh = lean_ctor_get(b, 0); lean_inc(bh);
        lean_object * at = lean_ctor_get(a, 1); lean_inc(at);
        lean_object * bt = lean_ctor_get(b, 1); lean_inc(bt);
        lean_dec(a); lean_dec(b);
        lean_inc(beqInst);
        lean_object * res = lean_apply_2(beqInst, ah, bh);
        if (!lean_unbox(res)) {
            lean_dec(beqInst); lean_dec(at); lean_dec(bt);
            return 0;
        }
        a = at; b = bt;
    }
    uint8_t eq = (lean_is_scalar(a) && lean_is_scalar(b)) ? 1 : 0;
    lean_dec(beqInst); lean_dec(a); lean_dec(b);
    return eq;
}

__attribute__((weak)) lean_obj_res l_List_repr___redArg(lean_obj_arg reprInst, lean_obj_arg xs, lean_obj_arg prec) {
    (void)reprInst; (void)xs; (void)prec;
    return lean_alloc_ctor(0, 0, 0); /* Format.nil (unreachable in router runtime) */
}
