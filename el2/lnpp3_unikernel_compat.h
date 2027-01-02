/* Compatibility shims for Lean++ v4.38.0-lnpp.3 C IR compiled against the
 * freestanding unikernel lean/lean.h runtime header.
 */
#ifndef SILO_LNPP3_UNIKERNEL_COMPAT_H
#define SILO_LNPP3_UNIKERNEL_COMPAT_H

#ifdef SILO_X86_ALLOC_ALIAS
#define ln_uk_alloc_bytes lean_alloc_small_object
#endif
#define lean_array_uset ln_uk_lean_array_uset_void
#include "lean/lean.h"
#undef lean_array_uset
#ifdef SILO_X86_ALLOC_ALIAS
#undef ln_uk_alloc_bytes
#endif

#ifndef lean_box_usize
static inline LEAN_ALWAYS_INLINE lean_obj_res lean_box_usize(size_t v) {
    lean_obj_res r = lean_alloc_ctor(0, 0, sizeof(size_t));
    lean_ctor_set_usize(r, 0, v);
    return r;
}
#endif

static inline LEAN_ALWAYS_INLINE size_t lean_usize_once(size_t * slot, lean_once_cell_t * cell, size_t (*init)(void)) {
    if (__builtin_expect(cell->state == 2u, 1)) return *slot;
    *slot = init();
    cell->state = 2u;
    return *slot;
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_mk_string_unchecked(const char * s, size_t sz, size_t len) {
    (void)len;
    return lean_mk_string_from_bytes(s, sz);
}

static inline lean_object * lean_apply_7(lean_object * f, lean_object * a1, lean_object * a2, lean_object * a3, lean_object * a4, lean_object * a5, lean_object * a6, lean_object * a7) {
    lean_object * args[7] = { a1, a2, a3, a4, a5, a6, a7 };
    return lean_apply_n(f, 7, args);
}
static inline lean_object * lean_apply_8(lean_object * f, lean_object * a1, lean_object * a2, lean_object * a3, lean_object * a4, lean_object * a5, lean_object * a6, lean_object * a7, lean_object * a8) {
    lean_object * args[8] = { a1, a2, a3, a4, a5, a6, a7, a8 };
    return lean_apply_n(f, 8, args);
}
static inline lean_object * lean_apply_9(lean_object * f, lean_object * a1, lean_object * a2, lean_object * a3, lean_object * a4, lean_object * a5, lean_object * a6, lean_object * a7, lean_object * a8, lean_object * a9) {
    lean_object * args[9] = { a1, a2, a3, a4, a5, a6, a7, a8, a9 };
    return lean_apply_n(f, 9, args);
}
static inline lean_object * lean_apply_10(lean_object * f, lean_object * a1, lean_object * a2, lean_object * a3, lean_object * a4, lean_object * a5, lean_object * a6, lean_object * a7, lean_object * a8, lean_object * a9, lean_object * a10) {
    lean_object * args[10] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 };
    return lean_apply_n(f, 10, args);
}
static inline lean_object * lean_apply_11(lean_object * f, lean_object * a1, lean_object * a2, lean_object * a3, lean_object * a4, lean_object * a5, lean_object * a6, lean_object * a7, lean_object * a8, lean_object * a9, lean_object * a10, lean_object * a11) {
    lean_object * args[11] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 };
    return lean_apply_n(f, 11, args);
}
static inline lean_object * lean_apply_12(lean_object * f, lean_object * a1, lean_object * a2, lean_object * a3, lean_object * a4, lean_object * a5, lean_object * a6, lean_object * a7, lean_object * a8, lean_object * a9, lean_object * a10, lean_object * a11, lean_object * a12) {
    lean_object * args[12] = { a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12 };
    return lean_apply_n(f, 12, args);
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_uset(lean_obj_arg a, size_t i, lean_obj_arg v) {
    if (lean_is_exclusive(a)) {
        ln_uk_lean_array_uset_void(a, i, v);
        return a;
    }
    size_t sz = lean_array_size(a);
    lean_object * r = lean_mk_empty_array_with_capacity(lean_box(sz));
    for (size_t k = 0; k < sz; k++) {
        lean_object * elem;
        if (k == i) {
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

static inline LEAN_ALWAYS_INLINE b_lean_obj_res lean_array_get_borrowed(b_lean_obj_arg def_val, b_lean_obj_arg a, b_lean_obj_arg i) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a))
            return lean_array_uget_borrowed(a, idx);
    }
    return def_val;
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        size_t sz = lean_array_size(a);
        if (idx < sz) {
            if (lean_is_exclusive(a)) {
                lean_array_uset(a, idx, v);
                return a;
            }
            lean_object * r = lean_mk_empty_array_with_capacity(lean_box(sz));
            for (size_t k = 0; k < sz; k++) {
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
    }
    lean_dec(v);
    return a;
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_uset_unique(u_lean_obj_arg a, size_t i, lean_obj_arg v) {
    lean_array_uset(a, i, v);
    return a;
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_fset_unique(u_lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    return lean_array_uset_unique(a, lean_unbox(i), v);
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_set_unique(u_lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
    if (lean_is_scalar(i)) {
        size_t idx = lean_unbox(i);
        if (idx < lean_array_size(a))
            return lean_array_uset_unique(a, idx, v);
    }
    lean_dec(v);
    return a;
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_pop_unique(u_lean_obj_arg a) {
    size_t sz = lean_to_array(a)->m_size;
    if (sz == 0) return a;
    sz--;
    lean_to_array(a)->m_size = sz;
    lean_dec(lean_to_array(a)->m_data[sz]);
    return a;
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_uswap_unique(u_lean_obj_arg a, size_t i, size_t j) {
    lean_object ** it = lean_to_array(a)->m_data;
    lean_object * v1 = it[i];
    it[i] = it[j];
    it[j] = v1;
    return a;
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_fswap_unique(u_lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    return lean_array_uswap_unique(a, lean_unbox(i), lean_unbox(j));
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_swap_unique(u_lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    if (!lean_is_scalar(i) || !lean_is_scalar(j)) return a;
    size_t ui = lean_unbox(i);
    size_t uj = lean_unbox(j);
    size_t sz = lean_to_array(a)->m_size;
    if (ui >= sz || uj >= sz) return a;
    return lean_array_uswap_unique(a, ui, uj);
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_array_push_unique(u_lean_obj_arg a, lean_obj_arg v) {
    return lean_array_push(a, v);
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_byte_array_push_unique(u_lean_obj_arg a, uint8_t b) {
    return lean_byte_array_push(a, b);
}

static inline LEAN_ALWAYS_INLINE lean_object * lean_byte_array_uset_unique(u_lean_obj_arg a, size_t i, uint8_t v) {
    lean_sarray_cptr(a)[i] = v;
    return a;
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_byte_array_set_unique(u_lean_obj_arg a, b_lean_obj_arg i, uint8_t b) {
    return lean_byte_array_set(a, i, b);
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_byte_array_fset_unique(u_lean_obj_arg a, b_lean_obj_arg i, uint8_t b) {
    return lean_byte_array_fset(a, i, b);
}

#ifndef lean_ctor_ensure_exclusive
static inline LEAN_ALWAYS_INLINE lean_obj_res lean_ctor_copy_shared(lean_obj_arg o) {
    size_t sz = (size_t)o->m_cs_sz;
    if (LEAN_UNLIKELY(sz < sizeof(lean_object))) {
        lean_internal_panic("lean_ctor_copy_shared: bad m_cs_sz");
    }
    unsigned num_objs = lean_ctor_num_objs(o);
#ifdef SILO_X86_ALLOC_ALIAS
    lean_object * r = (lean_object *)lean_alloc_small_object(sz);
#else
    lean_object * r = (lean_object *)ln_uk_alloc_bytes(sz);
#endif
    lean_set_st_header(r, lean_ptr_tag(o), num_objs);
    r->m_cs_sz = o->m_cs_sz;
    const unsigned char * src = (const unsigned char *)o + sizeof(lean_object);
    unsigned char * dst = (unsigned char *)r + sizeof(lean_object);
    for (size_t i = sizeof(lean_object); i < sz; i++) {
        dst[i - sizeof(lean_object)] = src[i - sizeof(lean_object)];
    }
    for (unsigned i = 0u; i < num_objs; i++) {
        lean_inc(lean_ctor_get(r, i));
    }
    lean_dec_ref(o);
    return r;
}

static inline LEAN_ALWAYS_INLINE lean_obj_res lean_ctor_ensure_exclusive(lean_obj_arg o) {
    if (LEAN_LIKELY(lean_is_exclusive(o))) return o;
    return lean_ctor_copy_shared(o);
}
#endif

#endif /* SILO_LNPP3_UNIKERNEL_COMPAT_H */
