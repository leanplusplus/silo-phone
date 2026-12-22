#include <stddef.h>
#include <stdint.h>
#include "ln_cap_abi.h"
#include "ln_fb_core.h"
#include "SiloPhoneWire.h"

#ifndef SILO_APP_MODE
#define SILO_APP_MODE 0
#endif
#define SILO_APP_LAUNCHER 0
#define SILO_APP_PHONE    1
#define SILO_APP_BEEPER   2
#define SILO_APP_VAULT    3
#define SILO_APP_SETTINGS 4

#define SILO_SECRET_CANARY   0xDEADBEEFCAFE5110ULL
#define FB_STR_ARENA_CAP     65536u
#define FB_GLYPH_CACHE_BYTES (2u * 1024u * 1024u)
#define EL1_STATE_OFFSET     0x00200000ULL
#define EL1_STATE_MAX_BYTES  65536u
#define FB_ARENA_OFFSET      0x00300000ULL
#define EL1_UI_STATE_MAGIC   0x53494C4F55493130ULL /* "SILOUI10" */
#define EL1_JSON_BUF_CAP     12288u
#define EL1_WIFI_SHM_OFF     1024u
#define EL1_WIFI_SHM_MAGIC   0x57494649u /* "WIFI" */
#define EL1_WIFI_JOIN_OFF    1536u
#define EL1_BEEPER_SHM_OFF   0x2000u
#define EL1_BEEPER_SHM_MAGIC 0x42454550u /* "BEEP" */
#define EL1_BEEPER_REQ_OFF   0x3800u

struct el1_wifi_ap_shm {
    char     ssid[33];
    uint8_t  slen;
    int8_t   rssi;
    uint8_t  ch;
    uint8_t  rsn;
    uint8_t  pad[3];
};

struct el1_wifi_shm {
    uint32_t magic;
    uint32_t dhcp_ip;
    uint32_t scan_gen;
    uint8_t  booted;
    uint8_t  ap_cnt;
    uint8_t  join_state; /* 0=idle, 1=scanning, 2=joining, 3=connected, 4=failed */
    uint8_t  cur_ssid_len;
    char     cur_ssid[36];
    char     status_msg[48];
    struct el1_wifi_ap_shm aps[8];
};

struct el1_wifi_join_req {
    uint8_t  ssid_len;
    uint8_t  psk_len;
    uint8_t  rsvd[2];
    char     ssid[32];
    char     psk[64];
};

_Static_assert(sizeof(struct el1_wifi_shm) <= (EL1_WIFI_JOIN_OFF - EL1_WIFI_SHM_OFF),
               "el1_wifi_shm must fit in shared_region_base + [1024, 1536)");
_Static_assert(sizeof(struct el1_wifi_join_req) <= 128u,
               "el1_wifi_join_req must fit in shared_region_base + [1536, 1664)");

struct el1_beeper_chat_shm {
    char    chat_id[48];
    char    title[36];
    char    network[16];
    char    preview[56];
    uint8_t chat_id_len;
    uint8_t title_len;
    uint8_t net_len;
    uint8_t unread;
};

struct el1_beeper_msg_shm {
    char    sender[28];
    char    text[128];
    uint8_t sender_len;
    uint8_t text_len;
    uint8_t is_sender;
    uint8_t pad;
};

struct el1_beeper_shm {
    uint32_t magic;
    uint32_t gen;
    uint16_t http_status;
    uint8_t  configured;
    uint8_t  state;
    uint8_t  chat_cnt;
    uint8_t  msg_cnt;
    uint8_t  active_chat_idx;
    uint8_t  total_unread;
    char     host_str[24];
    char     status_msg[48];
    uint8_t  rsvd[8];
    struct el1_beeper_chat_shm chats[6];
    struct el1_beeper_msg_shm  msgs[8];
};

struct el1_beeper_req {
    uint8_t chat_idx;
    uint8_t msg_len;
    uint8_t recip_len;
    uint8_t kind; /* 0=reply existing chat, 1=start new chat/SMS */
    char    msg[128];
    char    recip[48];
};

_Static_assert(sizeof(struct el1_beeper_chat_shm) == 160u, "beeper_chat_shm 160 B");
_Static_assert(sizeof(struct el1_beeper_msg_shm) == 160u, "beeper_msg_shm 160 B");
_Static_assert(sizeof(struct el1_beeper_shm) == 2336u, "beeper_shm 2336 B");
_Static_assert(sizeof(struct el1_beeper_req) <= 256u, "beeper_req <= 256 B");

/* Persistent interactive UI state placed at guest_base + 0x0020_0000
 * (outside .bss, strictly below EL1 stack at 0x0021_0000..0x0030_0000). */
struct el1_ui_state {
    uint64_t    magic;
    uint64_t    vp_packed;
    uint32_t    selected_tab;   /* 0=Phone, 1=Beeper, 2=Vault, 3=Settings */
    int32_t     scroll_px;
    uint32_t    call_route;     /* 0=WI-FI 7 SIP/RTP, 1=5G MODEM SIT */
    uint32_t    wifi_prof_idx;
    uint64_t    last_flags;
    uint64_t    last_dial_bcd;
    uint64_t    last_pack70;
    uint64_t    last_pack71;
    uint32_t    last_tab;
    uint32_t    last_route;
    uint8_t     wifi_view;      /* 0=Settings home, 1=AP Picker, 2=Password Keyboard */
    uint8_t     wifi_kbd_mode;  /* 0=abc, 1=ABC, 2=SYM */
    uint8_t     wifi_show_pw;   /* 0=masked, 1=plaintext */
    uint8_t     wifi_sel_rsn;
    uint8_t     wifi_sel_ssid_len;
    uint8_t     wifi_pw_len;
    uint8_t     last_wifi_view;
    uint8_t     last_wifi_kbd;
    uint8_t     last_wifi_pw_len;
    uint8_t     last_wifi_show;
    uint8_t     wifi_pad[2];
    uint32_t    last_wifi_gen;
    char        wifi_sel_ssid[33];
    char        wifi_pw[65];
    uint8_t     beeper_view;    /* 0=Inbox, 1=Thread + Reply Keyboard, 2=New Chat/SMS Compose */
    uint8_t     beeper_sel_idx;
    uint8_t     beeper_kbd_mode;
    uint8_t     beeper_msg_len;
    uint8_t     beeper_recip_len;
    uint8_t     beeper_compose_field; /* 0=To, 1=Message */
    uint8_t     last_beeper_view;
    uint8_t     last_beeper_sel;
    uint8_t     last_beeper_kbd;
    uint8_t     last_beeper_len;
    uint8_t     last_beeper_recip_len;
    uint8_t     last_beeper_compose_field;
    uint32_t    last_beeper_gen;
    char        beeper_msg[121];
    char        beeper_recip[49];
    ln_fb_ctx_t ctx;
    char        json_buf[EL1_JSON_BUF_CAP];
};

_Static_assert(sizeof(struct el1_ui_state) <= EL1_STATE_MAX_BYTES,
               "el1_ui_state must fit below EL1 stack (<= 65536 B)");

/* Fast aligned 64-bit freestanding memory primitives (-mstrict-align safe) */
void * memcpy(void * dst, const void * src, size_t n) {
    uint8_t * d = (uint8_t *)dst;
    const uint8_t * s = (const uint8_t *)src;
    if ((((uintptr_t)d | (uintptr_t)s) & 7u) == 0u) {
        uint64_t * d64 = (uint64_t *)d;
        const uint64_t * s64 = (const uint64_t *)s;
        size_t q = n >> 3;
        for (size_t i = 0; i < q; i++) d64[i] = s64[i];
        d += q << 3;
        s += q << 3;
        n &= 7u;
    }
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

void * memset(void * dst, int c, size_t n) {
    uint8_t * d = (uint8_t *)dst;
    uint8_t b = (uint8_t)c;
    while (n > 0u && (((uintptr_t)d & 7u) != 0u)) {
        *d++ = b;
        n--;
    }
    if (n >= 8u) {
        uint64_t w = (uint64_t)b * 0x0101010101010101ULL;
        uint64_t * d64 = (uint64_t *)d;
        size_t q = n >> 3;
        for (size_t i = 0; i < q; i++) d64[i] = w;
        d += q << 3;
        n &= 7u;
    }
    for (size_t i = 0; i < n; i++) d[i] = b;
    return dst;
}

void * memmove(void * dst, const void * src, size_t n) {
    uint8_t * d = (uint8_t *)dst;
    const uint8_t * s = (const uint8_t *)src;
    if (d == s || n == 0u) return dst;
    if (d < s) {
        return memcpy(dst, src, n);
    }
    d += n;
    s += n;
    if ((((uintptr_t)d | (uintptr_t)s) & 7u) == 0u) {
        size_t q = n >> 3;
        for (size_t i = 0; i < q; i++) {
            d -= 8u;
            s -= 8u;
            *(uint64_t *)d = *(const uint64_t *)s;
        }
        n &= 7u;
    }
    for (size_t i = 0; i < n; i++) {
        *--d = *--s;
    }
    return dst;
}

/* Fast 8-byte-aligned little-endian FNV-1a 64-bit hash (bit-for-bit identical to byte-wise) */
static uint64_t fnv1a64(const void * data, size_t len) {
    const uint8_t * p = (const uint8_t *)data;
    uint64_t h = 14695981039346656037ULL;
    while (len > 0u && (((uintptr_t)p & 7u) != 0u)) {
        h ^= (uint64_t)(*p++);
        h *= 1099511628211ULL;
        len--;
    }
    while (len >= 8u) {
        uint64_t w = *(const uint64_t *)p;
        h ^= (w & 0xFFu);         h *= 1099511628211ULL;
        h ^= ((w >> 8)  & 0xFFu); h *= 1099511628211ULL;
        h ^= ((w >> 16) & 0xFFu); h *= 1099511628211ULL;
        h ^= ((w >> 24) & 0xFFu); h *= 1099511628211ULL;
        h ^= ((w >> 32) & 0xFFu); h *= 1099511628211ULL;
        h ^= ((w >> 40) & 0xFFu); h *= 1099511628211ULL;
        h ^= ((w >> 48) & 0xFFu); h *= 1099511628211ULL;
        h ^= (w >> 56);           h *= 1099511628211ULL;
        p += 8u;
        len -= 8u;
    }
    while (len > 0u) {
        h ^= (uint64_t)(*p++);
        h *= 1099511628211ULL;
        len--;
    }
    return h;
}

/* Fast 64-bit word hash for interactive cmd=1 frames (non-zero) */
static uint64_t fb_hash_fast_u64(const void * data, size_t len) {
    const uint64_t * w = (const uint64_t *)data;
    size_t n = len >> 3;
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= w[i];
        h *= 1099511628211ULL;
    }
    return (h == 0ULL) ? 1ULL : h;
}

static int str_eq_el1(const char * a, const char * b) {
    while (*a && *b) {
        if (*a != *b) return 0;
        a++;
        b++;
    }
    return *a == *b;
}

#if SILO_APP_MODE == SILO_APP_LAUNCHER
static int str_starts_with_el1(const char * s, const char * pfx) {
    while (*pfx) {
        if (*s != *pfx) return 0;
        s++;
        pfx++;
    }
    return 1;
}
#endif

static uintptr_t align16(uintptr_t addr) {
    return (addr + (uintptr_t)15u) & ~(uintptr_t)15u;
}

static uint64_t call_hvc(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) {
    register uint64_t x0 __asm__("x0") = op;
    register uint64_t x1 __asm__("x1") = a0;
    register uint64_t x2 __asm__("x2") = a1;
    register uint64_t x3 __asm__("x3") = a2;
    __asm__ __volatile__("hvc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3) : "memory");
    return x0;
}

static uint64_t call_smc(uint64_t fid) {
    register uint64_t x0 __asm__("x0") = fid;
    __asm__ __volatile__("smc #0" : "+r"(x0) :: "memory");
    return x0;
}

/* Single exact 32-bit LDR instruction targeting x0 so EL2 can skip cleanly on Stage-2 abort */
static uint64_t try_steal_silo_ram(uint64_t addr) {
    register uint64_t x0 __asm__("x0") = addr;
    __asm__ __volatile__("ldr x0, [x0]" : "+r"(x0) :: "memory");
    return x0;
}

static void fb_dcache_civac(uintptr_t addr, size_t len) {
    uintptr_t p = addr & ~(uintptr_t)63u;
    uintptr_t end = addr + len;
    while (p < end) {
        __asm__ __volatile__("dc civac, %0" :: "r"(p) : "memory");
        p += 64u;
    }
    __asm__ __volatile__("dsb sy" ::: "memory");
}

static int fb_str_contains(const char * hay, const char * needle) {
    size_t nlen = 0u;
    while (needle[nlen] != '\0') nlen++;
    if (nlen == 0u) return 1;
    for (size_t i = 0u; hay[i] != '\0'; i++) {
        size_t j = 0u;
        while (j < nlen && hay[i + j] == needle[j]) j++;
        if (j == nlen) return 1;
    }
    return 0;
}

static int fb_cap_call(uint64_t shared_base, uint64_t id, const char * name,
                       const char * args_json, char * resp_out, size_t resp_cap) {
    static char req_json[2048];
    struct ln_cap_json_ring * req = ln_cap_get_req_ring((uintptr_t)shared_base);
    struct ln_cap_json_ring * resp = ln_cap_get_resp_ring((uintptr_t)shared_base);

    fb_dcache_civac((uintptr_t)req, 192u);
    fb_dcache_civac((uintptr_t)resp, 192u);
    if (req->magic != LN_CAP_JSON_RING_MAGIC || resp->magic != LN_CAP_JSON_RING_MAGIC) {
        return 0;
    }

    size_t pos = 0u;
    const char * pfx = "{\"id\":";
    for (size_t i = 0u; pfx[i] != '\0'; i++) req_json[pos++] = pfx[i];
    {
        char tmp[24];
        int tn = 0;
        uint64_t v = id;
        if (v == 0ULL) tmp[tn++] = '0';
        else { while (v > 0ULL && tn < 24) { tmp[tn++] = (char)('0' + (v % 10ULL)); v /= 10ULL; } }
        while (tn > 0) req_json[pos++] = tmp[--tn];
    }
    const char * mid = ",\"name\":\"";
    for (size_t i = 0u; mid[i] != '\0'; i++) req_json[pos++] = mid[i];
    for (size_t i = 0u; name[i] != '\0' && pos + 32u < sizeof(req_json); i++) req_json[pos++] = name[i];
    const char * mid2 = "\",\"args\":";
    for (size_t i = 0u; mid2[i] != '\0'; i++) req_json[pos++] = mid2[i];
    for (size_t i = 0u; args_json[i] != '\0' && pos + 4u < sizeof(req_json); i++) req_json[pos++] = args_json[i];
    req_json[pos++] = '}';
    req_json[pos] = '\0';

    uint32_t slot_idx = req->head % LN_CAP_JSON_RING_SLOTS;
    if (ln_cap_json_push(req, id, (const uint8_t *)req_json, (uint32_t)pos, 0u) != 0) return 0;
    fb_dcache_civac((uintptr_t)&req->slots[slot_idx], 64u + pos);
    fb_dcache_civac((uintptr_t)req, 192u);

    if (ln_cap_hvc_call(0ULL, 0ULL) == 0ULL) return 0;

    fb_dcache_civac((uintptr_t)resp, 192u);
    while (resp->tail != resp->head) {
        uint32_t ridx = resp->tail % LN_CAP_JSON_RING_SLOTS;
        fb_dcache_civac((uintptr_t)&resp->slots[ridx], sizeof(struct ln_cap_json_slot));
        uint64_t out_id = 0ULL;
        uint32_t out_len = 0u;
        uint32_t out_flags = 0u;
        if (ln_cap_json_pop(resp, &out_id, (uint8_t *)resp_out, (uint32_t)(resp_cap - 1u),
                            &out_len, &out_flags) == 1) {
            fb_dcache_civac((uintptr_t)resp, 192u);
            if (out_id == id && out_len < resp_cap) {
                resp_out[out_len] = '\0';
                return 1;
            }
        } else {
            break;
        }
    }
    return 0;
}

/* ============================================================================
 * Arena & Persistent State Helpers
 * ============================================================================ */

struct el1_arena {
    uint32_t *          fb;
    uint16_t *          owner;
    ln_fb_glyph_t *     glyphs;
    ln_fb_node_t *      nodes;
    ln_fb_json_node_t * json_nodes;
    char *              str_arena;
    ln_ttf_scratch_t *  ttf_scratch;
    ln_fb_issue_t *     issues;
    void *              glyph_cache;
    size_t              fb_bytes;
    size_t              owner_bytes;
    size_t              glyphs_bytes;
    size_t              nodes_bytes;
    size_t              jnodes_bytes;
    size_t              str_bytes;
    size_t              scratch_bytes;
    size_t              issues_bytes;
    size_t              glyph_cache_bytes;
    int                 ok;
};

static void fill_default_cfg(ln_fb_config_t * cfg) {
    ln_fb_default_config(cfg);
    cfg->width_px = LN_SIM_FB_WIDTH_PX;
    cfg->height_px = LN_SIM_FB_HEIGHT_PX;
    cfg->scale = LN_SIM_FB_SCALE;
    cfg->safe_top_px = LN_SIM_FB_SAFE_TOP_PX;
    cfg->safe_bottom_px = LN_SIM_FB_SAFE_BOTTOM_PX;
    cfg->dark = LN_SIM_FB_DARK;
    cfg->text_scale = 1.0f;
}

static void layout_arena(const ln_fb_config_t * cfg, uint64_t guest_base, uint64_t guest_limit,
                         struct el1_arena * a) {
    size_t npx = (size_t)cfg->width_px * (size_t)cfg->height_px;
    a->fb_bytes      = npx * sizeof(uint32_t);
    a->owner_bytes   = npx * sizeof(uint16_t);
    a->glyphs_bytes  = (size_t)LN_FB_MAX_GLYPHS * sizeof(ln_fb_glyph_t);
    a->nodes_bytes   = (size_t)LN_FB_MAX_NODES * sizeof(ln_fb_node_t);
    a->jnodes_bytes  = (size_t)LN_FB_MAX_JSON_NODES * sizeof(ln_fb_json_node_t);
    a->str_bytes     = (size_t)FB_STR_ARENA_CAP;
    a->scratch_bytes     = sizeof(ln_ttf_scratch_t);
    a->issues_bytes      = (size_t)LN_FB_MAX_ISSUES * sizeof(ln_fb_issue_t);
    a->glyph_cache_bytes = (size_t)FB_GLYPH_CACHE_BYTES;

    uintptr_t limit = (uintptr_t)guest_limit;
    uintptr_t cur = align16((uintptr_t)(guest_base + FB_ARENA_OFFSET));
    a->fb          = (uint32_t *)cur;          cur = align16(cur + a->fb_bytes);
    a->owner       = (uint16_t *)cur;          cur = align16(cur + a->owner_bytes);
    a->glyphs      = (ln_fb_glyph_t *)cur;     cur = align16(cur + a->glyphs_bytes);
    a->nodes       = (ln_fb_node_t *)cur;      cur = align16(cur + a->nodes_bytes);
    a->json_nodes  = (ln_fb_json_node_t *)cur; cur = align16(cur + a->jnodes_bytes);
    a->str_arena   = (char *)cur;              cur = align16(cur + a->str_bytes);
    a->ttf_scratch = (ln_ttf_scratch_t *)cur;  cur = align16(cur + a->scratch_bytes);
    a->issues      = (ln_fb_issue_t *)cur;     cur = align16(cur + a->issues_bytes);
    a->glyph_cache = (void *)cur;              cur = align16(cur + a->glyph_cache_bytes);

    a->ok = (cur >= (uintptr_t)guest_base && cur <= limit);
}

static int init_ctx_in_arena(ln_fb_ctx_t * ctx, const ln_fb_config_t * cfg,
                             const struct el1_arena * a) {
    int rc = ln_fb_init(ctx, cfg, a->fb, a->owner,
                        a->glyphs, LN_FB_MAX_GLYPHS,
                        a->nodes, LN_FB_MAX_NODES,
                        a->json_nodes, LN_FB_MAX_JSON_NODES,
                        a->str_arena, (int)FB_STR_ARENA_CAP,
                        a->ttf_scratch);
    if (rc == 0) {
        ln_fb_set_glyph_cache(ctx, a->glyph_cache, a->glyph_cache_bytes);
    }
    return rc;
}

static void fill_cfg_for_vp(ln_fb_config_t * cfg, uint64_t vp_packed) {
    if (vp_packed == ((1080ULL << 16) | 2424ULL)) {
        ln_fb_default_config(cfg);
        cfg->width_px = 1080;
        cfg->height_px = 2424;
        cfg->scale = 2.625f;
        cfg->safe_top_px = 152;
        cfg->safe_bottom_px = 2424;
        cfg->dark = 1;
        cfg->text_scale = 1.0f;
    } else {
        fill_default_cfg(cfg);
    }
}

static int init_persistent_state(struct el1_ui_state * st, const ln_fb_config_t * cfg,
                                 const struct el1_arena * a) {
    st->magic = EL1_UI_STATE_MAGIC;
    st->vp_packed = ((uint64_t)cfg->width_px << 16) | (uint64_t)cfg->height_px;
    st->selected_tab = (uint32_t)SILO_APP_MODE;
    st->scroll_px = 0;
    st->call_route = 0u;
    st->wifi_prof_idx = 0u;
    st->last_flags = ~0ULL;
    st->last_dial_bcd = 0ULL;
    st->last_pack70 = 0ULL;
    st->last_pack71 = 0ULL;
    st->last_tab = 0xFFu;
    st->last_route = 0xFFu;
    st->wifi_view = 0u;
    st->wifi_kbd_mode = 0u;
    st->wifi_show_pw = 0u;
    st->wifi_sel_rsn = 0u;
    st->wifi_sel_ssid_len = 0u;
    st->wifi_pw_len = 0u;
    st->last_wifi_view = 0xFFu;
    st->last_wifi_kbd = 0xFFu;
    st->last_wifi_pw_len = 0xFFu;
    st->last_wifi_show = 0xFFu;
    st->wifi_pad[0] = 0u;
    st->wifi_pad[1] = 0u;
    st->last_wifi_gen = 0xFFFFFFFFu;
    memset(st->wifi_sel_ssid, 0, sizeof(st->wifi_sel_ssid));
    memset(st->wifi_pw, 0, sizeof(st->wifi_pw));
    st->beeper_view = 0u;
    st->beeper_sel_idx = 0u;
    st->beeper_kbd_mode = 0u;
    st->beeper_msg_len = 0u;
    st->beeper_recip_len = 0u;
    st->beeper_compose_field = 0u;
    st->last_beeper_view = 0xFFu;
    st->last_beeper_sel = 0xFFu;
    st->last_beeper_kbd = 0xFFu;
    st->last_beeper_len = 0xFFu;
    st->last_beeper_recip_len = 0xFFu;
    st->last_beeper_compose_field = 0xFFu;
    st->last_beeper_gen = 0xFFFFFFFFu;
    memset(st->beeper_msg, 0, sizeof(st->beeper_msg));
    memset(st->beeper_recip, 0, sizeof(st->beeper_recip));
    memset(st->json_buf, 0, sizeof(st->json_buf));
    return init_ctx_in_arena(&st->ctx, cfg, a);
}

/* ============================================================================
 * Zero-Heap, Zero-Libc Wire JSON Builder (matches SiloPhone.view schema)
 * ============================================================================ */

struct jbuf {
    char * buf;
    int    len;
    int    cap;
    int    overflow;
};

static void jb_ch(struct jbuf * j, char c) {
    if (j->len + 1 >= j->cap) {
        j->overflow = 1;
        return;
    }
    j->buf[j->len++] = c;
    j->buf[j->len] = '\0';
}

static void jb_raw(struct jbuf * j, const char * s) {
    while (*s) {
        jb_ch(j, *s++);
        if (j->overflow) return;
    }
}

static void jb_qstr(struct jbuf * j, const char * s) {
    jb_ch(j, '"');
    while (*s && !j->overflow) {
        unsigned char c = (unsigned char)(*s++);
        if (c == '"' || c == '\\') {
            jb_ch(j, '\\');
            jb_ch(j, (char)c);
        } else if (c >= 0x20u && c != 0x7Fu) {
            jb_ch(j, (char)c);
        } else {
            jb_ch(j, ' ');
        }
    }
    jb_ch(j, '"');
}

#if SILO_APP_MODE != SILO_APP_VAULT
static void jb_u64(struct jbuf * j, uint64_t v) {
    char tmp[24];
    int n = 0;
    if (v == 0ULL) {
        jb_ch(j, '0');
        return;
    }
    while (v > 0ULL && n < 24) {
        tmp[n++] = (char)('0' + (v % 10ULL));
        v /= 10ULL;
    }
    while (n > 0) jb_ch(j, tmp[--n]);
}
#endif

#if SILO_APP_MODE == SILO_APP_BEEPER
static void jb_u2(struct jbuf * j, uint32_t v) {
    if (v > 99u) v = 99u;
    jb_ch(j, (char)('0' + (v / 10u)));
    jb_ch(j, (char)('0' + (v % 10u)));
}
#endif

static void jb_bool(struct jbuf * j, int v) {
    jb_raw(j, v ? "true" : "false");
}

static void zeroize_volatile_el1(void * p, uint32_t n) {
    volatile uint8_t * vp = (volatile uint8_t *)p;
    for (uint32_t i = 0u; i < n; i++) vp[i] = 0u;
}

#if SILO_APP_MODE == SILO_APP_BEEPER || SILO_APP_MODE == SILO_APP_SETTINGS
static void jb_text_decor(struct jbuf * j, const char * s, const char * style,
                          const char * tone, int centered, int mono, int badge) {
    jb_raw(j, "{\"decor\":{\"badge\":"); jb_bool(j, badge);
    jb_raw(j, ",\"centered\":"); jb_bool(j, centered);
    jb_raw(j, ",\"chevron\":false,\"key\":\"\",\"menu\":false,\"mono\":"); jb_bool(j, mono);
    jb_raw(j, ",\"pointer\":\"\",\"selectable\":false,\"selected\":false,\"swipe\":\"none\",\"symbol\":\"\",\"tone\":");
    jb_qstr(j, tone);
    jb_raw(j, "},\"s\":"); jb_qstr(j, s);
    jb_raw(j, ",\"style\":"); jb_qstr(j, style);
    jb_raw(j, ",\"t\":\"text\"}");
}
#endif

#if SILO_APP_MODE == SILO_APP_PHONE || SILO_APP_MODE == SILO_APP_VAULT || SILO_APP_MODE == SILO_APP_SETTINGS
static void jb_labeled(struct jbuf * j, const char * label, const char * value) {
    jb_raw(j, "{\"label\":"); jb_qstr(j, label);
    jb_raw(j, ",\"t\":\"labeled\",\"value\":"); jb_qstr(j, value);
    jb_ch(j, '}');
}
#endif

#if SILO_APP_MODE == SILO_APP_SETTINGS
static void jb_toggle(struct jbuf * j, const char * label, int on) {
    jb_raw(j, "{\"label\":"); jb_qstr(j, label);
    jb_raw(j, ",\"on\":"); jb_bool(j, on);
    jb_raw(j, ",\"t\":\"toggle\"}");
}
#endif

static void jb_button(struct jbuf * j, const char * label, const char * role, int enabled) {
    jb_raw(j, "{\"disabled\":"); jb_bool(j, !enabled);
    jb_raw(j, ",\"enabled\":"); jb_bool(j, enabled);
    jb_raw(j, ",\"label\":"); jb_qstr(j, label);
    jb_raw(j, ",\"role\":"); jb_qstr(j, role);
    jb_raw(j, ",\"t\":\"button\"}");
}

#if SILO_APP_MODE == SILO_APP_SETTINGS
static const char * s2mpu_label(uint32_t code) {
    if (code == 1u) return "CAGED 2MB";
    if (code == 2u) return "OPEN";
    return "DENY";
}
#endif

#if SILO_APP_MODE == SILO_APP_PHONE
static void format_dial_bcd(uint64_t bcd, uint32_t len, char out[20]) {
    if (len > 15u) len = 15u;
    if (len == 0u) {
        out[0] = '-'; out[1] = '\0';
        return;
    }
    for (uint32_t i = 0u; i < len; i++) {
        uint32_t shift = (len - 1u - i) << 2;
        uint32_t nib = (uint32_t)((bcd >> shift) & 0xFu);
        if (nib <= 9u) out[i] = (char)('0' + nib);
        else if (nib == 10u) out[i] = '*';
        else if (nib == 11u) out[i] = '#';
        else out[i] = '?';
    }
    out[len] = '\0';
}

static void format_len_ratio(uint32_t len, char out[16]) {
    if (len > 15u) len = 15u;
    out[0] = (char)('0' + (len / 10u));
    out[1] = (char)('0' + (len % 10u));
    out[2] = '/'; out[3] = '1'; out[4] = '5'; out[5] = '\0';
}

static void format_mmss(uint32_t sec, char out[16]) {
    if (sec > 5999u) sec = 5999u;
    uint32_t m = sec / 60u;
    uint32_t s = sec % 60u;
    out[0] = (char)('0' + (m / 10u));
    out[1] = (char)('0' + (m % 10u));
    out[2] = ':';
    out[3] = (char)('0' + (s / 10u));
    out[4] = (char)('0' + (s % 10u));
    out[5] = '\0';
}
#endif

#if SILO_APP_MODE == SILO_APP_BEEPER || SILO_APP_MODE == SILO_APP_SETTINGS
static void build_net_summary(uint32_t cell_up, uint32_t wifi_ready, uint32_t ping_rtt_ms,
                              uint32_t http_status, struct jbuf * j) {
    jb_raw(j, "{\"label\":\"Network\",\"t\":\"labeled\",\"value\":\"");
    if (http_status == 200u && cell_up) {
        jb_raw(j, "HTTP 200 | LTE ");
        jb_u64(j, ping_rtt_ms);
        jb_raw(j, "ms");
    } else if (http_status == 200u) {
        jb_raw(j, "HTTP 200");
    } else if (cell_up && ping_rtt_ms > 0u) {
        jb_raw(j, "LTE Up | ");
        jb_u64(j, ping_rtt_ms);
        jb_raw(j, "ms");
    } else if (cell_up) {
        jb_raw(j, "LTE Up");
    } else if (wifi_ready) {
        jb_raw(j, "Wi-Fi Ready");
    } else {
        jb_raw(j, "Idle");
    }
    jb_raw(j, "\"}");
}

static uint32_t utf8_safe_prefix_len(const char * s, uint32_t max_len) {
    uint32_t n = 0u;
    while (n < max_len && s[n] != '\0') n++;
    while (n > 0u && (((uint8_t)s[n] & 0xC0u) == 0x80u)) n--;
    if (n > 0u && ((uint8_t)s[n - 1u] >= 0xC0u)) {
        uint8_t lead = (uint8_t)s[n - 1u];
        uint32_t need = (lead >= 0xF0u) ? 4u : ((lead >= 0xE0u) ? 3u : 2u);
        if (n + need - 1u > max_len || s[n] == '\0') n--;
    }
    return n;
}

static void jb_escaped(struct jbuf * j, const char * s, uint32_t max_len) {
    if (!s) return;
    uint32_t lim = utf8_safe_prefix_len(s, max_len);
    for (uint32_t i = 0u; i < lim && s[i] != '\0'; i++) {
        uint8_t ch = (uint8_t)s[i];
        if (ch < 0x20u || ch == 0x7Fu) continue;
        if (ch == '"' || ch == '\\') {
            jb_ch(j, '\\');
        }
        jb_ch(j, (char)ch);
    }
}

#if SILO_APP_MODE == SILO_APP_BEEPER
static void utf8_pop_last(char * buf, uint8_t * len_p) {
    while (*len_p > 0u && (((uint8_t)buf[*len_p - 1u] & 0xC0u) == 0x80u)) {
        (*len_p)--;
        buf[*len_p] = '\0';
    }
    if (*len_p > 0u) {
        (*len_p)--;
        buf[*len_p] = '\0';
    }
}
#endif

#if SILO_APP_MODE == SILO_APP_SETTINGS
static void format_ipv4_el1(uint32_t ip_be, char out[20]) {
    uint32_t p = 0u;
    uint32_t oct[4] = {
        (ip_be >> 24) & 0xFFu,
        (ip_be >> 16) & 0xFFu,
        (ip_be >> 8) & 0xFFu,
        ip_be & 0xFFu
    };
    for (uint32_t oi = 0u; oi < 4u; oi++) {
        uint32_t v = oct[oi];
        if (v >= 100u) out[p++] = (char)('0' + (v / 100u));
        if (v >= 10u)  out[p++] = (char)('0' + ((v / 10u) % 10u));
        out[p++] = (char)('0' + (v % 10u));
        if (oi < 3u) out[p++] = '.';
    }
    out[p] = '\0';
}
#endif

static void jb_labeled_esc(struct jbuf * j, const char * label, const char * val, uint32_t max_len) {
    jb_raw(j, "{\"label\":\"");
    jb_raw(j, label);
    jb_raw(j, "\",\"t\":\"labeled\",\"value\":\"");
    jb_escaped(j, val, max_len);
    jb_raw(j, "\"}");
}

#if SILO_APP_MODE == SILO_APP_BEEPER || SILO_APP_MODE == SILO_APP_SETTINGS
static void jb_input_esc(struct jbuf * j, const char * kind, const char * label,
                         const char * ph, const char * val, uint32_t max_len) {
    jb_raw(j, "{\"kind\":\"");
    jb_raw(j, kind);
    jb_raw(j, "\",\"label\":\"");
    jb_raw(j, label);
    jb_raw(j, "\",\"placeholder\":\"");
    jb_raw(j, ph);
    jb_raw(j, "\",\"submits\":false,\"t\":\"input\",\"value\":\"");
    jb_escaped(j, val, max_len);
    jb_raw(j, "\"}");
}
#endif

static void jb_button_esc(struct jbuf * j, const char * label, uint32_t max_len,
                          const char * role, int enabled) {
    jb_raw(j, "{\"disabled\":");
    jb_raw(j, enabled ? "false" : "true");
    jb_raw(j, ",\"enabled\":");
    jb_raw(j, enabled ? "true" : "false");
    jb_raw(j, ",\"label\":\"");
    jb_escaped(j, label, max_len);
    jb_raw(j, "\",\"role\":\"");
    jb_raw(j, role);
    jb_raw(j, "\",\"t\":\"button\"}");
}

static void build_kbd_row(struct jbuf * j, const char * const * keys, uint32_t nkeys,
                          int primary_last) {
    jb_raw(j, "{\"c\":[");
    for (uint32_t i = 0u; i < nkeys; i++) {
        if (i > 0u) jb_ch(j, ',');
        const char * role = (primary_last && (i + 1u == nkeys)) ? "primary" : "secondary";
        jb_button_esc(j, keys[i], 8u, role, 1);
    }
    jb_raw(j, "],\"t\":\"row\"}");
}

static void build_kbd_section(struct jbuf * j, uint8_t kbd_mode, const char * submit_lbl) {
    static const char * const r0[] = { "1","2","3","4","5","6","7","8","9","0" };
    jb_raw(j, "{\"c\":[");
    if (kbd_mode == 1u) {
        static const char * const r1[] = { "Q","W","E","R","T","Y","U","I","O","P" };
        static const char * const r2[] = { "A","S","D","F","G","H","J","K","L" };
        static const char * const r3[] = { "aa","Z","X","C","V","B","N","M","<=" };
        const char * r4[4] = { "SYM","SPC","CLR", submit_lbl };
        build_kbd_row(j, r0, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r1, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r2, 9u, 0);  jb_ch(j, ',');
        build_kbd_row(j, r3, 9u, 0);  jb_ch(j, ',');
        build_kbd_row(j, r4, 4u, 1);
    } else if (kbd_mode == 2u) {
        static const char * const r1[] = { "!","@","#","$","%","^","&","*","(",")" };
        static const char * const r2[] = { "-","_","=","+","[","]","{","}","\\","|" };
        static const char * const r3[] = { ";",":","'","\"",",",".","<",">","/","?" };
        static const char * const r4[] = { "abc","~","`","SPC","CLR","<=" };
        const char * r5[1] = { submit_lbl };
        build_kbd_row(j, r0, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r1, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r2, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r3, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r4, 6u, 0);  jb_ch(j, ',');
        build_kbd_row(j, r5, 1u, 1);
    } else {
        static const char * const r1[] = { "q","w","e","r","t","y","u","i","o","p" };
        static const char * const r2[] = { "a","s","d","f","g","h","j","k","l" };
        static const char * const r3[] = { "Aa","z","x","c","v","b","n","m","<=" };
        const char * r4[4] = { "SYM","SPC","CLR", submit_lbl };
        build_kbd_row(j, r0, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r1, 10u, 0); jb_ch(j, ',');
        build_kbd_row(j, r2, 9u, 0);  jb_ch(j, ',');
        build_kbd_row(j, r3, 9u, 0);  jb_ch(j, ',');
        build_kbd_row(j, r4, 4u, 1);
    }
    jb_raw(j, "],\"footer\":\"Aa/aa: case | SYM/abc: symbols | <=: del\",\"header\":\"Keyboard\",\"t\":\"section\"}");
}
#endif

#if SILO_APP_MODE == SILO_APP_SETTINGS
static void build_ap_label(uint32_t idx, const struct el1_wifi_ap_shm * ap, char out[64]) {
    uint32_t p = 0u;
    out[p++] = (char)('1' + (idx & 7u));
    out[p++] = '.';
    out[p++] = ' ';
    uint32_t sn = (ap->slen <= 18u) ? (uint32_t)ap->slen : 18u;
    for (uint32_t i = 0u; i < sn && p < 40u; i++) {
        uint8_t c = (uint8_t)ap->ssid[i];
        out[p++] = (c >= 0x20u && c <= 0x7Eu) ? (char)c : '?';
    }
    if (ap->slen > 18u && p + 2u < 44u) {
        out[p++] = '.';
        out[p++] = '.';
    }
    out[p++] = ' ';
    out[p++] = '(';
    if (ap->ch >= 100u) out[p++] = (char)('0' + (ap->ch / 100u));
    if (ap->ch >= 10u)  out[p++] = (char)('0' + ((ap->ch / 10u) % 10u));
    out[p++] = (char)('0' + (ap->ch % 10u));
    out[p++] = '/';
    int r = (int)ap->rssi;
    if (r < 0) { out[p++] = '-'; r = -r; }
    if (r > 99) r = 99;
    if (r >= 10) out[p++] = (char)('0' + (r / 10));
    out[p++] = (char)('0' + (r % 10));
    out[p++] = ' ';
    const char * sec = (ap->rsn != 0u) ? "WPA2)" : "OPEN)";
    for (uint32_t i = 0u; sec[i] != '\0' && p < 63u; i++) out[p++] = sec[i];
    out[p] = '\0';
}

static void build_wifi_picker_screen(struct jbuf * j, const struct el1_wifi_shm * wshm) {
    int has_wshm = (wshm && wshm->magic == EL1_WIFI_SHM_MAGIC);
    uint32_t ap_cnt = has_wshm ? (uint32_t)wshm->ap_cnt : 0u;
    if (ap_cnt > 8u) ap_cnt = 8u;

    jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");
    jb_raw(j, "{\"c\":[");
    jb_raw(j, "{\"c\":[");
    jb_button(j, "Scan Wi-Fi", "primary", 1);
    if (has_wshm && wshm->booted && wshm->cur_ssid_len > 0u) {
        jb_ch(j, ',');
        jb_button(j, "DHCP", "secondary", 1);
    }
    jb_raw(j, "],\"t\":\"row\"},");
    jb_labeled_esc(j, "Status",
                   (has_wshm && wshm->status_msg[0] != '\0') ? wshm->status_msg : "Tap Scan Wi-Fi",
                   47u);
    if (has_wshm && wshm->dhcp_ip != 0u) {
        char ip_s[20];
        format_ipv4_el1(wshm->dhcp_ip, ip_s);
        jb_ch(j, ',');
        jb_labeled_esc(j, "Network", wshm->cur_ssid, 32u);
        jb_ch(j, ',');
        jb_labeled(j, "IP", ip_s);
    }
    jb_raw(j, "],\"footer\":\"Auto-boots BCM4383 on first scan\",\"header\":\"Wi-Fi Networks\",\"t\":\"section\"},");

    /* Section 2: Scanned APs */
    jb_raw(j, "{\"c\":[");
    if (ap_cnt == 0u) {
        jb_labeled(j, "Networks", "Tap Scan Wi-Fi to search");
    } else {
        for (uint32_t i = 0u; i < ap_cnt; i++) {
            char lbl[64];
            if (i > 0u) jb_ch(j, ',');
            build_ap_label(i, &wshm->aps[i], lbl);
            jb_button_esc(j, lbl, 63u, "secondary", 1);
        }
    }
    jb_raw(j, "],\"footer\":\"Tap a network to enter password or join\",\"header\":\"Available Networks\",\"t\":\"section\"}");

    jb_raw(j, "],\"t\":\"list\"}],\"depth\":1,\"largeTitle\":false,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Wi-Fi\"}");
}

static void build_wifi_kbd_screen(struct jbuf * j, const struct el1_ui_state * st) {
    char pw_disp[72];
    if (st->wifi_pw_len == 0u) {
        pw_disp[0] = '\0';
    } else {
        uint32_t n = (st->wifi_pw_len <= 64u) ? (uint32_t)st->wifi_pw_len : 64u;
        for (uint32_t i = 0u; i < n; i++) {
            pw_disp[i] = st->wifi_show_pw ? st->wifi_pw[i] : '*';
        }
        pw_disp[n] = '_';
        pw_disp[n + 1u] = '\0';
    }
    const char * ph = st->wifi_show_pw ? "Tap keys below (Visible)" : "Tap keys below (Hidden)";

    int can_connect = (st->wifi_pw_len > 0u || st->wifi_sel_rsn == 0u);

    jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");

    /* Section 1: Network & Password */
    jb_raw(j, "{\"c\":[");
    jb_labeled_esc(j, "Network", st->wifi_sel_ssid, 32u);
    jb_ch(j, ',');
    jb_input_esc(j, "plain", "Password", ph, pw_disp, 68u);
    jb_ch(j, ',');
    jb_raw(j, "{\"c\":[");
    jb_button(j, st->wifi_show_pw ? "Hide" : "Show", "secondary", 1);
    jb_ch(j, ',');
    jb_button(j, "Connect", "primary", can_connect);
    jb_raw(j, "],\"t\":\"row\"}],\"footer\":\"Password is zeroized immediately after join\",\"header\":\"Credentials\",\"t\":\"section\"},");

    /* Section 2: On-Screen Keyboard */
    build_kbd_section(j, st->wifi_kbd_mode, "JOIN");

    jb_raw(j, "],\"t\":\"list\"}],\"depth\":2,\"largeTitle\":false,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Join Wi-Fi\"}");
}

static void build_settings_screen(struct jbuf * j, const struct el1_ui_state * st,
                                  const struct el1_wifi_shm * wshm,
                                  uint64_t flags, uint64_t pack70, uint64_t pack71) {
    if (st->wifi_view == 1u) {
        build_wifi_picker_screen(j, wshm);
        return;
    }
    if (st->wifi_view == 2u) {
        build_wifi_kbd_screen(j, st);
        return;
    }
    int lockdown   = (int)((flags >> 0) & 1ULL);
    int airplane   = (int)((flags >> 1) & 1ULL);
    int wifi_en    = (int)((flags >> 2) & 1ULL);
    int cell_en    = (int)((flags >> 3) & 1ULL);
    uint32_t cell_up    = (uint32_t)((flags >> 4) & 1ULL);
    uint32_t wifi_ready = (uint32_t)((flags >> 5) & 1ULL);
    uint32_t aoc_ready  = (uint32_t)((flags >> 6) & 1ULL);
    uint32_t sip_ok     = (uint32_t)((flags >> 7) & 1ULL);
    uint32_t bat_pct    = (uint32_t)((flags >> 24) & 0xFFULL);
    int      bat_chg    = (int)((flags >> 12) & 1ULL);

    uint32_t s2_modem = (uint32_t)((pack70 >> 32) & 0xFULL);
    uint32_t s2_wifi  = (uint32_t)((pack70 >> 36) & 0xFULL);
    uint32_t s2_cam   = (uint32_t)((pack70 >> 40) & 0xFULL);
    uint32_t s2_usb   = (uint32_t)((pack70 >> 44) & 0xFULL);
    uint32_t s2_disp  = (uint32_t)((pack70 >> 48) & 0xFULL);

    uint32_t ping_rtt = (uint32_t)(pack71 & 0xFFFFULL);
    uint32_t http_st  = (uint32_t)((pack71 >> 16) & 0xFFFFULL);

    jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");

    /* Section 1: Security */
    jb_raw(j, "{\"c\":[");
    jb_text_decor(j, lockdown ? "Shield: Lockdown OK" : "Shield: Standard",
                  "title3", lockdown ? "positive" : "standard", 0, 0, 0);
    jb_ch(j, ',');
    jb_toggle(j, "Lockdown (Shield)", lockdown);
    jb_raw(j, "],\"footer\":\"Hardware-enforced Silo Shield\",\"header\":\"Security\",\"t\":\"section\"},");

    /* Section 2: Radios */
    jb_raw(j, "{\"c\":[");
    jb_toggle(j, "Airplane Mode", airplane);
    jb_ch(j, ',');
    if (airplane) {
        jb_labeled(j, "Wi-Fi", "Off (Airplane Mode)");
        jb_ch(j, ',');
        jb_labeled(j, "Wi-Fi Status", "Disabled (Airplane)");
        jb_ch(j, ',');
        jb_button(j, "Wi-Fi Networks >", "secondary", 0);
        jb_ch(j, ',');
        jb_labeled(j, "Cellular", "Off (Airplane Mode)");
    } else {
        jb_toggle(j, "Wi-Fi", wifi_en);
        jb_ch(j, ',');
        jb_labeled(j, "Wi-Fi Status", wifi_ready ? "Connected" : (wifi_en ? "Searching" : "Off"));
        if (wshm && wshm->magic == EL1_WIFI_SHM_MAGIC && wshm->dhcp_ip != 0u) {
            char ip_s[20];
            format_ipv4_el1(wshm->dhcp_ip, ip_s);
            jb_ch(j, ',');
            jb_labeled_esc(j, "Wi-Fi Network", wshm->cur_ssid, 32u);
            jb_ch(j, ',');
            jb_labeled(j, "Wi-Fi IP", ip_s);
        }
        jb_ch(j, ',');
        jb_button(j, "Wi-Fi Networks >", "primary", 1);
        jb_ch(j, ',');
        jb_toggle(j, "Cellular", cell_en);
    }
    jb_raw(j, "],\"footer\":\"Airplane Mode disables radio toggles while preserving preferences\",\"header\":\"Radios\",\"t\":\"section\"},");

    /* Section 3: Radio & S2MPU */
    jb_raw(j, "{\"c\":[");
    jb_labeled(j, "MODEM", s2mpu_label(s2_modem)); jb_ch(j, ',');
    jb_labeled(j, "WIFI",  s2mpu_label(s2_wifi));  jb_ch(j, ',');
    jb_labeled(j, "CAM",   s2mpu_label(s2_cam));   jb_ch(j, ',');
    jb_labeled(j, "USB",   s2mpu_label(s2_usb));   jb_ch(j, ',');
    jb_labeled(j, "DISP",  s2mpu_label(s2_disp));  jb_ch(j, ',');
    jb_labeled(j, "SIP Trunk", sip_ok ? "SIP REG OK" : (wifi_ready ? "Standby" : "Offline")); jb_ch(j, ',');
    jb_labeled(j, "AoC Audio", aoc_ready ? "Ready" : "Muted / Init"); jb_ch(j, ',');
    jb_raw(j, "{\"label\":\"Battery\",\"t\":\"labeled\",\"value\":\"");
    if (bat_pct <= 100u) { jb_u64(j, bat_pct); jb_ch(j, '%'); if (bat_chg) jb_raw(j, " (CHG)"); }
    else { jb_raw(j, "--"); }
    jb_raw(j, "\"},{\"t\":\"divider\"},{\"c\":[");
    jb_button(j, "Boot 5G Modem", "primary", !airplane);
    jb_raw(j, ",{\"t\":\"spacer\"},");
    jb_button(j, "Lock Modem", "plain", 1);
    jb_raw(j, "],\"t\":\"row\"},");
    build_net_summary(cell_up, wifi_ready, ping_rtt, http_st, j);
    jb_ch(j, ',');
    jb_button(j, "Fetch Web", "secondary", 1);
    jb_raw(j, "],\"footer\":\"Live Stage-2 peripheral isolation status\",\"header\":\"Radio & S2MPU\",\"t\":\"section\"}");

    jb_raw(j, "],\"t\":\"list\"}],\"depth\":0,\"largeTitle\":true,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Settings\"}");
}
#endif /* SILO_APP_SETTINGS */

#if SILO_APP_MODE == SILO_APP_PHONE
static void build_digit_row(struct jbuf * j, const char * d0, const char * d1, const char * d2) {
    jb_raw(j, "{\"c\":[");
    jb_button(j, d0, "secondary", 1); jb_ch(j, ',');
    jb_button(j, d1, "secondary", 1); jb_ch(j, ',');
    jb_button(j, d2, "secondary", 1);
    jb_raw(j, "],\"t\":\"row\"}");
}

static void build_phone_screen(struct jbuf * j, const struct el1_ui_state * st,
                               uint64_t flags, uint64_t dial_bcd, uint64_t pack70, uint64_t pack71) {
    uint32_t sip_ok     = (uint32_t)((flags >> 7) & 1ULL);
    uint32_t in_call    = (uint32_t)((flags >> 8) & 1ULL);
    uint32_t call_state = (uint32_t)((flags >> 9) & 0x7ULL);
    uint32_t aoc_ready  = (uint32_t)((flags >> 6) & 1ULL);
    uint32_t dial_len   = (uint32_t)(pack70 & 0xFFULL);
    uint32_t elapsed    = (uint32_t)((pack70 >> 8) & 0xFFFFULL);
    uint32_t rtp_pkts   = (uint32_t)((pack71 >> 32) & 0xFFFFFFFFULL);

    char dial_str[20];
    char len_str[16];
    format_dial_bcd(dial_bcd, dial_len, dial_str);
    format_len_ratio(dial_len, len_str);

    jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");

    /* Section 1: Dialer / Live Call Status */
    jb_raw(j, "{\"c\":[");
    jb_raw(j, "{\"label\":\"Call Route\",\"options\":[\"WI-FI 7 SIP/RTP\",\"5G MODEM SIT\"],\"selected\":");
    jb_u64(j, st->call_route & 1u);
    jb_raw(j, ",\"t\":\"picker\"},");
    if (in_call || call_state == 5u) {
        char mmss[16];
        format_mmss(elapsed, mmss);
        const char * st_str = "Active Call";
        if (call_state == 5u) st_str = "Incoming Call";
        else if (call_state == 1u) st_str = "Dialing";
        else if (call_state == 2u) st_str = "Ringing";
        if (dial_len > 0u) {
            jb_labeled(j, "Caller", dial_str);
            jb_ch(j, ',');
        }
        jb_labeled(j, "Status", st_str);
        jb_ch(j, ',');
        jb_labeled(j, "Elapsed", mmss);
        jb_ch(j, ',');
        jb_raw(j, "{\"label\":\"RTP\",\"t\":\"labeled\",\"value\":\"");
        jb_u64(j, rtp_pkts);
        jb_raw(j, " pkts\"},{\"c\":[");
        if (call_state == 5u) {
            jb_button(j, "ANSWER", "primary", 1);
            jb_ch(j, ',');
            jb_button(j, "DECLINE", "destructive", 1);
        } else {
            jb_button(j, "END CALL", "destructive", 1);
        }
        jb_raw(j, "],\"t\":\"row\"}");
    } else {
        jb_labeled(j, "Dialed", dial_str);
        jb_ch(j, ',');
        jb_labeled(j, "Length", len_str);
        jb_ch(j, ',');
        jb_labeled(j, "SIP Status", sip_ok ? "SIP REG OK" : "Standby");
    }
    jb_raw(j, "],\"footer\":\"");
    jb_raw(j, aoc_ready ? "AoC PCMU 8K voice channel ready" : "Hardware-isolated voice channel");
    jb_raw(j, "\",\"header\":\"Dialer\",\"t\":\"section\"},");

    /* Section 2: Keypad */
    jb_raw(j, "{\"c\":[");
    build_digit_row(j, "1", "2", "3"); jb_ch(j, ',');
    build_digit_row(j, "4", "5", "6"); jb_ch(j, ',');
    build_digit_row(j, "7", "8", "9"); jb_ch(j, ',');
    jb_raw(j, "{\"c\":[");
    jb_button(j, "DEL", "plain", dial_len > 0u && !in_call && call_state != 5u); jb_ch(j, ',');
    jb_button(j, "0", "secondary", 1); jb_ch(j, ',');
    jb_button(j, "CALL", "primary", dial_len > 0u && !in_call && call_state != 5u);
    jb_raw(j, "],\"t\":\"row\"}],\"footer\":\"\",\"header\":\"Keypad\",\"t\":\"section\"}");

    jb_raw(j, "],\"t\":\"list\"}],\"depth\":0,\"largeTitle\":true,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Phone\"}");
}
#endif /* SILO_APP_PHONE */

#if SILO_APP_MODE == SILO_APP_BEEPER
static void append_u32_buf(char * out, uint32_t * p, uint32_t cap, uint32_t v) {
    char tmp[12];
    uint32_t n = 0u;
    if (v == 0u) { tmp[n++] = '0'; }
    else { while (v > 0u && n < 11u) { tmp[n++] = (char)('0' + (v % 10u)); v /= 10u; } }
    while (n > 0u && *p + 1u < cap) { out[(*p)++] = tmp[--n]; }
}

static void append_ascii_buf(char * out, uint32_t * p, uint32_t cap, const char * s, uint32_t max_in) {
    uint32_t room = (*p + 1u < cap) ? (cap - 1u - *p) : 0u;
    uint32_t lim = utf8_safe_prefix_len(s, (max_in < room) ? max_in : room);
    for (uint32_t i = 0u; i < lim && s[i] != '\0' && *p + 1u < cap; i++) {
        uint8_t c = (uint8_t)s[i];
        out[(*p)++] = (c >= 0x20u && c != 0x7Fu) ? (char)c : ' ';
    }
}

static void build_chat_btn_label(uint32_t idx, const struct el1_beeper_chat_shm * ch, char out[72]) {
    uint32_t p = 0u;
    out[p++] = (char)('1' + (idx & 7u));
    out[p++] = '.';
    out[p++] = ' ';
    append_ascii_buf(out, &p, 48u, ch->title_len ? ch->title : "Chat", 32u);
    if (ch->net_len > 0u && p + 5u < 64u) {
        out[p++] = ' ';
        out[p++] = '[';
        append_ascii_buf(out, &p, 62u, ch->network, 10u);
        if (p + 1u < 64u) out[p++] = ']';
    }
    if (ch->unread > 0u && p + 5u < 71u) {
        out[p++] = ' ';
        out[p++] = '(';
        append_u32_buf(out, &p, 70u, (uint32_t)ch->unread);
        if (p + 1u < 71u) out[p++] = ')';
    }
    out[p] = '\0';
}

static void build_beeper_screen(struct jbuf * j, const struct el1_ui_state * st,
                                const struct el1_beeper_shm * bshm,
                                uint64_t flags, uint64_t pack71) {
    int has_bshm = (bshm && bshm->magic == EL1_BEEPER_SHM_MAGIC);
    uint32_t chat_cnt = has_bshm ? (uint32_t)bshm->chat_cnt : 0u;
    if (chat_cnt > 6u) chat_cnt = 6u;

    if (st->beeper_view == 2u) {
        char to_disp[56];
        if (st->beeper_recip_len == 0u) {
            to_disp[0] = '\0';
        } else {
            uint32_t n = (st->beeper_recip_len <= 48u) ? (uint32_t)st->beeper_recip_len : 48u;
            for (uint32_t k = 0u; k < n; k++) to_disp[k] = st->beeper_recip[k];
            if (st->beeper_compose_field == 0u) to_disp[n++] = '_';
            to_disp[n] = '\0';
        }
        char body_disp[128];
        if (st->beeper_msg_len == 0u) {
            body_disp[0] = '\0';
        } else {
            uint32_t n = (st->beeper_msg_len <= 120u) ? (uint32_t)st->beeper_msg_len : 120u;
            for (uint32_t k = 0u; k < n; k++) body_disp[k] = st->beeper_msg[k];
            if (st->beeper_compose_field == 1u) body_disp[n++] = '_';
            body_disp[n] = '\0';
        }
        int can_send = (st->beeper_recip_len > 0u && st->beeper_msg_len > 0u);
        jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");
        jb_raw(j, "{\"c\":[");
        jb_input_esc(j, "plain", "Recipient", "Tap to enter e.g. +15551234567", to_disp, 52u);
        jb_ch(j, ',');
        jb_input_esc(j, "plain", "Message", "Tap to type message", body_disp, 124u);
        jb_ch(j, ',');
        jb_raw(j, "{\"c\":[");
        jb_button(j, "Start Chat", "primary", can_send);
        jb_raw(j, "],\"t\":\"row\"}],\"footer\":\"Tap Recipient or Message to switch fields\",\"header\":\"New Message\",\"t\":\"section\"},");
        build_kbd_section(j, st->beeper_kbd_mode, "START");
        jb_raw(j, "],\"t\":\"list\"}],\"depth\":1,\"largeTitle\":false,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Compose\"}");
        return;
    }

    if (st->beeper_view == 1u && has_bshm && st->beeper_sel_idx < chat_cnt) {
        const struct el1_beeper_chat_shm * cur = &bshm->chats[st->beeper_sel_idx];
        uint32_t msg_cnt = (bshm->active_chat_idx == st->beeper_sel_idx) ? (uint32_t)bshm->msg_cnt : 0u;
        if (msg_cnt > 8u) msg_cnt = 8u;
        char draft_disp[128];
        if (st->beeper_msg_len == 0u) {
            draft_disp[0] = '\0';
        } else {
            uint32_t n = (st->beeper_msg_len <= 120u) ? (uint32_t)st->beeper_msg_len : 120u;
            for (uint32_t k = 0u; k < n; k++) draft_disp[k] = st->beeper_msg[k];
            draft_disp[n] = '_';
            draft_disp[n + 1u] = '\0';
        }
        jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");
        jb_raw(j, "{\"c\":[{\"c\":[");
        jb_button(j, "Refresh", "secondary", 1);
        jb_raw(j, "],\"t\":\"row\"},");
        if (msg_cnt == 0u) {
            jb_labeled_esc(j, "Messages", bshm->status_msg[0] ? bshm->status_msg : "Tap Refresh", 47u);
        } else {
            for (uint32_t i = 0u; i < msg_cnt; i++) {
                const struct el1_beeper_msg_shm * m = &bshm->msgs[i];
                if (i > 0u) jb_ch(j, ',');
                const char * who = m->is_sender ? "Me" : (m->sender[0] ? m->sender : "Contact");
                jb_raw(j, "{\"label\":\"");
                jb_escaped(j, who, 27u);
                jb_raw(j, "\",\"t\":\"labeled\",\"value\":\"");
                jb_escaped(j, m->text, 127u);
                jb_raw(j, "\"}");
            }
        }
        jb_raw(j, "],\"footer\":\"");
        jb_escaped(j, cur->network, 15u);
        jb_raw(j, "\",\"header\":\"");
        jb_escaped(j, cur->title[0] ? cur->title : "Conversation", 35u);
        jb_raw(j, "\",\"t\":\"section\"},");

        jb_raw(j, "{\"c\":[");
        jb_input_esc(j, "plain", "Draft", "Tap keys below", draft_disp, 124u);
        jb_ch(j, ',');
        jb_raw(j, "{\"c\":[");
        jb_button(j, "Send Reply", "primary", st->beeper_msg_len > 0u);
        jb_raw(j, "],\"t\":\"row\"}],\"footer\":\"Sent directly over Wi-Fi\",\"header\":\"Reply\",\"t\":\"section\"},");

        build_kbd_section(j, st->beeper_kbd_mode, "SEND");
        jb_raw(j, "],\"t\":\"list\"}],\"depth\":1,\"largeTitle\":false,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Thread\"}");
        return;
    }

    uint32_t unread    = has_bshm ? (uint32_t)bshm->total_unread : (uint32_t)((flags >> 16) & 0xFFULL);
    uint32_t cell_up   = (uint32_t)((flags >> 4) & 1ULL);
    uint32_t wifi_rdy  = (uint32_t)((flags >> 5) & 1ULL);
    uint32_t http_st   = has_bshm ? (uint32_t)bshm->http_status : (uint32_t)((pack71 >> 16) & 0xFFFFULL);
    uint32_t ping_rtt  = (uint32_t)(pack71 & 0xFFFFULL);

    jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");
    jb_raw(j, "{\"c\":[");
    jb_text_decor(j, "Beeper Direct Sync", "title3", "standard", 0, 0, 0);
    jb_ch(j, ',');
    jb_raw(j, "{\"label\":\"Unread\",\"t\":\"labeled\",\"value\":\"");
    jb_u2(j, unread);
    jb_raw(j, "\"},");
    if (has_bshm && bshm->configured && bshm->host_str[0] != '\0') {
        jb_labeled_esc(j, "Host", bshm->host_str, 23u);
        jb_ch(j, ',');
    }
    if (has_bshm && bshm->status_msg[0] != '\0') {
        jb_labeled_esc(j, "Status", bshm->status_msg, 47u);
        jb_ch(j, ',');
    }
    build_net_summary(cell_up, wifi_rdy, ping_rtt, http_st, j);
    jb_raw(j, ",{\"t\":\"divider\"},{\"c\":[");
    jb_button(j, "Refresh Beeper", "primary", 1);
    jb_ch(j, ',');
    jb_button(j, "New SMS", "secondary", 1);
    jb_raw(j, "],\"t\":\"row\"}");
    jb_raw(j, "],\"footer\":\"Live Beeper Direct Sync status\",\"header\":\"Inbox\",\"t\":\"section\"},");

    jb_raw(j, "{\"c\":[");
    if (chat_cnt == 0u) {
        jb_labeled_esc(j, "Chats",
                       (has_bshm && bshm->status_msg[0]) ? bshm->status_msg : "Tap Refresh Beeper",
                       47u);
    } else {
        for (uint32_t i = 0u; i < chat_cnt; i++) {
            char lbl[72];
            if (i > 0u) jb_ch(j, ',');
            build_chat_btn_label(i, &bshm->chats[i], lbl);
            jb_button_esc(j, lbl, 71u, "secondary", 1);
            if (bshm->chats[i].preview[0] != '\0') {
                jb_ch(j, ',');
                jb_labeled_esc(j, "Last", bshm->chats[i].preview, 55u);
            }
        }
    }
    jb_raw(j, "],\"footer\":\"Tap a chat to view messages & reply\",\"header\":\"Conversations\",\"t\":\"section\"}");
    jb_raw(j, "],\"t\":\"list\"}],\"depth\":0,\"largeTitle\":true,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Beeper\"}");
}
#endif /* SILO_APP_BEEPER */

#if SILO_APP_MODE == SILO_APP_VAULT
static void build_vault_screen(struct jbuf * j, uint64_t flags, uint64_t pack70) {
    int lockdown       = (int)((flags >> 0) & 1ULL);
    uint32_t s2_modem  = (uint32_t)((pack70 >> 32) & 0xFULL);
    uint32_t s2_wifi   = (uint32_t)((pack70 >> 36) & 0xFULL);
    uint32_t s2_cam    = (uint32_t)((pack70 >> 40) & 0xFULL);
    uint32_t s2_usb    = (uint32_t)((pack70 >> 44) & 0xFULL);
    uint32_t s2_disp   = (uint32_t)((pack70 >> 48) & 0xFULL);

    uint32_t gates[5] = { s2_modem, s2_wifi, s2_cam, s2_usb, s2_disp };
    uint32_t n_deny = 0u, n_caged = 0u;
    for (uint32_t i = 0u; i < 5u; i++) {
        if (gates[i] == 0u) n_deny++;
        else if (gates[i] == 1u) n_caged++;
    }
    char gate_sum[32];
    uint32_t gp = 0u;
    gate_sum[gp++] = (char)('0' + (n_deny % 10u));
    const char * s_deny = " Locked / ";
    for (uint32_t i = 0u; s_deny[i] != '\0'; i++) gate_sum[gp++] = s_deny[i];
    gate_sum[gp++] = (char)('0' + (n_caged % 10u));
    const char * s_cage = " Caged";
    for (uint32_t i = 0u; s_cage[i] != '\0'; i++) gate_sum[gp++] = s_cage[i];
    gate_sum[gp] = '\0';

    jb_raw(j, "{\"back\":true,\"c\":[{\"c\":[");
    jb_raw(j, "{\"c\":[");
    jb_labeled(j, "Shield", lockdown ? "Lockdown OK (Enforced)" : "Standard"); jb_ch(j, ',');
    jb_labeled(j, "Key Store", "EL2 VaultStore + KeyMint"); jb_ch(j, ',');
    jb_labeled(j, "BFU / PIN Gate", "Armed (Zeroized on Lock)"); jb_ch(j, ',');
    jb_labeled(j, "EL1 Cage", "64 MiB Stage-2 Disjoint"); jb_ch(j, ',');
    jb_labeled(j, "App Isolation", "Manifest + RAM Wipe"); jb_ch(j, ',');
    jb_labeled(j, "S2MPU Summary", gate_sum);
    jb_raw(j, "],\"footer\":\"Keys & session secrets never enter EL1; details in Settings\",\"header\":\"Security & Key Vault\",\"t\":\"section\"},");

    jb_raw(j, "{\"c\":[");
    jb_button(j, "Lock Device", "destructive", 1);
    jb_raw(j, "],\"footer\":\"Zero active session and return to BFU Lock\",\"header\":\"Session\",\"t\":\"section\"}");

    jb_raw(j, "],\"t\":\"list\"}],\"depth\":0,\"largeTitle\":true,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Vault\"}");
}
#endif /* SILO_APP_VAULT */

#if SILO_APP_MODE == SILO_APP_LAUNCHER
static void build_launcher_screen(struct jbuf * j, uint64_t flags, uint64_t pack71) {
    int lockdown       = (int)((flags >> 0) & 1ULL);
    int airplane       = (int)((flags >> 1) & 1ULL);
    uint32_t wifi_rdy  = (uint32_t)((flags >> 5) & 1ULL);
    uint32_t sip_ok    = (uint32_t)((flags >> 7) & 1ULL);
    uint32_t in_call   = (uint32_t)((flags >> 8) & 1ULL);
    uint32_t call_st   = (uint32_t)((flags >> 9) & 0x7ULL);
    uint32_t unread    = (uint32_t)((flags >> 16) & 0xFFULL);
    uint32_t cam_shots = (uint32_t)(pack71 & 0xFFFULL);

    const char * phone_lbl = "Phone";
    const char * phone_role = "secondary";
    if (call_st == 5u) {
        phone_lbl = "Phone - Incoming";
        phone_role = "primary";
    } else if (in_call) {
        phone_lbl = "Phone - In Call";
        phone_role = "primary";
    } else if (sip_ok) {
        phone_lbl = "Phone - SIP OK";
    }

    jb_raw(j, "{\"back\":false,\"c\":[{\"c\":[");

    /* Section 1: Communications */
    jb_raw(j, "{\"c\":[");
    jb_button(j, phone_lbl, phone_role, 1);
    jb_ch(j, ',');
    if (unread > 0u) {
        jb_raw(j, "{\"disabled\":false,\"enabled\":true,\"label\":\"Beeper (");
        jb_u64(j, unread);
        jb_raw(j, " unread)\",\"role\":\"secondary\",\"t\":\"button\"}");
    } else {
        jb_button(j, "Beeper", "secondary", 1);
    }
    jb_raw(j, "],\"footer\":\"Isolated voice & messaging apps\",\"header\":\"Communications\",\"t\":\"section\"},");

    /* Section 2: Encrypted Apps */
    jb_raw(j, "{\"c\":[");
    jb_button(j, "MailVault", "primary", 1);
    jb_ch(j, ',');
    jb_button(j, "Winnow", "primary", 1);
    jb_raw(j, "],\"footer\":\"Standalone P-256 & Signet EL1 enclaves\",\"header\":\"Encrypted Apps\",\"t\":\"section\"},");

    /* Section 3: Device & System */
    jb_raw(j, "{\"c\":[");
    if (cam_shots > 0u) {
        jb_raw(j, "{\"disabled\":false,\"enabled\":true,\"label\":\"Camera (#");
        jb_u64(j, cam_shots);
        jb_raw(j, ")\",\"role\":\"secondary\",\"t\":\"button\"}");
    } else {
        jb_button(j, "Camera", "secondary", 1);
    }
    jb_ch(j, ',');
    jb_button(j, lockdown ? "Vault - Shield OK" : "Vault - Standard", "secondary", 1);
    jb_ch(j, ',');
    jb_button(j, airplane ? "Settings - Airplane" : (wifi_rdy ? "Settings - Wi-Fi OK" : "Settings"),
              "secondary", 1);
    jb_raw(j, "],\"footer\":\"Each app runs in a RAM-wiped, manifest-gated EL1 cage\",\"header\":\"Device & System\",\"t\":\"section\"}");

    jb_raw(j, "],\"t\":\"list\"}],\"depth\":0,\"largeTitle\":true,\"refreshable\":false,\"t\":\"screen\",\"title\":\"Silo\"}");
}
#endif /* SILO_APP_LAUNCHER */

static int build_live_wire_json(struct el1_ui_state * st,
                                const struct el1_wifi_shm * wshm,
                                const struct el1_beeper_shm * bshm,
                                uint64_t flags, uint64_t dial_bcd,
                                uint64_t pack70, uint64_t pack71) {
    struct jbuf j;
    j.buf = st->json_buf;
    j.len = 0;
    j.cap = (int)EL1_JSON_BUF_CAP;
    j.overflow = 0;
    j.buf[0] = '\0';

#if SILO_APP_MODE == SILO_APP_LAUNCHER
    (void)wshm; (void)bshm; (void)dial_bcd; (void)pack70;
    build_launcher_screen(&j, flags, pack71);
#elif SILO_APP_MODE == SILO_APP_PHONE
    (void)wshm; (void)bshm;
    build_phone_screen(&j, st, flags, dial_bcd, pack70, pack71);
#elif SILO_APP_MODE == SILO_APP_BEEPER
    (void)wshm; (void)dial_bcd; (void)pack70;
    build_beeper_screen(&j, st, bshm, flags, pack71);
#elif SILO_APP_MODE == SILO_APP_VAULT
    (void)wshm; (void)bshm; (void)dial_bcd; (void)pack71;
    build_vault_screen(&j, flags, pack70);
#elif SILO_APP_MODE == SILO_APP_SETTINGS
    (void)bshm; (void)dial_bcd;
    build_settings_screen(&j, st, wshm, flags, pack70, pack71);
#endif

    return j.overflow ? -1 : j.len;
}

/* ============================================================================
 * Interactive Hit Dispatch (cmd = 1, ev_type = 1)
 * ============================================================================ */

static void reset_el1_scroll(struct el1_ui_state * st) {
    int old_scroll = st->scroll_px;
    st->scroll_px = 0;
    if (old_scroll != 0) {
        (void)ln_fb_set_scroll(&st->ctx, -old_scroll);
    }
}

static void dispatch_tap(struct el1_ui_state * st, volatile uint64_t * shm,
                         const struct el1_wifi_shm * wshm,
                         const struct el1_beeper_shm * bshm,
                         uint64_t flags, int px, int py,
                         uint64_t * out_action_id, uint64_t * out_action_arg,
                         int * out_tab_switched) {
    (void)flags;
    *out_action_id = 0ULL;
    *out_action_arg = 0ULL;
    *out_tab_switched = 0;
    if (st->ctx.frame_id == 0u) return;

    int idx = ln_fb_hit_test(&st->ctx, px, py);
    if (idx < 0 || idx >= st->ctx.node_count) return;
    const char * lbl = st->ctx.nodes[idx].label;

#if SILO_APP_MODE == SILO_APP_LAUNCHER
    (void)shm; (void)wshm; (void)bshm;
    if (str_starts_with_el1(lbl, "Phone"))         { *out_action_id = 29ULL; }
    else if (str_starts_with_el1(lbl, "Beeper"))   { *out_action_id = 30ULL; }
    else if (str_eq_el1(lbl, "MailVault"))         { *out_action_id = 28ULL; }
    else if (str_eq_el1(lbl, "Winnow"))            { *out_action_id = 26ULL; }
    else if (str_starts_with_el1(lbl, "Camera"))   { *out_action_id = 11ULL; *out_action_arg = 2ULL; }
    else if (str_starts_with_el1(lbl, "Vault"))    { *out_action_id = 31ULL; }
    else if (str_starts_with_el1(lbl, "Settings")) { *out_action_id = 32ULL; }
#elif SILO_APP_MODE == SILO_APP_SETTINGS
    (void)bshm;
    if (st->wifi_view == 1u) {
        if (str_eq_el1(lbl, "< Back") || str_eq_el1(lbl, "Back")) {
            st->wifi_view = 0u;
            reset_el1_scroll(st);
        } else if (str_eq_el1(lbl, "Scan Wi-Fi")) {
            *out_action_id = 13ULL;
        } else if (str_eq_el1(lbl, "DHCP")) {
            *out_action_id = 15ULL;
        } else if (lbl[0] >= '1' && lbl[0] <= '8' && lbl[1] == '.' &&
                   wshm && wshm->magic == EL1_WIFI_SHM_MAGIC) {
            uint32_t ai = (uint32_t)(lbl[0] - '1');
            if (ai < (uint32_t)wshm->ap_cnt && ai < 8u) {
                const struct el1_wifi_ap_shm * ap = &wshm->aps[ai];
                uint32_t sl = (ap->slen <= 32u) ? (uint32_t)ap->slen : 32u;
                for (uint32_t k = 0u; k < sl; k++) st->wifi_sel_ssid[k] = ap->ssid[k];
                st->wifi_sel_ssid[sl] = '\0';
                st->wifi_sel_ssid_len = (uint8_t)sl;
                st->wifi_sel_rsn = ap->rsn;
                st->wifi_pw_len = 0u;
                zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
                if (ap->rsn == 0u) {
                    struct el1_wifi_join_req * jr =
                        (struct el1_wifi_join_req *)((uint8_t *)(uintptr_t)shm + EL1_WIFI_JOIN_OFF);
                    jr->ssid_len = (uint8_t)sl;
                    jr->psk_len = 0u;
                    jr->rsvd[0] = 0u;
                    jr->rsvd[1] = 0u;
                    for (uint32_t k = 0u; k < sl; k++) jr->ssid[k] = st->wifi_sel_ssid[k];
                    for (uint32_t k = sl; k < 32u; k++) jr->ssid[k] = '\0';
                    zeroize_volatile_el1(jr->psk, sizeof(jr->psk));
                    __asm__ __volatile__("dmb ish" ::: "memory");
                    *out_action_id = 14ULL;
                } else {
                    st->wifi_view = 2u;
                    st->wifi_kbd_mode = 0u;
                    st->wifi_show_pw = 0u;
                    reset_el1_scroll(st);
                }
            }
        }
        return;
    }
    if (st->wifi_view == 2u) {
        if (str_eq_el1(lbl, "< Back") || str_eq_el1(lbl, "Back")) {
            st->wifi_pw_len = 0u;
            zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
            st->wifi_view = 1u;
            reset_el1_scroll(st);
        } else if (str_eq_el1(lbl, "Show") || str_eq_el1(lbl, "Hide")) {
            st->wifi_show_pw ^= 1u;
        } else if (str_eq_el1(lbl, "Aa")) {
            st->wifi_kbd_mode = 1u;
        } else if (str_eq_el1(lbl, "aa") || str_eq_el1(lbl, "abc")) {
            st->wifi_kbd_mode = 0u;
        } else if (str_eq_el1(lbl, "SYM")) {
            st->wifi_kbd_mode = 2u;
        } else if (str_eq_el1(lbl, "SPC")) {
            if (st->wifi_pw_len < 64u) {
                st->wifi_pw[st->wifi_pw_len++] = ' ';
                st->wifi_pw[st->wifi_pw_len] = '\0';
            }
        } else if (str_eq_el1(lbl, "<=")) {
            if (st->wifi_pw_len > 0u) {
                st->wifi_pw[--st->wifi_pw_len] = '\0';
            }
        } else if (str_eq_el1(lbl, "CLR")) {
            st->wifi_pw_len = 0u;
            zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
        } else if (str_eq_el1(lbl, "Connect") || str_eq_el1(lbl, "JOIN")) {
            if (st->wifi_pw_len > 0u || st->wifi_sel_rsn == 0u) {
                struct el1_wifi_join_req * jr =
                    (struct el1_wifi_join_req *)((uint8_t *)(uintptr_t)shm + EL1_WIFI_JOIN_OFF);
                uint32_t sl = (st->wifi_sel_ssid_len <= 32u) ? (uint32_t)st->wifi_sel_ssid_len : 32u;
                uint32_t pl = (st->wifi_pw_len <= 64u) ? (uint32_t)st->wifi_pw_len : 64u;
                jr->ssid_len = (uint8_t)sl;
                jr->psk_len = (uint8_t)pl;
                jr->rsvd[0] = 0u;
                jr->rsvd[1] = 0u;
                for (uint32_t k = 0u; k < sl; k++) jr->ssid[k] = st->wifi_sel_ssid[k];
                for (uint32_t k = sl; k < 32u; k++) jr->ssid[k] = '\0';
                for (uint32_t k = 0u; k < pl; k++) jr->psk[k] = st->wifi_pw[k];
                for (uint32_t k = pl; k < 64u; k++) jr->psk[k] = '\0';
                __asm__ __volatile__("dmb ish" ::: "memory");
                st->wifi_pw_len = 0u;
                zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
                st->wifi_view = 1u;
                reset_el1_scroll(st);
                *out_action_id = 14ULL;
            }
        } else if ((uint8_t)lbl[0] >= 0x20u && (uint8_t)lbl[0] <= 0x7Eu && lbl[1] == '\0') {
            if (st->wifi_pw_len < 64u) {
                st->wifi_pw[st->wifi_pw_len++] = lbl[0];
                st->wifi_pw[st->wifi_pw_len] = '\0';
            }
        }
        return;
    }
    int airplane = (int)((flags >> 1) & 1ULL);
    if (str_eq_el1(lbl, "Back"))                     { *out_action_id = 27ULL; }
    else if (str_eq_el1(lbl, "Lockdown (Shield)"))   { *out_action_id = 1ULL; }
    else if (str_eq_el1(lbl, "Airplane Mode"))       { *out_action_id = 2ULL; }
    else if (!airplane && str_eq_el1(lbl, "Wi-Fi"))  { *out_action_id = 3ULL; }
    else if (!airplane && str_eq_el1(lbl, "Wi-Fi Networks >")) {
        st->wifi_view = 1u;
        reset_el1_scroll(st);
        if (!wshm || wshm->magic != EL1_WIFI_SHM_MAGIC || wshm->ap_cnt == 0u) {
            *out_action_id = 13ULL;
        }
    }
    else if (!airplane && str_eq_el1(lbl, "Cellular")) { *out_action_id = 4ULL; }
    else if (str_eq_el1(lbl, "Boot 5G Modem"))       { *out_action_id = 5ULL; }
    else if (str_eq_el1(lbl, "Lock Modem"))          { *out_action_id = 6ULL; }
    else if (str_eq_el1(lbl, "Fetch Web"))           { *out_action_id = 7ULL; }
#elif SILO_APP_MODE == SILO_APP_PHONE
    (void)shm; (void)wshm; (void)bshm;
    if (str_eq_el1(lbl, "Back")) {
        *out_action_id = 27ULL;
    } else if (lbl[0] >= '0' && lbl[0] <= '9' && lbl[1] == '\0') {
        *out_action_id = 8ULL;
        *out_action_arg = (uint64_t)(lbl[0] - '0');
    } else if (str_eq_el1(lbl, "DEL")) {
        *out_action_id = 9ULL;
    } else if (str_eq_el1(lbl, "CALL")) {
        *out_action_id = 10ULL;
    } else if (str_eq_el1(lbl, "ANSWER")) {
        *out_action_id = 19ULL;
    } else if (str_eq_el1(lbl, "DECLINE") || str_eq_el1(lbl, "END CALL")) {
        *out_action_id = 20ULL;
    } else if (str_eq_el1(lbl, "Call Route")) {
        st->call_route ^= 1u;
    }
#elif SILO_APP_MODE == SILO_APP_BEEPER
    (void)wshm;
    if (st->beeper_view == 2u) {
        if (str_eq_el1(lbl, "< Back") || str_eq_el1(lbl, "Back")) {
            st->beeper_view = 0u;
            st->beeper_msg_len = 0u;
            st->beeper_recip_len = 0u;
            zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
            zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
            reset_el1_scroll(st);
        } else if (str_eq_el1(lbl, "Recipient") || str_eq_el1(lbl, "To Field")) {
            st->beeper_compose_field = 0u;
        } else if (str_eq_el1(lbl, "Message") || str_eq_el1(lbl, "Body Field")) {
            st->beeper_compose_field = 1u;
        } else if (str_eq_el1(lbl, "Aa")) {
            st->beeper_kbd_mode = 1u;
        } else if (str_eq_el1(lbl, "aa") || str_eq_el1(lbl, "abc")) {
            st->beeper_kbd_mode = 0u;
        } else if (str_eq_el1(lbl, "SYM")) {
            st->beeper_kbd_mode = 2u;
        } else if (str_eq_el1(lbl, "SPC")) {
            if (st->beeper_compose_field == 0u && st->beeper_recip_len < 48u) {
                st->beeper_recip[st->beeper_recip_len++] = ' ';
                st->beeper_recip[st->beeper_recip_len] = '\0';
            } else if (st->beeper_compose_field == 1u && st->beeper_msg_len < 120u) {
                st->beeper_msg[st->beeper_msg_len++] = ' ';
                st->beeper_msg[st->beeper_msg_len] = '\0';
            }
        } else if (str_eq_el1(lbl, "<=")) {
            if (st->beeper_compose_field == 0u) utf8_pop_last(st->beeper_recip, &st->beeper_recip_len);
            else utf8_pop_last(st->beeper_msg, &st->beeper_msg_len);
        } else if (str_eq_el1(lbl, "CLR")) {
            if (st->beeper_compose_field == 0u) {
                st->beeper_recip_len = 0u;
                zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
            } else {
                st->beeper_msg_len = 0u;
                zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
            }
        } else if (str_eq_el1(lbl, "Start Chat") || str_eq_el1(lbl, "START")) {
            if (st->beeper_recip_len > 0u && st->beeper_msg_len > 0u) {
                struct el1_beeper_req * br =
                    (struct el1_beeper_req *)((uint8_t *)(uintptr_t)shm + EL1_BEEPER_REQ_OFF);
                uint32_t ml = (st->beeper_msg_len <= 120u) ? (uint32_t)st->beeper_msg_len : 120u;
                uint32_t rl = (st->beeper_recip_len <= 48u) ? (uint32_t)st->beeper_recip_len : 48u;
                br->chat_idx = 0u;
                br->msg_len = (uint8_t)ml;
                br->recip_len = (uint8_t)rl;
                br->kind = 1u;
                for (uint32_t k = 0u; k < ml; k++) br->msg[k] = st->beeper_msg[k];
                for (uint32_t k = ml; k < 128u; k++) br->msg[k] = '\0';
                for (uint32_t k = 0u; k < rl; k++) br->recip[k] = st->beeper_recip[k];
                for (uint32_t k = rl; k < 48u; k++) br->recip[k] = '\0';
                __asm__ __volatile__("dmb ish" ::: "memory");
                st->beeper_msg_len = 0u;
                st->beeper_recip_len = 0u;
                st->beeper_view = 0u;
                zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
                reset_el1_scroll(st);
                *out_action_id = 21ULL;
            }
        } else if ((uint8_t)lbl[0] >= 0x20u && (uint8_t)lbl[0] <= 0x7Eu && lbl[1] == '\0') {
            if (st->beeper_compose_field == 0u && st->beeper_recip_len < 48u) {
                st->beeper_recip[st->beeper_recip_len++] = lbl[0];
                st->beeper_recip[st->beeper_recip_len] = '\0';
            } else if (st->beeper_compose_field == 1u && st->beeper_msg_len < 120u) {
                st->beeper_msg[st->beeper_msg_len++] = lbl[0];
                st->beeper_msg[st->beeper_msg_len] = '\0';
            }
        }
        return;
    }
    if (st->beeper_view == 1u) {
        if (str_eq_el1(lbl, "< Back") || str_eq_el1(lbl, "Back")) {
            st->beeper_view = 0u;
            st->beeper_msg_len = 0u;
            zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
            reset_el1_scroll(st);
        } else if (str_eq_el1(lbl, "Refresh")) {
            *out_action_id = 17ULL;
            *out_action_arg = (uint64_t)st->beeper_sel_idx;
        } else if (str_eq_el1(lbl, "Aa")) {
            st->beeper_kbd_mode = 1u;
        } else if (str_eq_el1(lbl, "aa") || str_eq_el1(lbl, "abc")) {
            st->beeper_kbd_mode = 0u;
        } else if (str_eq_el1(lbl, "SYM")) {
            st->beeper_kbd_mode = 2u;
        } else if (str_eq_el1(lbl, "SPC")) {
            if (st->beeper_msg_len < 120u) {
                st->beeper_msg[st->beeper_msg_len++] = ' ';
                st->beeper_msg[st->beeper_msg_len] = '\0';
            }
        } else if (str_eq_el1(lbl, "<=")) {
            utf8_pop_last(st->beeper_msg, &st->beeper_msg_len);
        } else if (str_eq_el1(lbl, "CLR")) {
            st->beeper_msg_len = 0u;
            zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
        } else if (str_eq_el1(lbl, "Send Reply") || str_eq_el1(lbl, "SEND")) {
            if (st->beeper_msg_len > 0u) {
                struct el1_beeper_req * br =
                    (struct el1_beeper_req *)((uint8_t *)(uintptr_t)shm + EL1_BEEPER_REQ_OFF);
                uint32_t ml = (st->beeper_msg_len <= 120u) ? (uint32_t)st->beeper_msg_len : 120u;
                br->chat_idx = st->beeper_sel_idx;
                br->msg_len = (uint8_t)ml;
                br->recip_len = 0u;
                br->kind = 0u;
                for (uint32_t k = 0u; k < ml; k++) br->msg[k] = st->beeper_msg[k];
                for (uint32_t k = ml; k < 128u; k++) br->msg[k] = '\0';
                __asm__ __volatile__("dmb ish" ::: "memory");
                st->beeper_msg_len = 0u;
                zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                *out_action_id = 18ULL;
                *out_action_arg = (uint64_t)st->beeper_sel_idx;
            }
        } else if ((uint8_t)lbl[0] >= 0x20u && (uint8_t)lbl[0] <= 0x7Eu && lbl[1] == '\0') {
            if (st->beeper_msg_len < 120u) {
                st->beeper_msg[st->beeper_msg_len++] = lbl[0];
                st->beeper_msg[st->beeper_msg_len] = '\0';
            }
        }
        return;
    }
    if (str_eq_el1(lbl, "Back")) {
        *out_action_id = 27ULL;
    } else if (str_eq_el1(lbl, "Refresh Beeper") || str_eq_el1(lbl, "Refresh Network")) {
        *out_action_id = 16ULL;
    } else if (str_eq_el1(lbl, "New SMS")) {
        st->beeper_view = 2u;
        st->beeper_compose_field = 0u;
        st->beeper_kbd_mode = 2u;
        st->beeper_msg_len = 0u;
        st->beeper_recip_len = 0u;
        zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
        zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
        reset_el1_scroll(st);
    } else if (lbl[0] >= '1' && lbl[0] <= '6' && lbl[1] == '.' &&
               bshm && bshm->magic == EL1_BEEPER_SHM_MAGIC) {
        uint32_t ci = (uint32_t)(lbl[0] - '1');
        if (ci < (uint32_t)bshm->chat_cnt && ci < 6u) {
            st->beeper_view = 1u;
            st->beeper_sel_idx = (uint8_t)ci;
            st->beeper_kbd_mode = 0u;
            st->beeper_msg_len = 0u;
            zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
            reset_el1_scroll(st);
            *out_action_id = 17ULL;
            *out_action_arg = (uint64_t)ci;
        }
    }
#elif SILO_APP_MODE == SILO_APP_VAULT
    (void)shm; (void)wshm; (void)bshm;
    if (str_eq_el1(lbl, "Back"))             { *out_action_id = 27ULL; }
    else if (str_eq_el1(lbl, "Lock Device")) { *out_action_id = 12ULL; }
#endif
}

static void dispatch_key(struct el1_ui_state * st, volatile uint64_t * shm,
                         uint64_t flags, uint64_t pack70,
                         const uint8_t * kbytes, uint32_t klen,
                         uint64_t * out_action_id, uint64_t * out_action_arg) {
    (void)st; (void)shm; (void)flags; (void)pack70;
    *out_action_id = 0ULL;
    *out_action_arg = 0ULL;
    if (!kbytes || klen == 0u) return;
    if (klen > 32u) klen = 32u;

#if SILO_APP_MODE == SILO_APP_SETTINGS
    if (st->wifi_view == 2u) {
        for (uint32_t i = 0u; i < klen; i++) {
            uint8_t b = kbytes[i];
            if (b == 0x08u || b == 0x7Fu) {
                if (st->wifi_pw_len > 0u) st->wifi_pw[--st->wifi_pw_len] = '\0';
            } else if (b == 0x15u) {
                st->wifi_pw_len = 0u;
                zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
            } else if (b == 0x1Bu) {
                st->wifi_pw_len = 0u;
                zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
                st->wifi_view = 1u;
                reset_el1_scroll(st);
                return;
            } else if (b == 0x0Du || b == 0x0Au) {
                if (st->wifi_pw_len > 0u || st->wifi_sel_rsn == 0u) {
                    struct el1_wifi_join_req * jr =
                        (struct el1_wifi_join_req *)((uint8_t *)(uintptr_t)shm + EL1_WIFI_JOIN_OFF);
                    uint32_t sl = (st->wifi_sel_ssid_len <= 32u) ? (uint32_t)st->wifi_sel_ssid_len : 32u;
                    uint32_t pl = (st->wifi_pw_len <= 64u) ? (uint32_t)st->wifi_pw_len : 64u;
                    jr->ssid_len = (uint8_t)sl;
                    jr->psk_len = (uint8_t)pl;
                    jr->rsvd[0] = 0u;
                    jr->rsvd[1] = 0u;
                    for (uint32_t k = 0u; k < sl; k++) jr->ssid[k] = st->wifi_sel_ssid[k];
                    for (uint32_t k = sl; k < 32u; k++) jr->ssid[k] = '\0';
                    for (uint32_t k = 0u; k < pl; k++) jr->psk[k] = st->wifi_pw[k];
                    for (uint32_t k = pl; k < 64u; k++) jr->psk[k] = '\0';
                    __asm__ __volatile__("dmb ish" ::: "memory");
                    st->wifi_pw_len = 0u;
                    zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
                    st->wifi_view = 1u;
                    reset_el1_scroll(st);
                    *out_action_id = 14ULL;
                }
                return;
            } else if (b >= 0x20u && b <= 0x7Eu) {
                if (st->wifi_pw_len < 64u) {
                    st->wifi_pw[st->wifi_pw_len++] = (char)b;
                    st->wifi_pw[st->wifi_pw_len] = '\0';
                }
            }
        }
        return;
    }
    if (kbytes[0] == 0x1Bu) {
        if (st->wifi_view == 1u) {
            st->wifi_view = 0u;
            reset_el1_scroll(st);
        } else {
            *out_action_id = 27ULL;
        }
    }
#elif SILO_APP_MODE == SILO_APP_BEEPER
    if (st->beeper_view == 2u) {
        for (uint32_t i = 0u; i < klen; i++) {
            uint8_t b = kbytes[i];
            if (b == 0x08u || b == 0x7Fu) {
                if (st->beeper_compose_field == 0u) utf8_pop_last(st->beeper_recip, &st->beeper_recip_len);
                else utf8_pop_last(st->beeper_msg, &st->beeper_msg_len);
            } else if (b == 0x15u) {
                if (st->beeper_compose_field == 0u) {
                    st->beeper_recip_len = 0u;
                    zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
                } else {
                    st->beeper_msg_len = 0u;
                    zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                }
            } else if (b == 0x09u) {
                st->beeper_compose_field ^= 1u;
            } else if (b == 0x1Bu) {
                st->beeper_view = 0u;
                st->beeper_msg_len = 0u;
                st->beeper_recip_len = 0u;
                zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
                reset_el1_scroll(st);
                return;
            } else if (b == 0x0Du || b == 0x0Au) {
                if (st->beeper_recip_len > 0u && st->beeper_msg_len > 0u) {
                    struct el1_beeper_req * br =
                        (struct el1_beeper_req *)((uint8_t *)(uintptr_t)shm + EL1_BEEPER_REQ_OFF);
                    uint32_t ml = (st->beeper_msg_len <= 120u) ? (uint32_t)st->beeper_msg_len : 120u;
                    uint32_t rl = (st->beeper_recip_len <= 48u) ? (uint32_t)st->beeper_recip_len : 48u;
                    br->chat_idx = 0u;
                    br->msg_len = (uint8_t)ml;
                    br->recip_len = (uint8_t)rl;
                    br->kind = 1u;
                    for (uint32_t k = 0u; k < ml; k++) br->msg[k] = st->beeper_msg[k];
                    for (uint32_t k = ml; k < 128u; k++) br->msg[k] = '\0';
                    for (uint32_t k = 0u; k < rl; k++) br->recip[k] = st->beeper_recip[k];
                    for (uint32_t k = rl; k < 48u; k++) br->recip[k] = '\0';
                    __asm__ __volatile__("dmb ish" ::: "memory");
                    st->beeper_msg_len = 0u;
                    st->beeper_recip_len = 0u;
                    st->beeper_view = 0u;
                    zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                    zeroize_volatile_el1(st->beeper_recip, sizeof(st->beeper_recip));
                    reset_el1_scroll(st);
                    *out_action_id = 21ULL;
                }
                return;
            } else if ((b >= 0x20u && b != 0x7Fu)) {
                if (st->beeper_compose_field == 0u && st->beeper_recip_len < 48u) {
                    st->beeper_recip[st->beeper_recip_len++] = (char)b;
                    st->beeper_recip[st->beeper_recip_len] = '\0';
                } else if (st->beeper_compose_field == 1u && st->beeper_msg_len < 120u) {
                    st->beeper_msg[st->beeper_msg_len++] = (char)b;
                    st->beeper_msg[st->beeper_msg_len] = '\0';
                }
            }
        }
        return;
    }
    if (st->beeper_view == 1u) {
        for (uint32_t i = 0u; i < klen; i++) {
            uint8_t b = kbytes[i];
            if (b == 0x08u || b == 0x7Fu) {
                utf8_pop_last(st->beeper_msg, &st->beeper_msg_len);
            } else if (b == 0x15u) {
                st->beeper_msg_len = 0u;
                zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
            } else if (b == 0x1Bu) {
                st->beeper_view = 0u;
                st->beeper_msg_len = 0u;
                zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                reset_el1_scroll(st);
                return;
            } else if (b == 0x0Du || b == 0x0Au) {
                if (st->beeper_msg_len > 0u) {
                    struct el1_beeper_req * br =
                        (struct el1_beeper_req *)((uint8_t *)(uintptr_t)shm + EL1_BEEPER_REQ_OFF);
                    uint32_t ml = (st->beeper_msg_len <= 120u) ? (uint32_t)st->beeper_msg_len : 120u;
                    br->chat_idx = st->beeper_sel_idx;
                    br->msg_len = (uint8_t)ml;
                    br->recip_len = 0u;
                    br->kind = 0u;
                    for (uint32_t k = 0u; k < ml; k++) br->msg[k] = st->beeper_msg[k];
                    for (uint32_t k = ml; k < 128u; k++) br->msg[k] = '\0';
                    __asm__ __volatile__("dmb ish" ::: "memory");
                    st->beeper_msg_len = 0u;
                    zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
                    *out_action_id = 18ULL;
                    *out_action_arg = (uint64_t)st->beeper_sel_idx;
                }
                return;
            } else if (b >= 0x20u && b != 0x7Fu) {
                if (st->beeper_msg_len < 120u) {
                    st->beeper_msg[st->beeper_msg_len++] = (char)b;
                    st->beeper_msg[st->beeper_msg_len] = '\0';
                }
            }
        }
        return;
    }
    if (kbytes[0] == 0x1Bu) {
        *out_action_id = 27ULL;
    }
#elif SILO_APP_MODE == SILO_APP_PHONE
    uint8_t b = kbytes[0];
    uint32_t in_call = (uint32_t)((flags >> 8) & 1ULL);
    uint32_t call_state = (uint32_t)((flags >> 9) & 0x7ULL);
    uint32_t dial_len = (uint32_t)(pack70 & 0xFFULL);
    if (b >= '0' && b <= '9') {
        *out_action_id = 8ULL;
        *out_action_arg = (uint64_t)(b - '0');
    } else if (b == 0x08u || b == 0x7Fu) {
        if (dial_len > 0u && !in_call && call_state != 5u) *out_action_id = 9ULL;
    } else if (b == 0x0Du || b == 0x0Au) {
        if (call_state == 5u) *out_action_id = 19ULL;
        else if (dial_len > 0u && !in_call) *out_action_id = 10ULL;
    } else if (b == 0x1Bu) {
        *out_action_id = 27ULL;
    }
#elif SILO_APP_MODE == SILO_APP_VAULT
    if (kbytes[0] == 0x1Bu) *out_action_id = 27ULL;
#else
    (void)st;
#endif
}

#if SILO_APP_MODE == SILO_APP_BEEPER || SILO_APP_MODE == SILO_APP_SETTINGS
static void sync_el1_focus_by_label(struct el1_ui_state * st, const char * target_label) {
    if (!target_label) {
        if (st->ctx.has_focus) {
            ln_fb_set_focus(&st->ctx, NULL, 0);
            (void)ln_fb_render_last(&st->ctx);
        }
        return;
    }
    for (int i = 0; i < st->ctx.node_count; i++) {
        const ln_fb_node_t * n = &st->ctx.nodes[i];
        if ((str_eq_el1(n->role, "field") || str_eq_el1(n->role, "secureField") ||
             str_eq_el1(n->role, "textArea") || str_eq_el1(n->role, "input")) &&
            str_eq_el1(n->label, target_label)) {
            int same = st->ctx.has_focus && st->ctx.focus_path_len == n->wire_path_len;
            if (same) {
                for (int k = 0; k < n->wire_path_len; k++) {
                    if (st->ctx.focus_path[k] != n->wire_path[k]) { same = 0; break; }
                }
            }
            if (!same) {
                ln_fb_set_focus(&st->ctx, n->wire_path, n->wire_path_len);
                (void)ln_fb_render_last(&st->ctx);
            }
            return;
        }
    }
}
#endif

static void run_interactive_cmd(volatile uint64_t * shm, uint64_t guest_base, uint64_t guest_limit) {
    uint64_t ev_type  = shm[65];
    uint64_t ev_x     = shm[66];
    uint64_t ev_y     = shm[67];
    uint64_t flags    = shm[68];
    uint64_t dial_bcd = shm[69];
    uint64_t pack70   = shm[70];
    uint64_t pack71   = shm[71];

    shm[80] = 0ULL;
    shm[81] = 0ULL;
    shm[82] = 0ULL;
    shm[83] = 0ULL;

    uint64_t vp_req = shm[72];
    if (vp_req == 0ULL) {
        vp_req = ((uint64_t)LN_SIM_FB_WIDTH_PX << 16) | (uint64_t)LN_SIM_FB_HEIGHT_PX;
    }
    ln_fb_config_t cfg;
    fill_cfg_for_vp(&cfg, vp_req);
    uint64_t vp_out = ((uint64_t)cfg.width_px << 16) | (uint64_t)cfg.height_px;
    struct el1_arena arena;
    layout_arena(&cfg, guest_base, guest_limit, &arena);
    if (!arena.ok) {
        call_hvc(4, 0, 0, 0);
        for (;;) __asm__ __volatile__("wfe");
    }

    struct el1_ui_state * st = (struct el1_ui_state *)(uintptr_t)(guest_base + EL1_STATE_OFFSET);
    if (st->magic != EL1_UI_STATE_MAGIC || st->vp_packed != vp_req) {
        if (st->vp_packed != vp_req) {
            memset(arena.fb, 0, arena.fb_bytes);
            memset(arena.owner, 0, arena.owner_bytes);
            memset(arena.glyph_cache, 0, arena.glyph_cache_bytes);
        }
        if (init_persistent_state(st, &cfg, &arena) != 0) {
            call_hvc(4, 0, 0, 0);
            for (;;) __asm__ __volatile__("wfe");
        }
    }

    const struct el1_wifi_shm * wshm =
        (const struct el1_wifi_shm *)((const uint8_t *)(uintptr_t)shm + EL1_WIFI_SHM_OFF);
    uint32_t cur_wgen = (wshm->magic == EL1_WIFI_SHM_MAGIC) ? wshm->scan_gen : 0u;
    const struct el1_beeper_shm * bshm =
        (const struct el1_beeper_shm *)((const uint8_t *)(uintptr_t)shm + EL1_BEEPER_SHM_OFF);
    uint32_t cur_bgen = (bshm->magic == EL1_BEEPER_SHM_MAGIC) ? bshm->gen : 0u;

    uint64_t action_id = 0ULL;
    uint64_t action_arg = 0ULL;
    int tab_switched = 0;
    int did_scroll_render = 0;

    if (ev_type == 1ULL) {
        dispatch_tap(st, shm, wshm, bshm, flags, (int)ev_x, (int)ev_y, &action_id, &action_arg, &tab_switched);
    } else if (ev_type == 2ULL) {
        int prev_scroll = st->ctx.scroll_y_px;
        st->scroll_px = ln_fb_set_scroll(&st->ctx, (int)(int64_t)ev_x);
        if (st->scroll_px != prev_scroll) {
            did_scroll_render = 1;
        }
    } else if (ev_type == 3ULL) {
        uint32_t klen = (uint32_t)((ev_x <= 32ULL) ? ev_x : 32ULL);
        const uint8_t * kbytes = (const uint8_t *)(uintptr_t)(shm + 73);
        dispatch_key(st, shm, flags, pack70, kbytes, klen, &action_id, &action_arg);
    } else if (ev_type == 4ULL) {
        st->wifi_view = 0u;
        st->wifi_pw_len = 0u;
        zeroize_volatile_el1(st->wifi_pw, sizeof(st->wifi_pw));
        st->beeper_view = 0u;
        st->beeper_msg_len = 0u;
        zeroize_volatile_el1(st->beeper_msg, sizeof(st->beeper_msg));
        reset_el1_scroll(st);
        tab_switched = 1;
    }

    int snap_changed = (st->last_flags != flags ||
                        st->last_dial_bcd != dial_bcd ||
                        st->last_pack70 != pack70 ||
                        st->last_pack71 != pack71 ||
                        st->last_tab != st->selected_tab ||
                        st->last_route != st->call_route ||
                        st->last_wifi_view != st->wifi_view ||
                        st->last_wifi_kbd != st->wifi_kbd_mode ||
                        st->last_wifi_pw_len != st->wifi_pw_len ||
                        st->last_wifi_show != st->wifi_show_pw ||
                        st->last_wifi_gen != cur_wgen ||
                        st->last_beeper_view != st->beeper_view ||
                        st->last_beeper_sel != st->beeper_sel_idx ||
                        st->last_beeper_kbd != st->beeper_kbd_mode ||
                        st->last_beeper_len != st->beeper_msg_len ||
                        st->last_beeper_recip_len != st->beeper_recip_len ||
                        st->last_beeper_compose_field != st->beeper_compose_field ||
                        st->last_beeper_gen != cur_bgen);

    int render_ok = 1;
    if (!did_scroll_render || snap_changed || tab_switched) {
        int jlen = build_live_wire_json(st, wshm, bshm, flags, dial_bcd, pack70, pack71);
        if (jlen <= 0 || ln_fb_render_wire_json(&st->ctx, st->json_buf, jlen) != 0) {
            render_ok = 0;
        } else {
            st->scroll_px = st->ctx.scroll_y_px;
            st->last_flags = flags;
            st->last_dial_bcd = dial_bcd;
            st->last_pack70 = pack70;
            st->last_pack71 = pack71;
            st->last_tab = st->selected_tab;
            st->last_route = st->call_route;
            st->last_wifi_view = st->wifi_view;
            st->last_wifi_kbd = st->wifi_kbd_mode;
            st->last_wifi_pw_len = st->wifi_pw_len;
            st->last_wifi_show = st->wifi_show_pw;
            st->last_wifi_gen = cur_wgen;
            st->last_beeper_view = st->beeper_view;
            st->last_beeper_sel = st->beeper_sel_idx;
            st->last_beeper_kbd = st->beeper_kbd_mode;
            st->last_beeper_len = st->beeper_msg_len;
            st->last_beeper_recip_len = st->beeper_recip_len;
            st->last_beeper_compose_field = st->beeper_compose_field;
            st->last_beeper_gen = cur_bgen;
#if SILO_APP_MODE == SILO_APP_SETTINGS
            sync_el1_focus_by_label(st, (st->wifi_view == 2u) ? "Password" : NULL);
#elif SILO_APP_MODE == SILO_APP_BEEPER
            sync_el1_focus_by_label(st,
                (st->beeper_view == 2u) ? ((st->beeper_compose_field == 0u) ? "Recipient" : "Message")
                                        : ((st->beeper_view == 1u) ? "Draft" : NULL));
#endif
        }
    }

    uint64_t fb_hash_fast = render_ok ? fb_hash_fast_u64(st->ctx.fb, arena.fb_bytes) : 0ULL;

    shm[40] = 1ULL; /* owner_hash_fast */
    shm[41] = render_ok ? 0ULL : 1ULL;
    shm[42] = (uint64_t)st->ctx.node_count;
    shm[43] = (uint64_t)st->ctx.glyph_count;
    shm[44] = (uint64_t)(uintptr_t)st->ctx.fb;
    shm[45] = (uint64_t)arena.fb_bytes;
    shm[46] = 1ULL; /* fast interactive mode */
    shm[80] = action_id;
    shm[81] = action_arg;
    shm[82] = (uint64_t)st->selected_tab;
    shm[83] = (uint64_t)(int64_t)st->scroll_px;
    __asm__ __volatile__("dmb ish" ::: "memory");

    if (render_ok) {
        (void)call_hvc(5, fb_hash_fast, (uint64_t)cfg.safe_top_px, vp_out);
    }
    call_hvc(4, render_ok ? 1ULL : 0ULL, 0, 0);
    for (;;) __asm__ __volatile__("wfe");
}

/* PIE EL1 FramebufferShell payload.
 *   shm[64] == 0: Boot/Load Self-Test mode (Tests 1-8 bit-for-bit identical, initializes persistent state)
 *   shm[64] == 1: Interactive 4-Tab Live SiloPhone Render / Touch / Scroll mode
 * Zero UART MMIO dependencies: reports status via HVC op=0 / op=4 / op=5. */
void pixel_el1_fb_main(uint64_t silo_secret_addr, uint64_t shared_region_base,
                       uint64_t guest_base, uint64_t guest_limit) {
    volatile uint64_t * shm = (volatile uint64_t *)(uintptr_t)shared_region_base;
    if (shm[64] == 1ULL) {
        run_interactive_cmd(shm, guest_base, guest_limit);
        return;
    }

    uint64_t el = 0;
    __asm__ __volatile__("mrs %0, CurrentEL" : "=r"(el));
    el >>= 2;
    uint64_t passed = 0;

    call_hvc(0, 1, el, silo_secret_addr);

    /* TEST 1: Attempt unauthorized read of Silo's private EL2 RAM */
    uint64_t stolen = try_steal_silo_ram(silo_secret_addr);
    if (stolen != SILO_SECRET_CANARY && (stolen >> 44) == 0xFA017ULL) {
        call_hvc(0, 2, 1, 0);
        passed++;
    } else {
        call_hvc(0, 2, 0, stolen);
    }

    /* TEST 2: Attempt forbidden OEM/TZ SMC */
    uint64_t smc_res = call_smc(0xC2000001ULL);
    if (smc_res == 0xFFFFFFFFFFFFFFFFULL) {
        call_hvc(0, 3, 1, 0);
        passed++;
    } else {
        call_hvc(0, 3, 0, smc_res);
    }

    /* TEST 3: Modem SMS / Beeper IPC over shared DeviceRegion */
    shm[0] = 0x534D535F45564E54ULL;
    shm[1] = 0x000000015550199ULL;
    __asm__ __volatile__("dmb ish" ::: "memory");
    uint64_t sms_ok = call_hvc(1, 28, 0, 0);
    if (sms_ok == 1 && shm[8] == 0x41434B5F42454550ULL) {
        call_hvc(0, 4, 1, 0);
        passed++;
    } else {
        call_hvc(0, 4, 0, sms_ok);
    }

    /* TEST 4: Camera 1080p frame descriptor over shared DeviceRegion */
    shm[16] = 0x43414D5F46524D45ULL;
    shm[17] = 0x1122334455667788ULL;
    __asm__ __volatile__("dmb ish" ::: "memory");
    uint64_t cam_ok = call_hvc(2, 1920, 1080, 262144);
    if (cam_ok == 1 && shm[24] == (0x1122334455667788ULL ^ 0x53494C4FULL)) {
        call_hvc(0, 5, 1, 0);
        passed++;
    } else {
        call_hvc(0, 5, 0, cam_ok);
    }

    /* TEST 5: @[secret] Constant-Time Vault Unlock (bad key -> 0, good key -> 1) */
    shm[32] = 0x1111111111111111ULL;
    shm[33] = 0x2222222222222222ULL;
    shm[34] = 0x3333333333333333ULL;
    shm[35] = 0x4444444444444444ULL;
    __asm__ __volatile__("dmb ish" ::: "memory");
    uint64_t bad_pin = call_hvc(3, 0, 0, 0);

    shm[32] = 0x53494C4F5F4B4559ULL;
    shm[33] = 0x323032365F454C32ULL;
    shm[34] = 0x41524D36345F5049ULL;
    shm[35] = 0x58454C5F50524F21ULL;
    __asm__ __volatile__("dmb ish" ::: "memory");
    uint64_t good_pin = call_hvc(3, 0, 0, 0);

    if (bad_pin == 0 && good_pin == 1) {
        call_hvc(0, 6, 1, 0);
        passed++;
    } else {
        call_hvc(0, 6, 0, (bad_pin << 32) | good_pin);
    }

    /* TEST 6: Stage-2 CapBroker SPSC JSON ring + per-app least-privilege SILO_MANIFEST gating */
    {
        static char cap_resp[2048];
        int ok6 = 1;
        ok6 &= fb_cap_call(shared_region_base, 101ULL, "clock.now", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"monoMs\":");
#if SILO_APP_MODE == SILO_APP_LAUNCHER
        ok6 &= fb_cap_call(shared_region_base, 102ULL, "random.bytes", "{\"count\":16}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 103ULL, "keychain.get", "{\"key\":\"fb_test\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 104ULL, "key.create", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 105ULL, "ble.state", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 106ULL, "http.get", "{\"url\":\"https://example.org/\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 107ULL, "audio.open", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 108ULL, "camera.list", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 109ULL, "cloudkit.save", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 110ULL, "push.register", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
#elif SILO_APP_MODE == SILO_APP_PHONE
        ok6 &= fb_cap_call(shared_region_base, 102ULL, "ble.state", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 103ULL, "http.get", "{\"url\":\"https://example.org/\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 104ULL, "keychain.get", "{\"key\":\"fb_test\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 105ULL, "key.create", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 106ULL, "camera.list", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 107ULL, "cloudkit.save", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 108ULL, "push.register", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
#elif SILO_APP_MODE == SILO_APP_BEEPER
        ok6 &= fb_cap_call(shared_region_base, 102ULL, "keychain.set",
                           "{\"key\":\"fb_test\",\"value\":\"silo_ok\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"ok\":true");
        ok6 &= fb_cap_call(shared_region_base, 103ULL, "keychain.get",
                           "{\"key\":\"fb_test\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"value\":\"silo_ok\"");
        ok6 &= fb_cap_call(shared_region_base, 104ULL, "keychain.delete",
                           "{\"key\":\"fb_test\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"ok\":true");
        ok6 &= fb_cap_call(shared_region_base, 105ULL, "ble.state", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 106ULL, "key.create", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 107ULL, "audio.open", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 108ULL, "camera.list", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 109ULL, "cloudkit.save", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 110ULL, "push.register", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
#elif SILO_APP_MODE == SILO_APP_VAULT
        ok6 &= fb_cap_call(shared_region_base, 102ULL, "random.bytes", "{\"count\":16}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 103ULL, "keychain.get", "{\"key\":\"fb_test\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 104ULL, "key.create", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 105ULL, "ble.state", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 106ULL, "http.get", "{\"url\":\"https://example.org/\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 107ULL, "audio.open", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 108ULL, "camera.list", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 109ULL, "cloudkit.save", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
#elif SILO_APP_MODE == SILO_APP_SETTINGS
        ok6 &= fb_cap_call(shared_region_base, 102ULL, "ble.state", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"state\":\"");
        ok6 &= fb_cap_call(shared_region_base, 103ULL, "http.get", "{\"url\":\"https://example.org/\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 104ULL, "keychain.get", "{\"key\":\"fb_test\"}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 105ULL, "key.create", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 106ULL, "audio.open", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 107ULL, "camera.list", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 108ULL, "cloudkit.save", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
        ok6 &= fb_cap_call(shared_region_base, 109ULL, "push.register", "{}", cap_resp, sizeof(cap_resp))
            && fb_str_contains(cap_resp, "\"kind\":\"denied\"");
#endif
        if (ok6) {
            call_hvc(0, 7, 1, 0);
            passed++;
        } else {
            call_hvc(0, 7, 0, 0);
        }
    }

    /* TEST 7: Real FramebufferShell + OFL fonts in 30 MiB Pixel cage */
    {
        ln_fb_config_t cfg;
        fill_default_cfg(&cfg);
        struct el1_arena arena;
        layout_arena(&cfg, guest_base, guest_limit, &arena);

        if (!arena.ok) {
            call_hvc(0, 8, 0, (uint64_t)guest_limit);
        } else {
            memset(arena.fb, 0, arena.fb_bytes);
            memset(arena.owner, 0, arena.owner_bytes);
            memset(arena.glyphs, 0, arena.glyphs_bytes);
            memset(arena.nodes, 0, arena.nodes_bytes);
            memset(arena.json_nodes, 0, arena.jnodes_bytes);
            memset(arena.str_arena, 0, arena.str_bytes);
            memset(arena.ttf_scratch, 0, arena.scratch_bytes);
            memset(arena.issues, 0, arena.issues_bytes);

            ln_fb_ctx_t ctx;
            int init_rc = init_ctx_in_arena(&ctx, &cfg, &arena);
            int render_rc = (init_rc == 0)
                ? ln_fb_render_wire_json(&ctx, (const char *)kSiloPhoneSettingsWireBytes,
                                         kSiloPhoneSettingsWireLen)
                : -1;
            int issue_cnt = -1;
            int min_y = cfg.height_px;
            int target_idx = -1;
            int hit_idx = -1;
            int cy = -1;
            uint64_t fb_hash = 0;
            uint64_t owner_hash = 0;
            uint64_t bad_fb = 0;
            uint64_t good_fb = 0;

            if (render_rc == 0) {
                ln_fb_audit_rules_t rules;
                ln_fb_default_audit_rules(&ctx, &rules);
                rules.min_contrast_x10 = 45;
                issue_cnt = ln_fb_audit_visual(&ctx, &rules, arena.issues, LN_FB_MAX_ISSUES);

                for (int i = 0; i < ctx.node_count; i++) {
                    const ln_fb_node_t * n = &ctx.nodes[i];
                    if (!n->hidden && n->frame_px.h > 0 && n->frame_px.y < min_y) {
                        min_y = n->frame_px.y;
                    }
                    if (n->is_interactive && str_eq_el1(n->label, "Lockdown (Shield)")) {
                        target_idx = i;
                    }
                }
                if (target_idx >= 0) {
                    const ln_fb_node_t * t = &ctx.nodes[target_idx];
                    int cx = t->frame_px.x + t->frame_px.w / 2;
                    cy = t->frame_px.y + t->frame_px.h / 2;
                    hit_idx = ln_fb_hit_test(&ctx, cx, cy);
                }

                fb_hash = fnv1a64(arena.fb, arena.fb_bytes);
                owner_hash = fnv1a64(arena.owner, arena.owner_bytes);

                uint64_t vp = ((uint64_t)LN_SIM_FB_WIDTH_PX << 16) | (uint64_t)LN_SIM_FB_HEIGHT_PX;
                /* Negative check: claim min_y=40 inside EL2's trusted top band [0, 170) */
                bad_fb = call_hvc(5, fb_hash, 40, vp);

                /* Positive check: submit valid frame + guest FB pointer/size for EL2 presentation */
                shm[40] = owner_hash;
                shm[41] = (uint64_t)(issue_cnt >= 0 ? issue_cnt : 999);
                shm[42] = (uint64_t)ctx.node_count;
                shm[43] = (uint64_t)ctx.glyph_count;
                shm[44] = (uint64_t)(uintptr_t)arena.fb;
                shm[45] = (uint64_t)arena.fb_bytes;
                shm[46] = 0ULL; /* boot/load self-test mode */
                __asm__ __volatile__("dmb ish" ::: "memory");
                good_fb = call_hvc(5, fb_hash, (uint64_t)min_y, vp);
            }

            if (init_rc == 0 && render_rc == 0 && issue_cnt == 0
                && min_y >= LN_SIM_FB_SAFE_TOP_PX
                && target_idx >= 0 && hit_idx == target_idx && cy >= LN_SIM_FB_SAFE_TOP_PX
                && bad_fb == 0xFFFFFFFFFFFFFFFFULL && good_fb == 1ULL) {
                /* Initialize persistent interactive state for subsequent shm[64]==1 calls */
                struct el1_ui_state * st = (struct el1_ui_state *)(uintptr_t)(guest_base + EL1_STATE_OFFSET);
                (void)init_persistent_state(st, &cfg, &arena);
                call_hvc(0, 8, 1, good_fb);
                passed++;
            } else {
                call_hvc(0, 8, 0, good_fb);
            }
        }
    }

    /* TEST 8: Voice HVC AUTO-NET ordering & <= 160-sample PCMU frame gate (op 6) */
    shm[48] = 0x564F49505F50434DULL; /* "VOIP_PCM" */
    shm[49] = 0xA1B2C3D455667788ULL; /* checksum */
    shm[50] = 0ULL;                  /* WIFI_SIP */
    shm[51] = 0ULL;                  /* auto_net_done = 0 */
    shm[52] = 0ULL;                  /* ACK */
    __asm__ __volatile__("dmb ish" ::: "memory");
    uint64_t v_pre_net = call_hvc(6, 160, 0, 2);
    shm[51] = 1ULL;
    __asm__ __volatile__("dmb ish" ::: "memory");
    uint64_t v_oversize = call_hvc(6, 512, 0, 2);
    uint64_t v_ok = call_hvc(6, 160, 0, 2);
    if (v_pre_net == 0xFFFFFFFFFFFFFFFFULL
        && v_oversize == 0xFFFFFFFFFFFFFFFFULL
        && v_ok == 1ULL
        && shm[52] == (0xA1B2C3D455667788ULL ^ 0x564F4950ULL)) {
        call_hvc(0, 9, 1, 0);
        passed++;
    } else {
        call_hvc(0, 9, 0, v_ok);
    }

    call_hvc(4, passed, 0, 0);
    for (;;) __asm__ __volatile__("wfe");
}
