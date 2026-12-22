#include <stddef.h>
#include <stdint.h>
#include "../el1_fb/ln_cap_abi.h"

#define HVC_EXIT          4ULL
#define HVC_CONSOLE_WRITE 10ULL

static uint64_t hvc3(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) {
    register uint64_t x0 __asm__("x0") = op;
    register uint64_t x1 __asm__("x1") = a0;
    register uint64_t x2 __asm__("x2") = a1;
    register uint64_t x3 __asm__("x3") = a2;
    __asm__ __volatile__("hvc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3) : "memory");
    return x0;
}

static void el1_puts(const char * s) {
    size_t n = 0u;
    while (s[n] != '\0') n++;
    if (n > 0u) (void)hvc3(HVC_CONSOLE_WRITE, (uint64_t)(uintptr_t)s, (uint64_t)n, 0ULL);
}

static void dcache_civac(uintptr_t addr, size_t len) {
    uintptr_t p = addr & ~(uintptr_t)63u;
    uintptr_t end = addr + len;
    while (p < end) {
        __asm__ __volatile__("dc civac, %0" :: "r"(p) : "memory");
        p += 64u;
    }
    __asm__ __volatile__("dsb sy" ::: "memory");
}

static int str_contains(const char * hay, const char * needle) {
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

static size_t c_strlen(const char * s) {
    size_t n = 0u;
    while (s[n] != '\0') n++;
    return n;
}

static void buf_app_str(char * buf, size_t cap, size_t * pos, const char * s) {
    while (*s && *pos + 1u < cap) buf[(*pos)++] = *s++;
    buf[*pos] = '\0';
}

static void buf_app_u64(char * buf, size_t cap, size_t * pos, uint64_t v) {
    char tmp[24];
    int n = 0;
    if (v == 0ULL) tmp[n++] = '0';
    else { while (v > 0ULL && n < 24) { tmp[n++] = (char)('0' + (v % 10ULL)); v /= 10ULL; } }
    while (n > 0 && *pos + 1u < cap) buf[(*pos)++] = tmp[--n];
    buf[*pos] = '\0';
}

static int cap_call(uint64_t shared_base, uint64_t id, const char * name,
                    const char * args_json, char * resp_out, size_t resp_cap) {
    static char req_json[4096];
    struct ln_cap_json_ring * req = ln_cap_get_req_ring((uintptr_t)shared_base);
    struct ln_cap_json_ring * resp = ln_cap_get_resp_ring((uintptr_t)shared_base);

    dcache_civac((uintptr_t)req, 192u);
    dcache_civac((uintptr_t)resp, 192u);
    if (req->magic != LN_CAP_JSON_RING_MAGIC || resp->magic != LN_CAP_JSON_RING_MAGIC) {
        return 0;
    }

    size_t pos = 0u;
    buf_app_str(req_json, sizeof(req_json), &pos, "{\"id\":");
    buf_app_u64(req_json, sizeof(req_json), &pos, id);
    buf_app_str(req_json, sizeof(req_json), &pos, ",\"name\":\"");
    buf_app_str(req_json, sizeof(req_json), &pos, name);
    buf_app_str(req_json, sizeof(req_json), &pos, "\",\"args\":");
    buf_app_str(req_json, sizeof(req_json), &pos, args_json);
    buf_app_str(req_json, sizeof(req_json), &pos, "}");

    uint32_t slot_idx = req->head % LN_CAP_JSON_RING_SLOTS;
    if (ln_cap_json_push(req, id, (const uint8_t *)req_json, (uint32_t)pos, 0u) != 0) return 0;
    dcache_civac((uintptr_t)&req->slots[slot_idx], 64u + pos);
    dcache_civac((uintptr_t)req, 192u);

    if (ln_cap_hvc_call(0ULL, 0ULL) == 0ULL) return 0;

    dcache_civac((uintptr_t)resp, 192u);
    while (resp->tail != resp->head) {
        uint32_t ridx = resp->tail % LN_CAP_JSON_RING_SLOTS;
        dcache_civac((uintptr_t)&resp->slots[ridx], sizeof(struct ln_cap_json_slot));
        uint64_t out_id = 0ULL;
        uint32_t out_len = 0u;
        uint32_t out_flags = 0u;
        if (ln_cap_json_pop(resp, &out_id, (uint8_t *)resp_out, (uint32_t)(resp_cap - 1u),
                            &out_len, &out_flags) == 1) {
            dcache_civac((uintptr_t)resp, 192u);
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

static int parse_u64_after(const char * json, const char * key, uint64_t * out) {
    size_t klen = c_strlen(key);
    for (size_t i = 0u; json[i] != '\0'; i++) {
        size_t j = 0u;
        while (j < klen && json[i + j] == key[j]) j++;
        if (j == klen) {
            const char * p = json + i + klen;
            while (*p == ' ') p++;
            if (*p < '0' || *p > '9') return 0;
            uint64_t v = 0ULL;
            while (*p >= '0' && *p <= '9') {
                v = v * 10ULL + (uint64_t)(*p - '0');
                p++;
            }
            *out = v;
            return 1;
        }
    }
    return 0;
}

static int parse_str_after(const char * json, const char * key, char * out, size_t cap) {
    size_t klen = c_strlen(key);
    for (size_t i = 0u; json[i] != '\0'; i++) {
        size_t j = 0u;
        while (j < klen && json[i + j] == key[j]) j++;
        if (j == klen) {
            const char * p = json + i + klen;
            size_t n = 0u;
            while (*p && *p != '"' && n + 1u < cap) out[n++] = *p++;
            out[n] = '\0';
            return (*p == '"') ? 1 : 0;
        }
    }
    return 0;
}

void cap_test_el1_main(uint64_t silo_secret_addr, uint64_t shared_base,
                       uint64_t guest_base, uint64_t guest_limit) {
    (void)silo_secret_addr;
    (void)guest_base;
    (void)guest_limit;
    static char resp[4096];
    static char pub[200];
    static char handle_args[256];
    int pass = 0;
    int fail = 0;

#define CHECK(cond, tag) do { \
    if (cond) { pass++; } else { fail++; el1_puts("CAP TEST FAIL: " tag "\n"); } \
} while (0)

    /* 1. Manifest gating: http.get NOT declared in test.silo.alpha -> denied */
    CHECK(cap_call(shared_base, 1ULL, "http.get", "{\"url\":\"https://example.org/\"}", resp, sizeof(resp))
          && str_contains(resp, "\"kind\":\"denied\""), "manifest_http_deny");

    /* 2. KeyBackend P-256 lifecycle */
    CHECK(cap_call(shared_base, 2ULL, "key.create",
                   "{\"key\":\"el1_k1\",\"access\":\"unlocked\",\"hardware\":\"required\"}", resp, sizeof(resp))
          && str_contains(resp, "\"backed\":\"el2Vault\"")
          && parse_str_after(resp, "\"publicKey\":\"", pub, sizeof(pub))
          && c_strlen(pub) == 130u, "key_create");
    CHECK(cap_call(shared_base, 3ULL, "key.public", "{\"key\":\"el1_k1\"}", resp, sizeof(resp))
          && str_contains(resp, pub), "key_public");
    CHECK(cap_call(shared_base, 4ULL, "key.info", "{\"key\":\"el1_k1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"exists\":true"), "key_info");
    CHECK(cap_call(shared_base, 5ULL, "key.sign",
                   "{\"key\":\"el1_k1\",\"message\":\"68656c6c6f\"}", resp, sizeof(resp))
          && str_contains(resp, "\"signature\":\""), "key_sign");
    /* P-256 key.agree with own generated P-256 publicKey */
    {
        static char agree_args[320];
        size_t ap = 0u;
        buf_app_str(agree_args, sizeof(agree_args), &ap, "{\"key\":\"el1_k1\",\"peerPublicKey\":\"");
        buf_app_str(agree_args, sizeof(agree_args), &ap, pub);
        buf_app_str(agree_args, sizeof(agree_args), &ap, "\"}");
        CHECK(cap_call(shared_base, 7ULL, "key.agree", agree_args, resp, sizeof(resp))
              && str_contains(resp, "\"sharedSecret\":\""), "key_agree_p256");
    }
    CHECK(cap_call(shared_base, 8ULL, "key.delete", "{\"key\":\"el1_k1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"ok\":true"), "key_delete");
    CHECK(cap_call(shared_base, 9ULL, "key.info", "{\"key\":\"el1_k1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"exists\":false"), "key_deleted_info");

    /* 3. Keychain VaultStore lifecycle */
    CHECK(cap_call(shared_base, 10ULL, "keychain.add", "{\"key\":\"s1\",\"value\":\"v1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"ok\":true"), "kc_add");
    CHECK(cap_call(shared_base, 11ULL, "keychain.add", "{\"key\":\"s1\",\"value\":\"v2\"}", resp, sizeof(resp))
          && str_contains(resp, "\"exists\":true"), "kc_dup");
    CHECK(cap_call(shared_base, 12ULL, "keychain.get", "{\"key\":\"s1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"value\":\"v1\""), "kc_get");
    CHECK(cap_call(shared_base, 13ULL, "keychain.protect", "{\"key\":\"s1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"changed\":true"), "kc_protect");
    CHECK(cap_call(shared_base, 14ULL, "keychain.attributes", "{\"key\":\"s1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"userPresence\":true"), "kc_attr");
    CHECK(cap_call(shared_base, 15ULL, "keychain.delete", "{\"key\":\"s1\"}", resp, sizeof(resp))
          && str_contains(resp, "\"ok\":true"), "kc_del");

    /* 4. random.bytes & clock.* */
    CHECK(cap_call(shared_base, 16ULL, "random.bytes", "{\"count\":32}", resp, sizeof(resp))
          && str_contains(resp, "\"hex\":\""), "random_bytes");
    CHECK(cap_call(shared_base, 17ULL, "clock.now", "{}", resp, sizeof(resp))
          && str_contains(resp, "\"monoMs\":"), "clock_now");
    CHECK(cap_call(shared_base, 18ULL, "clock.timezone", "{}", resp, sizeof(resp))
          && str_contains(resp, "\"id\":\"UTC\""), "clock_tz");

    /* 5. audio.* */
    uint64_t ah = 0ULL;
    CHECK(cap_call(shared_base, 19ULL, "audio.open",
                   "{\"direction\":\"duplex\",\"sampleRate\":8000,\"channels\":1,\"frameSamples\":160}",
                   resp, sizeof(resp))
          && parse_u64_after(resp, "\"handle\":", &ah), "audio_open");
    {
        size_t hp = 0u;
        buf_app_str(handle_args, sizeof(handle_args), &hp, "{\"handle\":");
        buf_app_u64(handle_args, sizeof(handle_args), &hp, ah);
        buf_app_str(handle_args, sizeof(handle_args), &hp, ",\"route\":\"speaker\"}");
        CHECK(cap_call(shared_base, 20ULL, "audio.setRoute", handle_args, resp, sizeof(resp))
              && str_contains(resp, "\"ok\":true"), "audio_route");
        hp = 0u;
        buf_app_str(handle_args, sizeof(handle_args), &hp, "{\"handle\":");
        buf_app_u64(handle_args, sizeof(handle_args), &hp, ah);
        buf_app_str(handle_args, sizeof(handle_args), &hp, "}");
        CHECK(cap_call(shared_base, 21ULL, "audio.close", handle_args, resp, sizeof(resp))
              && str_contains(resp, "\"ok\":true"), "audio_close");
    }

    /* 6. camera.* */
    uint64_t ch = 0ULL;
    CHECK(cap_call(shared_base, 22ULL, "camera.list", "{}", resp, sizeof(resp))
          && str_contains(resp, "\"ok\":true"), "cam_list");
    CHECK(cap_call(shared_base, 23ULL, "camera.open",
                   "{\"sensorId\":2,\"width\":1920,\"height\":1080,\"format\":\"raw10\"}", resp, sizeof(resp))
          && parse_u64_after(resp, "\"handle\":", &ch), "cam_open");
    {
        size_t hp = 0u;
        buf_app_str(handle_args, sizeof(handle_args), &hp, "{\"handle\":");
        buf_app_u64(handle_args, sizeof(handle_args), &hp, ch);
        buf_app_str(handle_args, sizeof(handle_args), &hp, "}");
        CHECK(cap_call(shared_base, 24ULL, "camera.close", handle_args, resp, sizeof(resp))
              && str_contains(resp, "\"ok\":true"), "cam_close");
    }

    /* 7. ble.* */
    CHECK(cap_call(shared_base, 25ULL, "ble.state", "{}", resp, sizeof(resp))
          && str_contains(resp, "\"state\":\"unsupported\""), "ble_state");
    CHECK(cap_call(shared_base, 26ULL, "ble.scan", "{\"services\":[]}", resp, sizeof(resp))
          && str_contains(resp, "\"error\":\"unsupported\""), "ble_scan");

    /* 8. HVC_FB_FLIP bounds + split-trust band checks */
    volatile uint64_t * shm = (volatile uint64_t *)(uintptr_t)shared_base;
    shm[54] = 0ULL; shm[55] = 0ULL; shm[56] = 0ULL;
    dcache_civac((uintptr_t)shared_base + 432u, 32u);
    CHECK(hvc3(LN_HVC_FB_FLIP, 0x00500000ULL, 1ULL, 0ULL) == 1ULL, "fb_flip_ok");
    CHECK(hvc3(LN_HVC_FB_FLIP, 0x00500004ULL, 2ULL, 0ULL) == 0xFFFFFFFFFFFFFFFFULL, "fb_flip_unaligned");
    CHECK(hvc3(LN_HVC_FB_FLIP, 0x03F00000ULL, 3ULL, 0ULL) == 0xFFFFFFFFFFFFFFFFULL, "fb_flip_oob");
    shm[54] = 0x464C4950ULL;
    shm[55] = (40ULL << 32);
    shm[56] = (100ULL << 32) | 100ULL;
    dcache_civac((uintptr_t)shared_base + 432u, 32u);
    CHECK(hvc3(LN_HVC_FB_FLIP, 0x00500000ULL, 4ULL, 0ULL) == 0xFFFFFFFFFFFFFFFFULL, "fb_flip_trustband");
    shm[54] = 0ULL; shm[55] = 0ULL; shm[56] = 0ULL;
    dcache_civac((uintptr_t)shared_base + 432u, 32u);

    if (fail == 0 && pass > 0) {
        el1_puts("EL1 CAP TEST    : PASS (manifest/Key/Keychain/Random/Clock/Audio/Cam/BLE/FbFlip)\n");
        hvc3(HVC_EXIT, 0ULL, 0ULL, 0ULL);
    } else {
        el1_puts("EL1 CAP TEST    : FAIL\n");
        hvc3(HVC_EXIT, 1ULL, 0ULL, 0ULL);
    }
    for (;;) __asm__ __volatile__("wfe");
}
