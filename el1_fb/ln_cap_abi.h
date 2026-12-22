/* Freestanding Silo Stage-2 Capability Broker & Hardware Ring ABI
 *
 * Shared memory layout inside the Stage-2 shared region (2 MiB, above 0x00045000):
 *   [0x00060000, 0x00062000)  ln_cap_audio_ring  UL (capture, EL2 -> EL1, 16 x 320 B)
 *   [0x00062000, 0x00064000)  ln_cap_audio_ring  DL (playback, EL1 -> EL2, 16 x 320 B)
 *   [0x00064000, 0x00065000)  ln_cap_audio_ctrl  Audio stream control block
 *   [0x00068000, 0x00069000)  ln_cap_camera_meta Camera ping-pong metadata block
 *   [0x00070000, 0x00091000)  cap_req_ring       EL1 -> EL2 SPSC JSON request ring (8 x 16 KiB)
 *   [0x000A0000, 0x000C1000)  cap_resp_ring      EL2 -> EL1 SPSC JSON response ring (8 x 16 KiB)
 *
 * Zero libc dependencies (freestanding C99). Cache-line-aligned head/tail indices use
 * ARM64 `dmb ish` acquire/release ordering.
 */
#ifndef LN_CAP_ABI_H
#define LN_CAP_ABI_H

#include <stddef.h>
#include <stdint.h>

/* Hypercall opcodes */
#define LN_HVC_CAP_CALL          0x0200u
#define LN_HVC_FB_FLIP           0x0201u

/* Canonical 64-bit capability mask bit assignments (matches LeanNativeShell.Silo) */
#define LN_SILO_CAP_BIT_AUTH           0u
#define LN_SILO_CAP_BIT_WEBAUTH        1u
#define LN_SILO_CAP_BIT_KEYCHAIN       2u
#define LN_SILO_CAP_BIT_KEY            3u
#define LN_SILO_CAP_BIT_HTTP_GET       4u
#define LN_SILO_CAP_BIT_HTTP_REQUEST   5u
#define LN_SILO_CAP_BIT_BLE            6u
#define LN_SILO_CAP_BIT_RANDOM         7u
#define LN_SILO_CAP_BIT_CLOCK          8u
#define LN_SILO_CAP_BIT_TIMEZONE       9u
#define LN_SILO_CAP_BIT_AUDIO          10u
#define LN_SILO_CAP_BIT_CAMERA         11u
#define LN_SILO_CAP_BIT_FB_FLIP        12u
#define LN_SILO_CAP_BIT_DEVICE         13u
#define LN_SILO_CAP_BIT_CONDITIONS     14u
#define LN_SILO_CAP_BIT_APPEARANCE     15u
#define LN_SILO_CAP_BIT_BUILD          16u
#define LN_SILO_CAP_BIT_CLIPBOARD      17u
#define LN_SILO_CAP_BIT_DOCUMENT       18u
#define LN_SILO_CAP_BIT_MAC            19u
#define LN_SILO_CAP_BIT_PICK           20u
#define LN_SILO_CAP_BIT_CALENDAR       21u
#define LN_SILO_CAP_BIT_DOCUMENTS      22u
#define LN_SILO_CAP_BIT_PATHS          23u
#define LN_SILO_CAP_BIT_EXCLUDE_BACKUP 24u
#define LN_SILO_CAP_BIT_APP_INVOKE     25u
#define LN_SILO_CAP_BIT_OPEN           26u
#define LN_SILO_CAP_BIT_BGTASK         27u
#define LN_SILO_CAP_BIT_CLOUDKIT       28u
#define LN_SILO_CAP_BIT_PUSH           29u

#define LN_SILO_CAP_MASK(bit)          (1ULL << (bit))

static inline int ln_silo_cap_bit_allowed(uint64_t cap_mask64, uint32_t bit) {
    if (bit >= 64u) return 0;
    return (int)((cap_mask64 >> bit) & 1ULL);
}

/* Stage-2 shared-memory offsets */
#define LN_CAP_AUDIO_UL_OFF      0x00060000u
#define LN_CAP_AUDIO_DL_OFF      0x00062000u
#define LN_CAP_AUDIO_CTRL_OFF    0x00064000u
#define LN_CAP_AUDIO_SLOTS       16u
#define LN_CAP_AUDIO_SLOT_BYTES  320u
#define LN_CAP_AUDIO_RING_MAGIC  0x41554431u /* "AUD1" */
#define LN_CAP_AUDIO_CTRL_MAGIC  0x4143544Cu /* "ACTL" */

#define LN_CAP_CAMERA_META_OFF   0x00068000u
#define LN_CAP_CAMERA_MAGIC      0x43414D31u /* "CAM1" */

#define LN_CAP_REQ_RING_OFF      0x00070000u
#define LN_CAP_RESP_RING_OFF     0x000A0000u
#define LN_CAP_JSON_RING_SLOTS   8u
#define LN_CAP_JSON_SLOT_BYTES   16384u
#define LN_CAP_JSON_SLOT_MAX     (LN_CAP_JSON_SLOT_BYTES - 64u)
#define LN_CAP_JSON_RING_MAGIC   0x4A534E31u /* "JSN1" */

/* Memory ordering & HVC primitives */
static inline void ln_cap_dmb_ish(void) {
#if defined(__aarch64__)
    __asm__ __volatile__("dmb ish" ::: "memory");
#else
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
#endif
}

static inline uint64_t ln_cap_hvc(uint64_t op, uint64_t a0, uint64_t a1) {
#if defined(__aarch64__)
    register uint64_t x0 __asm__("x0") = op;
    register uint64_t x1 __asm__("x1") = a0;
    register uint64_t x2 __asm__("x2") = a1;
    __asm__ __volatile__("hvc #0" : "+r"(x0) : "r"(x1), "r"(x2) : "memory");
    return x0;
#else
    (void)op;
    (void)a0;
    (void)a1;
    return 0;
#endif
}

static inline uint64_t ln_cap_hvc_call(uint64_t req_off, uint64_t flags) {
    return ln_cap_hvc(LN_HVC_CAP_CALL, req_off, flags);
}

static inline uint64_t ln_cap_hvc_fb_flip(uint64_t fb_off, uint64_t seq) {
    return ln_cap_hvc(LN_HVC_FB_FLIP, fb_off, seq);
}

/* SPSC JSON control ring (64B cache-line-aligned head & tail) */
struct ln_cap_json_slot {
    uint32_t len;
    uint32_t flags;
    uint64_t cap_id;
    uint8_t  rsvd[48];
    uint8_t  json[LN_CAP_JSON_SLOT_MAX];
};

struct ln_cap_json_ring {
    union {
        struct {
            volatile uint32_t head;
            uint8_t  pad0[60];
            volatile uint32_t tail;
            uint8_t  pad1[60];
            uint32_t magic;
            volatile uint32_t drops;
            uint8_t  pad2[56];
        };
        uint8_t hdr_block[4096];
    };
    struct ln_cap_json_slot slots[LN_CAP_JSON_RING_SLOTS];
};

static inline struct ln_cap_json_ring *ln_cap_get_req_ring(uintptr_t shared_base) {
    return (struct ln_cap_json_ring *)(shared_base + LN_CAP_REQ_RING_OFF);
}

static inline struct ln_cap_json_ring *ln_cap_get_resp_ring(uintptr_t shared_base) {
    return (struct ln_cap_json_ring *)(shared_base + LN_CAP_RESP_RING_OFF);
}

static inline int ln_cap_json_push(struct ln_cap_json_ring *r, uint64_t cap_id,
                                   const uint8_t *json, uint32_t len, uint32_t flags) {
    if (!r || !json || len == 0u || len > LN_CAP_JSON_SLOT_MAX) return -1;
    uint32_t h = r->head;
    ln_cap_dmb_ish();
    uint32_t t = r->tail;
    if ((uint32_t)(h - t) >= LN_CAP_JSON_RING_SLOTS) {
        r->drops++;
        return -1;
    }
    struct ln_cap_json_slot *s = &r->slots[h % LN_CAP_JSON_RING_SLOTS];
    s->cap_id = cap_id;
    s->len = len;
    s->flags = flags;
    for (uint32_t i = 0u; i < len; i++) s->json[i] = json[i];
    ln_cap_dmb_ish();
    r->head = h + 1u;
    ln_cap_dmb_ish();
    return 0;
}

static inline int ln_cap_json_pop(struct ln_cap_json_ring *r, uint64_t *out_cap_id,
                                  uint8_t *out_json, uint32_t cap, uint32_t *out_len,
                                  uint32_t *out_flags) {
    if (!r || !out_json || !out_len) return 0;
    uint32_t t = r->tail;
    ln_cap_dmb_ish();
    uint32_t h = r->head;
    if (h == t) return 0;
    struct ln_cap_json_slot *s = &r->slots[t % LN_CAP_JSON_RING_SLOTS];
    uint32_t len = s->len;
    if (len > LN_CAP_JSON_SLOT_MAX) len = LN_CAP_JSON_SLOT_MAX;
    if (len > cap) len = cap;
    for (uint32_t i = 0u; i < len; i++) out_json[i] = s->json[i];
    if (out_cap_id) *out_cap_id = s->cap_id;
    if (out_flags) *out_flags = s->flags;
    ln_cap_dmb_ish();
    r->tail = t + 1u;
    ln_cap_dmb_ish();
    *out_len = len;
    return 1;
}

/* Audio SPSC PCM ring (16 x 320 B UL/DL, 64B cache-line-aligned head/tail) */
struct ln_cap_audio_ring {
    volatile uint32_t head;
    uint8_t  pad0[60];
    volatile uint32_t tail;
    uint8_t  pad1[60];
    uint32_t magic;
    uint32_t slots;
    uint32_t slot_bytes;
    volatile uint32_t drops;
    uint8_t  pad2[48];
    uint8_t  slots_data[LN_CAP_AUDIO_SLOTS][LN_CAP_AUDIO_SLOT_BYTES];
};

struct ln_cap_audio_ctrl {
    uint32_t magic;
    volatile uint32_t state;
    uint32_t handle;
    uint32_t direction;
    uint32_t sample_rate;
    uint32_t channels;
    uint32_t frame_samples;
    volatile uint32_t route;
    volatile int32_t  gain_q8;
    volatile uint32_t ul_frames;
    volatile uint32_t dl_frames;
};

static inline struct ln_cap_audio_ring *ln_cap_get_audio_ul(uintptr_t shared_base) {
    return (struct ln_cap_audio_ring *)(shared_base + LN_CAP_AUDIO_UL_OFF);
}

static inline struct ln_cap_audio_ring *ln_cap_get_audio_dl(uintptr_t shared_base) {
    return (struct ln_cap_audio_ring *)(shared_base + LN_CAP_AUDIO_DL_OFF);
}

static inline struct ln_cap_audio_ctrl *ln_cap_get_audio_ctrl(uintptr_t shared_base) {
    return (struct ln_cap_audio_ctrl *)(shared_base + LN_CAP_AUDIO_CTRL_OFF);
}

/* Camera ping-pong metadata block (at 0x00068000) */
struct ln_cap_camera_meta {
    uint32_t magic;
    volatile uint32_t active;
    uint32_t handle;
    uint32_t sensor_id;
    uint32_t width;
    uint32_t height;
    uint32_t format;
    uint32_t stride;
    uint32_t bytes_per_frame;
    volatile uint32_t ready_idx;
    volatile uint32_t acquired_mask;
    volatile uint32_t wdma_write_idx;
    uint64_t buf0_off;
    uint64_t buf1_off;
    volatile uint64_t seq;
    volatile uint64_t ts_ms;
    uint64_t dma_base;
    uint64_t dma_size;
};

static inline struct ln_cap_camera_meta *ln_cap_get_camera_meta(uintptr_t shared_base) {
    return (struct ln_cap_camera_meta *)(shared_base + LN_CAP_CAMERA_META_OFF);
}

/* SILO_MANIFEST TLV binary descriptor (matches LeanNativeShell.Silo) */
#define SILO_MANIFEST_MAGIC0     0x313030304E4D4C53ULL /* LE "SLMN0001" */
#define SILO_MANIFEST_VERSION    1u
#define SILO_TLV_APP_ID          0x0001u
#define SILO_TLV_USES_FAMILY     0x0002u

struct silo_tlv_hdr {
    uint16_t type;
    uint16_t length;
};

struct silo_manifest_tlv {
    uint8_t  magic[8];     /* "SLMN0001" */
    uint32_t version;      /* 1 */
    uint32_t total_len;    /* sizeof(struct silo_manifest_tlv) + TLV bytes */
    uint64_t cap_mask64;   /* Canonical LN_SILO_CAP_* bitmask */
    uint32_t uses_flags;   /* Summary declared `uses` family flags */
    uint16_t app_id_len;   /* UTF-8 byte length of appId */
    uint16_t tlv_count;    /* Number of TLV records following this header */
};

#endif /* LN_CAP_ABI_H */
