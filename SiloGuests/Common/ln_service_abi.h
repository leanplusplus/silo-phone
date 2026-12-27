/* Freestanding Silo Stage-2 Phase 2 Inter-Guest & Hypervisor Service ABI
 *
 * Strictly additive over `ln_cap_abi.h` and `ln_unikernel_abi.h` inside the
 * 2 MiB Stage-2 shared region (`shared_region_base`, [0x000000, 0x200000)):
 *   [0x008000, 0x018000)  L2 Ethernet RX ring (32 x 2048 B, Driver/EL2 -> NetGuest)
 *   [0x018000, 0x028000)  L2 Ethernet TX ring (32 x 2048 B, NetGuest -> Driver/EL2)
 *   [0x060000, 0x062000)  Audio UL PCM SPSC ring ("AUD1", 16 x 320 B, EL2 -> VoiceGuest)
 *   [0x062000, 0x064000)  Audio DL PCM SPSC ring ("AUD1", 16 x 320 B, VoiceGuest -> EL2)
 *   [0x064000, 0x065000)  Audio stream control block ("ACTL")
 *   [0x070000, 0x091000)  cap_req_ring ("JSN1", 8 x 16 KiB, app -> EL2; mapped for the app only)
 *   [0x0A0000, 0x0C1000)  cap_resp_ring ("JSN1", 8 x 16 KiB, EL2 -> app; mapped for the app only)
 *   [0x120000, 0x141000)  net_cap_req_ring ("JSN1", NetGuest -> EL2)
 *   [0x150000, 0x171000)  net_cap_resp_ring ("JSN1", EL2 -> NetGuest)
 *
 * New Phase 2 Service Regions (4 KiB page-aligned, disjoint):
 *   [0x0D0000, 0x0E0000)  net_proxy_req_ring  ("NPRQ", 8 x 4096 B, App -> TlsProxyGuest)
 *   [0x0E0000, 0x0F0000)  net_proxy_resp_ring ("NPRS", 8 x 4096 B, TlsProxyGuest -> App)
 *   [0x0F0000, 0x100000)  net_sock_tx_ring    ("NSKT", 16 x 2048 B, VoiceGuest -> NetGuest)
 *   [0x100000, 0x110000)  net_sock_rx_ring    ("NSKR", 16 x 2048 B, NetGuest -> VoiceGuest)
 *   [0x110000, 0x112000)  vault_svc_shm       ("VSVC", HVC_VAULT_SIGN/UNSEAL staging)
 *   [0x112000, 0x113000)  net_guest_status    ("NSTS", NetGuest telemetry/IP block)
 *   [0x113000, 0x114000)  voice_guest_status  ("VSTS", VoiceGuest SIP/RTP telemetry block)
 *   [0x114000, 0x115000)  wifi_vault_req      ("VLTU", WifiDriverGuest PMK unseal request)
 *   [0x115000, 0x116000)  wifi_vault_resp     ("VLTR", WifiDriverGuest PMK unseal response)
 */
#ifndef LN_SERVICE_ABI_H
#define LN_SERVICE_ABI_H

#include <stddef.h>
#include <stdint.h>

/* Hypervisor Service HVC Opcodes (aligned with Phase 1-3 & leannative-cap-broker) */
#define LN_HVC_EXIT              4u
#define LN_HVC_YIELD             7u
#define LN_HVC_NET_KICK          8u
#define LN_HVC_TIME_MS           9u
#define LN_HVC_CONSOLE_WRITE     10u

#define LN_HVC_CAP_CALL          0x0200u
#define LN_HVC_FB_FLIP           0x0201u
#define LN_HVC_VAULT_SIGN        0x0202u
#define LN_HVC_VAULT_UNSEAL      0x0202u /* Sub-op LN_VAULT_OP_UNSEAL over 0x0202 */
#define LN_HVC_BLK_READ          0x0203u
#define LN_HVC_DOORBELL          0x0204u
#define LN_HVC_I2C_CAM           0x0205u
#define LN_HVC_IPC_NOTIFY        0x0206u

/* Manifest flags for Phase 1 W^X + NEON gating */
#define LN_MANIFEST_FLAG_W_X     (1u << 0)
#define LN_MANIFEST_FLAG_NEON    (1u << 1)

/* Vault service sub-operations over LN_HVC_VAULT_SIGN (0x0202) */
#define LN_VAULT_OP_SIGN         0u /* Sign 32-byte digest with origin-bound key */
#define LN_VAULT_OP_UNSEAL       1u /* Unseal origin-bound Bearer/CF-Access secret */
#define LN_VAULT_OP_ATTEST       2u /* Verify/attest key handle existence */

/* Stage-2 Service Ring Offsets */
#define LN_SVC_PROXY_REQ_OFF     0x000D0000u
#define LN_SVC_PROXY_RESP_OFF    0x000E0000u
#define LN_SVC_PROXY_SLOTS       8u
#define LN_SVC_PROXY_SLOT_BYTES  4096u
#define LN_SVC_PROXY_HDR_BYTES   4096u
#define LN_SVC_PROXY_MAX_PAYLOAD (LN_SVC_PROXY_SLOT_BYTES - 32u)
#define LN_SVC_PROXY_REQ_MAGIC   0x4E505251u /* "NPRQ" */
#define LN_SVC_PROXY_RESP_MAGIC  0x4E505253u /* "NPRS" */

#define LN_SVC_SOCK_TX_OFF       0x000F0000u
#define LN_SVC_SOCK_RX_OFF       0x00100000u
#define LN_SVC_SOCK_SLOTS        16u
#define LN_SVC_SOCK_SLOT_BYTES   2048u
#define LN_SVC_SOCK_HDR_BYTES    4096u
#define LN_SVC_SOCK_MAX_PAYLOAD  (LN_SVC_SOCK_SLOT_BYTES - 32u)
#define LN_SVC_SOCK_TX_MAGIC     0x4E534B54u /* "NSKT" */
#define LN_SVC_SOCK_RX_MAGIC     0x4E534B52u /* "NSKR" */

#define LN_SVC_VAULT_SHM_OFF     0x00110000u
#define LN_SVC_VAULT_SHM_SIZE    0x00002000u
#define LN_SVC_VAULT_MAGIC       0x56535643u /* "VSVC" */

#define LN_SVC_NET_STATUS_OFF    0x00112000u
#define LN_SVC_NET_STATUS_MAGIC  0x4E535453u /* "NSTS" */

#define LN_SVC_VOICE_STATUS_OFF  0x00113000u
#define LN_SVC_VOICE_STATUS_MAGIC 0x56535453u /* "VSTS" */

#define LN_SVC_VAULT_REQ_OFF     0x00114000u /* "VLTU" (disjoint 4 KiB page) */
#define LN_SVC_VAULT_RESP_OFF    0x00115000u /* "VLTR" (disjoint 4 KiB page) */

/* Socket protocol & transport flags */
#define LN_SOCK_PROTO_UDP        17u
#define LN_SOCK_PROTO_TCP        6u
#define LN_SOCK_PROTO_TLS        66u

/* HTTP proxy method codes */
#define LN_HTTP_METHOD_GET       1u
#define LN_HTTP_METHOD_POST      2u
#define LN_HTTP_METHOD_PUT       3u
#define LN_HTTP_METHOD_PATCH     4u
#define LN_HTTP_METHOD_DELETE    5u

/* IPC notify target IDs */
#define LN_IPC_TARGET_NET_TLS    1u
#define LN_IPC_TARGET_VOICE      2u
#define LN_IPC_TARGET_WIFI       3u
#define LN_IPC_TARGET_MODEM      4u
#define LN_IPC_TARGET_MEDIA      5u

/* SPSC HTTP Proxy Ring Slot (4096 B) */
struct ln_svc_proxy_slot {
    uint64_t req_id;
    uint32_t flags;       /* bit0: tls, bit1: inject_bearer, bit2: inject_cf_access, bit3: mtls_sign */
    uint16_t method_or_status;
    uint16_t app_id_len;
    uint16_t url_len;
    uint16_t hdrs_len;
    uint32_t body_len;
    uint32_t err_code;
    uint32_t rsvd;
    uint8_t  data[LN_SVC_PROXY_MAX_PAYLOAD];
};

struct ln_svc_proxy_ring {
    union {
        struct {
            volatile uint32_t head;
            uint8_t  pad0[60];
            volatile uint32_t tail;
            uint8_t  pad1[60];
            uint32_t magic;
            uint32_t slots;
            uint32_t slot_bytes;
            volatile uint32_t drops;
            uint8_t  pad2[48];
        };
        uint8_t hdr_block[LN_SVC_PROXY_HDR_BYTES];
    };
    struct ln_svc_proxy_slot entries[LN_SVC_PROXY_SLOTS];
};

/* SPSC UDP/TLS Socket Ring Slot (2048 B) */
struct ln_svc_sock_slot {
    uint64_t conn_id;
    uint32_t src_ip_be;
    uint32_t dst_ip_be;
    uint16_t src_port;
    uint16_t dst_port;
    uint16_t proto;       /* LN_SOCK_PROTO_UDP / TCP / TLS */
    uint16_t payload_len;
    uint32_t flags;
    uint32_t rsvd;
    uint8_t  payload[LN_SVC_SOCK_MAX_PAYLOAD];
};

struct ln_svc_sock_ring {
    union {
        struct {
            volatile uint32_t head;
            uint8_t  pad0[60];
            volatile uint32_t tail;
            uint8_t  pad1[60];
            uint32_t magic;
            uint32_t slots;
            uint32_t slot_bytes;
            volatile uint32_t drops;
            uint8_t  pad2[48];
        };
        uint8_t hdr_block[LN_SVC_SOCK_HDR_BYTES];
    };
    struct ln_svc_sock_slot entries[LN_SVC_SOCK_SLOTS];
};

/* Vault Sign / Unseal Staging Block at 0x00110000 */
struct ln_svc_vault_shm {
    uint32_t magic;       /* "VSVC" */
    uint32_t op;          /* LN_VAULT_OP_SIGN / LN_VAULT_OP_UNSEAL */
    uint32_t status;      /* 0=unhandled/err, 1=ok, >1=denied/err */
    uint32_t app_id_len;
    uint32_t origin_len;
    uint32_t key_id_len;
    uint32_t in_len;      /* 32 for digest32, or secret name len */
    uint32_t out_len;     /* 64 for signature, or unsealed secret len */
    uint8_t  app_id[64];
    uint8_t  origin[128];
    uint8_t  key_id[64];
    uint8_t  in_buf[64];
    uint8_t  out_buf[512];
};

/* NetGuest & VoiceGuest Status Telemetry Blocks */
struct ln_svc_net_status {
    uint32_t magic;
    uint32_t link_up;
    uint32_t ip_be;
    uint32_t gw_be;
    uint32_t mask_be;
    uint32_t dns_be;
    uint32_t dhcp_state;
    uint32_t tls_handshakes;
    uint32_t proxy_reqs;
    uint32_t proxy_denied;
    uint32_t vault_signs;
    uint32_t vault_unseals;
    uint32_t beeper_unread;
    uint32_t beeper_http_status;
    uint32_t sock_rx_fwd;
    uint32_t sock_tx_fwd;
};

struct ln_svc_voice_status {
    uint32_t magic;
    uint32_t reg_state;
    uint32_t call_state;
    uint32_t rtp_rx_pkts;
    uint32_t rtp_tx_pkts;
    uint32_t jitter_depth;
    uint32_t jitter_underruns;
    uint32_t jitter_dropped;
    uint32_t audio_ul_frames;
    uint32_t audio_dl_frames;
    uint32_t elapsed_sec;
    uint32_t rsvd;
};

/* Memory barrier & HVC helpers (freestanding C99) */
static inline void ln_svc_dmb_ish(void) {
#if defined(__aarch64__)
    __asm__ __volatile__("dmb ish" ::: "memory");
#else
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
#endif
}

static inline uint64_t ln_svc_hvc3(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) {
#if defined(__aarch64__)
    register uint64_t x0 __asm__("x0") = op;
    register uint64_t x1 __asm__("x1") = a0;
    register uint64_t x2 __asm__("x2") = a1;
    register uint64_t x3 __asm__("x3") = a2;
    __asm__ __volatile__("hvc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3) : "memory");
    return x0;
#else
    (void)op; (void)a0; (void)a1; (void)a2;
    return 0;
#endif
}

static inline uint64_t ln_svc_hvc_vault_sign(uint64_t shm_off, uint64_t digest_len) {
    return ln_svc_hvc3(LN_HVC_VAULT_SIGN, LN_VAULT_OP_SIGN, shm_off, digest_len);
}

static inline uint64_t ln_svc_hvc_vault_unseal(uint64_t shm_off, uint64_t origin_len) {
    return ln_svc_hvc3(LN_HVC_VAULT_UNSEAL, LN_VAULT_OP_UNSEAL, shm_off, origin_len);
}

static inline uint64_t ln_svc_hvc_ipc_notify(uint64_t target_guest, uint64_t reason) {
    return ln_svc_hvc3(LN_HVC_IPC_NOTIFY, target_guest, reason, 0ULL);
}

static inline uint64_t ln_svc_hvc_fb_flip(uint64_t back_idx, uint16_t dirty_y, uint16_t dirty_h) {
    return ln_svc_hvc3(LN_HVC_FB_FLIP, back_idx, ((uint64_t)dirty_y << 16) | (uint64_t)dirty_h, 0ULL);
}

#endif /* LN_SERVICE_ABI_H */
