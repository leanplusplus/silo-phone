/* Freestanding Silo Phase-3 EL1 Guest <-> EL2 Hypervisor ABI
 *
 * Strictly additive guest-side ABI for WifiDriverGuest, ModemDriverGuest, and
 * MediaGuest. Reuses Stage-2 shared-memory offsets from ln_cap_abi.h and
 * ln_unikernel_abi.h while adding Phase 1-3 HVC service numbers.
 */
#ifndef SILO_GUEST_ABI_H
#define SILO_GUEST_ABI_H

#include <stddef.h>
#include <stdint.h>

/* Core / Unikernel HVCs (SiloEl2/Stage2.lean) */
#define SILO_HVC_EXIT            4ULL
#define SILO_HVC_YIELD           7ULL
#define SILO_HVC_NET_KICK        8ULL
#define SILO_HVC_TIME_MS         9ULL
#define SILO_HVC_CONSOLE_WRITE   10ULL

/* Phase 1-3 Broker & Hardware Service HVCs */
#define SILO_HVC_CAP_CALL        0x0200ULL
#define SILO_HVC_FB_FLIP         0x0201ULL
#define SILO_HVC_VAULT_UNSEAL    0x0202ULL
#define SILO_HVC_BLK_READ        0x0203ULL
#define SILO_HVC_DOORBELL        0x0204ULL
#define SILO_HVC_I2C_CAM         0x0205ULL
#define SILO_HVC_IPC_NOTIFY      0x0206ULL

/* Stage-2 Shared Memory Offsets (within 2 MiB shared_base) */
#define SILO_SHM_CTRL_OFF        0x00000800ULL
#define SILO_SHM_CTRL_MAGIC      0x4C4E554B30303031ULL /* "LNUK0001" */
#define SILO_SHM_FLIP_META_OFF   432ULL                /* 0x1B0: "FLIP", dx|dy, dw|dh */
#define SILO_SHM_FLIP_MAGIC      0x00000000464C4950ULL /* "FLIP" */

#define SILO_SHM_L2_RX_OFF       0x00008000ULL
#define SILO_SHM_L2_TX_OFF       0x00018000ULL
#define SILO_L2_RING_SLOTS       32u
#define SILO_L2_MAX_FRAME        1536u

#define SILO_SHM_CAM_META_OFF    0x00068000ULL
#define SILO_CAM_META_MAGIC      0x43414D31u /* "CAM1" */

/* Phase 3 Vault Unseal Request/Response mailbox in shared_base (disjoint above VSTS 0x113000..0x114000) */
#define SILO_SHM_VAULT_REQ_OFF   0x00114000ULL
#define SILO_SHM_VAULT_RESP_OFF  0x00115000ULL
#define SILO_VAULT_REQ_MAGIC     0x564C5455u /* "VLTU" */
#define SILO_VAULT_RESP_MAGIC    0x564C5452u /* "VLTR" */
#define SILO_VAULT_OP_UNSEAL_PMK 1u
#define SILO_VAULT_OP_UNSEAL_KEY 2u

/* S2MPU-caged Device DMA Arenas */
#define SILO_WIFI_DMA_BASE       0x84000000ULL
#define SILO_WIFI_DMA_SIZE       0x00200000ULL
#define SILO_MODEM_DMA_BASE      0x84200000ULL
#define SILO_MODEM_DMA_SIZE      0x00200000ULL
#define SILO_MODEM_SHMEM_GB3     0xE8000000ULL
#define SILO_CAM_DMA_BASE        0x84600000ULL
#define SILO_CAM_DMA_SIZE        0x00800000ULL

/* PCIe Doorbell Device IDs for SILO_HVC_DOORBELL */
#define SILO_DB_DEV_MODEM_PCIE0  0ULL
#define SILO_DB_DEV_WIFI_PCIE1   1ULL

/* Camera HSI2C Allowlist Constants for SILO_HVC_I2C_CAM */
#define SILO_CAM_BUS_HSI2C2      2u /* Rear UW IMX858 (0x1A) */
#define SILO_CAM_BUS_HSI2C3      3u /* Front IMX858 (0x1A) */
#define SILO_CAM_BUS_HSI2C4      4u /* Rear Tele / VCM / EEPROM */
#define SILO_CAM_BUS_HSI2C5      5u /* Rear Wide S5KGNK (0x3D) / S5KGN8 (0x56) */

/* Split-trust OLED top boundary (SiloEl2/Oled.lean: trustedTopY = 152) */
#define SILO_OLED_TRUSTED_TOP_Y  152u

struct silo_vault_unseal_req {
    uint32_t magic;
    uint32_t op;
    uint32_t slot_id;
    uint32_t ssid_len;
    uint8_t  ssid[32];
    uint8_t  bssid[6];
    uint16_t flags;
};

struct silo_vault_unseal_resp {
    uint32_t magic;
    uint32_t status; /* 0 = ok */
    uint32_t key_len;
    uint32_t rsvd;
    uint8_t  key[64];
};

struct silo_l2_slot {
    uint16_t len;
    uint16_t flags;
    uint8_t  rsvd[60];
    uint8_t  frame[1984];
};

struct silo_l2_ring {
    union {
        struct {
            volatile uint32_t head;
            uint8_t  pad0[60];
            volatile uint32_t tail;
            uint8_t  pad1[60];
            uint32_t magic;
            uint32_t drops;
            uint8_t  pad2[1912];
        };
        uint8_t hdr_block[2048];
    };
    struct silo_l2_slot slots[SILO_L2_RING_SLOTS - 1u];
};

struct silo_cam_meta {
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

static inline void silo_dmb_ish(void) {
#if defined(__aarch64__)
    __asm__ __volatile__("dmb ish" ::: "memory");
#else
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
#endif
}

static inline void silo_dcache_civac(uintptr_t addr, size_t len) {
#if defined(__aarch64__)
    uintptr_t p = addr & ~(uintptr_t)63u;
    uintptr_t end = addr + len;
    while (p < end) {
        __asm__ __volatile__("dc civac, %0" :: "r"(p) : "memory");
        p += 64u;
    }
    __asm__ __volatile__("dsb sy" ::: "memory");
#else
    (void)addr;
    (void)len;
#endif
}

static inline void silo_memzero_explicit(volatile void * p, size_t len) {
    volatile uint8_t * b = (volatile uint8_t *)p;
    for (size_t i = 0u; i < len; i++) {
        b[i] = 0u;
    }
#if defined(__aarch64__)
    __asm__ __volatile__("dmb ish" ::: "memory");
#endif
}

static inline uint64_t silo_hvc4(uint64_t op, uint64_t a0, uint64_t a1, uint64_t a2) {
#if defined(__aarch64__)
    register uint64_t x0 __asm__("x0") = op;
    register uint64_t x1 __asm__("x1") = a0;
    register uint64_t x2 __asm__("x2") = a1;
    register uint64_t x3 __asm__("x3") = a2;
    __asm__ __volatile__("hvc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3) : "memory");
    return x0;
#else
    (void)op; (void)a0; (void)a1; (void)a2;
    return 0ULL;
#endif
}

static inline void silo_console_write(const char * s, size_t len) {
    size_t off = 0u;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk > 512u) chunk = 512u;
        (void)silo_hvc4(SILO_HVC_CONSOLE_WRITE, (uint64_t)(uintptr_t)(s + off), (uint64_t)chunk, 0ULL);
        off += chunk;
    }
}

static inline void silo_console_puts(const char * s) {
    size_t n = 0u;
    while (s[n] != '\0') n++;
    if (n > 0u) silo_console_write(s, n);
}

#endif /* SILO_GUEST_ABI_H */
