/* Freestanding x86_64 UEFI Loader, Dual-Boot Installer & HAL for Silo Netgate 6100 Unikernel
 *
 * Compiled with clang --target=x86_64-unknown-windows (Microsoft x64 ABI) so
 * efi_main, the Lean++ IR modules, and ln_unikernel_rt.c share one ABI with
 * zero thunking.
 *
 * Boot flow:
 *   1. Disable UEFI watchdog timer, print early UTF-16LE banner on ConOut.
 *   2. Discover ACPI MCFG (PCIe ECAM base/end_bus) and SPCR (COM1 / HSUART).
 *   3. Allocate 16 MiB heap + 16 MiB DMA arena + 2 MiB OTA staging buffer below 2 GiB.
 *   4. Inspect LoadedImage + DevicePaths to detect boot slot (USB / A / B) and
 *      locate the internal non-USB EFI System Partition (NVMe / SDHCI eMMC / SATA).
 *   5. One-shot non-destructive dual-boot install when booted from USB with
 *      \SILO_INSTALL.FLAG: writes \EFI\silo\slot_a.efi & slot_b.efi (1 MiB each),
 *      registers Boot0050/Boot0051, and prepends them to BootOrder while leaving
 *      pfSense (\EFI\freebsd\loader.efi and \EFI\BOOT\BOOTX64.EFI) untouched.
 *   6. Resolve disk-absolute contiguous FAT32 LBAs for slot_a.efi and slot_b.efi.
 *   7. Calibrate TSC via Stall(10000), save RuntimeServices, ExitBootServices.
 *   8. cli; init COM1 115200 8N1 if I/O UART (preserve MMIO HSUART baud from coreboot).
 *   9. ln_uk_heap_init -> initialize_silo_SiloX86_Core(1) -> silo_x86_lean_main.
 */
#include <stdint.h>
#include <stddef.h>
#include "lean/lean.h"

/* PE32+ freestanding stubs required by LLVM x86_64-unknown-windows codegen */
int _fltused = 0;
void __chkstk(void) {}

extern void * memcpy(void * dst, const void * src, size_t n);
extern void * memset(void * dst, int c, size_t n);
extern void * memmove(void * dst, const void * src, size_t n);

/* ============================================================================
 * Minimal Self-Contained UEFI 2.x Definitions (Microsoft x64 ABI)
 * ============================================================================ */

typedef uint64_t EFI_STATUS;
typedef uint64_t EFI_UINTN;
typedef uint64_t EFI_PHYSICAL_ADDRESS;
typedef void *   EFI_HANDLE;

#define EFI_SUCCESS             0ULL
#define EFI_ALLOCATE_MAX_ADDR   1u
#define EFI_LOADER_DATA         2u
#define EFI_BY_PROTOCOL         2u
#define EFI_VARIABLE_NV_BS_RT   0x00000007u

#define EFI_FILE_MODE_READ      0x0000000000000001ULL
#define EFI_FILE_MODE_WRITE     0x0000000000000002ULL
#define EFI_FILE_MODE_CREATE    0x8000000000000000ULL

#define SILO_BOOT_A_ID          0x0050u
#define SILO_BOOT_B_ID          0x0051u
#define SILO_SLOT_BYTES         1048576u /* 1 MiB = 2,048 512-byte sectors */

typedef struct {
    uint32_t Data1;
    uint16_t Data2;
    uint16_t Data3;
    uint8_t  Data4[8];
} EFI_GUID;

typedef struct {
    uint64_t Signature;
    uint32_t Revision;
    uint32_t HeaderSize;
    uint32_t CRC32;
    uint32_t Reserved;
} EFI_TABLE_HEADER;

typedef struct {
    uint8_t  Type;
    uint8_t  SubType;
    uint8_t  Length[2];
} EFI_DEVICE_PATH_PROTOCOL;

typedef struct EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL;
struct EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL {
    EFI_STATUS (*Reset)(EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL *This, uint8_t ExtendedVerification);
    EFI_STATUS (*OutputString)(EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL *This, const uint16_t *String);
};

typedef struct {
    uint32_t Type;
    uint32_t Pad;
    uint64_t PhysicalStart;
    uint64_t VirtualStart;
    uint64_t NumberOfPages;
    uint64_t Attribute;
} EFI_MEMORY_DESCRIPTOR;

typedef struct {
    EFI_GUID VendorGuid;
    void *   VendorTable;
} EFI_CONFIGURATION_TABLE;

typedef struct {
    EFI_TABLE_HEADER Hdr;
    /* Time Services (0..3) */
    void *GetTime;
    void *SetTime;
    void *GetWakeupTime;
    void *SetWakeupTime;
    /* Virtual Memory Services (4..5) */
    void *SetVirtualAddressMap;
    void *ConvertPointer;
    /* Variable Services (6..8) */
    EFI_STATUS (*GetVariable)(const uint16_t *VariableName, const EFI_GUID *VendorGuid,
                              uint32_t *Attributes, EFI_UINTN *DataSize, void *Data);
    void *GetNextVariableName;
    EFI_STATUS (*SetVariable)(const uint16_t *VariableName, const EFI_GUID *VendorGuid,
                              uint32_t Attributes, EFI_UINTN DataSize, const void *Data);
    /* Miscellaneous Services (9..10) */
    void *GetNextHighMonotonicCount;
    void (*ResetSystem)(uint32_t ResetType, EFI_STATUS ResetStatus, EFI_UINTN DataSize, void *ResetData);
} EFI_RUNTIME_SERVICES;

typedef struct {
    EFI_TABLE_HEADER Hdr;
    /* Task Priority Services (0..1) */
    void *RaiseTPL;
    void *RestoreTPL;
    /* Memory Services (2..6) */
    EFI_STATUS (*AllocatePages)(uint32_t Type, uint32_t MemoryType, EFI_UINTN Pages, EFI_PHYSICAL_ADDRESS *Memory);
    EFI_STATUS (*FreePages)(EFI_PHYSICAL_ADDRESS Memory, EFI_UINTN Pages);
    EFI_STATUS (*GetMemoryMap)(EFI_UINTN *MemoryMapSize, EFI_MEMORY_DESCRIPTOR *MemoryMap,
                               EFI_UINTN *MapKey, EFI_UINTN *DescriptorSize, uint32_t *DescriptorVersion);
    void *AllocatePool;
    void *FreePool;
    /* Event & Timer Services (7..12) */
    void *CreateEvent;
    void *SetTimer;
    void *WaitForEvent;
    void *SignalEvent;
    void *CloseEvent;
    void *CheckEvent;
    /* Protocol Handler Services (13..21) */
    void *InstallProtocolInterface;
    void *ReinstallProtocolInterface;
    void *UninstallProtocolInterface;
    EFI_STATUS (*HandleProtocol)(EFI_HANDLE Handle, const EFI_GUID *Protocol, void **Interface);
    void *Reserved;
    void *RegisterProtocolNotify;
    EFI_STATUS (*LocateHandle)(uint32_t SearchType, const EFI_GUID *Protocol, void *SearchKey,
                               EFI_UINTN *BufferSize, EFI_HANDLE *Buffer);
    void *LocateDevicePath;
    void *InstallConfigurationTable;
    /* Image Services (22..26) */
    void *LoadImage;
    void *StartImage;
    void *Exit;
    void *UnloadImage;
    EFI_STATUS (*ExitBootServices)(EFI_HANDLE ImageHandle, EFI_UINTN MapKey);
    /* Miscellaneous Services (27..29) */
    void *GetNextMonotonicCount;
    EFI_STATUS (*Stall)(EFI_UINTN Microseconds);
    EFI_STATUS (*SetWatchdogTimer)(EFI_UINTN Timeout, uint64_t WatchdogCode, EFI_UINTN DataSize, uint16_t *WatchdogData);
    EFI_STATUS (*ConnectController)(EFI_HANDLE ControllerHandle, EFI_HANDLE *DriverImageHandle,
                                    EFI_DEVICE_PATH_PROTOCOL *RemainingDevicePath, uint8_t Recursive);
} EFI_BOOT_SERVICES;

typedef struct {
    EFI_TABLE_HEADER Hdr;
    uint16_t *FirmwareVendor;
    uint32_t  FirmwareRevision;
    uint32_t  Pad0;
    EFI_HANDLE ConsoleInHandle;
    void *    ConIn;
    EFI_HANDLE ConsoleOutHandle;
    EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL *ConOut;
    EFI_HANDLE StandardErrorHandle;
    EFI_SIMPLE_TEXT_OUTPUT_PROTOCOL *StdErr;
    EFI_RUNTIME_SERVICES *RuntimeServices;
    EFI_BOOT_SERVICES *BootServices;
    EFI_UINTN NumberOfTableEntries;
    EFI_CONFIGURATION_TABLE *ConfigurationTable;
} EFI_SYSTEM_TABLE;

typedef struct {
    uint32_t Revision;
    uint32_t Pad0;
    EFI_HANDLE ParentHandle;
    EFI_SYSTEM_TABLE *SystemTable;
    EFI_HANDLE DeviceHandle;
    EFI_DEVICE_PATH_PROTOCOL *FilePath;
} EFI_LOADED_IMAGE_PROTOCOL;

typedef struct EFI_FILE_PROTOCOL EFI_FILE_PROTOCOL;
struct EFI_FILE_PROTOCOL {
    uint64_t Revision;
    EFI_STATUS (*Open)(EFI_FILE_PROTOCOL *This, EFI_FILE_PROTOCOL **NewHandle,
                       const uint16_t *FileName, uint64_t OpenMode, uint64_t Attributes);
    EFI_STATUS (*Close)(EFI_FILE_PROTOCOL *This);
    EFI_STATUS (*Delete)(EFI_FILE_PROTOCOL *This);
    EFI_STATUS (*Read)(EFI_FILE_PROTOCOL *This, EFI_UINTN *BufferSize, void *Buffer);
    EFI_STATUS (*Write)(EFI_FILE_PROTOCOL *This, EFI_UINTN *BufferSize, const void *Buffer);
    EFI_STATUS (*GetPosition)(EFI_FILE_PROTOCOL *This, uint64_t *Position);
    EFI_STATUS (*SetPosition)(EFI_FILE_PROTOCOL *This, uint64_t Position);
    EFI_STATUS (*GetInfo)(EFI_FILE_PROTOCOL *This, const EFI_GUID *InfoType, EFI_UINTN *BufferSize, void *Buffer);
    EFI_STATUS (*SetInfo)(EFI_FILE_PROTOCOL *This, const EFI_GUID *InfoType, EFI_UINTN BufferSize, void *Buffer);
    EFI_STATUS (*Flush)(EFI_FILE_PROTOCOL *This);
};

typedef struct EFI_SIMPLE_FILE_SYSTEM_PROTOCOL EFI_SIMPLE_FILE_SYSTEM_PROTOCOL;
struct EFI_SIMPLE_FILE_SYSTEM_PROTOCOL {
    uint64_t Revision;
    EFI_STATUS (*OpenVolume)(EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *This, EFI_FILE_PROTOCOL **Root);
};

typedef struct {
    uint32_t MediaId;
    uint8_t  RemovableMedia;
    uint8_t  MediaPresent;
    uint8_t  LogicalPartition;
    uint8_t  ReadOnly;
    uint8_t  WriteCaching;
    uint8_t  Pad0[3];
    uint32_t BlockSize;
    uint32_t IoAlign;
    uint32_t Pad1;
    uint64_t LastBlock;
} EFI_BLOCK_IO_MEDIA;

typedef struct EFI_BLOCK_IO_PROTOCOL EFI_BLOCK_IO_PROTOCOL;
struct EFI_BLOCK_IO_PROTOCOL {
    uint64_t Revision;
    EFI_BLOCK_IO_MEDIA *Media;
    EFI_STATUS (*Reset)(EFI_BLOCK_IO_PROTOCOL *This, uint8_t ExtendedVerification);
    EFI_STATUS (*ReadBlocks)(EFI_BLOCK_IO_PROTOCOL *This, uint32_t MediaId,
                             uint64_t LBA, EFI_UINTN BufferSize, void *Buffer);
};

static const EFI_GUID g_acpi20_guid = {
    0x8868e871u, 0xe4f1u, 0x11d3u, { 0xbcu, 0x22u, 0x00u, 0x80u, 0xc7u, 0x3cu, 0x88u, 0x81u }
};
static const EFI_GUID g_acpi10_guid = {
    0xeb9d2d30u, 0x2d88u, 0x11d3u, { 0x9au, 0x16u, 0x00u, 0x90u, 0x27u, 0x3fu, 0xc1u, 0x4du }
};
static const EFI_GUID g_global_var_guid = {
    0x8be4df61u, 0x93cau, 0x11d2u, { 0xaau, 0x0du, 0x00u, 0xe0u, 0x98u, 0x03u, 0x2bu, 0x8cu }
};
static const EFI_GUID g_loaded_image_guid = {
    0x5b1b31a1u, 0x9562u, 0x11d2u, { 0x8eu, 0x3fu, 0x00u, 0xa0u, 0xc9u, 0x69u, 0x72u, 0x3bu }
};
static const EFI_GUID g_sfs_guid = {
    0x964e5b22u, 0x6459u, 0x11d2u, { 0x8eu, 0x39u, 0x00u, 0xa0u, 0xc9u, 0x69u, 0x72u, 0x3bu }
};
static const EFI_GUID g_block_io_guid = {
    0x964e5b21u, 0x6459u, 0x11d2u, { 0x8eu, 0x39u, 0x00u, 0xa0u, 0xc9u, 0x69u, 0x72u, 0x3bu }
};
static const EFI_GUID g_device_path_guid = {
    0x09576e91u, 0x6d3fu, 0x11d2u, { 0x8eu, 0x39u, 0x00u, 0xa0u, 0xc9u, 0x69u, 0x72u, 0x3bu }
};
static const EFI_GUID g_pci_io_guid = {
    0x4cf5b200u, 0x68b8u, 0x4ca5u, { 0x9eu, 0xecu, 0xb2u, 0x3eu, 0x3fu, 0x50u, 0x02u, 0x9au }
};
static const EFI_GUID g_silo_var_guid = {
    0x5110a610u, 0x6100u, 0x4b4eu, { 0x9eu, 0x76u, 0x61u, 0x74u, 0x65u, 0x36u, 0x31u, 0x30u }
};

/* ============================================================================
 * Boot Metadata Shared Between Loader and Pure-Lean 4 HAL
 * ============================================================================ */

typedef struct {
    uint64_t heap_base;
    uint64_t heap_size;
    uint64_t dma_base;
    uint64_t dma_size;
    uint64_t ota_buf_pa;
    uint64_t ota_buf_size;
    uint64_t ecam_base;
    uint64_t ecam_end_bus;
    uint64_t serial_addr;
    uint64_t serial_is_mmio;
    uint64_t serial_reg_shift;
    uint64_t tsc_khz;
    uint64_t boot_tsc;
    uint64_t boot_slot;        /* 0=USB, 1=A, 2=B */
    uint64_t install_status;   /* 0=not_requested, 1=installed_ok, >=2=error_code */
    uint64_t esp_kind;         /* 0=none, 1=nvme, 2=sdhci, 3=sata */
    uint64_t nvme_nsid;
    uint64_t esp_start_lba;
    uint64_t esp_sectors;
    uint64_t slot_a_lba;
    uint64_t slot_b_lba;
    uint64_t slot_bytes;
    uint64_t boot_order_0;
    uint64_t boot_order_1;
    uint64_t pfsense_boot_id;
    uint64_t esp_pci_bus;
    uint64_t esp_pci_dev;
    uint64_t esp_pci_func;
    /* Asymmetric 4-Core SMP + Ring-3 CR3/PCID arena (appended) */
    uint64_t lapic_base;
    uint64_t cpu_count;
    uint64_t ap_lapic_ids[4];
    uint64_t smp_trampoline_pa;
    uint64_t r3_arena_pa;
    uint64_t r3_arena_size;
} silo_x86_boot_info_t;

static silo_x86_boot_info_t g_boot_info;
static EFI_RUNTIME_SERVICES * g_rt_services = NULL;
static uint8_t g_mmap_buf[65536] __attribute__((aligned(16)));
static uint8_t g_sec_buf[4096] __attribute__((aligned(16)));
static uint8_t g_fat_buf[4096] __attribute__((aligned(16)));
static uint8_t g_load_opt_buf[512] __attribute__((aligned(8)));
static uint16_t g_boot_order_buf[64];
static uint8_t g_hd_dp_node[42];
static int g_has_hd_dp_node = 0;

/* Extern Lean runtime & SiloX86 entrypoints */
extern void ln_uk_heap_init(uintptr_t start, uintptr_t end);
extern size_t ln_uk_heap_live_bytes(void);
extern size_t ln_uk_heap_peak_bytes(void);
extern lean_object * initialize_silo_SiloX86_Core(uint8_t builtin);
extern lean_object * silo_x86_lean_main(uint64_t boot_info_pa);

/* ============================================================================
 * Inline x86_64 Primitives
 * ============================================================================ */

static inline uint8_t io_in8(uint16_t port) {
    uint8_t val;
    __asm__ __volatile__("inb %1, %0" : "=a"(val) : "Nd"(port));
    return val;
}
static inline uint16_t io_in16(uint16_t port) {
    uint16_t val;
    __asm__ __volatile__("inw %1, %0" : "=a"(val) : "Nd"(port));
    return val;
}
static inline uint32_t io_in32(uint16_t port) {
    uint32_t val;
    __asm__ __volatile__("inl %1, %0" : "=a"(val) : "Nd"(port));
    return val;
}
static inline void io_out8(uint16_t port, uint8_t val) {
    __asm__ __volatile__("outb %0, %1" : : "a"(val), "Nd"(port));
}
static inline void io_out16(uint16_t port, uint16_t val) {
    __asm__ __volatile__("outw %0, %1" : : "a"(val), "Nd"(port));
}
static inline void io_out32(uint16_t port, uint32_t val) {
    __asm__ __volatile__("outl %0, %1" : : "a"(val), "Nd"(port));
}
static inline uint64_t cpu_rdtsc(void) {
    uint32_t lo, hi;
    __asm__ __volatile__("rdtsc" : "=a"(lo), "=d"(hi));
    return ((uint64_t)hi << 32) | (uint64_t)lo;
}
static inline void cpu_pause(void) {
    __asm__ __volatile__("pause" ::: "memory");
}
static inline void cpu_cli(void) {
    __asm__ __volatile__("cli" ::: "memory");
}
static inline void cpu_hlt(void) {
    __asm__ __volatile__("hlt" ::: "memory");
}

/* ============================================================================
 * 16550 Serial UART (I/O COM1 or MMIO Denverton HSUART)
 * ============================================================================ */

static inline uint8_t uart_rd(uint32_t reg) {
    if (g_boot_info.serial_is_mmio != 0ULL) {
        uintptr_t addr = (uintptr_t)(g_boot_info.serial_addr + ((uint64_t)reg << g_boot_info.serial_reg_shift));
        if (g_boot_info.serial_reg_shift >= 2ULL) {
            return (uint8_t)(*(volatile uint32_t *)addr);
        }
        return *(volatile uint8_t *)addr;
    }
    return io_in8((uint16_t)(g_boot_info.serial_addr + reg));
}

static inline void uart_wr(uint32_t reg, uint8_t val) {
    if (g_boot_info.serial_is_mmio != 0ULL) {
        uintptr_t addr = (uintptr_t)(g_boot_info.serial_addr + ((uint64_t)reg << g_boot_info.serial_reg_shift));
        if (g_boot_info.serial_reg_shift >= 2ULL) {
            *(volatile uint32_t *)addr = (uint32_t)val;
        } else {
            *(volatile uint8_t *)addr = val;
        }
        return;
    }
    io_out8((uint16_t)(g_boot_info.serial_addr + reg), val);
}

static void serial_init_if_io(void) {
    if (g_boot_info.serial_is_mmio != 0ULL) {
        return;
    }
    uart_wr(1u, 0x00u);
    uart_wr(3u, 0x80u);
    uart_wr(0u, 0x01u); /* 115200 baud */
    uart_wr(1u, 0x00u);
    uart_wr(3u, 0x03u); /* 8N1 */
    uart_wr(2u, 0xC7u);
    uart_wr(4u, 0x0Bu);
}

static void serial_putc_raw(char c) {
    for (uint32_t i = 0u; i < 100000u; i++) {
        if ((uart_rd(5u) & 0x20u) != 0u) break;
        cpu_pause();
    }
    uart_wr(0u, (uint8_t)c);
}

static void serial_puts_cstr(const char *s) {
    while (*s != '\0') {
        if (*s == '\n') serial_putc_raw('\r');
        serial_putc_raw(*s++);
    }
}

static void uefi_puts(EFI_SYSTEM_TABLE *st, const char *s) {
    if (st == NULL || st->ConOut == NULL || st->ConOut->OutputString == NULL) return;
    uint16_t buf[128];
    size_t n = 0u;
    while (*s != '\0') {
        if (*s == '\n' && n + 2u < 127u) {
            buf[n++] = (uint16_t)'\r';
        }
        buf[n++] = (uint16_t)(uint8_t)*s++;
        if (n >= 125u) {
            buf[n] = 0u;
            st->ConOut->OutputString(st->ConOut, buf);
            n = 0u;
        }
    }
    if (n > 0u) {
        buf[n] = 0u;
        st->ConOut->OutputString(st->ConOut, buf);
    }
}

/* ============================================================================
 * Little-Endian & GUID Helpers
 * ============================================================================ */

static int guid_eq(const EFI_GUID *a, const EFI_GUID *b) {
    if (a->Data1 != b->Data1 || a->Data2 != b->Data2 || a->Data3 != b->Data3) return 0;
    for (int i = 0; i < 8; i++) {
        if (a->Data4[i] != b->Data4[i]) return 0;
    }
    return 1;
}

static int sig_eq(const uint8_t *p, const char *s, size_t n) {
    for (size_t i = 0u; i < n; i++) {
        if (p[i] != (uint8_t)s[i]) return 0;
    }
    return 1;
}

static uint16_t rd16_unaligned(const uint8_t *p) {
    return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

static uint32_t rd32_unaligned(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t rd64_unaligned(const uint8_t *p) {
    return (uint64_t)rd32_unaligned(p) | ((uint64_t)rd32_unaligned(p + 4u) << 32);
}

static uint16_t u16_lower(uint16_t c) {
    if (c >= (uint16_t)'A' && c <= (uint16_t)'Z') return (uint16_t)(c + 32u);
    return c;
}

static int u16_contains_ascii_ci(const uint16_t *hay, size_t hay_len, const char *needle) {
    size_t nlen = 0u;
    while (needle[nlen] != '\0') nlen++;
    if (nlen == 0u) return 1;
    if (nlen > hay_len) return 0;
    for (size_t i = 0u; i + nlen <= hay_len; i++) {
        int ok = 1;
        for (size_t j = 0u; j < nlen; j++) {
            if (u16_lower(hay[i + j]) != u16_lower((uint16_t)(uint8_t)needle[j])) {
                ok = 0;
                break;
            }
        }
        if (ok) return 1;
    }
    return 0;
}

static uint16_t dp_node_len(const EFI_DEVICE_PATH_PROTOCOL *dp) {
    return (uint16_t)dp->Length[0] | ((uint16_t)dp->Length[1] << 8);
}

/* ============================================================================
 * Minimal ACPI RSDP -> XSDT/RSDT -> MCFG & SPCR Parser
 * ============================================================================ */

static void parse_acpi_table(const uint8_t *tbl) {
    if (tbl == NULL) return;
    uint32_t len = rd32_unaligned(tbl + 4u);
    if (sig_eq(tbl, "MCFG", 4u) && len >= 60u) {
        uint64_t base = rd64_unaligned(tbl + 44u);
        uint8_t end_bus = tbl[55u];
        if (base != 0ULL) {
            g_boot_info.ecam_base = base;
            g_boot_info.ecam_end_bus = (uint64_t)end_bus;
        }
    } else if (sig_eq(tbl, "SPCR", 4u) && len >= 52u) {
        uint8_t addr_space = tbl[40u];
        uint8_t access_sz  = tbl[43u];
        uint64_t addr      = rd64_unaligned(tbl + 44u);
        if (addr != 0ULL) {
            g_boot_info.serial_is_mmio = (addr_space == 0u) ? 1ULL : 0ULL;
            g_boot_info.serial_addr = addr;
            g_boot_info.serial_reg_shift = (access_sz == 3u) ? 2ULL : 0ULL;
        }
    } else if (sig_eq(tbl, "APIC", 4u) && len >= 44u) {
        uint32_t lapic = rd32_unaligned(tbl + 36u);
        if (lapic != 0u) {
            g_boot_info.lapic_base = (uint64_t)lapic;
        }
        uint32_t off = 44u;
        while (off + 2u <= len) {
            uint8_t etype = tbl[off];
            uint8_t elen  = tbl[off + 1u];
            if (elen < 2u || off + (uint32_t)elen > len) break;
            if (etype == 0u && elen >= 8u) {
                uint32_t apic_id = (uint32_t)tbl[off + 3u];
                uint32_t flags   = rd32_unaligned(tbl + off + 4u);
                if (((flags & 1u) != 0u || (flags & 2u) != 0u) && g_boot_info.cpu_count < 4ULL) {
                    int dup = 0;
                    for (uint64_t k = 0ULL; k < g_boot_info.cpu_count; k++) {
                        if (g_boot_info.ap_lapic_ids[k] == (uint64_t)apic_id) { dup = 1; break; }
                    }
                    if (!dup) {
                        g_boot_info.ap_lapic_ids[g_boot_info.cpu_count++] = (uint64_t)apic_id;
                    }
                }
            } else if (etype == 9u && elen >= 16u) {
                uint32_t apic_id = rd32_unaligned(tbl + off + 4u);
                uint32_t flags   = rd32_unaligned(tbl + off + 8u);
                if (((flags & 1u) != 0u || (flags & 2u) != 0u) && g_boot_info.cpu_count < 4ULL) {
                    int dup = 0;
                    for (uint64_t k = 0ULL; k < g_boot_info.cpu_count; k++) {
                        if (g_boot_info.ap_lapic_ids[k] == (uint64_t)apic_id) { dup = 1; break; }
                    }
                    if (!dup) {
                        g_boot_info.ap_lapic_ids[g_boot_info.cpu_count++] = (uint64_t)apic_id;
                    }
                }
            }
            off += (uint32_t)elen;
        }
    }
}

static void discover_acpi(EFI_SYSTEM_TABLE *st) {
    g_boot_info.ecam_base = 0ULL;
    g_boot_info.ecam_end_bus = 0ULL;
    g_boot_info.serial_is_mmio = 0ULL;
    g_boot_info.serial_addr = 0x3F8ULL;
    g_boot_info.serial_reg_shift = 0ULL;
    g_boot_info.lapic_base = 0xFEE00000ULL;
    g_boot_info.cpu_count = 0ULL;

    const uint8_t *rsdp = NULL;
    for (EFI_UINTN i = 0u; i < st->NumberOfTableEntries; i++) {
        if (guid_eq(&st->ConfigurationTable[i].VendorGuid, &g_acpi20_guid)) {
            rsdp = (const uint8_t *)st->ConfigurationTable[i].VendorTable;
            break;
        }
    }
    if (rsdp == NULL) {
        for (EFI_UINTN i = 0u; i < st->NumberOfTableEntries; i++) {
            if (guid_eq(&st->ConfigurationTable[i].VendorGuid, &g_acpi10_guid)) {
                rsdp = (const uint8_t *)st->ConfigurationTable[i].VendorTable;
                break;
            }
        }
    }
    if (rsdp == NULL || !sig_eq(rsdp, "RSD PTR ", 8u)) return;

    uint8_t rev = rsdp[15u];
    uint64_t xsdt_pa = (rev >= 2u) ? rd64_unaligned(rsdp + 24u) : 0ULL;
    if (xsdt_pa != 0ULL) {
        const uint8_t *xsdt = (const uint8_t *)(uintptr_t)xsdt_pa;
        if (sig_eq(xsdt, "XSDT", 4u)) {
            uint32_t len = rd32_unaligned(xsdt + 4u);
            if (len >= 36u) {
                uint32_t count = (len - 36u) / 8u;
                for (uint32_t i = 0u; i < count; i++) {
                    uint64_t entry = rd64_unaligned(xsdt + 36u + (uint32_t)(i * 8u));
                    if (entry != 0ULL) parse_acpi_table((const uint8_t *)(uintptr_t)entry);
                }
            }
            return;
        }
    }

    uint32_t rsdt_pa = rd32_unaligned(rsdp + 16u);
    if (rsdt_pa != 0u) {
        const uint8_t *rsdt = (const uint8_t *)(uintptr_t)rsdt_pa;
        if (sig_eq(rsdt, "RSDT", 4u)) {
            uint32_t len = rd32_unaligned(rsdt + 4u);
            if (len >= 36u) {
                uint32_t count = (len - 36u) / 4u;
                for (uint32_t i = 0u; i < count; i++) {
                    uint32_t entry = rd32_unaligned(rsdt + 36u + (uint32_t)(i * 4u));
                    if (entry != 0u) parse_acpi_table((const uint8_t *)(uintptr_t)entry);
                }
            }
        }
    }
}

/* ============================================================================
 * UEFI Device Path Inspection, BootOrder & Dual-Boot Installer
 * ============================================================================ */

static int dp_is_usb(const EFI_DEVICE_PATH_PROTOCOL *dp) {
    if (dp == NULL) return 0;
    const uint8_t *cur = (const uint8_t *)dp;
    for (int step = 0; step < 64; step++) {
        const EFI_DEVICE_PATH_PROTOCOL *node = (const EFI_DEVICE_PATH_PROTOCOL *)cur;
        uint16_t len = dp_node_len(node);
        if (node->Type == 0x7Fu || len < 4u) break;
        if (node->Type == 3u && (node->SubType == 5u || node->SubType == 15u)) {
            return 1;
        }
        cur += len;
    }
    return 0;
}

static uint64_t dp_detect_slot(const EFI_DEVICE_PATH_PROTOCOL *dp) {
    if (dp == NULL) return 0ULL;
    const uint8_t *cur = (const uint8_t *)dp;
    for (int step = 0; step < 64; step++) {
        const EFI_DEVICE_PATH_PROTOCOL *node = (const EFI_DEVICE_PATH_PROTOCOL *)cur;
        uint16_t len = dp_node_len(node);
        if (node->Type == 0x7Fu || len < 4u) break;
        if (node->Type == 4u && node->SubType == 4u && len > 4u) {
            const uint16_t *wstr = (const uint16_t *)(cur + 4u);
            size_t wlen = (size_t)(len - 4u) / 2u;
            if (u16_contains_ascii_ci(wstr, wlen, "slot_a")) return 1ULL;
            if (u16_contains_ascii_ci(wstr, wlen, "slot_b")) return 2ULL;
        }
        cur += len;
    }
    return 0ULL;
}

static int dp_parse_esp_info(const EFI_DEVICE_PATH_PROTOCOL *dp, int copy_hd_node) {
    if (dp == NULL) return 0;
    int has_hd = 0;
    uint64_t kind = 0ULL;
    uint64_t nsid = 1ULL;
    uint64_t p_bus = 0ULL, p_dev = 0ULL, p_func = 0ULL;
    const uint8_t *cur = (const uint8_t *)dp;
    for (int step = 0; step < 64; step++) {
        const EFI_DEVICE_PATH_PROTOCOL *node = (const EFI_DEVICE_PATH_PROTOCOL *)cur;
        uint16_t len = dp_node_len(node);
        if (node->Type == 0x7Fu || len < 4u) break;
        if (node->Type == 1u && node->SubType == 1u && len >= 6u) {
            p_func = (uint64_t)cur[4u];
            p_dev  = (uint64_t)cur[5u];
        } else if (node->Type == 2u && node->SubType == 1u && len >= 16u) {
            /* ACPI HID node unused; bus comes from root */
            (void)p_bus;
        } else if (node->Type == 3u && node->SubType == 23u && len >= 8u) {
            kind = 1ULL; /* NVMe */
            nsid = (uint64_t)rd32_unaligned(cur + 4u);
        } else if (node->Type == 3u && (node->SubType == 29u || node->SubType == 26u)) {
            kind = 2ULL; /* eMMC / SD (SDHCI) */
        } else if (node->Type == 3u && node->SubType == 18u) {
            kind = 3ULL; /* SATA */
        } else if (node->Type == 4u && node->SubType == 1u && len >= 42u) {
            has_hd = 1;
            if (copy_hd_node) {
                memcpy(g_hd_dp_node, cur, 42u);
                g_has_hd_dp_node = 1;
                g_boot_info.esp_start_lba = rd64_unaligned(cur + 8u);
                g_boot_info.esp_sectors   = rd64_unaligned(cur + 16u);
            }
        }
        cur += len;
    }
    if (copy_hd_node && has_hd) {
        g_boot_info.esp_kind = kind;
        g_boot_info.nvme_nsid = (nsid == 0ULL) ? 1ULL : nsid;
        g_boot_info.esp_pci_bus = p_bus;
        g_boot_info.esp_pci_dev = p_dev;
        g_boot_info.esp_pci_func = p_func;
    }
    return has_hd;
}

static int file_exists_on_fs(EFI_BOOT_SERVICES *bs, EFI_HANDLE h, const uint16_t *path) {
    EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *sfs = NULL;
    if (bs->HandleProtocol(h, &g_sfs_guid, (void **)&sfs) != EFI_SUCCESS || sfs == NULL) return 0;
    EFI_FILE_PROTOCOL *root = NULL;
    if (sfs->OpenVolume(sfs, &root) != EFI_SUCCESS || root == NULL) return 0;
    EFI_FILE_PROTOCOL *f = NULL;
    EFI_STATUS st = root->Open(root, &f, path, EFI_FILE_MODE_READ, 0ULL);
    if (st == EFI_SUCCESS && f != NULL) {
        f->Close(f);
        root->Close(root);
        return 1;
    }
    root->Close(root);
    return 0;
}

static void boot_id_to_name(uint16_t id, uint16_t out[9]) {
    static const char hx[] = "0123456789ABCDEF";
    out[0] = (uint16_t)'B';
    out[1] = (uint16_t)'o';
    out[2] = (uint16_t)'o';
    out[3] = (uint16_t)'t';
    out[4] = (uint16_t)hx[(id >> 12) & 0xFu];
    out[5] = (uint16_t)hx[(id >> 8) & 0xFu];
    out[6] = (uint16_t)hx[(id >> 4) & 0xFu];
    out[7] = (uint16_t)hx[id & 0xFu];
    out[8] = 0u;
}

static EFI_STATUS set_boot_option_var(EFI_RUNTIME_SERVICES *rt, uint16_t boot_id,
                                      const char *desc_ascii, const char *path_ascii) {
    if (rt == NULL || !g_has_hd_dp_node) return 1ULL;
    size_t desc_len = 0u;
    while (desc_ascii[desc_len] != '\0') desc_len++;
    size_t path_len = 0u;
    while (path_ascii[path_len] != '\0') path_len++;

    uint16_t fp_node_len = (uint16_t)(4u + (path_len + 1u) * 2u);
    uint16_t fp_list_len = (uint16_t)(42u + fp_node_len + 4u);
    size_t total = 6u + (desc_len + 1u) * 2u + fp_list_len;
    if (total > sizeof(g_load_opt_buf)) return 1ULL;

    memset(g_load_opt_buf, 0, total);
    /* Attributes = LOAD_OPTION_ACTIVE (1) */
    g_load_opt_buf[0] = 1u;
    /* FilePathListLength */
    g_load_opt_buf[4] = (uint8_t)(fp_list_len & 0xFFu);
    g_load_opt_buf[5] = (uint8_t)((fp_list_len >> 8) & 0xFFu);

    size_t off = 6u;
    for (size_t i = 0u; i < desc_len; i++) {
        g_load_opt_buf[off++] = (uint8_t)desc_ascii[i];
        g_load_opt_buf[off++] = 0u;
    }
    g_load_opt_buf[off++] = 0u;
    g_load_opt_buf[off++] = 0u;

    /* 42-byte HardDrive Media Device Path node */
    memcpy(g_load_opt_buf + off, g_hd_dp_node, 42u);
    off += 42u;

    /* File Path Media Device Path node (Type=4, SubType=4) */
    g_load_opt_buf[off++] = 4u;
    g_load_opt_buf[off++] = 4u;
    g_load_opt_buf[off++] = (uint8_t)(fp_node_len & 0xFFu);
    g_load_opt_buf[off++] = (uint8_t)((fp_node_len >> 8) & 0xFFu);
    for (size_t i = 0u; i < path_len; i++) {
        g_load_opt_buf[off++] = (uint8_t)path_ascii[i];
        g_load_opt_buf[off++] = 0u;
    }
    g_load_opt_buf[off++] = 0u;
    g_load_opt_buf[off++] = 0u;

    /* End of Hardware Device Path node (0x7F, 0xFF, 0x04, 0x00) */
    g_load_opt_buf[off++] = 0x7Fu;
    g_load_opt_buf[off++] = 0xFFu;
    g_load_opt_buf[off++] = 4u;
    g_load_opt_buf[off++] = 0u;

    uint16_t var_name[9];
    boot_id_to_name(boot_id, var_name);
    return rt->SetVariable(var_name, &g_global_var_guid, EFI_VARIABLE_NV_BS_RT, total, g_load_opt_buf);
}

static uint64_t update_boot_order_rt(EFI_RUNTIME_SERVICES *rt, uint16_t primary_id, uint16_t secondary_id) {
    if (rt == NULL) return 1ULL;
    static const uint16_t name[] = {'B','o','o','t','O','r','d','e','r',0};
    uint16_t existing[64];
    EFI_UINTN sz = sizeof(existing);
    uint32_t attr = 0u;
    EFI_STATUS gs = rt->GetVariable(name, &g_global_var_guid, &attr, &sz, existing);
    size_t old_cnt = (gs == EFI_SUCCESS) ? (sz / 2u) : 0u;
    if (old_cnt > 60u) old_cnt = 60u;

    size_t n = 0u;
    g_boot_order_buf[n++] = primary_id;
    if (secondary_id != primary_id) {
        g_boot_order_buf[n++] = secondary_id;
    }
    for (size_t i = 0u; i < old_cnt && n < 64u; i++) {
        uint16_t e = existing[i];
        if (e != primary_id && e != secondary_id) {
            g_boot_order_buf[n++] = e;
        }
    }
    return (uint64_t)rt->SetVariable(name, &g_global_var_guid, EFI_VARIABLE_NV_BS_RT, n * 2u, g_boot_order_buf);
}

static void read_boot_order_info(EFI_RUNTIME_SERVICES *rt) {
    g_boot_info.boot_order_0 = 0xFFFFULL;
    g_boot_info.boot_order_1 = 0xFFFFULL;
    g_boot_info.pfsense_boot_id = 0xFFFFULL;
    if (rt == NULL) return;
    static const uint16_t name[] = {'B','o','o','t','O','r','d','e','r',0};
    uint16_t existing[64];
    EFI_UINTN sz = sizeof(existing);
    uint32_t attr = 0u;
    if (rt->GetVariable(name, &g_global_var_guid, &attr, &sz, existing) != EFI_SUCCESS) return;
    size_t cnt = sz / 2u;
    if (cnt >= 1u) g_boot_info.boot_order_0 = (uint64_t)existing[0];
    if (cnt >= 2u) g_boot_info.boot_order_1 = (uint64_t)existing[1];
    for (size_t i = 0u; i < cnt; i++) {
        if (existing[i] != SILO_BOOT_A_ID && existing[i] != SILO_BOOT_B_ID) {
            g_boot_info.pfsense_boot_id = (uint64_t)existing[i];
            break;
        }
    }
}

static uint64_t write_slot_file(EFI_FILE_PROTOCOL *dir, const uint16_t *name,
                                const uint8_t *buf, size_t len) {
    EFI_FILE_PROTOCOL *old = NULL;
    if (dir->Open(dir, &old, name, EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE, 0ULL) == EFI_SUCCESS && old != NULL) {
        old->Delete(old);
    }
    EFI_FILE_PROTOCOL *f = NULL;
    EFI_STATUS st = dir->Open(dir, &f, name, EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE | EFI_FILE_MODE_CREATE, 0ULL);
    if (st != EFI_SUCCESS || f == NULL) return 1ULL;
    EFI_UINTN to_write = (EFI_UINTN)len;
    st = f->Write(f, &to_write, buf);
    f->Flush(f);
    f->Close(f);
    if (st != EFI_SUCCESS || to_write != (EFI_UINTN)len) return 2ULL;
    return 0ULL;
}

static uint64_t do_dual_boot_install(EFI_SYSTEM_TABLE *st, EFI_HANDLE usb_h, EFI_HANDLE int_h) {
    EFI_BOOT_SERVICES *bs = st->BootServices;
    EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *usb_sfs = NULL;
    EFI_SIMPLE_FILE_SYSTEM_PROTOCOL *int_sfs = NULL;
    if (bs->HandleProtocol(usb_h, &g_sfs_guid, (void **)&usb_sfs) != EFI_SUCCESS || !usb_sfs) return 2ULL;
    if (bs->HandleProtocol(int_h, &g_sfs_guid, (void **)&int_sfs) != EFI_SUCCESS || !int_sfs) return 3ULL;

    EFI_FILE_PROTOCOL *usb_root = NULL;
    if (usb_sfs->OpenVolume(usb_sfs, &usb_root) != EFI_SUCCESS || !usb_root) return 4ULL;

    static const uint16_t p_bootx64[] = {
        '\\','E','F','I','\\','B','O','O','T','\\','B','O','O','T','X','6','4','.','E','F','I',0
    };
    EFI_FILE_PROTOCOL *src_f = NULL;
    if (usb_root->Open(usb_root, &src_f, p_bootx64, EFI_FILE_MODE_READ, 0ULL) != EFI_SUCCESS || !src_f) {
        usb_root->Close(usb_root);
        return 5ULL;
    }

    uint8_t *ota_buf = (uint8_t *)(uintptr_t)g_boot_info.ota_buf_pa;
    memset(ota_buf, 0, SILO_SLOT_BYTES);
    EFI_UINTN total_read = 0u;
    while (total_read < SILO_SLOT_BYTES) {
        EFI_UINTN chunk = (EFI_UINTN)(SILO_SLOT_BYTES - total_read);
        EFI_STATUS rs = src_f->Read(src_f, &chunk, ota_buf + total_read);
        if (rs != EFI_SUCCESS) {
            src_f->Close(src_f);
            usb_root->Close(usb_root);
            return 6ULL;
        }
        if (chunk == 0u) break;
        total_read += chunk;
    }
    src_f->Close(src_f);
    usb_root->Close(usb_root);

    if (total_read < 512u || ota_buf[0] != 'M' || ota_buf[1] != 'Z') return 7ULL;

    EFI_FILE_PROTOCOL *int_root = NULL;
    if (int_sfs->OpenVolume(int_sfs, &int_root) != EFI_SUCCESS || !int_root) return 8ULL;

    static const uint16_t d_efi[]  = {'E','F','I',0};
    static const uint16_t d_silo[] = {'s','i','l','o',0};
    static const uint16_t f_slota[] = {'s','l','o','t','_','a','.','e','f','i',0};
    static const uint16_t f_slotb[] = {'s','l','o','t','_','b','.','e','f','i',0};

    EFI_FILE_PROTOCOL *efi_dir = NULL;
    if (int_root->Open(int_root, &efi_dir, d_efi, EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE, 0ULL) != EFI_SUCCESS) {
        if (int_root->Open(int_root, &efi_dir, d_efi,
                           EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE | EFI_FILE_MODE_CREATE, 0x10ULL) != EFI_SUCCESS) {
            int_root->Close(int_root);
            return 9ULL;
        }
    }
    EFI_FILE_PROTOCOL *silo_dir = NULL;
    if (efi_dir->Open(efi_dir, &silo_dir, d_silo, EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE, 0ULL) != EFI_SUCCESS) {
        if (efi_dir->Open(efi_dir, &silo_dir, d_silo,
                          EFI_FILE_MODE_READ | EFI_FILE_MODE_WRITE | EFI_FILE_MODE_CREATE, 0x10ULL) != EFI_SUCCESS) {
            efi_dir->Close(efi_dir);
            int_root->Close(int_root);
            return 9ULL;
        }
    }

    if (write_slot_file(silo_dir, f_slota, ota_buf, SILO_SLOT_BYTES) != 0ULL ||
        write_slot_file(silo_dir, f_slotb, ota_buf, SILO_SLOT_BYTES) != 0ULL) {
        silo_dir->Close(silo_dir);
        efi_dir->Close(efi_dir);
        int_root->Close(int_root);
        return 10ULL;
    }

    silo_dir->Flush(silo_dir);
    silo_dir->Close(silo_dir);
    efi_dir->Close(efi_dir);
    int_root->Close(int_root);

    EFI_STATUS va = set_boot_option_var(st->RuntimeServices, SILO_BOOT_A_ID,
                                        "Silo Lean 4 (Slot A)", "\\EFI\\silo\\slot_a.efi");
    EFI_STATUS vb = set_boot_option_var(st->RuntimeServices, SILO_BOOT_B_ID,
                                        "Silo Lean 4 (Slot B)", "\\EFI\\silo\\slot_b.efi");
    if (va != EFI_SUCCESS || vb != EFI_SUCCESS) return 11ULL;
    if (update_boot_order_rt(st->RuntimeServices, SILO_BOOT_A_ID, SILO_BOOT_B_ID) != EFI_SUCCESS) return 12ULL;
    return 1ULL;
}

/* ============================================================================
 * FAT32 Contiguous Slot LBA Resolver (uses BlockIo on internal ESP handle)
 * ============================================================================ */

typedef struct {
    EFI_BLOCK_IO_PROTOCOL *bio;
    uint32_t bps;
    uint32_t spc;
    uint32_t rsvd;
    uint32_t num_fats;
    uint32_t fat_sz;
    uint32_t root_clus;
    uint64_t data_start_sec;
    uint32_t cached_fat_sec;
} fat32_ctx_t;

static int fat32_read_sec(fat32_ctx_t *ctx, uint64_t sec, uint8_t *out) {
    if (ctx->bio == NULL || ctx->bio->Media == NULL) return 0;
    EFI_STATUS st = ctx->bio->ReadBlocks(ctx->bio, ctx->bio->Media->MediaId, sec, ctx->bps, out);
    return (st == EFI_SUCCESS) ? 1 : 0;
}

static uint32_t fat32_next_clus(fat32_ctx_t *ctx, uint32_t clus) {
    uint32_t entries_per_sec = ctx->bps / 4u;
    if (entries_per_sec == 0u) return 0x0FFFFFFFu;
    uint32_t fat_sec = ctx->rsvd + (clus / entries_per_sec);
    uint32_t off = (clus % entries_per_sec) * 4u;
    if (ctx->cached_fat_sec != fat_sec) {
        if (!fat32_read_sec(ctx, (uint64_t)fat_sec, g_fat_buf)) return 0x0FFFFFFFu;
        ctx->cached_fat_sec = fat_sec;
    }
    return rd32_unaligned(g_fat_buf + off) & 0x0FFFFFFFu;
}

static int fat32_find_entry(fat32_ctx_t *ctx, uint32_t dir_clus, const char name11[11],
                            uint32_t *out_clus, uint32_t *out_size, int want_dir) {
    uint32_t cur = dir_clus;
    for (int hop = 0; hop < 64 && cur >= 2u && cur < 0x0FFFFFF8u; hop++) {
        uint64_t base_sec = ctx->data_start_sec + (uint64_t)(cur - 2u) * ctx->spc;
        for (uint32_t s = 0u; s < ctx->spc; s++) {
            if (!fat32_read_sec(ctx, base_sec + s, g_sec_buf)) return 0;
            for (uint32_t off = 0u; off + 32u <= ctx->bps; off += 32u) {
                const uint8_t *ent = g_sec_buf + off;
                if (ent[0] == 0x00u) return 0;
                if (ent[0] == 0xE5u) continue;
                uint8_t attr = ent[11];
                if (attr == 0x0Fu || (attr & 0x08u) != 0u) continue;
                int is_dir = (attr & 0x10u) != 0u;
                if (is_dir != want_dir) continue;
                if (sig_eq(ent, name11, 11u)) {
                    uint32_t hi = (uint32_t)rd16_unaligned(ent + 20u);
                    uint32_t lo = (uint32_t)rd16_unaligned(ent + 26u);
                    *out_clus = (hi << 16) | lo;
                    *out_size = rd32_unaligned(ent + 28u);
                    return 1;
                }
            }
        }
        cur = fat32_next_clus(ctx, cur);
    }
    return 0;
}

static uint64_t fat32_verify_contiguous_lba(fat32_ctx_t *ctx, uint32_t first_clus, uint32_t file_size) {
    if (first_clus < 2u || file_size < SILO_SLOT_BYTES) return 0ULL;
    uint32_t clus_bytes = ctx->bps * ctx->spc;
    if (clus_bytes == 0u) return 0ULL;
    uint32_t need_clus = (SILO_SLOT_BYTES + clus_bytes - 1u) / clus_bytes;
    uint32_t cur = first_clus;
    for (uint32_t i = 1u; i < need_clus; i++) {
        uint32_t nxt = fat32_next_clus(ctx, cur);
        if (nxt != cur + 1u) return 0ULL;
        cur = nxt;
    }
    uint64_t part_sec = ctx->data_start_sec + (uint64_t)(first_clus - 2u) * ctx->spc;
    return g_boot_info.esp_start_lba + part_sec * (uint64_t)(ctx->bps / 512u);
}

static void resolve_slot_lbas(EFI_BOOT_SERVICES *bs, EFI_HANDLE int_h) {
    g_boot_info.slot_a_lba = 0ULL;
    g_boot_info.slot_b_lba = 0ULL;
    g_boot_info.slot_bytes = (uint64_t)SILO_SLOT_BYTES;
    EFI_BLOCK_IO_PROTOCOL *bio = NULL;
    if (bs->HandleProtocol(int_h, &g_block_io_guid, (void **)&bio) != EFI_SUCCESS || !bio || !bio->Media) return;
    if (bio->Media->BlockSize < 512u || bio->Media->BlockSize > 4096u || (bio->Media->BlockSize % 512u) != 0u) return;

    fat32_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.bio = bio;
    ctx.bps = bio->Media->BlockSize;
    ctx.cached_fat_sec = 0xFFFFFFFFu;
    if (!fat32_read_sec(&ctx, 0ULL, g_sec_buf)) return;

    uint16_t bpb_bps = rd16_unaligned(g_sec_buf + 11u);
    uint8_t spc = g_sec_buf[13u];
    uint16_t rsvd = rd16_unaligned(g_sec_buf + 14u);
    uint8_t nfats = g_sec_buf[16u];
    uint16_t root_ent = rd16_unaligned(g_sec_buf + 17u);
    uint16_t fat16_sz = rd16_unaligned(g_sec_buf + 22u);
    uint32_t fat32_sz = rd32_unaligned(g_sec_buf + 36u);
    uint32_t root_clus = rd32_unaligned(g_sec_buf + 44u);
    if (bpb_bps != ctx.bps || spc == 0u || nfats == 0u || root_ent != 0u || fat16_sz != 0u || fat32_sz == 0u) return;

    ctx.spc = (uint32_t)spc;
    ctx.rsvd = (uint32_t)rsvd;
    ctx.num_fats = (uint32_t)nfats;
    ctx.fat_sz = fat32_sz;
    ctx.root_clus = root_clus;
    ctx.data_start_sec = (uint64_t)rsvd + (uint64_t)nfats * (uint64_t)fat32_sz;

    uint32_t efi_clus = 0u, silo_clus = 0u, a_clus = 0u, b_clus = 0u;
    uint32_t dummy_sz = 0u, a_sz = 0u, b_sz = 0u;
    if (!fat32_find_entry(&ctx, ctx.root_clus, "EFI        ", &efi_clus, &dummy_sz, 1)) return;
    if (!fat32_find_entry(&ctx, efi_clus, "SILO       ", &silo_clus, &dummy_sz, 1)) return;
    if (fat32_find_entry(&ctx, silo_clus, "SLOT_A  EFI", &a_clus, &a_sz, 0)) {
        g_boot_info.slot_a_lba = fat32_verify_contiguous_lba(&ctx, a_clus, a_sz);
    }
    if (fat32_find_entry(&ctx, silo_clus, "SLOT_B  EFI", &b_clus, &b_sz, 0)) {
        g_boot_info.slot_b_lba = fat32_verify_contiguous_lba(&ctx, b_clus, b_sz);
    }
}

static void handle_trial_boot_state(EFI_RUNTIME_SERVICES *rt) {
    if (rt == NULL || rt->GetVariable == NULL || rt->SetVariable == NULL) return;
    if (g_boot_info.boot_slot != 1ULL && g_boot_info.boot_slot != 2ULL) return;
    static const uint16_t name[] = {'S','i','l','o','T','r','i','a','l',0};
    uint16_t trial_id = 0u;
    EFI_UINTN sz = sizeof(trial_id);
    uint32_t attr = 0u;
    if (rt->GetVariable(name, &g_silo_var_guid, &attr, &sz, &trial_id) == EFI_SUCCESS &&
        sz == sizeof(uint16_t)) {
        if (rt->SetVariable(name, &g_silo_var_guid, 0u, 0u, NULL) != EFI_SUCCESS) {
            (void)rt->SetVariable(name, &g_silo_var_guid, EFI_VARIABLE_NV_BS_RT, 0u, NULL);
        }
        uint16_t my_id    = (g_boot_info.boot_slot == 1ULL) ? SILO_BOOT_A_ID : SILO_BOOT_B_ID;
        uint16_t other_id = (g_boot_info.boot_slot == 1ULL) ? SILO_BOOT_B_ID : SILO_BOOT_A_ID;
        if (trial_id == my_id) {
            (void)update_boot_order_rt(rt, other_id, my_id);
        } else if (trial_id == other_id) {
            (void)update_boot_order_rt(rt, my_id, other_id);
        }
    }
}

static void handle_dual_boot_esp(EFI_HANDLE image_handle, EFI_SYSTEM_TABLE *st) {
    EFI_BOOT_SERVICES *bs = st->BootServices;
    EFI_LOADED_IMAGE_PROTOCOL *li = NULL;
    EFI_HANDLE boot_dev = NULL;
    int booted_from_usb = 0;

    if (bs->HandleProtocol(image_handle, &g_loaded_image_guid, (void **)&li) == EFI_SUCCESS && li != NULL) {
        boot_dev = li->DeviceHandle;
        g_boot_info.boot_slot = dp_detect_slot(li->FilePath);
        if (boot_dev != NULL) {
            EFI_DEVICE_PATH_PROTOCOL *bdp = NULL;
            if (bs->HandleProtocol(boot_dev, &g_device_path_guid, (void **)&bdp) == EFI_SUCCESS && bdp != NULL) {
                booted_from_usb = dp_is_usb(bdp);
            }
        }
    }

    EFI_HANDLE int_esp = NULL;
    if (g_boot_info.boot_slot == 1ULL || g_boot_info.boot_slot == 2ULL) {
        int_esp = boot_dev;
    } else {
        for (int pass = 0; pass < 2 && int_esp == NULL; pass++) {
            if (pass == 1 && bs->ConnectController != NULL) {
                /* Fast-boot / F2 USB boot may not have connected NVMe/eMMC controllers yet */
                EFI_HANDLE pci_handles[64];
                EFI_UINTN psz = sizeof(pci_handles);
                if (bs->LocateHandle(EFI_BY_PROTOCOL, &g_pci_io_guid, NULL, &psz, pci_handles) == EFI_SUCCESS) {
                    size_t pcnt = psz / sizeof(EFI_HANDLE);
                    for (size_t i = 0u; i < pcnt; i++) {
                        bs->ConnectController(pci_handles[i], NULL, NULL, 1u);
                    }
                }
            }
            EFI_HANDLE handles[32];
            EFI_UINTN sz = sizeof(handles);
            if (bs->LocateHandle(EFI_BY_PROTOCOL, &g_sfs_guid, NULL, &sz, handles) == EFI_SUCCESS) {
                size_t cnt = sz / sizeof(EFI_HANDLE);
                static const uint16_t p_fbsd[] = {
                    '\\','E','F','I','\\','f','r','e','e','b','s','d','\\','l','o','a','d','e','r','.','e','f','i',0
                };
                static const uint16_t p_def[] = {
                    '\\','E','F','I','\\','B','O','O','T','\\','B','O','O','T','X','6','4','.','E','F','I',0
                };
                EFI_HANDLE fallback = NULL;
                for (size_t i = 0u; i < cnt; i++) {
                    EFI_HANDLE h = handles[i];
                    if (h == boot_dev) continue;
                    EFI_DEVICE_PATH_PROTOCOL *dp = NULL;
                    if (bs->HandleProtocol(h, &g_device_path_guid, (void **)&dp) != EFI_SUCCESS || dp == NULL) continue;
                    if (dp_is_usb(dp)) continue;
                    if (!dp_parse_esp_info(dp, 0)) continue;
                    if (file_exists_on_fs(bs, h, p_fbsd)) {
                        int_esp = h;
                        break;
                    }
                    if (fallback == NULL && file_exists_on_fs(bs, h, p_def)) {
                        fallback = h;
                    } else if (fallback == NULL) {
                        fallback = h;
                    }
                }
                if (int_esp == NULL) int_esp = fallback;
            }
        }
        if (int_esp == NULL) {
            uefi_puts(st, "[SILO] No internal non-USB ESP handle found\n");
        }
    }

    if (int_esp != NULL) {
        EFI_DEVICE_PATH_PROTOCOL *idp = NULL;
        if (bs->HandleProtocol(int_esp, &g_device_path_guid, (void **)&idp) == EFI_SUCCESS && idp != NULL) {
            dp_parse_esp_info(idp, 1);
        }

        if (booted_from_usb && boot_dev != NULL) {
            static const uint16_t p_flag[] = {
                '\\','S','I','L','O','_','I','N','S','.','F','L','G',0
            };
            static const uint16_t p_flag2[] = {
                'S','I','L','O','_','I','N','S','.','F','L','G',0
            };
            int f_ok = file_exists_on_fs(bs, boot_dev, p_flag) || file_exists_on_fs(bs, boot_dev, p_flag2);
            if (f_ok) {
                uefi_puts(st, "[SILO] SILO_INS.FLG detected -> installing dual-boot Slots A/B...\n");
                uint64_t ist = do_dual_boot_install(st, boot_dev, int_esp);
                g_boot_info.install_status = ist;
                if (ist == 1ULL) {
                    uefi_puts(st, "[SILO] Dual-boot install OK (pfSense untouched, Boot0050/Boot0051 added)\n");
                } else {
                    uefi_puts(st, "[SILO] Dual-boot install WARN/ERR\n");
                }
            } else {
                uefi_puts(st, "[SILO] USB boot (no SILO_INS.FLG)\n");
            }
        } else {
            uefi_puts(st, "[SILO] Non-USB boot\n");
        }

        resolve_slot_lbas(bs, int_esp);
    }

    handle_trial_boot_state(st->RuntimeServices);
    read_boot_order_info(st->RuntimeServices);
}

/* ============================================================================
 * UEFI Application Entry Point (`efi_main`)
 * ============================================================================ */

EFI_STATUS efi_main(EFI_HANDLE image_handle, EFI_SYSTEM_TABLE *st) {
    if (st == NULL || st->BootServices == NULL) return 1ULL;

    memset(&g_boot_info, 0, sizeof(g_boot_info));
    g_boot_info.nvme_nsid = 1ULL;
    g_boot_info.slot_bytes = (uint64_t)SILO_SLOT_BYTES;
    g_boot_info.boot_order_0 = 0xFFFFULL;
    g_boot_info.boot_order_1 = 0xFFFFULL;
    g_boot_info.pfsense_boot_id = 0xFFFFULL;

    st->BootServices->SetWatchdogTimer(0u, 0ULL, 0u, NULL);
    uefi_puts(st, "\n[SILO] Netgate 6100 Pure-Lean 4 x86_64 UEFI Loader\n");

    discover_acpi(st);

    /* Allocate 16 MiB heap + 32 MiB DMA arena + 2 MiB OTA staging buffer below 2 GiB */
    const EFI_UINTN heap_pages = 4096u; /* 16 MiB */
    const EFI_UINTN dma_pages  = 8192u; /* 32 MiB */
    const EFI_UINTN ota_pages  = 512u;  /* 2 MiB */
    EFI_PHYSICAL_ADDRESS heap_pa = 0x7FFFFFFFULL;
    EFI_PHYSICAL_ADDRESS dma_pa  = 0x7FFFFFFFULL;
    EFI_PHYSICAL_ADDRESS ota_pa  = 0x7FFFFFFFULL;

    EFI_STATUS status = st->BootServices->AllocatePages(EFI_ALLOCATE_MAX_ADDR, EFI_LOADER_DATA, heap_pages, &heap_pa);
    if (status != EFI_SUCCESS) {
        uefi_puts(st, "[SILO] FATAL: heap AllocatePages failed\n");
        return status;
    }
    status = st->BootServices->AllocatePages(EFI_ALLOCATE_MAX_ADDR, EFI_LOADER_DATA, dma_pages, &dma_pa);
    if (status != EFI_SUCCESS) {
        uefi_puts(st, "[SILO] FATAL: dma AllocatePages failed\n");
        return status;
    }
    status = st->BootServices->AllocatePages(EFI_ALLOCATE_MAX_ADDR, EFI_LOADER_DATA, ota_pages, &ota_pa);
    if (status != EFI_SUCCESS) {
        uefi_puts(st, "[SILO] FATAL: ota AllocatePages failed\n");
        return status;
    }
    memset((void *)(uintptr_t)dma_pa, 0, dma_pages * 4096u);
    memset((void *)(uintptr_t)ota_pa, 0, ota_pages * 4096u);

    g_boot_info.heap_base    = heap_pa;
    g_boot_info.heap_size    = (uint64_t)heap_pages * 4096ULL;
    g_boot_info.dma_base     = dma_pa;
    g_boot_info.dma_size     = (uint64_t)dma_pages * 4096ULL;
    g_boot_info.ota_buf_pa   = ota_pa;
    g_boot_info.ota_buf_size = (uint64_t)ota_pages * 4096ULL;

    /* Allocate 1-page real-mode SIPI trampoline below 0x9F000 (best-effort) */
    {
        EFI_PHYSICAL_ADDRESS tramp_pa = 0x9E000ULL;
        if (st->BootServices->AllocatePages(EFI_ALLOCATE_MAX_ADDR, EFI_LOADER_DATA, 1u, &tramp_pa) == EFI_SUCCESS &&
            tramp_pa < 0x9F000ULL && (tramp_pa & 0xFFFULL) == 0ULL) {
            memset((void *)(uintptr_t)tramp_pa, 0, 4096u);
            g_boot_info.smp_trampoline_pa = tramp_pa;
        } else {
            tramp_pa = 0x8E000ULL;
            if (st->BootServices->AllocatePages(EFI_ALLOCATE_MAX_ADDR, EFI_LOADER_DATA, 1u, &tramp_pa) == EFI_SUCCESS &&
                tramp_pa < 0x9F000ULL && (tramp_pa & 0xFFFULL) == 0ULL) {
                memset((void *)(uintptr_t)tramp_pa, 0, 4096u);
                g_boot_info.smp_trampoline_pa = tramp_pa;
            }
        }
    }

    /* Allocate dedicated 4 MiB Ring-3 guest & page-table/ring arena below 2 GiB (best-effort) */
    {
        const EFI_UINTN r3_pages = 1024u; /* 4 MiB */
        EFI_PHYSICAL_ADDRESS r3_pa = 0x7FFFFFFFULL;
        if (st->BootServices->AllocatePages(EFI_ALLOCATE_MAX_ADDR, EFI_LOADER_DATA, r3_pages, &r3_pa) == EFI_SUCCESS) {
            memset((void *)(uintptr_t)r3_pa, 0, r3_pages * 4096u);
            g_boot_info.r3_arena_pa = r3_pa;
            g_boot_info.r3_arena_size = (uint64_t)r3_pages * 4096ULL;
        }
    }

    /* Pre-EBS dual-boot detection, optional one-shot install, and FAT32 slot LBA resolution */
    handle_dual_boot_esp(image_handle, st);

    /* Calibrate TSC using UEFI Stall(10000 us = 10 ms) */
    uint64_t t0 = cpu_rdtsc();
    st->BootServices->Stall(10000u);
    uint64_t t1 = cpu_rdtsc();
    uint64_t khz = (t1 > t0) ? ((t1 - t0) / 10ULL) : 0ULL;
    if (khz < 100000ULL) khz = 2200000ULL;
    g_boot_info.tsc_khz = khz;

    g_rt_services = st->RuntimeServices;
    uefi_puts(st, "[SILO] Exiting UEFI BootServices -> Pure-Lean 4...\n");

    EFI_STATUS ebs_status = 1ULL;
    for (int attempt = 0; attempt < 4; attempt++) {
        EFI_UINTN mmap_size = sizeof(g_mmap_buf);
        EFI_UINTN map_key = 0u;
        EFI_UINTN desc_size = 0u;
        uint32_t desc_ver = 0u;
        EFI_STATUS mstat = st->BootServices->GetMemoryMap(
            &mmap_size, (EFI_MEMORY_DESCRIPTOR *)g_mmap_buf, &map_key, &desc_size, &desc_ver);
        if (mstat != EFI_SUCCESS) continue;
        ebs_status = st->BootServices->ExitBootServices(image_handle, map_key);
        if (ebs_status == EFI_SUCCESS) break;
    }
    if (ebs_status != EFI_SUCCESS) {
        return ebs_status;
    }

    cpu_cli();
    serial_init_if_io();
    g_boot_info.boot_tsc = cpu_rdtsc();

    serial_puts_cstr("\n[SILO] exitBootServices OK, initializing Pure-Lean 4 runtime...\n");

    ln_uk_heap_init((uintptr_t)g_boot_info.heap_base, (uintptr_t)(g_boot_info.heap_base + g_boot_info.heap_size));

    lean_object * res = initialize_silo_SiloX86_Core(1u);
    if (lean_io_result_is_error(res)) {
        serial_puts_cstr("[SILO] FATAL: initialize_silo_SiloX86_Core failed!\n");
        for (;;) { cpu_hlt(); }
    }
    lean_dec_ref(res);

    (void)silo_x86_lean_main((uint64_t)(uintptr_t)&g_boot_info);
    serial_puts_cstr("[SILO] HALT: silo_x86_lean_main returned.\n");
    for (;;) { cpu_hlt(); }
}

/* ============================================================================
 * Exported x86_64 HAL Symbols for SiloX86/Hal.lean
 * ============================================================================ */

LEAN_EXPORT uint8_t  x86_hal_in8(uint16_t port)  { return io_in8(port); }
LEAN_EXPORT uint16_t x86_hal_in16(uint16_t port) { return io_in16(port); }
LEAN_EXPORT uint32_t x86_hal_in32(uint16_t port) { return io_in32(port); }

LEAN_EXPORT lean_object * x86_hal_out8(uint16_t port, uint8_t v) {
    io_out8(port, v);
    return lean_box(0);
}
LEAN_EXPORT lean_object * x86_hal_out16(uint16_t port, uint16_t v) {
    io_out16(port, v);
    return lean_box(0);
}
LEAN_EXPORT lean_object * x86_hal_out32(uint16_t port, uint32_t v) {
    io_out32(port, v);
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_hal_read_bytes(uint64_t pa, uint32_t len) {
    lean_obj_res arr = lean_alloc_sarray(1u, (size_t)len, (size_t)len);
    if (len > 0u) {
        memcpy(lean_sarray_cptr(arr), (const void *)(uintptr_t)pa, (size_t)len);
    }
    return arr;
}

LEAN_EXPORT lean_object * x86_hal_write_bytes(uint64_t pa, b_lean_obj_arg ba, uint32_t off, uint32_t len) {
    size_t sz = lean_sarray_size(ba);
    if (len > 0u && (size_t)off < sz) {
        size_t avail = sz - (size_t)off;
        size_t copy_n = ((size_t)len < avail) ? (size_t)len : avail;
        memcpy((void *)(uintptr_t)pa, lean_sarray_cptr((lean_object *)ba) + off, copy_n);
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_hal_memzero(uint64_t pa, uint64_t len) {
    if (len > 0ULL) memset((void *)(uintptr_t)pa, 0, (size_t)len);
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_hal_memmove(uint64_t dst, uint64_t src, uint64_t len) {
    if (dst != src && len > 0ULL) {
        memmove((void *)(uintptr_t)dst, (const void *)(uintptr_t)src, (size_t)len);
    }
    return lean_box(0);
}

LEAN_EXPORT uint64_t x86_hal_rdtsc(void)   { return cpu_rdtsc(); }
LEAN_EXPORT uint64_t x86_hal_tsc_khz(void) { return g_boot_info.tsc_khz; }

LEAN_EXPORT uint64_t x86_hal_time_ms(void) {
    uint64_t khz = g_boot_info.tsc_khz;
    if (khz == 0ULL) return 0ULL;
    uint64_t delta = cpu_rdtsc() - g_boot_info.boot_tsc;
    return delta / khz;
}

LEAN_EXPORT lean_object * x86_hal_delay_us(uint64_t us) {
    uint64_t khz = g_boot_info.tsc_khz;
    if (khz == 0ULL) khz = 2200000ULL;
    uint64_t ticks = (us * khz) / 1000ULL;
    uint64_t start = cpu_rdtsc();
    while ((cpu_rdtsc() - start) < ticks) {
        cpu_pause();
    }
    return lean_box(0);
}

LEAN_EXPORT lean_object * x86_hal_serial_puts(b_lean_obj_arg s) {
    const char *p = lean_string_cstr(s);
    size_t n = lean_string_size(s);
    if (n > 0u) n--;
    for (size_t i = 0u; i < n; i++) {
        char c = p[i];
        if (c == '\n') serial_putc_raw('\r');
        serial_putc_raw(c);
    }
    return lean_box(0);
}

LEAN_EXPORT uint32_t x86_hal_serial_try_getc(void) {
    if ((uart_rd(5u) & 0x01u) == 0u) return 0xFFFFFFFFu;
    return (uint32_t)uart_rd(0u);
}

LEAN_EXPORT uint64_t x86_hal_dma_base(void)        { return g_boot_info.dma_base; }
LEAN_EXPORT uint64_t x86_hal_dma_size(void)        { return g_boot_info.dma_size; }
LEAN_EXPORT uint64_t x86_hal_ota_buf_pa(void)      { return g_boot_info.ota_buf_pa; }
LEAN_EXPORT uint64_t x86_hal_ota_buf_size(void)    { return g_boot_info.ota_buf_size; }
LEAN_EXPORT uint64_t x86_hal_ecam_base(void)       { return g_boot_info.ecam_base; }
LEAN_EXPORT uint64_t x86_hal_ecam_end_bus(void)    { return g_boot_info.ecam_end_bus; }
LEAN_EXPORT uint64_t x86_hal_serial_addr(void)     { return g_boot_info.serial_addr; }
LEAN_EXPORT uint64_t x86_hal_serial_is_mmio(void)  { return g_boot_info.serial_is_mmio; }
LEAN_EXPORT uint64_t x86_hal_heap_live(void)       { return (uint64_t)ln_uk_heap_live_bytes(); }
LEAN_EXPORT uint64_t x86_hal_heap_peak(void)       { return (uint64_t)ln_uk_heap_peak_bytes(); }

LEAN_EXPORT uint64_t x86_hal_boot_slot(void)       { return g_boot_info.boot_slot; }
LEAN_EXPORT uint64_t x86_hal_install_status(void)  { return g_boot_info.install_status; }
LEAN_EXPORT uint64_t x86_hal_esp_kind(void)        { return g_boot_info.esp_kind; }
LEAN_EXPORT uint64_t x86_hal_nvme_nsid(void)       { return g_boot_info.nvme_nsid; }
LEAN_EXPORT uint64_t x86_hal_esp_start_lba(void)   { return g_boot_info.esp_start_lba; }
LEAN_EXPORT uint64_t x86_hal_esp_sectors(void)     { return g_boot_info.esp_sectors; }
LEAN_EXPORT uint64_t x86_hal_slot_a_lba(void)      { return g_boot_info.slot_a_lba; }
LEAN_EXPORT uint64_t x86_hal_slot_b_lba(void)      { return g_boot_info.slot_b_lba; }
LEAN_EXPORT uint64_t x86_hal_slot_bytes(void)      { return g_boot_info.slot_bytes; }
LEAN_EXPORT uint64_t x86_hal_boot_order_0(void)    { return g_boot_info.boot_order_0; }
LEAN_EXPORT uint64_t x86_hal_pfsense_boot_id(void) { return g_boot_info.pfsense_boot_id; }

LEAN_EXPORT uint64_t x86_hal_uefi_set_boot_next(uint16_t boot_id) {
    if (g_rt_services == NULL || g_rt_services->SetVariable == NULL) return 1ULL;
    static const uint16_t name[] = {'B','o','o','t','N','e','x','t',0};
    return (uint64_t)g_rt_services->SetVariable(
        name, &g_global_var_guid, EFI_VARIABLE_NV_BS_RT, sizeof(uint16_t), &boot_id);
}

LEAN_EXPORT uint64_t x86_hal_uefi_set_active_slot(uint16_t primary_id, uint16_t secondary_id) {
    uint64_t st = update_boot_order_rt(g_rt_services, primary_id, secondary_id);
    if (st == 0ULL) {
        g_boot_info.boot_order_0 = (uint64_t)primary_id;
        g_boot_info.boot_order_1 = (uint64_t)secondary_id;
    }
    return st;
}

LEAN_EXPORT uint64_t x86_hal_uefi_stage_trial_boot(uint16_t target_id, uint16_t fallback_id) {
    if (g_rt_services == NULL || g_rt_services->SetVariable == NULL) return 1ULL;
    static const uint16_t name[] = {'S','i','l','o','T','r','i','a','l',0};
    (void)g_rt_services->SetVariable(
        name, &g_silo_var_guid, EFI_VARIABLE_NV_BS_RT, sizeof(uint16_t), &target_id);
    uint64_t st = update_boot_order_rt(g_rt_services, target_id, fallback_id);
    if (st != 0ULL) return st;
    (void)x86_hal_uefi_set_boot_next(target_id);
    g_boot_info.boot_order_0 = (uint64_t)target_id;
    g_boot_info.boot_order_1 = (uint64_t)fallback_id;
    return 0ULL;
}

static const uint16_t g_silo_router_cfg_name[] = {
    'S','i','l','o','R','o','u','t','e','r','C','f','g',0
};

LEAN_EXPORT lean_object * x86_hal_uefi_read_router_cfg(void) {
    static uint8_t buf[2048];
    uint64_t sz = sizeof(buf);
    uint32_t attr = 0u;
    if (g_rt_services != NULL && g_rt_services->GetVariable != NULL) {
        EFI_STATUS st = g_rt_services->GetVariable(
            g_silo_router_cfg_name, &g_silo_var_guid, &attr, &sz, buf);
        if (st == EFI_SUCCESS && sz > 0ULL && sz <= sizeof(buf)) {
            lean_obj_res arr = lean_alloc_sarray(1u, (size_t)sz, (size_t)sz);
            memcpy(lean_sarray_cptr(arr), buf, (size_t)sz);
            return arr;
        }
    }
    return lean_alloc_sarray(1u, 0u, 0u);
}

LEAN_EXPORT uint64_t x86_hal_uefi_write_router_cfg(b_lean_obj_arg ba) {
    if (g_rt_services == NULL || g_rt_services->SetVariable == NULL) return 1ULL;
    size_t sz = lean_sarray_size(ba);
    if (sz == 0u || sz > 2048u) return 2ULL;
    return (uint64_t)g_rt_services->SetVariable(
        g_silo_router_cfg_name, &g_silo_var_guid, EFI_VARIABLE_NV_BS_RT,
        (uint64_t)sz, (void *)lean_sarray_cptr(ba));
}

LEAN_EXPORT uint64_t x86_hal_uefi_clear_router_cfg(void) {
    if (g_rt_services == NULL || g_rt_services->SetVariable == NULL) return 1ULL;
    const EFI_STATUS efi_not_found = 0x800000000000000EULL;
    EFI_STATUS st = g_rt_services->SetVariable(
        g_silo_router_cfg_name, &g_silo_var_guid, 0u, 0u, NULL);
    if (st != EFI_SUCCESS && st != efi_not_found) {
        st = g_rt_services->SetVariable(
            g_silo_router_cfg_name, &g_silo_var_guid, EFI_VARIABLE_NV_BS_RT, 0u, NULL);
    }
    if (st == EFI_SUCCESS || st == efi_not_found) return 0ULL;
    return (uint64_t)st;
}

LEAN_EXPORT lean_object * x86_hal_cf9_reset(void) {
    cpu_cli();
    io_out8(0xCF9u, 0x02u);
    io_out8(0xCF9u, 0x06u);
    for (uint32_t i = 0u; i < 100000u; i++) cpu_pause();
    io_out8(0x64u, 0xFEu);
    for (;;) { cpu_hlt(); }
}

LEAN_EXPORT lean_object * x86_hal_uefi_reset_cold(void) {
    if (g_rt_services != NULL && g_rt_services->ResetSystem != NULL) {
        g_rt_services->ResetSystem(0u /* EfiResetCold */, 0ULL, 0u, NULL);
    }
    return x86_hal_cf9_reset();
}

LEAN_EXPORT lean_object * x86_hal_halt(void) {
    cpu_cli();
    for (;;) { cpu_hlt(); }
}

LEAN_EXPORT uint64_t x86_hal_lapic_base(void)        { return g_boot_info.lapic_base; }
LEAN_EXPORT uint64_t x86_hal_cpu_count(void)         { return g_boot_info.cpu_count; }
LEAN_EXPORT uint64_t x86_hal_ap_lapic_id(uint32_t i) {
    return (i < 4u) ? g_boot_info.ap_lapic_ids[i] : 0xFFFFFFFFULL;
}
LEAN_EXPORT uint64_t x86_hal_smp_trampoline_pa(void) { return g_boot_info.smp_trampoline_pa; }
LEAN_EXPORT uint64_t x86_hal_r3_arena_pa(void)       { return g_boot_info.r3_arena_pa; }
LEAN_EXPORT uint64_t x86_hal_r3_arena_size(void)     { return g_boot_info.r3_arena_size; }
