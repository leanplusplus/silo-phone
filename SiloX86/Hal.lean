import Init.System.Volatile

/-! # SiloX86.Hal — Pure-Lean 4 x86_64 UEFI Freestanding Hardware Abstraction Layer

Provides MMIO, x86 I/O port, DMA buffer, RDTSC monotonic timer, ACPI ECAM/SPCR metadata,
serial console (`COM1` or MMIO HSUART), CF9 hardware reset, and formatting helpers for
the Netgate 6100 (Intel Atom C3558 Denverton) and QEMU q35/OVMF. -/

namespace SiloX86

namespace Hal

@[inline] def rd8  (pa : UInt64) : BaseIO UInt8  := Volatile.load8 pa
@[inline] def rd16 (pa : UInt64) : BaseIO UInt16 := Volatile.load16 pa
@[inline] def rd32 (pa : UInt64) : BaseIO UInt32 := Volatile.load32 pa
@[inline] def rd64 (pa : UInt64) : BaseIO UInt64 := Volatile.load64 pa

@[inline] def wr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := Volatile.store8 pa v
@[inline] def wr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := Volatile.store16 pa v
@[inline] def wr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := Volatile.store32 pa v
@[inline] def wr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := Volatile.store64 pa v

@[extern "x86_hal_in8"]  opaque in8  (port : UInt16) : BaseIO UInt8
@[extern "x86_hal_in16"] opaque in16 (port : UInt16) : BaseIO UInt16
@[extern "x86_hal_in32"] opaque in32 (port : UInt16) : BaseIO UInt32

@[extern "x86_hal_out8"]  opaque out8  (port : UInt16) (v : UInt8)  : BaseIO Unit
@[extern "x86_hal_out16"] opaque out16 (port : UInt16) (v : UInt16) : BaseIO Unit
@[extern "x86_hal_out32"] opaque out32 (port : UInt16) (v : UInt32) : BaseIO Unit

@[extern "x86_hal_read_bytes"]  opaque readBytes  (pa : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "x86_hal_write_bytes"] opaque writeBytes (pa : UInt64) (ba : @& ByteArray) (off len : UInt32) : BaseIO Unit
@[extern "x86_hal_memzero"]     opaque memzero    (pa len : UInt64) : BaseIO Unit
@[extern "x86_hal_memmove"]     opaque memmove    (dst src len : UInt64) : BaseIO Unit

@[inline] def mfence : BaseIO Unit := Volatile.fence
@[inline] def pause  : BaseIO Unit := Volatile.cpuPause
@[extern "x86_hal_rdtsc"]    opaque rdtsc    : BaseIO UInt64
@[extern "x86_hal_tsc_khz"]  opaque tscKhz   : BaseIO UInt64
@[extern "x86_hal_time_ms"]  opaque timeMs   : BaseIO UInt64
@[extern "x86_hal_delay_us"] opaque delayUs  (us : UInt64) : BaseIO Unit

@[extern "x86_hal_serial_puts"]     opaque serialPuts    (s : @& String) : BaseIO Unit
@[extern "x86_hal_serial_try_getc"] opaque serialTryGetc : BaseIO UInt32

@[extern "x86_hal_dma_base"]       opaque dmaBase      : BaseIO UInt64
@[extern "x86_hal_dma_size"]       opaque dmaSize      : BaseIO UInt64
@[extern "x86_hal_ota_buf_pa"]     opaque otaBufPa     : BaseIO UInt64
@[extern "x86_hal_ota_buf_size"]   opaque otaBufSize   : BaseIO UInt64
@[extern "x86_hal_ecam_base"]      opaque ecamBase     : BaseIO UInt64
@[extern "x86_hal_ecam_end_bus"]   opaque ecamEndBus   : BaseIO UInt64
@[extern "x86_hal_serial_addr"]    opaque serialAddr   : BaseIO UInt64
@[extern "x86_hal_serial_is_mmio"] opaque serialIsMmio : BaseIO UInt64
@[extern "x86_hal_heap_live"]      opaque heapLive     : BaseIO UInt64
@[extern "x86_hal_heap_peak"]      opaque heapPeak     : BaseIO UInt64

@[extern "x86_hal_boot_slot"]       opaque bootSlot       : BaseIO UInt64
@[extern "x86_hal_install_status"]  opaque installStatus  : BaseIO UInt64
@[extern "x86_hal_esp_kind"]        opaque espKind        : BaseIO UInt64
@[extern "x86_hal_nvme_nsid"]       opaque nvmeNsid       : BaseIO UInt64
@[extern "x86_hal_esp_start_lba"]   opaque espStartLba    : BaseIO UInt64
@[extern "x86_hal_esp_sectors"]     opaque espSectors     : BaseIO UInt64
@[extern "x86_hal_slot_a_lba"]      opaque slotALba       : BaseIO UInt64
@[extern "x86_hal_slot_b_lba"]      opaque slotBLba       : BaseIO UInt64
@[extern "x86_hal_slot_bytes"]      opaque slotBytes      : BaseIO UInt64
@[extern "x86_hal_boot_order_0"]    opaque bootOrder0     : BaseIO UInt64
@[extern "x86_hal_pfsense_boot_id"] opaque pfsenseBootId  : BaseIO UInt64

@[extern "x86_hal_uefi_set_boot_next"]    opaque uefiSetBootNext    (bootId : UInt16) : BaseIO UInt64
@[extern "x86_hal_uefi_set_active_slot"]  opaque uefiSetActiveSlot  (primaryId secondaryId : UInt16) : BaseIO UInt64
@[extern "x86_hal_uefi_stage_trial_boot"] opaque uefiStageTrialBoot (targetId fallbackId : UInt16) : BaseIO UInt64
@[extern "x86_hal_uefi_read_router_cfg"]  opaque uefiReadRouterCfg  : BaseIO ByteArray
@[extern "x86_hal_uefi_write_router_cfg"] opaque uefiWriteRouterCfg (data : @& ByteArray) : BaseIO UInt64
@[extern "x86_hal_uefi_clear_router_cfg"] opaque uefiClearRouterCfg : BaseIO UInt64
@[extern "x86_hal_uefi_reset_cold"]       opaque uefiResetCold      : BaseIO Unit

@[extern "x86_hal_cf9_reset"] opaque cf9Reset : BaseIO Unit
@[extern "x86_hal_halt"]      opaque halt     : BaseIO Unit

def serialPrintln (s : String) : BaseIO Unit := do
  serialPuts s
  serialPuts "\n"

def delayMs (ms : UInt64) : BaseIO Unit :=
  delayUs (ms * 1000)

private def hexDigit (n : UInt64) : Char :=
  let d := (n &&& 0xF).toNat
  if d < 10 then Char.ofNat (0x30 + d) else Char.ofNat (0x61 + (d - 10))

private def hexFixed (v : UInt64) (nibbles : Nat) : String := Id.run do
  let mut out := ""
  for i in [:nibbles] do
    let shift := ((nibbles - 1 - i) * 4).toUInt64
    out := out.push (hexDigit (v >>> shift))
  return out

def hexU8  (v : UInt8)  : String := hexFixed v.toUInt64 2
def hexU16 (v : UInt16) : String := hexFixed v.toUInt64 4
def hexU32 (v : UInt32) : String := hexFixed v.toUInt64 8
def hexU64 (v : UInt64) : String := hexFixed v 16

end Hal

end SiloX86
