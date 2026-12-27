/-! Pure Lean 4 Zero-C ARM64 EL2 HAL, Bare Libc, Mini/Alloc Telemetry & `pixel_boot.S` Entry Trampolines.

    Compiled directly to ARM64 ELF64 by `lean-silicon` using generic `__ls_*` bare-metal intrinsics
    and declarative `__ls_aligned_globals` / `__ls_weak_syms` metadata (`--no-init --no-main --no-boxed`,
    zero C files, zero heap allocation before `initialize_silo_SiloEl2_Core`). -/

set_option compiler.extract_closed false

namespace SiloEl2.NativeHal

/-! ## Declarative Static Aligned `.bss`/`.data` Buffers & Weak Fallback Linkage -/

def __ls_aligned_globals : Array (String × Nat × Nat × Bool × Array UInt8) := #[
  ("g_el2_mmu_l1",      4096,    4096, false, #[]),
  ("g_el2_mmu_l2_gb3",  4096,    4096, false, #[]),
  ("g_s2_l1_pool",      32768,   4096, false, #[]),
  ("g_s2_l2_pool",      65536,   4096, false, #[]),
  ("g_s2_l3_pool",      1048576, 4096, false, #[]),
  ("g_el2_scratch",     32768,   4096, false, #[]),
  ("g_usb_dma_arena",   16384,   4096, false, #[]),
  ("g_el2_heap",        4194304, 16,   false, #[]),
  ("g_el1_ret_ctx",     448,     8,    false, #[]),
  ("g_el2_vcpu_ctx",    3840,    64,   false, #[]),
  ("g_smp_enabled",     8,       8,    false, #[]),
  ("g_sec_mmu_l1_pa",   8,       8,    true,  #[]),
  ("g_sec_tcr_el2",     8,       8,    true,  #[]),
  ("g_sec_vtcr_el2",    8,       8,    false, #[]),
  ("g_timer_irq_count", 32,      8,    false, #[]),
  ("g_curr_irq_fired",  32,      8,    false, #[]),
  ("g_el2_heap_live",   8,       8,    false, #[]),
  ("g_el2_heap_peak",   8,       8,    false, #[]),
  ("g_boot_fdt_pa",     8,       8,    false, #[]),
  ("g_fast_live_smp",   8,       8,    false, #[]),
  ("g_core0_wdt_armed", 8,       8,    false, #[]),
  ("g_core0_wdt_phase", 8,       8,    false, #[]),
  ("g_core0_wdt_epoch", 8,       8,    false, #[]),
  ("g_panic_smp_state", 8,       8,    false, #[]),
  ("g_fast_svc_mask",   8,       8,    false, #[0x1F, 0, 0, 0, 0, 0, 0, 0]),
  ("g_cpu_sgi1r",       32,      8,    false, #[]),
  ("g_fast_db_cfg",     64,      64,   false, #[
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0xFF, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0xFF, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  ]),
  ("g_cpu_online",      32,      8,    false, #[
    1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  ]),
  ("l_ByteArray_empty", 8,       8,    true,  #[]),
  -- A persistent empty `ByteArray`: rc 0, tag 248, size 0, capacity 0.
  ("g_empty_bytearray", 24,      8,    true,  #[
    0, 0, 0, 0, 0, 0, 1, 248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  ("g_sha256_k",        256,     8,    false, #[
    0x98, 0x2f, 0x8a, 0x42, 0x91, 0x44, 0x37, 0x71, 0xcf, 0xfb, 0xc0, 0xb5, 0xa5, 0xdb, 0xb5, 0xe9,
    0x5b, 0xc2, 0x56, 0x39, 0xf1, 0x11, 0xf1, 0x59, 0xa4, 0x82, 0x3f, 0x92, 0xd5, 0x5e, 0x1c, 0xab,
    0x98, 0xaa, 0x07, 0xd8, 0x01, 0x5b, 0x83, 0x12, 0xbe, 0x85, 0x31, 0x24, 0xc3, 0x7d, 0x0c, 0x55,
    0x74, 0x5d, 0xbe, 0x72, 0xfe, 0xb1, 0xde, 0x80, 0xa7, 0x06, 0xdc, 0x9b, 0x74, 0xf1, 0x9b, 0xc1,
    0xc1, 0x69, 0x9b, 0xe4, 0x86, 0x47, 0xbe, 0xef, 0xc6, 0x9d, 0xc1, 0x0f, 0xcc, 0xa1, 0x0c, 0x24,
    0x6f, 0x2c, 0xe9, 0x2d, 0xaa, 0x84, 0x74, 0x4a, 0xdc, 0xa9, 0xb0, 0x5c, 0xda, 0x88, 0xf9, 0x76,
    0x52, 0x51, 0x3e, 0x98, 0x6d, 0xc6, 0x31, 0xa8, 0xc8, 0x27, 0x03, 0xb0, 0xc7, 0x7f, 0x59, 0xbf,
    0xf3, 0x0b, 0xe0, 0xc6, 0x47, 0x91, 0xa7, 0xd5, 0x51, 0x63, 0xca, 0x06, 0x67, 0x29, 0x29, 0x14,
    0x85, 0x0a, 0xb7, 0x27, 0x38, 0x21, 0x1b, 0x2e, 0xfc, 0x6d, 0x2c, 0x4d, 0x13, 0x0d, 0x38, 0x53,
    0x54, 0x73, 0x0a, 0x65, 0xbb, 0x0a, 0x6a, 0x76, 0x2e, 0xc9, 0xc2, 0x81, 0x85, 0x2c, 0x72, 0x92,
    0xa1, 0xe8, 0xbf, 0xa2, 0x4b, 0x66, 0x1a, 0xa8, 0x70, 0x8b, 0x4b, 0xc2, 0xa3, 0x51, 0x6c, 0xc7,
    0x19, 0xe8, 0x92, 0xd1, 0x24, 0x06, 0x99, 0xd6, 0x85, 0x35, 0x0e, 0xf4, 0x70, 0xa0, 0x6a, 0x10,
    0x16, 0xc1, 0xa4, 0x19, 0x08, 0x6c, 0x37, 0x1e, 0x4c, 0x77, 0x48, 0x27, 0xb5, 0xbc, 0xb0, 0x34,
    0xb3, 0x0c, 0x1c, 0x39, 0x4a, 0xaa, 0xd8, 0x4e, 0x4f, 0xca, 0x9c, 0x5b, 0xf3, 0x6f, 0x2e, 0x68,
    0xee, 0x82, 0x8f, 0x74, 0x6f, 0x63, 0xa5, 0x78, 0x14, 0x78, 0xc8, 0x84, 0x08, 0x02, 0xc7, 0x8c,
    0xfa, 0xff, 0xbe, 0x90, 0xeb, 0x6c, 0x50, 0xa4, 0xf7, 0xa3, 0xf9, 0xbe, 0xf2, 0x78, 0x71, 0xc6
  ])
]

def __ls_weak_syms : Array String := #[
  "silo_el2_apply_guest_wx",
  "silo_el2_lean_irq",
  "silo_el2_secondary_init",
  "silo_el2_secondary_schedule"
]

/-! ## Generic `lean-silicon` Bare-Metal Intrinsics (`__ls_*`) -/

@[extern "__ls_vload_u8"]   private opaque hwVLoad8   (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_vload_u16"]  private opaque hwVLoad16  (pa off : UInt64) : BaseIO UInt16
@[extern "__ls_vload_u32"]  private opaque hwVLoad32  (pa off : UInt64) : BaseIO UInt32
@[extern "__ls_vload_u64"]  private opaque hwVLoad64  (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_vstore_u8"]  private opaque hwVStore8  (pa off : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "__ls_vstore_u16"] private opaque hwVStore16 (pa off : UInt64) (v : UInt16) : BaseIO Unit
@[extern "__ls_vstore_u32"] private opaque hwVStore32 (pa off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "__ls_vstore_u64"] private opaque hwVStore64 (pa off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_dmb"]        private opaque hwDmb      : BaseIO Unit
@[extern "__ls_dsb"]        private opaque hwDsb      : BaseIO Unit
@[extern "__ls_isb"]        private opaque hwIsb      : BaseIO Unit
@[extern "__ls_wfe"]        private opaque hwWfe      : BaseIO Unit
@[extern "__ls_sev"]        private opaque hwSev      : BaseIO Unit
@[extern "__ls_trap"]       private opaque hwTrap     : BaseIO Unit
@[extern "__ls_mrs"]        private opaque hwMrs      (sys15 : UInt16) : BaseIO UInt64
@[extern "__ls_msr"]        private opaque hwMsr      (sys15 : UInt16) (v : UInt64) : BaseIO Unit
@[extern "__ls_sym_addr"]   private opaque hwSymAddr  (sym : @& String) : BaseIO UInt64
@[extern "__ls_call_ind5"]  private opaque hwCall5    (fnPtr a0 a1 a2 a3 a4 : UInt64) : BaseIO UInt64

@[inline] private def hwRd8  (pa : UInt64) : BaseIO UInt8  := hwVLoad8 pa 0
@[inline] private def hwRd16 (pa : UInt64) : BaseIO UInt16 := hwVLoad16 pa 0
@[inline] private def hwRd32 (pa : UInt64) : BaseIO UInt32 := hwVLoad32 pa 0
@[inline] private def hwRd64 (pa : UInt64) : BaseIO UInt64 := hwVLoad64 pa 0
@[inline] private def hwWr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := hwVStore8 pa 0 v
@[inline] private def hwWr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := hwVStore16 pa 0 v
@[inline] private def hwWr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := hwVStore32 pa 0 v
@[inline] private def hwWr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := hwVStore64 pa 0 v

/-! ## External Assembly (`pixel_boot.S`), `Mini/Alloc` & Lean Entrypoints -/

@[extern "mini_rt_malloc"]               private opaque miniRtMalloc (sz : UInt64) : BaseIO UInt64
@[extern "mini_rt_free"]                 private opaque miniRtFree   (ptr : UInt64) : BaseIO Unit
@[extern "lean_alloc_sarray"]            private opaque allocSArrayPtr (esz : UInt32) (sz cap : UInt64) : BaseIO UInt64
@[extern "el2_smc4_raw"]                 private opaque extSmc4Raw   (fid a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "el2_probe_read32"]             private opaque extProbeRd32 (pa : UInt64) : BaseIO UInt32
@[extern "el2_probe_write32"]            private opaque extProbeWr32 (pa : UInt64) (v : UInt32) : BaseIO UInt32
@[extern "el2_psci_call"]                private opaque extPsciCall  (fid a1 a2 a3 useHvc : UInt64) : BaseIO UInt64
@[extern "el2_read_isar2"]               private opaque extReadIsar2 : BaseIO UInt64
@[extern "el2_read_icc_sre_el2"]         private opaque extReadIccSre2 : BaseIO UInt64
@[extern "el2_enable_dit"]               private opaque extEnableDit : BaseIO UInt64
@[extern "el2_dcache_clean_range"]       private opaque extDcacheClean (pa sz : UInt64) : BaseIO Unit
@[extern "el2_dcache_civac_range"]       private opaque extDcacheCivac (pa sz : UInt64) : BaseIO Unit
@[extern "el2_dcache_cvau_range"]        private opaque extDcacheCvau  (pa sz : UInt64) : BaseIO Unit
@[extern "el2_memzero_fast"]             private opaque extMemzeroFast (pa len : UInt64) : BaseIO Unit
@[extern "el2_memcpy_fast"]              private opaque extMemcpyFast  (dst src len : UInt64) : BaseIO Unit
@[extern "el2_fnv1a64_fast"]             private opaque extFnv1a64Fast (pa len : UInt64) : BaseIO UInt64
@[extern "el2_sha256_blocks_fast"]       private opaque extSha256BlocksFast (workPa blkPa numBlocks kBase : UInt64) : BaseIO Unit
@[extern "el2_debayer_raw10_304x228"]    private opaque extDebayerRaw10Fast  (cfgPa : UInt64) : BaseIO Unit
@[extern "el2_ic_iallu"]                 private opaque extIcIallu   : BaseIO Unit
@[extern "el2_enable_mmu_caches"]        private opaque extEnableMmuCaches (l1 tcr : UInt64) : BaseIO Unit
@[extern "el2_install_stage2"]           private opaque extInstallStage2   (vttbr vtcr : UInt64) : BaseIO Unit
@[extern "el2_tlbi_vmid"]                private opaque extTlbiVmid  (vttbr : UInt64) : BaseIO Unit
@[extern "el2_hyp_lock"]                 private opaque extHypLock   : BaseIO Unit
@[extern "el2_hyp_unlock"]               private opaque extHypUnlock : BaseIO Unit
@[extern "el2_vcpu_try_wake"]            private opaque extVcpuTryWake (vcpuPa : UInt64) : BaseIO UInt64
@[extern "el2_secondary_entry_pa"]       private opaque extSecondaryEntryPa : BaseIO UInt64
@[extern "el2_psci_system_off"]          private opaque extPsciOff   : BaseIO Unit
@[extern "el2_wfi_wait"]                 private opaque extWfiWait   : BaseIO Unit
@[extern "el2_irq_mask"]                 private opaque extIrqMask   : BaseIO Unit
@[extern "el2_irq_unmask"]               private opaque extIrqUnmask : BaseIO Unit
@[extern "el2_fatal_halt"]               private opaque extFatalHalt : BaseIO Unit
@[extern "el2_call_el1"]                 private opaque extCallEl1   (ctx entry sp a0 a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "el2_call_vcpu"]                private opaque extCallVcpu  (ctx vcpu : UInt64) : BaseIO UInt64
@[extern "el2_return_from_el1"]          private opaque extReturnEl1 (ctx retVal : UInt64) : BaseIO Unit

@[extern "initialize_silo_SiloEl2_Core"] private opaque initSiloEl2Core (builtin : UInt8) : IO Unit
@[extern "silo_el2_lean_main"]           private opaque callLeanMain    (fdtPa runtimeBase : UInt64) : BaseIO Unit
@[extern "silo_el2_lean_trap"]           private opaque callLeanTrap    (tf esr far : UInt64) : BaseIO Unit
@[extern "silo_el2_apply_guest_wx"]      private opaque callApplyGuestWx (entry : UInt64) : BaseIO Unit
@[extern "silo_el2_lean_irq"]            private opaque callLeanIrq      (tf intid : UInt64) : BaseIO Unit
@[extern "silo_el2_secondary_init"]      private opaque callSecondaryInit (cpuId : UInt64) : BaseIO Unit
@[extern "silo_el2_secondary_schedule"]  private opaque callSecondarySched (cpuId : UInt64) : BaseIO UInt64

/-! ## 1. Strict-Alignment-Safe Bare Libc (`memcpy`, `memmove`, `memset`, `memcmp`, `strlen`) -/

private partial def memcpyBack (dst src i : UInt64) : BaseIO Unit := do
  if i > 0 then
    let im1 := i - 1
    hwWr8 (dst + im1) (← hwRd8 (src + im1))
    memcpyBack dst src im1

@[export memcpy]
def bareMemcpy (dst src count : UInt64) : BaseIO UInt64 := do
  extMemcpyFast dst src count
  pure dst

@[export memmove]
def bareMemmove (dst src count : UInt64) : BaseIO UInt64 := do
  if dst == src || count == 0 then return dst
  if dst < src || (dst - src >= count) then
    let _ ← bareMemcpy dst src count
  else
    memcpyBack dst src count
  pure dst

private partial def memsetWords (dst rep count i : UInt64) : BaseIO UInt64 := do
  if i + 8 <= count then
    hwWr64 (dst + i) rep
    memsetWords dst rep count (i + 8)
  else
    pure i

private partial def memsetBytes (dst : UInt64) (b : UInt8) (count i : UInt64) : BaseIO Unit := do
  if i < count then
    hwWr8 (dst + i) b
    memsetBytes dst b count (i + 1)

@[export memset]
def bareMemset (dst : UInt64) (byte : UInt32) (count : UInt64) : BaseIO UInt64 := do
  let b : UInt8 := byte.toUInt8
  if b == 0 && count >= 64 then
    extMemzeroFast dst count
  else
    let rep : UInt64 := b.toUInt64 * 0x0101010101010101
    let i8 ←
      if (dst &&& 7) == 0 then memsetWords dst rep count 0
      else pure 0
    memsetBytes dst b count i8
  pure dst

private partial def memcmpLoop (l r count i : UInt64) : BaseIO UInt32 := do
  if i < count then
    let bl ← hwRd8 (l + i)
    let br ← hwRd8 (r + i)
    if bl != br then
      pure (if bl < br then 0xFFFFFFFF else 1)
    else
      memcmpLoop l r count (i + 1)
  else
    pure 0

@[export memcmp]
def bareMemcmp (l r count : UInt64) : BaseIO UInt32 :=
  memcmpLoop l r count 0

private partial def strlenLoop (s i : UInt64) : BaseIO UInt64 := do
  if (← hwRd8 (s + i)) != 0 then strlenLoop s (i + 1) else pure i

@[export strlen]
def bareStrlen (s : UInt64) : BaseIO UInt64 :=
  strlenLoop s 0

/-! ## 2. Mini/Alloc Platform Heap & Live/Peak Telemetry -/

@[export silo_plat_heap]
def siloPlatHeap (outSizePtr : UInt64) : BaseIO UInt64 := do
  let fdtPa ← hwRd64 (← hwSymAddr "g_boot_fdt_pa")
  if fdtPa >= 0x80000000 then
    -- Real Tensor G4 hardware: dedicate a 64 MiB DRAM heap above Stage-2 arena (0x98000000..0xA0000000)
    -- AND above ServiceManager VMID 2..6 + hwFbBackBase (0xA0000000..0xA3000000) and below initrd (0xB0000000),
    -- dodging fdtPa if ABL ever placed the DTB inside [0xA4000000, 0xA8000000).
    let heapBase : UInt64 :=
      if fdtPa >= 0xA4000000 && fdtPa < 0xA8000000 then 0xA8000000 else 0xA4000000
    hwWr64 outSizePtr 0x04000000
    pure heapBase
  else
    hwWr64 outSizePtr 4194304
    hwSymAddr "g_el2_heap"

@[inline] private def miniClassBytes (cls : UInt64) : UInt64 :=
  if cls < 257 then cls <<< 4 else (1 : UInt64) <<< (13 + (cls - 257))

@[export rt_malloc]
def rtMalloc (sz : UInt64) : BaseIO UInt64 := do
  let ptr ← miniRtMalloc sz
  if ptr == 0 then
    hwTrap
    return 0
  let cls ← hwRd64 (ptr - 16)
  let bsz := miniClassBytes cls
  let liveAddr ← hwSymAddr "g_el2_heap_live"
  let peakAddr ← hwSymAddr "g_el2_heap_peak"
  let live := (← hwRd64 liveAddr) + bsz
  hwWr64 liveAddr live
  let peak ← hwRd64 peakAddr
  if live > peak then hwWr64 peakAddr live
  pure ptr

@[export rt_free]
def rtFree (ptr : UInt64) : BaseIO Unit := do
  if ptr == 0 then return ()
  let cls ← hwRd64 (ptr - 16)
  let bsz := miniClassBytes cls
  let liveAddr ← hwSymAddr "g_el2_heap_live"
  let live ← hwRd64 liveAddr
  hwWr64 liveAddr (if live >= bsz then live - bsz else 0)
  miniRtFree ptr

@[export ln_uk_heap_live_bytes]
def heapLiveBytes : BaseIO UInt64 := do hwRd64 (← hwSymAddr "g_el2_heap_live")

@[export ln_uk_heap_peak_bytes]
def heapPeakBytes : BaseIO UInt64 := do hwRd64 (← hwSymAddr "g_el2_heap_peak")

@[export ln_uk_heap_init]
def heapInit (_start _end : UInt64) : BaseIO Unit := pure ()

@[export ln_uk_alloc_bytes]
def ukAllocBytes (sz : UInt64) : BaseIO UInt64 := rtMalloc sz

@[export ln_uk_free_bytes]
def ukFreeBytes (ptr _sz : UInt64) : BaseIO Unit := rtFree ptr

/-! ## 3. Bare-Metal Unconditional Fatal Halt / Panic Traps -/

private partial def haltForever : BaseIO Unit := do
  extFatalHalt
  hwWfe
  haltForever

/-- Drains memory barriers and executes `brk #0` (`hwTrap`) so ALL runtime panics/OOMs
    vector through `el2_curr_sync -> el2_unexpected_vec -> CrashDump` (and auto-reboot
    to Fastboot, or jump straight to zero-alloc `el2_emergency_fastboot` on `el2_in_panic >= 2`). -/
private def fatalHalt : BaseIO Unit := do
  hwDsb
  hwIsb
  hwTrap
  extFatalHalt
  haltForever

@[export rt_stop]
def rtStop (_msg : UInt64) : BaseIO Unit := fatalHalt

@[export lean_internal_panic]
def internalPanic (_msg : UInt64) : BaseIO Unit := fatalHalt

@[export lean_internal_panic_out_of_memory]
def internalPanicOom : BaseIO Unit := fatalHalt

@[export lean_internal_panic_overflow]
def internalPanicOvf : BaseIO Unit := fatalHalt

@[export lean_internal_panic_unreachable]
def internalPanicUnreach : BaseIO UInt64 := do fatalHalt; pure 0

@[export lean_byte_array_get_panic]
def byteArrayGetPanic : BaseIO UInt8 := do fatalHalt; pure 0

@[export lean_byte_array_set_panic]
def byteArraySetPanic (a : UInt64) : BaseIO UInt64 := do fatalHalt; pure a

@[export lean_array_get_borrowed_panic]
def arrayGetBorrowedPanic (defVal : UInt64) : BaseIO UInt64 := do fatalHalt; pure defVal

/-! ## 4. Volatile MMIO, Bulk Physical RAM, Hash & Barriers -/

@[export el2_hal_rd8]  def halRd8  (pa : UInt64) : BaseIO UInt8  := hwRd8 pa
@[export el2_hal_rd16] def halRd16 (pa : UInt64) : BaseIO UInt16 := hwRd16 pa
@[export el2_hal_rd32] def halRd32 (pa : UInt64) : BaseIO UInt32 := hwRd32 pa
@[export el2_hal_rd64] def halRd64 (pa : UInt64) : BaseIO UInt64 := hwRd64 pa
@[export el2_hal_wr8]  def halWr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := hwWr8 pa v
@[export el2_hal_wr16] def halWr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := hwWr16 pa v
@[export el2_hal_wr32] def halWr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := hwWr32 pa v
@[export el2_hal_wr64] def halWr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := hwWr64 pa v

@[export el2_hal_read_bytes]
def halReadBytes (pa : UInt64) (len : UInt32) : BaseIO UInt64 := do
  let len64 := len.toUInt64
  let arr ← allocSArrayPtr 1 len64 len64
  extMemcpyFast (arr + 24) pa len64
  pure arr

@[export el2_hal_write_bytes]
def halWriteBytes (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit := do
  let sz ← hwRd64 (baPtr + 8)
  let o64 := off.toUInt64
  let l64 := len.toUInt64
  if o64 <= sz && l64 <= sz - o64 then
    extMemcpyFast pa (baPtr + 24 + o64) l64

@[export el2_hal_memzero]
def halMemzero (pa len : UInt64) : BaseIO Unit :=
  extMemzeroFast pa len

@[export el2_hal_memmove]
def halMemmove (dst src len : UInt64) : BaseIO Unit := do
  let _ ← bareMemmove dst src len

@[export el2_hal_fnv1a64]
def halFnv1a64 (pa len : UInt64) : BaseIO UInt64 :=
  extFnv1a64Fast pa len

@[export el2_hal_sha256_blocks]
def halSha256Blocks (workPa blkPa numBlocks : UInt64) : BaseIO Unit := do
  if numBlocks == 0 then return ()
  let kBase ← hwSymAddr "g_sha256_k"
  extSha256BlocksFast workPa blkPa numBlocks kBase

@[export el2_hal_debayer_raw10_fast]
def halDebayerRaw10Fast (cfgPa : UInt64) : BaseIO Unit :=
  extDebayerRaw10Fast cfgPa

@[export el2_hal_dmb]      def halDmb    : BaseIO Unit := hwDmb
@[export el2_hal_dsb_isb]  def halDsbIsb : BaseIO Unit := do hwDsb; hwIsb
@[export el2_hal_ic_iallu] def halIcIallu : BaseIO Unit := extIcIallu

/-! ## 5. Hardware System Registers (Reads & Writes) -/

@[export el2_hal_cntpct]     def halCntpct    : BaseIO UInt64 := hwMrs 0x5F01
@[export el2_hal_cntfrq]     def halCntfrq    : BaseIO UInt64 := do
  let v ← hwMrs 0x5F00
  pure (if v != 0 then v else 24576000)
@[export el2_hal_mmfr0]      def halMmfr0     : BaseIO UInt64 := hwMrs 0x4038
@[export el2_hal_pfr0]       def halPfr0      : BaseIO UInt64 := hwMrs 0x4020
@[export el2_hal_mpidr]      def halMpidr     : BaseIO UInt64 := hwMrs 0x4005
@[export el2_hal_current_el] def halCurrentEl : BaseIO UInt64 := do pure (((← hwMrs 0x4212) >>> 2) &&& 3)
@[export el2_hal_cpu_id]     def halCpuId     : BaseIO UInt64 := do pure ((← hwMrs 0x6682) &&& 3)

@[export el2_hal_rd_vttbr]      def halRdVttbr     : BaseIO UInt64 := hwMrs 0x6108
@[export el2_hal_rd_cptr]       def halRdCptr      : BaseIO UInt64 := hwMrs 0x608a
@[export el2_hal_rd_cpacr]      def halRdCpacr     : BaseIO UInt64 := hwMrs 0x4082
@[export el2_hal_rd_sctlr1]     def halRdSctlr1    : BaseIO UInt64 := hwMrs 0x4080
@[export el2_hal_rd_hcr]        def halRdHcr       : BaseIO UInt64 := hwMrs 0x6088
@[export el2_hal_rd_sp_el0]     def halRdSpEl0     : BaseIO UInt64 := hwMrs 0x4208
@[export el2_hal_rd_tpidr1]     def halRdTpidr1    : BaseIO UInt64 := hwMrs 0x4684
@[export el2_hal_rd_vbar1]      def halRdVbar1     : BaseIO UInt64 := hwMrs 0x4600
@[export el2_hal_rd_elr1]       def halRdElr1      : BaseIO UInt64 := hwMrs 0x4201
@[export el2_hal_rd_spsr1]      def halRdSpsr1     : BaseIO UInt64 := hwMrs 0x4200
@[export el2_hal_rd_tpidr0]     def halRdTpidr0    : BaseIO UInt64 := hwMrs 0x5e82
@[export el2_hal_rd_icc_sre2]   def halRdIccSre2   : BaseIO UInt64 := hwMrs 0x664d
@[export el2_hal_rd_icc_iar1]   def halRdIccIar1   : BaseIO UInt64 := hwMrs 0x4660
@[export el2_hal_rd_ich_vtr]    def halRdIchVtr    : BaseIO UInt64 := hwMrs 0x6659
@[export el2_hal_rd_ich_vmcr]   def halRdIchVmcr   : BaseIO UInt64 := hwMrs 0x665f
@[export el2_hal_rd_ich_lr0]    def halRdIchLr0    : BaseIO UInt64 := hwMrs 0x6660
@[export el2_hal_rd_ich_lr1]    def halRdIchLr1    : BaseIO UInt64 := hwMrs 0x6661
@[export el2_hal_rd_ich_lr2]    def halRdIchLr2    : BaseIO UInt64 := hwMrs 0x6662
@[export el2_hal_rd_ich_lr3]    def halRdIchLr3    : BaseIO UInt64 := hwMrs 0x6663
@[export el2_hal_rd_cnthp_tval] def halRdCnthpTval : BaseIO UInt64 := hwMrs 0x6710
@[export el2_hal_rd_cnthp_ctl]  def halRdCnthpCtl  : BaseIO UInt64 := hwMrs 0x6711

@[export el2_hal_wr_vttbr]       def halWrVttbr      (v : UInt64) : BaseIO Unit := do hwMsr 0x6108 v; hwIsb
@[export el2_hal_wr_cptr]        def halWrCptr       (v : UInt64) : BaseIO Unit := do hwMsr 0x608a v; hwIsb
@[export el2_hal_wr_cpacr]       def halWrCpacr      (v : UInt64) : BaseIO Unit := do hwMsr 0x4082 v; hwIsb
@[export el2_hal_wr_sctlr1]      def halWrSctlr1     (v : UInt64) : BaseIO Unit := do hwMsr 0x4080 v; hwIsb
@[export el2_hal_wr_hcr]         def halWrHcr        (v : UInt64) : BaseIO Unit := do hwMsr 0x6088 v; hwIsb
@[export el2_hal_wr_sp_el0]      def halWrSpEl0      (v : UInt64) : BaseIO Unit := do hwMsr 0x4208 v; hwIsb
@[export el2_hal_wr_tpidr1]      def halWrTpidr1     (v : UInt64) : BaseIO Unit := do hwMsr 0x4684 v; hwIsb
@[export el2_hal_wr_vbar1]       def halWrVbar1      (v : UInt64) : BaseIO Unit := do hwMsr 0x4600 v; hwIsb
@[export el2_hal_wr_elr1]        def halWrElr1       (v : UInt64) : BaseIO Unit := do hwMsr 0x4201 v; hwIsb
@[export el2_hal_wr_spsr1]       def halWrSpsr1      (v : UInt64) : BaseIO Unit := do hwMsr 0x4200 v; hwIsb
@[export el2_hal_wr_tpidr0]      def halWrTpidr0     (v : UInt64) : BaseIO Unit := do hwMsr 0x5e82 v; hwIsb
@[export el2_hal_wr_icc_sre2]    def halWrIccSre2    (v : UInt64) : BaseIO Unit := do hwMsr 0x664d v; hwIsb
@[export el2_hal_wr_icc_sre1]    def halWrIccSre1    (v : UInt64) : BaseIO Unit := do hwMsr 0x4665 v; hwIsb
@[export el2_hal_wr_icc_pmr1]    def halWrIccPmr1    (v : UInt64) : BaseIO Unit := do hwMsr 0x4230 v; hwIsb
@[export el2_hal_wr_icc_bpr1]    def halWrIccBpr1    (v : UInt64) : BaseIO Unit := do hwMsr 0x4663 v; hwIsb
@[export el2_hal_wr_icc_ctlr1]   def halWrIccCtlr1   (v : UInt64) : BaseIO Unit := do hwMsr 0x4664 v; hwIsb
@[export el2_hal_wr_icc_igrpen1] def halWrIccIgrpen1 (v : UInt64) : BaseIO Unit := do hwMsr 0x4667 v; hwIsb
@[export el2_hal_wr_icc_eoir1]   def halWrIccEoir1   (v : UInt64) : BaseIO Unit := do hwMsr 0x4661 v; hwIsb
@[export el2_hal_wr_icc_sgi1r]   def halWrIccSgi1r   (v : UInt64) : BaseIO Unit := do hwDsb; hwMsr 0x465d v; hwIsb
@[export el2_hal_wr_ich_hcr]     def halWrIchHcr     (v : UInt64) : BaseIO Unit := do hwMsr 0x6658 v; hwIsb
@[export el2_hal_wr_ich_vmcr]    def halWrIchVmcr    (v : UInt64) : BaseIO Unit := do hwMsr 0x665f v; hwIsb
@[export el2_hal_wr_ich_lr0]     def halWrIchLr0     (v : UInt64) : BaseIO Unit := do hwMsr 0x6660 v; hwIsb
@[export el2_hal_wr_ich_lr1]     def halWrIchLr1     (v : UInt64) : BaseIO Unit := do hwMsr 0x6661 v; hwIsb
@[export el2_hal_wr_ich_lr2]     def halWrIchLr2     (v : UInt64) : BaseIO Unit := do hwMsr 0x6662 v; hwIsb
@[export el2_hal_wr_ich_lr3]     def halWrIchLr3     (v : UInt64) : BaseIO Unit := do hwMsr 0x6663 v; hwIsb
@[export el2_hal_wr_cnthp_tval]  def halWrCnthpTval  (v : UInt64) : BaseIO Unit := do hwMsr 0x6710 v; hwIsb
@[export el2_hal_wr_cnthp_ctl]   def halWrCnthpCtl   (v : UInt64) : BaseIO Unit := do hwMsr 0x6711 v; hwIsb

/-! ## 6. Static Pool PA Getters, `pixel_boot.S` Thin Wrappers & Global State -/

@[export el2_hal_mmu_l1_pa]       def halMmuL1Pa       : BaseIO UInt64 := hwSymAddr "g_el2_mmu_l1"
@[export el2_hal_mmu_l2_gb3_pa]   def halMmuL2Gb3Pa    : BaseIO UInt64 := hwSymAddr "g_el2_mmu_l2_gb3"
@[export el2_hal_s2_l1_pa]        def halS2L1Pa        : BaseIO UInt64 := hwSymAddr "g_s2_l1_pool"
@[export el2_hal_s2_l2_pa]        def halS2L2Pa        : BaseIO UInt64 := hwSymAddr "g_s2_l2_pool"
@[export el2_hal_s2_l1_base_pa]   def halS2L1BasePa    : BaseIO UInt64 := hwSymAddr "g_s2_l1_pool"
@[export el2_hal_s2_l2_pool_pa]   def halS2L2PoolPa    : BaseIO UInt64 := hwSymAddr "g_s2_l2_pool"
@[export el2_hal_s2_l3_pool_pa]   def halS2L3PoolPa    : BaseIO UInt64 := hwSymAddr "g_s2_l3_pool"
@[export el2_hal_vcpu_ctx_pa]     def halVcpuCtxPa     : BaseIO UInt64 := hwSymAddr "g_el2_vcpu_ctx"
@[export el2_hal_vcpu_ctx_stride] def halVcpuCtxStride : BaseIO UInt64 := pure 480
@[export el2_hal_scratch_pa]      def halScratchPa     : BaseIO UInt64 := hwSymAddr "g_el2_scratch"
@[export el2_hal_usb_dma_pa]      def halUsbDmaPa      : BaseIO UInt64 := hwSymAddr "g_usb_dma_arena"
@[export el2_hal_heap_live]       def halHeapLive      : BaseIO UInt64 := heapLiveBytes
@[export el2_hal_heap_peak]       def halHeapPeak      : BaseIO UInt64 := heapPeakBytes

@[export el2_hal_smc4]               def halSmc4 (fid a1 a2 a3 : UInt64) : BaseIO UInt64 := extSmc4Raw fid a1 a2 a3
@[export el2_hal_probe_rd32]         def halProbeRd32 (pa : UInt64) : BaseIO UInt32 := extProbeRd32 pa
@[export el2_hal_probe_wr32]         def halProbeWr32 (pa : UInt64) (v : UInt32) : BaseIO UInt32 := extProbeWr32 pa v
@[export el2_hal_psci_call]          def halPsciCall (fid a1 a2 a3 useHvc : UInt64) : BaseIO UInt64 := extPsciCall fid a1 a2 a3 useHvc
@[export el2_hal_read_isar2]         def halReadIsar2 : BaseIO UInt64 := extReadIsar2
@[export el2_hal_read_icc_sre_el2]   def halReadIccSre2 : BaseIO UInt64 := extReadIccSre2
@[export el2_hal_enable_dit]         def halEnableDit : BaseIO UInt64 := extEnableDit
@[export el2_hal_dcache_clean]       def halDcacheClean (pa sz : UInt64) : BaseIO Unit := extDcacheClean pa sz
@[export el2_hal_dcache_civac]       def halDcacheCivac (pa sz : UInt64) : BaseIO Unit := extDcacheCivac pa sz
@[export el2_hal_dcache_cvau]        def halDcacheCvau  (pa sz : UInt64) : BaseIO Unit := extDcacheCvau  pa sz
@[export el2_hal_tlbi_vmid]          def halTlbiVmid (vttbr : UInt64) : BaseIO Unit := extTlbiVmid vttbr
@[export el2_hal_hyp_lock]           def halHypLock   : BaseIO Unit := extHypLock
@[export el2_hal_hyp_unlock]         def halHypUnlock : BaseIO Unit := extHypUnlock
@[export el2_hal_secondary_entry_pa] def halSecondaryEntryPa : BaseIO UInt64 := extSecondaryEntryPa
@[export el2_hal_psci_off]           def halPsciOff   : BaseIO Unit := do extPsciOff; hwTrap

@[inline] private def loadAcq (addr : UInt64) : BaseIO UInt64 := do
  let v ← hwRd64 addr
  hwDmb
  pure v

@[inline] private def retCtxForCpu (cpu : UInt64) : BaseIO UInt64 := do
  pure ((← hwSymAddr "g_el1_ret_ctx") + (cpu &&& 3) * 112)

@[export el2_hal_ret_ctx_active]
def halRetCtxActive : BaseIO UInt64 := do
  let ctx ← retCtxForCpu (← hwMrs 0x6682)
  hwRd64 (ctx + 104)

@[export el2_hal_enable_mmu]
def halEnableMmu (l1Pa tcr : UInt64) : BaseIO Unit := do
  let l1Addr ← hwSymAddr "g_sec_mmu_l1_pa"
  let tcrAddr ← hwSymAddr "g_sec_tcr_el2"
  let l2Gb3Pa ← hwSymAddr "g_el2_mmu_l2_gb3"
  hwWr64 l1Addr l1Pa
  hwWr64 tcrAddr tcr
  extDcacheClean l1Addr 64
  extDcacheClean tcrAddr 64
  extDcacheClean l1Pa 4096
  extDcacheClean l2Gb3Pa 4096
  extEnableMmuCaches l1Pa tcr

@[export el2_hal_install_stage2]
def halInstallStage2 (vttbr vtcr : UInt64) : BaseIO Unit := do
  let vtcrAddr ← hwSymAddr "g_sec_vtcr_el2"
  hwWr64 vtcrAddr vtcr
  extDcacheClean vtcrAddr 64
  extInstallStage2 vttbr vtcr

@[export el2_hal_smp_set_enabled]
def halSmpSetEnabled (en : UInt64) : BaseIO Unit := do
  let smpAddr ← hwSymAddr "g_smp_enabled"
  let prev ← loadAcq smpAddr
  if en != 0 && prev == 0 then
    extHypLock
    hwDmb
    hwWr64 smpAddr 1
    hwDmb
    extDcacheClean smpAddr 64
  else if en == 0 && prev != 0 then
    hwDmb
    hwWr64 smpAddr 0
    hwDmb
    extHypUnlock

@[export el2_hal_smp_is_enabled]
def halSmpIsEnabled : BaseIO UInt64 := do
  loadAcq (← hwSymAddr "g_smp_enabled")

@[export el2_hal_cpu_online]
def halCpuOnline (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_cpu_online") + ((cpu &&& 3) <<< 3))

@[export el2_hal_timer_irq_count]
def halTimerIrqCount (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_timer_irq_count") + ((cpu &&& 3) <<< 3))

@[export el2_hal_reset_timer_irq_count]
def halResetTimerIrqCount (cpu : UInt64) : BaseIO Unit := do
  let off := (cpu &&& 3) <<< 3
  hwDmb
  hwWr64 ((← hwSymAddr "g_timer_irq_count") + off) 0
  hwWr64 ((← hwSymAddr "g_curr_irq_fired") + off) 0
  hwDmb

@[export el2_hal_curr_irq_fired]
def halCurrIrqFired (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_curr_irq_fired") + ((cpu &&& 3) <<< 3))

@[export el2_hal_hyp_lock_acq]
def halHypLockAcq (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_hyp_lock_stats") + ((cpu &&& 3) <<< 6))

@[export el2_hal_hyp_lock_contend]
def halHypLockContend (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_hyp_lock_stats") + ((cpu &&& 3) <<< 6) + 8)

@[export el2_hal_hyp_lock_wait_ticks]
def halHypLockWaitTicks (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_hyp_lock_stats") + ((cpu &&& 3) <<< 6) + 16)

@[export el2_hal_fast_hvc_count]
def halFastHvcCount (cpu : UInt64) : BaseIO UInt64 := do
  loadAcq ((← hwSymAddr "g_hyp_lock_stats") + ((cpu &&& 3) <<< 6) + 24)

@[export el2_hal_reset_hyp_lock_stats]
def halResetHypLockStats : BaseIO Unit := do
  hwDmb
  extMemzeroFast (← hwSymAddr "g_hyp_lock_stats") 256
  hwDmb

@[export el2_hal_fast_set_live_smp]
def halFastSetLiveSmp (en : UInt64) : BaseIO Unit := do
  hwDmb
  hwWr64 (← hwSymAddr "g_fast_live_smp") (if en != 0 then 1 else 0)
  hwDmb

@[export el2_hal_fast_set_svc_mask]
def halFastSetSvcMask (mask : UInt64) : BaseIO Unit := do
  hwDmb
  hwWr64 (← hwSymAddr "g_fast_svc_mask") (mask &&& 0x1F)
  hwDmb

@[export el2_hal_fast_db_set_kill_switch]
def halFastDbSetKillSwitch (ks : UInt64) : BaseIO Unit := do
  let cfg ← hwSymAddr "g_fast_db_cfg"
  let v : UInt64 := if ks != 0 then 1 else 0
  hwDmb
  if v != 0 then hwWr64 cfg 0
  hwWr64 (cfg + 8) v
  hwDmb

@[export el2_hal_fast_db_set_vmid_masks]
def halFastDbSetVmidMasks (wifiMask modemMask : UInt64) : BaseIO Unit := do
  let cfg ← hwSymAddr "g_fast_db_cfg"
  hwDmb
  hwWr64 (cfg + 16) modemMask
  hwWr64 (cfg + 32) wifiMask
  hwDmb

@[export el2_hal_fast_db_arm_modem]
def halFastDbArmModem (armed dbPa : UInt64) : BaseIO Unit := do
  let cfg ← hwSymAddr "g_fast_db_cfg"
  hwDmb
  if armed != 0 && dbPa != 0 then
    hwWr64 (cfg + 24) dbPa
    hwDmb
    hwWr64 cfg 1
  else
    hwWr64 cfg 0
  hwDmb

@[export el2_hal_call_el1]
def halCallEl1 (entry sp a0 a1 a2 a3 : UInt64) : BaseIO UInt64 := do
  callApplyGuestWx entry
  let ctx ← retCtxForCpu (← hwMrs 0x6682)
  extCallEl1 ctx entry sp a0 a1 a2 a3

@[export el2_hal_return_el1]
def halReturnEl1 (retVal : UInt64) : BaseIO Unit := do
  let ctx ← retCtxForCpu (← hwMrs 0x6682)
  if (← hwRd64 (ctx + 104)) != 0 then
    extReturnEl1 ctx retVal

@[export el2_hal_call_vcpu]
def halCallVcpu (slot : UInt64) : BaseIO UInt64 := do
  let ctx ← retCtxForCpu (← hwMrs 0x6682)
  let vcpu := (← hwSymAddr "g_el2_vcpu_ctx") + (slot &&& 7) * 480
  extCallVcpu ctx vcpu

@[export el2_hal_return_vcpu]
def halReturnVcpu (retVal : UInt64) : BaseIO Unit := do
  let ctx ← retCtxForCpu (← hwMrs 0x6682)
  if (← hwRd64 (ctx + 104)) != 0 then
    extReturnEl1 ctx retVal

@[export el2_hal_kexec_jump]
def halKexecJump (srcPa dstPa imgLen fdtPa cleanLen : UInt64) : BaseIO Unit := do
  let tsrc ← hwSymAddr "el2_kexec_trampoline"
  let tend ← hwSymAddr "el2_kexec_trampoline_end"
  let tsz := tend - tsrc
  let tdst : UInt64 := 0x87410000
  extMemcpyFast tdst tsrc tsz
  extDcacheCivac srcPa ((imgLen + 63) &&& 0xFFFFFFFFFFFFFFC0)
  extDcacheCivac 0x87400000 4096
  extDcacheCivac tdst 4096
  extIcIallu
  let _ ← hwCall5 tdst srcPa dstPa ((imgLen + 7) &&& 0xFFFFFFFFFFFFFFF8) fdtPa cleanLen
  hwTrap

/-! ## 7. Weak Fallback Hooks (marked `STB_WEAK` via `__ls_weak_syms`) -/

@[export silo_el2_apply_guest_wx]     def weakApplyGuestWx   (_entryPa : UInt64) : BaseIO Unit := pure ()
@[export silo_el2_lean_irq]           def weakLeanIrq        (_tfPa _intid : UInt64) : BaseIO Unit := pure ()
@[export silo_el2_secondary_init]     def weakSecondaryInit  (_cpuId : UInt64) : BaseIO Unit := pure ()
@[export silo_el2_secondary_schedule] def weakSecondarySched (_cpuId : UInt64) : BaseIO UInt64 := pure 0xFFFFFFFFFFFFFFFE

/-! ## 8. The 6 `pixel_boot.S` Entry Trampolines -/

private partial def fillL1RamLoop (l1Pa i : UInt64) : BaseIO Unit := do
  if i < 20 then
    hwWr64 (l1Pa + (i <<< 3)) ((i <<< 30) ||| 0x0000000000000705)
    fillL1RamLoop l1Pa (i + 1)

private partial def fillL2Gb3Loop (l2Pa j : UInt64) : BaseIO Unit := do
  if j < 512 then
    let pa := (0xC0000000 : UInt64) + (j <<< 21)
    let desc :=
      if (pa >= 0xE8000000 && pa < 0xEB000000) || pa == 0xF6200000 then
        pa ||| 0x0040000000000609
      else
        pa ||| 0x0000000000000705
    hwWr64 (l2Pa + (j <<< 3)) desc
    fillL2Gb3Loop l2Pa (j + 1)

/-- Enable EL2 identity MMU + I/D caches BEFORE `initialize_silo_SiloEl2_Core`.
    Required on real ARMv9.2 silicon (Tensor G4): `lean-silicon` MiniRt emits ARMv8.1 LSE
    atomics (`ldaddal`/`swpal`) during module init, which fault on Device-nGnRnE (MMU off). -/
private def initEarlyEl2Mmu (isQemuVirt : Bool) : BaseIO Unit := do
  let l1Pa ← hwSymAddr "g_el2_mmu_l1"
  let l2Gb3Pa ← hwSymAddr "g_el2_mmu_l2_gb3"
  let _ ← memsetWords l1Pa 0 4096 0
  hwWr64 l1Pa 0x0040000000000401
  fillL1RamLoop l1Pa 1
  if !isQemuVirt then
    hwWr64 (l1Pa + 8) ((0x40000000 : UInt64) ||| 0x0000000000000401)
    fillL2Gb3Loop l2Gb3Pa 0
    hwWr64 (l1Pa + 24) (l2Gb3Pa ||| 0x3)
  let mmfr0 ← hwMrs 0x4038
  let pa0 := mmfr0 &&& 0x7
  let paRange := if pa0 > 5 then 5 else pa0
  let tcr := (0x80803519 : UInt64) ||| (paRange <<< 16)
  halEnableMmu l1Pa tcr

@[inline] private def encodeSgi1r0 (mp : UInt64) : UInt64 :=
  let aff0 := mp &&& 0xF
  let aff1 := (mp >>> 8) &&& 0xFF
  let aff2 := (mp >>> 16) &&& 0xFF
  let aff3 := (mp >>> 32) &&& 0xFF
  (aff3 <<< 48) ||| (aff2 <<< 32) ||| (aff1 <<< 16) ||| ((1 : UInt64) <<< aff0)

@[inline] private def incFastHvc : BaseIO Unit := do
  let cpu ← halCpuId
  let p := (← hwSymAddr "g_hyp_lock_stats") + (cpu <<< 6) + 24
  hwWr64 p ((← hwRd64 p) + 1)

/-- Zero-allocation, lock-free fast-path HVC dispatcher invoked BEFORE `el2_hyp_lock`.
    Touches ZERO Lean heap/RC state and enforces strict VMID/capability/kill-switch gates. -/
private def tryFastHvc (tf esr : UInt64) : BaseIO Bool := do
  let ec := (esr >>> 26) &&& 0x3F
  if ec != 0x16 then return false
  let op ← hwRd64 tf
  -- 1. HVC_NOP (0)
  if op == 0 then
    hwWr64 tf 0
    incFastHvc
    return true
  -- 2. Legacy demo HVCs (1..3) — unconditionally denied
  if op <= 3 then
    hwWr64 tf 0xFFFFFFFFFFFFFFFF
    incFastHvc
    return true
  -- 3. HVC_TIME_MS (9) — pure CNTPCT_EL0 / CNTFRQ_EL0
  if op == 9 then
    let cnt ← halCntpct
    let frq ← halCntfrq
    hwWr64 tf ((cnt * 1000) / frq)
    incFastHvc
    return true
  -- 4. HVC_FAST_STATUS (0x0207) — read-only non-secret SMP/VMID/kill-switch word
  if op == 0x0207 then
    let onBase ← hwSymAddr "g_cpu_online"
    let m1 : UInt64 := if (← loadAcq (onBase + 8)) != 0 then 2 else 0
    let m2 : UInt64 := if (← loadAcq (onBase + 16)) != 0 then 4 else 0
    let m3 : UInt64 := if (← loadAcq (onBase + 24)) != 0 then 8 else 0
    let curVmid := ((← halRdVttbr) >>> 48) &&& 0xFF
    let curCpu ← halCpuId
    let liveBit : UInt64 := if (← loadAcq (← hwSymAddr "g_fast_live_smp")) != 0 then 1 else 0
    let ksBit : UInt64 := if (← loadAcq ((← hwSymAddr "g_fast_db_cfg") + 8)) != 0 then 1 else 0
    let svcMask := (← loadAcq (← hwSymAddr "g_fast_svc_mask")) &&& 0x1F
    let word := ((1 : UInt64) ||| m1 ||| m2 ||| m3) ||| (curVmid <<< 4) ||| (curCpu <<< 12) |||
                (liveBit <<< 16) ||| (ksBit <<< 17) ||| (svcMask <<< 24)
    hwWr64 tf word
    incFastHvc
    return true
  -- 5. HVC_DOORBELL (0x0204) — cached-gate lock-free real-HW Modem PCIe0 AP2CP doorbell
  if op == 0x0204 then
    let devId ← hwRd64 (tf + 8)
    if devId == 0 then
      let cfg ← hwSymAddr "g_fast_db_cfg"
      if (← loadAcq cfg) != 0 then
        let ks ← loadAcq (cfg + 8)
        let vmask ← hwRd64 (cfg + 16)
        let dbPa ← hwRd64 (cfg + 24)
        let curVmid := ((← halRdVttbr) >>> 48) &&& 0xFF
        if ks == 0 && dbPa != 0 && curVmid < 64 && ((vmask >>> curVmid) &&& 1) != 0 then
          let a1 ← hwRd64 (tf + 16)
          let a2 ← hwRd64 (tf + 24)
          let dbVal : UInt32 :=
            if a1 != 0 then a1.toUInt32
            else if a2 != 0 then a2.toUInt32
            else 1
          hwWr32 dbPa dbVal
          hwDsb
          let rb ← hwRd32 dbPa
          if rb != 0xFFFFFFFF then
            hwWr64 tf 1
            incFastHvc
            return true
          else
            hwWr64 cfg 0
            hwDmb
    return false
  -- 6. HVC_IPC_NOTIFY (0x0206) — Live SMP lock-free inter-service wakeup (VMID 2..6 -> 2..6)
  if op == 0x0206 then
    if (← loadAcq (← hwSymAddr "g_fast_live_smp")) != 0 then
      let curVmid := ((← halRdVttbr) >>> 48) &&& 0xFF
      let target ← hwRd64 (tf + 8)
      if curVmid >= 2 && curVmid <= 6 && target >= 2 && target <= 6 then
        let svcMask ← loadAcq (← hwSymAddr "g_fast_svc_mask")
        let svcBit : UInt64 :=
          if target == 2 then 1
          else if target == 3 then 2
          else if target == 4 then 4
          else if target == 5 then 16
          else 8
        if (svcMask &&& svcBit) != 0 then
          let vcpuPa := (← hwSymAddr "g_el2_vcpu_ctx") + target * 480
          let slotVmid ← hwRd64 (vcpuPa + 0x120)
          if slotVmid == target then
            let woken ← extVcpuTryWake vcpuPa
            if woken != 0 then
              let onBase ← hwSymAddr "g_cpu_online"
              let pref : UInt64 := if target == 4 || target == 5 then 2 else if target == 6 then 3 else 1
              let tgtCore : UInt64 ←
                if pref != 1 && (← loadAcq (onBase + (pref <<< 3))) != 0 then pure pref else pure 1
              let curCpu ← halCpuId
              if tgtCore != curCpu && (← loadAcq (onBase + (tgtCore <<< 3))) != 0 then
                let sgi1r ← loadAcq ((← hwSymAddr "g_cpu_sgi1r") + (tgtCore <<< 3))
                if sgi1r != 0 then
                  halWrIccSgi1r sgi1r
            hwWr64 tf woken
            incFastHvc
            return true
    return false
  return false

@[export pixel_main]
def pixelMain (fdtPa runtimeBase : UInt64) : BaseIO Unit := do
  hwWr64 (← hwSymAddr "g_boot_fdt_pa") fdtPa
  hwWr64 (← hwSymAddr "g_cpu_sgi1r") (encodeSgi1r0 (← halMpidr))
  initEarlyEl2Mmu (fdtPa < 0x80000000)
  hwWr64 (← hwSymAddr "l_ByteArray_empty") (← hwSymAddr "g_empty_bytearray")
  let _ ← (initSiloEl2Core 1).toBaseIO
  callLeanMain fdtPa runtimeBase
  haltForever

@[export el2_handle_lower_sync]
def handleLowerSync (tf : UInt64) : BaseIO Unit := do
  let esr ← hwMrs 0x6290
  if ← tryFastHvc tf esr then return ()
  let far ← hwMrs 0x6300
  let smp ← loadAcq (← hwSymAddr "g_smp_enabled")
  if smp != 0 then extHypLock
  callLeanTrap tf esr far
  if smp != 0 then extHypUnlock

@[export el2_handle_lower_irq]
def handleLowerIrq (tf : UInt64) : BaseIO Unit := do
  let iar ← hwMrs 0x4660
  let intid := iar &&& 0xFFFFFF
  let cpu := (← hwMrs 0x6682) &&& 3
  if intid == 26 then
    hwMsr 0x6711 2
    hwIsb
    let cntAddr := (← hwSymAddr "g_timer_irq_count") + (cpu <<< 3)
    hwWr64 cntAddr ((← hwRd64 cntAddr) + 1)
    hwDmb
  if intid < 1020 then
    hwMsr 0x4661 iar
    hwIsb
    let smp ← loadAcq (← hwSymAddr "g_smp_enabled")
    if smp != 0 then extHypLock
    callLeanIrq tf intid
    if smp != 0 then extHypUnlock

@[export el2_hal_wdt_disarm]
def halWdtDisarm : BaseIO Unit := do
  if ((← hwMrs 0x6682) &&& 3) != 0 then return ()
  extIrqMask
  hwMsr 0x6711 2
  hwIsb
  hwWr64 (← hwSymAddr "g_core0_wdt_armed") 0
  hwDmb

@[export el2_hal_wdt_pet]
def halWdtPet (timeoutMs : UInt64) : BaseIO Unit := do
  if ((← hwMrs 0x6682) &&& 3) != 0 then return ()
  if timeoutMs == 0 then
    halWdtDisarm
    return ()
  let now ← hwMrs 0x6701
  let frq ← hwMrs 0x6700
  if frq == 0 then return ()
  let ticks := (frq * timeoutMs) / 1000
  if ticks == 0 then return ()
  extIrqMask
  hwMsr 0x6712 (now + ticks)
  hwMsr 0x6711 1
  hwIsb
  hwWr64 (← hwSymAddr "g_core0_wdt_epoch") now
  hwWr64 (← hwSymAddr "g_core0_wdt_armed") 1
  hwDmb
  extIrqUnmask

@[export el2_hal_wdt_extend_if_busy]
def halWdtExtendIfBusy : BaseIO Unit := do
  if ((← hwMrs 0x6682) &&& 3) != 0 then return ()
  if (← hwRd64 (← hwSymAddr "g_core0_wdt_armed")) == 0 then return ()
  let now ← hwMrs 0x6701
  let frq ← hwMrs 0x6700
  if frq == 0 then return ()
  let ep ← hwRd64 (← hwSymAddr "g_core0_wdt_epoch")
  if now >= ep && now - ep < frq * 60 then
    hwMsr 0x6712 (now + frq * 20)
    hwMsr 0x6711 1
    hwIsb

@[export el2_hal_wdt_set_phase]
def halWdtSetPhase (ph : UInt64) : BaseIO Unit := do
  if ((← hwMrs 0x6682) &&& 3) != 0 then return ()
  hwWr64 (← hwSymAddr "g_core0_wdt_phase") ph
  hwDmb

@[export el2_hal_wdt_phase]
def halWdtPhase : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_core0_wdt_phase")

@[export el2_hal_wdt_armed]
def halWdtArmed : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_core0_wdt_armed")

@[export el2_hal_panic_smp_state]
def halPanicSmpState : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_panic_smp_state")

@[export el2_panic_quiesce_core0]
def panicQuiesceCore0 : BaseIO Unit := do
  hwMsr 0x6711 2
  hwIsb
  hwWr64 (← hwSymAddr "g_core0_wdt_armed") 0
  let smpEn ← hwRd64 (← hwSymAddr "g_smp_enabled")
  let owner ← hwRd64 (← hwSymAddr "el2_hyp_lock_owner")
  let onBase ← hwSymAddr "g_cpu_online"
  let o0 : UInt64 := if (← hwRd64 (onBase + 0)) != 0 then 1 else 0
  let o1 : UInt64 := if (← hwRd64 (onBase + 8)) != 0 then 2 else 0
  let o2 : UInt64 := if (← hwRd64 (onBase + 16)) != 0 then 4 else 0
  let o3 : UInt64 := if (← hwRd64 (onBase + 24)) != 0 then 8 else 0
  let onlineMask := o0 ||| o1 ||| o2 ||| o3
  let snap := ((owner &&& 0xFF) <<< 16) ||| (onlineMask <<< 8) ||| (smpEn &&& 1)
  hwWr64 (← hwSymAddr "g_panic_smp_state") snap
  hwDmb
  hwWr64 (← hwSymAddr "g_smp_enabled") 0
  hwDmb

@[export el2_handle_curr_irq]
def handleCurrIrq : BaseIO UInt64 := do
  let iar ← hwMrs 0x4660
  let intid := iar &&& 0xFFFFFF
  let cpu := (← hwMrs 0x6682) &&& 3
  let mut wdtTrip : UInt64 := 0
  if intid == 26 then
    hwMsr 0x6711 2
    hwIsb
    let off := cpu <<< 3
    let cntAddr := (← hwSymAddr "g_timer_irq_count") + off
    hwWr64 cntAddr ((← hwRd64 cntAddr) + 1)
    hwDmb
    hwWr64 ((← hwSymAddr "g_curr_irq_fired") + off) 1
    hwDmb
    if cpu == 0 && (← hwRd64 (← hwSymAddr "g_core0_wdt_armed")) != 0 then
      hwWr64 (← hwSymAddr "g_core0_wdt_armed") 0
      hwDmb
      wdtTrip := 1
  if intid < 1020 then
    hwMsr 0x4661 iar
    hwIsb
  return wdtTrip

private def drainPendingGic1Once : BaseIO Unit := do
  let iar ← hwMrs 0x4660
  if (iar &&& 0xFFFFFF) < 1020 then
    hwMsr 0x4661 iar
    hwIsb

/-- Disarms `CNTHP_EL2`, disables Group 1 IRQ delivery (`ICC_IGRPEN1_EL1 = 0`), and drains up to
    4 latched SGIs/PPIs so TF-A EL3 never rejects `PSCI_CPU_OFF` (`0x84000002`) with `DENIED`. -/
private def quiesceSecondaryGicForOff : BaseIO Unit := do
  hwMsr 0x6711 2
  hwIsb
  if ((← extReadIccSre2) &&& 1) != 0 then
    hwMsr 0x4667 0
    hwIsb
    drainPendingGic1Once
    drainPendingGic1Once
    drainPendingGic1Once
    drainPendingGic1Once

@[export el2_panic_ext]
def panicExt (_esr _elr _far _lr _sp _vecKind : UInt64) : BaseIO Unit := do
  let cpu := (← hwMrs 0x6682) &&& 3
  if cpu != 0 then
    -- Never deadlock Core 0 if any secondary core (1..3) faults: quiesce GICv3, clear online flag,
    -- release hyp lock if held by this core, and power off the faulting core!
    quiesceSecondaryGicForOff
    let onlineAddr := (← hwSymAddr "g_cpu_online") + (cpu <<< 3)
    hwWr64 onlineAddr 0
    hwDmb
    hwDsb
    hwSev
    let ownerAddr ← hwSymAddr "el2_hyp_lock_owner"
    if (← hwRd64 ownerAddr) == cpu then
      extHypUnlock
    let _ ← extPsciCall 0x84000002 0 0 0 0
    haltForever
  fatalHalt

private partial def secondarySchedLoop (cpuId retCtx vcpuBase : UInt64) : BaseIO Unit := do
  let vcpuIdx ← callSecondarySched cpuId
  if vcpuIdx < 8 then
    let _ ← extCallVcpu retCtx (vcpuBase + vcpuIdx * 480)
    secondarySchedLoop cpuId retCtx vcpuBase
  else if vcpuIdx == 0xFFFFFFFFFFFFFFFE then
    let cpuIdx := cpuId &&& 3
    quiesceSecondaryGicForOff
    let onlineAddr := (← hwSymAddr "g_cpu_online") + (cpuIdx <<< 3)
    hwWr64 onlineAddr 0
    hwDmb
    hwDsb
    hwSev
    extHypUnlock
    let _ ← extPsciCall 0x84000002 0 0 0 0
  else
    extHypUnlock
    extWfiWait
    extHypLock
    secondarySchedLoop cpuId retCtx vcpuBase

@[export el2_secondary_main]
def secondaryMain (cpuId : UInt64) : BaseIO Unit := do
  let _ ← extEnableDit
  let l1 ← hwRd64 (← hwSymAddr "g_sec_mmu_l1_pa")
  let tcr ← hwRd64 (← hwSymAddr "g_sec_tcr_el2")
  if l1 != 0 && tcr != 0 then
    extEnableMmuCaches l1 tcr
  let vtcr ← hwRd64 (← hwSymAddr "g_sec_vtcr_el2")
  if vtcr != 0 then
    extInstallStage2 0 vtcr
  extHypLock
  callSecondaryInit cpuId
  let cpuIdx := cpuId &&& 3
  let sgiAddr := (← hwSymAddr "g_cpu_sgi1r") + (cpuIdx <<< 3)
  hwWr64 sgiAddr (encodeSgi1r0 (← halMpidr))
  let onlineAddr := (← hwSymAddr "g_cpu_online") + (cpuIdx <<< 3)
  hwDmb
  hwWr64 onlineAddr 1
  hwDsb
  hwSev
  let retCtx := (← hwSymAddr "g_el1_ret_ctx") + cpuIdx * 112
  let vcpuBase ← hwSymAddr "g_el2_vcpu_ctx"
  secondarySchedLoop cpuId retCtx vcpuBase
  haltForever

end SiloEl2.NativeHal
