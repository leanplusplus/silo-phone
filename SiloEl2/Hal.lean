/-! Pure Lean 4 Hardware Abstraction, Memory Primitives & Linear (`@*`) Capability Handles. -/

namespace SiloEl2

namespace Hal

@[extern "el2_hal_rd8"]  opaque rd8  (pa : UInt64) : BaseIO UInt8
@[extern "el2_hal_rd16"] opaque rd16 (pa : UInt64) : BaseIO UInt16
@[extern "el2_hal_rd32"] opaque rd32 (pa : UInt64) : BaseIO UInt32
@[extern "el2_hal_rd64"] opaque rd64 (pa : UInt64) : BaseIO UInt64

@[extern "el2_hal_wr8"]  opaque wr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "el2_hal_wr16"] opaque wr16 (pa : UInt64) (v : UInt16) : BaseIO Unit
@[extern "el2_hal_wr32"] opaque wr32 (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "el2_hal_wr64"] opaque wr64 (pa : UInt64) (v : UInt64) : BaseIO Unit

@[extern "el2_hal_read_bytes"]  opaque readBytes  (pa : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "el2_hal_write_bytes"] opaque writeBytes (pa : UInt64) (ba : @& ByteArray) (off len : UInt32) : BaseIO Unit
@[extern "el2_hal_memzero"]     opaque memzero    (pa len : UInt64) : BaseIO Unit
@[extern "el2_hal_memmove"]     opaque memmove    (dst src len : UInt64) : BaseIO Unit
@[extern "el2_hal_fnv1a64"]     private opaque fnv1a64MemU64 (pa len : UInt64) : BaseIO UInt64
@[extern "el2_hal_sha256_blocks"] opaque sha256Blocks (workPa blkPa numBlocks : UInt64) : BaseIO Unit
@[extern "el2_hal_debayer_raw10_fast"] opaque debayerRaw10Fast (cfgPa : UInt64) : BaseIO Unit

@[extern "el2_hal_mmu_l1_pa"]      opaque mmuL1Pa      : BaseIO UInt64
@[extern "el2_hal_mmu_l2_gb3_pa"]  opaque mmuL2Gb3Pa   : BaseIO UInt64
@[extern "el2_hal_s2_l1_pa"]       opaque s2L1Pa       : BaseIO UInt64
@[extern "el2_hal_s2_l2_pa"]       opaque s2L2Pa       : BaseIO UInt64
@[extern "el2_hal_s2_l1_base_pa"]  opaque s2L1BasePa   : BaseIO UInt64
@[extern "el2_hal_s2_l2_pool_pa"]  opaque s2L2PoolPa   : BaseIO UInt64
@[extern "el2_hal_s2_l3_pool_pa"]  opaque s2L3PoolPa   : BaseIO UInt64
@[extern "el2_hal_vcpu_ctx_pa"]    opaque vcpuCtxPa    : BaseIO UInt64
@[extern "el2_hal_vcpu_ctx_stride"] opaque vcpuCtxStride : BaseIO UInt64
@[extern "el2_hal_ret_ctx_active"] opaque retCtxActive : BaseIO UInt64
@[extern "el2_hal_heap_live"]      opaque heapLive     : BaseIO UInt64
@[extern "el2_hal_heap_peak"]      opaque heapPeak     : BaseIO UInt64

@[extern "el2_hal_cntpct"]     opaque cntpct    : BaseIO UInt64
@[extern "el2_hal_cntfrq"]     opaque cntfrq    : BaseIO UInt64
@[extern "el2_hal_mmfr0"]      opaque mmfr0     : BaseIO UInt64
@[extern "el2_hal_pfr0"]       opaque pfr0      : BaseIO UInt64
@[extern "el2_hal_mpidr"]      opaque mpidr     : BaseIO UInt64
@[extern "el2_hal_current_el"] opaque currentEl : BaseIO UInt64
@[extern "el2_hal_cpu_id"]     opaque cpuId     : BaseIO UInt64
@[extern "el2_hal_dmb"]        opaque dmb       : BaseIO Unit
@[extern "el2_hal_dsb_isb"]    opaque dsbIsb    : BaseIO Unit
@[extern "el2_hal_ic_iallu"]   opaque icIallu   : BaseIO Unit
@[extern "el2_hal_enable_dit"] opaque enableDit : BaseIO UInt64

@[extern "el2_hal_dcache_clean"]   opaque dcacheClean   (pa sz : UInt64) : BaseIO Unit
@[extern "el2_hal_dcache_civac"]   opaque dcacheCivac   (pa sz : UInt64) : BaseIO Unit
@[extern "el2_hal_dcache_cvau"]    opaque dcacheCvau    (pa sz : UInt64) : BaseIO Unit
@[extern "el2_hal_enable_mmu"]     opaque enableMmu     (l1 tcr : UInt64) : BaseIO Unit
@[extern "el2_hal_install_stage2"] opaque installStage2 (vttbr vtcr : UInt64) : BaseIO Unit
@[extern "el2_hal_tlbi_vmid"]      opaque tlbiVmid      (vttbr : UInt64) : BaseIO Unit
@[extern "silo_el2_apply_guest_wx"] private opaque applyGuestWxRaw (entry : UInt64) : BaseIO Unit
@[extern "el2_enter_el1"]           private opaque enterEl1Raw (entry sp a0 a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "el2_hal_call_el1"]       opaque callEl1       (entry sp a0 a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "el2_hal_return_el1"]     opaque returnEl1     (retVal : UInt64) : BaseIO Unit
@[extern "el2_hal_call_vcpu"]      opaque callVcpu      (slot : UInt64) : BaseIO UInt64
@[extern "el2_hal_return_vcpu"]    opaque returnVcpu    (retVal : UInt64) : BaseIO Unit
@[extern "el2_hal_hyp_lock"]       opaque hypLock       : BaseIO Unit
@[extern "el2_hal_hyp_unlock"]     opaque hypUnlock     : BaseIO Unit
@[extern "el2_hal_smp_set_enabled"] opaque smpSetEnabled (en : UInt64) : BaseIO Unit
@[extern "el2_hal_smp_is_enabled"] opaque smpIsEnabled  : BaseIO UInt64
@[extern "el2_hal_cpu_online"]     opaque cpuOnline     (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_secondary_entry_pa"] opaque secondaryEntryPa : BaseIO UInt64
@[extern "el2_wfi_wait"]           private opaque wfiWaitRaw : BaseIO UInt64

@[extern "el2_hal_rd_vttbr"]   opaque rdVttbr   : BaseIO UInt64
@[extern "el2_hal_wr_vttbr"]   opaque wrVttbr   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_cptr"]    opaque rdCptr    : BaseIO UInt64
@[extern "el2_hal_wr_cptr"]    opaque wrCptr    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_cpacr"]   opaque rdCpacr   : BaseIO UInt64
@[extern "el2_hal_wr_cpacr"]   opaque wrCpacr   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_sctlr1"]  opaque rdSctlr1  : BaseIO UInt64
@[extern "el2_hal_wr_sctlr1"]  opaque wrSctlr1  (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_hcr"]     opaque rdHcr     : BaseIO UInt64
@[extern "el2_hal_wr_hcr"]     opaque wrHcr     (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_sp_el0"]  opaque rdSpEl0   : BaseIO UInt64
@[extern "el2_hal_wr_sp_el0"]  opaque wrSpEl0   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_tpidr1"]  opaque rdTpidr1  : BaseIO UInt64
@[extern "el2_hal_wr_tpidr1"]  opaque wrTpidr1  (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_vbar1"]   opaque rdVbar1   : BaseIO UInt64
@[extern "el2_hal_wr_vbar1"]   opaque wrVbar1   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_elr1"]    opaque rdElr1    : BaseIO UInt64
@[extern "el2_hal_wr_elr1"]    opaque wrElr1    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_spsr1"]   opaque rdSpsr1   : BaseIO UInt64
@[extern "el2_hal_wr_spsr1"]   opaque wrSpsr1   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_tpidr0"]  opaque rdTpidr0  : BaseIO UInt64
@[extern "el2_hal_wr_tpidr0"]  opaque wrTpidr0  (v : UInt64) : BaseIO Unit

@[extern "el2_hal_rd_icc_sre2"]    opaque rdIccSre2    : BaseIO UInt64
@[extern "el2_hal_wr_icc_sre2"]    opaque wrIccSre2    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_wr_icc_sre1"]    opaque wrIccSre1    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_wr_icc_pmr1"]    opaque wrIccPmr1    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_wr_icc_bpr1"]    opaque wrIccBpr1    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_wr_icc_ctlr1"]   opaque wrIccCtlr1   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_wr_icc_igrpen1"] opaque wrIccIgrpen1 (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_icc_iar1"]    opaque rdIccIar1    : BaseIO UInt64
@[extern "el2_hal_wr_icc_eoir1"]   opaque wrIccEoir1   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_wr_icc_sgi1r"]   opaque wrIccSgi1r   (v : UInt64) : BaseIO Unit

@[extern "el2_hal_wr_ich_hcr"]     opaque wrIchHcr     (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_ich_vtr"]     opaque rdIchVtr     : BaseIO UInt64
@[extern "el2_hal_rd_ich_vmcr"]    opaque rdIchVmcr    : BaseIO UInt64
@[extern "el2_hal_wr_ich_vmcr"]    opaque wrIchVmcr    (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_ich_lr0"]     opaque rdIchLr0     : BaseIO UInt64
@[extern "el2_hal_wr_ich_lr0"]     opaque wrIchLr0     (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_ich_lr1"]     opaque rdIchLr1     : BaseIO UInt64
@[extern "el2_hal_wr_ich_lr1"]     opaque wrIchLr1     (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_ich_lr2"]     opaque rdIchLr2     : BaseIO UInt64
@[extern "el2_hal_wr_ich_lr2"]     opaque wrIchLr2     (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_ich_lr3"]     opaque rdIchLr3     : BaseIO UInt64
@[extern "el2_hal_wr_ich_lr3"]     opaque wrIchLr3     (v : UInt64) : BaseIO Unit

@[extern "el2_hal_rd_cnthp_tval"]  opaque rdCnthpTval  : BaseIO UInt64
@[extern "el2_hal_wr_cnthp_tval"]  opaque wrCnthpTval  (v : UInt64) : BaseIO Unit
@[extern "el2_hal_rd_cnthp_ctl"]   opaque rdCnthpCtl   : BaseIO UInt64
@[extern "el2_hal_wr_cnthp_ctl"]   opaque wrCnthpCtl   (v : UInt64) : BaseIO Unit
@[extern "el2_hal_timer_irq_count"] opaque timerIrqCount (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_reset_timer_irq_count"] opaque resetTimerIrqCount (cpu : UInt64) : BaseIO Unit
@[extern "el2_hal_curr_irq_fired"] opaque currIrqFired (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_psci_off"]       opaque psciOff       : BaseIO Unit
@[extern "el2_hal_kexec_jump"]     opaque kexecJump     (src dst len fdt cleanLen : UInt64) : BaseIO Unit
@[extern "el2_hal_smc4"]           opaque rawSmc4       (fid a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "el2_smc8_raw"]           private opaque smc8Raw (regsPa : UInt64) : BaseIO UInt64
@[extern "el2_hal_probe_rd32"]     opaque probeRd32     (pa : UInt64) : BaseIO UInt32
@[extern "el2_hal_probe_wr32"]     opaque probeWr32     (pa : UInt64) (v : UInt32) : BaseIO UInt32
@[extern "el2_hal_psci_call"]      opaque psciCall      (fid a1 a2 a3 useHvc : UInt64) : BaseIO UInt64
@[extern "el2_hal_scratch_pa"]     opaque scratchPa     : BaseIO UInt64
@[extern "el2_hal_usb_dma_pa"]     opaque usbDmaPa      : BaseIO UInt64
@[extern "el2_hal_embed_el1_start"]     opaque embedEl1Start    : BaseIO UInt64
@[extern "el2_hal_embed_el1_end"]       opaque embedEl1End      : BaseIO UInt64
@[extern "el2_hal_embed_winnow_start"]  opaque embedWinnowStart : BaseIO UInt64
@[extern "el2_hal_embed_winnow_end"]    opaque embedWinnowEnd   : BaseIO UInt64
@[extern "el2_hal_embed_mailvault_start"] opaque embedMailVaultStart : BaseIO UInt64
@[extern "el2_hal_embed_mailvault_end"]   opaque embedMailVaultEnd   : BaseIO UInt64
@[extern "el2_hal_embed_net_tls_start"] opaque embedNetTlsStart : BaseIO UInt64
@[extern "el2_hal_embed_net_tls_end"]   opaque embedNetTlsEnd   : BaseIO UInt64
@[extern "el2_hal_embed_voice_start"]   opaque embedVoiceStart  : BaseIO UInt64
@[extern "el2_hal_embed_voice_end"]     opaque embedVoiceEnd    : BaseIO UInt64
@[extern "el2_hal_embed_wifi_start"]    opaque embedWifiStart   : BaseIO UInt64
@[extern "el2_hal_embed_wifi_end"]      opaque embedWifiEnd     : BaseIO UInt64
@[extern "el2_hal_embed_modem_start"]   opaque embedModemStart  : BaseIO UInt64
@[extern "el2_hal_embed_modem_end"]     opaque embedModemEnd    : BaseIO UInt64
@[extern "el2_hal_embed_media_start"]   opaque embedMediaStart  : BaseIO UInt64
@[extern "el2_hal_embed_media_end"]     opaque embedMediaEnd    : BaseIO UInt64
@[extern "el2_hal_embed_phone_start"]   opaque embedPhoneStart  : BaseIO UInt64
@[extern "el2_hal_embed_phone_end"]     opaque embedPhoneEnd    : BaseIO UInt64
@[extern "el2_hal_embed_beeper_start"]  opaque embedBeeperStart : BaseIO UInt64
@[extern "el2_hal_embed_beeper_end"]    opaque embedBeeperEnd   : BaseIO UInt64
@[extern "el2_hal_embed_vault_start"]   opaque embedVaultStart  : BaseIO UInt64
@[extern "el2_hal_embed_vault_end"]     opaque embedVaultEnd    : BaseIO UInt64
@[extern "el2_hal_embed_settings_start"] opaque embedSettingsStart : BaseIO UInt64
@[extern "el2_hal_embed_settings_end"]   opaque embedSettingsEnd   : BaseIO UInt64
@[extern "el2_mark_lean_ready"]        opaque markLeanReady    : BaseIO UInt64
@[extern "el2_debug_trigger_udf"]      opaque triggerFatalUdf  : BaseIO Unit
@[extern "el2_idle_wait"]              private opaque idleWaitRaw (ticks : UInt64) : BaseIO UInt64
@[extern "el2_hal_read_isar2"]         opaque readIsar2        : BaseIO UInt64
@[extern "el2_hal_read_icc_sre_el2"]   opaque readIccSreEl2    : BaseIO UInt64
@[extern "el2_spin_wait"]              private opaque spinWaitRaw (ticks : UInt64) : BaseIO UInt64
@[extern "el2_wfet_wait"]              private opaque wfetWaitRaw (ticks : UInt64) : BaseIO UInt64
@[extern "el2_read_icc_pmr_el1"]       opaque rdIccPmr1        : BaseIO UInt64
@[extern "el2_read_icc_igrpen1_el1"]   opaque rdIccIgrpen1     : BaseIO UInt64
@[extern "el2_read_icc_hppir1_el1"]    opaque rdIccHppir1      : BaseIO UInt64
@[extern "el2_read_daif"]              opaque rdDaif           : BaseIO UInt64
@[extern "el2_read_cntvct"]            opaque rdCntvct         : BaseIO UInt64
@[extern "el2_write_cnthp_cval"]       private opaque wrCnthpCvalRaw (v : UInt64) : BaseIO UInt64
@[extern "el2_write_daif"]             private opaque wrDaifRaw      (v : UInt64) : BaseIO UInt64
@[extern "el2_wfi_once"]               private opaque wfiOnceRaw     : BaseIO UInt64
@[extern "el2_wfit_once"]              private opaque wfitOnceRaw    (vctDeadline : UInt64) : BaseIO UInt64

/-- Pure Lean wrapper for `el2_hyp_unlock_if_smp` (also exported for `pixel_boot.S`).
    Allocates nothing and touches no Lean heap/RC state so it is lock-safe. -/
@[export el2_hyp_unlock_if_smp]
def hypUnlockIfSmp : BaseIO Unit := do
  if (← smpIsEnabled) != 0 then
    hypUnlock

/-- Pure Lean wrapper for `el2_hyp_lock_if_smp` (exported for SMP lock paths).
    Allocates nothing and touches no Lean heap/RC state so it is lock-safe. -/
@[export el2_hyp_lock_if_smp]
def hypLockIfSmp : BaseIO Unit := do
  if (← smpIsEnabled) != 0 then
    hypLock

@[inline] def readCpuId : BaseIO UInt64 := cpuId

@[inline] def wrCnthpCval (v : UInt64) : BaseIO Unit := do
  let _ ← wrCnthpCvalRaw v

@[inline] def wrDaif (v : UInt64) : BaseIO Unit := do
  let _ ← wrDaifRaw v

@[inline] def wfiOnce : BaseIO Unit := do
  let _ ← wfiOnceRaw

@[inline] def wfitOnce (vctDeadline : UInt64) : BaseIO Unit := do
  let _ ← wfitOnceRaw vctDeadline

def rawSmc8Buf (regsPa : UInt64) : BaseIO UInt64 := do
  let _ ← smc8Raw regsPa
  rd64 regsPa

def enterEl1 (entry sp a0 a1 a2 a3 : UInt64) : BaseIO Unit := do
  applyGuestWxRaw entry
  let _ ← enterEl1Raw entry sp a0 a1 a2 a3

def idleWait (ticks : UInt64) : BaseIO Unit := do
  let smp ← smpIsEnabled
  if smp != 0 then hypUnlock
  let _ ← idleWaitRaw ticks
  if smp != 0 then hypLock

def wfiWait : BaseIO Unit := do
  let smp ← smpIsEnabled
  if smp != 0 then hypUnlock
  let _ ← wfiWaitRaw
  if smp != 0 then hypLock

def spinWait (ticks : UInt64) : BaseIO Unit := do
  let smp ← smpIsEnabled
  if smp != 0 then hypUnlock
  let _ ← spinWaitRaw ticks
  if smp != 0 then hypLock

def wfetWait (ticks : UInt64) : BaseIO Unit := do
  let smp ← smpIsEnabled
  if smp != 0 then hypUnlock
  let _ ← wfetWaitRaw ticks
  if smp != 0 then hypLock

/-- Linear (`@*`) Stage-2 isolation cage descriptor. -/
structure Stage2Cage where
  arenaBase  : UInt64
  sharedBase : UInt64
  guestBase  : UInt64
  l1Pa       : UInt64
  l2Pa       : UInt64

/-- Linear (`@*`) BCM4390 TX DMA descriptor/buffer capability token. -/
structure TxDmaSlot where
  slot   : UInt32
  widx   : UInt16
  dataPa : UInt64
  descPa : UInt64

/-- Linear (`@*`) BCM4390 BAR0/CFG0 window token. -/
structure BcmBarWin where
  pcie1Cfg0Base : UInt64
  pcie2Core     : UInt64

/-- Linear (`@*`) OLED framebuffer surface capability token. -/
structure FbSurface where
  fbBase   : UInt64
  width    : UInt32
  height   : UInt32
  stride   : UInt32
  maxBytes : UInt64

/-- Linear (`@*`) DWC3 16 KiB uncached USB DMA arena capability token. -/
structure UsbDmaArena where
  dmaBase     : UInt64
  evtOff      : UInt64
  ep0TrbOff   : UInt64
  bulkOutTrb  : UInt64
  bulkInTrb   : UInt64
  setupOff    : UInt64
  ep0DataOff  : UInt64
  bulkOutOff  : UInt64
  bulkInOff   : UInt64
  ctrlOff     : UInt64

/-- Linear (`@*`) SPI20 FocalTech FT3683U touch controller bus token. -/
structure SpiTouchBus where
  spiBase    : UInt64
  resetConPa : UInt64
  resetDatPa : UInt64
  intConPa   : UInt64
  intDatPa   : UInt64

/-- Linear (`@*`) UFS 4.0 HCI DMA arena capability token. -/
structure UfsDmaArena where
  dmaBase  : UInt64
  utrlOff  : UInt64
  utmrlOff : UInt64
  ucdOff   : UInt64
  dataOff  : UInt64

/-- Linear (`@*`) Tensor G4 PCIe1 / BCM4390 controller bus token. -/
structure Pcie1Bus where
  dbiBase  : UInt64
  elbiBase : UInt64
  phyBase  : UInt64
  cfg0Base : UInt64

/-- Linear (`@*`) Exynos S2MPU Stage-2 DMA protection window token. -/
structure S2mpuWindow where
  basePa    : UInt64
  sizeBytes : UInt64

@[inline] def mkStage2Cage (arenaBase sharedBase guestBase l1Pa l2Pa : UInt64) : @* Stage2Cage :=
  ⟨arenaBase, sharedBase, guestBase, l1Pa, l2Pa⟩

@[inline] def mkFbSurface (fbBase : UInt64) (width height stride : UInt32) (maxBytes : UInt64) : @* FbSurface :=
  ⟨fbBase, width, height, stride, maxBytes⟩

@[inline] def mkUsbDmaArena (dmaBase : UInt64) : @* UsbDmaArena :=
  ⟨dmaBase, 0x0000, 0x1000, 0x1040, 0x1080, 0x1100, 0x1200, 0x1400, 0x1800, 0x1C00⟩

@[inline] def mkSpiTouchBus (spiBase resetConPa resetDatPa intConPa intDatPa : UInt64) : @* SpiTouchBus :=
  ⟨spiBase, resetConPa, resetDatPa, intConPa, intDatPa⟩

@[inline] def mkUfsDmaArena (dmaBase : UInt64) : @* UfsDmaArena :=
  ⟨dmaBase, 0x0000, 0x0800, 0x1000, 0x2000⟩

@[inline] def mkPcie1Bus (dbiBase elbiBase phyBase cfg0Base : UInt64) : @* Pcie1Bus :=
  ⟨dbiBase, elbiBase, phyBase, cfg0Base⟩

@[inline] def mkS2mpuWindow (basePa sizeBytes : UInt64) : @* S2mpuWindow :=
  ⟨basePa, sizeBytes⟩

/-- Pure-Lean EL2 SMCCC allowlist for hardware bring-up, Trusty/FF-A, and PMU/PSCI resets. -/
def isSmcAllowlisted (fid a1 a2 : UInt64) : Bool :=
  if fid == 0x82000504 then
    -- SMC_CMD_PRIV_REG: permit only Exynos PMU_ALIVE registers (SYSIP_DAT0, USB/PCIe1/ISPFE PHY isol)
    a1 >= 0x15460000 && a1 < 0x15470000
  else if fid == 0x82000410 then
    -- SMC_CMD_PREPARE_PD_ONOFF: permit only pd_ispfe TZPC save/restore (0x1C010204)
    (a1 == 0 || a1 == 1) && a2 == 0x1C010204
  else
    fid == 0xC2001850 || fid == 0x84000008 || fid == 0x84000009 || fid == 0xC4000012 ||
    fid == 0xBC00000A || fid == 0xBC00000B ||
    (fid >= 0x3C000000 && fid <= 0x3C000003) ||
    (fid >= 0x32000014 && fid <= 0x32000019) ||
    (fid >= 0x84000060 && fid <= 0x84000077) ||
    (fid >= 0xC4000060 && fid <= 0xC4000077)

def smc4Allowlisted (isQemuVirt : Bool) (fid a1 a2 a3 : UInt64) : BaseIO UInt64 := do
  if !isSmcAllowlisted fid a1 a2 then return 0xFFFFFFFFFFFFFFFF
  if isQemuVirt then
    if fid == 0x84000008 then psciOff
    return 0
  rawSmc4 fid a1 a2 a3

def smc8Allowlisted (isQemuVirt : Bool) (regsPa : UInt64) : BaseIO UInt64 := do
  if isQemuVirt then return 0
  let fid ← rd64 regsPa
  let a1 ← rd64 (regsPa + 8)
  let a2 ← rd64 (regsPa + 16)
  if !isSmcAllowlisted fid a1 a2 then return 0xFFFFFFFFFFFFFFFF
  rawSmc8Buf regsPa

@[inline] def consumeTxDmaSlot (s : @* TxDmaSlot) : UInt16 :=
  (s.widx + 1) &&& 63

@[inline] def withBcmWindow (win : @* BcmBarWin) (fn : (@& BcmBarWin) → BaseIO UInt64) : BaseIO UInt64 :=
  fn win

initialize usbKeepAliveHookRef     : IO.Ref (Option (BaseIO Unit)) ← IO.mkRef none
initialize usbKeepAliveBusyRef     : IO.Ref Bool ← IO.mkRef false
initialize usbKeepAliveLastTickRef : IO.Ref UInt64 ← IO.mkRef 0
initialize idleTicksRef            : IO.Ref UInt64 ← IO.mkRef 0
initialize idleEpochTickRef        : IO.Ref UInt64 ← IO.mkRef 0
initialize idleModeRef             : IO.Ref UInt8  ← IO.mkRef 1 -- 0=spin, 1=wfet (default), 2=cnthp_wfi, 3=psci_suspend

def ensureIdleEpoch : BaseIO UInt64 := do
  let ep ← idleEpochTickRef.get
  if ep != 0 then return ep
  let now ← cntpct
  idleEpochTickRef.set now
  return now

def recordIdleTicks (ticks : UInt64) : BaseIO Unit := do
  if ticks == 0 then return ()
  let _ ← ensureIdleEpoch
  let prev ← idleTicksRef.get
  idleTicksRef.set (prev + ticks)

def getIdleTicks : BaseIO UInt64 :=
  idleTicksRef.get

def resetIdleStats : BaseIO Unit := do
  idleTicksRef.set 0
  idleEpochTickRef.set (← cntpct)

def getIdleModeRaw : BaseIO UInt8 :=
  idleModeRef.get

def setIdleModeRaw (m : UInt8) : BaseIO Unit :=
  idleModeRef.set m

def setUsbKeepAliveHook (fn? : Option (BaseIO Unit)) : BaseIO Unit :=
  usbKeepAliveHookRef.set fn?

def pumpUsbKeepAlive : BaseIO Unit := do
  if ← usbKeepAliveBusyRef.get then return ()
  if let some fn ← usbKeepAliveHookRef.get then
    usbKeepAliveBusyRef.set true
    fn
    usbKeepAliveLastTickRef.set (← cntpct)
    usbKeepAliveBusyRef.set false

def pumpUsbKeepAliveIfDue (minTicks : UInt64) : BaseIO Unit := do
  if ← usbKeepAliveBusyRef.get then return ()
  if (← usbKeepAliveHookRef.get).isNone then return ()
  let now ← cntpct
  let last ← usbKeepAliveLastTickRef.get
  if last == 0 || now - last >= minTicks then
    pumpUsbKeepAlive

def timeMs : BaseIO UInt64 := do
  let cnt ← cntpct
  let frq ← cntfrq
  return (cnt * 1000) / frq

def delayMs (ms : UInt64) : BaseIO Unit := do
  let frq ← cntfrq
  let totalTicks := (frq * ms) / 1000
  if totalTicks == 0 then return ()
  let sliceTicks := (frq * 4) / 1000
  let hasHook := (← usbKeepAliveHookRef.get).isSome && !(← usbKeepAliveBusyRef.get)
  if !hasHook then
    let t0 ← cntpct
    wfetWait totalTicks
    let t1 ← cntpct
    if t1 >= t0 then recordIdleTicks (t1 - t0)
    return ()
  if ms <= 4 then
    let t0 ← cntpct
    wfetWait totalTicks
    let t1 ← cntpct
    if t1 >= t0 then recordIdleTicks (t1 - t0)
    pumpUsbKeepAliveIfDue sliceTicks
    return ()
  let start ← cntpct
  for _ in [:2000000000] do
    let now ← cntpct
    let elapsed := now - start
    if elapsed >= totalTicks then return ()
    let rem := totalTicks - elapsed
    let chunk := if sliceTicks > 0 && rem > sliceTicks then sliceTicks else rem
    wfetWait chunk
    let after ← cntpct
    if after >= now then recordIdleTicks (after - now)
    pumpUsbKeepAlive

def rdBe32 (pa : UInt64) : BaseIO UInt32 := do
  let b0 ← rd8 pa
  let b1 ← rd8 (pa + 1)
  let b2 ← rd8 (pa + 2)
  let b3 ← rd8 (pa + 3)
  return (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

def rdBe64 (pa : UInt64) : BaseIO UInt64 := do
  let hi ← rdBe32 pa
  let lo ← rdBe32 (pa + 4)
  return (hi.toUInt64 <<< 32) ||| lo.toUInt64

def fnv1a64Mem (pa : UInt64) (len : Nat) : BaseIO UInt64 :=
  fnv1a64MemU64 pa len.toUInt64

def fnv1a64Bytes (ba : @& ByteArray) (len : Nat := ba.size) : UInt64 := Id.run do
  let n := if len < ba.size then len else ba.size
  let mut h : UInt64 := 14695981039346656037
  let prime : UInt64 := 1099511628211
  for i in [:n] do
    h := (h ^^^ (ba.get! i).toUInt64) * prime
  return h

def wr16LeMem (pa : UInt64) (v : UInt16) : BaseIO Unit := do
  wr8 pa v.toUInt8
  wr8 (pa + 1) ((v >>> 8).toUInt8)

def wr32LeMem (pa : UInt64) (v : UInt32) : BaseIO Unit := do
  wr8 pa v.toUInt8
  wr8 (pa + 1) ((v >>> 8).toUInt8)
  wr8 (pa + 2) ((v >>> 16).toUInt8)
  wr8 (pa + 3) ((v >>> 24).toUInt8)

def wr64LeMem (pa : UInt64) (v : UInt64) : BaseIO Unit := do
  wr32LeMem pa v.toUInt32
  wr32LeMem (pa + 4) ((v >>> 32).toUInt32)

def rd16LeMem (pa : UInt64) : BaseIO UInt16 := do
  let b0 ← rd8 pa
  let b1 ← rd8 (pa + 1)
  return b0.toUInt16 ||| (b1.toUInt16 <<< 8)

def rd32LeMem (pa : UInt64) : BaseIO UInt32 := do
  let b0 ← rd8 pa
  let b1 ← rd8 (pa + 1)
  let b2 ← rd8 (pa + 2)
  let b3 ← rd8 (pa + 3)
  return b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

def rd64LeMem (pa : UInt64) : BaseIO UInt64 := do
  let lo ← rd32LeMem pa
  let hi ← rd32LeMem (pa + 4)
  return lo.toUInt64 ||| (hi.toUInt64 <<< 32)

end Hal

end SiloEl2
