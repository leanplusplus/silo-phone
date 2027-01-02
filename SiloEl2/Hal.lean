import Init.System.Volatile
import Init.Data.MutByteSlice

/-! Pure Lean 4 Hardware Abstraction, Memory Primitives & Linear (`@*`) Capability Handles. -/

namespace SiloEl2

namespace Hal

@[inline] def rd8  (pa : UInt64) : BaseIO UInt8  := Volatile.load8 pa
@[inline] def rd16 (pa : UInt64) : BaseIO UInt16 := Volatile.load16 pa
@[inline] def rd32 (pa : UInt64) : BaseIO UInt32 := Volatile.load32 pa
@[inline] def rd64 (pa : UInt64) : BaseIO UInt64 := Volatile.load64 pa

@[inline] def wr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := Volatile.store8 pa v
@[inline] def wr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := Volatile.store16 pa v
@[inline] def wr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := Volatile.store32 pa v
@[inline] def wr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := Volatile.store64 pa v

@[extern "el2_hal_read_bytes"]  opaque readBytes  (pa : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "el2_hal_write_bytes"] opaque writeBytes (pa : UInt64) (ba : @& ByteArray) (off len : UInt32) : BaseIO Unit
@[extern "el2_hal_memzero"]     opaque memzero    (pa len : UInt64) : BaseIO Unit
@[extern "el2_hal_memmove"]     opaque memmove    (dst src len : UInt64) : BaseIO Unit
@[extern "el2_hal_fnv1a64"]     private opaque fnv1a64MemU64 (pa len : UInt64) : BaseIO UInt64
@[extern "el2_hal_sha256_blocks"] opaque sha256Blocks (workPa blkPa numBlocks : UInt64) : BaseIO Unit
@[extern "el2_hal_debayer_raw10_fast"] opaque debayerRaw10Fast (cfgPa : UInt64) : BaseIO Unit

@[extern "el2_hal_mmu_l1_pa"]      opaque mmuL1Pa      : BaseIO UInt64
@[extern "el2_hal_mmu_l2_gb0_pa"]  opaque mmuL2Gb0Pa   : BaseIO UInt64
@[extern "el2_hal_mmu_l2_gb3_pa"]  opaque mmuL2Gb3Pa   : BaseIO UInt64
@[extern "el2_hal_mmu_l3_sram_pa"] opaque mmuL3SramPa  : BaseIO UInt64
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
@[inline] def dmb : BaseIO Unit := Volatile.fence
@[inline] def cpuPause : BaseIO Unit := Volatile.cpuPause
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
@[extern "el2_hal_hyp_lock_acq"] opaque hypLockAcq (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_hyp_lock_contend"] opaque hypLockContend (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_hyp_lock_wait_ticks"] opaque hypLockWaitTicks (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_fast_hvc_count"] opaque fastHvcCount (cpu : UInt64) : BaseIO UInt64
@[extern "el2_hal_reset_hyp_lock_stats"] opaque resetHypLockStats : BaseIO Unit
@[extern "el2_hal_wdt_pet"]              opaque wdtPet (timeoutMs : UInt64) : BaseIO Unit
@[extern "el2_hal_wdt_extend_if_busy"]   opaque wdtExtendIfBusy : BaseIO Unit
@[extern "el2_hal_wdt_disarm"]           opaque wdtDisarm : BaseIO Unit
@[extern "el2_hal_wdt_set_phase"]        opaque wdtSetPhase (ph : UInt64) : BaseIO Unit
@[extern "el2_hal_wdt_phase"]            opaque wdtPhase : BaseIO UInt64
@[extern "el2_hal_wdt_armed"]            opaque wdtArmed : BaseIO UInt64
@[extern "el2_hal_panic_smp_state"]      opaque panicSmpState : BaseIO UInt64
@[extern "el2_hal_fast_set_live_smp"] opaque fastSetLiveSmp (en : UInt64) : BaseIO Unit
@[extern "el2_hal_fast_set_svc_mask"] opaque fastSetSvcMask (mask : UInt64) : BaseIO Unit
@[extern "el2_hal_fast_db_set_kill_switch"] opaque fastDbSetKillSwitch (ks : UInt64) : BaseIO Unit
@[extern "el2_hal_fast_db_set_vmid_masks"] opaque fastDbSetVmidMasks (wifiMask modemMask : UInt64) : BaseIO Unit
@[extern "el2_hal_fast_db_arm_modem"] opaque fastDbArmModem (armed dbPa : UInt64) : BaseIO Unit
@[extern "el2_hal_psci_off"]       opaque psciOff       : BaseIO Unit
@[extern "el2_hal_kexec_jump"]     opaque kexecJump     (src dst len fdt cleanLen : UInt64) : BaseIO Unit
@[extern "el2_hal_smc4"]           opaque rawSmc4       (fid a1 a2 a3 : UInt64) : BaseIO UInt64
@[extern "el2_smc8_raw"]           private opaque smc8Raw (regsPa : UInt64) : BaseIO UInt64
@[extern "el2_hal_probe_rd32"]     private opaque probeRd32Raw (pa : UInt64) : BaseIO UInt64
@[extern "el2_hal_probe_wr32"]     opaque probeWr32     (pa : UInt64) (v : UInt32) : BaseIO UInt32

/-- SError/DataAbort-guarded 32-bit MMIO read returning unboxed `Option UInt32` (bit 32 = out-of-band fault tag). -/
@[inline] def probeRd32? (pa : UInt64) : BaseIO (Option UInt32) := do
  let raw ← probeRd32Raw pa
  return if (raw >>> 32) != 0 then none else some raw.toUInt32

/-- SError/DataAbort-guarded 32-bit MMIO read returning `fallback` (`0xDEADFA17`) on fault for hex telemetry dumps. -/
@[inline] def probeRd32 (pa : UInt64) (fallback : UInt32 := 0xDEADFA17) : BaseIO UInt32 := do
  return (← probeRd32? pa).getD fallback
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

/-- Linear (`@*`) Stage-2 isolation cage descriptor. Constructor is sealed (`private mk`)
    so external modules cannot forge arbitrary physical addresses. -/
structure Stage2Cage where
  private mk ::
  arenaBase  : UInt64
  sharedBase : UInt64
  guestBase  : UInt64
  l1Pa       : UInt64
  l2Pa       : UInt64

/-- Linear (`@*`) BCM4390 TX DMA descriptor/buffer capability token (sealed `private mk`). -/
structure TxDmaSlot where
  private mk ::
  slot   : UInt32
  widx   : UInt16
  dataPa : UInt64
  descPa : UInt64

/-- Linear (`@*`) BCM4390 BAR0/CFG0 window token (sealed `private mk`). -/
structure BcmBarWin where
  private mk ::
  pcie1Cfg0Base : UInt64
  pcie2Core     : UInt64

/-- Linear (`@*`) OLED framebuffer surface capability token (sealed `private mk`). -/
structure FbSurface where
  private mk ::
  fbBase   : UInt64
  width    : UInt32
  height   : UInt32
  stride   : UInt32
  maxBytes : UInt64

/-- Linear (`@*`) DWC3 16 KiB uncached USB DMA arena capability token (sealed `private mk`). -/
structure UsbDmaArena where
  private mk ::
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

/-- Linear (`@*`) SPI20 FocalTech FT3683U touch controller bus token (sealed `private mk`). -/
structure SpiTouchBus where
  private mk ::
  spiBase    : UInt64
  resetConPa : UInt64
  resetDatPa : UInt64
  intConPa   : UInt64
  intDatPa   : UInt64

/-- Linear (`@*`) UFS 4.0 HCI DMA arena capability token (sealed `private mk`). -/
structure UfsDmaArena where
  private mk ::
  dmaBase  : UInt64
  utrlOff  : UInt64
  utmrlOff : UInt64
  ucdOff   : UInt64
  dataOff  : UInt64

/-- Linear (`@*`) Tensor G4 PCIe1 / BCM4390 controller bus token (sealed `private mk`). -/
structure Pcie1Bus where
  private mk ::
  dbiBase  : UInt64
  elbiBase : UInt64
  phyBase  : UInt64
  cfg0Base : UInt64

/-- Linear (`@*`) Exynos S2MPU Stage-2 DMA protection window token (sealed `private mk`). -/
structure S2mpuWindow where
  private mk ::
  basePa    : UInt64
  sizeBytes : UInt64

/-- Linear (`@*`) MediaTek MT7988A NETSYSv3 Ethernet + Switch + PPE/WED MMIO token (sealed `private mk`). -/
structure MtkEthWin where
  private mk ::
  feBase   : UInt64
  gswBase  : UInt64
  wed0Base : UInt64
  wed1Base : UInt64

/-- Linear (`@*`) MediaTek MT7988A Gen3 PCIe Root Complex bus token (sealed `private mk`). -/
structure MtkPcieBus where
  private mk ::
  portIdx : UInt8
  macBase : UInt64
  memBase : UInt64
  memSize : UInt64

/-- Linear (`@*`) MediaTek MT7996 Wi-Fi 7 PCIe BAR0 MMIO window token (sealed `private mk`). -/
structure Mt7996BarWin where
  private mk ::
  portIdx : UInt8
  bar0Pa  : UInt64
  bar0Sz  : UInt64

/-- Linear (`@*`) BPI-R4 16 MiB non-cacheable DMA + PPE FOE arena capability token (sealed `private mk`). -/
structure BpiDmaArena where
  private mk ::
  basePa    : UInt64
  sizeBytes : UInt64
  ethTxRing : UInt64
  ethRxRing : UInt64
  ethPktBuf : UInt64
  ppeFoePa  : UInt64
  wifiRing  : UInt64

/-- Bounds check for a BPI-R4 DMA packet slice: strictly inside `[0x54000000, 0x56000000)`, non-wrapping,
    and contained within a single 2 KiB buffer slot (no cross-slot straddle). -/
@[inline] def isValidDmaSlice (pa : UInt64) (len : UInt32) : Bool :=
  len <= 2048 &&
  pa >= 0x54000000 &&
  pa < 0x56000000 &&
  pa + len.toUInt64 >= pa &&
  pa + len.toUInt64 <= 0x56000000 &&
  (pa &&& 0x7FF) + len.toUInt64 <= 2048

/-- Mints a validated 0-alloc stdlib unique (`@* DmaBuf`) handle (`Option (@* DmaBuf)` unboxes to 2 registers). -/
@[inline] def mintDmaBuf? (pa : UInt64) (len : UInt32) : BaseIO (Option (@* DmaBuf)) :=
  if isValidDmaSlice pa len then do
    let buf ← DmaBuf.fromPa pa
    return some buf
  else
    return none

@[inline] def dmaBufBasePa (b : @& DmaBuf) : UInt64 := (DmaBuf.pa b) &&& (~~~(2047 : UInt64))

/-- Verified allowlist check for `FbSurface` physical framebuffer regions (OLED FB, dual-scanout
    backbuffer, or QEMU simulated/test framebuffer; strictly disjoint from EL2 kernel RAM). -/
def isAllowedFbBase (pa : UInt64) : Bool :=
  (pa &&& 0xFFF) == 0 && (
    (pa >= 0xFA000000 && pa < 0xFC000000) ||
    (pa >= 0xA0000000 && pa < 0xA3000000) ||
    (pa >= 0x46800000 && pa < 0x47800000)
  )

/-- Verified allowlist check for S2MPU DMA windows: 64 KiB aligned, non-wrapping, strictly inside
    the HSI2 DMA carveout `[0x84000000, 0x85800000)` (`[0x84000000, 0x85000000)` safe/shared arenas +
    `[0x85000000, 0x85800000)` turbo Wi-Fi 7 8 MiB cage, strictly below `Modem.rfCfgRawPa = 0x86000000`)
    and disjoint from EL2 RAM and OLED FB. -/
def isAllowedS2mpuWindow (basePa sizeBytes : UInt64) : Bool :=
  sizeBytes > 0 &&
  (basePa &&& 0xFFFF) == 0 &&
  (sizeBytes &&& 0xFFFF) == 0 &&
  basePa + sizeBytes > basePa &&
  basePa >= 0x84000000 &&
  basePa + sizeBytes <= 0x85800000

/-- Mints the Stage-2 isolation cage capability from the fixed platform arena and EL2 page-table pools. -/
def mintStage2Cage (isQemuVirt : Bool) : BaseIO (@* Stage2Cage) := do
  let arenaBase : UInt64 := if isQemuVirt then 0x4A000000 else 0x98000000
  let sharedBase := arenaBase
  let guestBase := arenaBase + 0x00200000
  let l1 ← s2L1Pa
  let l2 ← s2L2Pa
  return Stage2Cage.mk arenaBase sharedBase guestBase l1 l2

/-- Mints a validated OLED/QEMU `FbSurface` capability, returning `none` if base or geometry is out of bounds. -/
def mintFbSurface? (fbBase : UInt64) (width height stride : UInt32) (maxBytes : UInt64) : Option (@* FbSurface) :=
  let needBytes := height.toUInt64 * stride.toUInt64
  if isAllowedFbBase fbBase && width > 0 && width <= 4096 && height > 0 && height <= 4096 &&
     stride >= width * 4 && needBytes <= maxBytes && maxBytes <= 0x02000000 then
    some (FbSurface.mk fbBase width height stride maxBytes)
  else
    none

/-- Mints the board-default `FbSurface` capability (`0x46800000` QEMU or `0xFAC00000` hardware). -/
def mintDefaultFbSurface (isQemuVirt isStallion : Bool) : @* FbSurface :=
  let pa : UInt64 := if isQemuVirt then 0x46800000 else 0xFAC00000
  let w : UInt32 := if isQemuVirt || isStallion then 1080 else 1344
  let h : UInt32 := if isQemuVirt || isStallion then 2424 else 2992
  let stride : UInt32 := w * 4
  FbSurface.mk pa w h stride (h.toUInt64 * stride.toUInt64)

/-- Mints the hardware DWC3 USB DMA arena capability from the EL2 static DMA pool (`el2_hal_usb_dma_pa`). -/
def mintHwUsbDmaArena : BaseIO (@* UsbDmaArena) := do
  let pa ← usbDmaPa
  return UsbDmaArena.mk pa 0x0000 0x1000 0x1040 0x1080 0x1100 0x1200 0x1400 0x1800 0x1C00

/-- Mints the QEMU simulated USB DMA arena capability (`0x46480000`). -/
@[inline] def mintQemuUsbDmaArena (_ : Unit := ()) : @* UsbDmaArena :=
  UsbDmaArena.mk 0x46480000 0x0000 0x1000 0x1040 0x1080 0x1100 0x1200 0x1400 0x1800 0x1C00

/-- Mints the fixed Tensor G4 SPI20 + GPIO touch controller capability. -/
@[inline] def mintTensorG4SpiTouchBus (_ : Unit := ()) : @* SpiTouchBus :=
  SpiTouchBus.mk 0x111D0000 0x10840020 0x10840024 0x15060000 0x15060004

/-- Mints the fixed S2MPU-caged hardware UFS 4.0 DMA arena capability (`0x84400000`). -/
@[inline] def mintHwUfsDmaArena (_ : Unit := ()) : @* UfsDmaArena :=
  UfsDmaArena.mk 0x84400000 0x0000 0x0800 0x1000 0x2000

/-- Mints the QEMU self-test UFS DMA arena capability (`0x46500000`). -/
@[inline] def mintQemuUfsDmaArena (_ : Unit := ()) : @* UfsDmaArena :=
  UfsDmaArena.mk 0x46500000 0x0000 0x0800 0x1000 0x2000

/-- Mints the fixed Tensor G4 PCIe1 / BCM4390 controller bus capability. -/
@[inline] def mintTensorG4Pcie1Bus (_ : Unit := ()) : @* Pcie1Bus :=
  Pcie1Bus.mk 0x13400000 0x13120000 0x13160000 0x60FFE000

/-- Mints a validated S2MPU DMA window capability, returning `none` if out of bounds or overlapping EL2/FB. -/
def mintS2mpuWindow? (basePa sizeBytes : UInt64) : Option (@* S2mpuWindow) :=
  if isAllowedS2mpuWindow basePa sizeBytes then
    some (S2mpuWindow.mk basePa sizeBytes)
  else
    none

/-- Mints the default 2 MiB Wi-Fi S2MPU DMA window (`[0x84000000, 0x84200000)`). -/
@[inline] def mintDefaultWifiS2mpuWindow (_ : Unit := ()) : @* S2mpuWindow :=
  S2mpuWindow.mk 0x84000000 0x00200000

/-- Mints the turbo 8 MiB Wi-Fi 7 S2MPU DMA window (`[0x85000000, 0x85800000)`).
    Strictly disjoint from Modem (`0x84200000`), UFS (`0x84400000`), Camera (`0x84600000..0x84E00000`),
    Trusty/Beeper/TLS/CapBroker (`0x84E00000..0x85000000`), and Modem RF staging (`0x86000000`). -/
@[inline] def mintTurboWifiS2mpuWindow (_ : Unit := ()) : @* S2mpuWindow :=
  S2mpuWindow.mk 0x85000000 0x00800000

/-- Mints the default 512 KiB UFS S2MPU DMA window (`[0x84400000, 0x84480000)`). -/
@[inline] def mintDefaultUfsS2mpuWindow (_ : Unit := ()) : @* S2mpuWindow :=
  S2mpuWindow.mk 0x84400000 0x00080000

/-- Verified allowlist check for BPI-R4 MT7988A PCIe outbound BAR0 windows (`[0x20000000, 0x40000000)`). -/
def isAllowedMtkPcieMem (barPa barSz : UInt64) : Bool :=
  barSz > 0 &&
  (barPa &&& 0xFFF) == 0 &&
  barPa + barSz > barPa &&
  barPa >= 0x20000000 &&
  barPa + barSz <= 0x40000000

/-- Mints the fixed MT7988A NETSYSv3 Ethernet/GSW/WED MMIO capability token. -/
@[inline] def mintMtkEthWin (_ : Unit := ()) : @* MtkEthWin :=
  MtkEthWin.mk 0x15100000 0x15020000 0x15010000 0x15011000

/-- Mints one of the 4 verified MT7988A Gen3 PCIe Root Complex bus tokens (`0..3`). -/
def mintMtkPcieBus? (portIdx : UInt8) : Option (@* MtkPcieBus) :=
  match portIdx with
  | 0 => some (MtkPcieBus.mk 0 0x11300000 0x30000000 0x08000000)
  | 1 => some (MtkPcieBus.mk 1 0x11310000 0x38000000 0x08000000)
  | 2 => some (MtkPcieBus.mk 2 0x11280000 0x20000000 0x08000000)
  | 3 => some (MtkPcieBus.mk 3 0x11290000 0x28000000 0x08000000)
  | _ => none

/-- Mints a validated MT7996 Wi-Fi 7 BAR0 MMIO window derived strictly from an existing `@& MtkPcieBus`. -/
def mintMt7996BarWin? (bus : @& MtkPcieBus) (bar0Pa bar0Sz : UInt64) : Option (@* Mt7996BarWin) :=
  if isAllowedMtkPcieMem bar0Pa bar0Sz &&
     bar0Pa >= bus.memBase && bar0Pa + bar0Sz <= bus.memBase + bus.memSize then
    some (Mt7996BarWin.mk bus.portIdx bar0Pa bar0Sz)
  else
    none

/-- Mints the BPI-R4 16 MiB non-cacheable DMA + PPE FOE arena (`[0x54000000, 0x55000000)`). -/
@[inline] def mintBpiDmaArena (_ : Unit := ()) : @* BpiDmaArena :=
  BpiDmaArena.mk 0x54000000 0x01000000 0x54000000 0x54004000 0x54010000 0x54400000 0x54800000

/-- Mints a BCM4390 BAR0/CFG0 window token derived strictly from an existing `@& Pcie1Bus`. -/
def mintBcmBarWin? (bus : @& Pcie1Bus) (pcie2Core : UInt64) : Option (@* BcmBarWin) :=
  if (pcie2Core &&& 0xFFF) == 0 && (pcie2Core == 0 || (pcie2Core >= 0x18000000 && pcie2Core < 0x19000000)) then
    some (BcmBarWin.mk bus.cfg0Base pcie2Core)
  else
    none

/-- Mints a BCM4390 TX DMA slot token whose buffer (`2048 B`) and descriptor (`48 B`) lie strictly
    inside the given `@& S2mpuWindow`. -/
def mintTxDmaSlot? (win : @& S2mpuWindow) (slot : UInt32) (widx : UInt16)
    (dataPa descPa : UInt64) : Option (@* TxDmaSlot) :=
  let winEnd := win.basePa + win.sizeBytes
  if slot < 64 &&
     dataPa >= win.basePa && dataPa + 2048 > dataPa && dataPa + 2048 <= winEnd &&
     descPa >= win.basePa && descPa + 48 > descPa && descPa + 48 <= winEnd then
    some (TxDmaSlot.mk slot widx dataPa descPa)
  else
    none

/-- Scoped runner that mints a validated `@* TxDmaSlot` inside `win` for a power-of-2 ring of
    `ringSlots` (`64`, `128`, `256`, `512`, `1024`, or `2048`), lends it as `@& TxDmaSlot` to `fn`, and linearly
    consumes it returning `some nextWidx` (or `none` if out of bounds). -/
@[noinline]
def withTxDmaSlotN (win : @& S2mpuWindow) (ringSlots slot : UInt32) (widx : UInt16)
    (dataPa descPa : UInt64) (fn : (@& TxDmaSlot) → BaseIO Unit) : BaseIO (Option UInt16) := do
  let winEnd := win.basePa + win.sizeBytes
  let validN := ringSlots == 64 || ringSlots == 128 || ringSlots == 256 ||
                ringSlots == 512 || ringSlots == 1024 || ringSlots == 2048
  if validN && slot < ringSlots &&
     dataPa >= win.basePa && dataPa + 2048 > dataPa && dataPa + 2048 <= winEnd &&
     descPa >= win.basePa && descPa + 48 > descPa && descPa + 48 <= winEnd then
    let dmaSlot : @* TxDmaSlot := TxDmaSlot.mk slot widx dataPa descPa
    fn dmaSlot
    let mask : UInt16 := (ringSlots - 1).toUInt16
    return some ((dmaSlot.widx + 1) &&& mask)
  else
    return none

/-- Scoped runner that mints a validated `@* TxDmaSlot` inside `win`, lends it as `@& TxDmaSlot`
    to `fn`, and linearly consumes it via `consumeTxDmaSlot` returning `some nextWidx` (or `none` if OOB). -/
@[noinline]
def withTxDmaSlot (win : @& S2mpuWindow) (slot : UInt32) (widx : UInt16)
    (dataPa descPa : UInt64) (fn : (@& TxDmaSlot) → BaseIO Unit) : BaseIO (Option UInt16) :=
  withTxDmaSlotN win 64 slot widx dataPa descPa fn

/-! ## Fetch-Once Typed Views of Untrusted Stage-2 Shared Memory (TOCTOU Defense) -/

/-- Immutable snapshot of a bounded slice of guest-writable Stage-2 shared memory.
    Copied exactly once with cache invalidation and barrier (`dcacheCivac` + `dmb`),
    preventing concurrent EL1 guest double-fetch (TOCTOU) attacks. -/
structure SharedMemView where
  private mk ::
  offset   : UInt64
  snapshot : ByteArray

def stage2SharedRegionBytes : UInt64 := 0x00200000

private def isAllowedSharedBase (sharedBase : UInt64) : Bool :=
  sharedBase == 0x4A000000 || sharedBase == 0x98000000

/-- Copies `[offset, offset + len)` from the cage's shared memory region exactly once into an
    immutable `SharedMemView`. Returns `none` if out of bounds or `len > 65536`. -/
def fetchSharedView (cage : @& Stage2Cage) (offset len : UInt64) : BaseIO (Option SharedMemView) := do
  if len > 65536 || offset > stage2SharedRegionBytes || len > stage2SharedRegionBytes - offset then
    return none
  let pa := cage.sharedBase + offset
  if len > 0 then
    dcacheCivac pa ((len + 63) &&& 0xFFFFFFFFFFFFFFC0)
    dmb
  let snap ← readBytes pa len.toUInt32
  return some (SharedMemView.mk offset snap)

/-- Copies `[offset, offset + len)` from an allowlisted Stage-2 `sharedBase` exactly once into an
    immutable `SharedMemView`. -/
def fetchSharedViewAt (sharedBase offset len : UInt64) : BaseIO (Option SharedMemView) := do
  if !isAllowedSharedBase sharedBase then return none
  if len > 65536 || offset > stage2SharedRegionBytes || len > stage2SharedRegionBytes - offset then
    return none
  let pa := sharedBase + offset
  if len > 0 then
    dcacheCivac pa ((len + 63) &&& 0xFFFFFFFFFFFFFFC0)
    dmb
  let snap ← readBytes pa len.toUInt32
  return some (SharedMemView.mk offset snap)

namespace SharedMemView

@[inline] def size (v : @& SharedMemView) : Nat := v.snapshot.size

def readU8? (v : @& SharedMemView) (off : Nat) : Option UInt8 :=
  if h : off < v.snapshot.size then some v.snapshot[off] else none

def readU16Le? (v : @& SharedMemView) (off : Nat) : Option UInt16 :=
  if off + 2 <= v.snapshot.size then
    let b0 := (v.snapshot.get! off).toUInt16
    let b1 := (v.snapshot.get! (off + 1)).toUInt16
    some (b0 ||| (b1 <<< 8))
  else
    none

def readU32Le? (v : @& SharedMemView) (off : Nat) : Option UInt32 :=
  if off + 4 <= v.snapshot.size then
    let b0 := (v.snapshot.get! off).toUInt32
    let b1 := (v.snapshot.get! (off + 1)).toUInt32
    let b2 := (v.snapshot.get! (off + 2)).toUInt32
    let b3 := (v.snapshot.get! (off + 3)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else
    none

def readU64Le? (v : @& SharedMemView) (off : Nat) : Option UInt64 := do
  let lo ← v.readU32Le? off
  let hi ← v.readU32Le? (off + 4)
  some (lo.toUInt64 ||| (hi.toUInt64 <<< 32))

def readSlice? (v : @& SharedMemView) (off len : Nat) : Option ByteArray :=
  if off <= v.snapshot.size && len <= v.snapshot.size - off then
    some <| Id.run do
      let mut out := ByteArray.emptyWithCapacity len
      for i in [:len] do
        out := out.push (v.snapshot.get! (off + i))
      return out
  else
    none

end SharedMemView

/-- Typed fetch-once view of a 32-byte shared-memory HVC request header (`4 × UInt64`). -/
structure SharedHvcHeader where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, Inhabited

/-- Atomically snapshots a 32-byte `SharedHvcHeader` from `sharedBase + offset` in a single fetch. -/
def fetchSharedHvcHeader (sharedBase offset : UInt64) : BaseIO (Option SharedHvcHeader) := do
  match ← fetchSharedViewAt sharedBase offset 32 with
  | none => return none
  | some v =>
    return do
      let w0 ← v.readU64Le? 0
      let w1 ← v.readU64Le? 8
      let w2 ← v.readU64Le? 16
      let w3 ← v.readU64Le? 24
      some { w0, w1, w2, w3 }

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
initialize sleepSuppressUsbRef     : IO.Ref Bool ← IO.mkRef false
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
  resetHypLockStats

def getIdleModeRaw : BaseIO UInt8 :=
  idleModeRef.get

def setIdleModeRaw (m : UInt8) : BaseIO Unit :=
  idleModeRef.set m

def setUsbKeepAliveHook (fn? : Option (BaseIO Unit)) : BaseIO Unit :=
  usbKeepAliveHookRef.set fn?

/-- Suppresses 4 ms USB keep-alive slicing inside `delayMs` during deep sleep (Stage 1). -/
def setSleepSuppressUsbKeepAlive (en : Bool) : BaseIO Unit :=
  sleepSuppressUsbRef.set en

def isSleepSuppressUsbKeepAlive : BaseIO Bool :=
  sleepSuppressUsbRef.get

def pumpUsbKeepAlive : BaseIO Unit := do
  if ← usbKeepAliveBusyRef.get then return ()
  if ← sleepSuppressUsbRef.get then return ()
  if let some fn ← usbKeepAliveHookRef.get then
    usbKeepAliveBusyRef.set true
    fn
    wdtExtendIfBusy
    usbKeepAliveLastTickRef.set (← cntpct)
    usbKeepAliveBusyRef.set false

def pumpUsbKeepAliveIfDue (minTicks : UInt64) : BaseIO Unit := do
  if ← usbKeepAliveBusyRef.get then return ()
  if ← sleepSuppressUsbRef.get then return ()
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
  let suppressed ← sleepSuppressUsbRef.get
  let hasHook := !suppressed && (← usbKeepAliveHookRef.get).isSome && !(← usbKeepAliveBusyRef.get)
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

@[inline] def rdBe16 (pa : UInt64) : BaseIO UInt16 := MutByteSlice.rawLoadU16BE pa
@[inline] def rdBe32 (pa : UInt64) : BaseIO UInt32 := MutByteSlice.rawLoadU32BE pa
@[inline] def rdBe64 (pa : UInt64) : BaseIO UInt64 := MutByteSlice.rawLoadU64BE pa

@[inline] def wrBe16 (pa : UInt64) (v : UInt16) : BaseIO Unit := MutByteSlice.rawStoreU16BE pa v
@[inline] def wrBe32 (pa : UInt64) (v : UInt32) : BaseIO Unit := MutByteSlice.rawStoreU32BE pa v
@[inline] def wrBe64 (pa : UInt64) (v : UInt64) : BaseIO Unit := MutByteSlice.rawStoreU64BE pa v

def fnv1a64Mem (pa : UInt64) (len : Nat) : BaseIO UInt64 :=
  fnv1a64MemU64 pa len.toUInt64

def fnv1a64Bytes (ba : @& ByteArray) (len : Nat := ba.size) : UInt64 := Id.run do
  let n := if len < ba.size then len else ba.size
  let mut h : UInt64 := 14695981039346656037
  let prime : UInt64 := 1099511628211
  for i in [:n] do
    h := (h ^^^ (ba.get! i).toUInt64) * prime
  return h

@[inline] def wr16LeMem (pa : UInt64) (v : UInt16) : BaseIO Unit := MutByteSlice.rawStoreU16LE pa v
@[inline] def wr32LeMem (pa : UInt64) (v : UInt32) : BaseIO Unit := MutByteSlice.rawStoreU32LE pa v
@[inline] def wr64LeMem (pa : UInt64) (v : UInt64) : BaseIO Unit := MutByteSlice.rawStoreU64LE pa v

@[inline] def rd16LeMem (pa : UInt64) : BaseIO UInt16 := MutByteSlice.rawLoadU16LE pa
@[inline] def rd32LeMem (pa : UInt64) : BaseIO UInt32 := MutByteSlice.rawLoadU32LE pa
@[inline] def rd64LeMem (pa : UInt64) : BaseIO UInt64 := MutByteSlice.rawLoadU64LE pa

end Hal

end SiloEl2
