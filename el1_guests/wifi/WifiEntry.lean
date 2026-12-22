/-! Pure Lean 4 Zero-C EL1 Entrypoint & HAL Bridge for `WifiDriverGuest` (VMID 4).

    Replaces `el1_guests/wifi/shim.c` (150 LOC C -> 0 C).
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`). -/

set_option compiler.extract_closed false

namespace SiloGuests.WifiEntry

def __ls_aligned_globals : Array (String × Nat × Nat × Bool × Array UInt8) := #[
  ("g_wifi_live_hw", 8, 8, false, #[])
]

@[extern "__ls_vload_u8"]   private opaque hwVLoad8   (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_vload_u64"]  private opaque hwVLoad64  (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_vstore_u8"]  private opaque hwVStore8  (pa off : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "__ls_vstore_u64"] private opaque hwVStore64 (pa off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_load_u64"]   private opaque hwLoad64   (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_sym_addr"]   private opaque hwSymAddr  (sym : @& String) : BaseIO UInt64

@[extern "guest_hvc4"]                   private opaque extHvc4        (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "lean_alloc_sarray"]            private opaque allocSArray    (esz : UInt32) (sz cap : UInt64) : BaseIO UInt64
@[extern "guest_rt_init"]                private opaque rtInit         (sh gb gl : UInt64) : BaseIO Unit
@[extern "guest_rt_shared_base"]         private opaque rtSharedBase   : BaseIO UInt64
@[extern "guest_rt_rd8"]                 private opaque rtRd8          (pa : UInt64) : BaseIO UInt8
@[extern "guest_rt_rd16"]                private opaque rtRd16         (pa : UInt64) : BaseIO UInt16
@[extern "guest_rt_rd32"]                private opaque rtRd32         (pa : UInt64) : BaseIO UInt32
@[extern "guest_rt_rd64"]                private opaque rtRd64         (pa : UInt64) : BaseIO UInt64
@[extern "guest_rt_wr8"]                 private opaque rtWr8          (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "guest_rt_wr16"]                private opaque rtWr16         (pa : UInt64) (v : UInt16) : BaseIO Unit
@[extern "guest_rt_wr32"]                private opaque rtWr32         (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "guest_rt_wr64"]                private opaque rtWr64         (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "guest_rt_read_bytes"]          private opaque rtReadBytes    (pa : UInt64) (len : UInt32) : BaseIO UInt64
@[extern "guest_rt_write_bytes"]         private opaque rtWriteBytes   (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit
@[extern "guest_rt_memzero"]             private opaque rtMemzero      (pa len : UInt64) : BaseIO Unit
@[extern "guest_rt_memmove"]             private opaque rtMemmove      (dst src len : UInt64) : BaseIO Unit
@[extern "guest_rt_dmb"]                 private opaque rtDmb          : BaseIO Unit
@[extern "guest_rt_dcache_civac"]        private opaque rtDcacheCivac  (pa sz : UInt64) : BaseIO Unit
@[extern "guest_rt_delay_ms"]            private opaque rtDelayMs      (ms : UInt64) : BaseIO Unit
@[extern "guest_rt_time_ms"]             private opaque rtTimeMs       : BaseIO UInt64
@[extern "guest_rt_yield"]               private opaque rtYield        : BaseIO Unit
@[extern "guest_rt_console_puts"]        private opaque rtConsolePuts  (sPtr : UInt64) : BaseIO Unit
@[extern "guest_rt_blk_read"]            private opaque rtBlkRead      (lba cnt dstPa : UInt64) : BaseIO UInt64
@[extern "guest_rt_doorbell"]            private opaque rtDoorbell     (dev ring widx : UInt64) : BaseIO UInt64
@[extern "guest_rt_ipc_notify"]          private opaque rtIpcNotify    (t m s : UInt64) : BaseIO UInt64
@[extern "guest_rt_l2_rx_pop"]           private opaque rtL2RxPop      (sh : UInt64) : BaseIO UInt64
@[extern "guest_rt_l2_tx_push"]          private opaque rtL2TxPush     (sh framePtr : UInt64) : BaseIO UInt8
@[extern "guest_rt_exit"]                private opaque rtExit         (rc : UInt64) : BaseIO Unit

@[extern "initialize_silo__guests__radiomedia_RadioGuest_WifiCtrlGuest"]
private opaque initWifiCtrlGuest (builtin : UInt8) : IO Unit

@[extern "silo_guest_wifi_main"]
private opaque callWifiMain (sharedBase guestBase guestLimit : UInt64) : BaseIO UInt64

private def wifiIsLiveHw : BaseIO Bool := do
  let live ← hwVLoad64 (← hwSymAddr "g_wifi_live_hw") 0
  let sh ← rtSharedBase
  if live == 0 || sh == 0 then pure false
  else pure ((← rtRd32 (sh + 0x00118000)) == 0x444D4357) -- "WCMD"

private partial def copyBytes (dst src len i : UInt64) : BaseIO Unit := do
  if i < len then
    hwVStore8 (dst + i) 0 (← hwVLoad8 (src + i) 0)
    copyBytes dst src len (i + 1)

private partial def fillFallbackPmk (dst : UInt64) (slot : UInt8) (i : UInt64) : BaseIO Unit := do
  if i < 32 then
    let v : UInt8 := (0xA5 : UInt8) ^^^ slot ^^^ (i * 7).toUInt8
    hwVStore8 (dst + i) 0 v
    fillFallbackPmk dst slot (i + 1)

@[export wifi_guest_yield]        def wYield       : BaseIO Unit := rtYield
@[export wifi_guest_rd8]          def wRd8         (pa : UInt64) : BaseIO UInt8  := rtRd8 pa
@[export wifi_guest_rd16]         def wRd16        (pa : UInt64) : BaseIO UInt16 := rtRd16 pa
@[export wifi_guest_rd32]         def wRd32        (pa : UInt64) : BaseIO UInt32 := rtRd32 pa
@[export wifi_guest_rd64]         def wRd64        (pa : UInt64) : BaseIO UInt64 := rtRd64 pa
@[export wifi_guest_wr8]          def wWr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit := rtWr8 pa v
@[export wifi_guest_wr16]         def wWr16        (pa : UInt64) (v : UInt16) : BaseIO Unit := rtWr16 pa v
@[export wifi_guest_wr32]         def wWr32        (pa : UInt64) (v : UInt32) : BaseIO Unit := rtWr32 pa v
@[export wifi_guest_wr64]         def wWr64        (pa : UInt64) (v : UInt64) : BaseIO Unit := rtWr64 pa v
@[export wifi_guest_read_bytes]   def wReadBytes   (pa : UInt64) (len : UInt32) : BaseIO UInt64 := rtReadBytes pa len
@[export wifi_guest_write_bytes]  def wWriteBytes  (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit := rtWriteBytes pa baPtr off len
@[export wifi_guest_memzero]      def wMemzero     (pa len : UInt64) : BaseIO Unit := rtMemzero pa len
@[export wifi_guest_memmove]      def wMemmove     (dst src len : UInt64) : BaseIO Unit := rtMemmove dst src len
@[export wifi_guest_dmb]          def wDmb         : BaseIO Unit := rtDmb
@[export wifi_guest_dcache_civac] def wDcacheCivac (pa sz : UInt64) : BaseIO Unit := rtDcacheCivac pa sz
@[export wifi_guest_delay_ms]     def wDelayMs     (ms : UInt64) : BaseIO Unit := rtDelayMs ms
@[export wifi_guest_time_ms]      def wTimeMs      : BaseIO UInt64 := rtTimeMs
@[export wifi_guest_console_puts] def wConsolePuts (sPtr : UInt64) : BaseIO Unit := rtConsolePuts sPtr
@[export wifi_guest_doorbell]     def wDoorbell    (d r w : UInt64) : BaseIO UInt64 := rtDoorbell d r w
@[export wifi_guest_ipc_notify]   def wIpcNotify   (t m s : UInt64) : BaseIO UInt64 := rtIpcNotify t m s
@[export wifi_guest_l2_rx_pop]    def wL2RxPop     (sh : UInt64) : BaseIO UInt64 := rtL2RxPop sh
@[export wifi_guest_l2_tx_push]   def wL2TxPush    (sh framePtr : UInt64) : BaseIO UInt8 := rtL2TxPush sh framePtr

/-- `HVC_VAULT_UNSEAL = 0x0202`: unseals derived 32-byte PMK via Stage-2 `VLTU`/`VLTR` mailbox,
    zeroing shared memory immediately so zero raw PSK persists in EL1. -/
@[export wifi_guest_vault_unseal]
def wVaultUnseal (slotId : UInt32) (ssidPtr bssidPtr : UInt64) : BaseIO UInt64 := do
  let out ← allocSArray 1 32 32
  let dst := out + 24
  rtMemzero dst 32
  let sh ← rtSharedBase
  if sh != 0 then
    let req  := sh + 0x00114000
    let resp := sh + 0x00115000
    rtMemzero req  56
    rtMemzero resp 80
    rtWr32 req        0x564C5455 -- "VLTU"
    rtWr32 (req + 4)  1          -- SILO_VAULT_OP_UNSEAL_PMK
    rtWr32 (req + 8)  slotId
    let slen0 ← hwLoad64 ssidPtr 8
    let slen  := if slen0 > 32 then 32 else slen0
    rtWr32 (req + 12) slen.toUInt32
    copyBytes (req + 16) (ssidPtr + 24) slen 0
    let blen0 ← hwLoad64 bssidPtr 8
    let blen  := if blen0 > 6 then 6 else blen0
    copyBytes (req + 48) (bssidPtr + 24) blen 0
    rtDcacheCivac req 56
    let rc ← extHvc4 0x0202 0x00114000 0x00115000 0
    rtDcacheCivac resp 80
    let rmag ← rtRd32 resp
    let rst  ← rtRd32 (resp + 4)
    let klen ← rtRd32 (resp + 8)
    if rc != 0 && rmag == 0x564C5452 && rst == 0 && klen == 32 then
      copyBytes dst (resp + 16) 32 0
      rtMemzero req  56
      rtMemzero resp 80
      rtDcacheCivac resp 80
      return out
    rtMemzero req  56
    rtMemzero resp 80
    if ← wifiIsLiveHw then
      return ← allocSArray 1 0 0
  fillFallbackPmk dst (slotId &&& 0xFF).toUInt8 0
  pure out

@[export wifi_guest_blk_read]
def wBlkRead (lba cnt dstPa : UInt64) : BaseIO UInt64 := do
  let rc ← rtBlkRead lba cnt dstPa
  if rc != 0 then return rc
  if ← wifiIsLiveHw then return 0
  if dstPa != 0 && cnt > 0 && cnt <= 16 then
    rtMemzero dstPa (cnt * 4096)
    return cnt
  pure 0

@[export wifi_guest_boot]
def wifiGuestBoot (secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  hwVStore64 (← hwSymAddr "g_wifi_live_hw") 0 (if secretAddr == 0 then 1 else 0)
  rtInit sharedBase guestBase guestLimit
  let _ ← (initWifiCtrlGuest 1).toBaseIO
  let rc ← callWifiMain sharedBase guestBase guestLimit
  rtExit rc

end SiloGuests.WifiEntry
