/-! Pure Lean 4 Zero-C EL1 Entrypoint & HAL Bridge for `ModemDriverGuest` (VMID 5).

    Replaces `el1_guests/modem/shim.c` (96 LOC C -> 0 C).
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`). -/

set_option compiler.extract_closed false

namespace SiloGuests.ModemEntry

@[extern "guest_rt_init"]                  private opaque rtInit        (sh gb gl : UInt64) : BaseIO Unit
@[extern "guest_rt_register_blk_loopback"] private opaque rtRegBlk      (s n m : UInt64) : BaseIO Unit
@[extern "guest_rt_rd8"]                   private opaque rtRd8         (pa : UInt64) : BaseIO UInt8
@[extern "guest_rt_rd16"]                  private opaque rtRd16        (pa : UInt64) : BaseIO UInt16
@[extern "guest_rt_rd32"]                  private opaque rtRd32        (pa : UInt64) : BaseIO UInt32
@[extern "guest_rt_rd64"]                  private opaque rtRd64        (pa : UInt64) : BaseIO UInt64
@[extern "guest_rt_wr8"]                   private opaque rtWr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "guest_rt_wr16"]                  private opaque rtWr16        (pa : UInt64) (v : UInt16) : BaseIO Unit
@[extern "guest_rt_wr32"]                  private opaque rtWr32        (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "guest_rt_wr64"]                  private opaque rtWr64        (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "guest_rt_read_bytes"]            private opaque rtReadBytes   (pa : UInt64) (len : UInt32) : BaseIO UInt64
@[extern "guest_rt_write_bytes"]           private opaque rtWriteBytes  (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit
@[extern "guest_rt_memzero"]               private opaque rtMemzero     (pa len : UInt64) : BaseIO Unit
@[extern "guest_rt_memmove"]               private opaque rtMemmove     (dst src len : UInt64) : BaseIO Unit
@[extern "guest_rt_dmb"]                   private opaque rtDmb         : BaseIO Unit
@[extern "guest_rt_dcache_civac"]          private opaque rtDcacheCivac (pa sz : UInt64) : BaseIO Unit
@[extern "guest_rt_delay_ms"]              private opaque rtDelayMs     (ms : UInt64) : BaseIO Unit
@[extern "guest_rt_time_ms"]               private opaque rtTimeMs      : BaseIO UInt64
@[extern "guest_rt_yield"]                 private opaque rtYield       : BaseIO Unit
@[extern "guest_rt_console_puts"]          private opaque rtConsolePuts (sPtr : UInt64) : BaseIO Unit
@[extern "guest_rt_blk_read"]              private opaque rtBlkRead     (lba cnt dstPa : UInt64) : BaseIO UInt64
@[extern "guest_rt_doorbell"]              private opaque rtDoorbell    (dev ring widx : UInt64) : BaseIO UInt64
@[extern "guest_rt_ipc_notify"]            private opaque rtIpcNotify   (t m s : UInt64) : BaseIO UInt64
@[extern "guest_rt_l2_rx_pop"]             private opaque rtL2RxPop     (sh : UInt64) : BaseIO UInt64
@[extern "guest_rt_l2_tx_push"]            private opaque rtL2TxPush    (sh framePtr : UInt64) : BaseIO UInt8
@[extern "guest_rt_exit"]                  private opaque rtExit        (rc : UInt64) : BaseIO Unit

@[extern "initialize_silo__guests__radiomedia_RadioGuest_ModemCtrlGuest"]
private opaque initModemCtrlGuest (builtin : UInt8) : IO Unit

@[extern "silo_guest_modem_main"]
private opaque callModemMain (sharedBase guestBase guestLimit : UInt64) : BaseIO UInt64

@[export modem_guest_yield]        def mYield       : BaseIO Unit := rtYield
@[export modem_guest_rd8]          def mRd8         (pa : UInt64) : BaseIO UInt8  := rtRd8 pa
@[export modem_guest_rd16]         def mRd16        (pa : UInt64) : BaseIO UInt16 := rtRd16 pa
@[export modem_guest_rd32]         def mRd32        (pa : UInt64) : BaseIO UInt32 := rtRd32 pa
@[export modem_guest_rd64]         def mRd64        (pa : UInt64) : BaseIO UInt64 := rtRd64 pa
@[export modem_guest_wr8]          def mWr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit := rtWr8 pa v
@[export modem_guest_wr16]         def mWr16        (pa : UInt64) (v : UInt16) : BaseIO Unit := rtWr16 pa v
@[export modem_guest_wr32]         def mWr32        (pa : UInt64) (v : UInt32) : BaseIO Unit := rtWr32 pa v
@[export modem_guest_wr64]         def mWr64        (pa : UInt64) (v : UInt64) : BaseIO Unit := rtWr64 pa v
@[export modem_guest_read_bytes]   def mReadBytes   (pa : UInt64) (len : UInt32) : BaseIO UInt64 := rtReadBytes pa len
@[export modem_guest_write_bytes]  def mWriteBytes  (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit := rtWriteBytes pa baPtr off len
@[export modem_guest_memzero]      def mMemzero     (pa len : UInt64) : BaseIO Unit := rtMemzero pa len
@[export modem_guest_memmove]      def mMemmove     (dst src len : UInt64) : BaseIO Unit := rtMemmove dst src len
@[export modem_guest_dmb]          def mDmb         : BaseIO Unit := rtDmb
@[export modem_guest_dcache_clean] def mDcacheClean (pa sz : UInt64) : BaseIO Unit := rtDcacheCivac pa sz
@[export modem_guest_dcache_civac] def mDcacheCivac (pa sz : UInt64) : BaseIO Unit := rtDcacheCivac pa sz
@[export modem_guest_delay_ms]     def mDelayMs     (ms : UInt64) : BaseIO Unit := rtDelayMs ms
@[export modem_guest_time_ms]      def mTimeMs      : BaseIO UInt64 := rtTimeMs
@[export modem_guest_console_puts] def mConsolePuts (sPtr : UInt64) : BaseIO Unit := rtConsolePuts sPtr
@[export modem_guest_blk_read]     def mBlkRead     (l c d : UInt64) : BaseIO UInt64 := rtBlkRead l c d
@[export modem_guest_doorbell]     def mDoorbell    (d r w : UInt64) : BaseIO UInt64 := rtDoorbell d r w
@[export modem_guest_ipc_notify]   def mIpcNotify   (t m s : UInt64) : BaseIO UInt64 := rtIpcNotify t m s
@[export modem_guest_l2_rx_pop]    def mL2RxPop     (sh : UInt64) : BaseIO UInt64 := rtL2RxPop sh
@[export modem_guest_l2_tx_push]   def mL2TxPush    (sh framePtr : UInt64) : BaseIO UInt8 := rtL2TxPush sh framePtr

@[export modem_guest_boot]
def modemGuestBoot (_secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  rtInit sharedBase guestBase guestLimit
  let guestSpan := if guestLimit > guestBase then guestLimit - guestBase else 0
  let arenaBase :=
    if guestBase != 0 && guestSpan >= 0x00600000 then guestBase + 0x00200000
    else 0x84200000
  rtRegBlk 1000 16 (arenaBase + 0x000E0000)
  rtRegBlk 2000 1  (arenaBase + 0x000F0000)
  let _ ← (initModemCtrlGuest 1).toBaseIO
  let rc ← callModemMain sharedBase guestBase guestLimit
  rtExit rc

end SiloGuests.ModemEntry
