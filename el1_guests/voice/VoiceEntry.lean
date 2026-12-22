/-! Pure Lean 4 Zero-C EL1 Entrypoint & HAL Bridge for `VoiceGuest` (VMID 3).

    Replaces `el1_guests/voice/shim.c` (208 LOC C -> 0 C).
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`). -/

set_option compiler.extract_closed false

namespace SiloGuests.VoiceEntry

@[extern "__ls_dmb"]            private opaque hwDmb         : BaseIO Unit
@[extern "lean_alloc_sarray"]   private opaque allocSArray   (esz : UInt32) (sz cap : UInt64) : BaseIO UInt64
@[extern "guest_rt_init"]       private opaque rtInit        (sh gb gl : UInt64) : BaseIO Unit
@[extern "guest_rt_shared_base"] private opaque rtSharedBase : BaseIO UInt64
@[extern "guest_rt_rd8"]        private opaque rtRd8         (pa : UInt64) : BaseIO UInt8
@[extern "guest_rt_rd32"]       private opaque rtRd32        (pa : UInt64) : BaseIO UInt32
@[extern "guest_rt_rd64"]       private opaque rtRd64        (pa : UInt64) : BaseIO UInt64
@[extern "guest_rt_wr8"]        private opaque rtWr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "guest_rt_wr32"]       private opaque rtWr32        (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "guest_rt_wr64"]       private opaque rtWr64        (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "guest_rt_read_bytes"] private opaque rtReadBytes   (pa : UInt64) (len : UInt32) : BaseIO UInt64
@[extern "guest_rt_write_bytes"] private opaque rtWriteBytes (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit
@[extern "guest_rt_memzero"]    private opaque rtMemzero     (pa len : UInt64) : BaseIO Unit
@[extern "guest_rt_memmove"]    private opaque rtMemmove     (dst src len : UInt64) : BaseIO Unit
@[extern "guest_rt_dcache_civac"] private opaque rtDcacheCivac (pa sz : UInt64) : BaseIO Unit
@[extern "guest_rt_time_ms"]    private opaque rtTimeMs      : BaseIO UInt64
@[extern "guest_rt_yield"]      private opaque rtYield       : BaseIO Unit
@[extern "guest_rt_console_puts"] private opaque rtConsolePuts (sPtr : UInt64) : BaseIO Unit
@[extern "guest_rt_ipc_notify"] private opaque rtIpcNotify   (t m s : UInt64) : BaseIO UInt64
@[extern "guest_rt_exit"]       private opaque rtExit        (rc : UInt64) : BaseIO Unit
@[extern "guest_rt_exc_panic"]  private opaque rtExcPanic    (tag : UInt8) (esr elr far sp : UInt64) : BaseIO Unit

@[extern "initialize_silo__guests_VoiceGuest_Main"] private opaque initVoiceGuestMain (builtin : UInt8) : IO Unit
@[extern "silo_voice_guest_main"]                   private opaque callVoiceGuestMain : BaseIO UInt64

@[inline] private def shmTotalBytes : UInt64 := 0x00200000

@[inline] private def shmInRange (sh off len : UInt64) : Bool :=
  sh != 0 && off <= shmTotalBytes && len <= (shmTotalBytes - off)

@[export vg_console_puts] def vgConsolePuts (sPtr : UInt64) : BaseIO Unit := rtConsolePuts sPtr
@[export vg_time_ms]      def vgTimeMs      : BaseIO UInt64 := rtTimeMs
@[export vg_yield]        def vgYield       : BaseIO Unit := rtYield

@[export vg_ipc_notify]
def vgIpcNotify (target reason : UInt64) : BaseIO Unit := do
  let _ ← rtIpcNotify target reason 0

@[export vg_shm_rd8]
def vgShmRd8 (off : UInt64) : BaseIO UInt8 := do
  let sh ← rtSharedBase
  if shmInRange sh off 1 then rtRd8 (sh + off) else pure 0

@[export vg_shm_wr8]
def vgShmWr8 (off : UInt64) (v : UInt8) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off 1 then rtWr8 (sh + off) v

@[export vg_shm_rd32]
def vgShmRd32 (off : UInt64) : BaseIO UInt32 := do
  let sh ← rtSharedBase
  if shmInRange sh off 4 then rtRd32 (sh + off) else pure 0

@[export vg_shm_wr32]
def vgShmWr32 (off : UInt64) (v : UInt32) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off 4 then rtWr32 (sh + off) v

@[export vg_shm_rd64]
def vgShmRd64 (off : UInt64) : BaseIO UInt64 := do
  let sh ← rtSharedBase
  if shmInRange sh off 8 then rtRd64 (sh + off) else pure 0

@[export vg_shm_wr64]
def vgShmWr64 (off : UInt64) (v : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off 8 then rtWr64 (sh + off) v

@[export vg_shm_read_bytes]
def vgShmReadBytes (off : UInt64) (len : UInt32) : BaseIO UInt64 := do
  let sh ← rtSharedBase
  if shmInRange sh off len.toUInt64 then rtReadBytes (sh + off) len
  else allocSArray 1 0 0

@[export vg_shm_write_bytes]
def vgShmWriteBytes (off baPtr : UInt64) (srcOff len : UInt32) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off len.toUInt64 then rtWriteBytes (sh + off) baPtr srcOff len

@[export vg_shm_zero]
def vgShmZero (off len : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off len then rtMemzero (sh + off) len

@[export vg_shm_move]
def vgShmMove (dstOff srcOff len : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh dstOff len && shmInRange sh srcOff len then
    rtMemmove (sh + dstOff) (sh + srcOff) len

@[export vg_shm_dmb]
def vgShmDmb : BaseIO Unit := hwDmb

@[export vg_shm_civac]
def vgShmCivac (off len : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off len && len > 0 then rtDcacheCivac (sh + off) len

@[export voice_el1_exc_panic]
def voiceEl1ExcPanic (esr elr far sp : UInt64) : BaseIO Unit :=
  rtExcPanic 86 esr elr far sp -- 'V'

@[export voice_el1_boot]
def voiceEl1Boot (_secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  rtInit sharedBase guestBase guestLimit
  let _ ← (initVoiceGuestMain 1).toBaseIO
  let rc ← callVoiceGuestMain
  rtExit rc

end SiloGuests.VoiceEntry
