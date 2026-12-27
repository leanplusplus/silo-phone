/-! Pure Lean 4 Zero-C EL1 Entrypoint & HAL Bridge for `NetGuest` + `TlsProxyGuest` (VMID 2).

    Replaces `el1_guests/net_tls/shim.c` (556 LOC C -> 0 C).
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`). -/

set_option compiler.extract_closed false

namespace SiloGuests.NetTlsEntry

/-! ## Static `.bss`/`.data` Buffers (72 KiB Private TLS Arena + CapBroker JSON Scratch) -/

def __ls_aligned_globals : Array (String × Nat × Nat × Bool × Array UInt8) := #[
  ("g_tls_priv_arena", 73728, 16, false, #[]),
  ("g_cap_seq_id",     8,     8,  false, #[100, 0, 0, 0, 0, 0, 0, 0]),
  ("g_cap_req_buf",    4096,  8,  false, #[]),
  ("g_cap_resp_buf",   4096,  8,  false, #[])
]

/-! ## Generic `lean-silicon` Intrinsics & Shared `GuestHal` / Assembly Externs -/

@[extern "__ls_vload_u8"]   private opaque hwVLoad8   (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_vload_u64"]  private opaque hwVLoad64  (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_vstore_u8"]  private opaque hwVStore8  (pa off : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "__ls_vstore_u64"] private opaque hwVStore64 (pa off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_load_u8"]    private opaque hwLoad8    (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_load_u64"]   private opaque hwLoad64   (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_dmb"]        private opaque hwDmb      : BaseIO Unit
@[extern "__ls_sym_addr"]   private opaque hwSymAddr  (sym : @& String) : BaseIO UInt64
@[extern "__ls_cstr"]       private opaque hwCstr     (s : @& String) : BaseIO UInt64

@[extern "guest_hvc4"]                   private opaque extHvc4        (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "guest_read_cntpct"]            private opaque extReadCntpct  : BaseIO UInt64
@[extern "lean_alloc_sarray"]            private opaque allocSArray    (esz : UInt32) (sz cap : UInt64) : BaseIO UInt64
@[extern "guest_rt_init"]                private opaque rtInit         (sh gb gl : UInt64) : BaseIO Unit
@[extern "guest_rt_shared_base"]         private opaque rtSharedBase   : BaseIO UInt64
@[extern "guest_rt_rd8"]                 private opaque rtRd8          (pa : UInt64) : BaseIO UInt8
@[extern "guest_rt_rd32"]                private opaque rtRd32         (pa : UInt64) : BaseIO UInt32
@[extern "guest_rt_rd64"]                private opaque rtRd64         (pa : UInt64) : BaseIO UInt64
@[extern "guest_rt_wr8"]                 private opaque rtWr8          (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "guest_rt_wr32"]                private opaque rtWr32         (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "guest_rt_wr64"]                private opaque rtWr64         (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "guest_rt_read_bytes"]          private opaque rtReadBytes    (pa : UInt64) (len : UInt32) : BaseIO UInt64
@[extern "guest_rt_write_bytes"]         private opaque rtWriteBytes   (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit
@[extern "guest_rt_memzero"]             private opaque rtMemzero      (pa len : UInt64) : BaseIO Unit
@[extern "guest_rt_memmove"]             private opaque rtMemmove      (dst src len : UInt64) : BaseIO Unit
@[extern "guest_rt_dcache_civac"]        private opaque rtDcacheCivac  (pa sz : UInt64) : BaseIO Unit
@[extern "guest_rt_time_ms"]             private opaque rtTimeMs       : BaseIO UInt64
@[extern "guest_rt_yield"]               private opaque rtYield        : BaseIO Unit
@[extern "guest_rt_net_kick"]            private opaque rtNetKick      : BaseIO Unit
@[extern "guest_rt_console_puts"]        private opaque rtConsolePuts  (sPtr : UInt64) : BaseIO Unit
@[extern "guest_rt_ipc_notify"]          private opaque rtIpcNotify    (t m s : UInt64) : BaseIO UInt64
@[extern "guest_rt_exit"]                private opaque rtExit         (rc : UInt64) : BaseIO Unit
@[extern "guest_rt_exc_panic"]           private opaque rtExcPanic     (tag : UInt8) (esr elr far sp : UInt64) : BaseIO Unit

@[extern "initialize_silo__guests_NetGuest_Main"] private opaque initNetGuestMain (builtin : UInt8) : IO Unit
@[extern "silo_net_guest_main"]                   private opaque callNetGuestMain : BaseIO UInt64

@[inline] private def shmTotalBytes : UInt64 := 0x00200000
@[inline] private def privArenaSize : UInt64 := 73728

@[inline] private def shmInRange (sh off len : UInt64) : Bool :=
  sh != 0 && off <= shmTotalBytes && len <= (shmTotalBytes - off)

@[inline] private def privInRange (off len : UInt64) : Bool :=
  off <= privArenaSize && len <= (privArenaSize - off)

private partial def copyBytesLoop (dst src len i : UInt64) : BaseIO Unit := do
  if i < len then
    hwVStore8 (dst + i) 0 (← hwVLoad8 (src + i) 0)
    copyBytesLoop dst src len (i + 1)

private partial def copyCstrBytes (dst src maxLen i : UInt64) : BaseIO UInt64 := do
  if i < maxLen then
    let b ← hwLoad8 src i
    if b != 0 then
      hwVStore8 (dst + i) 0 b
      copyCstrBytes dst src maxLen (i + 1)
    else
      pure i
  else
    pure i

/-! ## Console, Timer, Scheduler & IPC Externs -/

@[export ng_console_puts] def ngConsolePuts (sPtr : UInt64) : BaseIO Unit := rtConsolePuts sPtr
@[export ng_time_ms]      def ngTimeMs      : BaseIO UInt64 := rtTimeMs
@[export ng_yield]        def ngYield       : BaseIO Unit := rtYield
@[export ng_net_kick]     def ngNetKick     : BaseIO Unit := rtNetKick

@[export ng_ipc_notify]
def ngIpcNotify (target reason : UInt64) : BaseIO Unit := do
  let _ ← rtIpcNotify target reason 0

/-! ## `random.bytes` via Stage-2 CapBroker JSON SPSC Ring (+ `CNTPCT_EL0` Fallback) -/

private partial def appendCstrLoop (buf pos src i : UInt64) : BaseIO UInt64 := do
  let b ← hwLoad8 src i
  if b != 0 then
    hwVStore8 (buf + pos) 0 b
    appendCstrLoop buf (pos + 1) src (i + 1)
  else
    pure pos

private partial def writeDecDigitsRev (tmp pos v : UInt64) : BaseIO UInt64 := do
  if v > 0 && pos < 24 then
    let d := (v % 10).toUInt8 + 48
    hwVStore8 (tmp + pos) 0 d
    writeDecDigitsRev tmp (pos + 1) (v / 10)
  else
    pure pos

private partial def copyRevLoop (dst dstPos tmp n : UInt64) : BaseIO UInt64 := do
  if n > 0 then
    let b ← hwVLoad8 (tmp + n - 1) 0
    hwVStore8 (dst + dstPos) 0 b
    copyRevLoop dst (dstPos + 1) tmp (n - 1)
  else
    pure dstPos

private def writeU64Dec (buf pos v : UInt64) : BaseIO UInt64 := do
  if v == 0 then
    hwVStore8 (buf + pos) 0 48
    pure (pos + 1)
  else
    let tmp := buf + 3900
    let n ← writeDecDigitsRev tmp 0 v
    copyRevLoop buf pos tmp n

private def hexNibble (c : UInt8) : UInt32 :=
  if c >= 48 && c <= 57 then (c - 48).toUInt32
  else if c >= 97 && c <= 102 then (c - 97 + 10).toUInt32
  else if c >= 65 && c <= 70 then (c - 65 + 10).toUInt32
  else 0xFFFFFFFF

private partial def findHexValueStart (buf len i : UInt64) : BaseIO UInt64 := do
  -- Look for `"hex":` (0x22 0x68 0x65 0x78 0x22 0x3A)
  if i + 7 <= len then
    let b0 ← hwVLoad8 (buf + i) 0
    let b1 ← hwVLoad8 (buf + i + 1) 0
    let b2 ← hwVLoad8 (buf + i + 2) 0
    let b3 ← hwVLoad8 (buf + i + 3) 0
    let b4 ← hwVLoad8 (buf + i + 4) 0
    let b5 ← hwVLoad8 (buf + i + 5) 0
    if b0 == 0x22 && b1 == 0x68 && b2 == 0x65 && b3 == 0x78 && b4 == 0x22 && b5 == 0x3A then
      let mut p := i + 6
      while p < len && ((← hwVLoad8 (buf + p) 0) == 32) do
        p := p + 1
      if p < len && (← hwVLoad8 (buf + p) 0) == 0x22 then
        return p + 1
    findHexValueStart buf len (i + 1)
  else
    pure 0xFFFFFFFFFFFFFFFF

private partial def decodeHexBytes (src dst count i : UInt64) : BaseIO Bool := do
  if i < count then
    let hi := hexNibble (← hwVLoad8 (src + i * 2) 0)
    let lo := hexNibble (← hwVLoad8 (src + i * 2 + 1) 0)
    if hi > 15 || lo > 15 then
      pure false
    else
      hwVStore8 (dst + i) 0 (((hi <<< 4) ||| lo).toUInt8)
      decodeHexBytes src dst count (i + 1)
  else
    pure true

private partial def popCapRespLoop (respRing wantId respBuf : UInt64) : BaseIO UInt64 := do
  let t ← rtRd32 (respRing + 64)
  hwDmb
  let h ← rtRd32 respRing
  if h == t then return 0
  let ridx := (t % 8).toUInt64
  let slotPa := respRing + 4096 + ridx * 16384
  rtDcacheCivac slotPa 16384
  let len0 ← rtRd32 slotPa
  let outId ← rtRd64 (slotPa + 8)
  let len := if len0.toUInt64 > 4095 then 4095 else len0.toUInt64
  copyBytesLoop respBuf (slotPa + 64) len 0
  hwVStore8 (respBuf + len) 0 0
  hwDmb
  rtWr32 (respRing + 64) (t + 1)
  hwDmb
  rtDcacheCivac respRing 192
  if outId == wantId && len > 0 then
    pure len
  else
    popCapRespLoop respRing wantId respBuf

private def tryCapRandomBytes (dst count : UInt64) : BaseIO Bool := do
  let sh ← rtSharedBase
  if sh == 0 then return false
  -- This guest's own pair of rings (ServiceAbi.netCapReqRingOff). It cannot see the app's pair.
  let reqRing  := sh + 0x00120000
  let respRing := sh + 0x00150000
  rtDcacheCivac reqRing 192
  rtDcacheCivac respRing 192
  if (← rtRd32 (reqRing + 128)) != 0x4A534E31 || (← rtRd32 (respRing + 128)) != 0x4A534E31 then
    return false
  let seqAddr ← hwSymAddr "g_cap_seq_id"
  let id ← hwVLoad64 seqAddr 0
  hwVStore64 seqAddr 0 (id + 1)
  let reqBuf ← hwSymAddr "g_cap_req_buf"
  -- Build: {"id":<id>,"name":"random.bytes","args":{"count":<count>}}
  let p0 ← appendCstrLoop reqBuf 0  (← hwCstr "{\"id\":") 0
  let p1 ← writeU64Dec    reqBuf p0 id
  let p2 ← appendCstrLoop reqBuf p1 (← hwCstr ",\"name\":\"random.bytes\",\"args\":{\"count\":") 0
  let p3 ← writeU64Dec    reqBuf p2 count
  let p4 ← appendCstrLoop reqBuf p3 (← hwCstr "}}") 0
  hwVStore8 (reqBuf + p4) 0 0

  let h ← rtRd32 reqRing
  hwDmb
  let t ← rtRd32 (reqRing + 64)
  if (h - t) >= 8 then
    let drops ← rtRd32 (reqRing + 132)
    rtWr32 (reqRing + 132) (drops + 1)
    return false
  let sidx := (h % 8).toUInt64
  let slotPa := reqRing + 4096 + sidx * 16384
  rtWr32 slotPa       p4.toUInt32
  rtWr32 (slotPa + 4) 0
  rtWr64 (slotPa + 8) id
  copyBytesLoop (slotPa + 64) reqBuf p4 0
  hwDmb
  rtWr32 reqRing (h + 1)
  hwDmb
  rtDcacheCivac slotPa (64 + p4)
  rtDcacheCivac reqRing 192

  if (← extHvc4 0x0200 0 0 0) == 0 then return false
  rtDcacheCivac respRing 192
  let respBuf ← hwSymAddr "g_cap_resp_buf"
  let rlen ← popCapRespLoop respRing id respBuf
  if rlen == 0 then return false
  let hexStart ← findHexValueStart respBuf rlen 0
  if hexStart == 0xFFFFFFFFFFFFFFFF || hexStart + count * 2 > rlen then return false
  decodeHexBytes (respBuf + hexStart) dst count 0

private partial def splitmixFill (dst count i z : UInt64) : BaseIO Unit := do
  if i < count then
    let z' := z + 0x9E3779B97F4A7C15
    let x := (z' ^^^ (z' >>> 30)) * 0xBF58476D1CE4E5B9
    let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
    let x := x ^^^ (x >>> 31)
    hwVStore8 (dst + i) 0 (x &&& 0xFF).toUInt8
    splitmixFill dst count (i + 1) z'

@[export ng_cap_random_bytes]
def ngCapRandomBytes (count0 : UInt32) : BaseIO UInt64 := do
  let cnt : UInt64 := if count0 > 512 then 512 else count0.toUInt64
  let arr ← allocSArray 1 cnt cnt
  let dst := arr + 24
  if ← tryCapRandomBytes dst cnt then
    return arr
  let seqAddr ← hwSymAddr "g_cap_seq_id"
  let seq ← hwVLoad64 seqAddr 0
  hwVStore64 seqAddr 0 (seq + 1)
  let z0 := (← extReadCntpct) ^^^ (seq * 0x9E3779B97F4A7C15)
  splitmixFill dst cnt 0 z0
  pure arr

/-! ## `HVC_VAULT_UNSEAL` & `HVC_VAULT_SIGN` (`0x0202`, `VSVC` @ `0x110000`) -/

@[export ng_vault_unseal]
def ngVaultUnseal (appIdPtr originPtr kindPtr : UInt64) : BaseIO UInt64 := do
  let sh ← rtSharedBase
  if sh == 0 then
    return ← allocSArray 1 0 0
  let v := sh + 0x00110000
  rtMemzero v 864
  rtWr32 v       0x56535643 -- "VSVC"
  rtWr32 (v + 4) 1          -- LN_VAULT_OP_UNSEAL
  let al ← copyCstrBytes (v + 32)  (appIdPtr + 32)  63  0
  let ol ← copyCstrBytes (v + 96)  (originPtr + 32) 127 0
  let kl ← copyCstrBytes (v + 288) (kindPtr + 32)   63  0
  rtWr32 (v + 12) al.toUInt32
  rtWr32 (v + 16) ol.toUInt32
  rtWr32 (v + 24) kl.toUInt32
  rtDcacheCivac v 864
  let rc ← extHvc4 0x0202 1 0x00110000 ol
  rtDcacheCivac v 864
  let mag ← rtRd32 v
  let st  ← rtRd32 (v + 8)
  let outLen := (← rtRd32 (v + 28)).toUInt64
  if rc != 0 && mag == 0x56535643 && st == 1 && outLen > 0 && outLen <= 512 then
    let out ← allocSArray 1 outLen outLen
    copyBytesLoop (out + 24) (v + 352) outLen 0
    rtMemzero (v + 352) 512
    rtDcacheCivac (v + 352) 512
    return out
  rtMemzero (v + 352) 512
  rtDcacheCivac (v + 352) 512
  allocSArray 1 0 0

@[export ng_vault_sign]
def ngVaultSign (appIdPtr originPtr keyIdPtr digest32Ptr : UInt64) : BaseIO UInt64 := do
  let dlen ← hwLoad64 digest32Ptr 8
  let sh ← rtSharedBase
  if dlen != 32 || sh == 0 then
    return ← allocSArray 1 0 0
  let v := sh + 0x00110000
  rtMemzero v 864
  rtWr32 v       0x56535643 -- "VSVC"
  rtWr32 (v + 4) 0          -- LN_VAULT_OP_SIGN
  let al ← copyCstrBytes (v + 32)  (appIdPtr + 32)  63  0
  let ol ← copyCstrBytes (v + 96)  (originPtr + 32) 127 0
  let kl ← copyCstrBytes (v + 224) (keyIdPtr + 32)  63  0
  rtWr32 (v + 12) al.toUInt32
  rtWr32 (v + 16) ol.toUInt32
  rtWr32 (v + 20) kl.toUInt32
  rtWr32 (v + 24) 32
  copyBytesLoop (v + 288) (digest32Ptr + 24) 32 0
  rtDcacheCivac v 864
  let rc ← extHvc4 0x0202 0 0x00110000 32
  rtDcacheCivac v 864
  let mag ← rtRd32 v
  let st  ← rtRd32 (v + 8)
  let outLen ← rtRd32 (v + 28)
  if rc != 0 && mag == 0x56535643 && st == 1 && outLen == 64 then
    let out ← allocSArray 1 64 64
    copyBytesLoop (out + 24) (v + 352) 64 0
    return out
  allocSArray 1 0 0

/-! ## `ln_uk_ctrl` Network Config Getters (`sharedBase + 0x0800`) -/

@[export ng_net_mac]
def ngNetMac : BaseIO UInt64 := do
  let arr ← allocSArray 1 6 6
  let dst := arr + 24
  let sh ← rtSharedBase
  let mut nz : UInt8 := 0
  if sh != 0 then
    let base := sh + 0x0800 + 32 -- offsetof(struct ln_uk_ctrl, net_mac) = 32
    let b0 ← rtRd8 base;       hwVStore8 dst 0 b0;       nz := nz ||| b0
    let b1 ← rtRd8 (base + 1); hwVStore8 (dst + 1) 0 b1; nz := nz ||| b1
    let b2 ← rtRd8 (base + 2); hwVStore8 (dst + 2) 0 b2; nz := nz ||| b2
    let b3 ← rtRd8 (base + 3); hwVStore8 (dst + 3) 0 b3; nz := nz ||| b3
    let b4 ← rtRd8 (base + 4); hwVStore8 (dst + 4) 0 b4; nz := nz ||| b4
    let b5 ← rtRd8 (base + 5); hwVStore8 (dst + 5) 0 b5; nz := nz ||| b5
  if nz == 0 then
    hwVStore8 dst 0 0x02
    hwVStore8 (dst + 1) 0 0x53
    hwVStore8 (dst + 2) 0 0x49
    hwVStore8 (dst + 3) 0 0x4C
    hwVStore8 (dst + 4) 0 0x4F
    hwVStore8 (dst + 5) 0 0x02
  pure arr

@[export ng_net_link_up]
def ngNetLinkUp : BaseIO UInt8 := do
  let sh ← rtSharedBase
  if sh == 0 then pure 0
  else pure (if (← rtRd8 (sh + 0x0800 + 38)) != 0 then 1 else 0)

@[export ng_net_ip]
def ngNetIp : BaseIO UInt32 := do
  let sh ← rtSharedBase
  if sh == 0 then pure 0 else rtRd32 (sh + 0x0800 + 40)

@[export ng_net_gw]
def ngNetGw : BaseIO UInt32 := do
  let sh ← rtSharedBase
  if sh == 0 then pure 0 else rtRd32 (sh + 0x0800 + 44)

@[export ng_net_mask]
def ngNetMask : BaseIO UInt32 := do
  let sh ← rtSharedBase
  if sh == 0 then pure 0 else rtRd32 (sh + 0x0800 + 48)

@[export ng_net_dns]
def ngNetDns : BaseIO UInt32 := do
  let sh ← rtSharedBase
  if sh == 0 then pure 0 else rtRd32 (sh + 0x0800 + 52)

/-! ## Bounded 2 MiB Stage-2 Shared-Memory `MemBus` Externs -/

@[export ng_shm_rd8]
def ngShmRd8 (off : UInt64) : BaseIO UInt8 := do
  let sh ← rtSharedBase
  if shmInRange sh off 1 then rtRd8 (sh + off) else pure 0

@[export ng_shm_wr8]
def ngShmWr8 (off : UInt64) (v : UInt8) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off 1 then rtWr8 (sh + off) v

@[export ng_shm_rd32]
def ngShmRd32 (off : UInt64) : BaseIO UInt32 := do
  let sh ← rtSharedBase
  if shmInRange sh off 4 then rtRd32 (sh + off) else pure 0

@[export ng_shm_wr32]
def ngShmWr32 (off : UInt64) (v : UInt32) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off 4 then rtWr32 (sh + off) v

@[export ng_shm_rd64]
def ngShmRd64 (off : UInt64) : BaseIO UInt64 := do
  let sh ← rtSharedBase
  if shmInRange sh off 8 then rtRd64 (sh + off) else pure 0

@[export ng_shm_wr64]
def ngShmWr64 (off : UInt64) (v : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off 8 then rtWr64 (sh + off) v

@[export ng_shm_read_bytes]
def ngShmReadBytes (off : UInt64) (len : UInt32) : BaseIO UInt64 := do
  let sh ← rtSharedBase
  if shmInRange sh off len.toUInt64 then rtReadBytes (sh + off) len
  else allocSArray 1 0 0

@[export ng_shm_write_bytes]
def ngShmWriteBytes (off baPtr : UInt64) (srcOff len : UInt32) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off len.toUInt64 then rtWriteBytes (sh + off) baPtr srcOff len

@[export ng_shm_zero]
def ngShmZero (off len : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off len then rtMemzero (sh + off) len

@[export ng_shm_move]
def ngShmMove (dstOff srcOff len : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh dstOff len && shmInRange sh srcOff len then
    rtMemmove (sh + dstOff) (sh + srcOff) len

@[export ng_shm_dmb]
def ngShmDmb : BaseIO Unit := hwDmb

@[export ng_shm_civac]
def ngShmCivac (off len : UInt64) : BaseIO Unit := do
  let sh ← rtSharedBase
  if shmInRange sh off len && len > 0 then rtDcacheCivac (sh + off) len

/-! ## Bounded 72 KiB Private TLS Arena `MemBus` Externs -/

@[export ng_priv_rd8]
def ngPrivRd8 (off : UInt64) : BaseIO UInt8 := do
  if privInRange off 1 then rtRd8 ((← hwSymAddr "g_tls_priv_arena") + off) else pure 0

@[export ng_priv_wr8]
def ngPrivWr8 (off : UInt64) (v : UInt8) : BaseIO Unit := do
  if privInRange off 1 then rtWr8 ((← hwSymAddr "g_tls_priv_arena") + off) v

@[export ng_priv_rd32]
def ngPrivRd32 (off : UInt64) : BaseIO UInt32 := do
  if privInRange off 4 then rtRd32 ((← hwSymAddr "g_tls_priv_arena") + off) else pure 0

@[export ng_priv_wr32]
def ngPrivWr32 (off : UInt64) (v : UInt32) : BaseIO Unit := do
  if privInRange off 4 then rtWr32 ((← hwSymAddr "g_tls_priv_arena") + off) v

@[export ng_priv_rd64]
def ngPrivRd64 (off : UInt64) : BaseIO UInt64 := do
  if privInRange off 8 then rtRd64 ((← hwSymAddr "g_tls_priv_arena") + off) else pure 0

@[export ng_priv_wr64]
def ngPrivWr64 (off : UInt64) (v : UInt64) : BaseIO Unit := do
  if privInRange off 8 then rtWr64 ((← hwSymAddr "g_tls_priv_arena") + off) v

@[export ng_priv_read_bytes]
def ngPrivReadBytes (off : UInt64) (len : UInt32) : BaseIO UInt64 := do
  if privInRange off len.toUInt64 then rtReadBytes ((← hwSymAddr "g_tls_priv_arena") + off) len
  else allocSArray 1 0 0

@[export ng_priv_write_bytes]
def ngPrivWriteBytes (off baPtr : UInt64) (srcOff len : UInt32) : BaseIO Unit := do
  if privInRange off len.toUInt64 then rtWriteBytes ((← hwSymAddr "g_tls_priv_arena") + off) baPtr srcOff len

@[export ng_priv_zero]
def ngPrivZero (off len : UInt64) : BaseIO Unit := do
  if privInRange off len then rtMemzero ((← hwSymAddr "g_tls_priv_arena") + off) len

@[export ng_priv_move]
def ngPrivMove (dstOff srcOff len : UInt64) : BaseIO Unit := do
  if privInRange dstOff len && privInRange srcOff len then
    let base ← hwSymAddr "g_tls_priv_arena"
    rtMemmove (base + dstOff) (base + srcOff) len

/-! ## EL1 Exception Trap & Boot Entrypoints (`entry.S` -> `net_tls_el1_boot`) -/

@[export net_tls_el1_exc_panic]
def netTlsEl1ExcPanic (esr elr far sp : UInt64) : BaseIO Unit :=
  rtExcPanic 78 esr elr far sp -- 'N'

@[export net_tls_el1_boot]
def netTlsEl1Boot (_secretAddr sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  rtInit sharedBase guestBase guestLimit
  let _ ← (initNetGuestMain 1).toBaseIO
  let rc ← callNetGuestMain
  rtExit rc

end SiloGuests.NetTlsEntry
