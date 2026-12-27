/-! Pure Lean 4 Zero-C ARM64 EL1 Service Guest Runtime, Bare Libc, Mini/Alloc Heap & HAL.

    Replaces `el1_guests/silo_guest_rt_common.h` + `ln_unikernel_rt.c` for all 5 isolated
    service guests (`VMID 2..6`: `NetTls`, `Voice`, `Wifi`, `Modem`, `Media`).
    Compiled directly to ARM64 ELF64 by `lean-silicon` (`--no-main --no-init --no-boxed`).
    Zero C files, zero external libc, zero `leannative-journey-v2` C runtime. -/

set_option compiler.extract_closed false

namespace SiloGuests.GuestHal

/-! ## Declarative Static Aligned `.bss` Heap & Shared Guest Runtime State -/

def __ls_aligned_globals : Array (String × Nat × Nat × Bool × Array UInt8) := #[
  -- 768 KiB heap: well below MediaGuest RAW10 test src (0x180000) & spEl1 (0x1F0000)
  ("g_guest_heap",        786432, 16, false, #[]),
  ("g_guest_shared_base", 8,      8,  false, #[]),
  ("g_guest_base",        8,      8,  false, #[]),
  ("g_guest_limit",       8,      8,  false, #[]),
  -- Up to 4 loopback block-read mappings: (start_lba, num_blks, mem_base) x 24 B = 96 B
  ("g_blk_maps",          96,     8,  false, #[]),
  ("g_blk_map_cnt",       8,      8,  false, #[])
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
@[extern "__ls_load_u8"]    private opaque hwLoad8    (pa off : UInt64) : BaseIO UInt8
@[extern "__ls_load_u32"]   private opaque hwLoad32   (pa off : UInt64) : BaseIO UInt32
@[extern "__ls_load_u64"]   private opaque hwLoad64   (pa off : UInt64) : BaseIO UInt64
@[extern "__ls_store_u32"]  private opaque hwStore32  (pa off : UInt64) (v : UInt32) : BaseIO Unit
@[extern "__ls_store_u64"]  private opaque hwStore64  (pa off : UInt64) (v : UInt64) : BaseIO Unit
@[extern "__ls_dmb"]        private opaque hwDmb      : BaseIO Unit
@[extern "__ls_wfe"]        private opaque hwWfe      : BaseIO Unit
@[extern "__ls_sym_addr"]   private opaque hwSymAddr  (sym : @& String) : BaseIO UInt64
@[extern "__ls_alloca"]     private opaque hwAlloca   (sz : UInt64) : BaseIO UInt64

@[inline] private def hwRd8  (pa : UInt64) : BaseIO UInt8  := hwVLoad8 pa 0
@[inline] private def hwRd64 (pa : UInt64) : BaseIO UInt64 := hwVLoad64 pa 0
@[inline] private def hwWr8  (pa : UInt64) (v : UInt8)  : BaseIO Unit := hwVStore8 pa 0 v
@[inline] private def hwWr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := hwVStore64 pa 0 v

/-! ## External Minimal Assembly (`entry.S`) & `Mini` Primitives -/

@[extern "guest_hvc4"]                private opaque extHvc4 (op a0 a1 a2 : UInt64) : BaseIO UInt64
@[extern "guest_dcache_civac"]        private opaque extDcacheCivac (addr len : UInt64) : BaseIO Unit
@[extern "mini_rt_malloc"]            private opaque miniRtMalloc (sz : UInt64) : BaseIO UInt64
@[extern "mini_rt_free"]              private opaque miniRtFree   (ptr : UInt64) : BaseIO Unit
@[extern "lean_alloc_object"]         private opaque allocObj     (sz : UInt64) : BaseIO UInt64
@[extern "lean_alloc_sarray"]         private opaque allocSArray  (esz : UInt32) (sz cap : UInt64) : BaseIO UInt64
@[extern "lean_mk_string_from_bytes"] private opaque mkStringFromBytes (ptr sz : UInt64) : BaseIO String

/-! ## 1. Strict-Alignment-Safe Bare Libc -/

private partial def memcpyWords (dst src count i : UInt64) : BaseIO UInt64 := do
  if i + 8 <= count then
    hwWr64 (dst + i) (← hwRd64 (src + i))
    memcpyWords dst src count (i + 8)
  else
    pure i

private partial def memcpyBytes (dst src count i : UInt64) : BaseIO Unit := do
  if i < count then
    hwWr8 (dst + i) (← hwRd8 (src + i))
    memcpyBytes dst src count (i + 1)

private partial def memcpyBack (dst src i : UInt64) : BaseIO Unit := do
  if i > 0 then
    let im1 := i - 1
    hwWr8 (dst + im1) (← hwRd8 (src + im1))
    memcpyBack dst src im1

@[export memcpy]
def bareMemcpy (dst src count : UInt64) : BaseIO UInt64 := do
  let i8 ←
    if ((dst ||| src) &&& 7) == 0 then memcpyWords dst src count 0
    else pure 0
  memcpyBytes dst src count i8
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

/-! ## 2. Mini/Alloc Platform Heap -/

@[export silo_plat_heap]
def siloPlatHeap (outSizePtr : UInt64) : BaseIO UInt64 := do
  hwWr64 outSizePtr 786432
  hwSymAddr "g_guest_heap"

@[export rt_malloc]
def rtMalloc (sz : UInt64) : BaseIO UInt64 := miniRtMalloc sz

@[export rt_free]
def rtFree (ptr : UInt64) : BaseIO Unit :=
  if ptr == 0 then pure () else miniRtFree ptr

@[export ln_uk_heap_init]
def ukHeapInit (_start _end : UInt64) : BaseIO Unit := pure ()

@[export ln_uk_alloc_bytes]
def ukAllocBytes (sz : UInt64) : BaseIO UInt64 := rtMalloc sz

@[export ln_uk_free_bytes]
def ukFreeBytes (ptr _sz : UInt64) : BaseIO Unit := rtFree ptr

/-! ## 3. Bare-Metal Panic Traps -/

private partial def haltForever : BaseIO Unit := do
  hwWfe
  haltForever

@[export rt_stop]
def rtStop (_msg : UInt64) : BaseIO Unit := do
  let _ ← extHvc4 4 1 0 0
  haltForever

@[export lean_internal_panic]
def internalPanic (_msg : UInt64) : BaseIO Unit := do
  let _ ← extHvc4 4 1 0 0
  haltForever

@[export lean_internal_panic_out_of_memory]
def internalPanicOom : BaseIO Unit := do
  let _ ← extHvc4 4 2 0 0
  haltForever

@[export lean_internal_panic_overflow]
def internalPanicOvf : BaseIO Unit := do
  let _ ← extHvc4 4 3 0 0
  haltForever

@[export el2_fatal_halt]
def fatalHalt (_v : UInt64) : BaseIO UInt64 := do
  let _ ← extHvc4 4 5 0 0
  haltForever
  pure 0

@[export lean_internal_panic_unreachable]
def internalPanicUnreach : BaseIO UInt64 := do
  let _ ← extHvc4 4 4 0 0
  haltForever
  pure 0

@[export lean_byte_array_get_panic]
def byteArrayGetPanic : BaseIO UInt8 := do
  let _ ← extHvc4 4 6 0 0
  haltForever
  pure 0

@[export lean_byte_array_set_panic]
def byteArraySetPanic (a : UInt64) : BaseIO UInt64 := do
  let _ ← extHvc4 4 6 0 0
  haltForever
  pure a

@[export lean_array_get_borrowed_panic]
def arrayGetBorrowedPanic (defVal : UInt64) : BaseIO UInt64 := do
  let _ ← extHvc4 4 6 0 0
  haltForever
  pure defVal

/-! ## 4. Additional Pure-Lean `Init` Runtime Helpers Needed by `SiloGuests` -/

private def listRangeGo : Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc => listRangeGo i (i :: acc)

@[export l_List_range]
def listRange (n : Nat) : List Nat :=
  listRangeGo n []

private partial def listGetOptLoop (cur i : UInt64) : BaseIO UInt64 := do
  if (cur &&& 1) == 0 then
    if i == 0 then
      let val ← hwLoad64 cur 8
      if (val &&& 1) == 0 then
        let rc ← hwLoad32 val 0
        if rc != 0 && rc < 0x80000000 then
          hwStore32 val 0 (rc + 1)
      let someObj ← allocObj 16
      -- Lean ctor header: m_rc=1, m_cs_sz=0, m_other=1 (1 obj field), m_tag=1 (Option.some)
      hwStore64 someObj 0 ((1 : UInt64) ||| ((1 : UInt64) <<< 48) ||| ((1 : UInt64) <<< 56))
      hwStore64 someObj 8 val
      pure someObj
    else
      listGetOptLoop (← hwLoad64 cur 16) (i - 1)
  else
    pure 1 -- lean_box(0) = Option.none

-- Borrowed `b_lean_obj_arg xs`, owned `Nat idx`
@[export l_List_get_x3fInternal___redArg]
def listGetOptInternal (xsPtr : UInt64) (idx : Nat) : BaseIO UInt64 :=
  listGetOptLoop xsPtr idx.toUInt64

-- Borrowed `b_lean_obj_arg slice` (ctor(0, 3, 0): str, start, stop)
@[export l_String_Slice_toString]
def stringSliceToString (slicePtr : UInt64) : BaseIO String := do
  let strPtr ← hwLoad64 slicePtr 8
  let start  := (← hwLoad64 slicePtr 16) >>> 1
  let stop0  := (← hwLoad64 slicePtr 24) >>> 1
  let strSz  ← hwLoad64 strPtr 8
  let maxB   := if strSz > 0 then strSz - 1 else 0
  let stop   := if stop0 > maxB then maxB else stop0
  if start >= stop then
    mkStringFromBytes (strPtr + 32) 0
  else
    mkStringFromBytes (strPtr + 32 + start) (stop - start)

private partial def utf8SkipCont (dataPtr stop pos : UInt64) : BaseIO UInt64 := do
  if pos < stop then
    let b ← hwLoad8 dataPtr pos
    if (b &&& 0xC0) == 0x80 then
      utf8SkipCont dataPtr stop (pos + 1)
    else
      pure pos
  else
    pure pos

private partial def utf8NextNLoop (dataPtr stop absP rem : UInt64) : BaseIO UInt64 := do
  if rem == 0 || absP >= stop then
    pure absP
  else
    let nxt ← utf8SkipCont dataPtr stop (absP + 1)
    utf8NextNLoop dataPtr stop nxt (rem - 1)

-- Borrowed `b_lean_obj_arg slice`, owned `pos`, owned `n`
@[export l_String_Slice_Pos_nextn]
def stringSlicePosNextn (slicePtr : UInt64) (pos n : Nat) : BaseIO Nat := do
  let strPtr ← hwLoad64 slicePtr 8
  let start0 := (← hwLoad64 slicePtr 16) >>> 1
  let stop0  := (← hwLoad64 slicePtr 24) >>> 1
  let strSz  ← hwLoad64 strPtr 8
  let maxB   := if strSz > 0 then strSz - 1 else 0
  let stop   := if stop0 > maxB then maxB else stop0
  let start  := if start0 > stop then stop else start0
  let abs0   := start + pos.toUInt64
  let absC   := if abs0 > stop then stop else abs0
  let absF   ← utf8NextNLoop (strPtr + 32) stop absC n.toUInt64
  pure (absF - start).toNat

/-! ## 5. Shared Guest Runtime State & Loopback Block Maps -/

@[export guest_rt_init]
def guestRtInit (sharedBase guestBase guestLimit : UInt64) : BaseIO Unit := do
  hwWr64 (← hwSymAddr "g_guest_shared_base") sharedBase
  hwWr64 (← hwSymAddr "g_guest_base")        guestBase
  hwWr64 (← hwSymAddr "g_guest_limit")       guestLimit
  hwWr64 (← hwSymAddr "g_blk_map_cnt")       0

@[export guest_rt_shared_base]
def guestRtSharedBase : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_guest_shared_base")

@[export guest_rt_guest_base]
def guestRtGuestBase : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_guest_base")

@[export guest_rt_guest_limit]
def guestRtGuestLimit : BaseIO UInt64 := do
  hwRd64 (← hwSymAddr "g_guest_limit")

@[export guest_rt_register_blk_loopback]
def guestRtRegisterBlkLoopback (startLba numBlks memBase : UInt64) : BaseIO Unit := do
  let cntAddr ← hwSymAddr "g_blk_map_cnt"
  let cnt ← hwRd64 cntAddr
  if cnt < 4 then
    let base := (← hwSymAddr "g_blk_maps") + cnt * 24
    hwWr64 base        startLba
    hwWr64 (base + 8)  numBlks
    hwWr64 (base + 16) memBase
    hwWr64 cntAddr     (cnt + 1)

/-! ## 6. Strict-Alignment-Safe Volatile MMIO/SHM Primitives -/

@[export guest_rt_rd8]
def guestRtRd8 (pa : UInt64) : BaseIO UInt8 := hwRd8 pa

@[export guest_rt_rd16]
def guestRtRd16 (pa : UInt64) : BaseIO UInt16 := do
  let b0 := (← hwRd8 pa).toUInt16
  let b1 := (← hwRd8 (pa + 1)).toUInt16
  pure (b0 ||| (b1 <<< 8))

@[export guest_rt_rd32]
def guestRtRd32 (pa : UInt64) : BaseIO UInt32 := do
  let b0 := (← hwRd8 pa).toUInt32
  let b1 := (← hwRd8 (pa + 1)).toUInt32
  let b2 := (← hwRd8 (pa + 2)).toUInt32
  let b3 := (← hwRd8 (pa + 3)).toUInt32
  pure (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

@[export guest_rt_rd64]
def guestRtRd64 (pa : UInt64) : BaseIO UInt64 := do
  let lo := (← guestRtRd32 pa).toUInt64
  let hi := (← guestRtRd32 (pa + 4)).toUInt64
  pure (lo ||| (hi <<< 32))

@[export guest_rt_wr8]
def guestRtWr8 (pa : UInt64) (v : UInt8) : BaseIO Unit := hwWr8 pa v

@[export guest_rt_wr16]
def guestRtWr16 (pa : UInt64) (v : UInt16) : BaseIO Unit := do
  hwWr8 pa       (v &&& 0xFF).toUInt8
  hwWr8 (pa + 1) ((v >>> 8) &&& 0xFF).toUInt8

@[export guest_rt_wr32]
def guestRtWr32 (pa : UInt64) (v : UInt32) : BaseIO Unit := do
  hwWr8 pa       (v &&& 0xFF).toUInt8
  hwWr8 (pa + 1) ((v >>> 8) &&& 0xFF).toUInt8
  hwWr8 (pa + 2) ((v >>> 16) &&& 0xFF).toUInt8
  hwWr8 (pa + 3) ((v >>> 24) &&& 0xFF).toUInt8

@[export guest_rt_wr64]
def guestRtWr64 (pa : UInt64) (v : UInt64) : BaseIO Unit := do
  guestRtWr32 pa       (v &&& 0xFFFFFFFF).toUInt32
  guestRtWr32 (pa + 4) (v >>> 32).toUInt32

@[export guest_rt_read_bytes]
def guestRtReadBytes (pa : UInt64) (len : UInt32) : BaseIO UInt64 := do
  let l64 := len.toUInt64
  let arr ← allocSArray 1 l64 l64
  memcpyBytes (arr + 24) pa l64 0
  pure arr

@[export guest_rt_write_bytes]
def guestRtWriteBytes (pa baPtr : UInt64) (off len : UInt32) : BaseIO Unit := do
  let sz ← hwLoad64 baPtr 8
  let o64 := off.toUInt64
  let l64 := len.toUInt64
  if o64 <= sz && l64 <= sz - o64 then
    memcpyBytes pa (baPtr + 24 + o64) l64 0

@[export guest_rt_memzero]
def guestRtMemzero (pa len : UInt64) : BaseIO Unit := do
  memsetBytes pa 0 len 0
  hwDmb

@[export guest_rt_memmove]
def guestRtMemmove (dst src len : UInt64) : BaseIO Unit := do
  let _ ← bareMemmove dst src len

@[export guest_rt_dmb]
def guestRtDmb : BaseIO Unit := hwDmb

@[export guest_rt_dcache_civac]
def guestRtDcacheCivac (pa sz : UInt64) : BaseIO Unit :=
  if sz > 0 then extDcacheCivac pa sz else pure ()

/-! ## 7. HVC Wrappers (`EXIT`, `YIELD`, `NET_KICK`, `TIME_MS`, `CONSOLE`, `BLK_READ`, `DOORBELL`, `IPC_NOTIFY`) -/

@[export guest_rt_time_ms]
def guestRtTimeMs : BaseIO UInt64 :=
  extHvc4 9 0 0 0

@[export guest_rt_yield]
def guestRtYield : BaseIO Unit := do
  let _ ← extHvc4 7 0 0 0

@[export guest_rt_net_kick]
def guestRtNetKick : BaseIO Unit := do
  let _ ← extHvc4 8 0 0 0

private partial def delayLoop (t0 ms : UInt64) : BaseIO Unit := do
  let now ← extHvc4 9 0 0 0
  if now - t0 < ms then
    let _ ← extHvc4 7 0 0 0
    delayLoop t0 ms

@[export guest_rt_delay_ms]
def guestRtDelayMs (ms : UInt64) : BaseIO Unit := do
  let t0 ← extHvc4 9 0 0 0
  delayLoop t0 ms

@[export guest_rt_exit]
def guestRtExit (rc : UInt64) : BaseIO Unit := do
  let _ ← extHvc4 4 rc 0 0
  haltForever

private partial def consoleWriteLoop (ptr len off : UInt64) : BaseIO Unit := do
  if off < len then
    let rem := len - off
    let chunk := if rem > 512 then 512 else rem
    let _ ← extHvc4 10 (ptr + off) chunk 0
    consoleWriteLoop ptr len (off + chunk)

@[export guest_rt_console_write_raw]
def guestRtConsoleWriteRaw (ptr len : UInt64) : BaseIO Unit :=
  consoleWriteLoop ptr len 0

-- Borrowed `b_lean_obj_arg s`
@[export guest_rt_console_puts]
def guestRtConsolePuts (sPtr : UInt64) : BaseIO Unit := do
  let sz ← hwLoad64 sPtr 8
  if sz > 1 then
    consoleWriteLoop (sPtr + 32) (sz - 1) 0

private partial def blkLoopbackSearch (mapsBase cnt i lba cntBlks dstPa : UInt64) : BaseIO UInt64 := do
  if i < cnt then
    let entry := mapsBase + i * 24
    let s ← hwRd64 entry
    let n ← hwRd64 (entry + 8)
    let m ← hwRd64 (entry + 16)
    if lba >= s && cntBlks <= n && (lba - s) <= (n - cntBlks) then
      let src := m + (lba - s) * 4096
      let _ ← bareMemmove dstPa src (cntBlks * 4096)
      pure cntBlks
    else
      blkLoopbackSearch mapsBase cnt (i + 1) lba cntBlks dstPa
  else
    pure 0

@[export guest_rt_blk_read]
def guestRtBlkRead (lba cnt dstPa : UInt64) : BaseIO UInt64 := do
  let rc ← extHvc4 0x0203 lba cnt dstPa
  if rc != 0 then
    pure rc
  else
    let mapsBase ← hwSymAddr "g_blk_maps"
    let mapCnt   ← hwRd64 (← hwSymAddr "g_blk_map_cnt")
    blkLoopbackSearch mapsBase mapCnt 0 lba cnt dstPa

@[export guest_rt_doorbell]
def guestRtDoorbell (devId ringIdx widx : UInt64) : BaseIO UInt64 :=
  extHvc4 0x0204 devId ringIdx widx

@[export guest_rt_ipc_notify]
def guestRtIpcNotify (target mask seq : UInt64) : BaseIO UInt64 :=
  extHvc4 0x0206 target mask seq

/-! ## 8. Stage-2 L2 SPSC Ring Helpers (Matches `silo_l2_ring`: `L2_RX = 0x08000`, `L2_TX = 0x18000`) -/

@[export guest_rt_l2_rx_pop]
def guestRtL2RxPop (sharedBase : UInt64) : BaseIO UInt64 := do
  if sharedBase == 0 then
    return ← allocSArray 1 0 0
  let r := sharedBase + 0x00018000
  let t ← guestRtRd32 (r + 64)
  hwDmb
  let h ← guestRtRd32 r
  if h == t then
    return ← allocSArray 1 0 0
  let slotPa := r + 2048 + (t % 31).toUInt64 * 2048
  let len0 ← guestRtRd16 slotPa
  let len : UInt64 := if len0 > 1536 then 1536 else len0.toUInt64
  let arr ← allocSArray 1 len len
  memcpyBytes (arr + 24) (slotPa + 64) len 0
  hwDmb
  guestRtWr32 (r + 64) (t + 1)
  hwDmb
  pure arr

-- Borrowed `b_lean_obj_arg frame`
@[export guest_rt_l2_tx_push]
def guestRtL2TxPush (sharedBase framePtr : UInt64) : BaseIO UInt8 := do
  if sharedBase == 0 then return 0
  let sz ← hwLoad64 framePtr 8
  if sz == 0 || sz > 1536 then return 0
  let r := sharedBase + 0x00008000
  let h ← guestRtRd32 r
  hwDmb
  let t ← guestRtRd32 (r + 64)
  if (h - t) >= 31 then
    let drops ← guestRtRd32 (r + 132)
    guestRtWr32 (r + 132) (drops + 1)
    return 0
  let slotPa := r + 2048 + (h % 31).toUInt64 * 2048
  guestRtWr16 slotPa       sz.toUInt16
  guestRtWr16 (slotPa + 2) 0
  memcpyBytes (slotPa + 64) (framePtr + 24) sz 0
  hwDmb
  guestRtWr32 r (h + 1)
  hwDmb
  pure 1

/-! ## 9. Exception Diagnostic Banner (Pure Lean, Zero Heap Alloc) -/

private def hexChar (nib : UInt64) : UInt8 :=
  let d := (nib &&& 0xF).toUInt8
  if d < 10 then 48 + d else 87 + d

private partial def appendHex64 (buf pos v sh : UInt64) : BaseIO UInt64 := do
  hwWr8 (buf + pos) (hexChar (v >>> sh))
  if sh >= 4 then
    appendHex64 buf (pos + 1) v (sh - 4)
  else
    pure (pos + 1)

private def appendHexField (buf pos : UInt64) (c0 c1 c2 c3 : UInt8) (v : UInt64) : BaseIO UInt64 := do
  hwWr8 (buf + pos)     32 -- ' '
  hwWr8 (buf + pos + 1) c0
  hwWr8 (buf + pos + 2) c1
  hwWr8 (buf + pos + 3) c2
  hwWr8 (buf + pos + 4) c3
  hwWr8 (buf + pos + 5) 48 -- '0'
  hwWr8 (buf + pos + 6) 120 -- 'x'
  appendHex64 buf (pos + 7) v 60

@[export guest_rt_exc_panic]
def guestRtExcPanic (tag : UInt8) (esr elr far sp : UInt64) : BaseIO Unit := do
  let buf ← hwAlloca 192
  hwWr8 buf 91 -- '['
  hwWr8 (buf + 1) tag
  hwWr8 (buf + 2) 71 -- 'G'
  hwWr8 (buf + 3) 93 -- ']'
  hwWr8 (buf + 4) 32 -- ' '
  hwWr8 (buf + 5) 69 -- 'E'
  hwWr8 (buf + 6) 88 -- 'X'
  hwWr8 (buf + 7) 67 -- 'C'
  let p1 ← appendHexField buf 8  101 115 114 61 esr -- " esr="
  let p2 ← appendHexField buf p1 101 108 114 61 elr -- " elr="
  let p3 ← appendHexField buf p2 102 97  114 61 far -- " far="
  let p4 ← appendHexField buf p3 115 112 61  32 sp  -- " sp= "
  hwWr8 (buf + p4) 10 -- '\n'
  guestRtConsoleWriteRaw buf (p4 + 1)
  guestRtExit 1

end SiloGuests.GuestHal
