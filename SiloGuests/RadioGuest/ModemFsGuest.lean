import SiloPlatform.Types
import SiloPlatform.StopOnBadIndex

/-! Pure-Lean 4 EL1 ModemDriverGuest Read-Only F2FS Parser (`efs`, `modem_userdata`,
    `persist`) & RFC 1951/1952 Gunzip (`RF_CFG_*.gz`).

    - Ported from `SiloEl2.ModemFs` to run inside an isolated EL1 guest.
    - All block reads go exclusively through `HVC_BLK_READ = 0x0203` (zero UFS MMIO).
    - All scratch/cache buffers live inside the guest's S2MPU-caged arena. -/

namespace RadioGuest

namespace ModemFsGuest

/-! ## 1. Freestanding EL1 Guest HAL Externs -/

@[extern "modem_guest_rd8"]           opaque rd8         (pa : UInt64) : BaseIO UInt8
@[extern "modem_guest_rd16"]          opaque rd16LeMem   (pa : UInt64) : BaseIO UInt16
@[extern "modem_guest_rd32"]          opaque rd32LeMem   (pa : UInt64) : BaseIO UInt32
@[extern "modem_guest_rd64"]          opaque rd64LeMem   (pa : UInt64) : BaseIO UInt64
@[extern "modem_guest_wr8"]           opaque wr8         (pa : UInt64) (v : UInt8)  : BaseIO Unit
@[extern "modem_guest_wr16"]          opaque wr16LeMem   (pa : UInt64) (v : UInt16) : BaseIO Unit
@[extern "modem_guest_wr32"]          opaque wr32LeMem   (pa : UInt64) (v : UInt32) : BaseIO Unit
@[extern "modem_guest_wr64"]          opaque wr64LeMem   (pa : UInt64) (v : UInt64) : BaseIO Unit
@[extern "modem_guest_read_bytes"]    opaque readBytes   (pa : UInt64) (len : UInt32) : BaseIO ByteArray
@[extern "modem_guest_write_bytes"]   opaque writeBytes  (pa : UInt64) (ba : @& ByteArray) (off len : UInt32) : BaseIO Unit
@[extern "modem_guest_memzero"]       opaque memzero     (pa len : UInt64) : BaseIO Unit
@[extern "modem_guest_memmove"]       opaque memmove     (dst src len : UInt64) : BaseIO Unit
@[extern "modem_guest_dmb"]           opaque dmb         : BaseIO Unit
@[extern "modem_guest_dcache_clean"]  opaque dcacheClean (pa sz : UInt64) : BaseIO Unit
@[extern "modem_guest_dcache_civac"]  opaque dcacheCivac (pa sz : UInt64) : BaseIO Unit
@[extern "modem_guest_delay_ms"]      opaque delayMs     (ms : UInt64) : BaseIO Unit
@[extern "modem_guest_time_ms"]       opaque timeMs      : BaseIO UInt64
@[extern "modem_guest_yield"]         opaque hvcYield    : BaseIO Unit
@[extern "modem_guest_console_puts"]  opaque consolePuts (s : @& String) : BaseIO Unit
@[extern "modem_guest_blk_read"]      opaque hvcBlkRead  (lba cnt dstPa : UInt64) : BaseIO UInt64
@[extern "modem_guest_doorbell"]      opaque hvcDoorbell (devId ringIdx widx : UInt64) : BaseIO UInt64
@[extern "modem_guest_ipc_notify"]    opaque hvcIpcNotify (target eventMask seq : UInt64) : BaseIO UInt64
@[extern "modem_guest_l2_rx_pop"]     opaque l2RxPop     (sharedBase : UInt64) : BaseIO ByteArray
@[extern "modem_guest_l2_tx_push"]    opaque l2TxPush    (sharedBase : UInt64) (frame : @& ByteArray) : BaseIO UInt8

def defaultModemArenaBase : UInt64 := 0x84200000
def offGzScratch          : UInt64 := 0x00100000 -- 64 KiB Huffman + bitreader state
def offF2fsCache          : UInt64 := 0x00110000 -- 64 KiB F2FS RO block cache

initialize arenaBaseRef : IO.Ref UInt64 ← IO.mkRef defaultModemArenaBase

def setArenaBase (base : UInt64) : BaseIO Unit :=
  arenaBaseRef.set base

@[inline] private def gzScratchPa : BaseIO UInt64 := do return (← arenaBaseRef.get) + offGzScratch
@[inline] private def f2fsCachePa : BaseIO UInt64 := do return (← arenaBaseRef.get) + offF2fsCache

@[inline] private def f2fsTmpBlkPa   (c : UInt64) : UInt64 := c + 0x0000
@[inline] private def f2fsNatBlkPa   (c : UInt64) : UInt64 := c + 0x1000
@[inline] private def f2fsInodeBlkPa (c : UInt64) : UInt64 := c + 0x2000
@[inline] private def f2fsDnodeBlkPa (c : UInt64) : UInt64 := c + 0x3000
@[inline] private def f2fsIndBlkPa   (c : UInt64) : UInt64 := c + 0x4000
@[inline] private def f2fsDataBlkPa  (c : UInt64) : UInt64 := c + 0x5000
@[inline] private def f2fsDirBlkPa   (c : UInt64) : UInt64 := c + 0x6000

private def gzLitCntPa  (huffPa : UInt64) : UInt64 := huffPa + 0x0000
private def gzLitSymPa  (huffPa : UInt64) : UInt64 := huffPa + 0x0020
private def gzDistCntPa (huffPa : UInt64) : UInt64 := huffPa + 0x0280
private def gzDistSymPa (huffPa : UInt64) : UInt64 := huffPa + 0x02A0
private def gzClCntPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0500
private def gzClSymPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0520
private def gzLensPa    (huffPa : UInt64) : UInt64 := huffPa + 0x0780
private def gzClLensPa  (huffPa : UInt64) : UInt64 := huffPa + 0x0900
private def gzOffsPa    (huffPa : UInt64) : UInt64 := huffPa + 0x0920
private def gzBsPosPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0980
private def gzBsEndPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0984
private def gzBsBufPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0988
private def gzBsCntPa   (huffPa : UInt64) : UInt64 := huffPa + 0x098C
private def gzBsSymPa   (huffPa : UInt64) : UInt64 := huffPa + 0x0990

/-! ## 2. Hardware Config (`resolveHwCfgMatch`) & IEEE CRC-32 -/

structure HwCfgMatch where
  hwinfo    : UInt32 := 0
  rfid      : UInt32 := 0
  rfCfgName : String := ""

def resolveHwCfgMatch (plat prod sku rfSub : UInt32) : HwCfgMatch :=
  if plat == 6 && prod == 8 then
    if sku == 0 then
      if rfSub == 1 then
        { hwinfo := 321, rfid := 225, rfCfgName := "RF_CFG_ea3a795ef09e64478197c078addb9ad0ce3bd680" }
      else
        { hwinfo := 321, rfid := 223, rfCfgName := "RF_CFG_49d098cb5398eb12b7b5d140ce9c1c66efd59d24" }
    else
      if rfSub == 1 then
        { hwinfo := 322, rfid := 226, rfCfgName := "RF_CFG_917bb7fcdbb951283b74a41aecc38749e3a52ab1" }
      else
        { hwinfo := 322, rfid := 224, rfCfgName := "RF_CFG_917f608791d5d5fa3eb1b5fe1d72151501f75023" }
  else
    if sku == 0 then
      { hwinfo := 273, rfid := 423, rfCfgName := "RF_CFG_3a248b1daec887bdee2b7c354d1d3bc319ce4bdc" }
    else
      { hwinfo := 274, rfid := 424, rfCfgName := "RF_CFG_e5e51da1fc7d740f358f02168d7f1193ffb5bdd4" }

@[inline]
private def crc32Step (crc b : UInt32) : UInt32 := Id.run do
  let mut c := crc ^^^ b
  for _ in [:8] do
    c := if (c &&& 1) != 0 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
  return c

private partial def crc32PhysLoop (pa endPa : UInt64) (crc : UInt32) : BaseIO UInt32 := do
  if pa >= endPa then return crc ^^^ 0xFFFFFFFF
  let b ← rd8 pa
  crc32PhysLoop (pa + 1) endPa (crc32Step crc b.toUInt32)

def crc32Phys (pa len : UInt64) : BaseIO UInt32 :=
  crc32PhysLoop pa (pa + len) 0xFFFFFFFF

def crc32Bytes (b : @& ByteArray) : UInt32 := Id.run do
  let mut c : UInt32 := 0xFFFFFFFF
  for i in [:b.size] do
    c := crc32Step c (b.get! i).toUInt32
  return c ^^^ 0xFFFFFFFF

/-! ## 3. Zero-Heap RFC 1951/1952 Gunzip (`gunzipMem`) -/

@[inline] private def gzLenBase (i : Nat) : UInt32 :=
  match i with
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 9 | 7 => 10
  | 8 => 11 | 9 => 13 | 10 => 15 | 11 => 17 | 12 => 19 | 13 => 23 | 14 => 27 | 15 => 31
  | 16 => 35 | 17 => 43 | 18 => 51 | 19 => 59 | 20 => 67 | 21 => 83 | 22 => 99 | 23 => 115
  | 24 => 131 | 25 => 163 | 26 => 195 | 27 => 227 | 28 => 258 | _ => 0

@[inline] private def gzLenExtra (i : Nat) : UInt32 :=
  if i < 8 then 0 else if i < 12 then 1 else if i < 16 then 2 else if i < 20 then 3
  else if i < 24 then 4 else if i < 28 then 5 else 0

@[inline] private def gzDistBase (i : Nat) : UInt32 :=
  match i with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 9 | 7 => 13
  | 8 => 17 | 9 => 25 | 10 => 33 | 11 => 49 | 12 => 65 | 13 => 97 | 14 => 129 | 15 => 193
  | 16 => 257 | 17 => 385 | 18 => 513 | 19 => 769 | 20 => 1025 | 21 => 1537 | 22 => 2049 | 23 => 3073
  | 24 => 4097 | 25 => 6145 | 26 => 8193 | 27 => 12289 | 28 => 16385 | 29 => 24577 | _ => 0

@[inline] private def gzDistExtra (i : Nat) : UInt32 :=
  if i < 4 then 0 else ((i.toUInt32 - 2) >>> 1)

@[inline] private def gzClOrder (i : Nat) : Nat :=
  match i with
  | 0 => 16 | 1 => 17 | 2 => 18 | 3 => 0 | 4 => 8 | 5 => 7 | 6 => 9 | 7 => 6
  | 8 => 10 | 9 => 5 | 10 => 11 | 11 => 4 | 12 => 12 | 13 => 3 | 14 => 13 | 15 => 2
  | 16 => 14 | 17 => 1 | 18 => 15 | _ => 0

private partial def gzFillBits (srcPa : UInt64) (endPos pos bitbuf bitcnt need : UInt32) : BaseIO (Bool × UInt32 × UInt32 × UInt32) := do
  if bitcnt >= need then return (true, pos, bitbuf, bitcnt)
  if pos >= endPos then return (false, pos, bitbuf, bitcnt)
  let b ← rd8 (srcPa + pos.toUInt64)
  let bitbuf' := bitbuf ||| (b.toUInt32 <<< bitcnt)
  gzFillBits srcPa endPos (pos + 1) bitbuf' (bitcnt + 8) need

private def gzReadBits (huffPa : UInt64) (srcPa : UInt64) (n : UInt32) : BaseIO (Option UInt32) := do
  let endPos ← rd32LeMem (gzBsEndPa huffPa)
  let pos    ← rd32LeMem (gzBsPosPa huffPa)
  let bitbuf ← rd32LeMem (gzBsBufPa huffPa)
  let bitcnt ← rd32LeMem (gzBsCntPa huffPa)
  let (ok, pos', buf', cnt') ← gzFillBits srcPa endPos pos bitbuf bitcnt n
  if !ok then return none
  let mask : UInt32 := if n == 0 then 0 else ((1 : UInt32) <<< n) - 1
  let v := buf' &&& mask
  wr32LeMem (gzBsPosPa huffPa) pos'
  wr32LeMem (gzBsBufPa huffPa) (buf' >>> n)
  wr32LeMem (gzBsCntPa huffPa) (cnt' - n)
  return some v

private def gzBuildHuff (huffPa cntPa symPa lensPa : UInt64) (n : UInt32) : BaseIO Bool := do
  for b in [:16] do
    wr16LeMem (cntPa + (b * 2).toUInt64) 0
  for i in [:n.toNat] do
    let l ← rd8 (lensPa + i.toUInt64)
    if l > 15 then return false
    let cp := cntPa + l.toUInt64 * 2
    let c ← rd16LeMem cp
    wr16LeMem cp (c + 1)
  let c0 ← rd16LeMem cntPa
  if c0.toUInt32 == n then return true
  let mut left : UInt32 := 1
  for len in [1:16] do
    left := left <<< 1
    let c ← rd16LeMem (cntPa + (len * 2).toUInt64)
    if left < c.toUInt32 then return false
    left := left - c.toUInt32
  wr16LeMem (gzOffsPa huffPa + 2) 0
  for len in [1:15] do
    let prevO ← rd16LeMem (gzOffsPa huffPa + (len * 2).toUInt64)
    let prevC ← rd16LeMem (cntPa + (len * 2).toUInt64)
    wr16LeMem (gzOffsPa huffPa + ((len + 1) * 2).toUInt64) (prevO + prevC)
  for i in [:n.toNat] do
    let l ← rd8 (lensPa + i.toUInt64)
    if l != 0 then
      let op := gzOffsPa huffPa + l.toUInt64 * 2
      let off ← rd16LeMem op
      wr16LeMem op (off + 1)
      wr16LeMem (symPa + off.toUInt64 * 2) i.toUInt16
  return true

private partial def gzDecodeLoop (huffPa srcPa endPos cntPa symPa : UInt64)
    (len code first index pos bitbuf bitcnt : UInt32) : BaseIO Bool := do
  if len > 15 then return false
  let mut pos' := pos
  let mut buf' := bitbuf
  let mut cnt' := bitcnt
  if cnt' < 1 then
    if pos' >= endPos.toUInt32 then return false
    let b ← rd8 (srcPa + pos'.toUInt64)
    buf' := buf' ||| (b.toUInt32 <<< cnt')
    cnt' := cnt' + 8
    pos' := pos' + 1
  let bit : UInt32 := buf' &&& 1
  buf' := buf' >>> 1
  cnt' := cnt' - 1
  let code' := code ||| bit
  let c ← rd16LeMem (cntPa + len.toUInt64 * 2)
  let cntU : UInt32 := c.toUInt32
  if code' >= first && (code' - first) < cntU then
    let symIdx := (index + (code' - first)).toUInt64
    let sym ← rd16LeMem (symPa + symIdx * 2)
    wr32LeMem (gzBsPosPa huffPa) pos'
    wr32LeMem (gzBsBufPa huffPa) buf'
    wr32LeMem (gzBsCntPa huffPa) cnt'
    wr32LeMem (gzBsSymPa huffPa) sym.toUInt32
    return true
  gzDecodeLoop huffPa srcPa endPos cntPa symPa (len + 1) (code' <<< 1) ((first + cntU) <<< 1) (index + cntU) pos' buf' cnt'

@[inline]
private def gzDecode (huffPa srcPa cntPa symPa : UInt64) : BaseIO (Option UInt32) := do
  let endPos ← rd32LeMem (gzBsEndPa huffPa)
  let pos    ← rd32LeMem (gzBsPosPa huffPa)
  let bitbuf ← rd32LeMem (gzBsBufPa huffPa)
  let bitcnt ← rd32LeMem (gzBsCntPa huffPa)
  let ok ← gzDecodeLoop huffPa srcPa endPos.toUInt64 cntPa symPa 1 0 0 0 pos bitbuf bitcnt
  if !ok then return none
  let sym ← rd32LeMem (gzBsSymPa huffPa)
  return some sym

private partial def gzSkipCstr (srcPa pos endPos : UInt64) : BaseIO (Option UInt64) := do
  if pos >= endPos then return none
  let b ← rd8 (srcPa + pos)
  if b == 0 then return some (pos + 1)
  gzSkipCstr srcPa (pos + 1) endPos

private partial def gzReadDynLensLoop (huffPa srcPa : UInt64) (idx total : UInt32) : BaseIO Bool := do
  if idx >= total then return true
  match ← gzDecode huffPa srcPa (gzClCntPa huffPa) (gzClSymPa huffPa) with
  | none => return false
  | some sym =>
    if sym < 16 then
      wr8 (gzLensPa huffPa + idx.toUInt64) sym.toUInt8
      gzReadDynLensLoop huffPa srcPa (idx + 1) total
    else
      let (val, repOpt) ←
        if sym == 16 then
          if idx == 0 then pure ((0 : UInt8), none)
          else
            let pv ← rd8 (gzLensPa huffPa + (idx - 1).toUInt64)
            let ex ← gzReadBits huffPa srcPa 2
            pure (pv, ex.map (· + 3))
        else if sym == 17 then
          let ex ← gzReadBits huffPa srcPa 3
          pure ((0 : UInt8), ex.map (· + 3))
        else if sym == 18 then
          let ex ← gzReadBits huffPa srcPa 7
          pure ((0 : UInt8), ex.map (· + 11))
        else
          pure ((0 : UInt8), none)
      match repOpt with
      | none => return false
      | some rep =>
        if idx + rep > total then return false
        for r in [:rep.toNat] do
          wr8 (gzLensPa huffPa + (idx.toNat + r).toUInt64) val
        gzReadDynLensLoop huffPa srcPa (idx + rep) total

private partial def gzCopyMatchLoop (dstPa opos dist rem : UInt64) : BaseIO Unit := do
  if rem == 0 then return ()
  let b ← rd8 (dstPa + opos - dist)
  wr8 (dstPa + opos) b
  gzCopyMatchLoop dstPa (opos + 1) dist (rem - 1)

private partial def gzDecodeStreamLoop (huffPa srcPa dstPa outCap opos : UInt64) : BaseIO (UInt32 × UInt64) := do
  match ← gzDecode huffPa srcPa (gzLitCntPa huffPa) (gzLitSymPa huffPa) with
  | none => return (12, opos)
  | some sym =>
    if sym < 256 then
      if opos >= outCap then return (7, opos)
      wr8 (dstPa + opos) sym.toUInt8
      gzDecodeStreamLoop huffPa srcPa dstPa outCap (opos + 1)
    else if sym == 256 then
      return (0, opos)
    else
      let lidx := sym - 257
      if lidx >= 29 then return (12, opos)
      let some lex ← gzReadBits huffPa srcPa (gzLenExtra lidx.toNat) | return (12, opos)
      let length := gzLenBase lidx.toNat + lex
      let some dsym ← gzDecode huffPa srcPa (gzDistCntPa huffPa) (gzDistSymPa huffPa) | return (13, opos)
      if dsym >= 30 then return (13, opos)
      let some dex ← gzReadBits huffPa srcPa (gzDistExtra dsym.toNat) | return (13, opos)
      let dist := gzDistBase dsym.toNat + dex
      if dist.toUInt64 > opos || length.toUInt64 > outCap - opos then return (14, opos)
      gzCopyMatchLoop dstPa opos dist.toUInt64 length.toUInt64
      gzDecodeStreamLoop huffPa srcPa dstPa outCap (opos + length.toUInt64)

private partial def gzBlockLoop (huffPa srcPa dstPa outCap opos : UInt64) : BaseIO (UInt32 × UInt64) := do
  let some bfinal ← gzReadBits huffPa srcPa 1 | return (5, opos)
  let some btype  ← gzReadBits huffPa srcPa 2 | return (5, opos)
  let mut opos' := opos
  if btype == 0 then
    let mut pos ← rd32LeMem (gzBsPosPa huffPa)
    let mut bitbuf ← rd32LeMem (gzBsBufPa huffPa)
    let mut bitcnt ← rd32LeMem (gzBsCntPa huffPa)
    let rem := bitcnt &&& 7
    bitbuf := bitbuf >>> rem
    bitcnt := bitcnt - rem
    while bitcnt >= 8 do
      pos := pos - 1
      bitcnt := bitcnt - 8
    wr32LeMem (gzBsBufPa huffPa) 0
    wr32LeMem (gzBsCntPa huffPa) 0
    let endPos ← rd32LeMem (gzBsEndPa huffPa)
    if pos + 4 > endPos then return (6, opos')
    let b0 ← rd8 (srcPa + pos.toUInt64)
    let b1 ← rd8 (srcPa + pos.toUInt64 + 1)
    let b2 ← rd8 (srcPa + pos.toUInt64 + 2)
    let b3 ← rd8 (srcPa + pos.toUInt64 + 3)
    let blen : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8)
    let nlen : UInt32 := b2.toUInt32 ||| (b3.toUInt32 <<< 8)
    pos := pos + 4
    wr32LeMem (gzBsPosPa huffPa) pos
    if (blen ^^^ 0xFFFF) != nlen then return (6, opos')
    if blen > endPos - pos || blen.toUInt64 > outCap - opos' then return (7, opos')
    memmove (dstPa + opos') (srcPa + pos.toUInt64) blen.toUInt64
    wr32LeMem (gzBsPosPa huffPa) (pos + blen)
    opos' := opos' + blen.toUInt64
  else if btype == 1 || btype == 2 then
    if btype == 1 then
      for i in [:144] do wr8 (gzLensPa huffPa + i.toUInt64) 8
      for i in [144:256] do wr8 (gzLensPa huffPa + i.toUInt64) 9
      for i in [256:280] do wr8 (gzLensPa huffPa + i.toUInt64) 7
      for i in [280:288] do wr8 (gzLensPa huffPa + i.toUInt64) 8
      if !(← gzBuildHuff huffPa (gzLitCntPa huffPa) (gzLitSymPa huffPa) (gzLensPa huffPa) 288) then return (8, opos')
      for i in [:30] do wr8 (gzLensPa huffPa + i.toUInt64) 5
      if !(← gzBuildHuff huffPa (gzDistCntPa huffPa) (gzDistSymPa huffPa) (gzLensPa huffPa) 30) then return (8, opos')
    else
      let some bHlit  ← gzReadBits huffPa srcPa 5 | return (9, opos')
      let some bHdist ← gzReadBits huffPa srcPa 5 | return (9, opos')
      let some bHclen ← gzReadBits huffPa srcPa 4 | return (9, opos')
      let hlit  := bHlit + 257
      let hdist := bHdist + 1
      let hclen := bHclen + 4
      if hlit > 286 || hdist > 30 then return (9, opos')
      for i in [:19] do wr8 (gzClLensPa huffPa + i.toUInt64) 0
      for i in [:hclen.toNat] do
        let some v ← gzReadBits huffPa srcPa 3 | return (9, opos')
        wr8 (gzClLensPa huffPa + (gzClOrder i).toUInt64) v.toUInt8
      if !(← gzBuildHuff huffPa (gzClCntPa huffPa) (gzClSymPa huffPa) (gzClLensPa huffPa) 19) then return (9, opos')
      let total := hlit + hdist
      if !(← gzReadDynLensLoop huffPa srcPa 0 total) then return (10, opos')
      let l256 ← rd8 (gzLensPa huffPa + 256)
      if l256 == 0 then return (11, opos')
      if !(← gzBuildHuff huffPa (gzLitCntPa huffPa) (gzLitSymPa huffPa) (gzLensPa huffPa) hlit) then return (11, opos')
      if !(← gzBuildHuff huffPa (gzDistCntPa huffPa) (gzDistSymPa huffPa) (gzLensPa huffPa + hlit.toUInt64) hdist) then return (11, opos')
    let (err, opos'') ← gzDecodeStreamLoop huffPa srcPa dstPa outCap opos'
    if err != 0 then return (err, opos'')
    opos' := opos''
  else
    return (5, opos')
  if bfinal == 0 then gzBlockLoop huffPa srcPa dstPa outCap opos'
  else return (0, opos')

/-- Decompresses gzip stream `[srcPa .. srcPa + srcLen)` into `[dstPa .. dstPa + dstCap)`.
    Returns `(errCode, outLen, outCrc)` where `errCode == 0` on success. -/
def gunzipMem (srcPa srcLen dstPa dstCap : UInt64) (huffPa? : Option UInt64 := none) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let huffPa ← match huffPa? with | some p => pure p | none => gzScratchPa
  if srcPa == 0 || dstPa == 0 || srcLen < 18 then return (1, 0, 0)
  let m0 ← rd8 srcPa
  let m1 ← rd8 (srcPa + 1)
  let m2 ← rd8 (srcPa + 2)
  if m0 != 0x1F || m1 != 0x8B || m2 != 0x08 then return (2, 0, 0)
  let flg ← rd8 (srcPa + 3)
  if (flg &&& 0xE0) != 0 then return (3, 0, 0)
  let mut pos : UInt64 := 10
  let endPos : UInt64 := srcLen - 8
  if (flg &&& 0x04) != 0 then
    if pos + 2 > endPos then return (4, 0, 0)
    let xlen ← rd16LeMem (srcPa + pos)
    pos := pos + 2
    if xlen.toUInt64 > endPos - pos then return (4, 0, 0)
    pos := pos + xlen.toUInt64
  if (flg &&& 0x08) != 0 then
    match ← gzSkipCstr srcPa pos endPos with
    | none => return (4, 0, 0)
    | some p => pos := p
  if (flg &&& 0x10) != 0 then
    match ← gzSkipCstr srcPa pos endPos with
    | none => return (4, 0, 0)
    | some p => pos := p
  if (flg &&& 0x02) != 0 then
    if pos + 2 > endPos then return (4, 0, 0)
    pos := pos + 2
  wr32LeMem (gzBsPosPa huffPa) pos.toUInt32
  wr32LeMem (gzBsEndPa huffPa) endPos.toUInt32
  wr32LeMem (gzBsBufPa huffPa) 0
  wr32LeMem (gzBsCntPa huffPa) 0
  let (err, opos) ← gzBlockLoop huffPa srcPa dstPa dstCap 0
  if err != 0 then return (err, opos.toUInt32, 0)
  let trPa := srcPa + srcLen - 8
  let trCrc ← rd32LeMem trPa
  let trSz  ← rd32LeMem (trPa + 4)
  let crc ← crc32Phys dstPa opos
  let outLen := opos.toUInt32
  if crc != trCrc || outLen != trSz then return (15, outLen, crc)
  return (0, outLen, crc)

/-! ## 4. Read-Only F2FS Reader (`HVC_BLK_READ = 0x0203`) -/

structure F2fsNatJournalEntry where
  nid : UInt32
  ino : UInt32
  blk : UInt32

structure F2fsCtx where
  valid       : Bool := false
  partLba     : UInt64 := 0
  blksPerSeg  : UInt32 := 0
  totalBlocks : UInt64 := 0
  cpBlkaddr   : UInt32 := 0
  natBlkaddr  : UInt32 := 0
  rootIno     : UInt32 := 0
  cpPayload   : UInt32 := 0
  feature     : UInt32 := 0
  cpVer       : UInt64 := 0
  cpBaseBlk   : UInt32 := 0
  cpFlags     : UInt32 := 0
  cpTotalBlks : UInt32 := 0
  cpStartSum  : UInt32 := 0
  nextFreeNid : UInt32 := 0
  sitBmSz     : UInt32 := 0
  natBmSz     : UInt32 := 0
  natBmOff    : UInt32 := 0
  natBm       : ByteArray := ByteArray.emptyWithCapacity 0
  nj          : Array F2fsNatJournalEntry := #[]

structure F2fsFile where
  valid       : Bool := false
  ino         : UInt32 := 0
  blkaddr     : UInt32 := 0
  flags       : UInt32 := 0
  addrOff     : UInt32 := 0
  xattrU32    : UInt32 := 0
  size        : UInt64 := 0
  blocks      : UInt64 := 0
  inlineFlags : UInt8 := 0

private structure F2fsCacheState where
  natValid    : Bool := false
  natPartLba  : UInt64 := 0
  natBlkNr    : UInt32 := 0
  fileValid   : Bool := false
  filePartLba : UInt64 := 0
  fileIno     : UInt32 := 0
  dnid        : UInt32 := 0
  inid        : UInt32 := 0
  dataFblk    : UInt32 := 0xFFFFFFFF
  deriving Inhabited

initialize f2fsCacheRef : IO.Ref F2fsCacheState ← IO.mkRef {}

def f2fsResetCache : BaseIO Unit :=
  f2fsCacheRef.set {}

/-- Reads a single 4 KiB F2FS block via `HVC_BLK_READ = 0x0203`. -/
private def f2fsReadBlk (partLba blk dstPa : UInt64) : BaseIO Bool := do
  if partLba == 0 then return false
  let got ← hvcBlkRead (partLba + blk) 1 dstPa
  return got >= 1

private def f2fsParseNj (jhdrPa : UInt64) : BaseIO (Array F2fsNatJournalEntry) := do
  let nRaw ← rd16LeMem jhdrPa
  let n := if nRaw.toNat > 38 then 38 else nRaw.toNat
  let mut arr := Array.mkEmpty n
  for i in [:n] do
    let e := jhdrPa + 2 + i.toUInt64 * 13
    let nid ← rd32LeMem e
    let ino ← rd32LeMem (e + 5)
    let blk ← rd32LeMem (e + 9)
    arr := arr.push { nid, ino, blk }
  return arr

private def f2fsNatBmBit (fs : F2fsCtx) (blockOff : UInt32) : BaseIO Bool := do
  let byteIdx := blockOff >>> 3
  if byteIdx >= fs.natBmSz then return false
  let byteVal ←
    if byteIdx.toNat < fs.natBm.size then
      pure (fs.natBm.get! byteIdx.toNat)
    else
      let c ← f2fsCachePa
      let absOff := fs.natBmOff + byteIdx
      let blk := fs.cpBaseBlk.toUInt64 + (absOff >>> 12).toUInt64
      if !(← f2fsReadBlk fs.partLba blk (f2fsTmpBlkPa c)) then
        pure 0
      else
        rd8 (f2fsTmpBlkPa c + (absOff &&& 0xFFF).toUInt64)
  let bitMask : UInt8 := ((1 : UInt8) <<< (7 - (blockOff &&& 7)).toUInt8)
  return (byteVal &&& bitMask) != 0

private def f2fsLookupNat (fs : F2fsCtx) (nid : UInt32) : BaseIO (Option (UInt32 × UInt32)) := do
  if !fs.valid || nid == 0 then return none
  for ent in fs.nj do
    if ent.nid == nid then
      if ent.blk == 0 then return none
      return some (ent.ino, ent.blk)
  let blkNr := nid / 455
  let idx   := nid % 455
  let st ← f2fsCacheRef.get
  let c ← f2fsCachePa
  let natPa := f2fsNatBlkPa c
  if !st.natValid || st.natPartLba != fs.partLba || st.natBlkNr != blkNr then
    let mut pblk := fs.natBlkaddr + (blkNr <<< 1) - (blkNr &&& (fs.blksPerSeg - 1))
    if ← f2fsNatBmBit fs blkNr then
      pblk := pblk + fs.blksPerSeg
    if !(← f2fsReadBlk fs.partLba pblk.toUInt64 natPa) then
      return none
    f2fsCacheRef.set { st with natValid := true, natPartLba := fs.partLba, natBlkNr := blkNr }
  let entPa := natPa + idx.toUInt64 * 9
  let ino ← rd32LeMem (entPa + 1)
  let blk ← rd32LeMem (entPa + 5)
  if blk == 0 then return none
  return some (ino, blk)

def f2fsMount (partLba : UInt64) : BaseIO (Option F2fsCtx) := do
  if partLba == 0 then return none
  f2fsResetCache
  let c ← f2fsCachePa
  let tmpPa := f2fsTmpBlkPa c
  let mut sbOk := false
  for sblk in [0, 1] do
    if ← f2fsReadBlk partLba sblk.toUInt64 tmpPa then
      if (← rd32LeMem (tmpPa + 0x400)) == 0xF2F52010 then
        sbOk := true
        break
  if !sbOk then return none
  let sbPa := tmpPa + 0x400
  let logBlksz ← rd32LeMem (sbPa + 0x10)
  let logBseg  ← rd32LeMem (sbPa + 0x14)
  if logBlksz != 12 || logBseg > 16 then return none
  let blksPerSeg : UInt32 := (1 : UInt32) <<< logBseg
  let totalBlocks ← rd64LeMem (sbPa + 0x28)
  let cpBlkaddr   ← rd32LeMem (sbPa + 0x4C)
  let natBlkaddr  ← rd32LeMem (sbPa + 0x54)
  let rootIno     ← rd32LeMem (sbPa + 0x60)
  let cpPayload   ← rd32LeMem (sbPa + 0x680)
  let feature     ← rd32LeMem (sbPa + 0x884)
  let mut havePack := false
  let mut bestVer : UInt64 := 0
  let mut bestBase : UInt32 := 0
  for p in [0, 1] do
    let pbase := cpBlkaddr + p.toUInt32 * blksPerSeg
    if ← f2fsReadBlk partLba pbase.toUInt64 tmpPa then
      let ver1 ← rd64LeMem (tmpPa + 0x00)
      let total ← rd32LeMem (tmpPa + 0x88)
      if total >= 2 && total <= blksPerSeg then
        if ← f2fsReadBlk partLba (pbase + total - 1).toUInt64 tmpPa then
          let ver2 ← rd64LeMem (tmpPa + 0x00)
          if ver1 == ver2 && (!havePack || ver1 > bestVer) then
            havePack := true
            bestVer := ver1
            bestBase := pbase
  if !havePack then return none
  if !(← f2fsReadBlk partLba bestBase.toUInt64 tmpPa) then return none
  let cpFlags     ← rd32LeMem (tmpPa + 0x84)
  let cpTotalBlks ← rd32LeMem (tmpPa + 0x88)
  let cpStartSum  ← rd32LeMem (tmpPa + 0x8C)
  let nextFreeNid ← rd32LeMem (tmpPa + 0x98)
  let sitBmSz     ← rd32LeMem (tmpPa + 0x9C)
  let natBmSz     ← rd32LeMem (tmpPa + 0xA0)
  let curData0    ← rd32LeMem (tmpPa + 0x54)
  let natBmOff : UInt32 :=
    if (cpFlags &&& 0x400) != 0 then 0x0C4
    else if cpPayload > 0 then 0x0C0
    else 0x0C0 + sitBmSz
  let copyLen := if natBmSz > 4096 then 4096 else natBmSz
  let mut natBm := ByteArray.emptyWithCapacity copyLen.toNat
  let mut copied : UInt32 := 0
  while copied < copyLen do
    let absOff := natBmOff + copied
    let blkRel := absOff >>> 12
    let inBlk  := absOff &&& 0xFFF
    let avail  := 4096 - inBlk
    let take   := if avail < copyLen - copied then avail else copyLen - copied
    if !(← f2fsReadBlk partLba (bestBase + blkRel).toUInt64 tmpPa) then break
    for i in [:take.toNat] do
      let b ← rd8 (tmpPa + inBlk.toUInt64 + i.toUInt64)
      natBm := natBm.push b
    copied := copied + take
  let mut nj : Array F2fsNatJournalEntry := #[]
  if (cpFlags &&& 0x04) != 0 then
    if cpStartSum < cpTotalBlks then
      if ← f2fsReadBlk partLba (bestBase + cpStartSum).toUInt64 tmpPa then
        nj ← f2fsParseNj tmpPa
  else if curData0 != 0xFFFFFFFF then
    let baseSum : UInt32 := if (cpFlags &&& 0x21) != 0 then 6 else 3
    if cpTotalBlks >= baseSum + 2 then
      let sblk := bestBase + cpTotalBlks - (baseSum + 1)
      if ← f2fsReadBlk partLba sblk.toUInt64 tmpPa then
        if (← rd8 (tmpPa + 0xFFB)) == 0 then
          nj ← f2fsParseNj (tmpPa + 0xE00)
  return some {
    valid := true, partLba, blksPerSeg, totalBlocks, cpBlkaddr, natBlkaddr, rootIno,
    cpPayload, feature, cpVer := bestVer, cpBaseBlk := bestBase, cpFlags, cpTotalBlks,
    cpStartSum, nextFreeNid, sitBmSz, natBmSz, natBmOff, natBm, nj
  }

private def f2fsInodeAddrOff (fs : F2fsCtx) (nodePa : UInt64) : BaseIO (UInt32 × UInt32 × UInt32) := do
  let inl ← rd8 (nodePa + 0x03)
  let extraBRaw ← if (inl &&& 0x20) != 0 then rd16LeMem (nodePa + 0x168) else pure 0
  let extraB : UInt32 := if extraBRaw.toUInt32 > 512 || (extraBRaw.toUInt32 &&& 3) != 0 then 0 else extraBRaw.toUInt32
  let xattrU32 : UInt32 ←
    if (inl &&& 0x01) != 0 then
      if (inl &&& 0x20) != 0 && (fs.feature &&& 0x40) != 0 then
        let x ← rd16LeMem (nodePa + 0x16A)
        pure x.toUInt32
      else
        pure 50
    else
      pure 0
  let usedU32 := (extraB >>> 2) + xattrU32
  let addrs := if usedU32 < 923 then 923 - usedU32 else 0
  return (0x168 + extraB, xattrU32, addrs)

private def f2fsFillFile (fs : F2fsCtx) (nodePa : UInt64) (ino blk : UInt32) : BaseIO F2fsFile := do
  let size   ← rd64LeMem (nodePa + 0x10)
  let blocks ← rd64LeMem (nodePa + 0x18)
  let flags  ← rd32LeMem (nodePa + 0x50)
  let inl    ← rd8 (nodePa + 0x03)
  let (addrOff, xattrU32, _) ← f2fsInodeAddrOff fs nodePa
  return { valid := true, ino, blkaddr := blk, flags, addrOff, xattrU32, size, blocks, inlineFlags := inl }

private def f2fsBytesEq (pa : UInt64) (target : @& ByteArray) (len : UInt32) : BaseIO Bool := do
  if len.toNat != target.size then return false
  for i in [:target.size] do
    let b ← rd8 (pa + i.toUInt64)
    if b != target.get! i then return false
  return true

private partial def f2fsScanDentries (basePa nr bmBytes deRel fnRel bit : UInt64) (target : @& ByteArray) : BaseIO UInt32 := do
  if bit >= nr then return 0
  let byteIdx := bit >>> 3
  if byteIdx >= bmBytes then
    return ← f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + 1) target
  let bmByte ← rd8 (basePa + byteIdx)
  if ((bmByte >>> (bit &&& 7).toUInt8) &&& 1) == 0 then
    return ← f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + 1) target
  let de := basePa + deRel + bit * 11
  let dino ← rd32LeMem (de + 4)
  let dlen ← rd16LeMem (de + 8)
  if dlen == 0 then
    return ← f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + 1) target
  let slots := ((dlen.toUInt64 + 7) / 8)
  if bit + slots > nr then return 0
  if dino != 0 then
    if ← f2fsBytesEq (basePa + fnRel + bit * 8) target dlen.toUInt32 then
      return dino
  f2fsScanDentries basePa nr bmBytes deRel fnRel (bit + slots) target

private def f2fsCheckInodeTarget (fs : F2fsCtx) (ino : UInt32) (wantDir : Bool) : BaseIO (Option (UInt32 × F2fsFile)) := do
  let c ← f2fsCachePa
  let tmpPa := f2fsTmpBlkPa c
  match ← f2fsLookupNat fs ino with
  | none => return none
  | some (natIno, fblk) =>
    if natIno != ino || fblk == 0 || fblk.toUInt64 >= fs.totalBlocks then return none
    if !(← f2fsReadBlk fs.partLba fblk.toUInt64 tmpPa) then return none
    let fm ← rd16LeMem tmpPa
    let ftype := fm &&& 0xF000
    if wantDir then
      if ftype != 0x4000 then return none
      return some (ino, { valid := true, ino, blkaddr := fblk })
    else
      if ftype != 0x8000 then return none
      let f ← f2fsFillFile fs tmpPa ino fblk
      return some (ino, f)

def f2fsFindInDir (fs : F2fsCtx) (dirIno : UInt32) (name : String) (wantDir : Bool := false) : BaseIO (Option F2fsFile) := do
  if !fs.valid || dirIno == 0 then return none
  let c ← f2fsCachePa
  let dirPa := f2fsDirBlkPa c
  let dataPa := f2fsDataBlkPa c
  let tmpPa := f2fsTmpBlkPa c
  match ← f2fsLookupNat fs dirIno with
  | none => return none
  | some (natIno, rblk) =>
    if natIno != dirIno || rblk == 0 || rblk.toUInt64 >= fs.totalBlocks then return none
    if !(← f2fsReadBlk fs.partLba rblk.toUInt64 dirPa) then return none
    let rmode ← rd16LeMem dirPa
    if (rmode &&& 0xF000) != 0x4000 then return none
    let (addrOff, _, addrs) ← f2fsInodeAddrOff fs dirPa
    let inl ← rd8 (dirPa + 0x03)
    let target := name.toUTF8
    let mut foundIno : UInt32 := 0
    if (inl &&& 0x04) != 0 then
      let maxInl := if addrs > 1 then 4 * (addrs - 1) else 0
      let nr := (maxInl * 8) / 153
      let bmB := (nr + 7) / 8
      if maxInl >= 19 * nr + bmB && nr > 0 then
        let resB := maxInl - (19 * nr + bmB)
        let deRel := bmB + resB
        let fnRel := deRel + 11 * nr
        foundIno ← f2fsScanDentries (dirPa + addrOff.toUInt64 + 4) nr.toUInt64 bmB.toUInt64
          deRel.toUInt64 fnRel.toUInt64 0 target
    else
      let rsz ← rd64LeMem (dirPa + 0x10)
      let mut dblks := ((rsz + 4095) >>> 12).toUInt32
      if dblks > addrs then dblks := addrs
      if dblks > 64 then dblks := 64
      for b in [:dblks.toNat] do
        if foundIno != 0 then break
        let db ← rd32LeMem (dirPa + addrOff.toUInt64 + b.toUInt64 * 4)
        if db != 0 && db.toUInt64 < fs.totalBlocks then
          if ← f2fsReadBlk fs.partLba db.toUInt64 dataPa then
            foundIno ← f2fsScanDentries dataPa 214 27 0x1E 0x950 0 target
    if foundIno != 0 then
      match ← f2fsCheckInodeTarget fs foundIno wantDir with
      | some (_, f) => return some f
      | none => pure ()
    if dirIno == fs.rootIno && !wantDir then
      let lim := if fs.nextFreeNid > 2048 then 2048 else fs.nextFreeNid
      let mut nid : UInt32 := 4
      while nid < lim do
        match ← f2fsLookupNat fs nid with
        | some (natI, fblk) =>
          if natI == nid && fblk != 0 && fblk.toUInt64 < fs.totalBlocks then
            if ← f2fsReadBlk fs.partLba fblk.toUInt64 tmpPa then
              let fm ← rd16LeMem tmpPa
              if (fm &&& 0xF000) == 0x8000 then
                let nlen ← rd32LeMem (tmpPa + 0x58)
                if nlen > 0 && nlen <= 255 then
                  if ← f2fsBytesEq (tmpPa + 0x5C) target nlen then
                    let f ← f2fsFillFile fs tmpPa nid fblk
                    return some f
        | none => pure ()
        nid := nid + 1
    return none

private def f2fsMapBlock (fs : F2fsCtx) (f : F2fsFile) (fblk : UInt32) : BaseIO UInt32 := do
  let c ← f2fsCachePa
  let inodePa := f2fsInodeBlkPa c
  let dnodePa := f2fsDnodeBlkPa c
  let indPa   := f2fsIndBlkPa c
  let usedU32 := ((f.addrOff - 0x168) >>> 2) + f.xattrU32
  let addrsIn := if usedU32 < 923 then 923 - usedU32 else 0
  if fblk < addrsIn then
    return ← rd32LeMem (inodePa + f.addrOff.toUInt64 + fblk.toUInt64 * 4)
  let mut rem := fblk - addrsIn
  if rem < 2 * 1018 then
    let which := rem / 1018
    let slot  := rem % 1018
    let dnid ← rd32LeMem (inodePa + 0xFD4 + which.toUInt64 * 4)
    if dnid == 0 then return 0
    let st ← f2fsCacheRef.get
    if st.dnid != dnid then
      match ← f2fsLookupNat fs dnid with
      | none => return 0
      | some (_, nblk) =>
        if nblk == 0 || nblk.toUInt64 >= fs.totalBlocks then return 0
        if !(← f2fsReadBlk fs.partLba nblk.toUInt64 dnodePa) then return 0
        f2fsCacheRef.set { st with dnid }
    return ← rd32LeMem (dnodePa + slot.toUInt64 * 4)
  rem := rem - 2 * 1018
  let indSpan : UInt64 := 1018 * 1018
  if rem.toUInt64 < 2 * indSpan then
    let whichI := (rem.toUInt64 / indSpan).toUInt32
    let irem   := (rem.toUInt64 % indSpan).toUInt32
    let dslot  := irem / 1018
    let slot   := irem % 1018
    let inid ← rd32LeMem (inodePa + 0xFD4 + (2 + whichI).toUInt64 * 4)
    if inid == 0 then return 0
    let st ← f2fsCacheRef.get
    if st.inid != inid then
      match ← f2fsLookupNat fs inid with
      | none => return 0
      | some (_, nblk) =>
        if nblk == 0 || nblk.toUInt64 >= fs.totalBlocks then return 0
        if !(← f2fsReadBlk fs.partLba nblk.toUInt64 indPa) then return 0
        f2fsCacheRef.set { st with inid }
    let dnid ← rd32LeMem (indPa + dslot.toUInt64 * 4)
    if dnid == 0 then return 0
    let st2 ← f2fsCacheRef.get
    if st2.dnid != dnid then
      match ← f2fsLookupNat fs dnid with
      | none => return 0
      | some (_, nblk) =>
        if nblk == 0 || nblk.toUInt64 >= fs.totalBlocks then return 0
        if !(← f2fsReadBlk fs.partLba nblk.toUInt64 dnodePa) then return 0
        f2fsCacheRef.set { st2 with dnid }
    return ← rd32LeMem (dnodePa + slot.toUInt64 * 4)
  return 0

def f2fsReadBytesToPhys (fs : F2fsCtx) (f : F2fsFile) (off dstPa len : UInt64) : BaseIO UInt64 := do
  if !fs.valid || !f.valid || off >= f.size || len == 0 then return 0
  let c ← f2fsCachePa
  let inodePa := f2fsInodeBlkPa c
  let dataPa  := f2fsDataBlkPa c
  let avail := f.size - off
  let want := if len < avail then len else avail
  let st0 ← f2fsCacheRef.get
  if !st0.fileValid || st0.filePartLba != fs.partLba || st0.fileIno != f.ino then
    if !(← f2fsReadBlk fs.partLba f.blkaddr.toUInt64 inodePa) then return 0
    f2fsCacheRef.set { st0 with
      fileValid := true, filePartLba := fs.partLba, fileIno := f.ino,
      dnid := 0, inid := 0, dataFblk := 0xFFFFFFFF }
  if (f.inlineFlags &&& 0x02) != 0 then
    let usedU32 := ((f.addrOff - 0x168) >>> 2) + f.xattrU32
    let addrsIn := if usedU32 < 923 then 923 - usedU32 else 0
    let maxInl : UInt64 := if addrsIn > 1 then (4 * (addrsIn - 1)).toUInt64 else 0
    if (f.inlineFlags &&& 0x08) != 0 && off < maxInl then
      let cp := if maxInl - off < want then maxInl - off else want
      memmove dstPa (inodePa + f.addrOff.toUInt64 + 4 + off) cp
      if cp < want then memzero (dstPa + cp) (want - cp)
    else
      memzero dstPa want
    return want
  let mut total : UInt64 := 0
  while total < want do
    let cur := off + total
    let fblk := (cur >>> 12).toUInt32
    let inBlk := cur &&& 0xFFF
    let availB := 4096 - inBlk
    let take := if availB < want - total then availB else want - total
    let pblk ← f2fsMapBlock fs f fblk
    if pblk == 0 || pblk == 0xFFFFFFFF || pblk.toUInt64 >= fs.totalBlocks then
      memzero (dstPa + total) take
    else
      let st ← f2fsCacheRef.get
      if st.dataFblk != fblk then
        if !(← f2fsReadBlk fs.partLba pblk.toUInt64 dataPa) then break
        f2fsCacheRef.set { st with dataFblk := fblk }
      memmove (dstPa + total) (dataPa + inBlk) take
    total := total + take
  return total

def f2fsReadBytes (fs : F2fsCtx) (f : F2fsFile) (off len : UInt64) : BaseIO ByteArray := do
  let c ← f2fsCachePa
  let tmpPa := f2fsTmpBlkPa c
  let take := if len > 4096 then 4096 else len
  let rd ← f2fsReadBytesToPhys fs f off tmpPa take
  readBytes tmpPa rd.toUInt32

/-! ## 5. Self-Test KATs (`gunzipMem` + F2FS Superblock/Inode Parse) -/

private def testGzStored : ByteArray := ByteArray.mk #[
  0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03,
  0x01, 0x08, 0x00, 0xF7, 0xFF,
  0x53, 0x49, 0x4C, 0x4F, 0x35, 0x34, 0x30, 0x30,
  0xE9, 0x5D, 0x29, 0xD0, 0x08, 0x00, 0x00, 0x00
]

private def testGzFixed : ByteArray := ByteArray.mk #[
  0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x13,
  0xF3, 0x70, 0xF5, 0xF1, 0xF1, 0x57, 0x08, 0xF6, 0x04, 0x12,
  0xBE, 0xFE, 0x2E, 0xAE, 0xBE, 0x8A, 0x0A, 0x1E, 0x18, 0x22,
  0x86, 0x46, 0xC6, 0x26, 0xA6, 0x66, 0xE6, 0x16, 0x96, 0x06,
  0x0A, 0x8E, 0x4E, 0xCE, 0x2E, 0xAE, 0x6E, 0xEE, 0x1E, 0x9E,
  0x5E, 0xDE, 0x3E, 0xBE, 0x7E, 0xFE, 0x01, 0x81, 0x41, 0xC1,
  0x21, 0xA1, 0x61, 0xE1, 0x11, 0x91, 0x51, 0x00, 0x30, 0xA3,
  0xC4, 0xBB, 0x49, 0x00, 0x00, 0x00
]

/-- Builds a synthetic 16-block F2FS image in RAM (`basePa`) and mounts/reads `"nv.bin"` via `HVC_BLK_READ`. -/
def populateSyntheticF2fsImage (diskPa : UInt64) : BaseIO Unit := do
  -- 16 blocks * 4096 B = 64 KiB
  memzero diskPa (16 * 4096)
  -- Block 0: Superblock at +0x400
  let sb := diskPa + 0x400
  wr32LeMem sb 0xF2F52010         -- magic
  wr32LeMem (sb + 0x10) 12         -- log_blocksize = 12 (4096 B)
  wr32LeMem (sb + 0x14) 2          -- log_blocks_per_seg = 2 (4 blks/seg)
  wr64LeMem (sb + 0x28) 16         -- block_count = 16
  wr32LeMem (sb + 0x4C) 2          -- cp_blkaddr = 2
  wr32LeMem (sb + 0x54) 6          -- nat_blkaddr = 6
  wr32LeMem (sb + 0x60) 3          -- root_ino = 3
  -- Block 2 & Block 3: Checkpoint Pack 0 (cp_ver=1, total_blks=2)
  for blk in [2, 3] do
    let cp := diskPa + blk.toUInt64 * 4096
    wr64LeMem (cp + 0x00) 1          -- checkpoint_ver = 1
    wr32LeMem (cp + 0x54) 0xFFFFFFFF -- cur_data_segno[0] = -1
    wr32LeMem (cp + 0x84) 0          -- cp_flags
    wr32LeMem (cp + 0x88) 2          -- cp_pack_total_block_count = 2
    wr32LeMem (cp + 0x98) 10         -- next_free_nid = 10
    wr32LeMem (cp + 0x9C) 0          -- sit_ver_bitmap_bytesize
    wr32LeMem (cp + 0xA0) 0          -- nat_ver_bitmap_bytesize
  -- Block 6: NAT block 0 (entries of 9 bytes: [0]=ver, [1..4]=ino, [5..8]=blk_addr)
  let nat := diskPa + 6 * 4096
  -- nid 3 (root dir): ino=3, blk=8
  wr32LeMem (nat + 3 * 9 + 1) 3
  wr32LeMem (nat + 3 * 9 + 5) 8
  -- nid 4 ("nv.bin"): ino=4, blk=9
  wr32LeMem (nat + 4 * 9 + 1) 4
  wr32LeMem (nat + 4 * 9 + 5) 9
  -- Block 8: Root directory inode (inline dentry: inlineFlags=0x04 at +3)
  let rdir := diskPa + 8 * 4096
  wr16LeMem rdir 0x41ED -- S_IFDIR | 0755
  wr8 (rdir + 0x03) 0x04 -- F2FS_INLINE_DENTRY
  -- addrs = 923, maxInl = 4*922 = 3688, nr = (3688*8)/153 = 192, bmB = 24
  -- resB = 3688 - (19*192 + 24) = 16, deRel = 24+16 = 40, fnRel = 40 + 11*192 = 2152
  -- Data starts at rdir + 0x168 + 4 = rdir + 0x16C
  let dbase := rdir + 0x16C
  wr8 dbase 0x01 -- bitmap bit 0 set
  let de0 := dbase + 40
  wr32LeMem (de0 + 4) 4 -- dino = 4
  wr16LeMem (de0 + 8) 6 -- name_len = 6 ("nv.bin")
  writeBytes (dbase + 2152) ("nv.bin".toUTF8) 0 6
  -- Block 9: File inode 4 ("nv.bin", size=8, addr[0]=10)
  let fino := diskPa + 9 * 4096
  wr16LeMem fino 0x81A4 -- S_IFREG | 0644
  wr64LeMem (fino + 0x10) 8 -- i_size = 8
  wr64LeMem (fino + 0x18) 1 -- i_blocks = 1
  wr32LeMem (fino + 0x168) 10 -- i_addr[0] = block 10
  -- Block 10: File data ("SILO_F2F")
  writeBytes (diskPa + 10 * 4096) ("SILO_F2F".toUTF8) 0 8

def selfTestModemFsGuest (workArenaPa : UInt64) : BaseIO Bool := do
  let m0 := resolveHwCfgMatch 6 8 0 0
  let m1 := resolveHwCfgMatch 6 8 0 1
  let hwOk := m0.hwinfo == 321 && m0.rfid == 223 && m1.rfid == 225
  let srcPa  := workArenaPa + 0x0000
  let dstPa  := workArenaPa + 0x2000
  let huffPa := workArenaPa + 0x4000
  writeBytes srcPa testGzStored 0 testGzStored.size.toUInt32
  let (e0, l0, _) ← gunzipMem srcPa testGzStored.size.toUInt64 dstPa 4096 (some huffPa)
  let out0 ← readBytes dstPa l0
  let gz0Ok := e0 == 0 && l0 == 8 && out0.get! 0 == 0x53 && out0.get! 7 == 0x30
  writeBytes srcPa testGzFixed 0 testGzFixed.size.toUInt32
  let (e1, l1, _) ← gunzipMem srcPa testGzFixed.size.toUInt64 dstPa 4096 (some huffPa)
  let out1 ← readBytes dstPa l1
  let gz1Ok := e1 == 0 && l1 == 73 && out1.get! 0 == 0x48 && out1.get! 72 == 0x5A

  -- Synthetic F2FS parse via HVC_BLK_READ (partLba = 1000)
  let f2fsOk ← match ← f2fsMount 1000 with
    | none => pure false
    | some fs =>
      match ← f2fsFindInDir fs fs.rootIno "nv.bin" with
      | none => pure false
      | some f =>
        let rd ← f2fsReadBytes fs f 0 8
        pure (rd == "SILO_F2F".toUTF8)
  return hwOk && gz0Ok && gz1Ok && f2fsOk

end ModemFsGuest

end RadioGuest
