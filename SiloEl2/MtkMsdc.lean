import SiloEl2.Hal
import SiloEl2.Console
import Secp.Sha256

/-! # SiloEl2.MtkMsdc — Pure Lean 4 MediaTek MT7988A `msdc0` Bare-Metal eMMC Block Driver

Drives the Banana Pi BPI-R4 onboard eMMC (`msdc0` at `0x11230000`, verified against Linux
`drivers/mmc/host/mtk-sd.c`) for Production A/B OTA updates:
- `ubootenv` copy 0: `LBA 8192` (`0x400000`, 512 blocks = 256 KiB)
- `ubootenv` copy 1: `LBA 8704` (`0x440000`, 512 blocks = 256 KiB)
- Slot B (`recovery`): `LBA 24576` (up to 16 MiB = `32768` blocks)
- Slot A (`production`): `LBA 131072` (up to 16 MiB = `32768` blocks)

Uses PIO 512-byte single-block `CMD17` / `CMD24` transfers on real silicon (preserving U-Boot's
initialized eMMC clock/bus state) and a clean sparse in-RAM block store when `isQemuVirt == true`,
with streaming 64-byte FIPS 180-4 SHA-256 readback verification (`verifySha256`). -/

namespace SiloEl2

namespace MtkMsdc

/-! ## 1. Verified MT7988A `msdc0` Registers & BPI-R4 GPT Layout -/

def msdc0BasePa    : UInt64 := 0x11230000
def regMsdcCfg     : UInt64 := 0x0000 -- BIT(3)=PIO, BIT(7)=CKSTB
def regMsdcInt     : UInt64 := 0x000C -- BIT(8)=CMDRDY, BIT(9)=CMDTMO, BIT(12)=XFER_COMPL, BIT(14)=DATTMO
def regMsdcFifocs  : UInt64 := 0x0014 -- [7:0]=RXCNT, [23:16]=TXCNT, BIT(31)=CLR
def regMsdcTxData  : UInt64 := 0x0018
def regMsdcRxData  : UInt64 := 0x001C
def regSdcCmd      : UInt64 := 0x0034
def regSdcArg      : UInt64 := 0x0038
def regSdcSts      : UInt64 := 0x003C -- BIT(0)=SDCBUSY, BIT(1)=CMDBUSY
def regSdcResp0    : UInt64 := 0x0040
def regSdcBlkNum   : UInt64 := 0x0050

def cfgPioBit      : UInt32 := (1 : UInt32) <<< 3
def intCmdRdy      : UInt32 := (1 : UInt32) <<< 8
def intCmdTmo      : UInt32 := (1 : UInt32) <<< 9
def intCmdCrcErr   : UInt32 := (1 : UInt32) <<< 10
def intXferCompl   : UInt32 := (1 : UInt32) <<< 12
def intDatTmo      : UInt32 := (1 : UInt32) <<< 14
def intDatCrcErr   : UInt32 := (1 : UInt32) <<< 15
def fifocsClrBit   : UInt32 := (1 : UInt32) <<< 31

-- Verified BPI-R4 eMMC GPT LBAs (matching `tools/bpi_r4_make_emmc.py`)
def blockBytes     : UInt64 := 512
def lbaUbootEnv0   : UInt32 := 8192
def lbaUbootEnv1   : UInt32 := 8704
def envBlocks      : UInt32 := 512   -- 256 KiB per redundant copy
def lbaSlotB       : UInt32 := 24576 -- recovery (Slot B)
def lbaSlotA       : UInt32 := 131072 -- production (Slot A)
def slotMaxBlocks  : UInt32 := 32768 -- 16 MiB
def slotMaxBytes   : UInt32 := 16 * 1024 * 1024
-- Autonomous Wi-Fi 7 firmware + AP config bundle (`SILOFW01` at 96 MiB, disjoint above Slot A 131072..163840)
def lbaWifiBundle        : UInt32 := 196608 -- 0x30000
def wifiBundleMaxBlocks  : UInt32 := 16384  -- 8 MiB window (196608..212991)

/-- Encodes `SDC_CMD` (`+0x34`) for single-block eMMC `CMD17` (read) or `CMD24` (write):
    `[5:0]=cmd`, `[10:7]=rsptyp (1=R1)`, `[12:11]=dtype (1=single)`, `[13]=rw (0=rd,1=wr)`, `[27:16]=blksz(512)`. -/
@[inline] def encodeSdcCmd (cmd : UInt32) (isData isWrite : Bool) : UInt32 :=
  let rsptyp : UInt32 := (1 : UInt32) <<< 7 -- R1
  let dtype  : UInt32 := if isData then (1 : UInt32) <<< 11 else 0
  let rw     : UInt32 := if isWrite then (1 : UInt32) <<< 13 else 0
  let blksz  : UInt32 := if isData then (512 : UInt32) <<< 16 else 0
  (cmd &&& 0x3F) ||| rsptyp ||| dtype ||| rw ||| blksz

/-! ## 2. QEMU In-RAM Sparse eMMC Store -/

initialize simEmmcRef : IO.Ref (Array (UInt32 × ByteArray)) ← IO.mkRef #[]

def resetSimStore : BaseIO Unit := simEmmcRef.set #[]

private def zeroBlock512 : ByteArray := ByteArray.mk (Array.replicate 512 0)

private def isAllZero512 (b : @& ByteArray) : Bool := Id.run do
  for i in [:min 512 b.size] do
    if b.get! i != 0 then return false
  return true

private def simReadBlock (lba : UInt32) : BaseIO ByteArray := do
  let arr ← simEmmcRef.get
  for i in [:arr.size] do
    let entry := arr[i]!
    if entry.1 == lba then return entry.2
  return zeroBlock512

private def simWriteBlock (lba : UInt32) (blk : @& ByteArray) : BaseIO Bool := do
  if blk.size != 512 then return false
  let arr ← simEmmcRef.get
  let mut idx : Option Nat := none
  for i in [:arr.size] do
    if (arr[i]!).1 == lba then
      idx := some i
      break
  if isAllZero512 blk then
    -- Keep sparse store compact for zero-padded 256 KiB ubootenv blocks
    match idx with
    | some i =>
      let mut next := Array.emptyWithCapacity (arr.size - 1)
      for j in [:arr.size] do
        if j != i then next := next.push arr[j]!
      simEmmcRef.set next
    | none => pure ()
    return true
  match idx with
  | some i => simEmmcRef.set (arr.set! i (lba, blk))
  | none => simEmmcRef.set (arr.push (lba, blk))
  return true

/-! ## 3. Real-Silicon MT7988A `msdc0` PIO 512B Block Primitives -/

private def hwWaitSdcIdle : BaseIO Bool := do
  for _ in [:20000] do
    let sts ← Hal.probeRd32 (msdc0BasePa + regSdcSts)
    if sts == 0xDEADFA17 then return false
    if (sts &&& 0x3) == 0 then return true
  return false

private def hwClearFifo : BaseIO Unit := do
  Hal.wr32 (msdc0BasePa + regMsdcFifocs) fifocsClrBit
  for _ in [:1000] do
    let v ← Hal.rd32 (msdc0BasePa + regMsdcFifocs)
    if (v &&& fifocsClrBit) == 0 then break

private def hwWaitCmdDone : BaseIO Bool := do
  for _ in [:50000] do
    let v ← Hal.rd32 (msdc0BasePa + regMsdcInt)
    if (v &&& (intCmdTmo ||| intCmdCrcErr)) != 0 then
      Hal.wr32 (msdc0BasePa + regMsdcInt) v
      return false
    if (v &&& intCmdRdy) != 0 then
      Hal.wr32 (msdc0BasePa + regMsdcInt) intCmdRdy
      return true
  return false

private def hwWaitCardReady : BaseIO Bool := do
  for _ in [:200] do
    if !(← hwWaitSdcIdle) then return false
    Hal.wr32 (msdc0BasePa + regMsdcInt) 0xFFFFFFFF
    Hal.wr32 (msdc0BasePa + regSdcArg) ((1 : UInt32) <<< 16) -- eMMC RCA = 1
    Hal.wr32 (msdc0BasePa + regSdcCmd) (encodeSdcCmd 13 false false) -- CMD13 SEND_STATUS
    if !(← hwWaitCmdDone) then return false
    let r0 ← Hal.rd32 (msdc0BasePa + regSdcResp0)
    -- READY_FOR_DATA (BIT(8)) && CURRENT_STATE == TRAN (4 << 9)
    if (r0 &&& 0x100) != 0 && ((r0 >>> 9) &&& 0xF) == 4 then return true
    Hal.delayMs 1
  return false

/-- Reads one 512-byte block at `lba` from `msdc0` (or the QEMU sparse eMMC store). -/
def readBlock (isQemuVirt : Bool) (lba : UInt32) : BaseIO (Option ByteArray) := do
  if isQemuVirt then
    return some (← simReadBlock lba)
  if !(← hwWaitSdcIdle) then return none
  let cfg0 ← Hal.probeRd32 (msdc0BasePa + regMsdcCfg)
  if cfg0 == 0xDEADFA17 then return none
  Hal.wr32 (msdc0BasePa + regMsdcCfg) (cfg0 ||| cfgPioBit)
  hwClearFifo
  Hal.wr32 (msdc0BasePa + regMsdcInt) 0xFFFFFFFF
  Hal.wr32 (msdc0BasePa + regSdcBlkNum) 1
  Hal.wr32 (msdc0BasePa + regSdcArg) lba
  Hal.wr32 (msdc0BasePa + regSdcCmd) (encodeSdcCmd 17 true false) -- CMD17 READ_SINGLE_BLOCK
  if !(← hwWaitCmdDone) then return none

  let mut out := ByteArray.emptyWithCapacity 512
  let mut words : Nat := 0
  let mut spins : Nat := 0
  while words < 128 && spins < 200000 do
    let fcs ← Hal.rd32 (msdc0BasePa + regMsdcFifocs)
    let rxBytes := (fcs &&& 0xFF).toNat
    if rxBytes >= 4 then
      let w ← Hal.rd32 (msdc0BasePa + regMsdcRxData)
      out := out.push (w &&& 0xFF).toUInt8
        |>.push ((w >>> 8) &&& 0xFF).toUInt8
        |>.push ((w >>> 16) &&& 0xFF).toUInt8
        |>.push ((w >>> 24) &&& 0xFF).toUInt8
      words := words + 1
    else
      let iv ← Hal.rd32 (msdc0BasePa + regMsdcInt)
      if (iv &&& (intDatTmo ||| intDatCrcErr)) != 0 then
        Hal.wr32 (msdc0BasePa + regMsdcInt) iv
        return none
      spins := spins + 1
  if words < 128 then return none
  Hal.wr32 (msdc0BasePa + regMsdcInt) intXferCompl
  return some out

/-- Writes one 512-byte block `blk` to `lba` on `msdc0` (or the QEMU sparse eMMC store). -/
def writeBlock (isQemuVirt : Bool) (lba : UInt32) (blk : @& ByteArray) : BaseIO Bool := do
  if blk.size != 512 then return false
  if isQemuVirt then
    return ← simWriteBlock lba blk
  if !(← hwWaitSdcIdle) then return false
  let cfg0 ← Hal.probeRd32 (msdc0BasePa + regMsdcCfg)
  if cfg0 == 0xDEADFA17 then return false
  Hal.wr32 (msdc0BasePa + regMsdcCfg) (cfg0 ||| cfgPioBit)
  hwClearFifo
  Hal.wr32 (msdc0BasePa + regMsdcInt) 0xFFFFFFFF
  Hal.wr32 (msdc0BasePa + regSdcBlkNum) 1
  Hal.wr32 (msdc0BasePa + regSdcArg) lba
  Hal.wr32 (msdc0BasePa + regSdcCmd) (encodeSdcCmd 24 true true) -- CMD24 WRITE_BLOCK
  if !(← hwWaitCmdDone) then return false

  let mut words : Nat := 0
  let mut spins : Nat := 0
  while words < 128 && spins < 200000 do
    let fcs ← Hal.rd32 (msdc0BasePa + regMsdcFifocs)
    let txBytes := ((fcs >>> 16) &&& 0xFF).toNat
    if txBytes <= 124 then
      let off := words * 4
      let w : UInt32 :=
        (blk.get! off).toUInt32 |||
        ((blk.get! (off + 1)).toUInt32 <<< 8) |||
        ((blk.get! (off + 2)).toUInt32 <<< 16) |||
        ((blk.get! (off + 3)).toUInt32 <<< 24)
      Hal.wr32 (msdc0BasePa + regMsdcTxData) w
      words := words + 1
    else
      let iv ← Hal.rd32 (msdc0BasePa + regMsdcInt)
      if (iv &&& (intDatTmo ||| intDatCrcErr)) != 0 then
        Hal.wr32 (msdc0BasePa + regMsdcInt) iv
        return false
      spins := spins + 1
  if words < 128 then return false

  let mut xferOk := false
  for _ in [:200000] do
    let iv ← Hal.rd32 (msdc0BasePa + regMsdcInt)
    if (iv &&& (intDatTmo ||| intDatCrcErr)) != 0 then
      Hal.wr32 (msdc0BasePa + regMsdcInt) iv
      return false
    if (iv &&& intXferCompl) != 0 then
      Hal.wr32 (msdc0BasePa + regMsdcInt) intXferCompl
      xferOk := true
      break
  if !xferOk then return false
  hwWaitCardReady

/-! ## 4. Multi-Block Streaming DRAM Transfers & Zero-OOM SHA-256 Readback Verification -/

/-- Reads `count` 512-byte blocks starting at `startLba` directly into physical DRAM `dstPa`. -/
def readBlocks (isQemuVirt : Bool) (startLba count : UInt32) (dstPa : UInt64) : BaseIO Bool := do
  for i in [:count.toNat] do
    match ← readBlock isQemuVirt (startLba + i.toUInt32) with
    | none => return false
    | some blk =>
      let blkPa := dstPa + i.toUInt64 * blockBytes
      for j in [:512] do
        Hal.wr8 (blkPa + j.toUInt64) (blk.get! j)
  return true

/-- Writes `count` 512-byte blocks starting at `startLba` directly from physical DRAM `srcPa`. -/
def writeBlocks (isQemuVirt : Bool) (startLba count : UInt32) (srcPa : UInt64) : BaseIO Bool := do
  for i in [:count.toNat] do
    let blkPa := srcPa + i.toUInt64 * blockBytes
    let mut blk := ByteArray.emptyWithCapacity 512
    for j in [:512] do
      blk := blk.push (← Hal.rd8 (blkPa + j.toUInt64))
    if !(← writeBlock isQemuVirt (startLba + i.toUInt32) blk) then
      return false
  return true

/-- Writes `byteLen` bytes from physical DRAM `srcPa` starting at `startLba` (zero-padding tail). -/
def writeBytes (isQemuVirt : Bool) (startLba : UInt32) (srcPa : UInt64) (byteLen : UInt32) : BaseIO Bool := do
  if byteLen == 0 || byteLen > slotMaxBytes then return false
  let fullBlocks := byteLen.toNat / 512
  let tailLen := byteLen.toNat % 512
  if fullBlocks > 0 then
    if !(← writeBlocks isQemuVirt startLba fullBlocks.toUInt32 srcPa) then
      return false
  if tailLen > 0 then
    let tailPa := srcPa + fullBlocks.toUInt64 * blockBytes
    let mut blk := ByteArray.emptyWithCapacity 512
    for j in [:512] do
      let b ← if j < tailLen then Hal.rd8 (tailPa + j.toUInt64) else pure 0
      blk := blk.push b
    if !(← writeBlock isQemuVirt (startLba + fullBlocks.toUInt32) blk) then
      return false
  return true

private def sha256Equal (a b : @& ByteArray) : Bool :=
  if a.size != 32 || b.size != 32 then false
  else Id.run do
    let mut diff : UInt8 := 0
    for i in [:32] do diff := diff ||| (a.get! i ^^^ b.get! i)
    return diff == 0

/-- Streams `byteLen` bytes from eMMC starting at `startLba` through 64-byte FIPS 180-4 SHA-256
    compression (O(512 B) RAM peak) and compares against `expectedSha256`. -/
def verifySha256 (isQemuVirt : Bool) (startLba : UInt32) (byteLen : UInt32)
    (expectedSha256 : @& ByteArray) : BaseIO Bool := do
  if byteLen == 0 || byteLen > slotMaxBytes || expectedSha256.size != 32 then return false
  let total := byteLen.toNat
  let nBlocks := (total + 511) / 512
  let mut h := Secp.Sha256.H0
  let mut rem := ByteArray.emptyWithCapacity 128
  let mut remaining := total

  for i in [:nBlocks] do
    match ← readBlock isQemuVirt (startLba + i.toUInt32) with
    | none => return false
    | some blk =>
      let take := min 512 remaining
      let mut off : Nat := 0
      -- Fast path when `rem` is empty and we have full 64-byte chunks inside `blk`
      if rem.size == 0 then
        while off + 64 <= take do
          h := Secp.Sha256.compress h blk off
          off := off + 64
      while off < take do
        rem := rem.push (blk.get! off)
        off := off + 1
        if rem.size == 64 then
          h := Secp.Sha256.compress h rem 0
          rem := ByteArray.emptyWithCapacity 128
      remaining := remaining - take

  -- Final FIPS 180-4 padding block(s)
  rem := rem.push 0x80
  while rem.size % 64 != 56 do
    rem := rem.push 0
  let bits : UInt64 := byteLen.toUInt64 * 8
  for i in [:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    rem := rem.push ((bits >>> shift) &&& 0xFF).toUInt8
  h := Secp.Sha256.compress h rem 0
  if rem.size >= 128 then
    h := Secp.Sha256.compress h rem 64
  return sha256Equal h.toBytes expectedSha256

/-! ## 5. QEMU Self-Test -/

def selfTestMtkMsdc (scratchBase : UInt64) : BaseIO Bool := do
  resetSimStore
  -- Verify command encoder for CMD17 (read) and CMD24 (write)
  let cmdOk :=
    encodeSdcCmd 17 true false == (0x02000891 : UInt32) &&
    encodeSdcCmd 24 true true  == (0x02002898 : UInt32)

  -- Write a 1300-byte (2.54-block) synthetic FIT payload into DRAM, flush to Slot B, readback + SHA-256 verify
  let testPa : UInt64 := 0x57700000 -- inside 0x57000000..0x57FFFFFF scratch/FW area
  let testLen : UInt32 := 1300
  let mut payload := ByteArray.emptyWithCapacity testLen.toNat
  for i in [:testLen.toNat] do
    let b : UInt8 := ((i * 37 + 13) &&& 0xFF).toUInt8
    Hal.wr8 (testPa + i.toUInt64) b
    payload := payload.push b
  let digest := Secp.Sha256.hash payload

  let wrOk ← writeBytes true lbaSlotB testPa testLen
  let shaOk ← verifySha256 true lbaSlotB testLen digest
  let badDigest := Secp.Sha256.hash (ByteArray.mk #[0x42])
  let badShaRejected := !(← verifySha256 true lbaSlotB testLen badDigest)

  -- Also verify readBlocks into a second DRAM address
  let rdPa : UInt64 := 0x57710000
  let rdOk ← readBlocks true lbaSlotB 3 rdPa
  let mut matchOk := true
  for i in [:testLen.toNat] do
    if (← Hal.rd8 (rdPa + i.toUInt64)) != payload.get! i then
      matchOk := false
      break

  let ok := cmdOk && wrOk && shaOk && badShaRejected && rdOk && matchOk
  Console.puts scratchBase "BPI-R4 MtkMsdc    : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end MtkMsdc

end SiloEl2
