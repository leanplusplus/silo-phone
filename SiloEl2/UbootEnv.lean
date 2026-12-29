import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.MtkMsdc

/-! # SiloEl2.UbootEnv — Pure Lean 4 Redundant IEEE-CRC32 U-Boot Environment Parser & Atomic Writer

Matches `tools/bpi_r4_make_emmc.py` byte-for-byte:
- Copy 0 at `MtkMsdc.lbaUbootEnv0` (`LBA 8192`, `0x400000`, 256 KiB = 512 blocks)
- Copy 1 at `MtkMsdc.lbaUbootEnv1` (`LBA 8704`, `0x440000`, 256 KiB = 512 blocks)
- Format: `[0..3]` IEEE-802.3 CRC32 (`u32_le`) over `[5..0x3FFFF]`, `[4]` serial `flags` (`u8`),
  `[5..]` NUL-delimited `key=val` ASCII pairs terminated by `\0\0` + zero padding.
- Streaming 512-byte block I/O & CRC32 computation (O(512 B) heap peak; zero 256 KiB allocations).
- Manages Silo A/B lifecycle keys:
  `silo_active_slot`, `silo_pending_slot`, `silo_upgrade_pending`, `silo_bootcount`,
  `silo_min_rev`, `silo_rollback_reason`. -/

namespace SiloEl2

namespace UbootEnv

def envSize     : Nat := 0x40000       -- 256 KiB
def envDataSize : Nat := envSize - 5   -- 262,139 bytes covered by CRC32
def envBlocks   : UInt32 := MtkMsdc.envBlocks -- 512 blocks

structure EnvRecord where
  flags   : UInt8 := 1
  entries : Array (String × String) := #[]
  deriving BEq, Repr, Inhabited

structure SlotState where
  activeSlot     : String := "A"
  pendingSlot    : String := "B"
  upgradePending : Bool   := false
  bootCount      : UInt32 := 0
  minRev         : UInt32 := 1
  rollbackReason : String := ""
  envFlags       : UInt8  := 1
  copyIdx        : UInt8  := 0
  deriving BEq, Repr, Inhabited

/-! ## 1. Pure-Lean Streaming IEEE-802.3 CRC32 (matches Python `zlib.crc32`) -/

@[inline] def crc32Update (crc : UInt32) (b : UInt8) : UInt32 := Id.run do
  let mut c := crc ^^^ b.toUInt32
  for _ in [:8] do
    if (c &&& 1) != 0 then
      c := (c >>> 1) ^^^ (0xEDB88320 : UInt32)
    else
      c := c >>> 1
  return c

def crc32Bytes (data : @& ByteArray) (start len : Nat) (initCrc : UInt32 := 0xFFFFFFFF) : UInt32 := Id.run do
  let stop := min data.size (start + len)
  let mut c := initCrc
  for i in [start:stop] do
    c := crc32Update c (data.get! i)
  return c

@[inline] def crc32Final (crc : UInt32) : UInt32 :=
  crc ^^^ (0xFFFFFFFF : UInt32)

/-- Advances CRC32 over `count` zero bytes (fast path for zero-padded 256 KiB env tail). -/
def crc32Zeros (crc : UInt32) (count : Nat) : UInt32 := Id.run do
  let mut c := crc
  for _ in [:count] do
    c := crc32Update c 0
  return c

/-! ## 2. Bare-Metal-Safe `key=val` Byte Parser & Serializer (Zero `String.splitOn`) -/

private def bytesToAscii (b : @& ByteArray) (start stop : Nat) : String := Id.run do
  let mut chars : List Char := []
  let mut i := stop
  while i > start do
    i := i - 1
    chars := Char.ofNat (b.get! i).toNat :: chars
  return String.ofList chars

private def parseKvItem (b : @& ByteArray) (start stop : Nat) : Option (String × String) := Id.run do
  let mut eqPos : Option Nat := none
  for i in [start:stop] do
    if b.get! i == 0x3D then -- '='
      eqPos := some i
      break
  match eqPos with
  | none => return none
  | some eq =>
    if eq <= start then return none
    return some (bytesToAscii b start eq, bytesToAscii b (eq + 1) stop)

private def parseKvEntries (data : @& ByteArray) (startOff : Nat) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut i := startOff
  while i < data.size do
    if data.get! i == 0 then break
    let itemStart := i
    while i < data.size && data.get! i != 0 do
      i := i + 1
    if let some kv := parseKvItem data itemStart i then
      out := out.push kv
    if i < data.size && data.get! i == 0 then
      i := i + 1
  return out

/-- Encodes `(key, val)` entries into NUL-delimited ASCII terminated by `\0\0`. -/
def encodeEnvEntries (entries : Array (String × String)) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 1024
  for idx in [:entries.size] do
    let kv := entries[idx]!
    let k := kv.1.toUTF8
    let v := kv.2.toUTF8
    for i in [:k.size] do out := out.push (k.get! i)
    out := out.push 0x3D -- '='
    for i in [:v.size] do out := out.push (v.get! i)
    out := out.push 0x00
  if out.size == 0 then
    out := out.push 0x00
  out := out.push 0x00 -- final NUL for \0\0 terminator
  return out

/-- Parses a compact in-memory redundant U-Boot env buffer (`>= 7` bytes) and verifies its CRC32. -/
def parseEnvBytes (blob : @& ByteArray) : Option EnvRecord :=
  if blob.size < 7 then none
  else
    let storedCrc : UInt32 :=
      (blob.get! 0).toUInt32 ||| ((blob.get! 1).toUInt32 <<< 8) |||
      ((blob.get! 2).toUInt32 <<< 16) ||| ((blob.get! 3).toUInt32 <<< 24)
    let flags := blob.get! 4
    let calcCrc := crc32Final (crc32Bytes blob 5 (blob.size - 5))
    if storedCrc != calcCrc then none
    else some { flags := flags, entries := parseKvEntries blob 5 }

def getVar (rec : @& EnvRecord) (key : String) : Option String := Id.run do
  for i in [:rec.entries.size] do
    let kv := rec.entries[i]!
    if kv.1 == key then return some kv.2
  return none

def setVar (rec : EnvRecord) (key val : String) : EnvRecord := Id.run do
  let mut found := false
  let mut out := Array.emptyWithCapacity (rec.entries.size + 1)
  for i in [:rec.entries.size] do
    let kv := rec.entries[i]!
    if kv.1 == key then
      out := out.push (key, val)
      found := true
    else
      out := out.push kv
  if !found then
    out := out.push (key, val)
  return { rec with entries := out }

private def parseDecUInt32 (s : String) (fallback : UInt32) : UInt32 := Id.run do
  let b := s.toUTF8
  if b.size == 0 then return fallback
  let mut acc : UInt32 := 0
  for i in [:b.size] do
    let c := b.get! i
    if c < 48 || c > 57 then return fallback
    acc := acc * 10 + (c - 48).toUInt32
  return acc

def extractSlotState (rec : @& EnvRecord) (copyIdx : UInt8 := 0) : SlotState :=
  let active := (getVar rec "silo_active_slot").getD "A"
  let pending := (getVar rec "silo_pending_slot").getD (if active == "A" then "B" else "A")
  let upgStr := (getVar rec "silo_upgrade_pending").getD "0"
  let bcStr := (getVar rec "silo_bootcount").getD "0"
  let revStr := (getVar rec "silo_min_rev").getD "1"
  let reason := (getVar rec "silo_rollback_reason").getD ""
  { activeSlot     := if active == "B" then "B" else "A"
    pendingSlot    := if pending == "A" then "A" else "B"
    upgradePending := upgStr == "1"
    bootCount      := parseDecUInt32 bcStr 0
    minRev         := parseDecUInt32 revStr 1
    rollbackReason := reason
    envFlags       := rec.flags
    copyIdx        := copyIdx }

def applySlotState (rec : EnvRecord) (st : SlotState) : EnvRecord :=
  rec
    |> (fun r => setVar r "silo_active_slot" st.activeSlot)
    |> (fun r => setVar r "silo_pending_slot" st.pendingSlot)
    |> (fun r => setVar r "silo_upgrade_pending" (if st.upgradePending then "1" else "0"))
    |> (fun r => setVar r "silo_bootcount" (Nat.repr st.bootCount.toNat))
    |> (fun r => setVar r "silo_min_rev" (Nat.repr st.minRev.toNat))
    |> (fun r => setVar r "silo_rollback_reason" st.rollbackReason)

/-! ## 3. Streaming 256 KiB Redundant eMMC Read & Atomic Write -/

private def copyStartLba (copyIdx : UInt8) : UInt32 :=
  if copyIdx == 0 then MtkMsdc.lbaUbootEnv0 else MtkMsdc.lbaUbootEnv1

/-- Streams one 256 KiB `ubootenv` copy (`copyIdx ∈ {0, 1}`) from eMMC, verifying full IEEE-CRC32
    while collecting only the active NUL-terminated `key=val` prefix (<= 16 KiB). -/
def readEnvCopy (isQemuVirt : Bool) (copyIdx : UInt8) : BaseIO (Option EnvRecord) := do
  let baseLba := copyStartLba copyIdx
  let mut storedCrc : UInt32 := 0
  let mut flags : UInt8 := 0
  let mut crc : UInt32 := 0xFFFFFFFF
  let mut kvBuf := ByteArray.emptyWithCapacity 4096
  let mut foundEnd := false
  let mut prevZero := false

  for b in [:envBlocks.toNat] do
    match ← MtkMsdc.readBlock isQemuVirt (baseLba + b.toUInt32) with
    | none => return none
    | some blk =>
      let startOff : Nat ←
        if b == 0 then do
          storedCrc :=
            (blk.get! 0).toUInt32 ||| ((blk.get! 1).toUInt32 <<< 8) |||
            ((blk.get! 2).toUInt32 <<< 16) ||| ((blk.get! 3).toUInt32 <<< 24)
          flags := blk.get! 4
          pure 5
        else pure 0
      crc := crc32Bytes blk startOff (512 - startOff) crc
      if !foundEnd then
        for i in [startOff:512] do
          let byte := blk.get! i
          if kvBuf.size < 16384 then
            kvBuf := kvBuf.push byte
          if byte == 0 then
            if prevZero then
              foundEnd := true
              break
            prevZero := true
          else
            prevZero := false

  if crc32Final crc != storedCrc then return none
  return some { flags := flags, entries := parseKvEntries kvBuf 0 }

/-- Serial wraparound check matching U-Boot `env_mmc.c` (`(f1 - f0) < 128` means `f1` is newer). -/
@[inline] def isNewerFlags (fNew fOld : UInt8) : Bool :=
  let diff := fNew - fOld
  diff != 0 && diff < 128

/-- Reads both redundant `ubootenv` copies (`LBA 8192` & `LBA 8704`) and returns the newer valid copy. -/
def readRedundantEnv (isQemuVirt : Bool) : BaseIO (Option (EnvRecord × UInt8)) := do
  let c0 ← readEnvCopy isQemuVirt 0
  let c1 ← readEnvCopy isQemuVirt 1
  match c0, c1 with
  | some r0, some r1 =>
    if isNewerFlags r1.flags r0.flags then return some (r1, 1)
    else return some (r0, 0)
  | some r0, none => return some (r0, 0)
  | none, some r1 => return some (r1, 1)
  | none, none => return none

/-- Atomically writes `rec` (with incremented `flags`) to `targetCopy ∈ {0, 1}` over all 512 blocks
    with streaming IEEE-CRC32, and reads back CRC32 to confirm persistence. -/
def writeRedundantEnv (isQemuVirt : Bool) (rec : EnvRecord) (targetCopy : UInt8) : BaseIO Bool := do
  let payload := encodeEnvEntries rec.entries
  if payload.size > envDataSize then return false
  let padZeros := envDataSize - payload.size
  let crc := crc32Final (crc32Zeros (crc32Bytes payload 0 payload.size) padZeros)
  let newFlags : UInt8 := rec.flags + 1
  let baseLba := copyStartLba targetCopy

  for b in [:envBlocks.toNat] do
    let mut blk := ByteArray.emptyWithCapacity 512
    for i in [:512] do
      let absOff := b * 512 + i
      let byte : UInt8 :=
        if absOff == 0 then (crc &&& 0xFF).toUInt8
        else if absOff == 1 then ((crc >>> 8) &&& 0xFF).toUInt8
        else if absOff == 2 then ((crc >>> 16) &&& 0xFF).toUInt8
        else if absOff == 3 then ((crc >>> 24) &&& 0xFF).toUInt8
        else if absOff == 4 then newFlags
        else
          let pOff := absOff - 5
          if pOff < payload.size then payload.get! pOff else 0
      blk := blk.push byte
    if !(← MtkMsdc.writeBlock isQemuVirt (baseLba + b.toUInt32) blk) then
      return false

  -- Verify readback CRC32 on the target copy
  match ← readEnvCopy isQemuVirt targetCopy with
  | some verified => return verified.flags == newFlags
  | none => return false

/-- Reads the current Silo A/B `SlotState` from redundant `ubootenv` (defaults cleanly if blank). -/
def readSlotState (isQemuVirt : Bool) : BaseIO SlotState := do
  match ← readRedundantEnv isQemuVirt with
  | some (rec, copyIdx) => return extractSlotState rec copyIdx
  | none => return {}

/-- Reads `silo_node_id` (`1..32`) from redundant `ubootenv` (defaults to `1`). -/
def readNodeId (isQemuVirt : Bool) : BaseIO UInt32 := do
  match ← readRedundantEnv isQemuVirt with
  | some (rec, _) =>
    match getVar rec "silo_node_id" with
    | some s =>
      let n := parseDecUInt32 s 1
      return if n >= 1 && n <= 32 then n else 1
    | none => return 1
  | none => return 1

/-- Atomically persists `st` into the *inactive* redundant `ubootenv` copy (preserving all other
    U-Boot keys like `bootcmd`, `ipaddr`, `serverip`, `tftptimeout`). -/
def writeSlotState (isQemuVirt : Bool) (st : SlotState) : BaseIO Bool := do
  let (curRec, activeCopy) ←
    match ← readRedundantEnv isQemuVirt with
    | some pair => pure pair
    | none => pure ({ flags := 0, entries := #[] }, (1 : UInt8))
  let targetCopy : UInt8 := if activeCopy == 0 then 1 else 0
  let updated := applySlotState curRec st
  writeRedundantEnv isQemuVirt updated targetCopy

/-! ## 4. QEMU Self-Test -/

def selfTestUbootEnv (scratchBase : UInt64) : BaseIO Bool := do
  MtkMsdc.resetSimStore
  -- 1. Verify IEEE-802.3 CRC32 against standard test vector: crc32("123456789") == 0xCBF43926
  let vec := "123456789".toUTF8
  let crcOk := crc32Final (crc32Bytes vec 0 vec.size) == (0xCBF43926 : UInt32)

  -- 2. Write initial redundant env (copy 0, flags=1) preserving U-Boot bootcmd
  let initRec : EnvRecord := {
    flags := 0
    entries := #[
      ("bootcmd", "run boot_silo_tftp ; run boot_emmc"),
      ("silo_active_slot", "A"),
      ("silo_pending_slot", "B"),
      ("silo_upgrade_pending", "0"),
      ("silo_bootcount", "0"),
      ("silo_min_rev", "1")
    ]
  }
  let w0Ok ← writeRedundantEnv true initRec 0
  let st0 ← readSlotState true
  let read0Ok := st0.activeSlot == "A" && !st0.upgradePending && st0.copyIdx == 0 && st0.envFlags == 1

  -- 3. Atomic A->B pending flip writes to inactive copy 1 (flags=2) & preserves bootcmd
  let w1Ok ← writeSlotState true { st0 with
    pendingSlot := "B", upgradePending := true, bootCount := 1, rollbackReason := "" }
  let st1 ← readSlotState true
  let read1Ok := st1.activeSlot == "A" && st1.pendingSlot == "B" &&
                 st1.upgradePending && st1.bootCount == 1 && st1.copyIdx == 1 && st1.envFlags == 2
  let preservedOk := match ← readRedundantEnv true with
    | some (r, _) => getVar r "bootcmd" == some "run boot_silo_tftp ; run boot_emmc"
    | none => false

  -- 4. Corrupt copy 1 block 0 -> redundant reader automatically falls back to valid copy 0!
  let corruptBlk := ByteArray.mk (Array.replicate 512 0xAA)
  let _ ← MtkMsdc.writeBlock true MtkMsdc.lbaUbootEnv1 corruptBlk
  let stFallback ← readSlotState true
  let fallbackOk := stFallback.copyIdx == 0 && !stFallback.upgradePending && stFallback.activeSlot == "A"

  let ok := crcOk && w0Ok && read0Ok && w1Ok && read1Ok && preservedOk && fallbackOk
  Console.puts scratchBase "BPI-R4 UbootEnv   : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end UbootEnv

end SiloEl2
