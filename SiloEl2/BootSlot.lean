import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Oled
import SiloEl2.Power
import SiloEl2.Ufs
import SiloEl2.WifiS2mpu

/-! # SiloEl2.BootSlot — Fail-Closed Android A/B `misc` BCB Failover & Slot-Success Module

Implements AOSP `struct bootloader_control` (at byte offset `0x800` = `2048` of GPT partition `"misc"`,
32 bytes total, little-endian IEEE 802.3 CRC-32 over bytes `[0..28)`) for safe Dual-Boot
(`Slot A = Stock Android`, `Slot B = Silo OS`):

  - **Strictly Fail-Closed**: dynamically resolves GPT partition `"misc"` via `Ufs.findGptPartition`
    (never hardcodes LBA), verifies `magic == 0x42414342` (`BACB` LE), `version == 1`, `nb_slot == 2`,
    and exact IEEE CRC-32 match BEFORE allowing any write, and preserves all other 4,064 bytes of
    `misc.firstLba` verbatim.
  - **Read-Only Inspect (`BA`)**: inspects live `misc` BCB with ZERO writes.
  - **`markSlotBSuccessfulIfNeeded`**: called after healthy EL2 + OLED + Launcher boot; ONLY writes
    when `activeSlot == "b"` AND `slotB.successfulBoot == false` (strict read-only NO-OP during
    Slot A RAM-boot or once Slot B is already marked successful).
  - **`failoverToSlotAAndReboot`**: verifies `slotA` is bootable (`successful == 1 || tries > 0`),
    sets `slotA` priority `15` / `tries=7` / `successful=1` and `slotB` priority `14`, sets
    `slot_suffix = "_a\0\0"`, recomputes CRC-32, writes single 4 KiB block to `misc.firstLba`,
    draws `"REBOOTING TO ANDROID (SLOT A)..."` on OLED, and issues `PSCI SYSTEM_RESET` (`0x84000009`).
  - **A slot is marked only after `Ufs.guardedWriteOk`**: a write, flush or read-back that failed stops
    everything after it. `tools/test_ota_write.sh` makes each of them fail in QEMU.
-/

namespace SiloEl2

namespace BootSlot

def bcbOffset        : Nat    := 0x800 -- 2048 bytes into `misc` block 0
def bcbSize          : Nat    := 32
def bcbCrcDataLen    : Nat    := 28
def bcbMagic         : UInt32 := 0x42414342 -- BOOT_CTRL_MAGIC ("BACB" LE)
def bcbVersion       : UInt8  := 1
def bcbExpectedSlots : UInt8  := 2
def miscBlockSize    : Nat    := 4096

-- Google Tensor (`gs101`/`gs201`/`zuma`/`zumapro`) `devinfo` A/B boot-control constants (`DevInfo.h`)
def devinfoMagic     : UInt32 := 0x49564544 -- "DEVI" LE
def devinfoMinVer32  : UInt32 := 0x00030003 -- ver_major.ver_minor >= 3.3
def devinfoAbOff     : Nat    := 48         -- offsetof(devinfo_t, ab_data)
def devinfoSize      : Nat    := 128        -- sizeof(devinfo_t)

/-- Packed 4-byte Google Tensor `struct devinfo_ab_slot_data_t`:
    - byte 0: `retry_count`
    - byte 1: `unbootable[0] | successful[1] | active[2] | fastboot_ok[3] | reserved[7:4]`
    - bytes 2..3: `unused[2]` -/
structure DevInfoSlot where
  retryCount   : UInt8 := 0
  unbootable   : Bool  := false
  successful   : Bool  := false
  active       : Bool  := false
  fastbootOk   : Bool  := false
  reservedBits : UInt8 := 0
  unused0      : UInt8 := 0
  unused1      : UInt8 := 0
  deriving BEq, DecidableEq, Inhabited

/-- Decoded view of Google Tensor `devinfo_t` header + `ab_data` ONLY (never exposes board/serial/IMEI bytes). -/
structure DevInfoAbInfo where
  magic      : UInt32      := 0
  verMajor   : UInt16      := 0
  verMinor   : UInt16      := 0
  activeSlot : String      := "?"
  slotA      : DevInfoSlot := {}
  slotB      : DevInfoSlot := {}
  valid      : Bool        := false
  deriving Inhabited

def decodeDevInfoSlot (b0 b1 b2 b3 : UInt8) : DevInfoSlot :=
  { retryCount   := b0
    unbootable   := (b1 &&& (0x01 : UInt8)) != 0
    successful   := (b1 &&& (0x02 : UInt8)) != 0
    active       := (b1 &&& (0x04 : UInt8)) != 0
    fastbootOk   := (b1 &&& (0x08 : UInt8)) != 0
    reservedBits := (b1 >>> (4 : UInt8)) &&& (0x0F : UInt8)
    unused0      := b2
    unused1      := b3 }

def encodeDevInfoSlot (s : DevInfoSlot) : UInt8 × UInt8 × UInt8 × UInt8 :=
  let b1 : UInt8 :=
    (if s.unbootable then (0x01 : UInt8) else (0 : UInt8)) |||
    (if s.successful then (0x02 : UInt8) else (0 : UInt8)) |||
    (if s.active     then (0x04 : UInt8) else (0 : UInt8)) |||
    (if s.fastbootOk then (0x08 : UInt8) else (0 : UInt8)) |||
    ((s.reservedBits &&& (0x0F : UInt8)) <<< (4 : UInt8))
  (s.retryCount, b1, s.unused0, s.unused1)

/-- Parses ONLY the header + `ab_data` (`[off+0..off+7]` and `[off+48..off+55]`) of Google Tensor `devinfo_t`.
    Never reads or exposes sensitive board/serial/SKU/IMEI regions (`[8..47]` or `[56..127]`). -/
def parseDevInfoFromBlock (blk : @& ByteArray) (off : Nat := 0) : Option DevInfoAbInfo :=
  if off + devinfoSize > blk.size then
    none
  else
    let magic  := SiloPlatform.read32Le blk (off + 0)
    let verMaj := SiloPlatform.read16Le blk (off + 4)
    let verMin := SiloPlatform.read16Le blk (off + 6)
    let ver32  := (verMaj.toUInt32 <<< 16) ||| verMin.toUInt32
    let slotA  := decodeDevInfoSlot
      (blk.get! (off + devinfoAbOff + 0)) (blk.get! (off + devinfoAbOff + 1))
      (blk.get! (off + devinfoAbOff + 2)) (blk.get! (off + devinfoAbOff + 3))
    let slotB  := decodeDevInfoSlot
      (blk.get! (off + devinfoAbOff + 4)) (blk.get! (off + devinfoAbOff + 5))
      (blk.get! (off + devinfoAbOff + 6)) (blk.get! (off + devinfoAbOff + 7))
    let active :=
      if slotA.active && !slotB.active then "a"
      else if slotB.active && !slotA.active then "b"
      else "?"
    let valid := magic == devinfoMagic && ver32 >= devinfoMinVer32 && !(slotA.active && slotB.active)
    some {
      magic      := magic
      verMajor   := verMaj
      verMinor   := verMin
      activeSlot := active
      slotA      := slotA
      slotB      := slotB
      valid      := valid
    }

theorem devinfo_slot_codec_proof :
    encodeDevInfoSlot (decodeDevInfoSlot 0x02 0x0E 0x00 0x00) = (0x02, 0x0E, 0x00, 0x00) ∧
    encodeDevInfoSlot (decodeDevInfoSlot 0x02 0x03 0x00 0x00) = (0x02, 0x03, 0x00, 0x00) ∧
    decodeDevInfoSlot 0x02 0x0E 0x00 0x00 = { retryCount := 2, unbootable := false, successful := true, active := true, fastbootOk := true } ∧
    decodeDevInfoSlot 0x02 0x03 0x00 0x00 = { retryCount := 2, unbootable := true, successful := true, active := false, fastbootOk := false } := by
  decide

/-- Pure fail-closed mutator for Tensor `devinfo` `markSlotBSuccessful`:
    - Returns `none` if `devinfo` header/version/`ab_data` is invalid.
    - Returns `some (false, blk4096)` (strict read-only NO-OP!) when `active != "b"` OR `slotB.successful == true`
      OR `slotB.unbootable == true`.
    - Returns `some (true, updated)` with `slotB.successful := true` ONLY, preserving ALL 4,088 other bytes verbatim. -/
def prepareDevInfoMarkSlotBSuccessful (blk4096 : @& ByteArray) : Option (Bool × ByteArray) := do
  if blk4096.size != miscBlockSize then none
  let info ← parseDevInfoFromBlock blk4096 0
  if !info.valid then none
  if info.activeSlot != "b" || info.slotB.successful || info.slotB.unbootable then
    return (false, blk4096)
  let slotB' : DevInfoSlot := { info.slotB with successful := true }
  let (b0, b1, b2, b3) := encodeDevInfoSlot slotB'
  let mut out := blk4096
  out := out.set! (devinfoAbOff + 4) b0
  out := out.set! (devinfoAbOff + 5) b1
  out := out.set! (devinfoAbOff + 6) b2
  out := out.set! (devinfoAbOff + 7) b3
  let info' ← parseDevInfoFromBlock out 0
  if !info'.valid || info'.activeSlot != "b" || !info'.slotB.successful then none
  return (true, out)

/-- Pure fail-closed mutator for Tensor `devinfo` `failoverToSlotAAndReboot`:
    - Rejects invalid `devinfo` (`magic != 0x49564544`, `ver < 3.3`, or dual-active).
    - Rejects unbootable Slot A (`slotA.unbootable || (!slotA.successful && slotA.retryCount == 0)`).
    - Sets `slotA.active := true` (preserving `successful`/`fastbootOk`/`reserved`, ensuring `retryCount >= 2`)
      and `slotB.active := false` (preserving all other `slotB` flags), preserving ALL 4,088 non-`ab_data` bytes verbatim. -/
def prepareDevInfoFailoverToSlotA (blk4096 : @& ByteArray) : Except String ByteArray :=
  if blk4096.size != miscBlockSize then
    .error "bad_block_len"
  else
    match parseDevInfoFromBlock blk4096 0 with
    | none => .error "bad_block_len"
    | some info =>
      if !info.valid then
        .error "invalid_devinfo"
      else if info.slotA.unbootable || (!info.slotA.successful && info.slotA.retryCount == 0) then
        .error "slotA_unbootable"
      else
        let retryA : UInt8 := if info.slotA.retryCount >= 2 then info.slotA.retryCount else 7
        let slotA' : DevInfoSlot := {
          info.slotA with
          retryCount := retryA
          unbootable := false
          active := true
        }
        let slotB' : DevInfoSlot := { info.slotB with active := false }
        let (a0, a1, a2, a3) := encodeDevInfoSlot slotA'
        let (b0, b1, b2, b3) := encodeDevInfoSlot slotB'
        let out := Id.run do
          let mut buf := blk4096
          buf := buf.set! (devinfoAbOff + 0) a0
          buf := buf.set! (devinfoAbOff + 1) a1
          buf := buf.set! (devinfoAbOff + 2) a2
          buf := buf.set! (devinfoAbOff + 3) a3
          buf := buf.set! (devinfoAbOff + 4) b0
          buf := buf.set! (devinfoAbOff + 5) b1
          buf := buf.set! (devinfoAbOff + 6) b2
          buf := buf.set! (devinfoAbOff + 7) b3
          return buf
        match parseDevInfoFromBlock out 0 with
        | some info' =>
          if info'.valid && info'.activeSlot == "a" &&
             info'.slotA.active && !info'.slotA.unbootable && !info'.slotB.active then
            .ok out
          else
            .error "post_verify_failed"
        | none => .error "post_verify_failed"

/-- `devinfo` for the time while `boot_b` is being overwritten: slot B is no longer called good and has two tries, so
    that a phone that stops half-way ends up in slot A. Refused unless slot A has booted well and still can. `false`:
    slot B was not called good, so nothing has to be written. Only the bytes of slot B change. -/
def prepareDevInfoUnmarkSlotB (blk4096 : @& ByteArray) : Except String (Bool × ByteArray) :=
  match parseDevInfoFromBlock blk4096 0 with
  | none => .error "bad_block_len"
  | some info =>
    if blk4096.size != miscBlockSize then .error "bad_block_len"
    else if !info.valid then .error "invalid_devinfo"
    else if info.slotA.unbootable || !info.slotA.successful then .error "slotA_not_good"
    else if !info.slotB.successful then .ok (false, blk4096)
    else
      let (b0, b1, b2, b3) := encodeDevInfoSlot { info.slotB with successful := false, retryCount := 2 }
      let out := (((blk4096.set! (devinfoAbOff + 4) b0).set! (devinfoAbOff + 5) b1).set! (devinfoAbOff + 6) b2).set!
        (devinfoAbOff + 7) b3
      match parseDevInfoFromBlock out 0 with
      | some now =>
        if now.valid && !now.slotB.successful && now.slotB.retryCount == 2 && now.slotA.successful then .ok (true, out)
        else .error "post_verify_failed"
      | none => .error "post_verify_failed"

/-- Pure fail-closed mutator for Tensor `devinfo` OTA Slot B arming:
    - Rejects invalid `devinfo` or unbootable Slot A (NEVER risks losing Stock Android Slot A rescue!).
    - Sets `slotB := (active=true, successful=false, unbootable=false, retry=2)` so Tensor G4 ABL
      boots the newly flashed `boot_b` and AUTOMATICALLY fails over to Stock Android on Slot A if
      the new image ever fails to reach healthy boot (`markSlotBSuccessfulIfNeeded`).
    - Sets `slotA.active := false` (preserving `slotA.successful` and ensuring `retryCount >= 2`).
    - Preserves ALL 4,088 non-`ab_data` bytes verbatim. -/
def prepareDevInfoArmSlotBOta (blk4096 : @& ByteArray) : Except String ByteArray :=
  if blk4096.size != miscBlockSize then
    .error "bad_block_len"
  else
    match parseDevInfoFromBlock blk4096 0 with
    | none => .error "bad_block_len"
    | some info =>
      if !info.valid then
        .error "invalid_devinfo"
      else if info.slotA.unbootable || (!info.slotA.successful && info.slotA.retryCount == 0) then
        .error "slotA_unbootable"
      else
        let retryA : UInt8 := if info.slotA.retryCount >= 2 then info.slotA.retryCount else 2
        let slotA' : DevInfoSlot := {
          info.slotA with
          retryCount := retryA
          unbootable := false
          active := false
        }
        let slotB' : DevInfoSlot := {
          info.slotB with
          retryCount := 2
          unbootable := false
          successful := false
          active := true
        }
        let (a0, a1, a2, a3) := encodeDevInfoSlot slotA'
        let (b0, b1, b2, b3) := encodeDevInfoSlot slotB'
        let out := Id.run do
          let mut buf := blk4096
          buf := buf.set! (devinfoAbOff + 0) a0
          buf := buf.set! (devinfoAbOff + 1) a1
          buf := buf.set! (devinfoAbOff + 2) a2
          buf := buf.set! (devinfoAbOff + 3) a3
          buf := buf.set! (devinfoAbOff + 4) b0
          buf := buf.set! (devinfoAbOff + 5) b1
          buf := buf.set! (devinfoAbOff + 6) b2
          buf := buf.set! (devinfoAbOff + 7) b3
          return buf
        match parseDevInfoFromBlock out 0 with
        | some info' =>
          if info'.valid && info'.activeSlot == "b" &&
             info'.slotB.active && !info'.slotB.successful && !info'.slotB.unbootable &&
             info'.slotB.retryCount == 2 && !info'.slotA.active && !info'.slotA.unbootable then
            .ok out
          else
            .error "post_verify_failed"
        | none => .error "post_verify_failed"

def androidBootMagic : UInt64 := 0x2144494F52444E41 -- "ANDROID!" LE
def arm64ImageMagic  : UInt32 := 0x644D5241         -- "ARMd" LE

@[inline] private def align4096U64 (n : UInt64) : UInt64 :=
  (n + 4095) &&& (~~~(4095 : UInt64))

/-- Pure fail-closed validator for Android `boot.img` v3/v4 + embedded ARM64 EL2 `Image`. -/
def validateBootImgHeaderPure (magic : UInt64) (ksize rsize hver armMagic : UInt32) (imgBytes : UInt64) : Bool :=
  let ks := ksize.toUInt64
  let rs := rsize.toUInt64
  let minSz := 4096 + align4096U64 ks + align4096U64 rs
  magic == androidBootMagic &&
  (hver == 3 || hver == 4) &&
  armMagic == arm64ImageMagic &&
  ks >= 4096 &&
  imgBytes >= 8192 &&
  imgBytes <= Ufs.bootBMaxBytes &&
  minSz <= imgBytes

theorem boot_img_header_proof :
    validateBootImgHeaderPure androidBootMagic 24399400 173307 4 arm64ImageMagic 24580096 = true ∧
    validateBootImgHeaderPure 0 24399400 173307 4 arm64ImageMagic 24580096 = false ∧
    validateBootImgHeaderPure androidBootMagic 24399400 173307 2 arm64ImageMagic 24580096 = false ∧
    validateBootImgHeaderPure androidBootMagic 24399400 173307 4 0 24580096 = false ∧
    validateBootImgHeaderPure androidBootMagic 24399400 173307 4 arm64ImageMagic 24580000 = false ∧
    validateBootImgHeaderPure androidBootMagic 24399400 173307 4 arm64ImageMagic 0x04000001 = false := by
  decide

def validateStagedBootImgMem (srcPa imgBytes : UInt64) : BaseIO (Except String Unit) := do
  if imgBytes < 8192 || imgBytes > Ufs.bootBMaxBytes then
    return .error "bad_img_size"
  let magic ← Hal.rd64LeMem srcPa
  let ksize ← Hal.rd32LeMem (srcPa + 8)
  let rsize ← Hal.rd32LeMem (srcPa + 12)
  let hver  ← Hal.rd32LeMem (srcPa + 40)
  let armM  ← Hal.rd32LeMem (srcPa + 4096 + 0x38)
  if !validateBootImgHeaderPure magic ksize rsize hver armM imgBytes then
    return .error "bad_boot_img_hdr"
  return .ok ()

/-- Packed 2-byte AOSP `struct slot_metadata`:
    - byte 0: `priority[3:0] | tries_remaining[6:4] | successful_boot[7]`
    - byte 1: `verity_corrupted[0] | reserved[7:1]` -/
structure SlotMeta where
  priority        : UInt8 := 0
  triesRemaining  : UInt8 := 0
  successfulBoot  : Bool  := false
  verityCorrupted : Bool  := false
  reservedBits    : UInt8 := 0
  deriving BEq, DecidableEq, Inhabited

/-- Decoded view of AOSP `struct bootloader_control` at `misc.firstLba + 0x800`. -/
structure BcbInfo where
  magic         : UInt32   := 0
  version       : UInt8    := 0
  nbSlot        : UInt8    := 0
  recoveryTries : UInt8    := 0
  mergeStatus   : UInt8    := 0
  storedCrc     : UInt32   := 0
  calcCrc       : UInt32   := 0
  crcOk         : Bool     := false
  activeSlot    : String   := "?"
  slotA         : SlotMeta := {}
  slotB         : SlotMeta := {}
  valid         : Bool     := false
  deriving Inhabited

def decodeSlotMeta (b0 b1 : UInt8) : SlotMeta :=
  { priority        := b0 &&& 0x0F
    triesRemaining  := (b0 >>> 4) &&& 0x07
    successfulBoot  := (b0 &&& 0x80) != 0
    verityCorrupted := (b1 &&& 0x01) != 0
    reservedBits    := (b1 >>> 1) &&& 0x7F }

def encodeSlotMeta (m : SlotMeta) : UInt8 × UInt8 :=
  let b0 : UInt8 :=
    (m.priority &&& (0x0F : UInt8)) |||
    ((m.triesRemaining &&& (0x07 : UInt8)) <<< (4 : UInt8)) |||
    (if m.successfulBoot then (0x80 : UInt8) else (0 : UInt8))
  let b1 : UInt8 :=
    (if m.verityCorrupted then (0x01 : UInt8) else (0 : UInt8)) |||
    ((m.reservedBits &&& (0x7F : UInt8)) <<< (1 : UInt8))
  (b0, b1)

/-- One-byte step of standard reflected IEEE 802.3 CRC-32 (polynomial `0xEDB88320`). -/
def crc32StepByte (crc : UInt32) (b : UInt8) : UInt32 :=
  let stepBit (c : UInt32) : UInt32 :=
    if (c &&& 1) != 0 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
  let c0 := crc ^^^ b.toUInt32
  stepBit (stepBit (stepBit (stepBit (stepBit (stepBit (stepBit (stepBit c0)))))))

/-- Standard IEEE 802.3 little-endian CRC-32 (`0xEDB88320`, init `0xFFFFFFFF`, final XOR `0xFFFFFFFF`),
    matching AOSP `BootloaderControlLECRC` over `[off, off + len)`. -/
def crc32Le (buf : @& ByteArray) (off len : Nat) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xFFFFFFFF
  let lim := if off + len <= buf.size then off + len else buf.size
  let mut i := off
  while i < lim do
    crc := crc32StepByte crc (buf.get! i)
    i := i + 1
  return crc ^^^ 0xFFFFFFFF

theorem slot_meta_and_crc_step_proof :
    encodeSlotMeta (decodeSlotMeta 0xFF 0x00) = (0xFF, 0x00) ∧
    encodeSlotMeta (decodeSlotMeta 0x6E 0x01) = (0x6E, 0x01) ∧
    decodeSlotMeta 0xFF 0x00 = { priority := 15, triesRemaining := 7, successfulBoot := true, verityCorrupted := false, reservedBits := 0 } ∧
    decodeSlotMeta 0x6E 0x01 = { priority := 14, triesRemaining := 6, successfulBoot := false, verityCorrupted := true, reservedBits := 0 } ∧
    (crc32StepByte 0xFFFFFFFF 0x31 ^^^ 0xFFFFFFFF) = 0x83DCEFB7 := by
  decide

private def hexNib (n : UInt32) : Char :=
  let v := (n &&& 0xF).toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

def hex32Str (v : UInt32) : String :=
  "0x" ++ String.ofList [
    hexNib (v >>> 28), hexNib (v >>> 24), hexNib (v >>> 20), hexNib (v >>> 16),
    hexNib (v >>> 12), hexNib (v >>> 8),  hexNib (v >>> 4),  hexNib v
  ]

private def setU32Le (buf : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let b0 := buf.set! off (v &&& 0xFF).toUInt8
  let b1 := b0.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
  let b2 := b1.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
  b2.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8

private def decodeActiveSlot (b0 b1 b2 : UInt8) : String :=
  if b0 == 0x5F && b1 == 0x61 && b2 == 0 then "a"
  else if b0 == 0x5F && b1 == 0x62 && b2 == 0 then "b"
  else if b0 == 0x61 && b1 == 0 then "a"
  else if b0 == 0x62 && b1 == 0 then "b"
  else "?"

/-- Parses AOSP `struct bootloader_control` at offset `0x800` inside a 4 KiB `misc` block.
    Returns `none` only if `blk4096.size != 4096`; otherwise sets `valid = true` iff
    `magic == 0x42414342 && version == 1 && nb_slot == 2 && crcOk`. -/
def parseBcbFromBlock (blk4096 : @& ByteArray) : Option BcbInfo :=
  if blk4096.size != miscBlockSize then
    none
  else
    let s0 := blk4096.get! (bcbOffset + 0)
    let s1 := blk4096.get! (bcbOffset + 1)
    let s2 := blk4096.get! (bcbOffset + 2)
    let magic := SiloPlatform.read32Le blk4096 (bcbOffset + 4)
    let ver   := blk4096.get! (bcbOffset + 8)
    let bf9   := blk4096.get! (bcbOffset + 9)
    let bf10  := blk4096.get! (bcbOffset + 10)
    let nbSlot : UInt8 := bf9 &&& (0x07 : UInt8)
    let recTries : UInt8 := (bf9 >>> (3 : UInt8)) &&& (0x07 : UInt8)
    let mergeSt : UInt8 := ((bf9 >>> (6 : UInt8)) &&& (0x03 : UInt8)) ||| ((bf10 &&& (0x01 : UInt8)) <<< (2 : UInt8))
    let slotA := decodeSlotMeta (blk4096.get! (bcbOffset + 12)) (blk4096.get! (bcbOffset + 13))
    let slotB := decodeSlotMeta (blk4096.get! (bcbOffset + 14)) (blk4096.get! (bcbOffset + 15))
    let storedCrc := SiloPlatform.read32Le blk4096 (bcbOffset + 28)
    let calcCrc   := crc32Le blk4096 bcbOffset bcbCrcDataLen
    let crcOk     := storedCrc == calcCrc
    let active    := decodeActiveSlot s0 s1 s2
    let valid     := magic == bcbMagic && ver == bcbVersion && nbSlot == bcbExpectedSlots && crcOk
    some {
      magic         := magic
      version       := ver
      nbSlot        := nbSlot
      recoveryTries := recTries
      mergeStatus   := mergeSt
      storedCrc     := storedCrc
      calcCrc       := calcCrc
      crcOk         := crcOk
      activeSlot    := active
      slotA         := slotA
      slotB         := slotB
      valid         := valid
    }

private def fmtSlot (m : SlotMeta) : String :=
  "(" ++ Nat.repr m.priority.toNat ++ "," ++
  Nat.repr m.triesRemaining.toNat ++ "," ++
  (if m.successfulBoot then "1" else "0") ++ ")"

def formatInspectLine (found : Bool) (lba : UInt64) (info? : Option BcbInfo) : String :=
  match info? with
  | none =>
    "MISC BCB: found=" ++ (if found then "1" else "0") ++
    " lba=" ++ Nat.repr lba.toNat ++
    " magic=0x00000000 ver=0 nb=0 crcOk=0 active=? slotA(0,0,0) slotB(0,0,0)\n"
  | some info =>
    "MISC BCB: found=" ++ (if found then "1" else "0") ++
    " lba=" ++ Nat.repr lba.toNat ++
    " magic=" ++ hex32Str info.magic ++
    " ver=" ++ Nat.repr info.version.toNat ++
    " nb=" ++ Nat.repr info.nbSlot.toNat ++
    " crcOk=" ++ (if info.crcOk then "1" else "0") ++
    " active=" ++ info.activeSlot ++
    " slotA" ++ fmtSlot info.slotA ++
    " slotB" ++ fmtSlot info.slotB ++ "\n"

/-- Pure fail-closed mutator for `markSlotBSuccessfulIfNeeded`:
    - Returns `none` if the existing BCB is invalid (magic/version/nb_slot/CRC mismatch).
    - Returns `some (false, blk4096)` (strict NO-OP!) when `active != "b"` OR `slotB.successfulBoot == true`.
    - Returns `some (true, updated)` with `slotB.successfulBoot := true` and recomputed CRC-32,
      preserving all other 4,064 bytes of the 4 KiB block verbatim. -/
def prepareMarkSlotBSuccessful (blk4096 : @& ByteArray) : Option (Bool × ByteArray) := do
  let info ← parseBcbFromBlock blk4096
  if !info.valid then none
  if info.activeSlot != "b" || info.slotB.successfulBoot then
    return (false, blk4096)
  let slotB' : SlotMeta := { info.slotB with successfulBoot := true }
  let (b0, b1) := encodeSlotMeta slotB'
  let mut out := blk4096
  out := out.set! (bcbOffset + 14) b0
  out := out.set! (bcbOffset + 15) b1
  let newCrc := crc32Le out bcbOffset bcbCrcDataLen
  out := setU32Le out (bcbOffset + 28) newCrc
  let info' ← parseBcbFromBlock out
  if !info'.valid || !info'.slotB.successfulBoot then none
  return (true, out)

/-- Pure fail-closed mutator for `failoverToSlotAAndReboot`:
    - Rejects any invalid BCB (`magic`/`version`/`nb_slot`/`crcOk`).
    - Rejects if Slot A is unbootable (`!(slotA.successfulBoot || slotA.triesRemaining > 0)` or `verityCorrupted`).
    - Sets `slot_suffix = "_a\0\0"`, `slotA = (priority=15, tries=7, successful=1)`,
      `slotB.priority = 14`, recomputes IEEE CRC-32, preserves all other 4,064 bytes verbatim. -/
def prepareFailoverToSlotA (blk4096 : @& ByteArray) : Except String ByteArray :=
  match parseBcbFromBlock blk4096 with
  | none => .error "bad_block_len"
  | some info =>
    if !info.valid then
      .error "invalid_bcb"
    else if (!info.slotA.successfulBoot && info.slotA.triesRemaining == 0) || info.slotA.verityCorrupted then
      .error "slotA_unbootable"
    else
      let slotA' : SlotMeta := {
        priority := 15
        triesRemaining := 7
        successfulBoot := true
        verityCorrupted := false
        reservedBits := info.slotA.reservedBits
      }
      let slotB' : SlotMeta := { info.slotB with priority := 14 }
      let (a0, a1) := encodeSlotMeta slotA'
      let (b0, b1) := encodeSlotMeta slotB'
      let out := Id.run do
        let mut buf := blk4096
        buf := buf.set! (bcbOffset + 0) 0x5F -- '_'
        buf := buf.set! (bcbOffset + 1) 0x61 -- 'a'
        buf := buf.set! (bcbOffset + 2) 0x00
        buf := buf.set! (bcbOffset + 3) 0x00
        buf := buf.set! (bcbOffset + 12) a0
        buf := buf.set! (bcbOffset + 13) a1
        buf := buf.set! (bcbOffset + 14) b0
        buf := buf.set! (bcbOffset + 15) b1
        let newCrc := crc32Le buf bcbOffset bcbCrcDataLen
        buf := setU32Le buf (bcbOffset + 28) newCrc
        return buf
      match parseBcbFromBlock out with
      | some info' =>
        if info'.valid && info'.activeSlot == "a" &&
           info'.slotA.priority == 15 && info'.slotA.triesRemaining == 7 &&
           info'.slotA.successfulBoot && info'.slotB.priority == 14 then
          .ok out
        else
          .error "post_verify_failed"
      | none => .error "post_verify_failed"

/-! ## Hardware UFS Access Helpers (Strictly Gated on `!isQemuVirt`) -/

private def initUfsArena : BaseIO (Option Hal.UfsDmaArena) := do
  if (← Hal.probeRd32 0x13200000) == 0xDEADFA17 then
    return none
  let ufsArena := Hal.mintHwUfsDmaArena ()
  let alreadyUp ← Ufs.tryReuseAblLink false ufsArena
  if !alreadyUp then
    let _ ← WifiS2mpu.cageHsi2 false (WifiS2mpu.mkDefaultWifiWindow ())
      (WifiS2mpu.mkDefaultUfsWindow ()) WifiS2mpu.defaultWifiSmptPa 1
    let wake ← Ufs.ufsWakeAndLinkup false
    if (wake >>> 32) != 1 then
      return none
    let _ ← Ufs.nopPing false ufsArena
    let _ ← Ufs.deviceInit false ufsArena
  return some ufsArena

private def countNonZeroBytes (blk : @& ByteArray) : Nat := Id.run do
  let mut nz : Nat := 0
  for i in [:blk.size] do
    if blk.get! i != 0 then nz := nz + 1
  return nz

private def fmtGptAttr (name : String) (opt : Option (UInt64 × UInt64 × UInt64)) : String :=
  match opt with
  | none => name ++ "=none"
  | some (firstLba, _, attr) =>
    name ++ "(lba=" ++ Nat.repr firstLba.toNat ++ ",attr=" ++ Console.hex64Str attr ++ ")"

private def fmtDevInfoSlot (s : DevInfoSlot) : String :=
  "(retry=" ++ Nat.repr s.retryCount.toNat ++
  ",unboot=" ++ (if s.unbootable then "1" else "0") ++
  ",ok=" ++ (if s.successful then "1" else "0") ++
  ",act=" ++ (if s.active then "1" else "0") ++
  ",fbOk=" ++ (if s.fastbootOk then "1" else "0") ++ ")"

def formatDevInfoLines (found : Bool) (lun lba blks off : UInt64) (src : String)
    (blk1Devi : Bool) (info? : Option DevInfoAbInfo) : String :=
  match info? with
  | none =>
    "DEVINFO: found=" ++ (if found then "1" else "0") ++
    " lun=" ++ Nat.repr lun.toNat ++ " src=" ++ src ++
    " lba=" ++ Nat.repr lba.toNat ++ " blks=" ++ Nat.repr blks.toNat ++
    " off=" ++ Nat.repr off.toNat ++ " magic=0x00000000 ver=0.0 valid=0 blk1Devi=0\n"
  | some info =>
    -- Privacy guardrail: ONLY print magic (iff DEVI, else 0x00000000), version, and ab_data bitfields; NEVER raw bytes!
    let safeMagic := if info.magic == devinfoMagic then hex32Str info.magic else "0x00000000(non-DEVI)"
    "DEVINFO: found=" ++ (if found then "1" else "0") ++
    " lun=" ++ Nat.repr lun.toNat ++ " src=" ++ src ++
    " lba=" ++ Nat.repr lba.toNat ++ " blks=" ++ Nat.repr blks.toNat ++
    " off=" ++ Nat.repr off.toNat ++
    " magic=" ++ safeMagic ++
    " ver=" ++ Nat.repr info.verMajor.toNat ++ "." ++ Nat.repr info.verMinor.toNat ++
    " valid=" ++ (if info.valid then "1" else "0") ++
    " blk1Devi=" ++ (if blk1Devi then "1" else "0") ++ "\n" ++
    "DEVINFO AB: active=" ++ info.activeSlot ++
    " slotA" ++ fmtDevInfoSlot info.slotA ++
    " slotB" ++ fmtDevInfoSlot info.slotB ++ "\n"

/-- Fast dynamic lookup of Tensor `"devinfo"` block 0 (checks LUN 3 first, then 0..2). ZERO writes. -/
private def readDevInfoFirstBlockFast (arena : @& Hal.UfsDmaArena) :
    BaseIO (Option (UInt64 × UInt64 × ByteArray)) := do
  for lun in [3, 0, 1, 2] do
    Hal.pumpUsbKeepAlive
    let lun64 := lun.toUInt64
    match ← Ufs.findGptPartitionWithAttrOnLun false arena lun64 "devinfo" with
    | some (firstLba, lastLba, _) =>
      if firstLba <= lastLba then
        match ← Ufs.readBlockBytesOnLun false arena lun64 firstLba with
        | some blk0 => return some (lun64, firstLba, blk0)
        | none => pure ()
    | none => pure ()
  return none

/-- Strictly read-only scan across UFS LUNs `0..3` (stopping early after LUN 3 if `"devinfo"` found)
    for Google Tensor `"devinfo"` + `bBootLunEn` (`0x00`). ZERO writes, ZERO raw strings/serials. -/
private def probeDevInfoReadOnly (arena : @& Hal.UfsDmaArena) : BaseIO String := do
  let mut lunSummary := "UFS LUNS:"
  let mut devLines := ""
  let mut foundDev := false
  let mut ablAttrs := ""
  let bootLuRaw ← Ufs.queryReadAttr false arena Ufs.queryAttrBootLuEn
  let bootLuStr :=
    if (bootLuRaw >>> 32) == 1 then Nat.repr (bootLuRaw &&& 0xFF).toNat
    else "err"
  for lunNat in [:4] do
    Hal.pumpUsbKeepAlive
    let lun := lunNat.toUInt64
    match ← Ufs.probeLunGptEntries false arena lun with
    | some numEnt =>
      let namesTag ←
        if lunNat > 0 then
          let ns ← Ufs.listGptNamesOnLun false arena lun
          pure (if ns == "" then "" else "[" ++ ns ++ "]")
        else pure ""
      lunSummary := lunSummary ++ " L" ++ Nat.repr lunNat ++ "=gpt(" ++ Nat.repr numEnt.toNat ++ ")" ++ namesTag
      if !foundDev then
        match ← Ufs.findGptPartitionWithAttrOnLun false arena lun "devinfo" with
        | some (firstLba, lastLba, _) =>
          let blks := if lastLba >= firstLba then lastLba - firstLba + 1 else 0
          match ← Ufs.readBlockBytesOnLun false arena lun firstLba with
          | some blk0 =>
            let blk1Devi ←
              if lastLba > firstLba then
                match ← Ufs.readBlockBytesOnLun false arena lun (firstLba + 1) with
                | some blk1 => pure (SiloPlatform.read32Le blk1 0 == devinfoMagic)
                | none => pure false
              else pure false
            devLines := formatDevInfoLines true lun firstLba blks 0 "gpt" blk1Devi (parseDevInfoFromBlock blk0 0)
            foundDev := true
          | none =>
            devLines := formatDevInfoLines true lun firstLba blks 0 "gpt_rderr" false none
            foundDev := true
        | none => pure ()
      if ablAttrs == "" then
        let ablA ← Ufs.findGptPartitionWithAttrOnLun false arena lun "abl_a"
        let ablB ← Ufs.findGptPartitionWithAttrOnLun false arena lun "abl_b"
        if ablA.isSome || ablB.isSome then
          ablAttrs := "ABL ATTRS(L" ++ Nat.repr lunNat ++ "): " ++
            fmtGptAttr "abl_a" ablA ++ " " ++ fmtGptAttr "abl_b" ablB ++ "\n"
    | none =>
      match ← Ufs.readBlockBytesOnLun false arena lun 0 with
      | some blk0 =>
        let m0 := SiloPlatform.read32Le blk0 0
        if m0 == devinfoMagic then
          lunSummary := lunSummary ++ " L" ++ Nat.repr lunNat ++ "=raw(DEVI)"
          if !foundDev then
            let blk1Devi ←
              match ← Ufs.readBlockBytesOnLun false arena lun 1 with
              | some blk1 => pure (SiloPlatform.read32Le blk1 0 == devinfoMagic)
              | none => pure false
            devLines := formatDevInfoLines true lun 0 1 0 "raw" blk1Devi (parseDevInfoFromBlock blk0 0)
            foundDev := true
        else
          lunSummary := lunSummary ++ " L" ++ Nat.repr lunNat ++ "=raw"
      | none =>
        lunSummary := lunSummary ++ " L" ++ Nat.repr lunNat ++ "=none"
  if !foundDev then
    devLines := formatDevInfoLines false 0 0 0 0 "none" false none
  return lunSummary ++ " bBootLunEn=" ++ bootLuStr ++ "\n" ++ devLines ++ ablAttrs

/-- Read-only `BA` console inspect of live Pixel `"misc"` BCB + Tensor G4 `"devinfo"` A/B + GPT attributes (`ZERO` writes!). -/
def inspectMiscBcb (isQemuVirt : Bool) : BaseIO String := do
  if isQemuVirt then
    return "MISC BCB: found=0 lba=0 magic=0x00000000 ver=0 nb=0 crcOk=0 active=? slotA(0,0,0) slotB(0,0,0) (qemu)\nDEVINFO: found=0 lun=0 src=qemu lba=0 blks=0 off=0 magic=0x00000000 ver=0.0 valid=0 blk1Devi=0\n"
  let some arena ← initUfsArena
    | return formatInspectLine false 0 none
  let miscLine ← match ← Ufs.readMiscFirstBlock false arena with
    | none => pure (formatInspectLine false 0 none)
    | some (firstLba, blk) =>
      let base := formatInspectLine true firstLba (parseBcbFromBlock blk)
      let nz := countNonZeroBytes blk
      pure (base ++ "MISC BLK0: nonZeroBytes=" ++ Nat.repr nz ++ "\n")
  let bootA ← Ufs.findGptPartitionWithAttr false arena "boot_a"
  let bootB ← Ufs.findGptPartitionWithAttr false arena "boot_b"
  let initA ← Ufs.findGptPartitionWithAttr false arena "init_boot_a"
  let initB ← Ufs.findGptPartitionWithAttr false arena "init_boot_b"
  let gptLine := "GPT ATTRS: " ++
    fmtGptAttr "boot_a" bootA ++ " " ++ fmtGptAttr "boot_b" bootB ++ " " ++
    fmtGptAttr "init_boot_a" initA ++ " " ++ fmtGptAttr "init_boot_b" initB ++ "\n"
  let devInfoLines ← probeDevInfoReadOnly arena
  return miscLine ++ gptLine ++ devInfoLines

/-- Marks Slot B successful ONLY if Tensor `"devinfo"` (primary) or AOSP `"misc"` BCB (fallback)
    is valid, `active == "b"`, and `slotB.successful == 0`.
    Guaranteed 100% read-only NO-OP during Slot A RAM-boot or once Slot B is already marked successful. -/
def markSlotBSuccessfulIfNeeded (isQemuVirt : Bool) (_scratchBase : UInt64) : BaseIO String := do
  if isQemuVirt then
    return "BOOT_SLOT: qemu_skip\n"
  let some arena ← initUfsArena
    | return "BOOT_SLOT: FAIL_CLOSED no_ufs\n"
  -- Primary: Google Tensor `devinfo` (LUN 3 GPT `"devinfo"`, `magic == DEVI`, `ver >= 3.3`)
  match ← readDevInfoFirstBlockFast arena with
  | some (lun, firstLba, blk) =>
    let preHash := Hal.fnv1a64Bytes blk miscBlockSize
    let some info := parseDevInfoFromBlock blk 0
      | return "BOOT_SLOT: FAIL_CLOSED bad_devinfo_len(L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++ ")\n"
    match prepareDevInfoMarkSlotBSuccessful blk with
    | some (false, _) =>
      return "BOOT_SLOT: NOOP devinfo(L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++
        ") active=" ++ info.activeSlot ++
        " slotA" ++ fmtDevInfoSlot info.slotA ++
        " slotB" ++ fmtDevInfoSlot info.slotB ++ "\n"
    | some (true, updated) =>
      let wr ← Ufs.writeDevInfoBlockGuarded false arena lun updated preHash
      if Ufs.guardedWriteOk wr then
        return "BOOT_SLOT: MARKED_SLOT_B_SUCCESSFUL devinfo(L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++ ")\n"
      else
        return "BOOT_SLOT: ERR devinfo_write=" ++ Console.hex64Str wr ++ "\n"
    | none =>
      return "BOOT_SLOT: FAIL_CLOSED invalid_devinfo(L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++ ")\n"
  | none =>
    -- Fallback: generic AOSP `misc` BCB
    let some (firstLba, blk) ← Ufs.readMiscFirstBlock false arena
      | return "BOOT_SLOT: FAIL_CLOSED no_devinfo_or_misc\n"
    let preHash := Hal.fnv1a64Bytes blk miscBlockSize
    let some info := parseBcbFromBlock blk
      | return "BOOT_SLOT: FAIL_CLOSED bad_block_len lba=" ++ Nat.repr firstLba.toNat ++ "\n"
    match prepareMarkSlotBSuccessful blk with
    | some (false, _) =>
      return "BOOT_SLOT: NOOP misc lba=" ++ Nat.repr firstLba.toNat ++
        " active=" ++ info.activeSlot ++
        " slotA" ++ fmtSlot info.slotA ++
        " slotB" ++ fmtSlot info.slotB ++ "\n"
    | some (true, updated) =>
      let wr ← Ufs.writeMiscBcbBlockGuarded false arena updated preHash
      if Ufs.guardedWriteOk wr then
        return "BOOT_SLOT: MARKED_SLOT_B_SUCCESSFUL misc lba=" ++ Nat.repr firstLba.toNat ++ "\n"
      else
        return "BOOT_SLOT: ERR write=" ++ Console.hex64Str wr ++ "\n"
    | none =>
      return "BOOT_SLOT: FAIL_CLOSED invalid_bcb lba=" ++ Nat.repr firstLba.toNat ++ "\n"

private def drawFailoverBanner (fb : @& Hal.FbSurface) (title msg : String) : BaseIO Unit := do
  if fb.fbBase == 0 || fb.width < 200 || fb.height < 400 then return ()
  Oled.drawTrustedProgressBar fb title msg 100
  let cardX : UInt32 := 48
  let cardY : UInt32 := Oled.trustedTopY + 120
  let cardW : UInt32 := fb.width - 96
  let cardH : UInt32 := 260
  Oled.fillRect fb cardX cardY cardW cardH Oled.colCardBg
  Oled.fillRect fb cardX cardY cardW 6 Oled.colAmber
  Oled.drawString fb (cardX + 36) (cardY + 48) 3 title Oled.colWhite Oled.colCardBg
  Oled.drawString fb (cardX + 36) (cardY + 132) 2 msg Oled.colCyan Oled.colCardBg
  Oled.flushRows fb.fbBase fb.stride cardY cardH

/-- Fail-closed switch of active A/B slot to Stock Android (`Slot A`), OLED confirmation,
    and `PSCI SYSTEM_RESET` (`0x84000009`).
    On Tensor G4: updates `"devinfo"` `ab_data` (`[48..55]` ONLY, preserving all 4,088 other bytes)
    AND switches UFS `bBootLunEn` -> `1` (Boot LU A / LUN1). Refuses to write if invalid or Slot A unbootable. -/
def failoverToSlotAAndReboot (isQemuVirt : Bool) (fb : @& Hal.FbSurface) (scratchBase : UInt64) : BaseIO String := do
  if isQemuVirt then
    drawFailoverBanner fb "SILO DUAL-BOOT" "REBOOTING TO ANDROID (SLOT A)..."
    return "BOOT_SLOT: QEMU_SIM failover_to_slot_a\n"
  let some arena ← initUfsArena
    | return "BOOT_SLOT: FAIL_CLOSED no_ufs\n"
  -- Primary: Google Tensor `devinfo` + UFS `bBootLunEn=1`
  match ← readDevInfoFirstBlockFast arena with
  | some (lun, firstLba, blk) =>
    let preHash := Hal.fnv1a64Bytes blk miscBlockSize
    match prepareDevInfoFailoverToSlotA blk with
    | .error e =>
      Console.println scratchBase ("BOOT_SLOT FAILOVER DENIED (devinfo): " ++ e)
      drawFailoverBanner fb "SLOT A FAILOVER BLOCKED" ("FAIL-CLOSED: " ++ e)
      return "BOOT_SLOT: FAIL_CLOSED " ++ e ++ " devinfo(L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++ ")\n"
    | .ok updated =>
      let wr ← Ufs.writeDevInfoBlockGuarded false arena lun updated preHash
      if !Ufs.guardedWriteOk wr then
        let errStr := "devinfo_write=" ++ Console.hex64Str wr
        Console.println scratchBase ("BOOT_SLOT FAILOVER WRITE ERR: " ++ errStr)
        drawFailoverBanner fb "SLOT A FAILOVER ERROR" errStr
        return "BOOT_SLOT: ERR " ++ errStr ++ "\n"
      -- Sync UFS Boot LU Enable attribute to Boot LU A (0x01) for BL1_A / ABL_A. If that fails the phone restarts all
      -- the same, for slot A is marked already and the owner has asked for it, but the failure is said.
      let luWr ← Ufs.queryWriteBootLunEnGuarded false arena 1
      let lunErr := if Ufs.guardedWriteOk luWr then "" else " ERR boot_lun=" ++ Console.hex64Str luWr
      Console.println scratchBase ("BOOT_SLOT: SWITCHED TO SLOT A devinfo(L" ++ Nat.repr lun.toNat ++ ":" ++
        Nat.repr firstLba.toNat ++ ") bBootLunEn=" ++ Console.hex64Str luWr ++ " -> PSCI SYSTEM_RESET")
      if lunErr == "" then
        drawFailoverBanner fb "SILO DUAL-BOOT" "REBOOTING TO ANDROID (SLOT A)..."
        Hal.delayMs 250
      else
        Console.println scratchBase ("BOOT_SLOT: THE BOOT LUN IS STILL THAT OF SLOT B:" ++ lunErr)
        drawFailoverBanner fb "BOOT LUN NOT SWITCHED" "ANDROID MAY NOT START. REBOOTING..."
        Hal.delayMs 5000
      Power.psciSystemReset false
      return "BOOT_SLOT: REBOOTING_TO_SLOT_A devinfo(L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++ ")" ++
        lunErr ++ "\n"
  | none =>
    -- Fallback: generic AOSP `misc` BCB
    let some (firstLba, blk) ← Ufs.readMiscFirstBlock false arena
      | return "BOOT_SLOT: FAIL_CLOSED no_devinfo_or_misc\n"
    let preHash := Hal.fnv1a64Bytes blk miscBlockSize
    match prepareFailoverToSlotA blk with
    | .error e =>
      Console.println scratchBase ("BOOT_SLOT FAILOVER DENIED: " ++ e)
      drawFailoverBanner fb "SLOT A FAILOVER BLOCKED" ("FAIL-CLOSED: " ++ e)
      return "BOOT_SLOT: FAIL_CLOSED " ++ e ++ " lba=" ++ Nat.repr firstLba.toNat ++ "\n"
    | .ok updated =>
      let wr ← Ufs.writeMiscBcbBlockGuarded false arena updated preHash
      if !Ufs.guardedWriteOk wr then
        let errStr := "write=" ++ Console.hex64Str wr
        Console.println scratchBase ("BOOT_SLOT FAILOVER WRITE ERR: " ++ errStr)
        drawFailoverBanner fb "SLOT A FAILOVER ERROR" errStr
        return "BOOT_SLOT: ERR " ++ errStr ++ "\n"
      Console.println scratchBase ("BOOT_SLOT: SWITCHED TO SLOT A misc lba=" ++ Nat.repr firstLba.toNat ++ " -> PSCI SYSTEM_RESET")
      drawFailoverBanner fb "SILO DUAL-BOOT" "REBOOTING TO ANDROID (SLOT A)..."
      Hal.delayMs 250
      Power.psciSystemReset false
      return "BOOT_SLOT: REBOOTING_TO_SLOT_A misc lba=" ++ Nat.repr firstLba.toNat ++ "\n"

private def hexByte2 (b : UInt8) : String :=
  String.ofList [hexNib (b.toUInt32 >>> 4), hexNib b.toUInt32]

def sha256ShortHex (d : @& ByteArray) : String := Id.run do
  let n := if d.size < 8 then d.size else 8
  let mut s := ""
  for i in [:n] do
    s := s ++ hexByte2 (d.get! i)
  return s

/-- Fail-closed cable-free OTA flasher for `boot_b`:
    1. Validates Android `boot.img` v3/v4 header + ARM64 `Image` magic in staged RAM,
    2. Computes full 256-bit SHA-256 of staged RAM and checks constant-time match against `expSha256`
       BEFORE touching a single sector of UFS,
    3. Takes the mark of a good boot from slot B, and refuses the update if slot A is not known to be good, so that an
       update that stops half-way does not leave a damaged `boot_b` called good (`prepareDevInfoUnmarkSlotB`),
    4. Writes ONLY GPT-resolved `"boot_b"` on LUN 0 via S2MPU-caged 256 KiB DMA chunks + `SYNCHRONIZE CACHE(10)`
       + full NAND SHA-256 read-back verification (`Ufs.writeBootBImageGuarded`),
    5. Arms Tensor G4 `devinfo(L3:6)` with `slotB(active=1, ok=0, retry=2)` + `bBootLunEn=2` while
       preserving Slot A Stock Android rescue untouched (`prepareDevInfoArmSlotBOta`).
    Caller sends reply over Wi-Fi/USB, drains TX, then calls `rebootAfterOta`. -/
def flashBootBFromStagedRam (isQemuVirt : Bool) (fb : @& Hal.FbSurface) (scratchBase srcPa imgBytes : UInt64)
    (expSha256 : @& ByteArray) (onKeepAlive : BaseIO Unit := pure ()) : BaseIO (Bool × String) := do
  if expSha256.size != 32 then
    return (false, "ERR OTA bad_sha256_len\n")
  match ← validateStagedBootImgMem srcPa imgBytes with
  | .error e =>
    return (false, "ERR OTA " ++ e ++ "\n")
  | .ok () => pure ()
  let shaWorkPa : UInt64 := if isQemuVirt then scratchBase + 0x6000 else 0x84403000
  if fb.fbBase != 0 then
    Oled.drawTrustedProgressBar fb "SILO OTA -> BOOT_B" "VERIFYING RAM SHA-256..." 10
  let ramDigest ← Ufs.sha256PhysMem shaWorkPa srcPa imgBytes
  onKeepAlive
  if !Ufs.ctEq32 ramDigest expSha256 then
    if fb.fbBase != 0 then
      Oled.drawTrustedProgressBar fb "SILO OTA ABORTED" "RAM SHA-256 MISMATCH" 0
    return (false, "ERR OTA sha256_mismatch got=" ++ sha256ShortHex ramDigest ++ "\n")
  if isQemuVirt then
    return (true, "OK OTA_BOOT_B qemu_sim bytes=" ++ Nat.repr imgBytes.toNat ++
      " sha256=" ++ sha256ShortHex ramDigest ++ "\n")
  let some arena ← initUfsArena
    | return (false, "ERR OTA no_ufs\n")
  let some (lun, _, blk) ← readDevInfoFirstBlockFast arena
    | return (false, "ERR OTA no_devinfo\n")
  match prepareDevInfoUnmarkSlotB blk with
  | .error e => return (false, "ERR OTA devinfo_unmark=" ++ e ++ "\n")
  | .ok (false, _) => pure ()
  | .ok (true, updated) =>
    let wr ← Ufs.writeDevInfoBlockGuarded false arena lun updated (Hal.fnv1a64Bytes blk miscBlockSize)
    if !Ufs.guardedWriteOk wr then
      return (false, "ERR OTA devinfo_unmark=" ++ Console.hex64Str wr ++ "\n")
  let stage256kPa : UInt64 := 0x84440000
  let mut lastPct : UInt32 := 10
  let lastPctRef ← IO.mkRef lastPct
  let onProg := fun (phase done tot : UInt32) => do
    onKeepAlive
    if fb.fbBase != 0 && tot > 0 then
      let basePct : UInt32 := if phase == 0 then 15 else 65
      let spanPct : UInt32 := if phase == 0 then 50 else 30
      let pct := basePct + (done * spanPct) / tot
      let prev ← lastPctRef.get
      if pct >= prev + 5 || done == tot then
        lastPctRef.set pct
        let msg := if phase == 0 then "FLASHING BOOT_B..." else "VERIFYING NAND SHA-256..."
        Oled.drawTrustedProgressBar fb "SILO OTA -> BOOT_B" msg pct
  let wrRes ← Ufs.writeBootBImageGuarded false arena stage256kPa srcPa imgBytes expSha256 onProg
  if !Ufs.guardedWriteOk wrRes then
    let e := "ERR OTA ufs_write=" ++ Console.hex64Str wrRes ++ "\n"
    Console.println scratchBase ("OTA FLASH FAILED: " ++ e)
    if fb.fbBase != 0 then
      Oled.drawTrustedProgressBar fb "SILO OTA ERROR" ("UFS ERR " ++ Console.hex64Str wrRes) 0
    return (false, e)
  let flashedLba := wrRes &&& 0x7FFFFFFFFFFFFFFF
  -- Arm Tensor `devinfo` Slot B with `successful=0, retry=2` so ABL auto-fails over to Stock Android Slot A on crash
  match ← readDevInfoFirstBlockFast arena with
  | some (lun, firstLba, blk) =>
    let preHash := Hal.fnv1a64Bytes blk miscBlockSize
    match prepareDevInfoArmSlotBOta blk with
    | .error e =>
      return (false, "ERR OTA devinfo_arm=" ++ e ++ "\n")
    | .ok updated =>
      let dWr ← Ufs.writeDevInfoBlockGuarded false arena lun updated preHash
      if !Ufs.guardedWriteOk dWr then
        return (false, "ERR OTA devinfo_wr=" ++ Console.hex64Str dWr ++ "\n")
      let luWr ← Ufs.queryWriteBootLunEnGuarded false arena 2
      if !Ufs.guardedWriteOk luWr then
        return (false, "ERR OTA boot_lun=" ++ Console.hex64Str luWr ++ "\n")
      if fb.fbBase != 0 then
        drawFailoverBanner fb "SILO OTA COMPLETE" "REBOOTING TO NEW SLOT B..."
      let msg := "OK OTA_BOOT_B lba=" ++ Nat.repr flashedLba.toNat ++
        " bytes=" ++ Nat.repr imgBytes.toNat ++
        " sha256=" ++ sha256ShortHex ramDigest ++
        " devinfo=L" ++ Nat.repr lun.toNat ++ ":" ++ Nat.repr firstLba.toNat ++
        " armed=retry2 rebooting\n"
      Console.println scratchBase msg
      return (true, msg)
  | none =>
    return (false, "ERR OTA no_devinfo\n")

def rebootAfterOta (isQemuVirt : Bool) (fb : @& Hal.FbSurface) : BaseIO Unit := do
  if isQemuVirt then return ()
  if fb.fbBase != 0 then
    drawFailoverBanner fb "SILO OTA COMPLETE" "REBOOTING TO NEW SLOT B..."
  Hal.delayMs 150
  Power.psciSystemReset false

/-! ## QEMU & Pure-Lean Unit Tests -/

private def mkTestMiscBlock (activeCh : UInt8) (slotA slotB : SlotMeta) : ByteArray := Id.run do
  let mut blk := ByteArray.emptyWithCapacity miscBlockSize
  for i in [:miscBlockSize] do
    -- Deterministic non-zero sentinel pattern outside `[0x800..0x820)` to prove 4,064-byte preservation
    let pat : UInt8 := if i >= bcbOffset && i < bcbOffset + bcbSize then 0 else ((i * 131 + 17) &&& 0xFF).toUInt8
    blk := blk.push pat
  blk := blk.set! (bcbOffset + 0) 0x5F -- '_'
  blk := blk.set! (bcbOffset + 1) activeCh
  blk := blk.set! (bcbOffset + 2) 0x00
  blk := blk.set! (bcbOffset + 3) 0x00
  blk := setU32Le blk (bcbOffset + 4) bcbMagic
  blk := blk.set! (bcbOffset + 8) bcbVersion
  blk := blk.set! (bcbOffset + 9) ((bcbExpectedSlots &&& (0x07 : UInt8)) ||| ((3 : UInt8) <<< (3 : UInt8))) -- nb_slot=2, recovery_tries=3
  blk := blk.set! (bcbOffset + 10) 0x00
  blk := blk.set! (bcbOffset + 11) 0x00
  let (a0, a1) := encodeSlotMeta slotA
  let (b0, b1) := encodeSlotMeta slotB
  blk := blk.set! (bcbOffset + 12) a0
  blk := blk.set! (bcbOffset + 13) a1
  blk := blk.set! (bcbOffset + 14) b0
  blk := blk.set! (bcbOffset + 15) b1
  let crc := crc32Le blk bcbOffset bcbCrcDataLen
  blk := setU32Le blk (bcbOffset + 28) crc
  return blk

private def nonBcbBytesEqual (a b : @& ByteArray) : Bool := Id.run do
  if a.size != miscBlockSize || b.size != miscBlockSize then return false
  for i in [:miscBlockSize] do
    if i < bcbOffset || i >= bcbOffset + bcbSize then
      if a.get! i != b.get! i then return false
  return true

private def nonDevInfoAbBytesEqual (a b : @& ByteArray) : Bool := Id.run do
  if a.size != miscBlockSize || b.size != miscBlockSize then return false
  for i in [:miscBlockSize] do
    if i < devinfoAbOff || i >= devinfoAbOff + 8 then
      if a.get! i != b.get! i then return false
  return true

def selfTestBootSlot (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. IEEE 802.3 CRC-32 KAT ("123456789" -> 0xCBF43926)
  let katOk := crc32Le "123456789".toUTF8 0 9 == 0xCBF43926

  -- 2. Valid AOSP BCB parse on Slot B (unmarked)
  let sA0 : SlotMeta := { priority := 14, triesRemaining := 7, successfulBoot := true }
  let sB0 : SlotMeta := { priority := 15, triesRemaining := 6, successfulBoot := false }
  let blkB := mkTestMiscBlock 0x62 sA0 sB0
  let parseOk := match parseBcbFromBlock blkB with
    | some info =>
      info.valid && info.crcOk && info.magic == bcbMagic && info.version == 1 &&
      info.nbSlot == 2 && info.activeSlot == "b" &&
      info.slotA == sA0 && info.slotB == sB0
    | none => false

  -- 3. Bad-magic, bad-CRC, bad-version, bad-nb_slot fail-closed rejection
  let badMagicBlk := blkB.set! (bcbOffset + 4) ((blkB.get! (bcbOffset + 4)) ^^^ 1)
  let badCrcBlk   := blkB.set! (bcbOffset + 14) ((blkB.get! (bcbOffset + 14)) ^^^ 1)
  let badVerBlk   := Id.run do
    let b := blkB.set! (bcbOffset + 8) 2
    setU32Le b (bcbOffset + 28) (crc32Le b bcbOffset bcbCrcDataLen)
  let badNbBlk    := Id.run do
    let b := blkB.set! (bcbOffset + 9) 4
    setU32Le b (bcbOffset + 28) (crc32Le b bcbOffset bcbCrcDataLen)
  let rejectOk :=
    (prepareMarkSlotBSuccessful badMagicBlk).isNone &&
    (prepareMarkSlotBSuccessful badCrcBlk).isNone &&
    (prepareMarkSlotBSuccessful badVerBlk).isNone &&
    (prepareMarkSlotBSuccessful badNbBlk).isNone &&
    (match prepareFailoverToSlotA badMagicBlk with | .error _ => true | .ok _ => false) &&
    (match prepareFailoverToSlotA badCrcBlk   with | .error _ => true | .ok _ => false) &&
    (match prepareFailoverToSlotA badVerBlk   with | .error _ => true | .ok _ => false) &&
    (match prepareFailoverToSlotA badNbBlk    with | .error _ => true | .ok _ => false)

  -- 4. markSlotBSuccessful NO-OP on Slot A (RAM-boot safety!)
  let blkA := mkTestMiscBlock 0x61 { priority := 15, triesRemaining := 7, successfulBoot := true } sB0
  let noopOnAOk := match prepareMarkSlotBSuccessful blkA with
    | some (false, _) => true
    | _ => false

  -- 5. markSlotBSuccessful mutates Slot B once, preserves all 4,064 non-BCB bytes, then becomes idempotent NO-OP
  let markBOk := match prepareMarkSlotBSuccessful blkB with
    | some (true, blkBMarked) =>
      let preserved := nonBcbBytesEqual blkB blkBMarked
      let parsedOk := match parseBcbFromBlock blkBMarked with
        | some i => i.valid && i.crcOk && i.activeSlot == "b" && i.slotB.successfulBoot && i.slotB.priority == 15 && i.slotB.triesRemaining == 6 && i.slotA == sA0
        | none => false
      let secondNoop := match prepareMarkSlotBSuccessful blkBMarked with
        | some (false, _) => true
        | _ => false
      preserved && parsedOk && secondNoop
    | _ => false

  -- 6. failoverToSlotA rejects unbootable Slot A, and performs valid roundtrip + 4,064-byte preservation on bootable Slot A
  let unbootBlk := mkTestMiscBlock 0x62 { priority := 0, triesRemaining := 0, successfulBoot := false } sB0
  let rejectUnbootA := match prepareFailoverToSlotA unbootBlk with
    | .error "slotA_unbootable" => true
    | _ => false
  let failoverOk := match prepareFailoverToSlotA blkB with
    | .ok blkFo =>
      let preserved := nonBcbBytesEqual blkB blkFo
      let parsedOk := match parseBcbFromBlock blkFo with
        | some i =>
          i.valid && i.crcOk && i.activeSlot == "a" &&
          i.slotA.priority == 15 && i.slotA.triesRemaining == 7 && i.slotA.successfulBoot && !i.slotA.verityCorrupted &&
          i.slotB.priority == 14 && i.slotB.triesRemaining == sB0.triesRemaining && i.slotB.successfulBoot == sB0.successfulBoot
        | none => false
      preserved && parsedOk
    | .error _ => false

  -- 7. Guard check: Ufs.isSafeMiscBcbWriteTarget only allows misc block 0 on LUN 0
  let guardOk :=
    Ufs.isSafeMiscBcbWriteTarget "misc" 0 128 128 511 &&
    !Ufs.isSafeMiscBcbWriteTarget "misc" 0 129 128 511 &&
    !Ufs.isSafeMiscBcbWriteTarget "boot_a" 0 128 128 511 &&
    !Ufs.isAllowedNvPartitionName "misc"

  -- 8. Google Tensor `devinfo_t` read-only parse + fail-closed Slot B mark + Slot A failover + 4,088-byte preservation
  let mkDevBlk := fun (sA sB : DevInfoSlot) => Id.run do
    let mut b := ByteArray.emptyWithCapacity miscBlockSize
    for i in [:miscBlockSize] do
      b := b.push (if i < 8 || (i >= devinfoAbOff && i < devinfoAbOff + 8) then 0 else ((i * 73 + 5) &&& 0xFF).toUInt8)
    b := setU32Le b 0 devinfoMagic
    b := b.set! 4 3;  b := b.set! 5 0 -- ver_major = 3
    b := b.set! 6 19; b := b.set! 7 0 -- ver_minor = 19 (live Pixel 9/10a Tensor G4!)
    let (a0, a1, a2, a3) := encodeDevInfoSlot sA
    let (b0, b1, b2, b3) := encodeDevInfoSlot sB
    b := b.set! (devinfoAbOff + 0) a0; b := b.set! (devinfoAbOff + 1) a1
    b := b.set! (devinfoAbOff + 2) a2; b := b.set! (devinfoAbOff + 3) a3
    b := b.set! (devinfoAbOff + 4) b0; b := b.set! (devinfoAbOff + 5) b1
    b := b.set! (devinfoAbOff + 6) b2; b := b.set! (devinfoAbOff + 7) b3
    return b
  let devBlkA := mkDevBlk
    { retryCount := 2, unbootable := false, successful := true, active := true, fastbootOk := true }
    { retryCount := 2, unbootable := true,  successful := true, active := false, fastbootOk := false }
  let devParseOk := match parseDevInfoFromBlock devBlkA 0 with
    | some d =>
      d.valid && d.magic == devinfoMagic && d.verMajor == 3 && d.verMinor == 19 &&
      d.activeSlot == "a" &&
      d.slotA.retryCount == 2 && !d.slotA.unbootable && d.slotA.successful && d.slotA.active && d.slotA.fastbootOk &&
      d.slotB.retryCount == 2 && d.slotB.unbootable && d.slotB.successful && !d.slotB.active && !d.slotB.fastbootOk
    | none => false
  let devBadMagic := devBlkA.set! 0 0x45
  let devOldVer   := devBlkA.set! 6 2 -- ver 3.2 < 3.3
  let devDualAct  := devBlkA.set! (devinfoAbOff + 5) ((devBlkA.get! (devinfoAbOff + 5)) ||| (0x04 : UInt8))
  let devRejectOk :=
    (match parseDevInfoFromBlock devBadMagic 0 with | some d => !d.valid | none => false) &&
    (match parseDevInfoFromBlock devOldVer   0 with | some d => !d.valid | none => false) &&
    (match parseDevInfoFromBlock devDualAct  0 with | some d => !d.valid | none => false) &&
    (prepareDevInfoMarkSlotBSuccessful devBadMagic).isNone &&
    (prepareDevInfoMarkSlotBSuccessful devOldVer).isNone &&
    (prepareDevInfoMarkSlotBSuccessful devDualAct).isNone &&
    (match prepareDevInfoFailoverToSlotA devBadMagic with | .error _ => true | .ok _ => false) &&
    (match prepareDevInfoFailoverToSlotA devOldVer   with | .error _ => true | .ok _ => false) &&
    (match prepareDevInfoFailoverToSlotA devDualAct  with | .error _ => true | .ok _ => false)
  -- RAM-boot on Slot A -> strict NO-OP!
  let devNoopOnAOk := match prepareDevInfoMarkSlotBSuccessful devBlkA with
    | some (false, _) => true
    | _ => false
  -- Active Slot B (unmarked) -> marks slotB.successful=true, preserves ALL 4,088 other bytes, 2nd call is NO-OP
  let devBlkB := mkDevBlk
    { retryCount := 2, unbootable := false, successful := true,  active := false, fastbootOk := true }
    { retryCount := 6, unbootable := false, successful := false, active := true,  fastbootOk := true }
  let devMarkBOk := match prepareDevInfoMarkSlotBSuccessful devBlkB with
    | some (true, blkBMarked) =>
      let preserved := nonDevInfoAbBytesEqual devBlkB blkBMarked
      let pOk := match parseDevInfoFromBlock blkBMarked 0 with
        | some d => d.valid && d.activeSlot == "b" && d.slotB.successful && d.slotB.retryCount == 6 && d.slotA.successful && !d.slotA.active
        | none => false
      let secondNoop := match prepareDevInfoMarkSlotBSuccessful blkBMarked with
        | some (false, _) => true
        | _ => false
      preserved && pOk && secondNoop
    | _ => false
  -- Failover Slot B -> Slot A: rejects unbootable Slot A, succeeds on bootable Slot A + preserves ALL 4,088 other bytes
  let devUnbootA := mkDevBlk
    { retryCount := 0, unbootable := true,  successful := false, active := false, fastbootOk := false }
    { retryCount := 6, unbootable := false, successful := true,  active := true,  fastbootOk := true }
  let devRejectUnbootA := match prepareDevInfoFailoverToSlotA devUnbootA with
    | .error "slotA_unbootable" => true
    | _ => false
  let devFailoverOk := match prepareDevInfoFailoverToSlotA devBlkB with
    | .ok blkFo =>
      let preserved := nonDevInfoAbBytesEqual devBlkB blkFo
      let pOk := match parseDevInfoFromBlock blkFo 0 with
        | some d =>
          d.valid && d.activeSlot == "a" &&
          d.slotA.active && !d.slotA.unbootable && d.slotA.successful && d.slotA.retryCount == 2 && d.slotA.fastbootOk &&
          !d.slotB.active && d.slotB.retryCount == 6 && !d.slotB.successful
        | none => false
      preserved && pOk
    | .error _ => false
  let devGuardOk :=
    Ufs.isSafeDevInfoWriteTarget "devinfo" 3 6 6 7 6 &&
    !Ufs.isSafeDevInfoWriteTarget "devinfo" 3 7 6 7 6 &&
    !Ufs.isSafeDevInfoWriteTarget "pinfo" 3 6 6 7 6 &&
    !Ufs.isAllowedNvPartitionName "devinfo" &&
    Ufs.isValidBootLunEnValue 1 && Ufs.isValidBootLunEnValue 2 && !Ufs.isValidBootLunEnValue 0

  -- 9. OTA `boot_b` safety guard + `boot.img` v4 validator + Tensor `devinfo` OTA Slot B arming + SHA-256 KAT
  let otaGuardOk :=
    Ufs.isSafeBootBWriteSpan "boot_b" 0 285878 6001 285878 302261 &&
    !Ufs.isSafeBootBWriteSpan "boot_a" 0 153478 6001 153478 169861 &&
    !Ufs.isSafeBootBWriteSpan "boot_b" 1 285878 6001 285878 302261 &&
    !Ufs.isSafeBootBWriteSpan "boot_b" 0 285878 16385 285878 302261 &&
    validateBootImgHeaderPure androidBootMagic 24399400 173307 4 arm64ImageMagic 24580096 &&
    !validateBootImgHeaderPure 0 24399400 173307 4 arm64ImageMagic 24580096 &&
    !validateBootImgHeaderPure androidBootMagic 24399400 173307 4 0 24580096
  let devBlkBSuc := mkDevBlk
    { retryCount := 2, unbootable := false, successful := true, active := false, fastbootOk := true }
    { retryCount := 2, unbootable := false, successful := true, active := true,  fastbootOk := true }
  let devArmOtaOk := match prepareDevInfoArmSlotBOta devBlkBSuc with
    | .ok blkArm =>
      let preserved := nonDevInfoAbBytesEqual devBlkBSuc blkArm
      let pOk := match parseDevInfoFromBlock blkArm 0 with
        | some d =>
          d.valid && d.activeSlot == "b" &&
          d.slotB.active && !d.slotB.successful && !d.slotB.unbootable && d.slotB.retryCount == 2 &&
          !d.slotA.active && !d.slotA.unbootable && d.slotA.successful && d.slotA.retryCount == 2
        | none => false
      preserved && pOk
    | .error _ => false
  let devArmRejectUnbootA := match prepareDevInfoArmSlotBOta devUnbootA with
    | .error "slotA_unbootable" => true
    | _ => false
  -- Before `boot_b` is overwritten slot B loses the mark of a good boot, and nothing else changes; without a good
  -- slot A there is no update
  let devUnmarkOk := match prepareDevInfoUnmarkSlotB devBlkBSuc with
    | .ok (true, blk) =>
      let changed := match parseDevInfoFromBlock blk 0 with
        | some d =>
          d.valid && d.activeSlot == "b" && !d.slotB.successful && !d.slotB.unbootable && d.slotB.retryCount == 2 &&
          d.slotA.successful && !d.slotA.unbootable && d.slotA.retryCount == 2
        | none => false
      let again := match prepareDevInfoUnmarkSlotB blk with | .ok (false, _) => true | _ => false
      changed && again && nonDevInfoAbBytesEqual devBlkBSuc blk
    | _ => false
  let devNewA := mkDevBlk
    { retryCount := 7, unbootable := false, successful := false, active := false, fastbootOk := true }
    { retryCount := 2, unbootable := false, successful := true,  active := true,  fastbootOk := true }
  let devUnmarkRejectOk := [devUnbootA, devNewA, devBadMagic, devDualAct].all fun blk =>
    match prepareDevInfoUnmarkSlotB blk with | .error _ => true | .ok _ => false
  -- FIPS 180-4 SHA-256 KAT #1 ("abc") + KAT #2 (56-byte 2-block split update) + zero-alloc heap-delta check
  let shaWork := scratchBase + 0x6000
  let shaSrc  := scratchBase + 0x6400
  Hal.wr8 (shaSrc + 0) 0x61; Hal.wr8 (shaSrc + 1) 0x62; Hal.wr8 (shaSrc + 2) 0x63
  let dAbc ← Ufs.sha256PhysMem shaWork shaSrc 3
  let expAbc : ByteArray := ByteArray.mk #[
    0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
    0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
    0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
    0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
  ]
  let msg56 := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
  Hal.writeBytes shaSrc msg56 0 56
  Ufs.sha256PhysInit shaWork
  Ufs.sha256PhysUpdate shaWork shaSrc 29
  Ufs.sha256PhysUpdate shaWork (shaSrc + 29) 27
  let d56 ← Ufs.sha256PhysFinal shaWork
  let exp56 : ByteArray := ByteArray.mk #[
    0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
    0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
    0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
    0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1
  ]
  -- Zero-alloc verification across 64 blocks (4 KiB = 4,096 SHA-256 rounds): heapLive delta MUST be 0!
  Hal.memzero shaSrc 4096
  Ufs.sha256PhysInit shaWork
  let heap0 ← Hal.heapLive
  Ufs.sha256PhysUpdate shaWork shaSrc 4096
  let heap1 ← Hal.heapLive
  let _ ← Ufs.sha256PhysFinal shaWork
  let shaKatOk := Ufs.ctEq32 dAbc expAbc && Ufs.ctEq32 d56 exp56 && (heap1 == heap0)

  let ok := katOk && parseOk && rejectOk && noopOnAOk && markBOk && rejectUnbootA && failoverOk && guardOk &&
            devParseOk && devRejectOk && devNoopOnAOk && devMarkBOk && devRejectUnbootA && devFailoverOk && devGuardOk &&
            otaGuardOk && devArmOtaOk && devArmRejectUnbootA && devUnmarkOk && devUnmarkRejectOk && shaKatOk
  Console.puts scratchBase "QEMU BootSlot   : "
  if ok then
    Console.println scratchBase "PASS (AOSP BCB + Tensor DevInfo + OTA boot_b + SHA256 + SlotA-Failover)"
  else
    Console.println scratchBase "FAIL"
  return ok

end BootSlot

end SiloEl2
