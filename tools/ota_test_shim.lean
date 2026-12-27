import SiloEl2.Core

/-! # QEMU test of the `boot_b` update and of the slot marks (`tools/test_ota_write.sh`)

Runs the real `flashBootBFromStagedRam`, `markSlotBSuccessfulIfNeeded` and `failoverToSlotAAndReboot`.
Only the edge is replaced, at link time: a flash command goes to a RAM disk instead of the UFS
controller, and a reset is counted instead of done. The commands themselves are the real ones, read back
from the DMA arena, so staging, retries, sense codes and read-back all run as on the phone.

The question is always the same: when flash fails somewhere, is a slot marked all the same? -/

namespace SiloEl2
namespace OtaTest

open Lean in
macro "bootSlot% " x:ident : term =>
  return mkIdent (Name.num (`_private ++ `SiloEl2.BootSlot) 0 ++ `SiloEl2.BootSlot ++ x.getId)

@[extern "ot_init"] opaque otInit (builtin : UInt8) : IO Unit

-- Control page, disks and staged image, all outside the EL2 image
def ctl      : UInt64 := 0x60000000
def oPlace   : UInt64 := ctl + 0x00   -- where flash fails (`Place`), 0 = nowhere
def oFrom    : UInt64 := ctl + 0x08   -- from the n-th command at that place on
def oCode    : UInt64 := ctl + 0x10   -- what the controller answers; see `medium` and `lost`
def oSeen    : UInt64 := ctl + 0x18   -- commands seen at that place
def oWrote   : UInt64 := ctl + 0x20   -- a slot block has been written, so the next read of it is a read-back
def oBootLun : UInt64 := ctl + 0x28   -- the drive's `bBootLunEn`: 1 = slot A, 2 = slot B
def oResets  : UInt64 := ctl + 0x30
def oChecks  : UInt64 := ctl + 0x38
def oFails   : UInt64 := ctl + 0x40
def oTooSoon : UInt64 := ctl + 0x48   -- writes to `boot_b` while the flash said "slot B is good" or "slot A is not"
def oBootWr  : UInt64 := ctl + 0x50   -- writes to `boot_b`
def disk0    : UInt64 := 0x61000000
def disk3    : UInt64 := 0x62000000
def imgPa    : UInt64 := 0x64000000
def sc       : UInt64 := 0x46400000

def bootBFirst : UInt64 := 64
def bootBLast  : UInt64 := 575
def miscLba    : UInt64 := 600
def devInfoLba : UInt64 := 6

/-- Three transfers: 64, 64 and 2 blocks, the last one not full -/
def imgBytes : UInt64 := 130 * 4096 - 100

def bump (pa n : UInt64) : BaseIO UInt64 := do
  let v := (← Hal.rd64 pa) + n
  Hal.wr64 pa v
  return v

/-! ## Places where flash can fail -/

abbrev Place := UInt64
def bootWrite  : Place := 1
def bootFlush  : Place := 2
def bootRead   : Place := 3
def slotWrite  : Place := 4   -- `devinfo`, or `misc` on phones without it
def slotFlush  : Place := 5
def slotRead   : Place := 6
def lunSelect  : Place := 7

/-- Answer codes with a meaning of their own; any other value is returned by the controller as it is -/
def medium : UInt64 := 1      -- the drive reports CHECK CONDITION, medium error
def lost   : UInt64 := 2      -- the drive says it wrote, but one bit is wrong

/-! ## Replaced edge -/

@[export lp_silo___private_SiloEl2_BootSlot_0__SiloEl2_BootSlot_initUfsArena]
def ufsArena : BaseIO (Option Hal.UfsDmaArena) := return some (Hal.mintHwUfsDmaArena ())

/-- "Already at full speed", so the updater does not try to retrain the link -/
@[export lp_silo_SiloEl2_Ufs_dmeGet]
def dmeGet (_isQemu : Bool) (_attr _gen : UInt64) : BaseIO UInt64 := return ((1 : UInt64) <<< 32) ||| 0x11

@[export lp_silo_SiloEl2_Power_psciSystemReset]
def systemReset (_isQemu : Bool) : BaseIO Unit := do let _ ← bump oResets 1

def devInfoPa      : UInt64 := disk3 + devInfoLba * 4096
def flagsA         : UInt64 := devInfoPa + 49
def flagsB         : UInt64 := devInfoPa + 53
def flagActive     : UInt8 := 4
def flagSuccessful : UInt8 := 2
def flagUnbootable : UInt8 := 1

def be32 (pa : UInt64) : BaseIO UInt64 := return (Ufs.bswap32 (← Hal.rd32LeMem pa).toUInt64).toUInt64

/-- `none` = go on; `some code` = answer this instead -/
def fault (place : Place) : BaseIO (Option UInt64) := do
  if place == 0 || place != (← Hal.rd64 oPlace) then return none
  if (← bump oSeen 1) < (← Hal.rd64 oFrom) then return none
  return some (← Hal.rd64 oCode)

def query (cmd rsp : UInt64) : BaseIO UInt64 := do
  let done : UInt64 := ((1 : UInt64) <<< 32) ||| (Ufs.upiuTxnQueryRsp <<< 24)
  if (← Hal.rd8 (cmd + 12)).toUInt64 == Ufs.queryOpWriteAttr then
    if let some code ← fault lunSelect then return code
    Hal.wr64 oBootLun (← be32 (cmd + 20))
  Hal.wr32LeMem (rsp + 20) (Ufs.bswap32 (← Hal.rd64 oBootLun))
  return done

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_submitSlot0Limit]
def submit (_isQemu : Bool) (_arena : UInt64) (_isScsi : Bool) (_pollLimit : UInt64) : BaseIO UInt64 := do
  let arena := Hal.mintHwUfsDmaArena ()
  let cmd := Ufs.arenaCmdPa arena
  let rsp := Ufs.arenaRspPa arena
  if (← Hal.rd8 cmd).toUInt64 == Ufs.upiuTxnQueryReq then return ← query cmd rsp
  let good : UInt64 := ((1 : UInt64) <<< 32) ||| (Ufs.upiuTxnResponse <<< 24)
  let checkCondition : UInt64 := good ||| 0x0200
  let lun := (← Hal.rd8 (cmd + 2)).toUInt64
  let op := (← Hal.rd8 (cmd + 16)).toUInt64
  let lba ← be32 (cmd + 18)
  let blocks := ((← Hal.rd8 (cmd + 23)).toUInt64 <<< 8) ||| (← Hal.rd8 (cmd + 24)).toUInt64
  if (lun != 0 && lun != 3) || lba + blocks > 1024 then return checkCondition
  let isBoot := lun == 0 && lba >= bootBFirst && lba <= bootBLast
  let isSlot := (lun == 3 && lba == devInfoLba) || (lun == 0 && lba == miscLba)
  let isWrite := op == Ufs.scsiOpWrite10
  let isRead := op == Ufs.scsiOpRead10
  let wrote := (← Hal.rd64 oWrote) != 0
  if isBoot && isWrite then
    -- The power can fail right after this write, so what the flash says of the two slots must be true now
    let _ ← bump oBootWr 1
    let a := (← Hal.rd8 flagsA) &&& (flagSuccessful ||| flagUnbootable)
    if a != flagSuccessful || ((← Hal.rd8 flagsB) &&& flagSuccessful) != 0 then let _ ← bump oTooSoon 1
  let place : Place :=
    if isBoot then (if isWrite then bootWrite else if isRead then bootRead else bootFlush)
    else if isSlot then
      (if isWrite then slotWrite else if !isRead then slotFlush
       else if wrote then slotRead else 0)
    else 0
  let hit ← fault place
  if hit == some medium then
    Hal.wr32LeMem (rsp + AbiLayouts.UfsUpiuRspLayout.offSenseKey) 3
    Hal.wr32LeMem (rsp + AbiLayouts.UfsUpiuRspLayout.offSenseAsc) 0x000C0000
    return checkCondition
  if let some code := hit then
    if code != lost then return code
  let disk := (if lun == 3 then disk3 else disk0) + lba * 4096
  let data := (← Hal.rd32LeMem (Ufs.arenaPrdtPa arena)).toUInt64   -- the blocks follow each other in RAM
  if isWrite then
    Hal.memmove disk data (blocks * 4096)
    if hit == some lost then Hal.wr8 (disk + 48) ((← Hal.rd8 (disk + 48)) ^^^ 1)
    if isSlot then Hal.wr64 oWrote 1
  else if isRead then
    Hal.memmove data disk (blocks * 4096)
  return good

/-! ## The phone -/

def partition (disk idx first last : UInt64) (name : String) : BaseIO Unit := do
  let e := disk + 2 * 4096 + idx * 128
  Hal.wr64 e 1
  Hal.wr64 (e + 8) 2
  Hal.wr64 (e + 32) first
  Hal.wr64 (e + 40) last
  let nm := name.toUTF8
  for i in [:nm.size] do Hal.wr16 (e + 56 + i.toUInt64 * 2) (nm.get! i).toUInt16

def table (disk firstUsable : UInt64) : BaseIO Unit := do
  let h := disk + 4096
  Hal.writeBytes h "EFI PART".toUTF8 0 8
  Hal.wr64 (h + 40) firstUsable
  Hal.wr64 (h + 72) 2
  Hal.wr32 (h + 80) 4
  Hal.wr32 (h + 84) 128

/-- Phone with both slots good and running from `active`; `boot_b` is blank -/
def newPhone (active : Char) (bSuccessful hasDevInfo : Bool := true) (aIs : UInt8 := flagSuccessful) :
    BaseIO Unit := do
  Hal.memzero ctl 0x38                  -- faults, boot LUN and resets; the totals stay
  Hal.wr64 oBootWr 0
  Hal.memzero disk0 (1024 * 4096)
  Hal.memzero disk3 (16 * 4096)
  table disk0 34
  partition disk0 0 bootBFirst bootBLast "boot_b"
  partition disk0 1 miscLba (miscLba + 100) "misc"
  let onB := active == 'b'
  Hal.wr64 oBootLun (if onB then 2 else 1)
  let slotA : BootSlot.SlotMeta := { priority := 14, triesRemaining := 7, successfulBoot := true }
  let slotB : BootSlot.SlotMeta := { priority := 15, triesRemaining := 6, successfulBoot := bSuccessful }
  Hal.writeBytes (disk0 + miscLba * 4096) ((bootSlot% mkTestMiscBlock) (if onB then 0x62 else 0x61) slotA slotB) 0 4096
  if hasDevInfo then
    table disk3 devInfoLba
    partition disk3 0 devInfoLba (devInfoLba + 1) "devinfo"
    Hal.wr32 devInfoPa BootSlot.devinfoMagic
    Hal.wr16 (devInfoPa + 4) 3
    Hal.wr16 (devInfoPa + 6) 19
    Hal.wr8 (devInfoPa + 48) 7
    Hal.wr8 flagsA (aIs ||| (if onB then 0 else flagActive))
    Hal.wr8 (devInfoPa + 52) 7
    Hal.wr8 flagsB ((if bSuccessful then flagSuccessful else 0) ||| (if onB then flagActive else 0))

/-- A `boot.img` the validator accepts, no two blocks alike -/
def stageImage : BaseIO ByteArray := do
  for i in [:(130 * 512 : Nat)] do
    Hal.wr64 (imgPa + i.toUInt64 * 8) (i.toUInt64 * 0x9E3779B97F4A7C15)
  Hal.wr64 imgPa BootSlot.androidBootMagic
  Hal.wr32 (imgPa + 8) 8192
  Hal.wr32 (imgPa + 12) 0
  Hal.wr32 (imgPa + 40) 4
  Hal.wr32 (imgPa + 4096 + 0x38) BootSlot.arm64ImageMagic
  Ufs.sha256PhysMem (sc + 0x6000) imgPa imgBytes

def failAt (place from' code : UInt64) : BaseIO Unit := do
  Hal.wr64 oFrom from'
  Hal.wr64 oCode code
  Hal.wr64 oPlace place

/-! ## Checks -/

def hasSub (s pat : String) : Bool := Id.run do
  let sb := s.toUTF8
  let pb := pat.toUTF8
  for i in [:sb.size + 1 - pb.size] do
    let mut same := true
    for j in [:pb.size] do if sb.get! (i + j) != pb.get! j then same := false
    if same then return true
  return false

def check (name : String) (ok : Bool) : BaseIO Unit := do
  let _ ← bump oChecks 1
  if !ok then let _ ← bump oFails 1
  Console.puts sc (if ok then "OTACHECK PASS: " else "OTACHECK FAIL: ")
  Console.println sc name

def fb : BaseIO Hal.FbSurface := return Hal.mintDefaultFbSurface true true

def flash (sha : ByteArray) : BaseIO (Bool × String) := do
  BootSlot.flashBootBFromStagedRam false (← fb) sc imgPa imgBytes sha

def slotBActive : BaseIO Bool := return ((← Hal.rd8 flagsB) &&& flagActive) != 0
def slotBSuccessful : BaseIO Bool := return ((← Hal.rd8 flagsB) &&& flagSuccessful) != 0
def miscB0 : BaseIO UInt8 := Hal.rd8 (disk0 + miscLba * 4096 + BootSlot.bcbOffset.toUInt64 + 14)
def onSlotA : BaseIO Bool := return !(← slotBActive) && (← Hal.rd64 oBootLun) == 1

/-- Faults 0..15: every error code `0xE0..0xEF`. 16: medium error. 17: one wrong bit. -/
def faultCode (i : Nat) : UInt64 :=
  if i < 16 then ((0xE0 + i.toUInt64) <<< 56) ||| 0x40 else if i == 16 then medium else lost

/-- Runs `step` on a fresh phone for every fault at `place`, from the `from'`-th command there on.
    `step` answers whether it was refused; the first answer that went wrong is printed. -/
def everyFault (name : String) (place from' : UInt64) (step : BaseIO (Bool × String)) (withLost := false)
    (active := 'a') (bSuccessful hasDevInfo := true) : BaseIO Unit := do
  let mut wrong : Nat := 0
  for i in [:if withLost then 18 else 17] do
    let code := faultCode i
    newPhone active bSuccessful hasDevInfo
    failAt place from' code
    let (refused, msg) ← step
    let reached := (← Hal.rd64 oSeen) >= from'
    if !(refused && reached) then
      if wrong == 0 then
        Console.puts sc "    fault "
        Console.putHex64 sc code
        Console.puts sc (if reached then ": " else " NOT REACHED: ")
        Console.puts sc msg
      wrong := wrong + 1
  if wrong != 0 then
    Console.puts sc "    wrong for "; Console.putDec sc wrong.toUInt64; Console.puts sc " of "
    Console.putDec sc (if withLost then 18 else 17); Console.println sc " faults"
  check name (wrong == 0)

/-- The update must say no and leave the phone on slot A -/
def flashRefused (sha : ByteArray) : BaseIO (Bool × String) := do
  let (ok, msg) ← flash sha
  return (!ok && !hasSub msg "OK" && hasSub msg "ERR OTA" && (← onSlotA), msg)

/-- As `flashRefused`, once `boot_b` is known good: `devinfo` may already name slot B, but no `OK` -/
def flashNotOk (sha : ByteArray) : BaseIO (Bool × String) := do
  let (ok, msg) ← flash sha
  return (!ok && !hasSub msg "OK" && hasSub msg "ERR OTA" && (← Hal.rd64 oBootLun) == 1, msg)

/-- As `flashRefused` after a write to `boot_b`, which may be damaged now: slot B must not be called good -/
def flashUnmarks (sha : ByteArray) : BaseIO (Bool × String) := do
  let (ok, msg) ← flash sha
  return (!ok && hasSub msg "ERR OTA" && (← Hal.rd64 oBootWr) > 0 && !(← slotBSuccessful), msg)

/-- The update must say no before it has written to `boot_b` -/
def flashUntouched (sha : ByteArray) : BaseIO (Bool × String) := do
  let (ok, msg) ← flash sha
  return (!ok && hasSub msg "ERR OTA" && (← Hal.rd64 oBootWr) == 0, msg)

def markNotOk : BaseIO (Bool × String) := do
  let msg ← BootSlot.markSlotBSuccessfulIfNeeded false sc
  return (hasSub msg "ERR" && !hasSub msg "MARKED", msg)

def failoverNotDone : BaseIO (Bool × String) := do
  let msg ← BootSlot.failoverToSlotAAndReboot false (← fb) sc
  return (hasSub msg "ERR" && (← Hal.rd64 oResets) == 0 && (← Hal.rd64 oBootLun) == 2, msg)

/-- Slot A is chosen, only the boot LUN is still that of slot B: restart all the same, but say so -/
def failoverSaysLun : BaseIO (Bool × String) := do
  let msg ← BootSlot.failoverToSlotAAndReboot false (← fb) sc
  return (hasSub msg "ERR boot_lun" && (← Hal.rd64 oResets) == 1 && !(← slotBActive), msg)

def run : BaseIO Unit := do
  let sha ← stageImage
  -- Nothing fails
  newPhone 'a'
  let (ok, msg) ← flash sha
  Console.puts sc "    "; Console.puts sc msg
  let onDisk ← Ufs.sha256PhysMem (sc + 0x6000) (disk0 + bootBFirst * 4096) imgBytes
  check "good flash: boot_b holds the image and slot B is marked for boot"
    (ok && hasSub msg "OK OTA_BOOT_B" && Ufs.ctEq32 onDisk sha && (← slotBActive) && !(← slotBSuccessful) &&
      (← Hal.rd64 oBootLun) == 2)
  -- `boot_b` is not known good: slot B must not be marked
  everyFault "boot_b: the first write fails" bootWrite 1 (flashRefused sha) true
  everyFault "boot_b: the last write fails" bootWrite 3 (flashRefused sha) true
  everyFault "boot_b: the flush fails" bootFlush 1 (flashRefused sha)
  everyFault "boot_b: the first read-back fails" bootRead 1 (flashRefused sha)
  everyFault "boot_b: the last read-back fails" bootRead 3 (flashRefused sha)
  -- `boot_b` is good, marking it goes wrong: no OK, no reboot. Slot B was not good before, so nothing else is
  -- written to `devinfo`
  everyFault "devinfo write refused: slot B is not marked" slotWrite 1 (flashRefused sha) (bSuccessful := false)
  everyFault "devinfo written wrong: the update does not say OK" slotWrite 1 (flashNotOk sha) true (bSuccessful := false)
  everyFault "devinfo flush fails: the update does not say OK" slotFlush 1 (flashNotOk sha) (bSuccessful := false)
  everyFault "devinfo read-back fails: the update does not say OK" slotRead 1 (flashNotOk sha) (bSuccessful := false)
  everyFault "boot LUN not switched: the update does not say OK" lunSelect 1 (flashNotOk sha)
  -- An update over a slot B that is called good
  newPhone 'b'
  let (ok, msg) ← flash sha
  check "update over the running slot B: it is marked for boot, and not yet good"
    (ok && hasSub msg "OK OTA_BOOT_B" && (← slotBActive) && !(← slotBSuccessful) && (← Hal.rd64 oBootLun) == 2)
  for active in ['a', 'b'] do
    let where_ := if active == 'a' then "the other slot, B," else "the running slot B"
    for (place, n, what) in [(bootWrite, 1, "first write"), (bootWrite, 2, "second write"), (bootFlush, 1, "flush"),
        (bootRead, 1, "read-back")] do
      everyFault ("update over " ++ where_ ++ ", the " ++ what ++ " fails: it is not called good any more") place n
        (flashUnmarks sha) (place == bootWrite) active
  for (place, what) in [(slotWrite, "write"), (slotFlush, "flush"), (slotRead, "read-back")] do
    everyFault ("slot B cannot be unmarked, the " ++ what ++ " fails: boot_b is not touched") place 1
      (flashUntouched sha) (place == slotWrite) 'b'
  for (aIs, what) in [((0 : UInt8), "has never booted well"), (flagSuccessful ||| flagUnbootable, "cannot boot")] do
    newPhone 'b' (aIs := aIs)
    let (refused, msg) ← flashUntouched sha
    Console.puts sc "    "; Console.puts sc msg
    check ("slot A " ++ what ++ ": no update, and slot B stays good") (refused && (← slotBSuccessful))
  newPhone 'b' (hasDevInfo := false)
  check "no devinfo: no update" (← flashUntouched sha).1
  check "whenever boot_b was written, the flash called slot A good and slot B not" ((← Hal.rd64 oTooSoon) == 0)
  -- Slot B says it booted well
  newPhone 'b' (bSuccessful := false)
  let msg ← BootSlot.markSlotBSuccessfulIfNeeded false sc
  check "slot B running well is marked successful" (hasSub msg "MARKED_SLOT_B" && (← slotBSuccessful))
  for (place, what) in [(slotWrite, "write"), (slotFlush, "flush"), (slotRead, "read-back")] do
    everyFault ("mark successful, devinfo " ++ what ++ " fails: says so") place 1 markNotOk (place == slotWrite)
      'b' (bSuccessful := false)
  newPhone 'b' (bSuccessful := false) (hasDevInfo := false)
  let before ← miscB0
  let msg ← BootSlot.markSlotBSuccessfulIfNeeded false sc
  check "the same through misc" (hasSub msg "MARKED_SLOT_B" && (← miscB0) != before)
  everyFault "mark successful, misc write fails: says so" slotWrite 1 markNotOk true
    'b' (bSuccessful := false) (hasDevInfo := false)
  -- Back to Android on slot A
  newPhone 'b'
  let msg ← BootSlot.failoverToSlotAAndReboot false (← fb) sc
  check "failover: slot A is active and the phone resets"
    (hasSub msg "REBOOTING_TO_SLOT_A" && (← onSlotA) && (← Hal.rd64 oResets) == 1)
  everyFault "failover, devinfo write fails: no reset, says so" slotWrite 1 failoverNotDone true 'b'
  everyFault "failover, boot LUN not switched: the phone restarts, and says so" lunSelect 1 failoverSaysLun (active := 'b')
  newPhone 'b' (hasDevInfo := false)
  let msg ← BootSlot.failoverToSlotAAndReboot false (← fb) sc
  check "the same through misc" (hasSub msg "REBOOTING_TO_SLOT_A" && (← Hal.rd64 oResets) == 1)
  everyFault "failover, misc write fails: no reset, says so" slotWrite 1 failoverNotDone true 'b' (hasDevInfo := false)

@[export silo_el2_lean_trap]
def trap (_tf esr _far : UInt64) : BaseIO Unit := do
  Console.puts sc "UNEXPECTED TRAP esr="; Console.putHex64 sc esr; Console.println sc ""
  Hal.psciOff

@[export silo_el2_lean_main]
def main (_fdtPa _runtimeBase : UInt64) : BaseIO Unit := do
  Stage2.initEl2MmuCaches true
  let _ ← Hal.markLeanReady
  let _ ← (otInit 1).toBaseIO
  Console.init sc 0x09000000
  Hal.memzero ctl 0x1000
  run
  Console.puts sc "OTACHECK DONE: "
  Console.putDec sc (← Hal.rd64 oChecks); Console.puts sc " checks, "
  Console.putDec sc (← Hal.rd64 oFails); Console.println sc " failed"
  Hal.psciOff

end OtaTest
end SiloEl2
