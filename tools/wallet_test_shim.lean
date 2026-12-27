import SiloEl2.Core

/-! # Flash for the wallet test (`tools/test_btc_wallet.sh`)

QEMU's machine has no UFS, and the simulated phone therefore saves nothing. This file gives it a disk in memory, at
`diskPa`, and is linked in front of the real objects. Everything above the block commands is the shipped code: finding
the partition, the PIN's key, sealing, the two snapshots and their order. The self-tests at start-up, which ask for
"QEMU" by name, get the same refusals as from the real functions. The test fills the disk, copies it out of
QEMU, and puts it into the next one: that is a restart. -/

namespace SiloEl2
namespace WalletTest

-- No start-up code runs for this file, so nothing here may need any: every constant is put in its place.
set_option compiler.extract_closed false

@[inline] def diskPa : UInt64 := 0x61000000
@[inline] def lastLba : UInt64 := 340
@[inline] def dataPa : UInt64 := Ufs.arenaDataPa (Hal.mintHwUfsDmaArena ())
@[inline] def ok : UInt64 := (1 : UInt64) <<< 32
@[inline] def refused : UInt64 := (0xEC : UInt64) <<< 56

/-- The simulated phone would switch the flash off here. -/
@[export lp_silo_SiloEl2_NvConfig_setQemuSim]
def keepFlash (_ : Bool) : BaseIO Unit := pure ()

@[export lp_silo___private_SiloEl2_NvConfig_0__SiloEl2_NvConfig_initUfsArena___redArg]
def arena : BaseIO (Option Hal.UfsDmaArena) := return some (Hal.mintHwUfsDmaArena ())

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_readBlockRetry]
def readBlock (isQemu : Bool) (_arena _lun lba _tries : UInt64) : BaseIO UInt64 := do
  if isQemu then return 0
  if lba > lastLba then return refused
  Hal.memmove dataPa (diskPa + lba * 4096) 4096
  return ok

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_writeBlockRetry]
def writeBlock (isQemu : Bool) (_arena lun lba _tries : UInt64) : BaseIO UInt64 := do
  if isQemu || lun != 0 || lba < 34 || lba > lastLba then return refused
  Hal.memmove (diskPa + lba * 4096) dataPa 4096
  return ok

@[export lp_silo___private_SiloEl2_Ufs_0__SiloEl2_Ufs_syncCache10Retry]
def syncCache (isQemu : Bool) (_arena _lun _lba _blocks _tries : UInt64) : BaseIO UInt64 :=
  return if isQemu then 0 else ok

end WalletTest
end SiloEl2
