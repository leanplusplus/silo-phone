import SiloX86.Hal

/-! # SiloX86.Pci — Pure-Lean 4 PCIe ECAM & Legacy Config Space Scanner

Discovers all Intel network controllers (`ixgbe` X553 10GbE/1GbE, `igc` I225-V/I226 2.5GbE,
and `igb` 82576/I210/I350 for QEMU verification) using ACPI MCFG ECAM when available,
falling back cleanly to legacy I/O ports `0xCF8`/`0xCFC`. -/

namespace SiloX86

namespace Pci

def intelVendorId : UInt16 := 0x8086

inductive NicFamily where
  | ixgbe
  | igc
  | igb
  deriving BEq, Repr, Inhabited

def NicFamily.label : NicFamily → String
  | .ixgbe => "ixgbe"
  | .igc   => "igc"
  | .igb   => "igb"

structure PciNic where
  bus      : UInt8
  dev      : UInt8
  func     : UInt8
  vendorId : UInt16
  deviceId : UInt16
  family   : NicFamily
  bar0Pa   : UInt64
  name     : String
  deriving Repr, Inhabited

/-- Pure ECAM address calculation (exported for self-testing). -/
@[inline] def ecamAddr (ecamBase : UInt64) (bus dev func : UInt8) (off : UInt16) : UInt64 :=
  ecamBase +
    (bus.toUInt64 <<< 20) +
    (dev.toUInt64 <<< 15) +
    (func.toUInt64 <<< 12) +
    (off.toUInt64 &&& 0xFFC)

@[inline] private def legacyCfgAddr (bus dev func : UInt8) (off : UInt16) : UInt32 :=
  (0x80000000 : UInt32) |||
    (bus.toUInt32 <<< 16) |||
    (dev.toUInt32 <<< 11) |||
    (func.toUInt32 <<< 8) |||
    (off.toUInt32 &&& 0xFC)

def cfgRd32 (bus dev func : UInt8) (off : UInt16) : BaseIO UInt32 := do
  let base ← Hal.ecamBase
  let endBus ← Hal.ecamEndBus
  if base != 0 && bus.toUInt64 <= endBus then
    Hal.rd32 (ecamAddr base bus dev func off)
  else
    Hal.out32 0xCF8 (legacyCfgAddr bus dev func off)
    Hal.in32 0xCFC

def cfgWr32 (bus dev func : UInt8) (off : UInt16) (val : UInt32) : BaseIO Unit := do
  let base ← Hal.ecamBase
  let endBus ← Hal.ecamEndBus
  if base != 0 && bus.toUInt64 <= endBus then
    Hal.wr32 (ecamAddr base bus dev func off) val
  else
    Hal.out32 0xCF8 (legacyCfgAddr bus dev func off)
    Hal.out32 0xCFC val

def cfgRd16 (bus dev func : UInt8) (off : UInt16) : BaseIO UInt16 := do
  let dw ← cfgRd32 bus dev func (off &&& 0xFFFC)
  let shift := ((off &&& 2).toUInt32) * 8
  return ((dw >>> shift) &&& 0xFFFF).toUInt16

def cfgRd8 (bus dev func : UInt8) (off : UInt16) : BaseIO UInt8 := do
  let dw ← cfgRd32 bus dev func (off &&& 0xFFFC)
  let shift := ((off &&& 3).toUInt32) * 8
  return ((dw >>> shift) &&& 0xFF).toUInt8

/-- Classifies Intel PCI NICs supported by `SiloX86.IntelNic`. -/
def classifyIntelNic (vendorId deviceId : UInt16) : Option (NicFamily × String) :=
  if vendorId != intelVendorId then none
  else match deviceId with
    -- Netgate 6100 / Atom C3000 Denverton X553 SoC NICs
    | 0x15C4 => some (.ixgbe, "X553-SFP+N")
    | 0x15CE => some (.ixgbe, "X553-SFP+")
    | 0x15C8 => some (.ixgbe, "X553-10GT")
    | 0x15E4 => some (.ixgbe, "X553-1G")
    | 0x15E5 => some (.ixgbe, "X553-1GL")
    -- Other Intel 10GbE X550/82599/X540 family NICs
    | 0x15C2 => some (.ixgbe, "IXGBE-10G")
    | 0x15C3 => some (.ixgbe, "IXGBE-10G")
    | 0x15D0 => some (.ixgbe, "IXGBE-10G")
    | 0x15D1 => some (.ixgbe, "IXGBE-10G")
    | 0x10FB => some (.ixgbe, "IXGBE-10G")
    | 0x1528 => some (.ixgbe, "IXGBE-10G")
    | 0x1563 => some (.ixgbe, "IXGBE-10G")
    -- Netgate 6100 Intel I225-V / I226 2.5GbE LAN NICs
    | 0x15F3 => some (.igc, "I225-V")
    | 0x15F2 => some (.igc, "I225-LM")
    | 0x125C => some (.igc, "I226")
    | 0x125B => some (.igc, "I226")
    | 0x0D9F => some (.igc, "I226")
    -- QEMU & Intel 1GbE `igb` family NICs
    | 0x10C9 => some (.igb, "82576-IGB")
    | 0x1521 => some (.igb, "IGB")
    | 0x1533 => some (.igb, "IGB")
    | _      => none

/-- Scans PCI buses `0..min 15 endBus` for supported Intel NICs and enables
    `MEM | BUS_MASTER | INTX_DIS` (`0x0406`) on each discovered port. -/
def scanIntelNics : BaseIO (Array PciNic) := do
  let base ← Hal.ecamBase
  let endBus ← Hal.ecamEndBus
  let maxBus : Nat := if base != 0 then min 15 endBus.toNat else 15
  let mut out : Array PciNic := #[]
  for b in [:maxBus + 1] do
    let bus := b.toUInt8
    for d in [:32] do
      let dev := d.toUInt8
      let vid0 ← cfgRd16 bus dev 0 0x00
      if vid0 == 0xFFFF || vid0 == 0 then continue
      let hdrType ← cfgRd8 bus dev 0 0x0E
      let maxFunc : Nat := if (hdrType &&& 0x80) != 0 then 8 else 1
      for f in [:maxFunc] do
        let func := f.toUInt8
        let vid ← if f == 0 then pure vid0 else cfgRd16 bus dev func 0x00
        if vid == 0xFFFF || vid == 0 then continue
        let did ← cfgRd16 bus dev func 0x02
        match classifyIntelNic vid did with
        | none => pure ()
        | some (fam, name) =>
          let bar0Lo ← cfgRd32 bus dev func 0x10
          let isMem64 := (bar0Lo &&& 0x06) == 0x04
          let bar0Hi ← if isMem64 then cfgRd32 bus dev func 0x14 else pure 0
          let bar0Pa : UInt64 := (bar0Hi.toUInt64 <<< 32) ||| (bar0Lo.toUInt64 &&& 0xFFFFFFF0)
          if bar0Pa != 0 then
            -- Enable Memory Space (bit 1), Bus Master (bit 2), and disable INTx (bit 10)
            let cmdSts ← cfgRd32 bus dev func 0x04
            let newCmd := (cmdSts &&& 0xFFFF0000) ||| ((cmdSts &&& 0x0000FFFF) ||| 0x0406)
            cfgWr32 bus dev func 0x04 newCmd
            out := out.push {
              bus := bus
              dev := dev
              func := func
              vendorId := vid
              deviceId := did
              family := fam
              bar0Pa := bar0Pa
              name := name }
  return out

inductive StorageKind where
  | nvme
  | sdhci
  | ahci
  deriving BEq, Repr, Inhabited

def StorageKind.label : StorageKind → String
  | .nvme  => "nvme"
  | .sdhci => "sdhci"
  | .ahci  => "ahci"

structure PciStorage where
  bus      : UInt8
  dev      : UInt8
  func     : UInt8
  vendorId : UInt16
  deviceId : UInt16
  kind     : StorageKind
  bar0Pa   : UInt64
  name     : String
  deriving Repr, Inhabited

/-- Scans PCI buses `0..min 15 endBus` for NVMe, SDHCI (eMMC/SD), and AHCI storage controllers. -/
def scanStorageControllers : BaseIO (Array PciStorage) := do
  let base ← Hal.ecamBase
  let endBus ← Hal.ecamEndBus
  let maxBus : Nat := if base != 0 then min 15 endBus.toNat else 15
  let mut out : Array PciStorage := #[]
  for b in [:maxBus + 1] do
    let bus := b.toUInt8
    for d in [:32] do
      let dev := d.toUInt8
      let vid0 ← cfgRd16 bus dev 0 0x00
      if vid0 == 0xFFFF || vid0 == 0 then continue
      let hdrType ← cfgRd8 bus dev 0 0x0E
      let maxFunc : Nat := if (hdrType &&& 0x80) != 0 then 8 else 1
      for f in [:maxFunc] do
        let func := f.toUInt8
        let vid ← if f == 0 then pure vid0 else cfgRd16 bus dev func 0x00
        if vid == 0xFFFF || vid == 0 then continue
        let did ← cfgRd16 bus dev func 0x02
        let classDw ← cfgRd32 bus dev func 0x08
        let cls := ((classDw >>> 24) &&& 0xFF).toUInt8
        let sub := ((classDw >>> 16) &&& 0xFF).toUInt8
        let pi  := ((classDw >>> 8)  &&& 0xFF).toUInt8
        let kind? : Option (StorageKind × String) :=
          if cls == 0x01 && sub == 0x08 && pi == 0x02 then some (.nvme, "NVMe")
          else if cls == 0x08 && sub == 0x05 then some (.sdhci, "SDHCI-eMMC")
          else if cls == 0x01 && sub == 0x06 && pi == 0x01 then some (.ahci, "AHCI-SATA")
          else none
        match kind? with
        | none => pure ()
        | some (kind, name) =>
          let bar0Lo ← cfgRd32 bus dev func 0x10
          let isMem64 := (bar0Lo &&& 0x06) == 0x04
          let bar0Hi ← if isMem64 then cfgRd32 bus dev func 0x14 else pure 0
          let bar0Pa : UInt64 := (bar0Hi.toUInt64 <<< 32) ||| (bar0Lo.toUInt64 &&& 0xFFFFFFF0)
          if bar0Pa != 0 then
            let cmdSts ← cfgRd32 bus dev func 0x04
            let newCmd := (cmdSts &&& 0xFFFF0000) ||| ((cmdSts &&& 0x0000FFFF) ||| 0x0406)
            cfgWr32 bus dev func 0x04 newCmd
            out := out.push {
              bus := bus
              dev := dev
              func := func
              vendorId := vid
              deviceId := did
              kind := kind
              bar0Pa := bar0Pa
              name := name }
  return out

/-- Enumerates all PCI functions (`BDF VID:DID CLASS:SUB:PI BAR0`) for `:5112` `PCI`. -/
def dumpAllPci : BaseIO String := do
  let base ← Hal.ecamBase
  let endBus ← Hal.ecamEndBus
  let maxBus : Nat := if base != 0 then min 15 endBus.toNat else 15
  let mut out := "BDF     VID:DID   CLS:SUB:PI BAR0\n"
  for b in [:maxBus + 1] do
    let bus := b.toUInt8
    for d in [:32] do
      let dev := d.toUInt8
      let vid0 ← cfgRd16 bus dev 0 0x00
      if vid0 == 0xFFFF || vid0 == 0 then continue
      let hdrType ← cfgRd8 bus dev 0 0x0E
      let maxFunc : Nat := if (hdrType &&& 0x80) != 0 then 8 else 1
      for f in [:maxFunc] do
        let func := f.toUInt8
        let vid ← if f == 0 then pure vid0 else cfgRd16 bus dev func 0x00
        if vid == 0xFFFF || vid == 0 then continue
        let did ← cfgRd16 bus dev func 0x02
        let classDw ← cfgRd32 bus dev func 0x08
        let cls := ((classDw >>> 24) &&& 0xFF).toUInt8
        let sub := ((classDw >>> 16) &&& 0xFF).toUInt8
        let pi  := ((classDw >>> 8)  &&& 0xFF).toUInt8
        let bar0Lo ← cfgRd32 bus dev func 0x10
        let isMem64 := (bar0Lo &&& 0x06) == 0x04
        let bar0Hi ← if isMem64 then cfgRd32 bus dev func 0x14 else pure 0
        let bar0Pa : UInt64 := (bar0Hi.toUInt64 <<< 32) ||| (bar0Lo.toUInt64 &&& 0xFFFFFFF0)
        out := out ++ Hal.hexU8 bus ++ ":" ++ Hal.hexU8 dev ++ "." ++ Nat.repr func.toNat ++ " " ++
          Hal.hexU16 vid ++ ":" ++ Hal.hexU16 did ++ " " ++
          Hal.hexU8 cls ++ ":" ++ Hal.hexU8 sub ++ ":" ++ Hal.hexU8 pi ++ "   0x" ++
          Hal.hexU64 bar0Pa ++ "\n"
  return out

def formatBdf (nic : PciNic) : String :=
  Hal.hexU8 nic.bus ++ ":" ++ Hal.hexU8 nic.dev ++ "." ++ Nat.repr nic.func.toNat

def selfTestPci : BaseIO Bool := do
  let addrOk :=
    ecamAddr 0xE0000000 0x01 0x02 0x03 0x10 == 0xE0113010 &&
    ecamAddr 0xE0000000 0x00 0x00 0x00 0x00 == 0xE0000000 &&
    ecamAddr 0xE0000000 0x05 0x00 0x01 0x14 == 0xE0501014
  let clsOk :=
    match classifyIntelNic 0x8086 0x15CE, classifyIntelNic 0x8086 0x15E4,
          classifyIntelNic 0x8086 0x15F3, classifyIntelNic 0x8086 0x10C9,
          classifyIntelNic 0x10EC 0x8168 with
    | some (.ixgbe, _), some (.ixgbe, _), some (.igc, _), some (.igb, _), none => true
    | _, _, _, _, _ => false
  let ok := addrOk && clsOk
  Hal.serialPuts "X86 PCI           : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end Pci

end SiloX86
