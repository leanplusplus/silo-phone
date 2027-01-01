import SiloX86.Hal
import SiloX86.Pci
import SiloNet.Sha256Slice
import SiloX86.Watchdog

/-! # SiloX86.BlockDev — Pure-Lean 4 NVMe & SDHCI eMMC Block Driver + Verified A/B Slot Flasher

Reserves `[dmaBase + 0x00C00000, dmaBase + 0x00D00000)` (strictly above the 8×1.5 MiB
NIC DMA rings and inside the 16 MiB DMA arena):
- `+0x0000`: NVMe Admin SQ (4 KiB, 64 × 64 B)
- `+0x1000`: NVMe Admin CQ (4 KiB, 64 × 16 B)
- `+0x2000`: NVMe I/O SQ   (4 KiB, 64 × 64 B)
- `+0x3000`: NVMe I/O CQ   (4 KiB, 64 × 16 B)
- `+0x4000`: 4 KiB-aligned DMA bounce buffer (8 × 512 B sectors per command)

Supports both Netgate 6100 MAX (**NVMe**) and Netgate 6100 Base (**SDHCI eMMC** PIO,
preserving UEFI's initialized card clock/voltage/bus-width/TRAN state). -/

namespace SiloX86

namespace BlockDev

def dmaOffset     : UInt64 := 0x01200000
def qEntries      : UInt16 := 64
def bounceSectors : UInt32 := 8 -- 4 KiB

@[inline] def asqPa    (dmaBase : UInt64) : UInt64 := dmaBase + dmaOffset + 0x0000
@[inline] def acqPa    (dmaBase : UInt64) : UInt64 := dmaBase + dmaOffset + 0x1000
@[inline] def iosqPa   (dmaBase : UInt64) : UInt64 := dmaBase + dmaOffset + 0x2000
@[inline] def iocqPa   (dmaBase : UInt64) : UInt64 := dmaBase + dmaOffset + 0x3000
@[inline] def bouncePa (dmaBase : UInt64) : UInt64 := dmaBase + dmaOffset + 0x4000

-- NVMe controller register offsets
def regNvmeCap  : UInt64 := 0x0000
def regNvmeCc   : UInt64 := 0x0014
def regNvmeCsts : UInt64 := 0x001C
def regNvmeAqa  : UInt64 := 0x0024
def regNvmeAsq  : UInt64 := 0x0028
def regNvmeAcq  : UInt64 := 0x0030

-- SDHCI register offsets
def regSdBlkSize   : UInt64 := 0x04
def regSdBlkCnt    : UInt64 := 0x06
def regSdArg       : UInt64 := 0x08
def regSdXferMode  : UInt64 := 0x0C
def regSdCommand   : UInt64 := 0x0E
def regSdDataPort  : UInt64 := 0x20
def regSdPresent   : UInt64 := 0x24
def regSdSwReset   : UInt64 := 0x2F
def regSdIntStsLo  : UInt64 := 0x30
def regSdIntStsHi  : UInt64 := 0x32
def regSdIntEnLo   : UInt64 := 0x34
def regSdIntEnHi   : UInt64 := 0x36
def regSdSigEnLo   : UInt64 := 0x38
def regSdSigEnHi   : UInt64 := 0x3A

@[inline] def encodeSdhciCmd (cmdIdx : UInt16) : UInt16 :=
  -- DATA (bit 5) | IDXCHK (bit 4) | CRCCHK (bit 3) | RESP_48 (bit 1) = 0x3A
  (cmdIdx <<< 8) ||| 0x003A

structure BlockState where
  initialized : Bool            := false
  kind        : Pci.StorageKind := .nvme
  bar0Pa      : UInt64          := 0
  dmaBase     : UInt64          := 0
  nsid        : UInt32          := 1
  dbStride    : UInt64          := 4
  asqTail     : UInt16          := 0
  acqHead     : UInt16          := 0
  acqPhase    : UInt32          := 1
  iosqTail    : UInt16          := 0
  iocqHead    : UInt16          := 0
  iocqPhase   : UInt32          := 1
  nextCid     : UInt16          := 1
  deriving Inhabited

initialize blkRef : IO.Ref BlockState ← IO.mkRef {}

def getState : BaseIO BlockState := blkRef.get

def isReady : BaseIO Bool := return (← blkRef.get).initialized

def kindLabel : BaseIO String := do
  let st ← blkRef.get
  if !st.initialized then return "none"
  return st.kind.label

/-! ## 1. Pure-Lean 4 NVMe Driver -/

private def nvmeWriteSqe (sqPa : UInt64) (idx : UInt16) (opc : UInt8) (cid : UInt16)
    (nsid : UInt32) (prp1 : UInt64) (cdw10 cdw11 cdw12 : UInt32) : BaseIO Unit := do
  let ePa := sqPa + idx.toUInt64 * 64
  Hal.memzero ePa 64
  let cdw0 : UInt32 := opc.toUInt32 ||| (cid.toUInt32 <<< 16)
  Hal.wr32 (ePa + 0)  cdw0
  Hal.wr32 (ePa + 4)  nsid
  Hal.wr64 (ePa + 24) prp1
  Hal.wr32 (ePa + 40) cdw10
  Hal.wr32 (ePa + 44) cdw11
  Hal.wr32 (ePa + 48) cdw12

private def nvmeAdminCmd (opc : UInt8) (prp1 : UInt64) (cdw10 cdw11 : UInt32) : BaseIO Bool := do
  let st ← blkRef.get
  let cid := st.nextCid
  let tail := st.asqTail
  nvmeWriteSqe (asqPa st.dmaBase) tail opc cid 0 prp1 cdw10 cdw11 0
  let nextTail := (tail + 1) &&& (qEntries - 1)
  Hal.mfence
  Hal.wr32 (st.bar0Pa + 0x1000) nextTail.toUInt32 -- Admin SQ0 tail doorbell

  let cPa := acqPa st.dmaBase + st.acqHead.toUInt64 * 16
  let deadline := (← Hal.timeMs) + 1000
  let mut got := false
  let mut dw3 : UInt32 := 0
  while (← Hal.timeMs) < deadline do
    dw3 ← Hal.rd32 (cPa + 12)
    if ((dw3 >>> 16) &&& 1) == st.acqPhase then
      got := true
      break
    Hal.pause
  if !got then return false

  let nextHead := (st.acqHead + 1) &&& (qEntries - 1)
  let nextPhase := if nextHead == 0 then 1 - st.acqPhase else st.acqPhase
  Hal.wr32 (st.bar0Pa + 0x1000 + st.dbStride) nextHead.toUInt32 -- Admin CQ0 head doorbell
  blkRef.set { st with
    asqTail := nextTail
    acqHead := nextHead
    acqPhase := nextPhase
    nextCid := cid + 1 }
  return (dw3 >>> 17) == 0

private def initNvme (dmaBase : UInt64) (ctrl : Pci.PciStorage) (nsid : UInt32) : BaseIO Bool := do
  let bar := ctrl.bar0Pa
  let cap ← Hal.rd64 (bar + regNvmeCap)
  let dstrd := (cap >>> 32) &&& 0xF
  let dbStride : UInt64 := (4 : UInt64) <<< dstrd

  -- Disable controller and wait for CSTS.RDY == 0
  Hal.wr32 (bar + regNvmeCc) 0
  let d0 := (← Hal.timeMs) + 500
  let mut down := false
  while (← Hal.timeMs) < d0 do
    if ((← Hal.rd32 (bar + regNvmeCsts)) &&& 1) == 0 then
      down := true
      break
    Hal.delayMs 1
  if !down then return false

  -- Zero Admin & I/O queues (16 KiB)
  Hal.memzero (asqPa dmaBase) 0x4000
  let qm1 : UInt32 := (qEntries - 1).toUInt32
  Hal.wr32 (bar + regNvmeAqa) ((qm1 <<< 16) ||| qm1)
  Hal.wr64 (bar + regNvmeAsq) (asqPa dmaBase)
  Hal.wr64 (bar + regNvmeAcq) (acqPa dmaBase)
  Hal.mfence

  -- Enable controller: IOSQES=6 (64 B), IOCQES=4 (16 B), EN=1
  Hal.wr32 (bar + regNvmeCc) (((6 : UInt32) <<< 16) ||| ((4 : UInt32) <<< 20) ||| 1)
  let d1 := (← Hal.timeMs) + 500
  let mut up := false
  while (← Hal.timeMs) < d1 do
    let csts ← Hal.rd32 (bar + regNvmeCsts)
    if (csts &&& 2) != 0 then return false -- CFS fatal status
    if (csts &&& 1) != 0 then
      up := true
      break
    Hal.delayMs 1
  if !up then return false

  blkRef.set {
    initialized := false
    kind := .nvme
    bar0Pa := bar
    dmaBase := dmaBase
    nsid := if nsid == 0 then 1 else nsid
    dbStride := dbStride }

  -- Create I/O CQ 1 (opcode 0x05) and I/O SQ 1 (opcode 0x01)
  let cqOk ← nvmeAdminCmd 0x05 (iocqPa dmaBase) ((qm1 <<< 16) ||| 1) 1
  if !cqOk then return false
  let sqOk ← nvmeAdminCmd 0x01 (iosqPa dmaBase) ((qm1 <<< 16) ||| 1) (((1 : UInt32) <<< 16) ||| 1)
  if !sqOk then return false

  let st ← blkRef.get
  blkRef.set { st with initialized := true }
  return true

private def nvmeRwSectors (isWrite : Bool) (startLba : UInt64) (totalCount : UInt32) (memPa : UInt64) : BaseIO Bool := do
  let mut rem := totalCount
  let mut curLba := startLba
  let mut curPa := memPa
  let opc : UInt8 := if isWrite then 0x01 else 0x02
  while rem > 0 do
    let chunk := if rem > bounceSectors then bounceSectors else rem
    let byteLen := chunk.toUInt64 * 512
    let st ← blkRef.get
    let bPa := bouncePa st.dmaBase
    if isWrite then
      Hal.memmove bPa curPa byteLen
    let cid := st.nextCid
    let tail := st.iosqTail
    let lbaLo := (curLba &&& 0xFFFFFFFF).toUInt32
    let lbaHi := (curLba >>> 32).toUInt32
    nvmeWriteSqe (iosqPa st.dmaBase) tail opc cid st.nsid bPa lbaLo lbaHi (chunk - 1)
    let nextTail := (tail + 1) &&& (qEntries - 1)
    Hal.mfence
    Hal.wr32 (st.bar0Pa + 0x1000 + 2 * st.dbStride) nextTail.toUInt32 -- I/O SQ1 tail

    let cPa := iocqPa st.dmaBase + st.iocqHead.toUInt64 * 16
    let deadline := (← Hal.timeMs) + 2000
    let mut got := false
    let mut dw3 : UInt32 := 0
    while (← Hal.timeMs) < deadline do
      dw3 ← Hal.rd32 (cPa + 12)
      if ((dw3 >>> 16) &&& 1) == st.iocqPhase then
        got := true
        break
      Hal.pause
    if !got then return false
    let nextHead := (st.iocqHead + 1) &&& (qEntries - 1)
    let nextPhase := if nextHead == 0 then 1 - st.iocqPhase else st.iocqPhase
    Hal.wr32 (st.bar0Pa + 0x1000 + 3 * st.dbStride) nextHead.toUInt32 -- I/O CQ1 head
    blkRef.set { st with
      iosqTail := nextTail
      iocqHead := nextHead
      iocqPhase := nextPhase
      nextCid := cid + 1 }
    if (dw3 >>> 17) != 0 then return false
    if !isWrite then
      Hal.memmove curPa bPa byteLen
    curLba := curLba + chunk.toUInt64
    curPa := curPa + byteLen
    rem := rem - chunk
  return true

/-! ## 2. Pure-Lean 4 SDHCI eMMC PIO Driver (preserves UEFI clock/voltage/TRAN state) -/

private def initSdhci (dmaBase : UInt64) (ctrl : Pci.PciStorage) : BaseIO Bool := do
  let bar := ctrl.bar0Pa
  -- Never issue SW_RESET_ALL: preserve UEFI's initialized eMMC clock, voltage, width & TRAN state
  Hal.wr16 (bar + regSdSigEnLo) 0
  Hal.wr16 (bar + regSdSigEnHi) 0
  Hal.wr16 (bar + regSdIntEnLo) 0xFFFF
  Hal.wr16 (bar + regSdIntEnHi) 0xFFFF
  Hal.wr16 (bar + regSdIntStsLo) 0xFFFF
  Hal.wr16 (bar + regSdIntStsHi) 0xFFFF
  let pst ← Hal.rd32 (bar + regSdPresent)
  if (pst &&& 0x3) != 0 then
    Hal.wr8 (bar + regSdSwReset) 0x06 -- SW_RESET_CMD | SW_RESET_DAT only if stuck
    for _ in [:20] do
      if ((← Hal.rd8 (bar + regSdSwReset)) &&& 0x06) == 0 then break
      Hal.delayMs 1
  blkRef.set {
    initialized := true
    kind := .sdhci
    bar0Pa := bar
    dmaBase := dmaBase }
  return true

private def sdhciRwOneSector (bar : UInt64) (isWrite : Bool) (lba : UInt64) (memPa : UInt64) : BaseIO Bool := do
  let d0 := (← Hal.timeMs) + 50
  let mut ready := false
  while (← Hal.timeMs) < d0 do
    if ((← Hal.rd32 (bar + regSdPresent)) &&& 0x3) == 0 then
      ready := true
      break
    Hal.pause
  if !ready then return false

  Hal.wr16 (bar + regSdIntStsLo) 0xFFFF
  Hal.wr16 (bar + regSdIntStsHi) 0xFFFF
  Hal.wr16 (bar + regSdBlkSize) 0x0200
  Hal.wr16 (bar + regSdBlkCnt) 1
  Hal.wr32 (bar + regSdArg) (lba &&& 0xFFFFFFFF).toUInt32
  Hal.wr16 (bar + regSdXferMode) (if isWrite then 0x0000 else 0x0010)
  Hal.wr16 (bar + regSdCommand) (encodeSdhciCmd (if isWrite then 24 else 17))

  -- Wait for CMD_COMPLETE (bit 0)
  let d1 := (← Hal.timeMs) + 200
  let mut cmdOk := false
  while (← Hal.timeMs) < d1 do
    let sts ← Hal.rd16 (bar + regSdIntStsLo)
    if (sts &&& 0x8000) != 0 then return false
    if (sts &&& 0x0001) != 0 then
      cmdOk := true
      break
    Hal.pause
  if !cmdOk then return false

  -- Wait for BUF_RD_RDY (bit 5) or BUF_WR_RDY (bit 4)
  let bufBit : UInt16 := if isWrite then 0x0010 else 0x0020
  let d2 := (← Hal.timeMs) + 200
  let mut bufOk := false
  while (← Hal.timeMs) < d2 do
    let sts ← Hal.rd16 (bar + regSdIntStsLo)
    if (sts &&& 0x8000) != 0 then return false
    if (sts &&& bufBit) != 0 then
      bufOk := true
      break
    Hal.pause
  if !bufOk then return false

  -- Clear CMD_COMPLETE + BUF_*_RDY and transfer 128 × 32-bit words
  Hal.wr16 (bar + regSdIntStsLo) (0x0001 ||| bufBit)
  if isWrite then
    for i in [:128] do
      let w ← Hal.rd32 (memPa + i.toUInt64 * 4)
      Hal.wr32 (bar + regSdDataPort) w
  else
    for i in [:128] do
      let w ← Hal.rd32 (bar + regSdDataPort)
      Hal.wr32 (memPa + i.toUInt64 * 4) w

  -- Wait for XFER_COMPLETE (bit 1)
  let d3 := (← Hal.timeMs) + 500
  let mut xferOk := false
  while (← Hal.timeMs) < d3 do
    let sts ← Hal.rd16 (bar + regSdIntStsLo)
    if (sts &&& 0x8000) != 0 then return false
    if (sts &&& 0x0002) != 0 then
      xferOk := true
      break
    Hal.pause
  Hal.wr16 (bar + regSdIntStsLo) 0xFFFF
  Hal.wr16 (bar + regSdIntStsHi) 0xFFFF
  return xferOk

private def sdhciRwSectors (isWrite : Bool) (startLba : UInt64) (totalCount : UInt32) (memPa : UInt64) : BaseIO Bool := do
  let st ← blkRef.get
  for i in [:totalCount.toNat] do
    if !(← sdhciRwOneSector st.bar0Pa isWrite (startLba + i.toUInt64) (memPa + i.toUInt64 * 512)) then
      return false
  return true

/-! ## 3. Initialization & Safe Verified Slot Writer -/

def init (ctrls : Array Pci.PciStorage) : BaseIO Bool := do
  let dmaBase ← Hal.dmaBase
  let espKind ← Hal.espKind
  let nsid := (← Hal.nvmeNsid).toUInt32
  -- Prefer controller matching UEFI ESP Device Path kind (1=nvme, 2=sdhci)
  let wantKind : Option Pci.StorageKind :=
    if espKind == 1 then some .nvme
    else if espKind == 2 then some .sdhci
    else none
  for c in ctrls do
    let matchOk := match wantKind with
      | some wk => c.kind == wk
      | none    => c.kind == Pci.StorageKind.nvme || c.kind == Pci.StorageKind.sdhci
    if matchOk then
      let ok ←
        if c.kind == Pci.StorageKind.nvme then initNvme dmaBase c nsid
        else if c.kind == Pci.StorageKind.sdhci then initSdhci dmaBase c
        else pure false
      if ok then return true
  return false

def readSectors (lba : UInt64) (count : UInt32) (memPa : UInt64) : BaseIO Bool := do
  let st ← blkRef.get
  if !st.initialized then return false
  if st.kind == .nvme then nvmeRwSectors false lba count memPa
  else if st.kind == .sdhci then sdhciRwSectors false lba count memPa
  else return false

def writeSectors (lba : UInt64) (count : UInt32) (memPa : UInt64) : BaseIO Bool := do
  let st ← blkRef.get
  if !st.initialized then return false
  if st.kind == .nvme then nvmeRwSectors true lba count memPa
  else if st.kind == .sdhci then sdhciRwSectors true lba count memPa
  else return false

/-- Pure bounds check verifying `[targetLba, targetLba + slotBytes/512)` sits strictly inside
    `[espStartLba, espStartLba + espSectors)` and fits `imgLen`. -/
@[inline] def slotBoundsValid (espStart espSectors targetLba slotBytes imgLen : UInt64) : Bool :=
  slotBytes >= 512 &&
  (slotBytes % 512) == 0 &&
  imgLen >= 512 &&
  imgLen <= slotBytes &&
  targetLba >= espStart &&
  espSectors >= (slotBytes / 512) &&
  targetLba + (slotBytes / 512) <= espStart + espSectors

/-- Writes the staged image in `[otaBufPa, otaBufPa + imgLen)` to `targetLba` after verifying:
    1. Bounds are strictly inside the internal ESP.
    2. `targetLba` currently begins with `"MZ"` (confirming it is an existing slot EFI file!).
    3. Read-back SHA-256 into `otaBufPa + 1 MiB` matches the staged image byte-for-byte. -/
def verifyAndWriteSlot (targetLba imgLen : UInt64) : BaseIO (Except String Unit) := do
  let st ← blkRef.get
  if !st.initialized then return .error "block_not_ready"
  let espStart ← Hal.espStartLba
  let espSectors ← Hal.espSectors
  let slotBytes ← Hal.slotBytes
  let otaPa ← Hal.otaBufPa
  let verifyPa := otaPa + 0x100000 -- second 1 MiB half of ota_buf_pa
  if !slotBoundsValid espStart espSectors targetLba slotBytes imgLen then
    return .error "slot_bounds_invalid"

  -- 1. Confirm target slot currently holds a PE32+ EFI file ("MZ")
  if !(← readSectors targetLba 1 verifyPa) then
    return .error "pre_read_failed"
  let m0 ← Hal.rd8 verifyPa
  let m1 ← Hal.rd8 (verifyPa + 1)
  if m0 != 0x4D || m1 != 0x5A then
    return .error "target_not_mz"

  -- 2. Stream SHA-256 directly over staged MutByteSlice (0 ByteArray copies!) and zero-pad remainder
  let expHash ← SiloNet.Sha256Slice.hashPhysMem otaPa imgLen.toUInt32
  if imgLen < slotBytes then
    Hal.memzero (otaPa + imgLen) (slotBytes - imgLen)

  -- 3. Write full slot (slotBytes / 512 sectors)
  Watchdog.pet
  let totalSectors := (slotBytes / 512).toUInt32
  if !(← writeSectors targetLba totalSectors otaPa) then
    return .error "write_failed"

  -- 4. Read back imgLen sectors and verify streaming SHA-256 in-place (0 ByteArray copies!)
  Watchdog.pet
  let imgSectors := ((imgLen + 511) / 512).toUInt32
  if !(← readSectors targetLba imgSectors verifyPa) then
    return .error "verify_read_failed"
  let gotHash ← SiloNet.Sha256Slice.hashPhysMem verifyPa imgLen.toUInt32
  if gotHash != expHash then
    return .error "verify_sha_mismatch"

  return .ok ()

def selfTestBlockDev : BaseIO Bool := do
  let boundsOk :=
    slotBoundsValid 2048 77824 4096 1048576 172032 &&
    !slotBoundsValid 2048 77824 100 1048576 172032 &&
    !slotBoundsValid 2048 77824 79000 1048576 172032 &&
    !slotBoundsValid 2048 77824 4096 1048576 2000000
  let sdhciOk :=
    encodeSdhciCmd 17 == 0x113A &&
    encodeSdhciCmd 24 == 0x183A
  let dmaOk :=
    dmaOffset + 0x4000 + 4096 <= 32 * 1024 * 1024 &&
    dmaOffset >= 8 * 0x220000
  let ok := boundsOk && sdhciOk && dmaOk
  Hal.serialPuts "X86 BlockDev      : "
  Hal.serialPrintln (if ok then "PASS" else "FAIL")
  return ok

end BlockDev

end SiloX86
