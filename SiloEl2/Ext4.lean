import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Ufs

/-! Pure Lean 4 Read-Only `ext4` Extent & Directory Parser + UFS/Ext4 QEMU Self-Test.

- Strictly READ-ONLY: parses `ext4_super_block` (`0xEF53`), 32/64-byte `ext4_group_desc`,
  `ext4_inode` (`eh_magic = 0xF30A`), inline (`eh_depth = 0`) and external (`eh_depth >= 1`)
  extent trees, and `ext4_dir_entry_2` directory blocks.
- Supports both in-RAM synthetic Ext4 images (for QEMU self-testing) and live Tensor G4
  UFS 4.0 LUN 0 reads via `SiloEl2.Ufs.readBlock`.
-/

namespace SiloEl2

namespace Ext4

/-! ## 1. Verified `ext4` On-Disk Constants -/

def ext4BlockSize       : UInt64 := 4096
def ext4SuperOff        : UInt64 := 1024
def ext4Magic           : UInt64 := 0xEF53
def ext4LogBlkSz4K      : UInt64 := 2
def ext4Incompat64Bit   : UInt64 := 0x0080

def sbOffLogBlkSize     : UInt64 := 24
def sbOffInodesPerGrp   : UInt64 := 40
def sbOffMagic          : UInt64 := 56
def sbOffInodeSize      : UInt64 := 88
def sbOffFeatIncompat   : UInt64 := 96
def sbOffDescSizeWord   : UInt64 := 252

def gdtOffInodeTblLo    : UInt64 := 8
def gdtOffInodeTblHi    : UInt64 := 40

def inoOffMode          : UInt64 := 0
def inoOffSizeLo        : UInt64 := 4
def inoOffFlags         : UInt64 := 32
def inoOffBlock         : UInt64 := 40
def modeTypeDir         : UInt64 := 4

def extHeaderMagic      : UInt64 := 0xF30A
def extHeaderSize       : UInt64 := 12
def extEntrySize        : UInt64 := 12
def extMaxInlineEntries : UInt64 := 4
def extMaxBlockEntries  : UInt64 := 340
def extInvalidDepth     : UInt64 := 0x7F
def extUnwrittenFlag    : UInt64 := 0x8000

def fwMagicUnknown         : UInt64 := 0
def fwMagicArmVec          : UInt64 := 1
def fwMagicElf             : UInt64 := 2
def fwMagicBcmTrx          : UInt64 := 3
def fwMagicCompressed      : UInt64 := 4
def fwMagicSignedContainer : UInt64 := 5

structure SuperInfo where
  blockSize      : UInt64 := 4096
  inodesPerGroup : UInt64 := 0
  inodeSize      : UInt64 := 0
  descSize       : UInt64 := 32
  isValid        : Bool   := false
  deriving DecidableEq, Inhabited

/-- Unboxed pure-scalar Ext4 inode summary (`<= 16` scalar leaves, 0 heap allocs). -/
structure InodeMeta where
  valid     : Bool   := false
  isDir     : Bool   := false
  ehDepth   : UInt8  := extInvalidDepth.toUInt8
  ehEntries : UInt8  := 0
  sizeLo    : UInt32 := 0
  deriving DecidableEq, Inhabited

/-- Unboxed pure-scalar Ext4 extent leaf or index entry (`<= 16` scalar leaves, 0 heap allocs). -/
structure ExtentEntry where
  isLeaf    : Bool   := true
  unwritten : Bool   := false
  len       : UInt16 := 0
  lblock    : UInt32 := 0
  pblock    : UInt32 := 0
  deriving DecidableEq, Inhabited

/-- Unboxed pure-scalar Ext4 extent block header (`<= 16` scalar leaves, 0 heap allocs). -/
structure ExtentBlockHdr where
  depth   : UInt16 := 0
  max     : UInt16 := 0
  entries : UInt16 := 0
  deriving DecidableEq, Inhabited

/-- Unboxed pure-scalar directory name lookup hit (`fileType`, `inode`). -/
structure DirHit where
  fileType : UInt8  := 0
  inode    : UInt32 := 0
  deriving DecidableEq, Inhabited

/-- Unboxed pure-scalar directory entry metadata at an index (`fileType`, `nameLen`, `nameByteOff`, `inode`). -/
structure DirEntryMeta where
  fileType    : UInt8  := 0
  nameLen     : UInt8  := 0
  nameByteOff : UInt16 := 0
  inode       : UInt32 := 0
  deriving DecidableEq, Inhabited

/-! ## 2. Pure Spec Functions & Compile-Time `by decide` Proofs -/

def decodeExt4Super (magic logBlkSz inodesPerGrp inodeSz featIncompat rawDescSz : UInt64) : SuperInfo :=
  if magic != ext4Magic then {}
  else if logBlkSz != ext4LogBlkSz4K then {}
  else if inodesPerGrp == 0 then {}
  else if inodeSz < 128 || inodeSz > 1024 || (inodeSz &&& 3) != 0 then {}
  else
    let effDescSz :=
      if (featIncompat &&& ext4Incompat64Bit) != 0 && rawDescSz >= 64 && (rawDescSz &&& 3) == 0 then
        rawDescSz
      else
        32
    { blockSize      := ext4BlockSize
      inodesPerGroup := inodesPerGrp &&& 0xFFFFFFFF
      inodeSize      := inodeSz &&& 0xFFFF
      descSize       := effDescSz &&& 0x7FFF
      isValid        := true }

def gdtEntryOffset (groupIdx descSize : UInt64) : UInt64 :=
  if descSize == 32 then groupIdx <<< 5
  else if descSize == 64 then groupIdx <<< 6
  else if descSize == 128 then groupIdx <<< 7
  else 0xFFFF

def inodeGroupIdx (ino inodesPerGrp : UInt64) : UInt64 :=
  if ino == 0 || inodesPerGrp == 0 then 0 else (ino - 1) / inodesPerGrp

def inodeIndexInGroup (ino inodesPerGrp : UInt64) : UInt64 :=
  if ino == 0 || inodesPerGrp == 0 then 0 else (ino - 1) % inodesPerGrp

def inodeBlockInTable (idxInGrp inodeSz : UInt64) : UInt64 :=
  (idxInGrp * inodeSz) >>> 12

def inodeByteOffsetInBlock (idxInGrp inodeSz : UInt64) : UInt64 :=
  (idxInGrp * inodeSz) &&& 0xFFF

def decodeInodeInfo (mode sizeLo ehMagic ehEntries ehDepth : UInt64) : InodeMeta :=
  let isDir := ((mode >>> 12) &&& 0xF) == modeTypeDir
  let (d, e) :=
    if ehMagic == extHeaderMagic then
      (ehDepth &&& 0x7F, ehEntries &&& 0xFF)
    else
      (extInvalidDepth, 0)
  { valid     := true
    isDir     := isDir
    ehDepth   := d.toUInt8
    ehEntries := e.toUInt8
    sizeLo    := (sizeLo &&& 0xFFFFFFFF).toUInt32 }

def decodeExtentEntry (ehDepth w0 w1 w2 : UInt64) : ExtentEntry :=
  let eeBlock := (w0 &&& 0xFFFF).toUInt32
  if ehDepth == 0 then
    let rawLen := w1 &&& 0xFFFF
    let (unwritten, eeLen) :=
      if rawLen > extUnwrittenFlag then
        (true, rawLen - extUnwrittenFlag)
      else if rawLen == extUnwrittenFlag then
        (false, 0x7FFF)
      else
        (false, rawLen)
    { isLeaf    := true
      unwritten := unwritten
      len       := (eeLen &&& 0x7FFF).toUInt16
      lblock    := eeBlock
      pblock    := (w2 &&& 0xFFFFFFFF).toUInt32 }
  else
    { isLeaf    := false
      unwritten := false
      len       := 1
      lblock    := eeBlock
      pblock    := (w1 &&& 0xFFFFFFFF).toUInt32 }

def extentByteOffset (ext : ExtentEntry) (blockInExtent : UInt32) : UInt64 :=
  (ext.lblock.toUInt64 + blockInExtent.toUInt64) <<< 12

def extentBlockIsLeaf (hdr : Option ExtentBlockHdr) : Bool :=
  match hdr with
  | some h => h.depth == 0
  | none   => false

def checkFwMagic (w0 w1 w2 w3 : UInt32) : UInt32 :=
  let u0 := w0.toUInt64
  let u1 := w1.toUInt64
  let _  := w2.toUInt64 ^^^ w3.toUInt64
  if (u0 &&& 0xFF000000) == 0xEA000000 || (u0 &&& 0xFFFFF000) == 0xE59FF000 then
    fwMagicArmVec.toUInt32
  else if u0 == 0x464C457F then
    fwMagicElf.toUInt32
  else if u0 == 0x30524448 || u0 == 0x30585254 then
    fwMagicBcmTrx.toUInt32
  else if u0 == 0x184D2204 || u0 == 0x184C2102 || (u0 &&& 0xFFFF) == 0x8B1F then
    fwMagicCompressed.toUInt32
  else if u0 == 0x44485746 || u0 == 0x4E474953 || u0 == 0x30425641 ||
          u0 == 0x30415352 || (u0 &&& 0xFFFF) == 0x8230 ||
          ((u1 &&& 0xFF000000) == 0xEA000000 && u0 != 0 && u0 != 0xFFFFFFFF) then
    fwMagicSignedContainer.toUInt32
  else
    fwMagicUnknown.toUInt32

@[inline] def mkDirHit (fileType inodeNum : UInt64) : DirHit :=
  { fileType := (fileType &&& 0xFF).toUInt8, inode := (inodeNum &&& 0xFFFFFFFF).toUInt32 }

@[inline] def mkDirEntryMeta (fileType nameLen nameByteOff inodeNum : UInt64) : DirEntryMeta :=
  { fileType    := (fileType &&& 0x7F).toUInt8
    nameLen     := (nameLen &&& 0xFF).toUInt8
    nameByteOff := (nameByteOff &&& 0xFFFF).toUInt16
    inode       := (inodeNum &&& 0xFFFFFFFF).toUInt32 }

theorem ext4_dir_entry_pack_roundtrip :
    let e := mkDirEntryMeta 1 17 0x128 42
    e.fileType = 1 ∧
    e.nameLen = 17 ∧
    e.nameByteOff = 0x128 ∧
    e.inode = 42 := by
  decide

theorem ext4_super_gdt_inode_offset_proofs :
    decodeExt4Super 0xEF53 2 8192 256 0x00C2 64 =
      { blockSize := 4096, inodesPerGroup := 8192, inodeSize := 256, descSize := 64, isValid := true } ∧
    decodeExt4Super 0xEF53 2 8192 256 0x0042 0 =
      { blockSize := 4096, inodesPerGroup := 8192, inodeSize := 256, descSize := 32, isValid := true } ∧
    (decodeExt4Super 0xDEAD 2 8192 256 0x00C2 64).isValid = false ∧
    gdtEntryOffset 0 64 = 0 ∧
    gdtEntryOffset 7 64 = 448 ∧
    gdtEntryOffset 5 32 = 160 ∧
    inodeGroupIdx 8193 8192 = 1 ∧
    inodeIndexInGroup 8193 8192 = 0 ∧
    inodeBlockInTable 17 256 = 1 ∧
    inodeByteOffsetInBlock 17 256 = 256 := by
  decide

theorem ext4_extent_and_block_offset_proofs :
    let eInit := decodeExtentEntry 0 569 46 0x101F00
    let eUnwr := decodeExtentEntry 0 520 (0x8000 ||| 16) 0x101E00
    let eIdx  := decodeExtentEntry 1 0 0x5678 0
    decodeInodeInfo 0x41ED 4096 0xF30A 1 0 =
      { valid := true, isDir := true, ehDepth := 0, ehEntries := 1, sizeLo := 4096 } ∧
    decodeInodeInfo 0x81A4 1572864 0xF30A 2 1 =
      { valid := true, isDir := false, ehDepth := 1, ehEntries := 2, sizeLo := 1572864 } ∧
    eInit.len = 46 ∧
    eInit.lblock = 569 ∧
    eInit.pblock = 0x101F00 ∧
    eInit.unwritten = false ∧
    extentByteOffset eInit 0 = 0x239000 ∧
    extentByteOffset eInit 45 = 0x266000 ∧
    eUnwr.len = 16 ∧
    eUnwr.unwritten = true ∧
    eIdx.isLeaf = false ∧
    eIdx.lblock = 0 ∧
    eIdx.pblock = 0x5678 ∧
    extentBlockIsLeaf (some { depth := 0, max := 340, entries := 12 }) = true ∧
    extentBlockIsLeaf (some { depth := 1, max := 340, entries := 4 }) = false := by
  decide

/-! ## 3. Memory-Based Ext4 Parsers (`Hal.rd*` / `Hal.rd*LeMem`) -/

def parseSuperInfo (block0Pa : UInt64) : BaseIO SuperInfo := do
  let sb := block0Pa + ext4SuperOff
  let logBlkSz  ← Hal.rd32LeMem (sb + sbOffLogBlkSize)
  let inoPerGrp ← Hal.rd32LeMem (sb + sbOffInodesPerGrp)
  let magic     ← Hal.rd16LeMem (sb + sbOffMagic)
  let inodeSz   ← Hal.rd16LeMem (sb + sbOffInodeSize)
  let featInc   ← Hal.rd32LeMem (sb + sbOffFeatIncompat)
  let rawDescSz ← Hal.rd16LeMem (sb + 254)
  return decodeExt4Super magic.toUInt64 logBlkSz.toUInt64 inoPerGrp.toUInt64
           inodeSz.toUInt64 featInc.toUInt64 rawDescSz.toUInt64

def gdtInodeTable (gdtBlockPa : UInt64) (groupIdx descSize : UInt32) : BaseIO UInt64 := do
  let ds := descSize.toUInt64
  let off := gdtEntryOffset groupIdx.toUInt64 ds
  if off + 12 > ext4BlockSize then return 0
  let lo ← Hal.rd32LeMem (gdtBlockPa + off + gdtOffInodeTblLo)
  if ds >= 64 then
    if off + 44 > ext4BlockSize then return 0
    let hi ← Hal.rd32LeMem (gdtBlockPa + off + gdtOffInodeTblHi)
    return (hi.toUInt64 <<< 32) ||| lo.toUInt64
  else
    return lo.toUInt64

def inodeInfo (inodeBlockPa : UInt64) (inoOffsetBytes : UInt32) : BaseIO InodeMeta := do
  let off := inoOffsetBytes.toUInt64
  if (off &&& 3) != 0 || off + 64 > ext4BlockSize then return {}
  let base := inodeBlockPa + off
  let mode      ← Hal.rd16LeMem (base + inoOffMode)
  let sizeLo    ← Hal.rd32LeMem (base + inoOffSizeLo)
  let ehMagic   ← Hal.rd16LeMem (base + inoOffBlock + 0)
  let ehEntries ← Hal.rd16LeMem (base + inoOffBlock + 2)
  let ehDepth   ← Hal.rd16LeMem (base + inoOffBlock + 6)
  return decodeInodeInfo mode.toUInt64 sizeLo.toUInt64 ehMagic.toUInt64 ehEntries.toUInt64 ehDepth.toUInt64

def inodeExtent (inodeBlockPa : UInt64) (inoOffsetBytes extIdx : UInt32) : BaseIO (Option ExtentEntry) := do
  let off := inoOffsetBytes.toUInt64
  let idx := extIdx.toUInt64
  if (off &&& 3) != 0 || off + 100 > ext4BlockSize || idx >= extMaxInlineEntries then return none
  let ehBase := inodeBlockPa + off + inoOffBlock
  let ehMagic   ← Hal.rd16LeMem (ehBase + 0)
  let ehEntries ← Hal.rd16LeMem (ehBase + 2)
  let ehDepth   ← Hal.rd16LeMem (ehBase + 6)
  if ehMagic.toUInt64 != extHeaderMagic || idx >= ehEntries.toUInt64 then return none
  let eOff := ehBase + extHeaderSize + (idx <<< 3) + (idx <<< 2)
  let w0 ← Hal.rd32LeMem (eOff + 0)
  let w1 ← Hal.rd32LeMem (eOff + 4)
  let w2 ← Hal.rd32LeMem (eOff + 8)
  return some (decodeExtentEntry ehDepth.toUInt64 w0.toUInt64 w1.toUInt64 w2.toUInt64)

def extentBlockHeader (extBlockPa : UInt64) : BaseIO (Option ExtentBlockHdr) := do
  let ehMagic ← Hal.rd16LeMem (extBlockPa + 0)
  if ehMagic.toUInt64 != extHeaderMagic then return none
  let ehEntries ← Hal.rd16LeMem (extBlockPa + 2)
  let ehMax     ← Hal.rd16LeMem (extBlockPa + 4)
  let ehDepth   ← Hal.rd16LeMem (extBlockPa + 6)
  return some { depth := ehDepth, max := ehMax, entries := ehEntries }

def extentBlockEntry (extBlockPa : UInt64) (extIdx : UInt32) : BaseIO (Option ExtentEntry) := do
  let idx := extIdx.toUInt64
  if idx >= extMaxBlockEntries then return none
  let ehMagic   ← Hal.rd16LeMem (extBlockPa + 0)
  let ehEntries ← Hal.rd16LeMem (extBlockPa + 2)
  let ehDepth   ← Hal.rd16LeMem (extBlockPa + 6)
  if ehMagic.toUInt64 != extHeaderMagic || idx >= ehEntries.toUInt64 then return none
  let relOff := extHeaderSize + (idx <<< 3) + (idx <<< 2)
  if relOff + extEntrySize > ext4BlockSize then return none
  let eOff := extBlockPa + relOff
  let w0 ← Hal.rd32LeMem (eOff + 0)
  let w1 ← Hal.rd32LeMem (eOff + 4)
  let w2 ← Hal.rd32LeMem (eOff + 8)
  return some (decodeExtentEntry ehDepth.toUInt64 w0.toUInt64 w1.toUInt64 w2.toUInt64)

private partial def matchAsciiNameLoop (memPa : UInt64) (utf : @& ByteArray) (idx : Nat) : BaseIO Bool := do
  if idx >= utf.size then return true
  let b ← Hal.rd8 (memPa + idx.toUInt64)
  let want := if h : idx < utf.size then utf[idx] else 0
  if b != want then return false
  matchAsciiNameLoop memPa utf (idx + 1)

private partial def dirFindEntryLoop (dirBlockPa pos fuel : UInt64) (utf : @& ByteArray) : BaseIO (Option DirHit) := do
  if fuel == 0 || pos + 8 > ext4BlockSize || (pos &&& 3) != 0 then return none
  let ino32    ← Hal.rd32LeMem (dirBlockPa + pos + 0)
  let recLen   ← Hal.rd16LeMem (dirBlockPa + pos + 4)
  let nameLen  ← Hal.rd8 (dirBlockPa + pos + 6)
  let fileType ← Hal.rd8 (dirBlockPa + pos + 7)
  let rLen64 := recLen.toUInt64
  let nLen64 := nameLen.toUInt64
  if rLen64 < 8 || (rLen64 &&& 3) != 0 || pos + rLen64 > ext4BlockSize then return none
  let ino := ino32.toUInt64
  if ino != 0 && nLen64 == utf.size.toUInt64 && pos + 8 + nLen64 <= ext4BlockSize then
    if ← matchAsciiNameLoop (dirBlockPa + pos + 8) utf 0 then
      return some (mkDirHit fileType.toUInt64 ino)
  dirFindEntryLoop dirBlockPa (pos + rLen64) (fuel - 1) utf

def dirFindEntry (dirBlockPa : UInt64) (targetName : String) : BaseIO (Option DirHit) := do
  let utf := targetName.toUTF8
  if utf.size == 0 || utf.size > 255 then return none
  dirFindEntryLoop dirBlockPa 0 512 utf

private partial def dirEntryAtLoop (dirBlockPa remIdx pos fuel : UInt64) : BaseIO (Option DirEntryMeta) := do
  if fuel == 0 || pos + 8 > ext4BlockSize || (pos &&& 3) != 0 then return none
  let ino32    ← Hal.rd32LeMem (dirBlockPa + pos + 0)
  let recLen   ← Hal.rd16LeMem (dirBlockPa + pos + 4)
  let nameLen  ← Hal.rd8 (dirBlockPa + pos + 6)
  let fileType ← Hal.rd8 (dirBlockPa + pos + 7)
  let rLen64 := recLen.toUInt64
  let nLen64 := nameLen.toUInt64
  if rLen64 < 8 || (rLen64 &&& 3) != 0 || pos + rLen64 > ext4BlockSize then return none
  let ino := ino32.toUInt64
  if ino != 0 && nLen64 > 0 && pos + 8 + nLen64 <= ext4BlockSize then
    if remIdx == 0 then
      return some (mkDirEntryMeta fileType.toUInt64 nLen64 (pos + 8) ino)
    else
      return ← dirEntryAtLoop dirBlockPa (remIdx - 1) (pos + rLen64) (fuel - 1)
  dirEntryAtLoop dirBlockPa remIdx (pos + rLen64) (fuel - 1)

def dirEntryAt (dirBlockPa : UInt64) (entryIdx : UInt32) : BaseIO (Option DirEntryMeta) :=
  dirEntryAtLoop dirBlockPa entryIdx.toUInt64 0 512

def dirReadEntryName (dirBlockPa nameByteOff nameLen : UInt64) : BaseIO (Option String) := do
  if nameLen == 0 || nameLen > 255 || nameByteOff + nameLen > ext4BlockSize then return none
  let bs ← Hal.readBytes (dirBlockPa + nameByteOff) nameLen.toUInt32
  return String.fromUTF8? bs

/-! ## 4. Full Extent Tree Lookup, Directory Traversal & Firmware File Finder -/

def readPartitionBlock (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba blkNum dstPa : UInt64) : BaseIO Bool := do
  if ramImgBase != 0 then
    Hal.memmove dstPa (ramImgBase + (blkNum <<< 12)) ext4BlockSize
    return true
  if isQemuVirt then return false
  let res ← Ufs.readBlock false arena 0 (partStartLba + blkNum)
  if (res >>> 32) != 1 then return false
  Hal.memmove dstPa (Ufs.arenaDataPa arena) ext4BlockSize
  return true

/-- Reads an inode summary and copies its 60-byte `i_block` extent root to `inoBlockOutPa`.
    Requires `workBlkPa` (4 KiB scratch). Returns an unboxed `InodeMeta` (`valid == false` on failure). -/
def loadInode (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : SuperInfo)
    (ino workBlkPa inoBlockOutPa : UInt64) : BaseIO InodeMeta := do
  if !sb.isValid || ino == 0 then return {}
  let groupIdx := inodeGroupIdx ino sb.inodesPerGroup
  let idxInGrp := inodeIndexInGroup ino sb.inodesPerGroup
  let gdtBlk := (1 : UInt64) + ((groupIdx * sb.descSize) >>> 12)
  let grpInBlk := ((groupIdx * sb.descSize) &&& 0xFFF) / sb.descSize
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba gdtBlk workBlkPa) then
    return {}
  let tblBlk ← gdtInodeTable workBlkPa grpInBlk.toUInt32 sb.descSize.toUInt32
  if tblBlk == 0 then return {}
  let blkInTbl := inodeBlockInTable idxInGrp sb.inodeSize
  let byteOff := inodeByteOffsetInBlock idxInGrp sb.inodeSize
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba (tblBlk + blkInTbl) workBlkPa) then
    return {}
  let info ← inodeInfo workBlkPa byteOff.toUInt32
  Hal.memmove inoBlockOutPa (workBlkPa + byteOff + inoOffBlock) 60
  return info

private partial def findLeafExtentLoop (extHdrPa idx count logicalBlk : UInt64) : BaseIO (Option (UInt64 × Bool)) := do
  if idx >= count then return none
  let eOff := extHdrPa + extHeaderSize + (idx <<< 3) + (idx <<< 2)
  let w0 ← Hal.rd32LeMem (eOff + 0)
  let w1 ← Hal.rd32LeMem (eOff + 4)
  let w2 ← Hal.rd32LeMem (eOff + 8)
  let ext := decodeExtentEntry 0 w0.toUInt64 w1.toUInt64 w2.toUInt64
  let lblk := ext.lblock.toUInt64
  let len  := ext.len.toUInt64
  if logicalBlk >= lblk && logicalBlk < lblk + len then
    let pblk := ext.pblock.toUInt64 + (logicalBlk - lblk)
    return some (pblk, ext.unwritten)
  findLeafExtentLoop extHdrPa (idx + 1) count logicalBlk

private partial def findIndexChildLoop (extHdrPa ehDepth idx count logicalBlk bestLeaf : UInt64) : BaseIO UInt64 := do
  if idx >= count then return bestLeaf
  let eOff := extHdrPa + extHeaderSize + (idx <<< 3) + (idx <<< 2)
  let w0 ← Hal.rd32LeMem (eOff + 0)
  let w1 ← Hal.rd32LeMem (eOff + 4)
  let w2 ← Hal.rd32LeMem (eOff + 8)
  let ext := decodeExtentEntry ehDepth w0.toUInt64 w1.toUInt64 w2.toUInt64
  let eiBlock := ext.lblock.toUInt64
  let eiLeaf  := ext.pblock.toUInt64
  if eiBlock <= logicalBlk then
    findIndexChildLoop extHdrPa ehDepth (idx + 1) count logicalBlk eiLeaf
  else
    return bestLeaf

private partial def walkExtentTreeLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba curHdrPa extWorkPa logicalBlk fuel : UInt64) (maxEntries : UInt64) :
    BaseIO (Option (UInt64 × Bool)) := do
  if fuel == 0 then return none
  let ehMagic   ← Hal.rd16LeMem (curHdrPa + 0)
  let ehEntries ← Hal.rd16LeMem (curHdrPa + 2)
  let ehDepth   ← Hal.rd16LeMem (curHdrPa + 6)
  if ehMagic.toUInt64 != extHeaderMagic then return none
  let cnt := if ehEntries.toUInt64 < maxEntries then ehEntries.toUInt64 else maxEntries
  if ehDepth.toUInt64 == 0 then
    findLeafExtentLoop curHdrPa 0 cnt logicalBlk
  else
    let childBlk ← findIndexChildLoop curHdrPa ehDepth.toUInt64 0 cnt logicalBlk 0
    if childBlk == 0 then return none
    if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba childBlk extWorkPa) then
      return none
    walkExtentTreeLoop isQemuVirt arena ramImgBase partStartLba extWorkPa extWorkPa logicalBlk (fuel - 1) extMaxBlockEntries

def lookupExtentBlock (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba inoBlockPa extWorkPa logicalBlk : UInt64) : BaseIO (Option (UInt64 × Bool)) :=
  walkExtentTreeLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa logicalBlk 6 extMaxInlineEntries

private partial def findLeafExtentRunLoop (extHdrPa idx count logicalBlk : UInt64) :
    BaseIO (Option (UInt64 × UInt64 × Bool)) := do
  if idx >= count then return none
  let eOff := extHdrPa + extHeaderSize + (idx <<< 3) + (idx <<< 2)
  let w0 ← Hal.rd32LeMem (eOff + 0)
  let w1 ← Hal.rd32LeMem (eOff + 4)
  let w2 ← Hal.rd32LeMem (eOff + 8)
  let ext := decodeExtentEntry 0 w0.toUInt64 w1.toUInt64 w2.toUInt64
  let lblk := ext.lblock.toUInt64
  let len  := ext.len.toUInt64
  if logicalBlk >= lblk && logicalBlk < lblk + len then
    let delta := logicalBlk - lblk
    let pblk := ext.pblock.toUInt64 + delta
    let runLen := len - delta
    return some (pblk, runLen, ext.unwritten)
  findLeafExtentRunLoop extHdrPa (idx + 1) count logicalBlk

private partial def walkExtentTreeRunLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba curHdrPa extWorkPa logicalBlk fuel maxEntries : UInt64) :
    BaseIO (Option (UInt64 × UInt64 × Bool)) := do
  if fuel == 0 then return none
  let ehMagic   ← Hal.rd16LeMem (curHdrPa + 0)
  let ehEntries ← Hal.rd16LeMem (curHdrPa + 2)
  let ehDepth   ← Hal.rd16LeMem (curHdrPa + 6)
  if ehMagic.toUInt64 != extHeaderMagic then return none
  let cnt := if ehEntries.toUInt64 < maxEntries then ehEntries.toUInt64 else maxEntries
  if ehDepth.toUInt64 == 0 then
    findLeafExtentRunLoop curHdrPa 0 cnt logicalBlk
  else
    let childBlk ← findIndexChildLoop curHdrPa ehDepth.toUInt64 0 cnt logicalBlk 0
    if childBlk == 0 then return none
    if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba childBlk extWorkPa) then
      return none
    walkExtentTreeRunLoop isQemuVirt arena ramImgBase partStartLba extWorkPa extWorkPa logicalBlk (fuel - 1) extMaxBlockEntries

def lookupExtentRun (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba inoBlockPa extWorkPa logicalBlk : UInt64) :
    BaseIO (Option (UInt64 × UInt64 × Bool)) :=
  walkExtentTreeRunLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa logicalBlk 6 extMaxInlineEntries

private partial def findInDirBlocksLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba inoBlockPa extWorkPa dirBlkPa : UInt64)
    (curLblk numBlks : UInt64) (utf : @& ByteArray) : BaseIO (Option (UInt64 × UInt64)) := do
  if curLblk >= numBlks then return none
  match ← lookupExtentBlock isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa curLblk with
  | some (pblk, false) =>
    if ← readPartitionBlock isQemuVirt arena ramImgBase partStartLba pblk dirBlkPa then
      if let some hit ← dirFindEntryLoop dirBlkPa 0 512 utf then
        return some (hit.fileType.toUInt64, hit.inode.toUInt64)
  | _ => pure ()
  findInDirBlocksLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa dirBlkPa (curLblk + 1) numBlks utf

/-- Resolves a `/`-separated path inside an Ext4 partition starting at root inode `2`.
    `workAreaPa` must provide `0x5000` (20 KiB) scratch memory.
    Returns `some (fileType, inodeNum)` on match. -/
private def splitSlashBytes (path : String) : List ByteArray := Id.run do
  let bs := path.toUTF8
  let mut parts : List ByteArray := []
  let mut cur : ByteArray := ByteArray.emptyWithCapacity 32
  for h : i in [:bs.size] do
    let b := bs[i]
    if b == 47 then
      if cur.size > 0 then
        parts := cur :: parts
        cur := ByteArray.emptyWithCapacity 32
    else
      cur := cur.push b
  if cur.size > 0 then
    parts := cur :: parts
  return parts.reverse

private partial def resolveComponentsLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : @& SuperInfo) (workAreaPa : UInt64)
    (curType curIno : UInt64) (parts : List ByteArray) : BaseIO (Option (UInt64 × UInt64)) := do
  match parts with
  | [] => return some (curType, curIno)
  | utf :: rest =>
    if utf.size == 0 || utf.size > 255 then return none
    let workBlkPa  := workAreaPa + 0x0000
    let extWorkPa  := workAreaPa + 0x1000
    let dirBlkPa   := workAreaPa + 0x2000
    let inoBlockPa := workAreaPa + 0x3000
    let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb curIno workBlkPa inoBlockPa
    if !info.valid || !info.isDir then return none -- not a directory
    let sizeLo := info.sizeLo.toUInt64
    let numBlks := (sizeLo + ext4BlockSize - 1) >>> 12
    match ← findInDirBlocksLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa dirBlkPa 0 numBlks utf with
    | none => return none
    | some (nextType, nextIno) =>
      resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa nextType nextIno rest

def resolvePathInode (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (path : String) (workAreaPa : UInt64) :
    BaseIO (Option (UInt64 × UInt64)) := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return none
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return none
  resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes path)

private partial def readInodeBlocksLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa dstPa : UInt64)
    (curLblk toRead : UInt64) : BaseIO Bool := do
  let doneBytes := curLblk <<< 12
  if doneBytes >= toRead then return true
  let rem := toRead - doneBytes
  let chunk := if rem < ext4BlockSize then rem else ext4BlockSize
  match ← lookupExtentBlock isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa curLblk with
  | some (pblk, false) =>
    if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba pblk tmpBlkPa) then
      return false
    Hal.memmove (dstPa + doneBytes) tmpBlkPa chunk
  | _ =>
    Hal.memzero (dstPa + doneBytes) chunk
  readInodeBlocksLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa dstPa (curLblk + 1) toRead

def readInodeBytes (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : SuperInfo)
    (ino dstPa maxBytes workAreaPa : UInt64) : BaseIO UInt64 := do
  let workBlkPa  := workAreaPa + 0x0000
  let extWorkPa  := workAreaPa + 0x1000
  let tmpBlkPa   := workAreaPa + 0x4000
  let inoBlockPa := workAreaPa + 0x3000
  let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa inoBlockPa
  if !info.valid then return 0
  let fileSize := info.sizeLo.toUInt64
  let toRead := if fileSize < maxBytes then fileSize else maxBytes
  if toRead == 0 then return 0
  let ok ← readInodeBlocksLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa dstPa 0 toRead
  if !ok then return 0
  return toRead

def findFirmwareFile (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (relPath : String)
    (dstPa maxBytes workAreaPa : UInt64) : BaseIO (UInt64 × UInt32) := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return (0, 0)
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return (0, 0)
  match ← resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes relPath) with
  | none => return (0, 0)
  | some (_, ino) =>
    let n ← readInodeBytes isQemuVirt arena ramImgBase partStartLba sb ino dstPa maxBytes workAreaPa
    if n < 16 then return (n, 0)
    let w0 ← Hal.rd32LeMem (dstPa + 0)
    let w1 ← Hal.rd32LeMem (dstPa + 4)
    let w2 ← Hal.rd32LeMem (dstPa + 8)
    let w3 ← Hal.rd32LeMem (dstPa + 12)
    return (n, checkFwMagic w0 w1 w2 w3)

private partial def tryFwPathsLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba dstPa maxBytes workAreaPa : UInt64)
    (paths : List String) : BaseIO (UInt64 × UInt32) := do
  match paths with
  | [] => return (0, 0)
  | p :: rest =>
    let (sz, magic) ← findFirmwareFile isQemuVirt arena ramImgBase partStartLba p dstPa maxBytes workAreaPa
    if sz > 0 then return (sz, magic)
    tryFwPathsLoop isQemuVirt arena ramImgBase partStartLba dstPa maxBytes workAreaPa rest

def findFirstBcmFirmware (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba dstPa maxBytes workAreaPa : UInt64) : BaseIO (UInt64 × UInt32) :=
  tryFwPathsLoop isQemuVirt arena ramImgBase partStartLba dstPa maxBytes workAreaPa
    [ "firmware/wifi/fw_bcmdhd_4390.bin",
      "etc/firmware/fw_bcmdhd_4390.bin",
      "firmware/fw_bcmdhd_4390.bin",
      "firmware/wifi/fw_bcmdhd.bin",
      "etc/firmware/fw_bcmdhd.bin" ]

structure WifiFwInfo where
  superOk  : Bool := false
  sb       : SuperInfo := {}
  descSz   : UInt64 := 0
  fwIno    : UInt64 := 0
  fwSize   : UInt64 := 0
  fwScore  : UInt64 := 0
  fwName   : String := ""
  calIno   : UInt64 := 0
  calSize  : UInt64 := 0
  calScore : UInt64 := 0
  calName  : String := ""
  clmIno   : UInt64 := 0
  clmSize  : UInt64 := 0
  clmScore : UInt64 := 0
  clmName  : String := ""

@[inline] private def asciiLowerByte (b : UInt8) : UInt8 :=
  if b >= 65 && b <= 90 then b + 32 else b

private def strContainsCi (hay needle : String) : Bool :=
  let h := hay.toUTF8
  let n := needle.toUTF8
  if n.size == 0 || n.size > h.size then false
  else Id.run do
    for i in [:h.size - n.size + 1] do
      let mut ok := true
      for j in [:n.size] do
        if asciiLowerByte (h.get! (i + j)) != asciiLowerByte (n.get! j) then
          ok := false
          break
      if ok then return true
    return false

private def scoreWifiEntry (name : String) (fileSz : UInt64) (isStallion : Bool) (acc : WifiFwInfo) : WifiFwInfo :=
  let isMfg := strContainsCi name "_mfg"
  let isApsta := strContainsCi name "apsta"
  let endsBin := name.endsWith ".bin"
  let hasFwBcm := strContainsCi name "fw_bcmdhd"
  let fwScoreCand : UInt64 :=
    if !isMfg && !isApsta && fileSz >= 131072 && fileSz <= 0x00380000 && (endsBin || hasFwBcm) then
      let s0 : UInt64 := 1
      let s1 :=
        if isStallion then
          s0 + (if strContainsCi name "4383" then 10 else 0) +
               (if hasFwBcm then 5 else 0) +
               (if name.length == 13 && hasFwBcm && endsBin then 6 else 0) +
               (if strContainsCi name "_c0" then 2 else if strContainsCi name "_b0" then 1 else 0)
        else
          s0 + (if strContainsCi name "4390" then 10 else 0) +
               (if strContainsCi name "_4390_b1" then 8 else 0) +
               (if hasFwBcm then 5 else 0) +
               (if endsBin then 2 else 0)
      s1
    else 0
  let acc' := if fwScoreCand > acc.fwScore then { acc with fwScore := fwScoreCand, fwSize := fileSz, fwName := name } else acc
  let hasCalExt := strContainsCi name ".cal"
  let hasBcmdhd := strContainsCi name "bcmdhd"
  let hasNvram := strContainsCi name "nvram"
  let endsTxt := name.endsWith ".txt"
  let calScoreCand : UInt64 :=
    if fileSz >= 64 && fileSz <= 65536 && (hasCalExt || (hasBcmdhd && endsTxt) || hasNvram) then
      (1 : UInt64) +
        (if isStallion && strContainsCi name "4383" then 10 else 0) +
        (if !isStallion && strContainsCi name "4390" then 10 else 0) +
        (if name.length == 10 && hasBcmdhd && hasCalExt then 8 else 0) +
        (if hasCalExt then 4 else 0) +
        (if hasBcmdhd then 2 else 0)
    else 0
  let acc1 := if calScoreCand > acc'.calScore then { acc' with calScore := calScoreCand, calSize := fileSz, calName := name } else acc'
  let hasClm := strContainsCi name "clm"
  let clmScoreCand : UInt64 :=
    if !isMfg && !isApsta && fileSz >= 1024 && fileSz <= 262144 && hasClm then
      (2 : UInt64) +
        (if isStallion && strContainsCi name "4383" then 10 else 0) +
        (if !isStallion && strContainsCi name "4390" then 10 else 0) +
        (if strContainsCi name "bcmdhd_clm" then 6 else 0)
    else 0
  if clmScoreCand > acc1.clmScore then { acc1 with clmScore := clmScoreCand, clmSize := fileSz, clmName := name } else acc1

private def isWifiCandidateName (name : String) : Bool :=
  let isMfg := strContainsCi name "_mfg"
  let isApsta := strContainsCi name "apsta"
  if isMfg || isApsta then false
  else
    strContainsCi name "bcmdhd" ||
    strContainsCi name "nvram" ||
    strContainsCi name "clm" ||
    strContainsCi name "4383" ||
    strContainsCi name "4390" ||
    strContainsCi name ".cal"

private def scanDirBlocks
    (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : @& SuperInfo)
    (dirInoBlkPa extWorkPa dirBlkPa workBlkPa fInoBlkPa : UInt64)
    (numBlks : UInt64) (isStallion : Bool) (acc0 : WifiFwInfo) : BaseIO WifiFwInfo := do
  let mut acc := acc0
  let mut curLblk : UInt64 := 0
  while curLblk < numBlks do
    match ← lookupExtentBlock isQemuVirt arena ramImgBase partStartLba dirInoBlkPa extWorkPa curLblk with
    | some (pblk, false) =>
      if ← readPartitionBlock isQemuVirt arena ramImgBase partStartLba pblk dirBlkPa then
        let mut idx : UInt32 := 0
        while idx < 256 do
          let some ent ← dirEntryAt dirBlkPa idx | break
          let ino := ent.inode.toUInt64
          let nOff := ent.nameByteOff.toUInt64
          let nLen := ent.nameLen.toUInt64
          let ftype := ent.fileType
          if (ftype == 1 || ftype == 0) && nLen > 0 then
            if let some name ← dirReadEntryName dirBlkPa nOff nLen then
              if isWifiCandidateName name then
                let fInfo ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa fInoBlkPa
                if fInfo.valid && !fInfo.isDir then
                  let fSz := fInfo.sizeLo.toUInt64
                  let prevFw := acc.fwScore
                  let prevCal := acc.calScore
                  let prevClm := acc.clmScore
                  let scored := scoreWifiEntry name fSz isStallion acc
                  acc := {
                    scored with
                    fwIno  := if scored.fwScore  > prevFw  then ino else acc.fwIno
                    calIno := if scored.calScore > prevCal then ino else acc.calIno
                    clmIno := if scored.clmScore > prevClm then ino else acc.clmIno
                  }
          idx := idx + 1
    | _ => pure ()
    curLblk := curLblk + 1
  return acc

private partial def tryScoredDirPaths
    (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : @& SuperInfo) (workAreaPa : UInt64)
    (isStallion : Bool) (paths : List String) (acc : WifiFwInfo) : BaseIO WifiFwInfo := do
  if acc.fwScore >= 16 && acc.calScore >= 10 && acc.clmScore >= 12 then
    return acc
  match paths with
  | [] => return acc
  | path :: rest =>
    let mut nextAcc := acc
    match ← resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes path) with
    | some (_, dirIno) =>
      let workBlkPa   := workAreaPa + 0x0000
      let extWorkPa   := workAreaPa + 0x1000
      let dirBlkPa    := workAreaPa + 0x2000
      let dirInoBlkPa := workAreaPa + 0x5000
      let fInoBlkPa   := workAreaPa + 0x6000
      let dInfo ← loadInode isQemuVirt arena ramImgBase partStartLba sb dirIno workBlkPa dirInoBlkPa
      if dInfo.valid && dInfo.isDir then
        let sizeLo := dInfo.sizeLo.toUInt64
        let numBlks := (sizeLo + ext4BlockSize - 1) >>> 12
        let capped := if numBlks <= 16 then numBlks else 16
        nextAcc ← scanDirBlocks isQemuVirt arena ramImgBase partStartLba sb dirInoBlkPa extWorkPa dirBlkPa workBlkPa fInoBlkPa capped isStallion nextAcc
    | none => pure ()
    tryScoredDirPaths isQemuVirt arena ramImgBase partStartLba sb workAreaPa isStallion rest nextAcc

/-- Scans standard Pixel `vendor_a` firmware directories cleanly (read-only) to find the highest-scoring
    Broadcom Wi-Fi firmware (`.bin`) & NVRAM (`.cal`/`.txt`) inodes. `workAreaPa` needs `0x7000` (28 KiB). -/
def findWifiFirmware (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba workAreaPa : UInt64) (isStallion : Bool) : BaseIO WifiFwInfo := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return {}
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return {}
  let baseInfo : WifiFwInfo := { superOk := true, sb := sb, descSz := sb.descSize }
  tryScoredDirPaths isQemuVirt arena ramImgBase partStartLba sb workAreaPa isStallion
    [ "firmware/wifi", "firmware/bcmdhd", "firmware", "etc/firmware", "etc/wifi" ] baseInfo

private partial def readRangeBlocksLoop
    (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa dstPa fileOff totalLen done : UInt64) : BaseIO UInt64 := do
  if done >= totalLen then return done
  if !isQemuVirt then Hal.wdtPet 30000
  let curOff := fileOff + done
  let lblk := curOff >>> 12
  let blkOff := curOff &&& 0xFFF
  let avail := ext4BlockSize - blkOff
  let rem := totalLen - done
  let take := if avail < rem then avail else rem
  match ← lookupExtentBlock isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa lblk with
  | some (pblk, false) =>
    if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba pblk tmpBlkPa) then
      return done
    Hal.memmove (dstPa + done) (tmpBlkPa + blkOff) take
  | _ =>
    Hal.memzero (dstPa + done) take
  readRangeBlocksLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa dstPa fileOff totalLen (done + take)

def readFileRange (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : SuperInfo)
    (ino fileOff len dstPa workAreaPa : UInt64) : BaseIO UInt64 := do
  if len == 0 then return 0
  let workBlkPa  := workAreaPa + 0x0000
  let extWorkPa  := workAreaPa + 0x1000
  let inoBlockPa := workAreaPa + 0x3000
  let tmpBlkPa   := workAreaPa + 0x4000
  let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa inoBlockPa
  if !info.valid then return 0
  let fileSize := info.sizeLo.toUInt64
  if fileOff >= fileSize then return 0
  let maxAvail := fileSize - fileOff
  let want := if len < maxAvail then len else maxAvail
  readRangeBlocksLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa dstPa fileOff want 0

private def collectDirBlocks
    (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : @& SuperInfo)
    (dirInoBlkPa extWorkPa dirBlkPa workBlkPa fInoBlkPa : UInt64)
    (numBlks : UInt64) (maxEntries : Nat) (needle : String) : BaseIO (List String) := do
  let maxCnt : UInt32 := maxEntries.toUInt32
  let mut acc : List String := []
  let mut cnt : UInt32 := 0
  let mut curLblk : UInt64 := 0
  while curLblk < numBlks && cnt < maxCnt do
    match ← lookupExtentBlock isQemuVirt arena ramImgBase partStartLba dirInoBlkPa extWorkPa curLblk with
    | some (pblk, false) =>
      if ← readPartitionBlock isQemuVirt arena ramImgBase partStartLba pblk dirBlkPa then
        let mut idx : UInt32 := 0
        while idx < 256 && cnt < maxCnt do
          let some ent ← dirEntryAt dirBlkPa idx | break
          let ino := ent.inode.toUInt64
          let nOff := ent.nameByteOff.toUInt64
          let nLen := ent.nameLen.toUInt64
          let ftype := ent.fileType
          if nLen > 0 then
            if let some name ← dirReadEntryName dirBlkPa nOff nLen then
              if name != "." && name != ".." && (needle == "" || strContainsCi name needle) then
                let fInfo ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa fInoBlkPa
                let isDir := (fInfo.valid && fInfo.isDir) || ftype == 2
                let fSz := fInfo.sizeLo.toUInt64
                let tag := if isDir then name ++ "/" else name ++ "(" ++ Nat.repr fSz.toNat ++ ")"
                acc := tag :: acc
                cnt := cnt + 1
          idx := idx + 1
    | _ => pure ()
    curLblk := curLblk + 1
  return acc

/-- Lists directory entries under `path` on a read-only Ext4 partition (`workAreaPa` >= `0x7000`). -/
def listDirSummary (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba workAreaPa : UInt64) (path : String)
    (maxEntries : Nat := 40) (needle : String := "") : BaseIO String := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return "<rd-err>"
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return "<bad-sb>"
  match ← resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes path) with
  | none => return "<none>"
  | some (_, dirIno) =>
    let extWorkPa   := workAreaPa + 0x1000
    let dirBlkPa    := workAreaPa + 0x2000
    let dirInoBlkPa := workAreaPa + 0x5000
    let fInoBlkPa   := workAreaPa + 0x6000
    let dInfo ← loadInode isQemuVirt arena ramImgBase partStartLba sb dirIno workBlkPa dirInoBlkPa
    if !dInfo.valid || !dInfo.isDir then return "<not-dir>"
    let sizeLo := dInfo.sizeLo.toUInt64
    let numBlks := (sizeLo + ext4BlockSize - 1) >>> 12
    let capped := if numBlks <= 16 then numBlks else 16
    let items ← collectDirBlocks isQemuVirt arena ramImgBase partStartLba sb dirInoBlkPa extWorkPa dirBlkPa workBlkPa fInoBlkPa capped maxEntries needle
    return String.intercalate "," items.reverse

private def loadInodeLp (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array Ufs.LpExtent) (sb : SuperInfo)
    (ino workBlkPa inoBlockOutPa : UInt64) : BaseIO InodeMeta := do
  if !sb.isValid || ino == 0 then return {}
  let groupIdx := inodeGroupIdx ino sb.inodesPerGroup
  let idxInGrp := inodeIndexInGroup ino sb.inodesPerGroup
  let gdtBlk := (1 : UInt64) + ((groupIdx * sb.descSize) >>> 12)
  let grpInBlk := ((groupIdx * sb.descSize) &&& 0xFFF) / sb.descSize
  if !(← Ufs.readLpLogicalBlock isQemuVirt arena superFirstLba exts gdtBlk workBlkPa) then
    return {}
  let tblBlk ← gdtInodeTable workBlkPa grpInBlk.toUInt32 sb.descSize.toUInt32
  if tblBlk == 0 then return {}
  let blkInTbl := inodeBlockInTable idxInGrp sb.inodeSize
  let byteOff := inodeByteOffsetInBlock idxInGrp sb.inodeSize
  if !(← Ufs.readLpLogicalBlock isQemuVirt arena superFirstLba exts (tblBlk + blkInTbl) workBlkPa) then
    return {}
  let info ← inodeInfo workBlkPa byteOff.toUInt32
  Hal.memmove inoBlockOutPa (workBlkPa + byteOff + inoOffBlock) 60
  return info

private partial def walkExtentTreeLpLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array Ufs.LpExtent)
    (curHdrPa extWorkPa logicalBlk fuel maxEntries : UInt64) : BaseIO (Option (UInt64 × Bool)) := do
  if fuel == 0 then return none
  let ehMagic   ← Hal.rd16LeMem (curHdrPa + 0)
  let ehEntries ← Hal.rd16LeMem (curHdrPa + 2)
  let ehDepth   ← Hal.rd16LeMem (curHdrPa + 6)
  if ehMagic.toUInt64 != extHeaderMagic then return none
  let cnt := if ehEntries.toUInt64 < maxEntries then ehEntries.toUInt64 else maxEntries
  if ehDepth.toUInt64 == 0 then
    findLeafExtentLoop curHdrPa 0 cnt logicalBlk
  else
    let childBlk ← findIndexChildLoop curHdrPa ehDepth.toUInt64 0 cnt logicalBlk 0
    if childBlk == 0 then return none
    if !(← Ufs.readLpLogicalBlock isQemuVirt arena superFirstLba exts childBlk extWorkPa) then
      return none
    walkExtentTreeLpLoop isQemuVirt arena superFirstLba exts extWorkPa extWorkPa logicalBlk (fuel - 1) extMaxBlockEntries

private partial def findInDirBlocksLpLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array Ufs.LpExtent)
    (inoBlockPa extWorkPa dirBlkPa curLblk numBlks : UInt64) (utf : @& ByteArray) :
    BaseIO (Option (UInt64 × UInt64)) := do
  if curLblk >= numBlks then return none
  match ← walkExtentTreeLpLoop isQemuVirt arena superFirstLba exts inoBlockPa extWorkPa curLblk 6 extMaxInlineEntries with
  | some (pblk, false) =>
    if ← Ufs.readLpLogicalBlock isQemuVirt arena superFirstLba exts pblk dirBlkPa then
      if let some hit ← dirFindEntryLoop dirBlkPa 0 512 utf then
        return some (hit.fileType.toUInt64, hit.inode.toUInt64)
  | _ => pure ()
  findInDirBlocksLpLoop isQemuVirt arena superFirstLba exts inoBlockPa extWorkPa dirBlkPa (curLblk + 1) numBlks utf

private partial def resolveComponentsLpLoop (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array Ufs.LpExtent) (sb : @& SuperInfo)
    (workAreaPa curType curIno : UInt64) (parts : List ByteArray) : BaseIO (Option (UInt64 × UInt64)) := do
  match parts with
  | [] => return some (curType, curIno)
  | utf :: rest =>
    if utf.size == 0 || utf.size > 255 then return none
    let workBlkPa  := workAreaPa + 0x0000
    let extWorkPa  := workAreaPa + 0x1000
    let dirBlkPa   := workAreaPa + 0x2000
    let inoBlockPa := workAreaPa + 0x3000
    let info ← loadInodeLp isQemuVirt arena superFirstLba exts sb curIno workBlkPa inoBlockPa
    if !info.valid || !info.isDir then return none
    let numBlks := (info.sizeLo.toUInt64 + ext4BlockSize - 1) >>> 12
    match ← findInDirBlocksLpLoop isQemuVirt arena superFirstLba exts inoBlockPa extWorkPa dirBlkPa 0 numBlks utf with
    | none => return none
    | some (nextType, nextIno) =>
      resolveComponentsLpLoop isQemuVirt arena superFirstLba exts sb workAreaPa nextType nextIno rest

private def collectDirBlocksLp (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array Ufs.LpExtent) (sb : @& SuperInfo)
    (dirInoBlkPa extWorkPa dirBlkPa workBlkPa fInoBlkPa numBlks : UInt64)
    (maxEntries : Nat) (needle : String) : BaseIO (List String) := do
  let maxCnt : UInt32 := maxEntries.toUInt32
  let mut acc : List String := []
  let mut cnt : UInt32 := 0
  let mut curLblk : UInt64 := 0
  while curLblk < numBlks && cnt < maxCnt do
    match ← walkExtentTreeLpLoop isQemuVirt arena superFirstLba exts dirInoBlkPa extWorkPa curLblk 6 extMaxInlineEntries with
    | some (pblk, false) =>
      if ← Ufs.readLpLogicalBlock isQemuVirt arena superFirstLba exts pblk dirBlkPa then
        let mut idx : UInt32 := 0
        while idx < 256 && cnt < maxCnt do
          let some ent ← dirEntryAt dirBlkPa idx | break
          let ino := ent.inode.toUInt64
          let nOff := ent.nameByteOff.toUInt64
          let nLen := ent.nameLen.toUInt64
          let ftype := ent.fileType
          if nLen > 0 then
            if let some name ← dirReadEntryName dirBlkPa nOff nLen then
              if name != "." && name != ".." && (needle == "" || strContainsCi name needle) then
                let fInfo ← loadInodeLp isQemuVirt arena superFirstLba exts sb ino workBlkPa fInoBlkPa
                let isDir := (fInfo.valid && fInfo.isDir) || ftype == 2
                let fSz := fInfo.sizeLo.toUInt64
                let tag := if isDir then name ++ "/" else name ++ "(" ++ Nat.repr fSz.toNat ++ ")"
                acc := tag :: acc
                cnt := cnt + 1
          idx := idx + 1
    | _ => pure ()
    curLblk := curLblk + 1
  return acc

/-- Lists directory entries under `path` on a read-only multi-extent `liblp` Ext4 partition
    (`workAreaPa` >= `0x7000`). Uses `Ufs.readLpLogicalBlock` with zero writes. -/
def listDirSummaryLp (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (superFirstLba : UInt64) (exts : @& Array Ufs.LpExtent)
    (workAreaPa : UInt64) (path : String)
    (maxEntries : Nat := 40) (needle : String := "") : BaseIO String := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← Ufs.readLpLogicalBlock isQemuVirt arena superFirstLba exts 0 workBlkPa) then
    return "<rd-err>"
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return "<bad-sb>"
  match ← resolveComponentsLpLoop isQemuVirt arena superFirstLba exts sb workAreaPa 2 2 (splitSlashBytes path) with
  | none => return "<none>"
  | some (_, dirIno) =>
    let extWorkPa   := workAreaPa + 0x1000
    let dirBlkPa    := workAreaPa + 0x2000
    let dirInoBlkPa := workAreaPa + 0x5000
    let fInoBlkPa   := workAreaPa + 0x6000
    let dInfo ← loadInodeLp isQemuVirt arena superFirstLba exts sb dirIno workBlkPa dirInoBlkPa
    if !dInfo.valid || !dInfo.isDir then return "<not-dir>"
    let numBlks := (dInfo.sizeLo.toUInt64 + ext4BlockSize - 1) >>> 12
    let capped := if numBlks <= 16 then numBlks else 16
    let items ← collectDirBlocksLp isQemuVirt arena superFirstLba exts sb dirInoBlkPa extWorkPa dirBlkPa workBlkPa fInoBlkPa capped maxEntries needle
    return String.intercalate "," items.reverse

/-- Reads up to `maxBytes` from `path` into `dstPa` (`workAreaPa` >= `0x7000`).
    Returns `some (fileSize, bytesRead)` if found. -/
def readPathHead (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba workAreaPa dstPa maxBytes : UInt64) (path : String) : BaseIO (Option (UInt64 × UInt64)) := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return none
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return none
  match ← resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes path) with
  | none => return none
  | some (_, ino) =>
    let inoBlkPa := workAreaPa + 0x3000
    let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa inoBlkPa
    if !info.valid || info.isDir then return none
    let fileSize := info.sizeLo.toUInt64
    let n ← readFileRange isQemuVirt arena ramImgBase partStartLba sb ino 0 maxBytes dstPa workAreaPa
    return some (fileSize, n)

private def isSafeDirectDmaSpan (pa bytes : UInt64) : Bool :=
  let noWrap := pa != 0 && (pa &&& 0xFFF) == 0 && pa + bytes > pa
  let disjEl2 := (pa + bytes <= 0x80000000) || (pa >= 0x82000000)
  let disjFb  := (pa + bytes <= 0xFA000000) || (pa >= 0xFC000000)
  noWrap && disjEl2 && disjFb

private partial def readContigRunLoop
    (arena : @& Hal.UfsDmaArena) (partStartLba stage256kPa : UInt64) (directDma : Bool)
    (dstPa done curPblk remRun : UInt64) : BaseIO (UInt64 × Bool) := do
  if remRun == 0 then return (done, true)
  Hal.wdtPet 30000
  let targetPa := dstPa + done
  if directDma && remRun >= 2 then
    let want128 := if remRun > 128 then (128 : UInt64) else remRun
    let bytes := want128 <<< 12
    if isSafeDirectDmaSpan targetPa bytes then
      let res ← Ufs.readBlocks false arena targetPa 0 (partStartLba + curPblk) want128
      if (res >>> 32) == 1 && ((res >>> 8) &&& 0xFF) == 0 && ((res >>> 16) &&& 0xFF) == 0 then
        return ← readContigRunLoop arena partStartLba stage256kPa true dstPa (done + bytes) (curPblk + want128) (remRun - want128)
      if stage256kPa == 0 then return (done, false)
  if stage256kPa != 0 && remRun >= 2 then
    let want64 := if remRun > 64 then (64 : UInt64) else remRun
    let bytes := want64 <<< 12
    let res ← Ufs.readBlocks false arena stage256kPa 0 (partStartLba + curPblk) want64
    if (res >>> 32) == 1 && ((res >>> 8) &&& 0xFF) == 0 && ((res >>> 16) &&& 0xFF) == 0 then
      Hal.memmove targetPa stage256kPa bytes
      return ← readContigRunLoop arena partStartLba stage256kPa false dstPa (done + bytes) (curPblk + want64) (remRun - want64)
    return (done, false)
  return (done, true)

private partial def readRangeFastLoop
    (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa : UInt64) (directDma : Bool)
    (dstPa fileOff totalLen done : UInt64) : BaseIO UInt64 := do
  if done >= totalLen then return done
  if !isQemuVirt then Hal.wdtPet 30000
  let curOff := fileOff + done
  let lblk := curOff >>> 12
  let blkOff := curOff &&& 0xFFF
  let avail := ext4BlockSize - blkOff
  let rem := totalLen - done
  match ← lookupExtentRun isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa lblk with
  | some (pblk, runLen, false) =>
    if ramImgBase != 0 && blkOff == 0 then
      let runBytes := runLen <<< 12
      let take := if runBytes < rem then runBytes else rem
      Hal.memmove (dstPa + done) (ramImgBase + (pblk <<< 12)) take
      readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa directDma dstPa fileOff totalLen (done + take)
    else
      let maxBlocks := rem >>> 12
      if !isQemuVirt && ramImgBase == 0 && (directDma || stage256kPa != 0) && blkOff == 0 && maxBlocks >= 2 && runLen >= 2 then
        let runBlocks := if runLen < maxBlocks then runLen else maxBlocks
        let (done', ok) ← readContigRunLoop arena partStartLba stage256kPa directDma dstPa done pblk runBlocks
        if !ok then return done'
        if done' > done then
          return ← readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa directDma dstPa fileOff totalLen done'
      let take := if avail < rem then avail else rem
      if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba pblk tmpBlkPa) then
        return done
      Hal.memmove (dstPa + done) (tmpBlkPa + blkOff) take
      readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa directDma dstPa fileOff totalLen (done + take)
  | _ =>
    let take := if avail < rem then avail else rem
    Hal.memzero (dstPa + done) take
    readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa directDma dstPa fileOff totalLen (done + take)

/-- Reads up to `maxBytes` starting at `fileOff` from `path` into `dstPa`.
    When `stage256kPa != 0` (must be 4 KiB-aligned inside the S2MPU UFS window, >= 256 KiB),
    uses multi-block `Ufs.readBlocks` up to 64 blocks (256 KiB) per UPIU. -/
def readPathSliceFast (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba workAreaPa stage256kPa dstPa fileOff maxBytes : UInt64)
    (path : String) : BaseIO (Option (UInt64 × UInt64)) := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return none
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return none
  match ← resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes path) with
  | none => return none
  | some (_, ino) =>
    let extWorkPa  := workAreaPa + 0x1000
    let inoBlockPa := workAreaPa + 0x3000
    let tmpBlkPa   := workAreaPa + 0x4000
    let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa inoBlockPa
    if !info.valid || info.isDir then return none
    let fileSize := info.sizeLo.toUInt64
    if fileOff >= fileSize || maxBytes == 0 then return some (fileSize, 0)
    let avail := fileSize - fileOff
    let want := if maxBytes < avail then maxBytes else avail
    let n ← readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa false dstPa fileOff want 0
    return some (fileSize, n)

/-- Pre-loads `ino` into `workAreaPa + 0x3000` so subsequent `readLoadedInodeSliceFast` calls stream
    large files (e.g. `modem.bin` 82 MiB `MAIN`) without re-walking directories or re-reading the inode. -/
def prepareInodeFast (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba : UInt64) (sb : SuperInfo) (ino workAreaPa : UInt64) : BaseIO (Option UInt64) := do
  let workBlkPa  := workAreaPa + 0x0000
  let inoBlockPa := workAreaPa + 0x3000
  let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa inoBlockPa
  if !info.valid || info.isDir then return none
  return some info.sizeLo.toUInt64

/-- Streams `[fileOff .. fileOff + maxBytes)` from an inode pre-loaded by `prepareInodeFast`. -/
def readLoadedInodeSliceFast (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba workAreaPa stage256kPa dstPa fileOff maxBytes : UInt64) : BaseIO UInt64 :=
  let extWorkPa  := workAreaPa + 0x1000
  let inoBlockPa := workAreaPa + 0x3000
  let tmpBlkPa   := workAreaPa + 0x4000
  readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa false dstPa fileOff maxBytes 0

/-- Single-walk split reader for large firmware files (e.g. `aoc.bin` 4 KiB header + body):
    resolves `path` once, reads `[0..hdrLen)` to `hdrDstPa`, and if `fileSize` passes `maxTotalSize`
    reads `[hdrLen..fileSize)` into `bodyDstPa` via direct 128-block (512 KiB) UFS DMA (with
    `stage256kPa` fallback for unaligned/partial tails). Returns `some (fileSize, hdrRead, bodyRead)`. -/
def readPathPairFast (isQemuVirt : Bool) (arena : @& Hal.UfsDmaArena)
    (ramImgBase partStartLba workAreaPa stage256kPa hdrDstPa hdrLen bodyDstPa maxTotalSize : UInt64)
    (path : String) : BaseIO (Option (UInt64 × UInt64 × UInt64)) := do
  let workBlkPa := workAreaPa + 0x0000
  if !(← readPartitionBlock isQemuVirt arena ramImgBase partStartLba 0 workBlkPa) then
    return none
  let sb ← parseSuperInfo workBlkPa
  if !sb.isValid then return none
  match ← resolveComponentsLoop isQemuVirt arena ramImgBase partStartLba sb workAreaPa 2 2 (splitSlashBytes path) with
  | none => return none
  | some (_, ino) =>
    let extWorkPa  := workAreaPa + 0x1000
    let inoBlockPa := workAreaPa + 0x3000
    let tmpBlkPa   := workAreaPa + 0x4000
    let info ← loadInode isQemuVirt arena ramImgBase partStartLba sb ino workBlkPa inoBlockPa
    if !info.valid || info.isDir then return none
    let fileSize := info.sizeLo.toUInt64
    if fileSize < hdrLen || fileSize > maxTotalSize then
      return some (fileSize, 0, 0)
    let hRead ← readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa false hdrDstPa 0 hdrLen 0
    if hRead < hdrLen then
      return some (fileSize, hRead, 0)
    let bodySz := fileSize - hdrLen
    if bodySz == 0 then
      return some (fileSize, hRead, 0)
    let bRead ← readRangeFastLoop isQemuVirt arena ramImgBase partStartLba inoBlockPa extWorkPa tmpBlkPa stage256kPa true bodyDstPa hdrLen bodySz 0
    return some (fileSize, hRead, bRead)

/-! ## 5. QEMU & Hardware Self-Test (`Ext4.selfTestUfsExt4`) -/

private def writeAsciiBytes (pa : UInt64) (s : String) : BaseIO Unit := do
  let utf := s.toUTF8
  for i in [:utf.size] do
    let b := if h : i < utf.size then utf[i] else 0
    Hal.wr8 (pa + i.toUInt64) b

private def writeUtf16Ascii (pa : UInt64) (s : String) : BaseIO Unit := do
  let utf := s.toUTF8
  for i in [:utf.size] do
    let b := if h : i < utf.size then utf[i] else 0
    Hal.wr16LeMem (pa + (i * 2).toUInt64) b.toUInt16

private def writeDirEnt (blkPa off ino recLen : UInt64) (fileType : UInt8) (name : String) : BaseIO Unit := do
  let utf := name.toUTF8
  Hal.wr32LeMem (blkPa + off + 0) ino.toUInt32
  Hal.wr16LeMem (blkPa + off + 4) recLen.toUInt16
  Hal.wr8 (blkPa + off + 6) utf.size.toUInt8
  Hal.wr8 (blkPa + off + 7) fileType
  writeAsciiBytes (blkPa + off + 8) name

private def buildSyntheticExt4Image (imgBase : UInt64) : BaseIO Unit := do
  -- 10 x 4 KiB blocks = 40 KiB synthetic Ext4 image
  Hal.memzero imgBase (10 * ext4BlockSize)

  -- Block 0 (+0x400): ext4_super_block
  let sb := imgBase + ext4SuperOff
  Hal.wr32LeMem (sb + sbOffLogBlkSize) 2
  Hal.wr32LeMem (sb + sbOffInodesPerGrp) 64
  Hal.wr16LeMem (sb + sbOffMagic) 0xEF53
  Hal.wr16LeMem (sb + sbOffInodeSize) 256
  Hal.wr32LeMem (sb + sbOffFeatIncompat) 0x0080
  Hal.wr16LeMem (sb + 254) 64

  -- Block 1: 64-byte GDT entry 0 -> bg_inode_table = block 2
  let gdt := imgBase + ext4BlockSize
  Hal.wr32LeMem (gdt + gdtOffInodeTblLo) 2
  Hal.wr32LeMem (gdt + gdtOffInodeTblHi) 0

  -- Block 2: Inode Table (inodeSize = 256)
  let tbl := imgBase + 2 * ext4BlockSize
  -- Inode 2: root '/' (S_IFDIR = 0x41ED), inline extent -> block 3
  let ino2 := tbl + 1 * 256
  Hal.wr16LeMem (ino2 + inoOffMode) 0x41ED
  Hal.wr32LeMem (ino2 + inoOffSizeLo) 4096
  Hal.wr16LeMem (ino2 + inoOffBlock + 0) 0xF30A
  Hal.wr16LeMem (ino2 + inoOffBlock + 2) 1
  Hal.wr16LeMem (ino2 + inoOffBlock + 4) 4
  Hal.wr16LeMem (ino2 + inoOffBlock + 6) 0
  Hal.wr32LeMem (ino2 + inoOffBlock + 12) 0
  Hal.wr32LeMem (ino2 + inoOffBlock + 16) 1
  Hal.wr32LeMem (ino2 + inoOffBlock + 20) 3

  -- Inode 3: 'etc' dir, inline extent -> block 4
  let ino3 := tbl + 2 * 256
  Hal.wr16LeMem (ino3 + inoOffMode) 0x41ED
  Hal.wr32LeMem (ino3 + inoOffSizeLo) 4096
  Hal.wr16LeMem (ino3 + inoOffBlock + 0) 0xF30A
  Hal.wr16LeMem (ino3 + inoOffBlock + 2) 1
  Hal.wr16LeMem (ino3 + inoOffBlock + 4) 4
  Hal.wr16LeMem (ino3 + inoOffBlock + 6) 0
  Hal.wr32LeMem (ino3 + inoOffBlock + 12) 0
  Hal.wr32LeMem (ino3 + inoOffBlock + 16) 1
  Hal.wr32LeMem (ino3 + inoOffBlock + 20) 4

  -- Inode 4: 'firmware' dir, inline extent -> block 5
  let ino4 := tbl + 3 * 256
  Hal.wr16LeMem (ino4 + inoOffMode) 0x41ED
  Hal.wr32LeMem (ino4 + inoOffSizeLo) 4096
  Hal.wr16LeMem (ino4 + inoOffBlock + 0) 0xF30A
  Hal.wr16LeMem (ino4 + inoOffBlock + 2) 1
  Hal.wr16LeMem (ino4 + inoOffBlock + 4) 4
  Hal.wr16LeMem (ino4 + inoOffBlock + 6) 0
  Hal.wr32LeMem (ino4 + inoOffBlock + 12) 0
  Hal.wr32LeMem (ino4 + inoOffBlock + 16) 1
  Hal.wr32LeMem (ino4 + inoOffBlock + 20) 5

  -- Inode 5: 'fw_bcmdhd_4390.bin' (S_IFREG = 0x81A4), size = 4104, depth-1 index -> block 6
  let ino5 := tbl + 4 * 256
  Hal.wr16LeMem (ino5 + inoOffMode) 0x81A4
  Hal.wr32LeMem (ino5 + inoOffSizeLo) 4104
  Hal.wr16LeMem (ino5 + inoOffBlock + 0) 0xF30A
  Hal.wr16LeMem (ino5 + inoOffBlock + 2) 1
  Hal.wr16LeMem (ino5 + inoOffBlock + 4) 4
  Hal.wr16LeMem (ino5 + inoOffBlock + 6) 1
  Hal.wr32LeMem (ino5 + inoOffBlock + 12) 0 -- ei_block
  Hal.wr32LeMem (ino5 + inoOffBlock + 16) 6 -- ei_leaf_lo
  Hal.wr32LeMem (ino5 + inoOffBlock + 20) 0

  -- Block 3: '/' directory entries
  let blk3 := imgBase + 3 * ext4BlockSize
  writeDirEnt blk3 0  2 12 2 "."
  writeDirEnt blk3 12 2 12 2 ".."
  writeDirEnt blk3 24 3 4072 2 "etc"

  -- Block 4: '/etc' directory entries
  let blk4 := imgBase + 4 * ext4BlockSize
  writeDirEnt blk4 0  3 12 2 "."
  writeDirEnt blk4 12 4 4084 2 "firmware"

  -- Block 5: '/etc/firmware' directory entries (includes deleted ino=0 entry + target file)
  let blk5 := imgBase + 5 * ext4BlockSize
  writeDirEnt blk5 0  0 20 1 "bcmdhd.cal"
  writeDirEnt blk5 20 5 4076 1 "fw_bcmdhd_4390.bin"

  -- Block 6: External depth-0 extent leaf block for Inode 5 (2 entries -> blocks 7, 8)
  let blk6 := imgBase + 6 * ext4BlockSize
  Hal.wr16LeMem (blk6 + 0) 0xF30A
  Hal.wr16LeMem (blk6 + 2) 2
  Hal.wr16LeMem (blk6 + 4) 340
  Hal.wr16LeMem (blk6 + 6) 0
  Hal.wr32LeMem (blk6 + 12) 0
  Hal.wr32LeMem (blk6 + 16) 1
  Hal.wr32LeMem (blk6 + 20) 7
  Hal.wr32LeMem (blk6 + 24) 1
  Hal.wr32LeMem (blk6 + 28) 1
  Hal.wr32LeMem (blk6 + 32) 8

  -- Block 7 & Block 8: Firmware payload blocks
  let blk7 := imgBase + 7 * ext4BlockSize
  Hal.wr32LeMem (blk7 + 0) 0xEA000018
  Hal.wr32LeMem (blk7 + 4) 0x4390BEEF
  Hal.wr32LeMem (blk7 + 4092) 0xCAFE0001

  let blk8 := imgBase + 8 * ext4BlockSize
  Hal.wr32LeMem (blk8 + 0) 0x30524448 -- "HDR0"
  Hal.wr32LeMem (blk8 + 4) 0xDEADBEEF

def selfTestUfsExt4 (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. UFS DMA Arena UPIU / UTRD / SCSI READ(10) / GPT framing tests
  let arena := Hal.mintQemuUfsDmaArena ()
  let ufsArenaBase := arena.dmaBase
  Hal.memzero ufsArenaBase Ufs.arenaTotalSize

  Ufs.stageNopOutUpiu arena
  let nopDw0 ← Hal.rd32LeMem (arena.dmaBase + arena.utrlOff + 0x00)
  let nopDw6 ← Hal.rd32LeMem (arena.dmaBase + arena.utrlOff + 0x18)
  let nopDw7 ← Hal.rd32LeMem (arena.dmaBase + arena.utrlOff + 0x1C)
  let nopOk := nopDw0 == Ufs.utrdDw0NopOut && nopDw6 == Ufs.utrdDw6Rsp && nopDw7 == Ufs.utrdDw7Prdt0

  Ufs.stageReadAttrUpiu arena 0x0A
  let attrCmd0 ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x00)
  let attrCmd1 ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x04)
  let attrCmd3 ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x0C)
  let attrOk := attrCmd0 == Ufs.queryReqUpiuDw0 && attrCmd1 == Ufs.queryFuncStdRead && attrCmd3 == 0x00000A03

  let dataPa := Ufs.arenaDataPa arena
  let stagedRead ← Ufs.stageRead10Upiu arena dataPa 0 0x0E85E6 1
  let r10Dw0   ← Hal.rd32LeMem (arena.dmaBase + arena.utrlOff + 0x00)
  let r10Dw7   ← Hal.rd32LeMem (arena.dmaBase + arena.utrlOff + 0x1C)
  let r10Cmd0  ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x00)
  let r10Cmd3  ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x0C)
  let r10Cmd4  ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x10)
  let r10Cmd5  ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x14)
  let r10Cmd6  ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x18)
  let r10Prdt3 ← Hal.rd32LeMem (Ufs.arenaPrdtPa arena + 0x0C)
  let read10Ok :=
    stagedRead && r10Dw0 == Ufs.utrdDw0Read10 && r10Dw7 == Ufs.utrdDw7Prdt1 &&
    r10Cmd0 == 0x00004001 && r10Cmd3 == Ufs.ufsBlockSizeBe &&
    r10Cmd4 == 0x0E000028 && r10Cmd5 == 0x0000E685 &&
    r10Cmd6 == 0x00000001 && r10Prdt3 == Ufs.prdtDbc4096

  -- Verify guarded WRITE(10) UPIU staging & read-before-write flash safety checks
  Hal.memzero dataPa Ufs.ufsBlockSize
  let rbwZeroOk ← Ufs.isExistingBlockSafeForNv1 dataPa
  Hal.wr64LeMem dataPa 0x4142434445464748
  let rbwJunkRefused := !(← Ufs.isExistingBlockSafeForNv1 dataPa)
  Hal.wr64LeMem dataPa Ufs.siloNv1Magic
  let rbwNv1Ok ← Ufs.isExistingBlockSafeForNv1 dataPa
  let stagedWrite ← Ufs.stageWrite10Upiu arena dataPa 0 36868
  let w10Dw0 ← Hal.rd32LeMem (arena.dmaBase + arena.utrlOff + 0x00)
  let w10Cmd0 ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x00)
  let w10Cmd4 ← Hal.rd32LeMem (Ufs.arenaCmdPa arena + 0x10)
  let writeGuardOk :=
    rbwZeroOk && rbwJunkRefused && rbwNv1Ok && stagedWrite &&
    w10Dw0 == Ufs.utrdDw0Write10 && w10Cmd0 == 0x00002001 && (w10Cmd4 &&& 0xFF) == 0x2A &&
    !(← Ufs.stageWrite10Upiu arena dataPa 0 1) && !(← Ufs.stageWrite10Upiu arena dataPa 1 36868)

  -- Verify QEMU MMIO-gated paths return cleanly
  let qemuCaps ← Ufs.probeCaps true
  let qemuDme  ← Ufs.dmeGet true 0x1568 0
  let qemuWake ← Ufs.ufsWakeAndLinkup true
  let qemuRd   ← Ufs.readBlock true arena 0 1
  let mmioGateOk := writeGuardOk && qemuCaps == 0 && qemuDme == 0 && qemuWake == 0 && qemuRd == 0

  -- Synthetic GPT Header + Entry table in RAM
  let gptHdrPa := scratchBase + 0x00104000
  let gptEntPa := scratchBase + 0x00105000
  Hal.memzero gptHdrPa 4096
  Hal.memzero gptEntPa 4096
  Hal.wr64LeMem (gptHdrPa + 0x00) Ufs.gptMagic
  Hal.wr64LeMem (gptHdrPa + Ufs.gptPartEntLbaOff) 2
  Hal.wr32LeMem (gptHdrPa + Ufs.gptNumEntOff) 4
  Hal.wr32LeMem (gptHdrPa + Ufs.gptEntSizeOff) 128
  -- Entry 1 at +128: "vendor_a"
  let venEnt := gptEntPa + 128
  Hal.wr64LeMem (venEnt + 0x00) 0x1122334455667788
  Hal.wr64LeMem (venEnt + 0x08) 0x99AABBCCDDEEFF00
  Hal.wr64LeMem (venEnt + 0x20) 0x0E85E6
  Hal.wr64LeMem (venEnt + 0x28) 0x1242E5
  writeUtf16Ascii (venEnt + 0x38) "vendor_a"

  let gptHdrRes ← Ufs.parseGptHeader gptHdrPa
  let gptPart ← Ufs.findGptEntryInBlock gptEntPa 4 128 "vendor_a"
  let gptOk :=
    (gptHdrRes >>> 32) == 1 && (gptHdrRes &&& 0xFFFFFFFF) == 4 &&
    gptPart == some (0x0E85E6, 0x1242E5)

  -- 2. Synthetic in-RAM Ext4 image + full extent/dir/firmware traversal
  let ext4ImgBase := scratchBase + 0x00110000
  let workAreaPa  := scratchBase + 0x00130000
  let fwDstPa     := scratchBase + 0x00140000
  Hal.memzero workAreaPa 0x5000
  Hal.memzero fwDstPa 0x3000
  buildSyntheticExt4Image ext4ImgBase

  let sb ← parseSuperInfo ext4ImgBase
  let sbOk := sb.isValid && sb.inodesPerGroup == 64 && sb.inodeSize == 256 && sb.descSize == 64
  let resolved ← resolvePathInode true arena ext4ImgBase 0 "etc/firmware/fw_bcmdhd_4390.bin" workAreaPa
  let (fwSz, fwMagic) ← findFirstBcmFirmware true arena ext4ImgBase 0 fwDstPa 8192 workAreaPa
  let fwW0 ← Hal.rd32LeMem (fwDstPa + 0)
  let fwW1 ← Hal.rd32LeMem (fwDstPa + 4)
  let fwEndBlk0 ← Hal.rd32LeMem (fwDstPa + 4092)
  let fwBlk1W0  ← Hal.rd32LeMem (fwDstPa + 4096)
  let fwBlk1W1  ← Hal.rd32LeMem (fwDstPa + 4100)

  let blk5 := ext4ImgBase + 5 * ext4BlockSize
  let entAt? ← dirEntryAt blk5 0
  let entName ← match entAt? with
    | some ent => dirReadEntryName blk5 ent.nameByteOff.toUInt64 ent.nameLen.toUInt64
    | none => pure none

  let pairHdrPa  := scratchBase + 0x00144000
  let pairBodyPa := scratchBase + 0x00146000
  Hal.memzero pairHdrPa 4096
  Hal.memzero pairBodyPa 4096
  let pairRes ← readPathPairFast true arena ext4ImgBase 0 workAreaPa 0 pairHdrPa 4096 pairBodyPa 8192 "etc/firmware/fw_bcmdhd_4390.bin"
  let pHdrW0  ← Hal.rd32LeMem (pairHdrPa + 0)
  let pBodyW0 ← Hal.rd32LeMem (pairBodyPa + 0)
  let pBodyW1 ← Hal.rd32LeMem (pairBodyPa + 4)

  let ext4Ok :=
    sbOk &&
    resolved == some (1, 5) &&
    fwSz == 4104 &&
    fwMagic == fwMagicArmVec.toUInt32 &&
    fwW0 == 0xEA000018 && fwW1 == 0x4390BEEF &&
    fwEndBlk0 == 0xCAFE0001 &&
    fwBlk1W0 == 0x30524448 && fwBlk1W1 == 0xDEADBEEF &&
    pairRes == some (4104, 4096, 8) &&
    pHdrW0 == 0xEA000018 && pBodyW0 == 0x30524448 && pBodyW1 == 0xDEADBEEF &&
    entAt?.isSome && entName == some "fw_bcmdhd_4390.bin"

  -- Verify Stage 5 UFS Auto-Hibern8 opcodes & state machine
  Ufs.setAutoHibern8Enabled false
  let ah8Dis ← Ufs.enterSleepHibern8 true
  Ufs.setAutoHibern8Enabled true
  let ah8En ← Ufs.enterSleepHibern8 true
  let ah8In ← Ufs.isInSleepHibern8
  let ah8Ex ← Ufs.exitSleepHibern8 true
  let ah8Out := !(← Ufs.isInSleepHibern8)
  Ufs.setAutoHibern8Enabled false
  let stage5Ok := !ah8Dis && ah8En && ah8In && ah8Ex && ah8Out &&
    Ufs.uicCmdDmeLinkStartup == 0x16 && Ufs.uicCmdDmeH8Enter == 0x17 && Ufs.uicCmdDmeH8Exit == 0x18 &&
    Ufs.ahit1MsVal == 0x080A && Ufs.clkstopAllMask == 0x17 && Ufs.forceHcsEnAllMask == 0x0DE0

  let ok := nopOk && attrOk && read10Ok && mmioGateOk && gptOk && ext4Ok && stage5Ok
  Console.puts scratchBase "QEMU Ufs/Ext4   : "
  if ok then Console.println scratchBase "PASS (UPIU/GPT/Ext4-extent/dir)"
  else Console.println scratchBase "FAIL"
  return ok

end Ext4

end SiloEl2
