import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Ufs
import SiloEl2.Vault

/-! # SiloEl2.VaultStore — Multi-App Namespaced `klog` Encrypted Storage & 256-Bit Wrapping

Manages LUN0 `klog` (`4096` x 4 KiB blocks via `Ufs.writeNv1BlockGuarded`):
  - Legacy `SNVC` slots `0..1` are strictly preserved (never overwritten by `VaultStore`).
  - Slots `2..3` hold the A/B double-buffered encrypted `SVDR` directory block.
  - Slots `4..4095` hold per-`appId` A/B double-buffered encrypted `SVSB` data slabs (`SILO_NV1` v2).
  - Every `SILO_NV1` v2 block uses a 256-bit BLAKE3-KDF key derived from Vault PIN + LUN0 GPT DiskGUID
    (+ optional Trusty KEK), with per-`appId` 256-bit subkeys via `Vault.deriveSubKey256`.
  - All entries are strictly keyed by `(appId, namespace, key)` with `keychain` and `wrappedKey` kinds.
-/

namespace SiloEl2

namespace VaultStore

def klogTotalSlots   : UInt64 := 4096
def legacySnvcSlots  : UInt64 := 2     -- slots 0..1 reserved for NvConfig SNVC
def dirSlotA         : UInt64 := 2
def dirSlotB         : UInt64 := 3
def firstDataSlot    : UInt64 := 4

private def dirMagic : UInt32 := 0x52445653 -- "SVDR" LE
private def slabMagic : UInt32 := 0x42535653 -- "SVSB" LE
private def storeFormatVer : UInt16 := 1

private def domDirKey : UInt64 := 0x5249445F54535653 -- "SVST_DIR"
private def domAppKey : UInt64 := 0x5050415F54535653 -- "SVST_APP"

private def domHwKekPresent : UInt64 := 0x4B454B57485F5356 -- "SV_HWKEK"
private def domHwKekAbsent  : UInt64 := 0x4B4F4E57485F5356 -- "SV_HWNOK"
private def domHwSealSub    : UInt64 := 0x4C5357485F325653 -- "SV2_HWSL"
private def hwSealMagic     : UInt32 := 0x53485653         -- "SVHS" LE
private def hwSealVer       : UInt16 := 1
private def hwSealHdrBytes  : Nat    := 16
private def hwSealTagBytes  : Nat    := 32
private def hwSealMaxPt     : Nat    := 3752               -- 16 + 3752 + 32 = 3800 <= slab entry max

/-- Reserved EL2-only `appId` for the hypervisor's Bitcoin wallet (`"__el2.btc"`). -/
def el2BtcAppId : String := "__el2.btc"

/-- Returns `true` for EL2-only reserved `appId`s (`"__el2.btc"` or any `"__el2."`-prefixed slab)
    that external guest HVC / general `VaultStore` callers must never read, write, list, or delete. -/
def isReservedEl2AppId (appId : String) : Bool :=
  appId == el2BtcAppId || appId.startsWith "__el2."

inductive EntryKind where
  | keychain
  | wrappedKey
  deriving Inhabited

def EntryKind.toUInt8 : EntryKind → UInt8
  | .keychain   => 0
  | .wrappedKey => 1

instance : BEq EntryKind where
  beq a b := a.toUInt8 == b.toUInt8

def EntryKind.ofUInt8? : UInt8 → Option EntryKind
  | 0 => some .keychain
  | 1 => some .wrappedKey
  | _ => none

inductive StoreErr where
  | locked
  | badArg
  | notFound
  | wrongKind
  | ioError
  | full
  | corrupt
  deriving Inhabited

def StoreErr.toUInt8 : StoreErr → UInt8
  | .locked    => 0
  | .badArg    => 1
  | .notFound  => 2
  | .wrongKind => 3
  | .ioError   => 4
  | .full      => 5
  | .corrupt   => 6

instance : BEq StoreErr where
  beq a b := a.toUInt8 == b.toUInt8

structure Entry where
  appId : String := ""
  ns    : String := ""
  key   : String := ""
  kind  : EntryKind := .keychain
  value : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

structure SlabDesc where
  appId   : String := ""
  slabIdx : UInt16 := 0
  slotA   : UInt16 := 0
  slotB   : UInt16 := 0
  seq     : UInt32 := 0
  active  : UInt8  := 1 -- 0 = slotA newest, 1 = slotB newest
  deriving Inhabited

structure Directory where
  dirSeq       : UInt32 := 0
  activeDir    : UInt8  := 1   -- last written dir slot (0 = A, 1 = B)
  nextFreeSlot : UInt16 := firstDataSlot.toUInt16
  slabs        : List SlabDesc := []
  deriving Inhabited

inductive Backend where
  | ufs (arena : Hal.UfsDmaArena)
  | ram (slotsRef : IO.Ref (List (UInt64 × ByteArray)))

structure Store where
  backend  : Backend
  unlocked : Bool := false
  mk0      : UInt64 := 0
  mk1      : UInt64 := 0
  mk2      : UInt64 := 0
  mk3      : UInt64 := 0
  dir      : Directory := {}
  nonceCtr : UInt64 := 1

private def pushU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushBytesU8 (b : ByteArray) (xs : @& ByteArray) (maxLen : Nat) : Option ByteArray := Id.run do
  if xs.size > maxLen || xs.size > 255 then return none
  let mut out := b.push xs.size.toUInt8
  for i in [:xs.size] do
    out := out.push (xs.get! i)
  return some out

private def pushBytesU16 (b : ByteArray) (xs : @& ByteArray) (maxLen : Nat) : Option ByteArray := Id.run do
  if xs.size > maxLen || xs.size > 65535 then return none
  let mut out := pushU16Le b xs.size.toUInt16
  for i in [:xs.size] do
    out := out.push (xs.get! i)
  return some out

private def takeBytesU8 (b : @& ByteArray) (off maxLen : Nat) : Option (ByteArray × Nat) :=
  if off + 1 > b.size then none
  else
    let n := (b.get! off).toNat
    if n > maxLen || off + 1 + n > b.size then none
    else
      let out := Id.run do
        let mut a := ByteArray.emptyWithCapacity n
        for i in [:n] do
          a := a.push (b.get! (off + 1 + i))
        return a
      some (out, off + 1 + n)

private def takeBytesU16 (b : @& ByteArray) (off maxLen : Nat) : Option (ByteArray × Nat) :=
  if off + 2 > b.size then none
  else
    let n := (SiloPlatform.read16Le b off).toNat
    if n > maxLen || off + 2 + n > b.size then none
    else
      let out := Id.run do
        let mut a := ByteArray.emptyWithCapacity n
        for i in [:n] do
          a := a.push (b.get! (off + 2 + i))
        return a
      some (out, off + 2 + n)

private def bytesToAsciiString (ba : @& ByteArray) : String := Id.run do
  let mut chars : List Char := []
  for i in [:ba.size] do
    chars := Char.ofNat (ba.get! i).toNat :: chars
  return String.ofList chars.reverse

/-- Derives the directory 256-bit key from the master key. -/
private def deriveDirKey (master : @& Vault.Key256) : @* Vault.Key256 :=
  let ctx := Vault.b3HashPublicBytes "SILO_VSTORE_DIR_V1".toUTF8 18
  Vault.deriveSubKey256 master ctx domDirKey

/-- Derives a per-`appId` 256-bit slab key from the master key. -/
private def deriveAppKey (master : @& Vault.Key256) (appId : String) : @* Vault.Key256 :=
  let utf := appId.toUTF8
  let ctx := Vault.b3HashPublicBytes utf utf.size
  Vault.deriveSubKey256 master ctx domAppKey

private def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

private def listSetAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

private def listRemoveAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: listRemoveAt xs n

private def mkFilledBytes (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [:n] do out := out.push v
  return out

private def ramFindSlot (slot : UInt64) : List (UInt64 × ByteArray) → Option ByteArray
  | [] => none
  | (s, b) :: rest => if s == slot then some b else ramFindSlot slot rest

private def ramPutSlot (slot : UInt64) (blk : ByteArray) :
    List (UInt64 × ByteArray) → List (UInt64 × ByteArray)
  | [] => [(slot, blk)]
  | (s, b) :: rest =>
    if s == slot then (slot, blk) :: rest else (s, b) :: ramPutSlot slot blk rest

private def encodeDirectory (d : @& Directory) : Option ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  b := pushU32Le b dirMagic
  b := pushU16Le b storeFormatVer
  b := pushU16Le b d.nextFreeSlot
  b := pushU32Le b d.dirSeq
  b := pushU16Le b d.slabs.length.toUInt16
  b := b.push d.activeDir
  b := b.push 0
  for s in d.slabs do
    let some b1 := pushBytesU8 b s.appId.toUTF8 64 | return none
    b := pushU16Le b1 s.slabIdx
    b := pushU16Le b s.slotA
    b := pushU16Le b s.slotB
    b := pushU32Le b s.seq
    b := b.push s.active
  if b.size > Vault.nv1MaxPtBytes then return none
  return some b

private def decodeDirectory (b : @& ByteArray) : Option Directory := Id.run do
  if b.size < 16 then return none
  if SiloPlatform.read32Le b 0 != dirMagic then return none
  if SiloPlatform.read16Le b 4 != storeFormatVer then return none
  let nextFree := SiloPlatform.read16Le b 6
  let dirSeq := SiloPlatform.read32Le b 8
  let cnt := (SiloPlatform.read16Le b 12).toNat
  let activeDir := b.get! 14
  if nextFree.toUInt64 < firstDataSlot || nextFree.toUInt64 > klogTotalSlots then return none
  let mut off : Nat := 16
  let mut slabsRev : List SlabDesc := []
  for _ in [:cnt] do
    let some (appBa, o1) := takeBytesU8 b off 64 | return none
    if o1 + 11 > b.size then return none
    let slabIdx := SiloPlatform.read16Le b o1
    let slotA := SiloPlatform.read16Le b (o1 + 2)
    let slotB := SiloPlatform.read16Le b (o1 + 4)
    let seq := SiloPlatform.read32Le b (o1 + 6)
    let active := b.get! (o1 + 10)
    if slotA.toUInt64 < firstDataSlot || slotA.toUInt64 >= klogTotalSlots then return none
    if slotB.toUInt64 < firstDataSlot || slotB.toUInt64 >= klogTotalSlots then return none
    slabsRev := {
      appId := bytesToAsciiString appBa
      slabIdx := slabIdx
      slotA := slotA
      slotB := slotB
      seq := seq
      active := active
    } :: slabsRev
    off := o1 + 11
  if off != b.size then return none
  return some {
    dirSeq := dirSeq
    activeDir := activeDir
    nextFreeSlot := nextFree
    slabs := slabsRev.reverse
  }

private def encodeSlab (appId : @& String) (slabIdx : UInt16) (entries : @& List Entry) : Option ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 512
  b := pushU32Le b slabMagic
  b := pushU16Le b storeFormatVer
  b := pushU16Le b slabIdx
  let some b1 := pushBytesU8 b appId.toUTF8 64 | return none
  b := pushU16Le b1 entries.length.toUInt16
  for e in entries do
    if e.appId != appId then return none
    let some b2 := pushBytesU8 b e.ns.toUTF8 64 | return none
    let some b3 := pushBytesU8 b2 e.key.toUTF8 128 | return none
    let b4 := b3.push e.kind.toUInt8
    let some b5 := pushBytesU16 b4 e.value 3800 | return none
    b := b5
  if b.size > Vault.nv1MaxPtBytes then return none
  return some b

private def decodeSlab (expectedAppId : String) (expectedSlabIdx : UInt16) (b : @& ByteArray) :
    Option (List Entry) := Id.run do
  if b.size < 11 then return none
  if SiloPlatform.read32Le b 0 != slabMagic then return none
  if SiloPlatform.read16Le b 4 != storeFormatVer then return none
  let slabIdx := SiloPlatform.read16Le b 6
  if slabIdx != expectedSlabIdx then return none
  let some (appBa, o1) := takeBytesU8 b 8 64 | return none
  let appId := bytesToAsciiString appBa
  if appId != expectedAppId then return none
  if o1 + 2 > b.size then return none
  let cnt := (SiloPlatform.read16Le b o1).toNat
  let mut off := o1 + 2
  let mut entriesRev : List Entry := []
  for _ in [:cnt] do
    let some (nsBa, o2) := takeBytesU8 b off 64 | return none
    let some (keyBa, o3) := takeBytesU8 b o2 128 | return none
    if o3 + 1 > b.size then return none
    let some kind := EntryKind.ofUInt8? (b.get! o3) | return none
    let some (valBa, o4) := takeBytesU16 b (o3 + 1) 3800 | return none
    entriesRev := {
      appId := appId
      ns := bytesToAsciiString nsBa
      key := bytesToAsciiString keyBa
      kind := kind
      value := valBa
    } :: entriesRev
    off := o4
  if off != b.size then return none
  return some entriesRev.reverse

private def backendIsQemu : Backend → Bool
  | .ufs _ => false
  | .ram _ => true

private def backendReadSlot (be : @& Backend) (slot : UInt64) : BaseIO (Option ByteArray) := do
  match be with
  | .ufs arena =>
    if slot < dirSlotA || slot >= klogTotalSlots then pure none
    else
      match ← Ufs.readNv1Block false arena "klog" slot with
      | some (_, blk) => pure (some blk)
      | none => pure none
  | .ram slotsRef =>
    if slot >= klogTotalSlots then pure none
    else
      let xs ← slotsRef.get
      pure (ramFindSlot slot xs)

private def backendWriteSlot (be : @& Backend) (slot : UInt64) (blk : @& ByteArray) : BaseIO Bool := do
  match be with
  | .ufs arena =>
    if slot < dirSlotA || slot >= klogTotalSlots then pure false
    else
      let wr ← Ufs.writeNv1BlockGuarded false arena "klog" slot blk
      pure ((wr >>> 63) == 1)
  | .ram slotsRef =>
    if slot < dirSlotA || slot >= klogTotalSlots then pure false
    else if blk.size != Vault.nv1BlockBytes then pure false
    else if SiloPlatform.read64Le blk 0 != Vault.nv1Magic then pure false
    else
      let xs ← slotsRef.get
      slotsRef.set (ramPutSlot slot blk xs)
      pure true

/-- Creates a hardware UFS `klog` backend (`slots 2..4095`; slots `0..1` are never touched). -/
def mkUfsBackend (arena : Hal.UfsDmaArena) : Backend :=
  .ufs arena

/-- Creates an in-memory 4096-block `klog` backend for QEMU and host unit tests.
    Enforces `SILO_NV1` magic and guards legacy `SNVC` slots `0..1`. -/
def mkRamBackend : BaseIO (Backend × IO.Ref (List (UInt64 × ByteArray))) := do
  let slotsRef ← IO.mkRef []
  return (.ram slotsRef, slotsRef)

private def nextNonce (stRef : IO.Ref Store) (seq : UInt32) : BaseIO UInt64 := do
  let st ← stRef.get
  let n := st.nonceCtr
  let isQ := backendIsQemu st.backend
  stRef.set { st with nonceCtr := n + 1 }
  let ts ← if isQ then pure 0x51454D5500000000 else Hal.cntpct
  return ts ^^^ (seq.toUInt64 <<< 32) ^^^ (n * 0x9E3779B97F4A7C15)

private def openWithDirKey (mk0 mk1 mk2 mk3 : UInt64) (blk : @& ByteArray) : Option (UInt32 × ByteArray) :=
  let mKey : @* Vault.Key256 := ⟨mk0, mk1, mk2, mk3⟩
  let dKey := deriveDirKey mKey
  Vault.openNv1Block256 dKey blk

private def openDirBlockPure (mk0 mk1 mk2 mk3 : UInt64) (blk : @& ByteArray) : Option (UInt32 × Directory) :=
  match openWithDirKey mk0 mk1 mk2 mk3 blk with
  | none => none
  | some (seq, pt) =>
    match decodeDirectory pt with
    | none => none
    | some d => some (seq, d)

private def sealDirBlockPure (mk0 mk1 mk2 mk3 : UInt64) (nonce : UInt64) (seq : UInt32) (d : @& Directory) :
    Option ByteArray :=
  match encodeDirectory d with
  | none => none
  | some pt =>
    let mKey : @* Vault.Key256 := ⟨mk0, mk1, mk2, mk3⟩
    let dKey := deriveDirKey mKey
    Vault.sealNv1Block256 dKey nonce seq pt

private def openDirSlot (mk0 mk1 mk2 mk3 : UInt64) (be : @& Backend) (slot : UInt64) :
    BaseIO (Option (UInt8 × UInt32 × Directory)) := do
  match ← backendReadSlot be slot with
  | none => pure none
  | some blk =>
    match openDirBlockPure mk0 mk1 mk2 mk3 blk with
    | none => pure none
    | some (seq, d) =>
      let tag : UInt8 := if slot == dirSlotA then 0 else 1
      pure (some (tag, seq, { d with dirSeq := seq, activeDir := tag }))

private def loadDirectory (be : @& Backend) (mk0 mk1 mk2 mk3 : UInt64) : BaseIO (Option Directory) := do
  let rA ← openDirSlot mk0 mk1 mk2 mk3 be dirSlotA
  let rB ← openDirSlot mk0 mk1 mk2 mk3 be dirSlotB
  match rA, rB with
  | some (_, seqA, dA), some (_, seqB, dB) =>
    if seqB > seqA then pure (some dB) else pure (some dA)
  | some (_, _, dA), none => pure (some dA)
  | none, some (_, _, dB) => pure (some dB)
  | none, none => pure none

private def commitDirectory (stRef : IO.Ref Store) (d : Directory) : BaseIO Bool := do
  let st ← stRef.get
  let nextSeq : UInt32 := d.dirSeq + 1
  let targetTag : UInt8 := if d.activeDir == 0 then 1 else 0
  let targetSlot : UInt64 := if d.activeDir == 0 then dirSlotB else dirSlotA
  let d' : Directory := { d with dirSeq := nextSeq, activeDir := targetTag }
  let mk0 := st.mk0; let mk1 := st.mk1; let mk2 := st.mk2; let mk3 := st.mk3
  let be := st.backend
  let nonce ← nextNonce stRef nextSeq
  match sealDirBlockPure mk0 mk1 mk2 mk3 nonce nextSeq d' with
  | none => pure false
  | some blk =>
    let ok ← backendWriteSlot be targetSlot blk
    if ok then
      let st2 ← stRef.get
      stRef.set { st2 with dir := d' }
      pure true
    else
      pure false

/-- Creates a new `VaultStore` handle in locked state. -/
def init (backend : Backend) : BaseIO (IO.Ref Store) :=
  IO.mkRef { backend := backend }

private def deriveMasterWords (pin0 pin1 guid0 guid1 : UInt64)
    (hasTrustyKek : Bool) (kek0 kek1 kek2 kek3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let kek : @* Vault.Key256 := ⟨kek0, kek1, kek2, kek3⟩
  Vault.deriveMasterKey256Words pin0 pin1 guid0 guid1 hasTrustyKek kek

/-- Unlocks `VaultStore` by deriving the 256-bit master key via BLAKE3-KDF from
    Vault PIN + LUN0 GPT DiskGUID (+ optional 256-bit Trusty KEK) and loading the A/B directory.
    Returns `true` on success (including fresh uninitialized `klog`, or valid existing directory).
    Returns `false` if existing `SVDR` directory blocks exist on `klog` but fail MAC/decrypt. -/
def unlock (stRef : IO.Ref Store) (pin0 pin1 guid0 guid1 : UInt64)
    (hasTrustyKek : Bool := false) (kek0 kek1 kek2 kek3 : UInt64 := 0) : BaseIO Bool := do
  let (r0, r1, r2, r3) := deriveMasterWords pin0 pin1 guid0 guid1 hasTrustyKek kek0 kek1 kek2 kek3
  let st0 ← stRef.get
  let be := st0.backend
  let rawA ← backendReadSlot be dirSlotA
  let rawB ← backendReadSlot be dirSlotB
  let loaded ← loadDirectory be r0 r1 r2 r3
  match loaded with
  | some d =>
    stRef.set { st0 with unlocked := true, mk0 := r0, mk1 := r1, mk2 := r2, mk3 := r3, dir := d }
    pure true
  | none =>
    if rawA.isSome || rawB.isSome then
      stRef.set { st0 with unlocked := false, mk0 := 0, mk1 := 0, mk2 := 0, mk3 := 0, dir := {} }
      pure false
    else
      stRef.set { st0 with unlocked := true, mk0 := r0, mk1 := r1, mk2 := r2, mk3 := r3, dir := {} }
      let _ ← commitDirectory stRef { dirSeq := 0, activeDir := 1, nextFreeSlot := firstDataSlot.toUInt16, slabs := [] }
      pure true

/-- Locks `VaultStore` and wipes all in-memory master key words. -/
def lock (stRef : IO.Ref Store) : BaseIO Unit := do
  let st ← stRef.get
  stRef.set { st with unlocked := false, mk0 := 0, mk1 := 0, mk2 := 0, mk3 := 0, dir := {} }

private def openWithAppKey (mk0 mk1 mk2 mk3 : UInt64) (appId : @& String) (blk : @& ByteArray) :
    Option (UInt32 × ByteArray) :=
  let mKey : @* Vault.Key256 := ⟨mk0, mk1, mk2, mk3⟩
  let aKey := deriveAppKey mKey appId
  Vault.openNv1Block256 aKey blk

private def openSlabBlockPure (mk0 mk1 mk2 mk3 : UInt64) (appId : @& String) (slabIdx : UInt16)
    (blk : @& ByteArray) : Option (UInt32 × List Entry) :=
  match openWithAppKey mk0 mk1 mk2 mk3 appId blk with
  | none => none
  | some (seq, pt) =>
    match decodeSlab appId slabIdx pt with
    | none => none
    | some ents => some (seq, ents)

private def sealSlabBlockPure (mk0 mk1 mk2 mk3 : UInt64) (appId : @& String) (slabIdx : UInt16)
    (nonce : UInt64) (seq : UInt32) (entries : @& List Entry) : Option ByteArray :=
  match encodeSlab appId slabIdx entries with
  | none => none
  | some pt =>
    let mKey : @* Vault.Key256 := ⟨mk0, mk1, mk2, mk3⟩
    let aKey := deriveAppKey mKey appId
    Vault.sealNv1Block256 aKey nonce seq pt

private def readOneSlabSlot (mk0 mk1 mk2 mk3 : UInt64) (be : @& Backend) (appId : String)
    (slabIdx slotIdx : UInt16) : BaseIO (Option (UInt32 × List Entry)) := do
  match ← backendReadSlot be slotIdx.toUInt64 with
  | none => pure none
  | some blk => pure (openSlabBlockPure mk0 mk1 mk2 mk3 appId slabIdx blk)

private def readSlabEntries (be : @& Backend) (mk0 mk1 mk2 mk3 : UInt64) (sd : @& SlabDesc) :
    BaseIO (Option (List Entry)) := do
  let rA ← readOneSlabSlot mk0 mk1 mk2 mk3 be sd.appId sd.slabIdx sd.slotA
  let rB ← readOneSlabSlot mk0 mk1 mk2 mk3 be sd.appId sd.slabIdx sd.slotB
  match rA, rB with
  | some (seqA, eA), some (seqB, eB) =>
    if seqB > seqA then pure (some eB) else pure (some eA)
  | some (_, eA), none => pure (some eA)
  | none, some (_, eB) => pure (some eB)
  | none, none => pure none

private def writeSlabEntries (stRef : IO.Ref Store) (sd : SlabDesc) (entries : @& List Entry) :
    BaseIO (Option SlabDesc) := do
  let st ← stRef.get
  let nextSeq : UInt32 := sd.seq + 1
  let targetActive : UInt8 := if sd.active == 0 then 1 else 0
  let targetSlot : UInt16 := if sd.active == 0 then sd.slotB else sd.slotA
  let mk0 := st.mk0; let mk1 := st.mk1; let mk2 := st.mk2; let mk3 := st.mk3
  let be := st.backend
  let nonce ← nextNonce stRef nextSeq
  match sealSlabBlockPure mk0 mk1 mk2 mk3 sd.appId sd.slabIdx nonce nextSeq entries with
  | none => pure none
  | some blk =>
    let ok ← backendWriteSlot be targetSlot.toUInt64 blk
    if ok then pure (some { sd with seq := nextSeq, active := targetActive })
    else pure none

private def findAppSlabIndicesLoop (appId : String) (idx : Nat) : List SlabDesc → List Nat
  | [] => []
  | sd :: rest =>
    let tail := findAppSlabIndicesLoop appId (idx + 1) rest
    if sd.appId == appId then idx :: tail else tail

private def findAppSlabIndices (slabs : @& List SlabDesc) (appId : String) : List Nat :=
  findAppSlabIndicesLoop appId 0 slabs

private def findEntryIndexLoop (appId ns key : String) (idx : Nat) : List Entry → Option Nat
  | [] => none
  | e :: rest =>
    if e.appId == appId && e.ns == ns && e.key == key then some idx
    else findEntryIndexLoop appId ns key (idx + 1) rest

private def findEntryIndex (ents : @& List Entry) (appId ns key : String) : Option Nat :=
  findEntryIndexLoop appId ns key 0 ents

private def updateDirSlab (d : Directory) (idx : Nat) (sd' : SlabDesc) : Directory :=
  { d with slabs := listSetAt d.slabs idx sd' }

private def allocAppSlab (stRef : IO.Ref Store) (appId : String) (slabIdx : UInt16) :
    BaseIO (Except StoreErr (Nat × SlabDesc)) := do
  let st ← stRef.get
  let next := st.dir.nextFreeSlot.toUInt64
  if next + 2 > klogTotalSlots then return .error .full
  let sd : SlabDesc := {
    appId := appId
    slabIdx := slabIdx
    slotA := next.toUInt16
    slotB := (next + 1).toUInt16
    seq := 0
    active := 1
  }
  let idx := st.dir.slabs.length
  let d' : Directory := {
    st.dir with
    nextFreeSlot := (next + 2).toUInt16
    slabs := st.dir.slabs ++ [sd]
  }
  if !(← commitDirectory stRef d') then return .error .ioError
  return .ok (idx, sd)

private def replaceExistingLoop (stRef : IO.Ref Store) (be : Backend)
    (mk0 mk1 mk2 mk3 : UInt64) (entry : Entry) :
    List Nat → BaseIO (Option (Except StoreErr Unit))
  | [] => pure none
  | idx :: rest => do
    let stNow ← stRef.get
    match listGet? stNow.dir.slabs idx with
    | none => replaceExistingLoop stRef be mk0 mk1 mk2 mk3 entry rest
    | some sd =>
      match ← readSlabEntries be mk0 mk1 mk2 mk3 sd with
      | none => return some (.error .corrupt)
      | some ents =>
        match findEntryIndex ents entry.appId entry.ns entry.key with
        | none => replaceExistingLoop stRef be mk0 mk1 mk2 mk3 entry rest
        | some j =>
          let ents' := listSetAt ents j entry
          match ← writeSlabEntries stRef sd ents' with
          | some sd' =>
            let stAfter ← stRef.get
            if !(← commitDirectory stRef (updateDirSlab stAfter.dir idx sd')) then
              return some (.error .ioError)
            return some (.ok ())
          | none =>
            let trimmed := listRemoveAt ents j
            match ← writeSlabEntries stRef sd trimmed with
            | none => return some (.error .ioError)
            | some sdTrim =>
              let stAfter ← stRef.get
              if !(← commitDirectory stRef (updateDirSlab stAfter.dir idx sdTrim)) then
                return some (.error .ioError)
              return none

private def appendToSlabLoop (stRef : IO.Ref Store) (be : Backend)
    (mk0 mk1 mk2 mk3 : UInt64) (totalAppSlabs : Nat) (entry : Entry) :
    List Nat → BaseIO (Except StoreErr Unit)
  | [] => do
    let nextSlabIdx : UInt16 := totalAppSlabs.toUInt16
    match ← allocAppSlab stRef entry.appId nextSlabIdx with
    | .error e => return .error e
    | .ok (idx, sd) =>
      match ← writeSlabEntries stRef sd [entry] with
      | none => return .error .badArg
      | some sd' =>
        let stAfter ← stRef.get
        if !(← commitDirectory stRef (updateDirSlab stAfter.dir idx sd')) then return .error .ioError
        return .ok ()
  | idx :: rest => do
    let stNow ← stRef.get
    match listGet? stNow.dir.slabs idx with
    | none => appendToSlabLoop stRef be mk0 mk1 mk2 mk3 totalAppSlabs entry rest
    | some sd =>
      match ← readSlabEntries be mk0 mk1 mk2 mk3 sd with
      | none => return .error .corrupt
      | some ents =>
        let ents' := ents ++ [entry]
        if (encodeSlab entry.appId sd.slabIdx ents').isSome then
          match ← writeSlabEntries stRef sd ents' with
          | none => return .error .ioError
          | some sd' =>
            let stAfter ← stRef.get
            if !(← commitDirectory stRef (updateDirSlab stAfter.dir idx sd')) then return .error .ioError
            return .ok ()
        else
          appendToSlabLoop stRef be mk0 mk1 mk2 mk3 totalAppSlabs entry rest

private def putRaw (stRef : IO.Ref Store) (allowReservedEl2 : Bool) (appId ns key : String)
    (kind : EntryKind) (value : ByteArray) : BaseIO (Except StoreErr Unit) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || ns.isEmpty || key.isEmpty then return .error .badArg
  if !allowReservedEl2 && isReservedEl2AppId appId then return .error .badArg
  if appId.toUTF8.size > 64 || ns.toUTF8.size > 64 || key.toUTF8.size > 128 || value.size > 3800 then
    return .error .badArg
  let be := st.backend
  let mk0 := st.mk0; let mk1 := st.mk1; let mk2 := st.mk2; let mk3 := st.mk3
  let entry : Entry := { appId := appId, ns := ns, key := key, kind := kind, value := value }
  let appSlabs := findAppSlabIndices st.dir.slabs appId
  match ← replaceExistingLoop stRef be mk0 mk1 mk2 mk3 entry appSlabs with
  | some res => return res
  | none =>
    let stCur ← stRef.get
    let curSlabs := findAppSlabIndices stCur.dir.slabs appId
    appendToSlabLoop stRef be mk0 mk1 mk2 mk3 curSlabs.length entry curSlabs

/-- Stores or replaces `(appId, ns, key) -> (kind, value)` inside `appId`'s encrypted `SILO_NV1` slabs.
    Rejects reserved EL2-only `appId`s (`isReservedEl2AppId`, including `"__el2.btc"`). -/
def put (stRef : IO.Ref Store) (appId ns key : String) (kind : EntryKind) (value : ByteArray) :
    BaseIO (Except StoreErr Unit) :=
  putRaw stRef false appId ns key kind value

private def getSlabLoop (be : Backend) (mk0 mk1 mk2 mk3 : UInt64)
    (slabs : @& List SlabDesc) (appId ns key : String) (expectedKind : Option EntryKind) :
    List Nat → BaseIO (Except StoreErr Entry)
  | [] => pure (.error .notFound)
  | idx :: rest => do
    match listGet? slabs idx with
    | none => getSlabLoop be mk0 mk1 mk2 mk3 slabs appId ns key expectedKind rest
    | some sd =>
      match ← readSlabEntries be mk0 mk1 mk2 mk3 sd with
      | none => return .error .corrupt
      | some ents =>
        match findEntryIndex ents appId ns key with
        | none => getSlabLoop be mk0 mk1 mk2 mk3 slabs appId ns key expectedKind rest
        | some j =>
          match listGet? ents j with
          | none => return .error .notFound
          | some e =>
            match expectedKind with
            | some want =>
              if e.kind != want then return .error .wrongKind
              return .ok e
            | none => return .ok e

private def getRaw (stRef : IO.Ref Store) (allowReservedEl2 : Bool) (appId ns key : String)
    (expectedKind : Option EntryKind := none) : BaseIO (Except StoreErr Entry) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || ns.isEmpty || key.isEmpty then return .error .badArg
  if !allowReservedEl2 && isReservedEl2AppId appId then return .error .badArg
  let appSlabs := findAppSlabIndices st.dir.slabs appId
  getSlabLoop st.backend st.mk0 st.mk1 st.mk2 st.mk3 st.dir.slabs appId ns key expectedKind appSlabs

/-- Retrieves `(appId, ns, key)` strictly scoped to `appId`'s encrypted slabs.
    Rejects reserved EL2-only `appId`s (`isReservedEl2AppId`, including `"__el2.btc"`). -/
def get (stRef : IO.Ref Store) (appId ns key : String) (expectedKind : Option EntryKind := none) :
    BaseIO (Except StoreErr Entry) :=
  getRaw stRef false appId ns key expectedKind

private def deleteSlabLoop (stRef : IO.Ref Store) (be : Backend)
    (mk0 mk1 mk2 mk3 : UInt64) (appId ns key : String) :
    List Nat → BaseIO (Except StoreErr Bool)
  | [] => pure (.ok false)
  | idx :: rest => do
    let stNow ← stRef.get
    match listGet? stNow.dir.slabs idx with
    | none => deleteSlabLoop stRef be mk0 mk1 mk2 mk3 appId ns key rest
    | some sd =>
      match ← readSlabEntries be mk0 mk1 mk2 mk3 sd with
      | none => return .error .corrupt
      | some ents =>
        match findEntryIndex ents appId ns key with
        | none => deleteSlabLoop stRef be mk0 mk1 mk2 mk3 appId ns key rest
        | some j =>
          let ents' := listRemoveAt ents j
          match ← writeSlabEntries stRef sd ents' with
          | none => return .error .ioError
          | some sd' =>
            let stAfter ← stRef.get
            if !(← commitDirectory stRef (updateDirSlab stAfter.dir idx sd')) then return .error .ioError
            return .ok true

private def deleteRaw (stRef : IO.Ref Store) (allowReservedEl2 : Bool) (appId ns key : String) :
    BaseIO (Except StoreErr Bool) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || ns.isEmpty || key.isEmpty then return .error .badArg
  if !allowReservedEl2 && isReservedEl2AppId appId then return .error .badArg
  let appSlabs := findAppSlabIndices st.dir.slabs appId
  deleteSlabLoop stRef st.backend st.mk0 st.mk1 st.mk2 st.mk3 appId ns key appSlabs

/-- Deletes `(appId, ns, key)` strictly from `appId`'s encrypted slabs. Returns `true` if deleted.
    Rejects reserved EL2-only `appId`s (`isReservedEl2AppId`, including `"__el2.btc"`). -/
def delete (stRef : IO.Ref Store) (appId ns key : String) : BaseIO (Except StoreErr Bool) :=
  deleteRaw stRef false appId ns key

private def collectKeysLoop (appId ns : String) (expectedKind : Option EntryKind)
    (acc : List String) : List Entry → List String
  | [] => acc
  | e :: rest =>
    let acc' :=
      if e.appId == appId && e.ns == ns then
        let kindOk := match expectedKind with | some k => e.kind == k | none => true
        if kindOk then e.key :: acc else acc
      else acc
    collectKeysLoop appId ns expectedKind acc' rest

private def listKeysLoop (be : Backend) (mk0 mk1 mk2 mk3 : UInt64)
    (slabs : @& List SlabDesc) (appId ns : String) (expectedKind : Option EntryKind)
    (acc : List String) : List Nat → BaseIO (Except StoreErr (List String))
  | [] => pure (.ok acc.reverse)
  | idx :: rest => do
    match listGet? slabs idx with
    | none => listKeysLoop be mk0 mk1 mk2 mk3 slabs appId ns expectedKind acc rest
    | some sd =>
      match ← readSlabEntries be mk0 mk1 mk2 mk3 sd with
      | none => return .error .corrupt
      | some ents =>
        let acc' := collectKeysLoop appId ns expectedKind acc ents
        listKeysLoop be mk0 mk1 mk2 mk3 slabs appId ns expectedKind acc' rest

/-- Lists all keys for `(appId, ns)` (optionally filtered by `kind`).
    Rejects reserved EL2-only `appId`s (`isReservedEl2AppId`, including `"__el2.btc"`). -/
def listKeys (stRef : IO.Ref Store) (appId ns : String) (expectedKind : Option EntryKind := none) :
    BaseIO (Except StoreErr (List String)) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || ns.isEmpty then return .error .badArg
  if isReservedEl2AppId appId then return .error .badArg
  let appSlabs := findAppSlabIndices st.dir.slabs appId
  listKeysLoop st.backend st.mk0 st.mk1 st.mk2 st.mk3 st.dir.slabs appId ns expectedKind [] appSlabs

def putKeychain (stRef : IO.Ref Store) (appId service key : String) (val : ByteArray) :
    BaseIO (Except StoreErr Unit) :=
  put stRef appId ("kc:" ++ service) key .keychain val

def getKeychain (stRef : IO.Ref Store) (appId service key : String) :
    BaseIO (Except StoreErr ByteArray) := do
  match ← get stRef appId ("kc:" ++ service) key (some .keychain) with
  | .ok e => return .ok e.value
  | .error e => return .error e

def deleteKeychain (stRef : IO.Ref Store) (appId service key : String) :
    BaseIO (Except StoreErr Bool) :=
  delete stRef appId ("kc:" ++ service) key

def putWrappedKey (stRef : IO.Ref Store) (appId keyId : String) (blob : ByteArray) :
    BaseIO (Except StoreErr Unit) :=
  put stRef appId "keys" keyId .wrappedKey blob

def getWrappedKey (stRef : IO.Ref Store) (appId keyId : String) :
    BaseIO (Except StoreErr ByteArray) := do
  match ← get stRef appId "keys" keyId (some .wrappedKey) with
  | .ok e => return .ok e.value
  | .error e => return .error e

def deleteWrappedKey (stRef : IO.Ref Store) (appId keyId : String) :
    BaseIO (Except StoreErr Bool) :=
  delete stRef appId "keys" keyId

/-! ## Hardware-Bound KEK Mixing & EL2-Only Hardware-Sealed Vault Entries (`__el2.btc`) -/

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

private def hwSealWordAt (ba : @& ByteArray) (off limit : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for j in [:8] do
    if off + j < limit then
      w := w ||| ((ba.get! (off + j)).toUInt64 <<< (j * 8).toUInt64)
  return w

private def encodeHwSealAad (appId ns key : String) : Option ByteArray := do
  let b0 := pushU32Le (ByteArray.emptyWithCapacity 128) hwSealMagic
  let b1 ← pushBytesU8 b0 appId.toUTF8 64
  let b2 ← pushBytesU8 b1 ns.toUTF8 64
  pushBytesU8 b2 key.toUTF8 128

private def validHwKekOpt (hwKek? : @& Option ByteArray) : Bool :=
  match hwKek? with
  | none => true
  | some kb => kb.size == 32

private def hasHwKekOpt (hwKek? : @& Option ByteArray) : Bool :=
  match hwKek? with
  | none => false
  | some kb => kb.size == 32

/-- Derives a dedicated 256-bit `@* Vault.Key256` sealing subkey by mixing `VaultStore`'s unlocked
    master key `(master : @& Vault.Key256)` with an optional 32-byte hardware KeyMint / Trusty KEK
    (`hwKek?`) and length-prefixed `(appId, ns, key)` `aad` context via `Vault.nv256KdfMixWordKernel`
    and `Vault.deriveSubKey256`.
    Uses distinct domain separators (`domHwKekPresent` vs `domHwKekAbsent`) so `none` never collides
    with `some (32 zero bytes)`. Callers validate `validHwKekOpt hwKek?` before sealing/opening. -/
def mixHardwareKek (master : @& Vault.Key256) (hwKek? : @& Option ByteArray)
    (aad : @& ByteArray) : @* Vault.Key256 :=
  let ctx := Vault.b3HashPublicBytes aad aad.size
  let hasKek := hasHwKekOpt hwKek?
  let k0 : UInt64 := match hwKek? with | some kb => if kb.size == 32 then SiloPlatform.read64Le kb 0  else 0 | none => 0
  let k1 : UInt64 := match hwKek? with | some kb => if kb.size == 32 then SiloPlatform.read64Le kb 8  else 0 | none => 0
  let k2 : UInt64 := match hwKek? with | some kb => if kb.size == 32 then SiloPlatform.read64Le kb 16 else 0 | none => 0
  let k3 : UInt64 := match hwKek? with | some kb => if kb.size == 32 then SiloPlatform.read64Le kb 24 else 0 | none => 0
  let dom : UInt64 := if hasKek then domHwKekPresent else domHwKekAbsent
  let kekKey : @* Vault.Key256 := ⟨k0, k1, k2, k3⟩
  let w0 := Vault.nv256KdfMixWordKernel master kekKey dom 0
  let w1 := Vault.nv256KdfMixWordKernel master kekKey dom 1
  let w2 := Vault.nv256KdfMixWordKernel master kekKey dom 2
  let w3 := Vault.nv256KdfMixWordKernel master kekKey dom 3
  let mixed : @* Vault.Key256 := ⟨w0, w1, w2, w3⟩
  Vault.deriveSubKey256 mixed ctx domHwSealSub

private def sealHwEnvelopePure (subKey : @& Vault.Key256) (aad : @& ByteArray) (hasKek : Bool)
    (nonce : UInt64) (pt : @& ByteArray) : Option ByteArray := Id.run do
  if pt.size > hwSealMaxPt then return none
  let flags : UInt8 := if hasKek then 1 else 0
  let mut env := ByteArray.emptyWithCapacity (hwSealHdrBytes + pt.size + hwSealTagBytes)
  env := pushU32Le env hwSealMagic
  env := pushU16Le env hwSealVer
  env := env.push flags
  env := env.push 0
  env := pushU64Le env nonce
  let numChunks := (pt.size + 31) / 32
  for ci in [:numChunks] do
    let off := ci * 32
    let p0 := hwSealWordAt pt (off + 0)  pt.size
    let p1 := hwSealWordAt pt (off + 8)  pt.size
    let p2 := hwSealWordAt pt (off + 16) pt.size
    let p3 := hwSealWordAt pt (off + 24) pt.size
    let c0 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 0 p0
    let c1 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 1 p1
    let c2 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 2 p2
    let c3 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 3 p3
    for wi in [:4] do
      let w := match wi with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
      for bi in [:8] do
        if env.size < hwSealHdrBytes + pt.size then
          env := env.push ((w >>> (bi * 8).toUInt64).toUInt8)
  let macBuf := aad ++ env
  let dig := Vault.b3HashPublicBytes macBuf macBuf.size
  let t0 := Vault.nv256MacSignWordKernel subKey dig 0
  let t1 := Vault.nv256MacSignWordKernel subKey dig 1
  let t2 := Vault.nv256MacSignWordKernel subKey dig 2
  let t3 := Vault.nv256MacSignWordKernel subKey dig 3
  env := pushU64Le (pushU64Le (pushU64Le (pushU64Le env t0) t1) t2) t3
  return some env

private def openHwEnvelopePure (subKey : @& Vault.Key256) (aad : @& ByteArray) (expectHasKek : Bool)
    (env : @& ByteArray) : Option ByteArray := Id.run do
  if env.size < hwSealHdrBytes + hwSealTagBytes then return none
  if SiloPlatform.read32Le env 0 != hwSealMagic then return none
  if SiloPlatform.read16Le env 4 != hwSealVer then return none
  let flags := env.get! 6
  let rsvd := env.get! 7
  let expectFlags : UInt8 := if expectHasKek then 1 else 0
  if flags != expectFlags || rsvd != 0 then return none
  let nonce := SiloPlatform.read64Le env 8
  let ptLen := env.size - hwSealHdrBytes - hwSealTagBytes
  if ptLen > hwSealMaxPt then return none
  let tagOff := hwSealHdrBytes + ptLen
  let macBuf := aad ++ env.extract 0 tagOff
  let dig := Vault.b3HashPublicBytes macBuf macBuf.size
  let t0 := SiloPlatform.read64Le env (tagOff + 0)
  let t1 := SiloPlatform.read64Le env (tagOff + 8)
  let t2 := SiloPlatform.read64Le env (tagOff + 16)
  let t3 := SiloPlatform.read64Le env (tagOff + 24)
  let tag : Vault.Words4 := ⟨t0, t1, t2, t3⟩
  if Vault.nv256MacVerifyKernel subKey dig tag != 1 then return none
  let ctSlice := env.extract hwSealHdrBytes tagOff
  let numChunks := (ptLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity ptLen
  for ci in [:numChunks] do
    let off := ci * 32
    let c0 := hwSealWordAt ctSlice (off + 0)  ptLen
    let c1 := hwSealWordAt ctSlice (off + 8)  ptLen
    let c2 := hwSealWordAt ctSlice (off + 16) ptLen
    let c3 := hwSealWordAt ctSlice (off + 24) ptLen
    let p0 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 0 c0
    let p1 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 1 c1
    let p2 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 2 c2
    let p3 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 3 c3
    for wi in [:4] do
      let w := match wi with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
      for bi in [:8] do
        if out.size < ptLen then
          out := out.push ((w >>> (bi * 8).toUInt64).toUInt8)
  return some out

/-- Seals `plaintext` under a dedicated hardware-bound `@* Vault.Key256` subkey (`mixHardwareKek`)
    and stores it inside `(appId, ns, key)` (permitting reserved EL2-only slabs such as `el2BtcAppId`). -/
def putHwSealed (stRef : IO.Ref Store) (appId ns key : String) (hwKek? : @& Option ByteArray)
    (plaintext : @& ByteArray) : BaseIO (Except StoreErr Unit) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || ns.isEmpty || key.isEmpty then return .error .badArg
  if !validHwKekOpt hwKek? || plaintext.size > hwSealMaxPt then return .error .badArg
  let hasKek := hasHwKekOpt hwKek?
  let some aad := encodeHwSealAad appId ns key | return .error .badArg
  let mk0 := st.mk0; let mk1 := st.mk1; let mk2 := st.mk2; let mk3 := st.mk3
  let nonce ← nextNonce stRef (st.dir.dirSeq + 1)
  let mKey : @* Vault.Key256 := ⟨mk0, mk1, mk2, mk3⟩
  let subKey := mixHardwareKek mKey hwKek? aad
  match sealHwEnvelopePure subKey aad hasKek nonce plaintext with
  | none => return .error .badArg
  | some env => putRaw stRef true appId ns key .wrappedKey env

/-- Reads and authenticates a hardware-sealed entry at `(appId, ns, key)` under `mixHardwareKek`.
    Fails closed (`.error .corrupt` / `.error .badArg`) if `hwKek?` is missing, wrong, malformed,
    or if the stored envelope or `(appId, ns, key)` binding was tampered with. -/
def getHwSealed (stRef : IO.Ref Store) (appId ns key : String) (hwKek? : @& Option ByteArray) :
    BaseIO (Except StoreErr ByteArray) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || ns.isEmpty || key.isEmpty then return .error .badArg
  if !validHwKekOpt hwKek? then return .error .badArg
  let hasKek := hasHwKekOpt hwKek?
  let some aad := encodeHwSealAad appId ns key | return .error .badArg
  match ← getRaw stRef true appId ns key (some .wrappedKey) with
  | .error e => return .error e
  | .ok entry =>
    let stNow ← stRef.get
    if !stNow.unlocked then return .error .locked
    let mKey : @* Vault.Key256 := ⟨stNow.mk0, stNow.mk1, stNow.mk2, stNow.mk3⟩
    let subKey := mixHardwareKek mKey hwKek? aad
    match openHwEnvelopePure subKey aad hasKek entry.value with
    | some pt => return .ok pt
    | none => return .error .corrupt

/-- Deletes a hardware-sealed entry at `(appId, ns, key)` (permitting reserved EL2-only slabs). -/
def deleteHwSealed (stRef : IO.Ref Store) (appId ns key : String) : BaseIO (Except StoreErr Bool) :=
  deleteRaw stRef true appId ns key

/-- Convenience wrapper storing a hardware-KEK-sealed entry inside `el2BtcAppId` (`"__el2.btc"`). -/
def putEl2Btc (stRef : IO.Ref Store) (ns key : String) (hwKek? : @& Option ByteArray)
    (plaintext : @& ByteArray) : BaseIO (Except StoreErr Unit) :=
  putHwSealed stRef el2BtcAppId ns key hwKek? plaintext

/-- Convenience wrapper retrieving a hardware-KEK-sealed entry from `el2BtcAppId` (`"__el2.btc"`). -/
def getEl2Btc (stRef : IO.Ref Store) (ns key : String) (hwKek? : @& Option ByteArray) :
    BaseIO (Except StoreErr ByteArray) :=
  getHwSealed stRef el2BtcAppId ns key hwKek?

/-- Convenience wrapper deleting an entry from `el2BtcAppId` (`"__el2.btc"`). -/
def deleteEl2Btc (stRef : IO.Ref Store) (ns key : String) : BaseIO (Except StoreErr Bool) :=
  deleteHwSealed stRef el2BtcAppId ns key

/-! ## Hardware-Bound Enclave Blob Sealing (`enclave.seal` / `enclave.unseal`, ≤ 16 KiB) -/

private def enclaveBlobMagic : UInt32 := 0x454C4E45 -- "ENLE" LE
private def enclaveBlobVer   : UInt16 := 1
private def enclaveHdrBytes  : Nat    := 16
private def enclaveTagBytes  : Nat    := 32
def enclaveMaxPlaintext      : Nat    := 16384
private def domEnclaveSub    : UInt64 := 0x4C53434E455F3256 -- "V2_ENCSL"

/-- Derives a per-`(appId, svc, key)` enclave sealing subkey from the Vault master key and a stored
    32-byte non-exportable wrapping key (`VaultStore` entry under `("enclave:" ++ svc, key)`). -/
private def deriveEnclaveSubKey (mKey : @& Vault.Key256) (wrapKey32 aad : @& ByteArray)
    (ctxBytes : @& ByteArray) : @* Vault.Key256 :=
  let ctxDig := Vault.b3HashPublicBytes (ctxBytes ++ aad) (ctxBytes.size + aad.size)
  let ctxKey : @* Vault.Key256 := ⟨ctxDig.w0, ctxDig.w1, ctxDig.w2, ctxDig.w3⟩
  let wk : @* Vault.Key256 := ⟨
    SiloPlatform.read64Le wrapKey32 0,
    SiloPlatform.read64Le wrapKey32 8,
    SiloPlatform.read64Le wrapKey32 16,
    SiloPlatform.read64Le wrapKey32 24⟩
  let k0 := Vault.nv256KdfMixWordKernel mKey wk domEnclaveSub 0
  let k1 := Vault.nv256KdfMixWordKernel mKey wk domEnclaveSub 1
  let k2 := Vault.nv256KdfMixWordKernel mKey wk domEnclaveSub 2
  let k3 := Vault.nv256KdfMixWordKernel mKey wk domEnclaveSub 3
  let mixed : @* Vault.Key256 := ⟨k0, k1, k2, k3⟩
  let s0 := Vault.nv256KdfMixWordKernel mixed ctxKey domEnclaveSub 0
  let s1 := Vault.nv256KdfMixWordKernel mixed ctxKey domEnclaveSub 1
  let s2 := Vault.nv256KdfMixWordKernel mixed ctxKey domEnclaveSub 2
  let s3 := Vault.nv256KdfMixWordKernel mixed ctxKey domEnclaveSub 3
  ⟨s0, s1, s2, s3⟩

private def sealEnclavePure (subKey : @& Vault.Key256) (aad : @& ByteArray)
    (nonce : UInt64) (pt : @& ByteArray) : Option ByteArray := Id.run do
  if pt.size > enclaveMaxPlaintext then return none
  let mut env := ByteArray.emptyWithCapacity (enclaveHdrBytes + pt.size + enclaveTagBytes)
  env := pushU32Le env enclaveBlobMagic
  env := pushU16Le env enclaveBlobVer
  env := env.push 0x01
  env := env.push 0x00
  env := pushU64Le env nonce
  let numChunks := (pt.size + 31) / 32
  for ci in [:numChunks] do
    let off := ci * 32
    let p0 := hwSealWordAt pt (off + 0)  pt.size
    let p1 := hwSealWordAt pt (off + 8)  pt.size
    let p2 := hwSealWordAt pt (off + 16) pt.size
    let p3 := hwSealWordAt pt (off + 24) pt.size
    let c0 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 0 p0
    let c1 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 1 p1
    let c2 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 2 p2
    let c3 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 3 p3
    for wi in [:4] do
      let w := match wi with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
      for bi in [:8] do
        if env.size < enclaveHdrBytes + pt.size then
          env := env.push ((w >>> (bi * 8).toUInt64).toUInt8)
  -- Bind version byte 0x01 || BLAKE3(aad) || header || ciphertext into MAC tag
  let aadDig := Vault.b3HashPublicBytes aad aad.size
  let mut macIn := ByteArray.emptyWithCapacity (1 + 32 + env.size)
  macIn := macIn.push 0x01
  macIn := pushU64Le (pushU64Le (pushU64Le (pushU64Le macIn aadDig.w0) aadDig.w1) aadDig.w2) aadDig.w3
  macIn := macIn ++ env
  let dig := Vault.b3HashPublicBytes macIn macIn.size
  let t0 := Vault.nv256MacSignWordKernel subKey dig 0
  let t1 := Vault.nv256MacSignWordKernel subKey dig 1
  let t2 := Vault.nv256MacSignWordKernel subKey dig 2
  let t3 := Vault.nv256MacSignWordKernel subKey dig 3
  env := pushU64Le (pushU64Le (pushU64Le (pushU64Le env t0) t1) t2) t3
  return some env

private def openEnclavePure (subKey : @& Vault.Key256) (aad : @& ByteArray)
    (env : @& ByteArray) : Option ByteArray := Id.run do
  if env.size < enclaveHdrBytes + enclaveTagBytes then return none
  if SiloPlatform.read32Le env 0 != enclaveBlobMagic then return none
  if SiloPlatform.read16Le env 4 != enclaveBlobVer then return none
  if env.get! 6 != 0x01 || env.get! 7 != 0x00 then return none
  let nonce := SiloPlatform.read64Le env 8
  let ptLen := env.size - enclaveHdrBytes - enclaveTagBytes
  if ptLen > enclaveMaxPlaintext then return none
  let tagOff := enclaveHdrBytes + ptLen
  let aadDig := Vault.b3HashPublicBytes aad aad.size
  let mut macIn := ByteArray.emptyWithCapacity (1 + 32 + tagOff)
  macIn := macIn.push 0x01
  macIn := pushU64Le (pushU64Le (pushU64Le (pushU64Le macIn aadDig.w0) aadDig.w1) aadDig.w2) aadDig.w3
  macIn := macIn ++ env.extract 0 tagOff
  let dig := Vault.b3HashPublicBytes macIn macIn.size
  let tag : Vault.Words4 := ⟨
    SiloPlatform.read64Le env (tagOff + 0),
    SiloPlatform.read64Le env (tagOff + 8),
    SiloPlatform.read64Le env (tagOff + 16),
    SiloPlatform.read64Le env (tagOff + 24)⟩
  if Vault.nv256MacVerifyKernel subKey dig tag != 1 then return none
  let ctSlice := env.extract enclaveHdrBytes tagOff
  let numChunks := (ptLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity ptLen
  for ci in [:numChunks] do
    let off := ci * 32
    let c0 := hwSealWordAt ctSlice (off + 0)  ptLen
    let c1 := hwSealWordAt ctSlice (off + 8)  ptLen
    let c2 := hwSealWordAt ctSlice (off + 16) ptLen
    let c3 := hwSealWordAt ctSlice (off + 24) ptLen
    let p0 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 0 c0
    let p1 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 1 c1
    let p2 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 2 c2
    let p3 := Vault.nv256XofXorWordKernel subKey nonce ci.toUInt64 3 c3
    for wi in [:4] do
      let w := match wi with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
      for bi in [:8] do
        if out.size < ptLen then
          out := out.push ((w >>> (bi * 8).toUInt64).toUInt8)
  return some out

/-- Seals `plaintext` (≤ 16 KiB) under a per-`(appId, svc, key)` wrapping key kept strictly inside
    `VaultStore` (creating the 32-byte key on demand from `newKey32`), returning an opaque AEAD blob. -/
private def copyBytes32 (src : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:32] do
    out := out.push (src.get! i)
  return out

private def sealEnclaveWithKey (stRef : IO.Ref Store) (wk aad plaintext ctxBytes : @& ByteArray) :
    BaseIO (Except StoreErr ByteArray) := do
  let stNow ← stRef.get
  if !stNow.unlocked then return .error .locked
  let nonce ← nextNonce stRef (stNow.dir.dirSeq + 1)
  let mKey : @* Vault.Key256 := ⟨stNow.mk0, stNow.mk1, stNow.mk2, stNow.mk3⟩
  let subKey := deriveEnclaveSubKey mKey wk aad ctxBytes
  match sealEnclavePure subKey aad nonce plaintext with
  | some blob => return .ok blob
  | none => return .error .badArg

def sealEnclaveBlob (stRef : IO.Ref Store) (appId svc key : String)
    (aad plaintext newKey32 : @& ByteArray) : BaseIO (Except StoreErr ByteArray) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || svc.isEmpty || key.isEmpty || isReservedEl2AppId appId then return .error .badArg
  if plaintext.size > enclaveMaxPlaintext then return .error .badArg
  let ns := "enclave:" ++ svc
  let ctxBytes := (appId ++ "\x00" ++ svc ++ "\x00" ++ key).toUTF8
  match ← getRaw stRef false appId ns key (some .wrappedKey) with
  | .ok e =>
    if e.value.size == 32 then sealEnclaveWithKey stRef e.value aad plaintext ctxBytes
    else return .error .corrupt
  | .error .notFound =>
    if newKey32.size != 32 then return .error .badArg
    match ← putRaw stRef false appId ns key .wrappedKey (copyBytes32 newKey32) with
    | .ok () => sealEnclaveWithKey stRef newKey32 aad plaintext ctxBytes
    | .error e => return .error e
  | .error .locked    => return .error .locked
  | .error .badArg    => return .error .badArg
  | .error .wrongKind => return .error .wrongKind
  | .error .ioError   => return .error .ioError
  | .error .full      => return .error .full
  | .error .corrupt   => return .error .corrupt

/-- Unseals `blob` using the non-exportable per-`(appId, svc, key)` wrapping key inside `VaultStore`,
    verifying `aad` and MAC in constant time. Fails closed on any mismatch or tampering. -/
def openEnclaveBlob (stRef : IO.Ref Store) (appId svc key : String)
    (aad blob : @& ByteArray) : BaseIO (Except StoreErr ByteArray) := do
  let st ← stRef.get
  if !st.unlocked then return .error .locked
  if appId.isEmpty || svc.isEmpty || key.isEmpty || isReservedEl2AppId appId then return .error .badArg
  let ns := "enclave:" ++ svc
  let ctxBytes := (appId ++ "\x00" ++ svc ++ "\x00" ++ key).toUTF8
  match ← getRaw stRef false appId ns key (some .wrappedKey) with
  | .error e => return .error e
  | .ok entry =>
    if entry.value.size != 32 then return .error .corrupt
    let stNow ← stRef.get
    if !stNow.unlocked then return .error .locked
    let mKey : @* Vault.Key256 := ⟨stNow.mk0, stNow.mk1, stNow.mk2, stNow.mk3⟩
    let subKey := deriveEnclaveSubKey mKey entry.value aad ctxBytes
    match openEnclavePure subKey aad blob with
    | some pt => return .ok pt
    | none => return .error .corrupt

private def isOkUnit : Except StoreErr Unit → Bool
  | .ok () => true
  | .error _ => false

private def isOkBytes (want : ByteArray) : Except StoreErr ByteArray → Bool
  | .ok got => got == want
  | .error _ => false

private def isErr (want : StoreErr) : Except StoreErr α → Bool
  | .error e => e == want
  | .ok _ => false

private def isOkBool (want : Bool) : Except StoreErr Bool → Bool
  | .ok b => b == want
  | .error _ => false

/-- Self-test verifying:
    1. 256-bit BLAKE3-KDF unlock (PIN + GUID + Trusty KEK) and fail-closed wrong-PIN rejection.
    2. Strict cross-app isolation for `(appId, namespace, key)` across `keychain` & `wrappedKey`.
    3. A/B directory & slab tamper recovery (corrupting newest slot falls back to valid older slot).
    4. Preservation of legacy `SNVC` slots `0..1`. -/
def selfTestVaultStore (scratchBase : UInt64) : BaseIO Bool := do
  let (be, slotsRef) ← mkRamBackend
  let legacy0 := mkFilledBytes 4096 0x5A
  let legacy1 := mkFilledBytes 4096 0xA5
  slotsRef.set (ramPutSlot 1 legacy1 (ramPutSlot 0 legacy0 (← slotsRef.get)))

  let stRef ← init be
  let pin0 : UInt64 := 0x123456789ABCDEF0
  let pin1 : UInt64 := 0x0FEDCBA987654321
  let g0   : UInt64 := 0x0102030405060708
  let g1   : UInt64 := 0x1112131415161718
  let kek0 : UInt64 := 0xA0A1A2A3A4A5A6A7
  let kek1 : UInt64 := 0xB0B1B2B3B4B5B6B7
  let kek2 : UInt64 := 0xC0C1C2C3C4C5C6C7
  let kek3 : UInt64 := 0xD0D1D2D3D4D5D6D7

  let okUnlock1 ← unlock stRef pin0 pin1 g0 g1 true kek0 kek1 kek2 kek3
  let okPutA1 ← putKeychain stRef "app.alpha" "auth" "token" "alpha_secret_tok".toUTF8
  let okPutA2 ← putWrappedKey stRef "app.alpha" "k1" "wrapped_key_alpha".toUTF8
  let okPutB1 ← putKeychain stRef "app.beta" "auth" "token" "beta_secret_tok".toUTF8
  let okPutB2 ← putWrappedKey stRef "app.beta" "k1" "wrapped_key_beta".toUTF8

  let gotA1 ← getKeychain stRef "app.alpha" "auth" "token"
  let gotB1 ← getKeychain stRef "app.beta" "auth" "token"
  let cross1 ← getKeychain stRef "app.alpha" "auth" "missing"
  let cross2 ← getWrappedKey stRef "app.beta" "only_in_alpha"
  let wrongKind ← getWrappedKey stRef "app.alpha" "token"
  let kcAsKey ← get stRef "app.alpha" "kc:auth" "token" (some .wrappedKey)

  let isolationOk :=
    isOkBytes "alpha_secret_tok".toUTF8 gotA1 &&
    isOkBytes "beta_secret_tok".toUTF8 gotB1 &&
    isErr .notFound cross1 &&
    isErr .notFound cross2 &&
    isErr .notFound wrongKind &&
    isErr .wrongKind kcAsKey

  lock stRef
  let lockedReject := isErr .locked (← getKeychain stRef "app.alpha" "auth" "token")
  let stWrong ← init be
  let wrongPinOk := !(← unlock stWrong (pin0 ^^^ 1) pin1 g0 g1 true kek0 kek1 kek2 kek3)
  let noKekOk := !(← unlock stWrong pin0 pin1 g0 g1 false 0 0 0 0)

  let stReopen ← init be
  let reopenOk ← unlock stReopen pin0 pin1 g0 g1 true kek0 kek1 kek2 kek3
  let gotAfterReopen ← getWrappedKey stReopen "app.alpha" "k1"
  let reopenDataOk := isOkBytes "wrapped_key_alpha".toUTF8 gotAfterReopen

  let curDir := (← stReopen.get).dir
  let newestDirSlot : UInt64 := if curDir.activeDir == 0 then dirSlotA else dirSlotB
  let xsBefore ← slotsRef.get
  let failoverOk ←
    match ramFindSlot newestDirSlot xsBefore with
    | none => pure false
    | some dirBlk =>
      let tamperedDir := dirBlk.set! 48 0xFF
      slotsRef.set (ramPutSlot newestDirSlot tamperedDir xsBefore)
      let stFailover ← init be
      let failoverUnlock ← unlock stFailover pin0 pin1 g0 g1 true kek0 kek1 kek2 kek3
      let failoverRead ← getKeychain stFailover "app.beta" "auth" "token"
      pure (failoverUnlock && isOkBytes "beta_secret_tok".toUTF8 failoverRead)

  let xsEnd ← slotsRef.get
  let legacyOk := (ramFindSlot 0 xsEnd == some legacy0) && (ramFindSlot 1 xsEnd == some legacy1)

  let stFinal ← init be
  let finalUnlock ← unlock stFinal pin0 pin1 g0 g1 true kek0 kek1 kek2 kek3
  let delOk := finalUnlock && isOkBool true (← deleteKeychain stFinal "app.alpha" "auth" "token")
  let goneOk := isErr .notFound (← getKeychain stFinal "app.alpha" "auth" "token")

  -- 5. Reserved EL2-only `__el2.btc` blocking + hardware-KEK sealing round-trip & tamper rejection
  let hwKek32 := mkFilledBytes 32 0x7B
  let wrongKek32 := hwKek32.set! 0 0x7A
  let badLenKek := mkFilledBytes 16 0x7B
  let btcSecret := "btc_hw_sealed_entropy_32B_vector!".toUTF8

  let guestBlockedOk :=
    isReservedEl2AppId el2BtcAppId &&
    isReservedEl2AppId "__el2.other" &&
    !isReservedEl2AppId "__el2_policy__" &&
    !isReservedEl2AppId "com.btcswift.app" &&
    isErr .badArg (← put stFinal el2BtcAppId "wallet" "entropy" .wrappedKey btcSecret) &&
    isErr .badArg (← putKeychain stFinal el2BtcAppId "wallet" "entropy" btcSecret) &&
    isErr .badArg (← putWrappedKey stFinal el2BtcAppId "entropy" btcSecret)

  let hwPutOk := isOkUnit (← putHwSealed stFinal el2BtcAppId "wallet" "entropy" (some hwKek32) btcSecret)
  let guestStillBlockedOk :=
    isErr .badArg (← get stFinal el2BtcAppId "wallet" "entropy") &&
    isErr .badArg (← getWrappedKey stFinal el2BtcAppId "entropy") &&
    isErr .badArg (← listKeys stFinal el2BtcAppId "wallet") &&
    isErr .badArg (← delete stFinal el2BtcAppId "wallet" "entropy")

  let hwRoundTripOk := isOkBytes btcSecret (← getHwSealed stFinal el2BtcAppId "wallet" "entropy" (some hwKek32))
  let hwWrongKekRejectOk :=
    isErr .corrupt (← getHwSealed stFinal el2BtcAppId "wallet" "entropy" (some wrongKek32)) &&
    isErr .corrupt (← getHwSealed stFinal el2BtcAppId "wallet" "entropy" none) &&
    isErr .badArg (← getHwSealed stFinal el2BtcAppId "wallet" "entropy" (some badLenKek)) &&
    isErr .badArg (← putHwSealed stFinal el2BtcAppId "wallet" "bad" (some badLenKek) btcSecret)

  -- Cross-key swap tamper + 1-bit ciphertext tamper rejection on raw entry
  let hwTamperRejectOk ←
    match ← getRaw stFinal true el2BtcAppId "wallet" "entropy" (some .wrappedKey) with
    | .error _ => pure false
    | .ok rawEnt =>
      let _ ← putRaw stFinal true el2BtcAppId "wallet" "swapped_key" .wrappedKey rawEnt.value
      let swapRej := isErr .corrupt (← getHwSealed stFinal el2BtcAppId "wallet" "swapped_key" (some hwKek32))
      let flipped := rawEnt.value.set! hwSealHdrBytes ((rawEnt.value.get! hwSealHdrBytes) ^^^ 0x01)
      let _ ← putRaw stFinal true el2BtcAppId "wallet" "entropy" .wrappedKey flipped
      let flipRej := isErr .corrupt (← getHwSealed stFinal el2BtcAppId "wallet" "entropy" (some hwKek32))
      let delHw := isOkBool true (← deleteHwSealed stFinal el2BtcAppId "wallet" "entropy")
      let goneHw := isErr .notFound (← getHwSealed stFinal el2BtcAppId "wallet" "entropy" (some hwKek32))
      pure (swapRej && flipRej && delHw && goneHw)

  -- Software/QEMU (`hwKek? = none`) vs all-zero 32B KEK domain separation check
  let zeroKek32 := mkFilledBytes 32 0x00
  let swSealOk ← do
    let p1 ← putEl2Btc stFinal "wallet" "qemu_seed" none btcSecret
    let g1 ← getEl2Btc stFinal "wallet" "qemu_seed" none
    let gZero ← getEl2Btc stFinal "wallet" "qemu_seed" (some zeroKek32)
    pure (isOkUnit p1 && isOkBytes btcSecret g1 && isErr .corrupt gZero)

  let allOk :=
    okUnlock1 &&
    isOkUnit okPutA1 && isOkUnit okPutA2 && isOkUnit okPutB1 && isOkUnit okPutB2 &&
    isolationOk && lockedReject && wrongPinOk && noKekOk &&
    reopenOk && reopenDataOk && failoverOk && legacyOk && delOk && goneOk &&
    guestBlockedOk && hwPutOk && guestStillBlockedOk &&
    hwRoundTripOk && hwWrongKekRejectOk && hwTamperRejectOk && swSealOk
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU VaultStore : "
    Console.println scratchBase
      (if allOk then "PASS (256-bit A/B klog + cross-app isolation + __el2.btc HW-KEK seal)" else "FAIL")
  return allOk

end VaultStore

end SiloEl2
