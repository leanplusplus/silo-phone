import SiloPlatform.Types

/-! Byte-array reads and writes that stop when the index is past the end.

    `lean-silicon` v0.2.2 compiles an out-of-range `ByteArray.get!` to the constant 0 and an
    out-of-range `ByteArray.set!` to "do nothing"; it never calls the runtime's panic functions.
    The `@[csimp]` theorems below make every module that imports this file use a checked version
    that panics instead. Both versions are proved equal, so no proof or caller changes. -/

namespace SiloPlatform

@[noinline, never_extract] def badByteRead (_i : Nat) : UInt8 :=
  panicCore "byte read past the end"

@[noinline, never_extract] def badByteWrite (b : ByteArray) : ByteArray :=
  have : Inhabited ByteArray := ⟨b⟩
  panicCore "byte write past the end"

@[inline] def byteGetOrStop (b : @& ByteArray) (i : @& Nat) : UInt8 :=
  if h : i < b.size then b.get i h else badByteRead i

@[inline] def byteSetOrStop (b : ByteArray) (i : @& Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else badByteWrite b

@[csimp] theorem get!_eq_byteGetOrStop : @ByteArray.get! = @byteGetOrStop := by
  funext ⟨bs⟩ i
  unfold byteGetOrStop
  split
  · next h => exact getElem!_pos bs i h
  · next h => exact getElem!_neg bs i h

@[csimp] theorem set!_eq_byteSetOrStop : @ByteArray.set! = @byteSetOrStop := by
  funext ⟨bs⟩ i v
  unfold byteSetOrStop
  split
  · next h => simp [ByteArray.set!, ByteArray.set, Array.set!_eq_setIfInBounds, Array.setIfInBounds, show i < bs.size from h]
  · next h =>
    have h' : ¬ i < bs.size := h
    simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds, h', badByteWrite, panicCore, default]

/-! `b[i]!` does not go through `get!`: the default instance gives 0 past the end by itself, so
    these two take its place. -/

instance : GetElem? ByteArray Nat UInt8 fun b i => i < b.size where
  getElem? b i := if h : i < b.size then some b[i] else none
  getElem! b i := byteGetOrStop b i

instance : GetElem? ByteArray USize UInt8 fun b i => i.toFin < b.size where
  getElem? b i := if h : i.toFin < b.size then some b[i] else none
  getElem! b i := byteGetOrStop b i.toNat

/-! `SiloPlatform.Types` compiled its readers before the theorems above existed, so they are
    restated here to pick up the checked reads. -/

@[inline] def read16BeOrStop (b : @& ByteArray) (off : Nat) : UInt16 :=
  ((b.get! off).toUInt16 <<< 8) ||| (b.get! (off + 1)).toUInt16

@[inline] def read32BeOrStop (b : @& ByteArray) (off : Nat) : UInt32 :=
  ((b.get! off).toUInt32 <<< 24) |||
  ((b.get! (off + 1)).toUInt32 <<< 16) |||
  ((b.get! (off + 2)).toUInt32 <<< 8) |||
  (b.get! (off + 3)).toUInt32

@[inline] def read16LeOrStop (b : @& ByteArray) (off : Nat) : UInt16 :=
  (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)

@[inline] def read32LeOrStop (b : @& ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

@[inline] def read64LeOrStop (b : @& ByteArray) (off : Nat) : UInt64 :=
  (read32LeOrStop b off).toUInt64 ||| ((read32LeOrStop b (off + 4)).toUInt64 <<< 32)

@[csimp] theorem read16Be_eq : @read16Be = @read16BeOrStop := rfl
@[csimp] theorem read32Be_eq : @read32Be = @read32BeOrStop := rfl
@[csimp] theorem read16Le_eq : @read16Le = @read16LeOrStop := rfl
@[csimp] theorem read32Le_eq : @read32Le = @read32LeOrStop := rfl
@[csimp] theorem read64Le_eq : @read64Le = @read64LeOrStop := rfl

end SiloPlatform
