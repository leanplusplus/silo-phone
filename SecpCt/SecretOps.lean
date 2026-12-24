import SecpCt.Field
import SecpCt.Scalar

/-! # Field elements and scalars as secret types (`SecpCt.SecretOps`)

`SecretFe` and `SecretSc` are `Fe` and `Sc` again, four words each, marked `@[secret]` for the fork's compiler
(`doc/dev/secret.md` in the Lean fork): a value of one is held by exactly one owner (`@*`) or lent (`@&`), never
shared; a function marked `@[secret]` may not branch on its words, index memory by them, divide by them or
hand them to a function that is not marked; and the cell is zeroed when its owner drops it.

Every operation here writes its result into a cell it was given (`…InPlace`): the binary audit
(`lean-bincheck`) follows a secret only into memory it knows the owner of, which is a cell that came in as a
parameter. What each computes is the corresponding function of `SecpCt/Field.lean` or `SecpCt/Scalar.lean`,
proved in `SecpCt/SecretProofs.lean`.

A secret leaves this file by `declassify%`, each with its reason: the one-bit verdicts (`ctEq`, `isBelowN`,
`isKey`, `isZero` of a field element and of a scalar), in `SecretFe.reveal` the coordinates of a point that is
published (a public key, a signature's R), and in `SecretSc.reveal` the `s` of a signature. -/

namespace SecpCt

@[secret]
structure SecretFe where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

@[secret]
structure SecretSc where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

/-- Eight words: the product of two scalars before it is reduced, and the cell a multiplication is done in. -/
@[secret]
structure SecretWide where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64

/-! ## Spec-Only Conversions (Erased, Noncomputable) -/

noncomputable def SecretFe.toFe (a : SecretFe) : Fe :=
  ⟨a.a0, a.a1, a.a2, a.a3⟩

noncomputable def SecretSc.toSc (a : SecretSc) : Sc :=
  ⟨a.a0, a.a1, a.a2, a.a3⟩

/-- The scalar in a wide cell's low four words. -/
noncomputable def SecretWide.low (t : SecretWide) : Sc :=
  ⟨t.w0, t.w1, t.w2, t.w3⟩

/-- A wide cell's eight words, as `Sc.mulWide4` returns a product. -/
noncomputable def SecretWide.words (t : SecretWide) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (t.w0, t.w1, t.w2, t.w3, t.w4, t.w5, t.w6, t.w7)

/-! ## `@[inline, secret]` Word Helpers (Exact Match to `SecpCt.Word`) -/

@[inline, secret]
def sCarryOf (a b s : UInt64) : UInt64 :=
  ((a &&& b) ||| ((a ||| b) &&& ~~~s)) >>> 63

@[inline, secret]
def sBorrowOf (a b d : UInt64) : UInt64 :=
  ((~~~a &&& b) ||| ((~~~a ||| b) &&& d)) >>> 63

@[inline, secret]
def sMask (bit : UInt64) : UInt64 :=
  CT.mask64 bit

@[inline, secret]
def sSelect (m a b : UInt64) : UInt64 :=
  CT.select64 m a b

/-- `mulAdd`, with `b` read through the barrier each time. A product is made from 32-bit halves, and a C
compiler that sees the same `b` in all four rows of a multiplication splits it once and keeps both halves in
registers throughout. On arm64 without the vector registers (`-mgeneral-regs-only`, how EL2 is built) that is
more than there are, and it puts secret words on the stack, where nothing wipes them. Behind the barrier each
use is a value of its own, split where it is used. -/
@[inline] def mulAddHeld (a b c d : UInt64) : UInt64 × UInt64 := mulAdd a (CT.barrier64 b) c d

/-- The four words `Fe.mul` hands to `canon`, the product by `mulAddHeld`. -/
@[inline] def Fe.mulWords (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (k, t0) := mulAddHeld a0 b0 0 0
  let (k, r1) := mulAddHeld a0 b1 k 0
  let (k, r2) := mulAddHeld a0 b2 k 0
  let (r4, r3) := mulAddHeld a0 b3 k 0
  let (k, t1) := mulAddHeld a1 b0 r1 0
  let (k, r2) := mulAddHeld a1 b1 r2 k
  let (k, r3) := mulAddHeld a1 b2 r3 k
  let (r5, r4) := mulAddHeld a1 b3 r4 k
  let (k, t2) := mulAddHeld a2 b0 r2 0
  let (k, r3) := mulAddHeld a2 b1 r3 k
  let (k, r4) := mulAddHeld a2 b2 r4 k
  let (r6, r5) := mulAddHeld a2 b3 r5 k
  let (k, t3) := mulAddHeld a3 b0 r3 0
  let (k, t4) := mulAddHeld a3 b1 r4 k
  let (k, t5) := mulAddHeld a3 b2 r5 k
  let (t7, t6) := mulAddHeld a3 b3 r6 k
  let (k, u0) := mulAdd t4 Fe.c t0 0
  let (k, u1) := mulAdd t5 Fe.c t1 k
  let (k, u2) := mulAdd t6 Fe.c t2 k
  let (u4, u3) := mulAdd t7 Fe.c t3 k
  let (h, l) := mulWide u4 Fe.c
  let (u0, k) := adc u0 l 0
  let (u1, k) := adc u1 h k
  let (u2, k) := adc u2 0 k
  let (u3, k) := adc u3 0 k
  let (u0, k) := adc u0 (Fe.c &&& mask k) 0
  let (u1, k) := adc u1 0 k
  let (u2, k) := adc u2 0 k
  let (u3, _) := adc u3 0 k
  (u0, u1, u2, u3)

/-! ## `@[secret]` Field Kernels (`SecretFe`, mod `P = 2^256 - 2^32 - 977`) -/

namespace SecretFe

@[inline, secret]
def canonInPlace (u0 u1 u2 u3 : UInt64) : @* SecretFe :=
  let v0 := u0 + Fe.c
  let k0 := sCarryOf u0 Fe.c v0
  let v1 := u1 + k0
  let k1 := sCarryOf u1 0 v1
  let v2 := u2 + k1
  let k2 := sCarryOf u2 0 v2
  let v3 := u3 + k2
  let k3 := sCarryOf u3 0 v3
  let m := sMask k3
  ⟨sSelect m v0 u0, sSelect m v1 u1, sSelect m v2 u2, sSelect m v3 u3⟩

/-- Branchless constant-time field addition mod `P`, updating `@* SecretFe` in place. -/
@[noinline, secret]
def addInPlace (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let s0 := a.a0 + b.a0
  let k0 := sCarryOf a.a0 b.a0 s0
  let s1 := a.a1 + b.a1 + k0
  let k1 := sCarryOf a.a1 b.a1 s1
  let s2 := a.a2 + b.a2 + k1
  let k2 := sCarryOf a.a2 b.a2 s2
  let s3 := a.a3 + b.a3 + k2
  let k3 := sCarryOf a.a3 b.a3 s3
  let c0 := Fe.c &&& sMask k3
  let r0 := s0 + c0
  let ck0 := sCarryOf s0 c0 r0
  let r1 := s1 + ck0
  let ck1 := sCarryOf s1 0 r1
  let r2 := s2 + ck1
  let ck2 := sCarryOf s2 0 r2
  let r3 := s3 + ck2
  canonInPlace r0 r1 r2 r3

/-- Branchless constant-time field subtraction mod `P`, updating `@* SecretFe` in place. -/
@[noinline, secret]
def subInPlace (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let d0 := a.a0 - b.a0
  let k0 := sBorrowOf a.a0 b.a0 d0
  let d1 := a.a1 - b.a1 - k0
  let k1 := sBorrowOf a.a1 b.a1 d1
  let d2 := a.a2 - b.a2 - k1
  let k2 := sBorrowOf a.a2 b.a2 d2
  let d3 := a.a3 - b.a3 - k2
  let k3 := sBorrowOf a.a3 b.a3 d3
  let c0 := Fe.c &&& sMask k3
  let r0 := d0 - c0
  let ck0 := sBorrowOf d0 c0 r0
  let r1 := d1 - ck0
  let ck1 := sBorrowOf d1 0 r1
  let r2 := d2 - ck1
  let ck2 := sBorrowOf d2 0 r2
  let r3 := d3 - ck2
  ⟨r0, r1, r2, r3⟩

/-- Branchless constant-time selection (`bit = 1` picks `a`, `bit = 0` picks `b`). -/
@[noinline, secret]
def chooseInPlace (bit : UInt64) (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let m := sMask bit
  ⟨sSelect m a.a0 b.a0, sSelect m a.a1 b.a1, sSelect m a.a2 b.a2, sSelect m a.a3 b.a3⟩

/-- Branchless constant-time equality on two borrowed `@& SecretFe` handles (`1` iff equal). -/
@[noinline, secret]
def ctEq (a b : @& SecretFe) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "feCtEq" (CT.isZero64 d)

/-- Non-escaping temporary `@[secret] SecretFe` allocated on the C stack (`LEAN_STACK_CTOR`,
`0` `lean_alloc_ctor`, `0` `mi_free`) and wiped (`lean_memzero_explicit`, 32/32 B) on return. -/
@[noinline, secret]
def tempStackEq (a b : @& SecretFe) (m : UInt64) : UInt64 :=
  let tmp : @* SecretFe := ⟨a.a0 ^^^ m, a.a1 ^^^ m, a.a2 ^^^ m, a.a3 ^^^ m⟩
  ctEq tmp b

/-- `b := a · b`, in `b`'s cell. -/
@[noinline, secret]
def mulInPlace (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  let u := Fe.mulWords a.a0 a.a1 a.a2 a.a3 b.a0 b.a1 b.a2 b.a3
  canonInPlace u.1 u.2.1 u.2.2.1 u.2.2.2

/-- `b := a`, in `b`'s cell. -/
@[noinline, secret]
def setInPlace (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  chooseInPlace 1 a b

@[inline, secret] def mulTo (a b : @& SecretFe) (t : @* SecretFe) : @* SecretFe := mulInPlace a (setInPlace b t)
@[inline, secret] def addTo (a b : @& SecretFe) (t : @* SecretFe) : @* SecretFe := addInPlace a (setInPlace b t)
@[inline, secret] def subTo (a b : @& SecretFe) (t : @* SecretFe) : @* SecretFe := subInPlace a (setInPlace b t)

/-- 1 if the element is zero, else 0: whether a point is the point at infinity is public. -/
@[noinline, secret]
def isZero (a : @& SecretFe) : UInt64 :=
  declassify% "whether a published point (a public key, a signature's R) is the point at infinity" (CT.isZero64 (a.a0 ||| a.a1 ||| a.a2 ||| a.a3))

/-- A cell holding a value that is not secret. -/
@[noinline]
def ofFe (a : Fe) : @* SecretFe := ⟨a.a0, a.a1, a.a2, a.a3⟩

/-- The value in a cell, for a value that is public by what it is: a coordinate of a public key, or of the
point R of a signature. R's x is in the signature. Its y, as it comes off the ladder, says one thing the
signature does not: whether the number the signature is made with was negated to make that y even. BIP 340's
reference signing and libsecp256k1 treat R as public in the same way. -/
@[noinline]
def reveal (a : @& SecretFe) : Fe :=
  ⟨declassify% "coordinate of a published point (a public key, a signature's R), word 0" a.a0,
   declassify% "coordinate of a published point (a public key, a signature's R), word 1" a.a1,
   declassify% "coordinate of a published point (a public key, a signature's R), word 2" a.a2,
   declassify% "coordinate of a published point (a public key, a signature's R), word 3" a.a3⟩

end SecretFe

/-- The four words of `Sc.neg`: `N − a`, and zero for zero. -/
@[inline] def Sc.negWords (a0 a1 a2 a3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let (t0, b) := sbb Sc.n0 a0 0
  let (t1, b) := sbb Sc.n1 a1 b
  let (t2, b) := sbb Sc.n2 a2 b
  let (t3, _) := sbb Sc.n3 a3 b
  let m := mask ((nonzero (a0 ||| a1 ||| a2 ||| a3) ^^^ 1) ^^^ 1)
  (t0 &&& m, t1 &&& m, t2 &&& m, t3 &&& m)

/-- `mulRow`, by `mulAddHeld`. -/
@[inline] def mulRowHeld (a u0 u1 u2 u3 r0 r1 r2 r3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (k, s0) := mulAddHeld a u0 r0 0
  let (k, s1) := mulAddHeld a u1 r1 k
  let (k, s2) := mulAddHeld a u2 r2 k
  let (hi, s3) := mulAddHeld a u3 r3 k
  (s0, s1, s2, s3, hi)

/-- The eight words of `Sc.mulWide4`, by `mulAddHeld`. -/
@[inline] def Sc.mulWideHeld (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (t0, r1, r2, r3, r4) := mulRowHeld a0 b0 b1 b2 b3 0 0 0 0
  let (t1, r2, r3, r4, r5) := mulRowHeld a1 b0 b1 b2 b3 r1 r2 r3 r4
  let (t2, r3, r4, r5, r6) := mulRowHeld a2 b0 b1 b2 b3 r2 r3 r4 r5
  let (t3, t4, t5, t6, t7) := mulRowHeld a3 b0 b1 b2 b3 r3 r4 r5 r6
  (t0, t1, t2, t3, t4, t5, t6, t7)

/-! ## `@[secret]` Scalar Kernels (`SecretSc`, mod `N`) -/

namespace SecretSc

@[inline, secret]
def reduceOnceInPlace (u0 u1 u2 u3 k : UInt64) : @* SecretSc :=
  let t0 := u0 - Sc.n0
  let b0 := sBorrowOf u0 Sc.n0 t0
  let t1 := u1 - Sc.n1 - b0
  let b1 := sBorrowOf u1 Sc.n1 t1
  let t2 := u2 - Sc.n2 - b1
  let b2 := sBorrowOf u2 Sc.n2 t2
  let t3 := u3 - Sc.n3 - b2
  let below := sBorrowOf u3 Sc.n3 t3
  let m := sMask (k ||| (below ^^^ 1))
  ⟨sSelect m t0 u0, sSelect m t1 u1, sSelect m t2 u2, sSelect m t3 u3⟩

/-- Branchless constant-time scalar addition mod `N`, updating `@* SecretSc` in place. -/
@[noinline, secret]
def addInPlace (a : @& SecretSc) (b : @* SecretSc) : @* SecretSc :=
  let s0 := a.a0 + b.a0
  let k0 := sCarryOf a.a0 b.a0 s0
  let s1 := a.a1 + b.a1 + k0
  let k1 := sCarryOf a.a1 b.a1 s1
  let s2 := a.a2 + b.a2 + k1
  let k2 := sCarryOf a.a2 b.a2 s2
  let s3 := a.a3 + b.a3 + k2
  let k3 := sCarryOf a.a3 b.a3 s3
  reduceOnceInPlace s0 s1 s2 s3 k3

/-- Branchless constant-time selection (`bit = 1` picks `a`, `bit = 0` picks `b`). -/
@[noinline, secret]
def chooseInPlace (bit : UInt64) (a : @& SecretSc) (b : @* SecretSc) : @* SecretSc :=
  let m := sMask bit
  ⟨sSelect m a.a0 b.a0, sSelect m a.a1 b.a1, sSelect m a.a2 b.a2, sSelect m a.a3 b.a3⟩

/-- Branchless constant-time equality on two borrowed `@& SecretSc` handles (`1` iff equal). -/
@[noinline, secret]
def ctEq (a b : @& SecretSc) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  declassify% "scCtEq" (CT.isZero64 d)

/-- Branchless constant-time check returning `1` iff `s < N`, else `0`. -/
@[noinline, secret]
def isBelowN (s : @& SecretSc) : UInt64 :=
  let t0 := s.a0 - Sc.n0
  let b0 := sBorrowOf s.a0 Sc.n0 t0
  let t1 := s.a1 - Sc.n1 - b0
  let b1 := sBorrowOf s.a1 Sc.n1 t1
  let t2 := s.a2 - Sc.n2 - b1
  let b2 := sBorrowOf s.a2 Sc.n2 t2
  let t3 := s.a3 - Sc.n3 - b2
  let below := sBorrowOf s.a3 Sc.n3 t3
  declassify% "scBelowN" below

/-- Stack-allocated `@* SecretSc` wrapper for checking 4 little-endian words against `N`
(`LEAN_STACK_CTOR`, `0` heap allocs, `lean_memzero_explicit` 32/32 B wiped on exit). -/
@[noinline, secret]
def isBelowNWords (u0 u1 u2 u3 : UInt64) : UInt64 :=
  let tmp : @* SecretSc := ⟨u0, u1, u2, u3⟩
  isBelowN tmp

/-- Branchless constant-time check returning `1` iff `1 ≤ s < N`, else `0`. -/
@[noinline, secret]
def isKey (s : @& SecretSc) : UInt64 :=
  let t0 := s.a0 - Sc.n0
  let b0 := sBorrowOf s.a0 Sc.n0 t0
  let t1 := s.a1 - Sc.n1 - b0
  let b1 := sBorrowOf s.a1 Sc.n1 t1
  let t2 := s.a2 - Sc.n2 - b1
  let b2 := sBorrowOf s.a2 Sc.n2 t2
  let t3 := s.a3 - Sc.n3 - b2
  let below := sBorrowOf s.a3 Sc.n3 t3
  let nz := CT.isZero64 (s.a0 ||| s.a1 ||| s.a2 ||| s.a3) ^^^ 1
  declassify% "scIsKey" (below &&& nz)

/-- The four words of 32 bytes, most significant byte first, as they stand (not reduced). -/
@[noinline]
def load (b : @& ByteArray) : @* SecretSc := ⟨wordAt b 24, wordAt b 16, wordAt b 8, wordAt b 0⟩

/-- A cell holding a scalar that is already out in the open, for a result that is to be secret from here on. -/
@[noinline]
def ofSc (s : Sc) : @* SecretSc := ⟨s.a0, s.a1, s.a2, s.a3⟩

/-- `s := s mod N` for any four words, in `s`'s cell. -/
@[noinline, secret]
def reduceInPlace (s : @* SecretSc) : @* SecretSc :=
  reduceOnceInPlace s.a0 s.a1 s.a2 s.a3 0

/-! Multiplying two scalars is three steps on a wide cell `t`, because one function doing all of it needs
every register, the C compiler then keeps the address of the result's cell on the stack, and the binary audit
no longer knows the store through it goes to a secret cell: `SecretWide.setLowInPlace b t`,
`SecretWide.mulInPlace a t`, `reduceWideInPlace t out`, which leave `a · b mod N` in `out`. -/

/-- `out := t mod N` for the eight words of a product, in `out`'s cell. `out`'s own words are read and
discarded by a mask of all ones, through the barrier: a cell whose words are not read is not written in
place but freed and made again. -/
@[noinline, secret]
def reduceWideInPlace (t : @& SecretWide) (out : @* SecretSc) : @* SecretSc :=
  let r := Sc.reduceWide t.w0 t.w1 t.w2 t.w3 t.w4 t.w5 t.w6 t.w7
  let m := sMask 1
  ⟨sSelect m r.a0 out.a0, sSelect m r.a1 out.a1, sSelect m r.a2 out.a2, sSelect m r.a3 out.a3⟩

/-- `a := −a` if `bit` is 1, `a` if it is 0, in `a`'s cell: both are computed and one is kept by a mask. -/
@[noinline, secret]
def negIfInPlace (bit : UInt64) (a : @* SecretSc) : @* SecretSc :=
  let n := Sc.negWords a.a0 a.a1 a.a2 a.a3
  let m := sMask bit
  ⟨sSelect m n.1 a.a0, sSelect m n.2.1 a.a1, sSelect m n.2.2.1 a.a2, sSelect m n.2.2.2 a.a3⟩

/-- `a := N − a` if `a > (N − 1)/2`, else `a`, in `a`'s cell: low-S normalization (BIP 146) computed
branchlessly without declassifying whether `a` was in the upper half. -/
@[noinline, secret]
def lowSInPlace (a : @* SecretSc) : @* SecretSc :=
  let d0 := Sc.half0 - a.a0
  let b0 := sBorrowOf Sc.half0 a.a0 d0
  let d1 := Sc.half1 - a.a1 - b0
  let b1 := sBorrowOf Sc.half1 a.a1 d1
  let d2 := Sc.half2 - a.a2 - b1
  let b2 := sBorrowOf Sc.half2 a.a2 d2
  let d3 := Sc.half3 - a.a3 - b2
  let high := sBorrowOf Sc.half3 a.a3 d3
  let n := Sc.negWords a.a0 a.a1 a.a2 a.a3
  let m := sMask high
  ⟨sSelect m n.1 a.a0, sSelect m n.2.1 a.a1, sSelect m n.2.2.1 a.a2, sSelect m n.2.2.2 a.a3⟩

/-- 1 if the scalar is zero, else 0: a verdict. For the number a signature is made with, which is zero with
probability 2⁻²⁵⁶ and refused when it is. -/
@[noinline, secret]
def isZero (a : @& SecretSc) : UInt64 :=
  declassify% "whether the nonce is zero, in which case there is no signature" (CT.isZero64 (a.a0 ||| a.a1 ||| a.a2 ||| a.a3))

/-- The scalar out in the open: for the `s` of a signature, which is published. -/
@[noinline]
def reveal (a : @& SecretSc) : Sc :=
  ⟨declassify% "the s of a signature, which is published" a.a0, declassify% "the s of a signature, which is published" a.a1,
   declassify% "the s of a signature, which is published" a.a2, declassify% "the s of a signature, which is published" a.a3⟩

/-- Serialize a secret scalar cell directly to 32 big-endian bytes at an explicit serialization boundary
(BIP 32 child keys, BIP 86 / BIP 352 tweaked keys), without extracting a plain `Sc`. -/
@[noinline]
def toBytes (a : @& SecretSc) : ByteArray :=
  let a3 := declassify% "key byte serialization at explicit boundary, word 3" a.a3
  let a2 := declassify% "key byte serialization at explicit boundary, word 2" a.a2
  let a1 := declassify% "key byte serialization at explicit boundary, word 1" a.a1
  let a0 := declassify% "key byte serialization at explicit boundary, word 0" a.a0
  pushWord (pushWord (pushWord (pushWord (ByteArray.emptyWithCapacity 32) a3) a2) a1) a0

/-- Bit `i` of the scalar (1 or 0), for a position that is not a secret. -/
@[inline, secret]
def bitAt (k : @& SecretSc) (i : @pub UInt64) : UInt64 :=
  let word := if i < 64 then k.a0 else if i < 128 then k.a1 else if i < 192 then k.a2 else k.a3
  (word >>> (i &&& 63)) &&& 1

end SecretSc

namespace SecretWide

/-- `t`'s low four words := `b`, in `t`'s cell; the high four are kept. -/
@[noinline, secret]
def setLowInPlace (b : @& SecretSc) (t : @* SecretWide) : @* SecretWide :=
  let m := sMask 1
  ⟨sSelect m b.a0 t.w0, sSelect m b.a1 t.w1, sSelect m b.a2 t.w2, sSelect m b.a3 t.w3, t.w4, t.w5, t.w6, t.w7⟩

/-- `t := a · (t's low four words)`, all eight words of the product, in `t`'s cell. -/
@[noinline, secret]
def mulInPlace (a : @& SecretSc) (t : @* SecretWide) : @* SecretWide :=
  let p := Sc.mulWideHeld a.a0 a.a1 a.a2 a.a3 t.w0 t.w1 t.w2 t.w3
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩

/-- A new wide cell, every word `fill` (a value that is not secret: zero, to start with). A function and not
a constant: a constant is made once and shared, and a cell has one owner. -/
@[noinline]
def filled (fill : UInt64) : @* SecretWide := ⟨fill, fill, fill, fill, fill, fill, fill, fill⟩

end SecretWide

/-- Running power and wide scratch cell for constant-time scalar exponentiation modulo N (`SecretSc.inv`). -/
@[secret]
structure SecretScPow where
  r : @* SecretSc
  wide : @* SecretWide

namespace SecretScPow

def square (st : @* SecretScPow) : @* SecretScPow :=
  let ⟨r, wide⟩ := st
  let wide := SecretWide.mulInPlace r (SecretWide.setLowInPlace r wide)
  let r := SecretSc.reduceWideInPlace wide r
  ⟨r, wide⟩

def mul (a : @& SecretSc) (st : @* SecretScPow) : @* SecretScPow :=
  let ⟨r, wide⟩ := st
  let wide := SecretWide.mulInPlace r (SecretWide.setLowInPlace a wide)
  let r := SecretSc.reduceWideInPlace wide r
  ⟨r, wide⟩

def result (st : @* SecretScPow) : @* SecretSc :=
  let ⟨r, _⟩ := st
  r

end SecretScPow

namespace SecretSc

/-- `st.r` squared and (where the bit of public `word` is set) multiplied by `a`, once for each of the low `i`
bits of `word`, most significant first. Every arithmetic step runs in-place on `st.r` and `st.wide`. -/
def powerFrom (a : @& SecretSc) (word : UInt64) (i : UInt64) (st : @* SecretScPow) : @* SecretScPow :=
  if h : 0 < i then
    let st := SecretScPow.square st
    powerFrom a word (i - 1) (if (word >>> (i - 1)) &&& 1 == 1 then SecretScPow.mul a st else st)
  else st
termination_by i.toNat
decreasing_by
  have pos : 0 < i.toNat := UInt64.lt_iff_toNat_lt.mp h
  have one : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr pos
  rw [UInt64.toNat_sub_of_le _ _ one]
  exact Nat.sub_lt pos Nat.one_pos

/-- `1/a` modulo N, as `a` to the power N − 2 in secret cells; zero for zero. Every squaring and
multiplication runs through `SecretWide.setLowInPlace`, `SecretWide.mulInPlace`, and `reduceWideInPlace`. -/
def inv (a : @& SecretSc) : @* SecretSc :=
  let st : @* SecretScPow := ⟨ofSc Sc.one, SecretWide.filled 0⟩
  let st := powerFrom a 0xFFFFFFFFFFFFFFFF 64 st
  let st := powerFrom a 0xFFFFFFFFFFFFFFFE 64 st
  let st := powerFrom a 0xBAAEDCE6AF48A03B 64 st
  let st := powerFrom a 0xBFD25E8CD036413F 64 st
  SecretScPow.result st

end SecretSc

end SecpCt
