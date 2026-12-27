import SecpCt.SecretLadderSteps

/-! # Multiplying a point by a secret scalar, under secret types (`SecpCt.SecretLadder`)

`SecretSc.mulAffine k p` is `(Point.mul k p).affine` for a `k` held in secret words: the 256 steps of the
ladder, the division by z, and the two coordinates read off, all on the cells of a `SecretLadder`
(`SecpCt/SecretLadderSteps.lean`). The only branches are on the loop positions and on the bits of the
exponent P − 2, neither of which is secret. The coordinates of the result and whether it is the point at
infinity are public, and are the only things that leave: `SecretLadder.revealAffine`.

`SecpCt/SecretLadderProofs.lean` proves it equal to `Point.mul` and `Point.affine`. -/

namespace SecpCt

namespace SecretLadder
open SecretFe

@[inline, secret]
def double (w : @* SecretLadder) : @* SecretLadder :=
  double5 (double4 (double3 (double2 (double1 w))))

@[inline, secret]
def add (w : @* SecretLadder) : @* SecretLadder :=
  add12 (add11 (add10 (add9 (add8 (add7 (add6 (add5 (add4 (add3 (add2 (add1 w)))))))))))

@[noinline, secret]
def run (k : @& SecretSc) (i : @pub UInt64) (w : @* SecretLadder) : @* SecretLadder :=
  if h : 0 < i then run k (i - 1) (choose (k.bitAt (i - 1)) (add (double w))) else w
termination_by i.toNat
decreasing_by
  have pos : 0 < i.toNat := UInt64.lt_iff_toNat_lt.mp h
  have one : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr pos
  rw [UInt64.toNat_sub_of_le _ _ one]
  exact Nat.sub_lt pos Nat.one_pos

@[noinline, secret]
def powerFrom (word : @pub UInt64) (i : @pub UInt64) (w : @* SecretLadder) : @* SecretLadder :=
  if h : 0 < i then
    let w := powerSquare w
    powerFrom word (i - 1) (if 0 < ((word >>> (i - 1)) &&& 1) then powerMultiply w else w)
  else w
termination_by i.toNat
decreasing_by
  have pos : 0 < i.toNat := UInt64.lt_iff_toNat_lt.mp h
  have one : (1 : UInt64) ≤ i := UInt64.le_iff_toNat_le.mpr pos
  rw [UInt64.toNat_sub_of_le _ _ one]
  exact Nat.sub_lt pos Nat.one_pos

/-- `t0 := 1/z`, as `z` to the power P − 2. -/
@[noinline, secret]
def invert (w : @* SecretLadder) : @* SecretLadder :=
  powerFrom 0xFFFFFFFEFFFFFC2D 64 (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerFrom 0xFFFFFFFFFFFFFFFF 64
    (powerFrom 0xFFFFFFFFFFFFFFFF 64 (powerStart w))))

/-- The cells for multiplying the point `p`, which is not secret, with the running point at infinity. -/
@[noinline]
def start (p : Point) : @* SecretLadder :=
  ⟨ofFe Fe.zero, ofFe Fe.one, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero,
   ofFe p.x, ofFe p.y, ofFe p.z, ofFe Point.b3, ofFe Fe.one,
   ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero, ofFe Fe.zero⟩

/-- The running point's x and y and whether it is the point at infinity, once `affineStep` has run. -/
@[noinline]
def revealAffine (w : @& SecretLadder) : Fe × Fe × UInt64 :=
  (reveal w.t1, reveal w.t2, isZero w.z)

end SecretLadder

/-- `k` times a point that is not secret, as x, y and whether it is the point at infinity. -/
@[noinline]
def SecretSc.mulAffine (k : @& SecretSc) (p : Point) : Fe × Fe × UInt64 :=
  let w := SecretLadder.affineStep (SecretLadder.invert (SecretLadder.run k 256 (SecretLadder.start p)))
  SecretLadder.revealAffine w

end SecpCt
