/-! # SiloNet.Goldilocks — Goldilocks Prime Field `Fp` & Quadratic Extension `Fp2`

Pure, hardware-agnostic arithmetic over the Goldilocks prime
`p = 2^64 - 2^32 + 1 = 18446744069414584321` and its quadratic extension
`Fp2 = Fp[u] / (u^2 - 7)` (128-bit field soundness), plus radix-2 NTT / INTT.

Zero `BaseIO`, zero MMIO, zero `unsafe`, zero `partial`, zero `extern`, zero `sorry`. -/

namespace SiloNet

namespace Goldilocks

/-- The Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
abbrev p : Nat := 18446744069414584321

/-- The Goldilocks prime as `UInt64` (`0xFFFFFFFF00000001`). -/
def pU64 : UInt64 := 0xFFFFFFFF00000001

/-- Multiplicative generator `g = 7` of `Fp*` (also quadratic non-residue mod `p`). -/
abbrev generatorNat : Nat := 7

/-- Non-residue `w = 7` defining `Fp2 = Fp[u] / (u^2 - 7)`. -/
abbrev nonResidueNat : Nat := 7

theorem p_pos : 0 < p := by decide
theorem p_lt_u64 : p < UInt64.size := by decide

/-- Canonical Goldilocks base-field element backed by `UInt64` strictly less than `p`. -/
structure Fp where
  val : UInt64
  hlt : val.toNat < p

namespace Fp

instance : DecidableEq Fp := fun a b =>
  if h : a.val = b.val then
    isTrue (by cases a; cases b; simp at h; subst h; rfl)
  else
    isFalse (by intro heq; apply h; cases heq; rfl)

instance : BEq Fp where
  beq a b := a.val == b.val

theorem beq_iff_eq (a b : Fp) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp [BEq.beq]

theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

theorem ext_nat {a b : Fp} (h : a.val.toNat = b.val.toNat) : a = b :=
  ext (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))

/-- Reduce any `Nat` canonically into `Fp` (`n mod p`). -/
def ofNat (n : Nat) : Fp :=
  ⟨UInt64.ofNat (n % p), by
    have hlt : n % p < p := Nat.mod_lt n p_pos
    have hlt64 : n % p < UInt64.size := Nat.lt_trans hlt p_lt_u64
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64, hlt]⟩

theorem ofNat_val_toNat (n : Nat) : (ofNat n).val.toNat = n % p := by
  have hlt : n % p < p := Nat.mod_lt n p_pos
  have hlt64 : n % p < UInt64.size := Nat.lt_trans hlt p_lt_u64
  simp [ofNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]

/-- `ε = 2^32 - 1 = 0xFFFFFFFF`, satisfying `2^64 = p + ε`. -/
def epsU64 : UInt64 := 0xFFFFFFFF

/-- Exact pure-64-bit Goldilocks addition (`a, b < p`). Zero `Nat > 2^64`. -/
def addU64 (a b : UInt64) : UInt64 :=
  let s := a + b
  if s < a then s + epsU64
  else if s >= pU64 then s - pU64
  else s

/-- Exact pure-64-bit Goldilocks subtraction (`a, b < p`). Zero `Nat > 2^64`. -/
def subU64 (a b : UInt64) : UInt64 :=
  if a >= b then a - b
  else a + (pU64 - b)

/-- Exact pure-64-bit Goldilocks reduction of `lo + hi * 2^64` mod `p`. Zero `Nat > 2^64`. -/
def reduce128 (lo hi : UInt64) : UInt64 :=
  let hiLo := hi &&& epsU64
  let hiHi := hi >>> 32
  let d1 := lo - hiHi
  let d2 := if lo < hiHi then d1 - epsU64 else d1
  let term := hiLo * epsU64
  let s := d2 + term
  let r := if s < d2 then s + epsU64 else s
  if r >= pU64 then r - pU64 else r

/-- Exact pure-64-bit Goldilocks multiplication via 32×32→64 partial products. Zero `Nat > 2^64`. -/
def mulU64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& epsU64
  let a1 := a >>> 32
  let b0 := b &&& epsU64
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& epsU64) + (p10 &&& epsU64)
  let lo := (p00 &&& epsU64) ||| (mid <<< 32)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  reduce128 lo hi

private theorem epsU64_toNat : epsU64.toNat = 4294967295 := by decide
private theorem pU64_toNat : pU64.toNat = p := by decide

theorem addU64_spec (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) :
    (addU64 a b).toNat = (a.toNat + b.toNat) % p := by
  unfold addU64
  have hs : (a + b).toNat = (a.toNat + b.toNat) % UInt64.size := UInt64.toNat_add a b
  have hP : p = 18446744069414584321 := rfl
  have hE : epsU64.toNat = 4294967295 := epsU64_toNat
  have hP64 : pU64.toNat = 18446744069414584321 := pU64_toNat
  have hSz : UInt64.size = 18446744073709551616 := rfl
  by_cases hlt : a + b < a
  · simp only [hlt, ↓reduceIte]
    have hCarry : a.toNat + b.toNat ≥ UInt64.size := by
      have hlt' : (a + b).toNat < a.toNat := hlt
      rw [hs] at hlt'
      exact Decidable.byContradiction fun hnc => by
        have hNo : a.toNat + b.toNat < UInt64.size := by omega
        rw [Nat.mod_eq_of_lt hNo] at hlt'
        omega
    have hSumEq : (a + b).toNat = a.toNat + b.toNat - UInt64.size := by
      rw [hs]
      have h1 : a.toNat + b.toNat = UInt64.size + (a.toNat + b.toNat - UInt64.size) := by omega
      calc (a.toNat + b.toNat) % UInt64.size
          = (UInt64.size + (a.toNat + b.toNat - UInt64.size)) % UInt64.size := by rw [← h1]
        _ = a.toNat + b.toNat - UInt64.size := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, hE, hSumEq]
    have hRes : a.toNat + b.toNat - UInt64.size + 4294967295 = a.toNat + b.toNat - p := by omega
    have hResLt : a.toNat + b.toNat - p < p := by omega
    have hResLt64 : a.toNat + b.toNat - p < UInt64.size := by omega
    rw [hRes, Nat.mod_eq_of_lt hResLt64]
    have hMod : (a.toNat + b.toNat) % p = a.toNat + b.toNat - p := by
      have h1 : a.toNat + b.toNat = p + (a.toNat + b.toNat - p) := by omega
      calc (a.toNat + b.toNat) % p
          = (p + (a.toNat + b.toNat - p)) % p := by rw [← h1]
        _ = a.toNat + b.toNat - p := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hResLt]
    exact hMod.symm
  · simp only [hlt, ↓reduceIte]
    have hNoCarry : a.toNat + b.toNat < UInt64.size :=
      Decidable.byContradiction fun hge => by
        have hge' : a.toNat + b.toNat ≥ UInt64.size := by omega
        have hlt' : (a + b).toNat < a.toNat := by
          rw [hs]
          have h1 : a.toNat + b.toNat = UInt64.size + (a.toNat + b.toNat - UInt64.size) := by omega
          have h2 : (a.toNat + b.toNat) % UInt64.size = a.toNat + b.toNat - UInt64.size := by
            calc (a.toNat + b.toNat) % UInt64.size
                = (UInt64.size + (a.toNat + b.toNat - UInt64.size)) % UInt64.size := by rw [← h1]
              _ = a.toNat + b.toNat - UInt64.size := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h2]; omega
        exact hlt hlt'
    have hSumEq : (a + b).toNat = a.toNat + b.toNat := by
      rw [hs, Nat.mod_eq_of_lt hNoCarry]
    by_cases hgeP : a + b ≥ pU64
    · simp only [hgeP, ↓reduceIte]
      have hgeP' : a.toNat + b.toNat ≥ p := by
        have : (a + b).toNat ≥ pU64.toNat := hgeP
        omega
      rw [UInt64.toNat_sub_of_le (a + b) pU64 hgeP, hSumEq, hP64]
      have hResLt : a.toNat + b.toNat - p < p := by omega
      have hMod : (a.toNat + b.toNat) % p = a.toNat + b.toNat - p := by
        have h1 : a.toNat + b.toNat = p + (a.toNat + b.toNat - p) := by omega
        calc (a.toNat + b.toNat) % p
            = (p + (a.toNat + b.toNat - p)) % p := by rw [← h1]
          _ = a.toNat + b.toNat - p := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hResLt]
      exact hMod.symm
    · simp only [hgeP, ↓reduceIte]
      have hltP : a.toNat + b.toNat < p := by
        have : ¬ ((a + b).toNat ≥ pU64.toNat) := hgeP
        omega
      rw [hSumEq, Nat.mod_eq_of_lt hltP]

theorem subU64_spec (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) :
    (subU64 a b).toNat = (a.toNat + (p - b.toNat)) % p := by
  unfold subU64
  have hP64 : pU64.toNat = p := pU64_toNat
  by_cases hge : a ≥ b
  · simp only [hge, ↓reduceIte]
    have hge' : a.toNat ≥ b.toNat := hge
    rw [UInt64.toNat_sub_of_le a b hge]
    have hEq : a.toNat + (p - b.toNat) = p + (a.toNat - b.toNat) := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · simp only [hge, ↓reduceIte]
    have hlt : a.toNat < b.toNat := by
      have : ¬ (a.toNat ≥ b.toNat) := hge
      omega
    have hle : b ≤ pU64 := by
      show b.toNat ≤ pU64.toNat; omega
    have hResLt : a.toNat + (p - b.toNat) < p := by omega
    have hResLt64 : a.toNat + (p - b.toNat) < UInt64.size := Nat.lt_trans hResLt p_lt_u64
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le pU64 b hle, hP64,
        Nat.mod_eq_of_lt hResLt64, Nat.mod_eq_of_lt hResLt]

private theorem mul_le_32 (x y : Nat) (hx : x ≤ 4294967295) (hy : y ≤ 4294967295) :
    x * y ≤ 18446744065119617025 := by
  have := Nat.mul_le_mul hx hy
  omega

private theorem reduce128_spec (lo hi : UInt64) :
    (reduce128 lo hi).toNat = (lo.toNat + hi.toNat * UInt64.size) % p := by
  unfold reduce128
  have hP : p = 18446744069414584321 := rfl
  have hE : epsU64.toNat = 4294967295 := epsU64_toNat
  have hP64 : pU64.toNat = 18446744069414584321 := pU64_toNat
  have hSz : UInt64.size = 18446744073709551616 := rfl
  have hHiLoEq : (hi &&& epsU64).toNat = hi.toNat % 4294967296 := by
    rw [UInt64.toNat_and, hE]
    change hi.toNat &&& (2 ^ 32 - 1) = hi.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod hi.toNat 32
  have hHiHiEq : (hi >>> 32).toNat = hi.toNat / 4294967296 := by
    rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  have hHiLoLt : (hi &&& epsU64).toNat < 4294967296 := by
    rw [hHiLoEq]; omega
  have hHiHiLt : (hi >>> 32).toNat < 4294967296 := by
    have : hi.toNat < UInt64.size := hi.toBitVec.isLt
    rw [hHiHiEq]; omega
  have hHiSplit : hi.toNat = (hi &&& epsU64).toNat + (hi >>> 32).toNat * 4294967296 := by
    rw [hHiLoEq, hHiHiEq]; omega
  -- Step 1: d2 ≡ lo - hiHi (mod p)
  have hD2 : ((if lo < hi >>> 32 then (lo - (hi >>> 32)) - epsU64 else lo - (hi >>> 32)).toNat +
      (hi >>> 32).toNat) % p = lo.toNat % p := by
    by_cases hlt : lo < hi >>> 32
    · simp only [hlt, ↓reduceIte]
      have hlt' : lo.toNat < (hi >>> 32).toNat := hlt
      have hd1 : (lo - (hi >>> 32)).toNat = lo.toNat + UInt64.size - (hi >>> 32).toNat := by
        rw [UInt64.toNat_sub]
        have : (UInt64.size - (hi >>> 32).toNat + lo.toNat) % UInt64.size =
               lo.toNat + UInt64.size - (hi >>> 32).toNat := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact this
      have hle : epsU64 ≤ lo - (hi >>> 32) := by
        show epsU64.toNat ≤ (lo - (hi >>> 32)).toNat; omega
      rw [UInt64.toNat_sub_of_le _ _ hle, hd1, hE]
      have hSum : lo.toNat + UInt64.size - (hi >>> 32).toNat - 4294967295 + (hi >>> 32).toNat =
          p + lo.toNat := by omega
      rw [hSum, Nat.add_mod_left]
    · simp only [hlt, ↓reduceIte]
      have hge : (hi >>> 32) ≤ lo := by
        show (hi >>> 32).toNat ≤ lo.toNat
        have : ¬ (lo.toNat < (hi >>> 32).toNat) := hlt; omega
      rw [UInt64.toNat_sub_of_le _ _ hge]
      have hge' : lo.toNat ≥ (hi >>> 32).toNat := hge
      rw [Nat.sub_add_cancel hge']
  -- Step 2: term = hiLo * eps < 2^64
  have hTermBound : (hi &&& epsU64).toNat * 4294967295 ≤ 18446744065119617025 :=
    mul_le_32 _ _ (by omega) (by omega)
  have hTermEq : ((hi &&& epsU64) * epsU64).toNat = (hi &&& epsU64).toNat * 4294967295 := by
    rw [UInt64.toNat_mul, hE, Nat.mod_eq_of_lt (by omega)]
  have hTermLt : ((hi &&& epsU64) * epsU64).toNat ≤ 18446744065119617025 := by
    rw [hTermEq]; exact hTermBound
  let d2 : UInt64 := if lo < hi >>> 32 then (lo - (hi >>> 32)) - epsU64 else lo - (hi >>> 32)
  let term : UInt64 := (hi &&& epsU64) * epsU64
  let s : UInt64 := d2 + term
  let r : UInt64 := if s < d2 then s + epsU64 else s
  have hRMod : r.toNat % p = (d2.toNat + term.toNat) % p := by
    by_cases hc : s < d2
    · show (if s < d2 then s + epsU64 else s).toNat % p = _
      simp only [hc, ↓reduceIte]
      have hc' : s.toNat < d2.toNat := hc
      have hd2Lt : d2.toNat < UInt64.size := d2.toBitVec.isLt
      have htermLt : term.toNat < UInt64.size := term.toBitVec.isLt
      have hsDef : s.toNat = (d2.toNat + term.toNat) % UInt64.size := UInt64.toNat_add d2 term
      have hCarry : d2.toNat + term.toNat ≥ UInt64.size :=
        Decidable.byContradiction fun hnc => by
          have hNo : d2.toNat + term.toNat < UInt64.size := by omega
          rw [Nat.mod_eq_of_lt hNo] at hsDef
          omega
      have hsVal : s.toNat = d2.toNat + term.toNat - UInt64.size := by
        rw [hsDef]
        have h1 : d2.toNat + term.toNat = UInt64.size + (d2.toNat + term.toNat - UInt64.size) := by omega
        calc (d2.toNat + term.toNat) % UInt64.size
            = (UInt64.size + (d2.toNat + term.toNat - UInt64.size)) % UInt64.size := by rw [← h1]
          _ = d2.toNat + term.toNat - UInt64.size := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_add, hE, hsVal]
      have hTermLt' : term.toNat ≤ 18446744065119617025 := hTermLt
      have hNoWrap : d2.toNat + term.toNat - UInt64.size + 4294967295 < UInt64.size := by omega
      rw [Nat.mod_eq_of_lt hNoWrap]
      have hEqP : d2.toNat + term.toNat = p + (d2.toNat + term.toNat - UInt64.size + 4294967295) := by
        omega
      calc (d2.toNat + term.toNat - UInt64.size + 4294967295) % p
          = (p + (d2.toNat + term.toNat - UInt64.size + 4294967295)) % p := by rw [Nat.add_mod_left]
        _ = (d2.toNat + term.toNat) % p := by rw [← hEqP]
    · show (if s < d2 then s + epsU64 else s).toNat % p = _
      simp only [hc, ↓reduceIte]
      have hd2Lt : d2.toNat < UInt64.size := d2.toBitVec.isLt
      have htermLt : term.toNat < UInt64.size := term.toBitVec.isLt
      have hsDef : s.toNat = (d2.toNat + term.toNat) % UInt64.size := UInt64.toNat_add d2 term
      have hNoCarry : d2.toNat + term.toNat < UInt64.size :=
        Decidable.byContradiction fun hge => by
          have hge' : d2.toNat + term.toNat ≥ UInt64.size := by omega
          have hlt' : s.toNat < d2.toNat := by
            rw [hsDef]
            have h1 : d2.toNat + term.toNat = UInt64.size + (d2.toNat + term.toNat - UInt64.size) := by omega
            have h2 : (d2.toNat + term.toNat) % UInt64.size = d2.toNat + term.toNat - UInt64.size := by
              calc (d2.toNat + term.toNat) % UInt64.size
                  = (UInt64.size + (d2.toNat + term.toNat - UInt64.size)) % UInt64.size := by rw [← h1]
                _ = d2.toNat + term.toNat - UInt64.size := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h2]; omega
          exact hc hlt'
      rw [hsDef, Nat.mod_eq_of_lt hNoCarry]
  -- Step 3: final conditional subtract of p
  have hFinal : (if r ≥ pU64 then r - pU64 else r).toNat = r.toNat % p := by
    by_cases hge : r ≥ pU64
    · simp only [hge, ↓reduceIte]
      rw [UInt64.toNat_sub_of_le r pU64 hge, hP64]
      have hRLt : r.toNat < UInt64.size := r.toBitVec.isLt
      have hge' : r.toNat ≥ p := by
        have : r.toNat ≥ pU64.toNat := hge; omega
      have hEq : r.toNat = p + (r.toNat - p) := by omega
      calc r.toNat - p
          = (r.toNat - p) % p := (Nat.mod_eq_of_lt (by omega)).symm
        _ = (p + (r.toNat - p)) % p := (Nat.add_mod_left _ _).symm
        _ = r.toNat % p := by rw [← hEq]
    · simp only [hge, ↓reduceIte]
      have hlt' : r.toNat < p := by
        have : ¬ (r.toNat ≥ pU64.toNat) := hge; omega
      rw [Nat.mod_eq_of_lt hlt']
  change (if r ≥ pU64 then r - pU64 else r).toNat = _
  rw [hFinal, hRMod, hTermEq]
  have hId1 : UInt64.size % p = 4294967295 := by decide
  have hId2 : (4294967296 * UInt64.size + 1) % p = 0 := by decide
  have hZero : ((hi >>> 32).toNat * (4294967296 * UInt64.size + 1)) % p = 0 := by
    rw [Nat.mul_mod, hId2, Nat.mul_zero, Nat.zero_mod]
  calc (d2.toNat + (hi &&& epsU64).toNat * 4294967295) % p
      = ((d2.toNat + (hi &&& epsU64).toNat * 4294967295) % p +
         ((hi >>> 32).toNat * (4294967296 * UInt64.size + 1)) % p) % p := by
          rw [hZero, Nat.add_zero, Nat.mod_mod]
    _ = ((d2.toNat + (hi &&& epsU64).toNat * 4294967295) +
         (hi >>> 32).toNat * (4294967296 * UInt64.size + 1)) % p :=
          (Nat.add_mod _ _ p).symm
    _ = ((d2.toNat + (hi >>> 32).toNat) +
         ((hi &&& epsU64).toNat * 4294967295 + (hi >>> 32).toNat * (4294967296 * UInt64.size))) % p := by
          congr 1; rw [Nat.mul_add, Nat.mul_one]; omega
    _ = ((d2.toNat + (hi >>> 32).toNat) % p +
         ((hi &&& epsU64).toNat * 4294967295 + (hi >>> 32).toNat * (4294967296 * UInt64.size)) % p) % p :=
          Nat.add_mod _ _ p
    _ = (lo.toNat % p +
         ((hi &&& epsU64).toNat * UInt64.size + (hi >>> 32).toNat * (4294967296 * UInt64.size)) % p) % p := by
          have h1 : (d2.toNat + (hi >>> 32).toNat) % p = lo.toNat % p := hD2
          have h2 :
              ((hi &&& epsU64).toNat * 4294967295 + (hi >>> 32).toNat * (4294967296 * UInt64.size)) % p =
              ((hi &&& epsU64).toNat * UInt64.size + (hi >>> 32).toNat * (4294967296 * UInt64.size)) % p := by
            have hm : ((hi &&& epsU64).toNat * 4294967295) % p = ((hi &&& epsU64).toNat * UInt64.size) % p := by
              rw [Nat.mul_mod, Nat.mul_mod (hi &&& epsU64).toNat UInt64.size, hId1]
              have h4294 : 4294967295 % p = 4294967295 := Nat.mod_eq_of_lt (by omega)
              rw [h4294]
            rw [Nat.add_mod, hm, ← Nat.add_mod]
          rw [h1, h2]
    _ = (lo.toNat + ((hi &&& epsU64).toNat * UInt64.size + (hi >>> 32).toNat * (4294967296 * UInt64.size))) % p :=
          (Nat.add_mod _ _ p).symm
    _ = (lo.toNat + hi.toNat * UInt64.size) % p := by
          have hhi : (hi &&& epsU64).toNat * UInt64.size + (hi >>> 32).toNat * (4294967296 * UInt64.size) =
              hi.toNat * UInt64.size := by
            rw [hHiSplit, Nat.add_mul, Nat.mul_assoc]
          rw [hhi]

theorem mulU64_spec (a b : UInt64) :
    (mulU64 a b).toNat = (a.toNat * b.toNat) % p := by
  unfold mulU64
  rw [reduce128_spec]
  congr 1
  have hE : epsU64.toNat = 4294967295 := epsU64_toNat
  have hSz : UInt64.size = 18446744073709551616 := rfl
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  have maskEq (x : UInt64) : (x &&& epsU64).toNat = x.toNat % 4294967296 := by
    rw [UInt64.toNat_and, hE]
    change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  have shrEq (x : UInt64) : (x >>> 32).toNat = x.toNat / 4294967296 := by
    rw [UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]
  have shlEq (x : UInt64) : (x <<< 32).toNat = (x.toNat % 4294967296) * 4294967296 := by
    rw [UInt64.toNat_shiftLeft, h32, Nat.shiftLeft_eq]
    have hsplit : x.toNat = x.toNat % 2 ^ 32 + (x.toNat / 2 ^ 32) * 2 ^ 32 := by omega
    have hpow : x.toNat * 2 ^ 32 = (x.toNat % 2 ^ 32) * 2 ^ 32 + (2 ^ 64) * (x.toNat / 2 ^ 32) := by
      calc x.toNat * 2 ^ 32
          = (x.toNat % 2 ^ 32 + x.toNat / 2 ^ 32 * 2 ^ 32) * 2 ^ 32 := by rw [← hsplit]
        _ = (x.toNat % 2 ^ 32) * 2 ^ 32 + (x.toNat / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) := by
            rw [Nat.add_mul, Nat.mul_assoc]
        _ = (x.toNat % 2 ^ 32) * 2 ^ 32 + 2 ^ 64 * (x.toNat / 2 ^ 32) := by
            rw [Nat.mul_comm (x.toNat / 2 ^ 32) _]
    rw [hpow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  let a0 := a &&& epsU64
  let a1 := a >>> 32
  let b0 := b &&& epsU64
  let b1 := b >>> 32
  have ha0 : a0.toNat ≤ 4294967295 := by rw [maskEq]; omega
  have ha1 : a1.toNat ≤ 4294967295 := by
    have : a.toNat < UInt64.size := a.toBitVec.isLt
    show (a >>> 32).toNat ≤ 4294967295; rw [shrEq]; omega
  have hb0 : b0.toNat ≤ 4294967295 := by rw [maskEq]; omega
  have hb1 : b1.toNat ≤ 4294967295 := by
    have : b.toNat < UInt64.size := b.toBitVec.isLt
    show (b >>> 32).toNat ≤ 4294967295; rw [shrEq]; omega
  have hp00 : (a0 * b0).toNat = a0.toNat * b0.toNat := by
    have := mul_le_32 _ _ ha0 hb0
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hp01 : (a0 * b1).toNat = a0.toNat * b1.toNat := by
    have := mul_le_32 _ _ ha0 hb1
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hp10 : (a1 * b0).toNat = a1.toNat * b0.toNat := by
    have := mul_le_32 _ _ ha1 hb0
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hp11 : (a1 * b1).toNat = a1.toNat * b1.toNat := by
    have := mul_le_32 _ _ ha1 hb1
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  have hmidNoWrap :
      (p00 >>> 32).toNat + (p01 &&& epsU64).toNat + (p10 &&& epsU64).toNat < UInt64.size := by
    have : p00.toNat < UInt64.size := p00.toBitVec.isLt
    rw [shrEq, maskEq, maskEq]; omega
  have hmid : (p00 >>> 32 + (p01 &&& epsU64) + (p10 &&& epsU64)).toNat =
      (p00 >>> 32).toNat + (p01 &&& epsU64).toNat + (p10 &&& epsU64).toNat := by
    have hms1 : (p00 >>> 32).toNat + (p01 &&& epsU64).toNat < UInt64.size := by omega
    change (((p00 >>> 32).toNat + (p01 &&& epsU64).toNat) % UInt64.size +
      (p10 &&& epsU64).toNat) % UInt64.size = _
    rw [Nat.mod_eq_of_lt hms1, Nat.mod_eq_of_lt hmidNoWrap]
  let mid := p00 >>> 32 + (p01 &&& epsU64) + (p10 &&& epsU64)
  have hLoEq : ((p00 &&& epsU64) ||| (mid <<< 32)).toNat =
      (p00 &&& epsU64).toNat + (mid.toNat % 4294967296) * 4294967296 := by
    have hdisj : (p00 &&& epsU64).toNat < 4294967296 := by rw [maskEq]; omega
    rw [UInt64.toNat_or, shlEq]
    have hOrAdd : ∀ (n x y : Nat), x < 2 ^ n → (x ||| y * 2 ^ n) = x + y * 2 ^ n := by
      intro n
      induction n with
      | zero =>
        intro x y hx
        have hx0 : x = 0 := by omega
        simp [hx0]
      | succ k ih =>
        intro x y hx
        have hstep := ih (x / 2) y (by omega)
        have hbit : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hpow2 : y * 2 ^ (k + 1) = 2 * (y * 2 ^ k) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_left_comm]
        have hEq : x ||| y * 2 ^ (k + 1) = 2 * ((x / 2) ||| y * 2 ^ k) + x % 2 := by
          rw [hpow2]
          apply Nat.eq_of_testBit_eq; intro i
          cases i with
          | zero =>
            simp [Nat.testBit_zero]
          | succ j =>
            have hx2 : x % 2 < 2 := by omega
            have hdiv : (2 * (x / 2 ||| y * 2 ^ k) + x % 2) / 2 = (x / 2 ||| y * 2 ^ k) := by
              omega
            rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ,
                show (2 * (y * 2 ^ k)) / 2 = y * 2 ^ k by omega,
                Nat.testBit_succ, hdiv, Nat.testBit_or]
        rw [hEq, hstep, hpow2]
        omega
    exact hOrAdd 32 _ _ hdisj
  have hHiNoWrap :
      p11.toNat + (p01 >>> 32).toNat + (p10 >>> 32).toNat + (mid >>> 32).toNat < UInt64.size := by
    have hp00b : p00.toNat ≤ 18446744065119617025 := by rw [hp00]; exact mul_le_32 _ _ ha0 hb0
    have hp01b : p01.toNat ≤ 18446744065119617025 := by rw [hp01]; exact mul_le_32 _ _ ha0 hb1
    have hp10b : p10.toNat ≤ 18446744065119617025 := by rw [hp10]; exact mul_le_32 _ _ ha1 hb0
    have hp11b : p11.toNat ≤ 18446744065119617025 := by rw [hp11]; exact mul_le_32 _ _ ha1 hb1
    have hmidLt : mid.toNat ≤ 3 * 4294967295 := by
      rw [hmid, shrEq, maskEq, maskEq]; omega
    have hmidHi : (mid >>> 32).toNat ≤ 2 := by rw [shrEq]; omega
    have hp01Hi : (p01 >>> 32).toNat ≤ 4294967294 := by rw [shrEq]; omega
    have hp10Hi : (p10 >>> 32).toNat ≤ 4294967294 := by rw [shrEq]; omega
    omega
  have hHiEq : (p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)).toNat =
      p11.toNat + (p01 >>> 32).toNat + (p10 >>> 32).toNat + (mid >>> 32).toNat := by
    have hstep1 : p11.toNat + (p01 >>> 32).toNat < UInt64.size := by omega
    have hstep2 : p11.toNat + (p01 >>> 32).toNat + (p10 >>> 32).toNat < UInt64.size := by omega
    change (((p11.toNat + (p01 >>> 32).toNat) % UInt64.size + (p10 >>> 32).toNat) % UInt64.size +
      (mid >>> 32).toNat) % UInt64.size = _
    rw [Nat.mod_eq_of_lt hstep1, Nat.mod_eq_of_lt hstep2, Nat.mod_eq_of_lt hHiNoWrap]
  rw [hLoEq, hHiEq]
  have haSplit : a.toNat = a0.toNat + a1.toNat * 4294967296 := by rw [maskEq, shrEq]; omega
  have hbSplit : b.toNat = b0.toNat + b1.toNat * 4294967296 := by rw [maskEq, shrEq]; omega
  have hp00S : p00.toNat = (p00 &&& epsU64).toNat + (p00 >>> 32).toNat * 4294967296 := by
    rw [maskEq, shrEq]; omega
  have hp01S : p01.toNat = (p01 &&& epsU64).toNat + (p01 >>> 32).toNat * 4294967296 := by
    rw [maskEq, shrEq]; omega
  have hp10S : p10.toNat = (p10 &&& epsU64).toNat + (p10 >>> 32).toNat * 4294967296 := by
    rw [maskEq, shrEq]; omega
  have hmidS : mid.toNat = mid.toNat % 4294967296 + (mid >>> 32).toNat * 4294967296 := by
    rw [shrEq]; omega
  have hExpand : a.toNat * b.toNat =
      p00.toNat + (p01.toNat + p10.toNat) * 4294967296 + p11.toNat * UInt64.size := by
    rw [haSplit, hbSplit, hp00, hp01, hp10, hp11]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h64 : (4294967296 : Nat) * 4294967296 = UInt64.size := by decide
    have hA : a0.toNat * (b1.toNat * 4294967296) = a0.toNat * b1.toNat * 4294967296 := by
      rw [Nat.mul_assoc]
    have hB : a1.toNat * 4294967296 * b0.toNat = a1.toNat * b0.toNat * 4294967296 := by
      rw [Nat.mul_right_comm]
    have hC : a1.toNat * 4294967296 * (b1.toNat * 4294967296) = a1.toNat * b1.toNat * UInt64.size := by
      calc a1.toNat * 4294967296 * (b1.toNat * 4294967296)
          = a1.toNat * b1.toNat * (4294967296 * 4294967296) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm 4294967296, ← Nat.mul_assoc]
        _ = a1.toNat * b1.toNat * UInt64.size := by rw [h64]
    rw [hA, hB, hC, Nat.add_mul]
    omega
  rw [hExpand, hp00S, hp01S, hp10S]
  have h64 : (4294967296 : Nat) * 4294967296 = UInt64.size := by decide
  have h2 : (mid.toNat % 4294967296) * 4294967296 + (mid >>> 32).toNat * UInt64.size =
      mid.toNat * 4294967296 := by
    rw [← h64, ← Nat.mul_assoc, ← Nat.add_mul, ← hmidS]
  have h3 : (mid.toNat) * 4294967296 =
      ((p00 >>> 32).toNat + (p01 &&& epsU64).toNat + (p10 &&& epsU64).toNat) * 4294967296 := by
    rw [hmid]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at *
  have hP01 : (p01 >>> 32).toNat * 4294967296 * 4294967296 = (p01 >>> 32).toNat * UInt64.size := by
    rw [Nat.mul_assoc, h64]
  have hP10 : (p10 >>> 32).toNat * 4294967296 * 4294967296 = (p10 >>> 32).toNat * UInt64.size := by
    rw [Nat.mul_assoc, h64]
  have hMidMul : (mid.toNat % 4294967296) * 4294967296 + (mid >>> 32).toNat * UInt64.size =
      (p00 >>> 32).toNat * 4294967296 + (p01 &&& epsU64).toNat * 4294967296 + (p10 &&& epsU64).toNat * 4294967296 := by
    rw [h2, h3]
  simp only [Nat.add_mul, Nat.mul_assoc, h64]
  omega

/-- Reduce a `UInt64` canonically into `Fp` (pure 64-bit, zero `Nat > 2^64`). -/
def ofUInt64 (x : UInt64) : Fp :=
  ⟨if x >= pU64 then x - pU64 else x, by
    have hP : p = 18446744069414584321 := rfl
    have hP64 : pU64.toNat = p := pU64_toNat
    have hSz : UInt64.size = 18446744073709551616 := rfl
    by_cases hge : x >= pU64
    · simp only [hge, ↓reduceIte]
      rw [UInt64.toNat_sub_of_le x pU64 hge, hP64]
      have hx : x.toNat < UInt64.size := x.toBitVec.isLt
      have hge' : x.toNat ≥ p := by
        have : x.toNat ≥ pU64.toNat := hge; omega
      omega
    · simp only [hge, ↓reduceIte]
      have : ¬ (x.toNat ≥ pU64.toNat) := hge
      omega⟩

def zero : Fp := ⟨0, by decide⟩
def one : Fp := ⟨1, by decide⟩
def two : Fp := ⟨2, by decide⟩
def seven : Fp := ⟨7, by decide⟩
def negOne : Fp := ⟨0xFFFFFFFF00000000, by decide⟩

instance : Inhabited Fp := ⟨zero⟩

def add (a b : Fp) : Fp :=
  ⟨addU64 a.val b.val, by
    rw [addU64_spec a.val b.val a.hlt b.hlt]
    exact Nat.mod_lt _ p_pos⟩

def sub (a b : Fp) : Fp :=
  ⟨subU64 a.val b.val, by
    rw [subU64_spec a.val b.val a.hlt b.hlt]
    exact Nat.mod_lt _ p_pos⟩

def mul (a b : Fp) : Fp :=
  ⟨mulU64 a.val b.val, by
    rw [mulU64_spec a.val b.val]
    exact Nat.mod_lt _ p_pos⟩

def neg (a : Fp) : Fp :=
  ⟨if a.val == 0 then 0 else pU64 - a.val, by
    have hP64 : pU64.toNat = p := pU64_toNat
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hb : (a.val == 0) = false := beq_false_of_ne h0
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : a.val ≤ pU64 := by show a.val.toNat ≤ pU64.toNat; have := a.hlt; omega
      have hpos : 0 < a.val.toNat := by
        cases hv : a.val.toNat with
        | zero => exfalso; exact h0 (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv))
        | succ _ => omega
      rw [UInt64.toNat_sub_of_le pU64 a.val hle, hP64]
      have := a.hlt
      omega⟩

instance : Add Fp := ⟨add⟩
instance : Sub Fp := ⟨sub⟩
instance : Mul Fp := ⟨mul⟩
instance : Neg Fp := ⟨neg⟩

/-- Structural-recursion binary exponentiation over `bits` LSBs of `exp`. -/
def powBits : Nat → Fp → Fp → Nat → Fp
  | 0, _, acc, _ => acc
  | k + 1, base, acc, exp =>
    let acc' := if exp % 2 == 1 then mul acc base else acc
    powBits k (mul base base) acc' (exp / 2)

/-- Exponentiation `a^e mod p` for 64-bit exponents (`e < 2^64`). -/
def pow (a : Fp) (e : Nat) : Fp :=
  powBits 64 a one e

/-- Structural-recursion binary exponentiation over `bits` LSBs of a `UInt64` exponent.
    Pure 64-bit (zero `Nat` > 63 bits — safe on bare-metal `lean-silicon`!). -/
def powBitsU64 : Nat → Fp → Fp → UInt64 → Fp
  | 0, _, acc, _ => acc
  | k + 1, base, acc, exp =>
    let acc' := if (exp &&& 1) == 1 then mul acc base else acc
    powBitsU64 k (mul base base) acc' (exp >>> 1)

/-- Exponentiation `a^e mod p` for 64-bit `UInt64` exponents (zero `Nat` > 63 bits). -/
def powU64 (a : Fp) (e : UInt64) : Fp :=
  powBitsU64 64 a one e

/-- Multiplicative inverse via Fermat's Little Theorem: `a^(p - 2) mod p` (maps `0 ↦ 0`).
    Uses pure `UInt64` exponent `pU64 - 2` (safe on bare-metal `lean-silicon`). -/
def inv (a : Fp) : Fp :=
  if a.val == 0 then zero else powU64 a (pU64 - 2)

/-- Multiplicative inverse of `2` mod `p`: `(p + 1) / 2 = 9223372034707292161`. -/
def invTwo : Fp := ⟨9223372034707292161, by decide⟩

/-- Primitive `2^32`-th root of unity in `Fp`: `7^((p - 1) / 2^32) = 7^(2^32 - 1) mod p`. -/
def w32 : Fp := ⟨1753635133440165772, by decide⟩

/-- Square `a` repeatedly `k` times. -/
def sqRepeat : Nat → Fp → Fp
  | 0, a => a
  | k + 1, a => sqRepeat k (mul a a)

/-- Primitive `2^logN`-th root of unity in `Fp` (for `logN ≤ 32`). -/
def twoAdicRoot (logN : Nat) : Fp :=
  if logN ≤ 32 then sqRepeat (32 - logN) w32 else one

/-- Encode `Fp` as 8 little-endian bytes. -/
def toBytes (a : Fp) : ByteArray :=
  let v := a.val
  ByteArray.mk #[
    v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8
  ]

/-- Decode 8 little-endian bytes starting at `off` into `Fp` (canonically reduced mod `p`). -/
def fromBytesLE (b : ByteArray) (off : Nat) : Fp :=
  let g (i : Nat) : UInt64 :=
    if h : off + i < b.size then (b[off + i]'h).toUInt64 else 0
  let v : UInt64 :=
    g 0 ||| (g 1 <<< 8) ||| (g 2 <<< 16) ||| (g 3 <<< 24) |||
    (g 4 <<< 32) ||| (g 5 <<< 40) ||| (g 6 <<< 48) ||| (g 7 <<< 56)
  ofUInt64 v

end Fp

/-! ## Quadratic Extension `Fp2 = Fp[u] / (u^2 - 7)` -/

/-- Element `c0 + c1 * u` in `Fp2 = Fp[u] / (u^2 - 7)` (128-bit field soundness). -/
structure Fp2 where
  c0 : Fp
  c1 : Fp
  deriving DecidableEq

namespace Fp2

instance : BEq Fp2 where
  beq a b := a.c0 == b.c0 && a.c1 == b.c1

theorem beq_iff_eq (a b : Fp2) : (a == b) = true ↔ a = b := by
  rcases a with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩⟩
  rcases b with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩
  simp [BEq.beq]

def zero : Fp2 := ⟨Fp.zero, Fp.zero⟩
def one : Fp2 := ⟨Fp.one, Fp.zero⟩
def invTwo : Fp2 := ⟨Fp.invTwo, Fp.zero⟩

instance : Inhabited Fp2 := ⟨zero⟩

/-- Embed a base-field element `a ∈ Fp` into `Fp2`. -/
def fromFp (a : Fp) : Fp2 := ⟨a, Fp.zero⟩

def ofNat (n : Nat) : Fp2 := fromFp (Fp.ofNat n)

def add (a b : Fp2) : Fp2 :=
  ⟨Fp.add a.c0 b.c0, Fp.add a.c1 b.c1⟩

def sub (a b : Fp2) : Fp2 :=
  ⟨Fp.sub a.c0 b.c0, Fp.sub a.c1 b.c1⟩

def neg (a : Fp2) : Fp2 :=
  ⟨Fp.neg a.c0, Fp.neg a.c1⟩

/-- Multiplication in `Fp[u] / (u^2 - 7)`:
    `(a0 + a1 u)(b0 + b1 u) = (a0 b0 + 7 a1 b1) + (a0 b1 + a1 b0) u`. -/
def mul (a b : Fp2) : Fp2 :=
  let a0b0 := Fp.mul a.c0 b.c0
  let a1b1 := Fp.mul a.c1 b.c1
  let c0 := Fp.add a0b0 (Fp.mul Fp.seven a1b1)
  let c1 := Fp.add (Fp.mul a.c0 b.c1) (Fp.mul a.c1 b.c0)
  ⟨c0, c1⟩

/-- Scale an `Fp2` element by a base-field element `s ∈ Fp`. -/
def scaleFp (s : Fp) (a : Fp2) : Fp2 :=
  ⟨Fp.mul s a.c0, Fp.mul s a.c1⟩

/-- Inverse in `Fp[u] / (u^2 - 7)`:
    `(a0 + a1 u)^{-1} = (a0 - a1 u) / (a0^2 - 7 a1^2)` (maps `0 ↦ 0`). -/
def inv (a : Fp2) : Fp2 :=
  let norm := Fp.sub (Fp.mul a.c0 a.c0) (Fp.mul Fp.seven (Fp.mul a.c1 a.c1))
  let normInv := Fp.inv norm
  ⟨Fp.mul a.c0 normInv, Fp.mul (Fp.neg a.c1) normInv⟩

instance : Add Fp2 := ⟨add⟩
instance : Sub Fp2 := ⟨sub⟩
instance : Mul Fp2 := ⟨mul⟩
instance : Neg Fp2 := ⟨neg⟩

def powBits : Nat → Fp2 → Fp2 → Nat → Fp2
  | 0, _, acc, _ => acc
  | k + 1, base, acc, exp =>
    let acc' := if exp % 2 == 1 then mul acc base else acc
    powBits k (mul base base) acc' (exp / 2)

def pow (a : Fp2) (e : Nat) : Fp2 :=
  powBits 64 a one e

/-- Encode `Fp2` as 16 little-endian bytes (`c0` LE8 || `c1` LE8). -/
def toBytes (a : Fp2) : ByteArray :=
  a.c0.toBytes ++ a.c1.toBytes

/-- Decode 16 little-endian bytes starting at `off` into `Fp2`. -/
def fromBytesLE (b : ByteArray) (off : Nat) : Fp2 :=
  ⟨Fp.fromBytesLE b off, Fp.fromBytesLE b (off + 8)⟩

end Fp2

/-! ## Radix-2 NTT & INTT (over `Fp` and `Fp2`) -/

/-- Exact base-2 logarithm for powers of two (bounded by 32 steps). -/
def exactLog2Aux : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    if n == 1 then some acc
    else if n == 0 || n % 2 != 0 then none
    else exactLog2Aux fuel (n / 2) (acc + 1)

def exactLog2 (n : Nat) : Option Nat :=
  exactLog2Aux 33 n 0

/-- Reverse the bottom `bits` bits of `x`. -/
def bitReverse (x bits : Nat) : Nat := Id.run do
  let mut v := x
  let mut r := 0
  for _ in [:bits] do
    r := (r <<< 1) ||| (v &&& 1)
    v := v >>> 1
  return r

/-- Bit-reversal permutation on an array of length `2^logN`. -/
def bitReversePerm {α : Type} (a : Array α) (logN : Nat) : Array α := Id.run do
  let n := a.size
  let mut out := a
  for i in [:n] do
    let j := bitReverse i logN
    if hij : i < j then
      if hj : j < out.size then
        have hi : i < out.size := Nat.lt_trans hij hj
        let ai := out[i]'hi
        let aj := out[j]'hj
        let out1 := out.set i aj hi
        out := out1.set j ai (by simpa [out1] using hj)
  return out

/-- Generic radix-2 Cooley-Tukey NTT butterfly core parameterized by field ops. -/
def nttCore {α : Type} (addFn subFn : α → α → α) (scaleFn : Fp → α → α)
    (invert : Bool) (a : Array α) : Array α :=
  match exactLog2 a.size with
  | none => a
  | some logN =>
    if logN == 0 then a
    else Id.run do
      let n := a.size
      let mut arr := bitReversePerm a logN
      for s in [1:logN + 1] do
        let m := 1 <<< s
        let half := m >>> 1
        let root := Fp.twoAdicRoot s
        let wm := if invert then Fp.inv root else root
        let mut k := 0
        while k < n do
          let mut w := Fp.one
          for j in [:half] do
            let idx0 := k + j
            let idx1 := idx0 + half
            if h1 : idx1 < arr.size then
              have h0 : idx0 < arr.size := Nat.lt_of_le_of_lt (Nat.le_add_right idx0 half) h1
              let u := arr[idx0]'h0
              let t := scaleFn w (arr[idx1]'h1)
              let arr1 := arr.set idx0 (addFn u t) h0
              arr := arr1.set idx1 (subFn u t) (by simpa [arr1] using h1)
            w := Fp.mul w wm
          k := k + m
      if invert then
        let nInv := Fp.inv (Fp.ofNat n)
        return arr.map (scaleFn nInv)
      else
        return arr

/-- Forward radix-2 Cooley-Tukey NTT over `Fp` (requires `a.size = 2^logN`, `logN ≤ 32`). -/
def nttFp (a : Array Fp) : Array Fp :=
  nttCore Fp.add Fp.sub Fp.mul false a

/-- Inverse radix-2 NTT over `Fp`. -/
def inttFp (a : Array Fp) : Array Fp :=
  nttCore Fp.add Fp.sub Fp.mul true a

/-- Forward radix-2 Cooley-Tukey NTT over `Fp2` (using `Fp` roots of unity embedded in `Fp2`). -/
def nttFp2 (a : Array Fp2) : Array Fp2 :=
  nttCore Fp2.add Fp2.sub Fp2.scaleFp false a

/-- Inverse radix-2 NTT over `Fp2`. -/
def inttFp2 (a : Array Fp2) : Array Fp2 :=
  nttCore Fp2.add Fp2.sub Fp2.scaleFp true a

/-- Reed-Solomon encode coefficients `coeffs` (zero-padded to `domainSize = 2^logD`) over `Fp2`. -/
def rsEncodeFp2 (coeffs : Array Fp2) (domainSize : Nat) : Array Fp2 := Id.run do
  let mut padded := Array.mkEmpty domainSize
  for i in [:domainSize] do
    if h : i < coeffs.size then
      padded := padded.push (coeffs[i]'h)
    else
      padded := padded.push Fp2.zero
  return nttFp2 padded

/-- Self-test for `Fp`, `Fp2`, roots of unity, and NTT/INTT round-trips. -/
def selfTest : Bool := Id.run do
  -- 1. Goldilocks w32 = 7^((p-1)/2^32) and 2^32-th root order check
  let w32Computed := Fp.powU64 Fp.seven 0xFFFFFFFF
  if w32Computed != Fp.w32 then return false
  if Fp.sqRepeat 31 Fp.w32 != Fp.negOne then return false
  if Fp.sqRepeat 32 Fp.w32 != Fp.one then return false
  -- 2. Fp inverse & invTwo
  let x := Fp.ofUInt64 0x123456789ABCDEF1
  if Fp.mul x (Fp.inv x) != Fp.one then return false
  if Fp.mul Fp.two Fp.invTwo != Fp.one then return false
  -- 3. Fp2 inverse & bytes round-trip
  let z : Fp2 := ⟨Fp.ofNat 123456789012345, Fp.ofNat 987654321098765⟩
  if Fp2.mul z (Fp2.inv z) != Fp2.one then return false
  let zBytes := z.toBytes
  if zBytes.size != 16 || Fp2.fromBytesLE zBytes 0 != z then return false
  -- 4. NTT / INTT round-trip over Fp and Fp2 (size 16)
  let mut vFp : Array Fp := Array.mkEmpty 16
  let mut vFp2 : Array Fp2 := Array.mkEmpty 16
  for i in [:16] do
    vFp := vFp.push (Fp.ofNat (i * 17 + 3))
    vFp2 := vFp2.push ⟨Fp.ofNat (i * 13 + 5), Fp.ofNat (i * 29 + 11)⟩
  let rtFp := inttFp (nttFp vFp)
  let rtFp2 := inttFp2 (nttFp2 vFp2)
  if rtFp != vFp then return false
  if rtFp2 != vFp2 then return false
  -- 5. Verify NTT evaluates polynomial at ω^k
  let w4 := Fp.twoAdicRoot 4
  let evals := nttFp vFp
  let mut wk := Fp.one
  for k in [:16] do
    -- Horner evaluation of vFp at wk
    let mut acc := Fp.zero
    for j in [:16] do
      let idx := 15 - j
      acc := Fp.add (Fp.mul acc wk) (vFp.getD idx Fp.zero)
    if evals.getD k Fp.zero != acc then return false
    wk := Fp.mul wk w4
  return true

end Goldilocks

end SiloNet
