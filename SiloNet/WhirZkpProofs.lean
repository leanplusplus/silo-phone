import SiloNet.WhirZkp

/-! # SiloNet.WhirZkpProofs — Formal Algebraic & Verifier Soundness Boundary Proofs

Zero `sorry`, standard Lean axioms ONLY (`propext`, `Quot.sound`, `Classical.choice` —
ZERO `native_decide` / `Lean.ofReduceBool`!). -/

namespace SiloNet

namespace WhirZkpProofs

open SiloNet.Goldilocks
open SiloNet.WhirZkp

/-! ## 1. Goldilocks Prime & Canonical Reduction Bounds -/

/-- Exact value of the Goldilocks prime `p = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
theorem goldilocks_p_value :
    p = 2 ^ 64 - 2 ^ 32 + 1 ∧ p = 18446744069414584321 ∧ pU64.toNat = p := by
  decide

theorem fp_add_lt_p (a b : Fp) : (Fp.add a b).val.toNat < p :=
  (Fp.add a b).hlt

theorem fp_sub_lt_p (a b : Fp) : (Fp.sub a b).val.toNat < p :=
  (Fp.sub a b).hlt

theorem fp_mul_lt_p (a b : Fp) : (Fp.mul a b).val.toNat < p :=
  (Fp.mul a b).hlt

/-! ## 2. Base-Field (`Fp`) Algebraic Laws -/

theorem fp_add_comm (a b : Fp) : Fp.add a b = Fp.add b a := by
  apply Fp.ext_nat
  change (Fp.addU64 a.val b.val).toNat = (Fp.addU64 b.val a.val).toNat
  rw [Fp.addU64_spec a.val b.val a.hlt b.hlt, Fp.addU64_spec b.val a.val b.hlt a.hlt, Nat.add_comm]

theorem fp_mul_comm (a b : Fp) : Fp.mul a b = Fp.mul b a := by
  apply Fp.ext_nat
  change (Fp.mulU64 a.val b.val).toNat = (Fp.mulU64 b.val a.val).toNat
  rw [Fp.mulU64_spec, Fp.mulU64_spec, Nat.mul_comm]

theorem fp_add_zero (a : Fp) : Fp.add a Fp.zero = a := by
  apply Fp.ext_nat
  change (Fp.addU64 a.val 0).toNat = a.val.toNat
  rw [Fp.addU64_spec a.val 0 a.hlt (by decide)]
  simp [Nat.mod_eq_of_lt a.hlt]

theorem fp_mul_one (a : Fp) : Fp.mul a Fp.one = a := by
  apply Fp.ext_nat
  change (Fp.mulU64 a.val 1).toNat = a.val.toNat
  rw [Fp.mulU64_spec]
  simp [Nat.mod_eq_of_lt a.hlt]

theorem fp_mul_zero (a : Fp) : Fp.mul a Fp.zero = Fp.zero := by
  apply Fp.ext_nat
  change (Fp.mulU64 a.val 0).toNat = (0 : UInt64).toNat
  rw [Fp.mulU64_spec]
  simp

theorem fp_add_neg_self (a : Fp) : Fp.add a (Fp.neg a) = Fp.zero := by
  apply Fp.ext_nat
  unfold Fp.add Fp.neg
  by_cases h0 : a.val = 0
  · simp [h0, Fp.zero]; decide
  · have hbeq : (a.val == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Fp.zero]
    have ha_pos : 0 < a.val.toNat := by
      cases hval : a.val.toNat with
      | zero =>
        exfalso
        apply h0
        exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hval)
      | succ _ => omega
    have ha_lt : a.val.toNat < p := a.hlt
    have hP64 : pU64.toNat = p := by decide
    have hle : a.val ≤ pU64 := by show a.val.toNat ≤ pU64.toNat; omega
    have hsub_lt : (pU64 - a.val).toNat < p := by
      rw [UInt64.toNat_sub_of_le pU64 a.val hle, hP64]; omega
    rw [Fp.addU64_spec a.val (pU64 - a.val) ha_lt hsub_lt,
        UInt64.toNat_sub_of_le pU64 a.val hle, hP64]
    have hsum : a.val.toNat + (p - a.val.toNat) = p := by omega
    rw [hsum, Nat.mod_self]
    rfl

/-! ## 3. Quadratic Extension (`Fp2 = Fp[u] / (u^2 - 7)`) Laws & Non-Residue Proof -/

theorem fp2_add_comm (a b : Fp2) : Fp2.add a b = Fp2.add b a := by
  unfold Fp2.add
  rw [fp_add_comm a.c0 b.c0, fp_add_comm a.c1 b.c1]

theorem fp2_mul_comm (a b : Fp2) : Fp2.mul a b = Fp2.mul b a := by
  unfold Fp2.mul
  rw [fp_mul_comm a.c0 b.c0, fp_mul_comm a.c1 b.c1,
      fp_mul_comm a.c0 b.c1, fp_mul_comm a.c1 b.c0,
      fp_add_comm (Fp.mul b.c1 a.c0) (Fp.mul b.c0 a.c1)]

theorem fp2_mul_one (a : Fp2) : Fp2.mul a Fp2.one = a := by
  cases a with
  | mk c0 c1 =>
    unfold Fp2.mul Fp2.one
    simp only [fp_mul_one, fp_mul_zero, fp_add_zero]
    rw [fp_add_comm Fp.zero c1, fp_add_zero]

/-- Pure `Nat` state-transition modular exponentiation matching `Fp.powBits`. -/
def powModState : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, s => s
  | k + 1, (base, acc, exp) =>
    let acc' := if exp % 2 == 1 then (acc * base) % p else acc
    powModState k ((base * base) % p, acc', exp / 2)

theorem powModState_add (a b : Nat) (s : Nat × Nat × Nat) :
    powModState (a + b) s = powModState b (powModState a s) := by
  induction a generalizing s with
  | zero => simp [powModState]
  | succ a ih =>
    rcases s with ⟨base, acc, exp⟩
    have hsucc : (a + 1) + b = (a + b) + 1 := by omega
    rw [hsucc]
    change powModState (a + b) _ = powModState b (powModState a _)
    exact ih _

theorem powBits_val_toNat (k : Nat) (base acc : Fp) (exp : Nat) :
    (Fp.powBits k base acc exp).val.toNat =
      (powModState k (base.val.toNat, acc.val.toNat, exp)).2.1 := by
  induction k generalizing base acc exp with
  | zero => rfl
  | succ k ih =>
    unfold Fp.powBits powModState
    rw [ih]
    have hsq : (Fp.mul base base).val.toNat = (base.val.toNat * base.val.toNat) % p := by
      unfold Fp.mul; exact Fp.mulU64_spec base.val base.val
    rw [hsq]
    cases hbit : (exp % 2 == 1)
    · rfl
    · simp only [↓reduceIte]
      have hmul : (Fp.mul acc base).val.toNat = (acc.val.toNat * base.val.toNat) % p := by
        unfold Fp.mul; exact Fp.mulU64_spec acc.val base.val
      rw [hmul]

/-- Euler's criterion: `7^((p - 1) / 2) ≡ p - 1 ≡ -1 (mod p)`, proving `7` is a
    quadratic non-residue modulo the Goldilocks prime `p` (so `u^2 - 7` is irreducible
    and `Fp2` is a true 128-bit field). Proved purely in kernel (zero `native_decide`). -/
theorem fp2_nonresidue_seven :
    Fp.pow Fp.seven ((p - 1) / 2) = Fp.negOne ∧
    (Fp.pow Fp.seven ((p - 1) / 2)).val.toNat = p - 1 := by
  have h1 : powModState 16 (7, 1, (p - 1) / 2) = (11156834669773791359, 1, 140737488322560) := rfl
  have h2 : powModState 16 (11156834669773791359, 1, 140737488322560) =
      (12275445934081160404, 17380019310548783236, 2147483647) := rfl
  have h3 : powModState 16 (12275445934081160404, 17380019310548783236, 2147483647) =
      (5647278486080789199, 10123972320692110086, 32767) := rfl
  have h4 : powModState 16 (5647278486080789199, 10123972320692110086, 32767) =
      (12275445934081160404, 18446744069414584320, 0) := rfl
  have h64 : powModState 64 (7, 1, (p - 1) / 2) =
      (12275445934081160404, 18446744069414584320, 0) := by
    change powModState (16 + (16 + (16 + 16))) (7, 1, (p - 1) / 2) = _
    rw [powModState_add, h1, powModState_add, h2, powModState_add, h3, h4]
  have hval : (Fp.pow Fp.seven ((p - 1) / 2)).val.toNat = p - 1 := by
    unfold Fp.pow
    rw [powBits_val_toNat]
    change (powModState 64 (7, 1, (p - 1) / 2)).2.1 = p - 1
    rw [h64]
    rfl
  constructor
  · apply Fp.ext_nat
    rw [hval]
    rfl
  · exact hval

/-- Pure `Nat` repeated squaring mod `p` matching `Fp.sqRepeat`. -/
def sqRepeatNat : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => sqRepeatNat k ((a * a) % p)

theorem sqRepeat_val_toNat (k : Nat) (a : Fp) :
    (Fp.sqRepeat k a).val.toNat = sqRepeatNat k a.val.toNat := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold Fp.sqRepeat sqRepeatNat
    rw [ih]
    unfold Fp.mul
    rw [Fp.mulU64_spec]

/-- Primitive `2^32`-th root of unity check for `w32`: `w32^(2^31) = -1` and `w32^(2^32) = 1`. -/
theorem w32_primitive_order :
    Fp.sqRepeat 31 Fp.w32 = Fp.negOne ∧ Fp.sqRepeat 32 Fp.w32 = Fp.one := by
  constructor
  · apply Fp.ext_nat
    rw [sqRepeat_val_toNat]
    rfl
  · apply Fp.ext_nat
    rw [sqRepeat_val_toNat]
    rfl

/-! ## 4. Merkle Domain Separation & Sumcheck Soundness -/

private theorem foldl_push_head (f : Nat → UInt8) (xs : List Nat) (b : ByteArray)
    (hne : 0 < b.data.size) :
    (xs.foldl (fun acc i => acc.push (f i)) b).data[0]? = b.data[0]? := by
  induction xs generalizing b with
  | nil => rfl
  | cons x rest ih =>
    have hne' : 0 < (b.push (f x)).data.size := by
      simp [ByteArray.push, Array.size_push]
    rw [List.foldl_cons, ih _ hne']
    have hEq : (b.push (f x)).data = b.data.push (f x) := rfl
    rw [hEq, Array.getElem?_push]
    have h0 : 0 ≠ b.data.size := Nat.ne_of_lt hne
    have h0s : 0 ≠ b.size := h0
    simp [h0s]

private theorem foldl_push_size_pos (f : Nat → UInt8) (xs : List Nat) (b : ByteArray)
    (hne : 0 < b.data.size) :
    0 < (xs.foldl (fun acc i => acc.push (f i)) b).data.size := by
  induction xs generalizing b with
  | nil => exact hne
  | cons x rest ih =>
    exact ih _ (by simp [ByteArray.push])

/-- Leaf preimages (`0x00 || payload`) and internal node preimages (`0x01 || left || right`)
    have strictly distinct prefix bytes and can never collide, preventing second-preimage attacks. -/
theorem merkle_domain_separation :
    merkleLeafTag ≠ merkleNodeTag ∧
    ∀ (payload left right : ByteArray), merkleLeafInput payload ≠ merkleNodeInput left right := by
  constructor
  · decide
  · intro payload left right hEq
    have h0 := congrArg (fun b : ByteArray => b.data[0]?) hEq
    simp [merkleLeafInput, merkleNodeInput, merkleLeafTag, merkleNodeTag] at h0
    have hl : 0 < ((ByteArray.emptyWithCapacity (1 + payload.size)).push 0).data.size := by
      simp [ByteArray.push, ByteArray.emptyWithCapacity]
    have hr1 : 0 < ((ByteArray.emptyWithCapacity (1 + left.size + right.size)).push 1).data.size := by
      simp [ByteArray.push, ByteArray.emptyWithCapacity]
    have hFoldL : (List.foldl (fun (b : ByteArray) a => b.push (if h : a < payload.size then payload[a] else 0))
        ((ByteArray.emptyWithCapacity (1 + payload.size)).push 0) (List.range' 0 payload.size)).data[0]? = some 0 := by
      rw [foldl_push_head _ _ _ hl]; rfl
    have hMidSize := foldl_push_size_pos (fun a => if h : a < left.size then left[a] else 0)
      (List.range' 0 left.size) ((ByteArray.emptyWithCapacity (1 + left.size + right.size)).push 1) hr1
    have hFoldR : (List.foldl (fun (b : ByteArray) a => b.push (if h : a < right.size then right[a] else 0))
        (List.foldl (fun (b : ByteArray) a => b.push (if h : a < left.size then left[a] else 0))
          ((ByteArray.emptyWithCapacity (1 + left.size + right.size)).push 1) (List.range' 0 left.size))
        (List.range' 0 right.size)).data[0]? = some 1 := by
      rw [foldl_push_head _ _ _ hMidSize, foldl_push_head _ _ _ hr1]; rfl
    have hContra : (some (0 : UInt8)) = some 1 := by
      rw [← hFoldL, ← hFoldR]
      simpa [ByteArray.push, ByteArray.emptyWithCapacity] using h0
    cases hContra

/-- If `verifySumcheckRound` accepts, the round polynomial satisfies `p(0) + p(1) = claimedSum`. -/
theorem sumcheck_round_soundness_check (round : SumcheckRound) (claimedSum : Fp2) :
    verifySumcheckRound round claimedSum = true →
    Fp2.add (round.eval Fp2.zero) (round.eval Fp2.one) = claimedSum := by
  intro h
  unfold verifySumcheckRound at h
  exact (Fp2.beq_iff_eq _ _).mp h

/-! ## 5. WHIR Verifier Soundness Boundary Theorems -/

/-- `whirVerify` rejects any proof with invalid `numRounds` or mismatched `rounds.size`. -/
theorem whir_verify_rejects_bad_round_count
    (params : WhirParams) (stmt : WhirStatement) (proof : WhirProof)
    (hBad : params.numRounds = 0 ∨ params.numRounds > params.numVars ∨
            proof.rounds.size ≠ params.numRounds) :
    whirVerify params stmt proof = false := by
  unfold whirVerify
  rcases hBad with h0 | hGt | hSz
  · simp [h0]
  · simp [hGt]
  · have hNe : (proof.rounds.size != params.numRounds) = true := bne_iff_ne.mpr hSz
    simp [hNe]

/-- `whirVerify` rejects any configuration with zero STIR/FRI queries (`numQueries = 0`). -/
theorem whir_verify_rejects_empty_queries
    (params : WhirParams) (stmt : WhirStatement) (proof : WhirProof)
    (hZero : params.numQueries = 0) :
    whirVerify params stmt proof = false := by
  unfold whirVerify
  simp [hZero]

/-- `whirVerify` rejects any proof whose initial root does not match `stmt.commitmentRoot`
    or whose commitment root is not 32 bytes. -/
theorem whir_verify_rejects_wrong_commitment
    (params : WhirParams) (stmt : WhirStatement) (proof : WhirProof)
    (hBad : stmt.commitmentRoot.size ≠ 32 ∨ proof.initialRoot ≠ stmt.commitmentRoot) :
    whirVerify params stmt proof = false := by
  unfold whirVerify
  rcases hBad with hSz | hNe
  · have hSzB : (stmt.commitmentRoot.size != 32) = true := bne_iff_ne.mpr hSz
    simp [hSzB]
  · have hNeB : (proof.initialRoot != stmt.commitmentRoot) = true := bne_iff_ne.mpr hNe
    simp [hNeB]

end WhirZkpProofs

end SiloNet
