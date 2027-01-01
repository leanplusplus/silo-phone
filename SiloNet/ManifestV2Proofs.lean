import SiloNet.ManifestV2

/-! # SiloNet.ManifestV2Proofs — Formal Codec, ABI, Rollback & Capability Proofs

Zero `sorry`, zero `native_decide`, standard Lean axioms only
(`propext`, `Quot.sound`, `Classical.choice`). -/

namespace SiloNet

namespace ManifestV2Proofs

open SiloNet.ManifestV2

/-! ## 1. Big-Endian Serialization Roundtrip Lemmas -/

theorem rdU16Be_putU16Be (v : UInt16) (rest : List UInt8) :
    rdU16Be (putU16Be v ++ rest) = some (v, rest) := by
  unfold putU16Be rdU16Be
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [hlt, h8]
  · have hsub : i - 8 < 8 := by omega
    have hsub16 : i - 8 < 16 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hlt, h8, hsub, hsub16, hadd]

theorem rdU32Be_putU32Be (v : UInt32) (rest : List UInt8) :
    rdU32Be (putU32Be v ++ rest) = some (v, rest) := by
  unfold putU32Be rdU32Be
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [hlt, h8, h16, h24]
  · by_cases h16 : i < 16
    · have h24 : i < 24 := by omega
      have hsub : i - 8 < 8 := by omega
      have hsub32 : i - 8 < 32 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [hlt, h8, h16, h24, hsub, hsub32, hadd]
    · by_cases h24 : i < 24
      · have hnot8 : ¬ (i - 8 < 8) := by omega
        have hsub : i - 16 < 8 := by omega
        have hsub32 : i - 16 < 32 := by omega
        have hadd : 16 + (i - 16) = i := by omega
        simp [hlt, h8, h16, h24, hnot8, hsub, hsub32, hadd]
      · have hnot8 : ¬ (i - 8 < 8) := by omega
        have hnot16 : ¬ (i - 16 < 8) := by omega
        have hsub : i - 24 < 8 := by omega
        have hsub32 : i - 24 < 32 := by omega
        have hadd : 24 + (i - 24) = i := by omega
        simp [hlt, h8, h16, h24, hnot8, hnot16, hsub, hsub32, hadd]

theorem rdU64Be_putU64Be (v : UInt64) (rest : List UInt8) :
    rdU64Be (putU64Be v ++ rest) = some (v, rest) := by
  unfold putU64Be rdU64Be
  rw [List.append_assoc, rdU32Be_putU32Be]
  dsimp only [Bind.bind, Option.bind]
  rw [rdU32Be_putU32Be]
  dsimp only [Bind.bind, Option.bind]
  congr 1; congr 1
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp [hlt, h32]
  · have hsub : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hlt, h32, hsub, hsub64, hadd]

theorem takeExact_append (xs ys : List UInt8) :
    takeExact xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => simp [takeExact]
  | cons x xs ih =>
    simp [takeExact, ih]

private theorem padOrTrim32_eq_self (b : ByteArray) (hLen : b.size = sha256Bytes) :
    padOrTrim32 b = b.data.toList := by
  unfold padOrTrim32
  have h : b.data.toList.length = sha256Bytes := by
    rw [Array.length_toList]
    exact hLen
  simp [h]

private theorem string_fromUTF8_toUTF8 (s : String) :
    String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.toUTF8, s.isValidUTF8]

/-! ## 2. Exact `SILO_MANIFEST` v2 Encode/Decode Roundtrip Proof -/

/-- Well-formed `ManifestV2` values (32-byte `imageSha256` and `< 65536`-byte `appId`)
    roundtrip exactly through `encode` and `decode`. -/
theorem encode_decode_roundtrip (m : ManifestV2)
    (hSha : m.imageSha256.size = sha256Bytes)
    (hIdLen : m.appId.toUTF8.size < 65536) :
    decode (encode m) = some m := by
  unfold decode encode encodeBytes decodeBytes
  dsimp only
  rw [List.toList_toArray]
  have hMagicLen : (8 : Nat) = magicBytes.length := rfl
  rw [hMagicLen]
  simp only [List.append_assoc]
  rw [takeExact_append]
  dsimp only [Bind.bind, Option.bind]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [rdU32Be_putU32Be]
  dsimp only [Bind.bind, Option.bind]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [rdU16Be_putU16Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU16Be_putU16Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU16Be_putU16Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU16Be_putU16Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU32Be_putU32Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU64Be_putU64Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU32Be_putU32Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU32Be_putU32Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU64Be_putU64Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU32Be_putU32Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU32Be_putU32Be]; dsimp only [Bind.bind, Option.bind]
  rw [padOrTrim32_eq_self m.imageSha256 hSha]
  have hShaListLen : sha256Bytes = m.imageSha256.data.toList.length := by
    rw [Array.length_toList]
    exact hSha.symm
  rw [hShaListLen, takeExact_append]
  dsimp only [Bind.bind, Option.bind]
  rw [rdU16Be_putU16Be]
  dsimp only [Bind.bind, Option.bind]
  have hOne : (1 : UInt16).toNat = 1 := rfl
  rw [hOne]
  unfold parseTlvs
  rw [rdU16Be_putU16Be]; dsimp only [Bind.bind, Option.bind]
  rw [rdU16Be_putU16Be]; dsimp only [Bind.bind, Option.bind]
  have hIdNat : m.appId.toUTF8.data.toList.length.toUInt16.toNat = m.appId.toUTF8.data.toList.length := by
    have hSz : m.appId.utf8ByteSize < 65536 := by
      simpa [String.toUTF8] using hIdLen
    simp [Nat.toUInt16, UInt16.ofNat, UInt16.toNat, BitVec.toNat_ofNat, hSz]
  rw [hIdNat, listTake_eq_take, List.take_length]
  have hTakeId := takeExact_append m.appId.toUTF8.data.toList []
  rw [List.append_nil] at hTakeId
  rw [hTakeId]
  dsimp only [Bind.bind, Option.bind]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hUtf8Bytes : ByteArray.mk m.appId.toUTF8.data.toList.toArray = m.appId.toUTF8 := by
    cases m.appId.toUTF8 with
    | mk arr => simp
  rw [hUtf8Bytes, string_fromUTF8_toUTF8]
  dsimp only [parseTlvs, Bind.bind, Option.bind]

/-- Any byte stream whose first 8 bytes do not match `"SLMN0002"` is rejected by `decodeBytes`. -/
theorem decode_rejects_bad_magic (bs : List UInt8)
    (hBad : ∀ rest, takeExact 8 bs = some (magicBytes, rest) → False) :
    decodeBytes bs = none := by
  unfold decodeBytes
  cases hTake : takeExact 8 bs with
  | none => rfl
  | some p =>
    rcases p with ⟨magic, rest⟩
    by_cases hEq : magic = magicBytes
    · exfalso; exact hBad rest (by simpa [hEq] using hTake)
    · dsimp only [Bind.bind, Option.bind]
      have hBne : (magic != magicBytes) = true := bne_iff_ne.mpr hEq
      simp [hBne]

/-! ## 3. Core 0 ABI Compatibility Proofs -/

/-- `checkAbiCompat` rejects any `coreAbi` strictly below `minCoreAbi` or strictly above `maxCoreAbi`. -/
theorem abiCompat_rejects_out_of_range (coreAbi : UInt32) (m : ManifestV2)
    (hOut : coreAbi < m.minCoreAbi ∨ m.maxCoreAbi < coreAbi) :
    checkAbiCompat coreAbi m = false := by
  unfold checkAbiCompat
  rcases hOut with hLow | hHigh
  · have hNotLe : ¬ (m.minCoreAbi ≤ coreAbi) := by
      intro hLe
      exact Nat.not_lt.mpr hLe hLow
    have hDec : decide (m.minCoreAbi ≤ coreAbi) = false := decide_eq_false hNotLe
    simp [hDec]
  · have hNotLe : ¬ (coreAbi ≤ m.maxCoreAbi) := by
      intro hLe
      exact Nat.not_lt.mpr hLe hHigh
    have hDec : decide (coreAbi ≤ m.maxCoreAbi) = false := decide_eq_false hNotLe
    simp [hDec]

/-- Exact iff characterization of `checkAbiCompat`. -/
theorem abiCompat_iff (coreAbi : UInt32) (m : ManifestV2) :
    checkAbiCompat coreAbi m = true ↔ (m.minCoreAbi ≤ coreAbi ∧ coreAbi ≤ m.maxCoreAbi) := by
  unfold checkAbiCompat
  simp [Bool.and_eq_true]

/-! ## 4. Crash-Threshold Auto-Revert Proofs -/

/-- Reaching `maxCrashesBeforeRevert` crashes within `maxCrashWindowSec` forces `recordCrash`
    into a safe fallback state (`.bundled` or `.revertedFailOpen`, never `.hotSwapped`). -/
theorem crash_threshold_reverts_to_safe_state (st : AppRollbackState) (nowSec : UInt64)
    (hPos : (0 : UInt32) < st.maxCrashesBeforeRevert.toUInt32)
    (hInWin : st.crashesInWindow > 0 ∧
              st.windowStartSec ≤ nowSec ∧
              nowSec - st.windowStartSec < st.maxCrashWindowSec.toUInt64)
    (hReach : st.maxCrashesBeforeRevert.toUInt32 ≤ st.crashesInWindow + 1) :
    isSafeFallback (recordCrash st nowSec).mode = true := by
  unfold recordCrash
  cases hMode : st.mode with
  | revertedFailOpen =>
    simp [isSafeFallback]
  | bundled =>
    have hWinTrue :
        (decide ((0 : UInt32) < st.crashesInWindow) &&
         decide (st.windowStartSec ≤ nowSec) &&
         decide (nowSec - st.windowStartSec < st.maxCrashWindowSec.toUInt64)) = true := by
      simp [hInWin.1, hInWin.2.1, hInWin.2.2]
    have hTrig :
        (decide ((0 : UInt32) < st.maxCrashesBeforeRevert.toUInt32) &&
         decide (st.maxCrashesBeforeRevert.toUInt32 ≤ st.crashesInWindow + 1)) = true := by
      simp [hPos, hReach]
    simp [hWinTrue, hTrig, revertTarget, hMode, isSafeFallback]
  | hotSwapped =>
    have hWinTrue :
        (decide ((0 : UInt32) < st.crashesInWindow) &&
         decide (st.windowStartSec ≤ nowSec) &&
         decide (nowSec - st.windowStartSec < st.maxCrashWindowSec.toUInt64)) = true := by
      simp [hInWin.1, hInWin.2.1, hInWin.2.2]
    have hTrig :
        (decide ((0 : UInt32) < st.maxCrashesBeforeRevert.toUInt32) &&
         decide (st.maxCrashesBeforeRevert.toUInt32 ≤ st.crashesInWindow + 1)) = true := by
      simp [hPos, hReach]
    cases hFb : st.hasBundledFallback <;>
      simp [hWinTrue, hTrig, revertTarget, hMode, hFb, isSafeFallback]

/-- If a `.bundled` app hits the crash threshold within the crash window, it reverts
    directly to `.revertedFailOpen` (Core 0 fail-open stub). -/
theorem bundled_crash_threshold_reverts_failOpen (st : AppRollbackState) (nowSec : UInt64)
    (hBundled : st.mode = .bundled)
    (hPos : (0 : UInt32) < st.maxCrashesBeforeRevert.toUInt32)
    (hInWin : st.crashesInWindow > 0 ∧
              st.windowStartSec ≤ nowSec ∧
              nowSec - st.windowStartSec < st.maxCrashWindowSec.toUInt64)
    (hReach : st.maxCrashesBeforeRevert.toUInt32 ≤ st.crashesInWindow + 1) :
    (recordCrash st nowSec).mode = .revertedFailOpen := by
  unfold recordCrash
  rw [hBundled]
  have hWinTrue :
      (decide ((0 : UInt32) < st.crashesInWindow) &&
       decide (st.windowStartSec ≤ nowSec) &&
       decide (nowSec - st.windowStartSec < st.maxCrashWindowSec.toUInt64)) = true := by
    simp [hInWin.1, hInWin.2.1, hInWin.2.2]
  have hTrig :
      (decide ((0 : UInt32) < st.maxCrashesBeforeRevert.toUInt32) &&
       decide (st.maxCrashesBeforeRevert.toUInt32 ≤ st.crashesInWindow + 1)) = true := by
    simp [hPos, hReach]
  simp [hWinTrue, hTrig, revertTarget, hBundled]

/-- Once in `.revertedFailOpen`, further crashes never leave fail-open mode. -/
theorem revertedFailOpen_is_absorbing (st : AppRollbackState) (nowSec : UInt64)
    (hFail : st.mode = .revertedFailOpen) :
    (recordCrash st nowSec).mode = .revertedFailOpen := by
  unfold recordCrash
  rw [hFail]

/-! ## 5. Capability Intersection Subset & Monotonicity Proofs -/

private theorem bv64_and_subset_left (a b : BitVec 64) : ((a &&& b) &&& a) = (a &&& b) := by
  ext i hi
  simp only [BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_and_subset_right (a b : BitVec 64) : ((a &&& b) &&& b) = (a &&& b) := by
  ext i hi
  simp only [BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> rfl

private theorem bv64_and_monotone (m1 m2 p1 p2 : BitVec 64)
    (hm : (m1 &&& m2) = m1) (hp : (p1 &&& p2) = p1) :
    ((m1 &&& p1) &&& (m2 &&& p2)) = (m1 &&& p1) := by
  ext i hi
  have hmi : (m1[i] && m2[i]) = m1[i] := by
    have := congrArg (fun x => x[i]) hm
    simpa [BitVec.getElem_and] using this
  have hpi : (p1[i] && p2[i]) = p1[i] := by
    have := congrArg (fun x => x[i]) hp
    simpa [BitVec.getElem_and] using this
  simp only [BitVec.getElem_and]
  cases hm1 : m1[i] <;> cases hm2 : m2[i] <;> cases hp1 : p1[i] <;> cases hp2 : p2[i] <;>
    simp_all

/-- Granted capabilities are always a subset of BOTH the manifest's requested caps and
    Core 0's policy caps, and `grantCaps` is monotone in both arguments. -/
theorem cap_intersection_monotone (m1 m2 p1 p2 : UInt64)
    (hm : capSubset m1 m2 = true) (hp : capSubset p1 p2 = true) :
    capSubset (grantCaps m1 p1) m1 = true ∧
    capSubset (grantCaps m1 p1) p1 = true ∧
    capSubset (grantCaps m1 p1) (grantCaps m2 p2) = true := by
  unfold capSubset grantCaps at *
  simp only [beq_iff_eq] at *
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.eq_of_toBitVec_eq
    simpa [UInt64.toBitVec_and] using bv64_and_subset_left m1.toBitVec p1.toBitVec
  · apply UInt64.eq_of_toBitVec_eq
    simpa [UInt64.toBitVec_and] using bv64_and_subset_right m1.toBitVec p1.toBitVec
  · apply UInt64.eq_of_toBitVec_eq
    have hmBv : (m1.toBitVec &&& m2.toBitVec) = m1.toBitVec := by
      simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hm
    have hpBv : (p1.toBitVec &&& p2.toBitVec) = p1.toBitVec := by
      simpa [UInt64.toBitVec_and] using congrArg UInt64.toBitVec hp
    simpa [UInt64.toBitVec_and] using bv64_and_monotone m1.toBitVec m2.toBitVec p1.toBitVec p2.toBitVec hmBv hpBv

/-! ## 6. Core 0 WHIR PQ ZKP Admission Gate Proofs -/

/-- `verifyAppAdmission` rejects any manifest whose ABI range excludes `coreAbi`. -/
theorem verifyAppAdmission_rejects_abi_out_of_range
    (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (rootCommitment : ByteArray) (proof? : Option WhirZkp.WhirProof) (params : WhirZkp.WhirParams)
    (hOut : coreAbi < m.minCoreAbi ∨ m.maxCoreAbi < coreAbi) :
    verifyAppAdmission m coreAbi policyCaps rootCommitment proof? params = none := by
  unfold verifyAppAdmission
  rw [abiCompat_rejects_out_of_range coreAbi m hOut]
  rfl

/-- `verifyAppAdmission` refuses any manifest requesting `CAP_CRYPTO_WHIR_VERIFIED` when no proof is supplied. -/
theorem verifyAppAdmission_requires_proof_when_whir_cap
    (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (rootCommitment : ByteArray) (params : WhirZkp.WhirParams)
    (hReq : hasCap m.capMask64 CAP_CRYPTO_WHIR_VERIFIED = true) :
    verifyAppAdmission m coreAbi policyCaps rootCommitment none params = none := by
  unfold verifyAppAdmission
  cases hAbi : checkAbiCompat coreAbi m <;> simp [hReq]

/-- `verifyAppAdmission` rejects any ZKP-gated manifest whose WHIR proof fails `verifyManifestProof`. -/
theorem verifyAppAdmission_rejects_invalid_whir_proof
    (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (rootCommitment : ByteArray) (proof : WhirZkp.WhirProof) (params : WhirZkp.WhirParams)
    (hNeed : hasCap m.capMask64 CAP_CRYPTO_WHIR_VERIFIED = true ∨ (0 : UInt32) < m.zkpProofLen)
    (hBad : WhirZkp.verifyManifestProof (toPolicyStatement m coreAbi rootCommitment) proof params = false) :
    verifyAppAdmission m coreAbi policyCaps rootCommitment (some proof) params = none := by
  unfold verifyAppAdmission
  have hNeedsTrue : (hasCap m.capMask64 CAP_CRYPTO_WHIR_VERIFIED || decide ((0 : UInt32) < m.zkpProofLen)) = true := by
    rcases hNeed with hCap | hPos
    · simp [hCap]
    · simp [hPos]
  cases hAbi : checkAbiCompat coreAbi m <;> simp [hNeedsTrue, hBad]

private theorem bv64_and3_subset_left (a b c : BitVec 64) : (((a &&& b) &&& c) &&& a) = ((a &&& b) &&& c) := by
  ext i hi
  simp only [BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

private theorem bv64_and3_subset_mid (a b c : BitVec 64) : (((a &&& b) &&& c) &&& b) = ((a &&& b) &&& c) := by
  ext i hi
  simp only [BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

/-- Any capability mask returned by `verifyAppAdmission` is always a subset of BOTH the
    manifest's requested capabilities and Core 0's policy capabilities. -/
theorem verifyAppAdmission_granted_subset
    (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (rootCommitment : ByteArray) (proof? : Option WhirZkp.WhirProof)
    (params : WhirZkp.WhirParams) (granted : UInt64)
    (hAdmit : verifyAppAdmission m coreAbi policyCaps rootCommitment proof? params = some granted) :
    capSubset granted m.capMask64 = true ∧ capSubset granted policyCaps = true := by
  unfold verifyAppAdmission at hAdmit
  split at hAdmit
  · cases hAdmit
  · split at hAdmit
    · cases hAdmit
    · dsimp only at hAdmit
      split at hAdmit
      · split at hAdmit
        · cases hAdmit
        · cases proof? with
          | none => cases hAdmit
          | some proof =>
            dsimp only at hAdmit
            split at hAdmit
            · cases hAdmit
              have hReflM : capSubset m.capMask64 m.capMask64 = true := by
                unfold capSubset
                simp only [beq_iff_eq]
                apply UInt64.eq_of_toBitVec_eq
                simp
              have hReflP : capSubset policyCaps policyCaps = true := by
                unfold capSubset
                simp only [beq_iff_eq]
                apply UInt64.eq_of_toBitVec_eq
                simp
              have hMono := cap_intersection_monotone m.capMask64 m.capMask64 policyCaps policyCaps hReflM hReflP
              exact ⟨hMono.1, hMono.2.1⟩
            · cases hAdmit
      · cases hAdmit
        unfold capSubset grantCaps
        simp only [beq_iff_eq]
        constructor
        · apply UInt64.eq_of_toBitVec_eq
          simpa [UInt64.toBitVec_and] using
            bv64_and3_subset_left m.capMask64.toBitVec policyCaps.toBitVec (~~~ CAP_CRYPTO_WHIR_VERIFIED).toBitVec
        · apply UInt64.eq_of_toBitVec_eq
          simpa [UInt64.toBitVec_and] using
            bv64_and3_subset_mid m.capMask64.toBitVec policyCaps.toBitVec (~~~ CAP_CRYPTO_WHIR_VERIFIED).toBitVec

end ManifestV2Proofs

end SiloNet
