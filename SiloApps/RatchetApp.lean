import SiloNet.Goldilocks
import SiloNet.WhirZkp
import SiloNet.TripleRatchetZkp
import SiloNet.ManifestV2
import SiloApps.Manifests

/-! # SiloApps.RatchetApp — Isolated Runnable `silo.crypto.triple_ratchet_zkp` App

Hardware-agnostic, pure Lean 4 isolated application wrapping `SiloNet.TripleRatchetZkp`
behind Core 0's `SiloNet.ManifestV2.verifyAppAdmission` (`WhirZkp.verifyManifestProof`)
and peer step verification (`verifyStepProof`).

Strict TCB boundary:
- ZERO `BaseIO`, ZERO MMIO, ZERO `unsafe`, ZERO `partial`, ZERO `extern`, ZERO `sorry`,
  ZERO `Lean.ofReduceBool`.
- Prior epoch symmetric chain keys are explicitly zeroed on every transition (`wipedCount`). -/

namespace SiloApps

namespace RatchetApp

open SiloNet.Goldilocks
open SiloNet.WhirZkp
open SiloNet.TripleRatchetZkp
open SiloNet.ManifestV2

/-- Canonical `SILO_MANIFEST` v2 declaration for `silo.crypto.triple_ratchet_zkp` v1.0.0. -/
def manifest (imageSha256 : ByteArray := zeroSha256) (gitSha8 : UInt64 := 0)
    (zkpProofOff : UInt32 := 0x10000) (zkpProofLen : UInt32 := 2048) : ManifestV2 :=
  SiloApps.ratchetManifest imageSha256 gitSha8 zkpProofOff zkpProofLen

/-- Runtime state for an isolated `RatchetApp` instance. -/
structure RatchetAppState where
  admitted            : Bool              := false
  grantedCaps         : UInt64            := 0
  groupRoot           : ByteArray         := zeroSha256
  epochState          : RatchetEpochState :=
    initEpochState zeroSha256 zeroSha256 zeroSha256
  acceptedTransitions : UInt64            := 0
  rejectedTransitions : UInt64            := 0
  wipedCount          : UInt64            := 0
  lastMsgKeyTag       : UInt32            := 0

/-- Core 0 admission gate: verifies `ManifestV2` + WHIR PQ ZKP proof via
    `SiloNet.ManifestV2.verifyAppAdmission` (which delegates to `WhirZkp.verifyManifestProof`).
    Fails closed (returns `none`) on missing/invalid proof, ABI mismatch, or tampered manifest. -/
def admitApp (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (groupRoot : ByteArray) (manifestProof? : Option WhirProof)
    (initialSecret dhPub : ByteArray)
    (params : WhirParams := defaultPolicyParams) : Option RatchetAppState :=
  match verifyAppAdmission m coreAbi policyCaps groupRoot manifestProof? params with
  | none => none
  | some granted =>
    if !hasCap granted CAP_CRYPTO_WHIR_VERIFIED then none
    else
      some {
        admitted := true
        grantedCaps := granted
        groupRoot := groupRoot
        epochState := initEpochState initialSecret dhPub groupRoot
      }

private def tag4 (b : @& ByteArray) : UInt32 :=
  if b.size < 4 then 0
  else (b.get! 0).toUInt32 ||| ((b.get! 1).toUInt32 <<< 8) |||
       ((b.get! 2).toUInt32 <<< 16) ||| ((b.get! 3).toUInt32 <<< 24)

private def isAllZero32 (b : @& ByteArray) : Bool := Id.run do
  if b.size != 32 then return false
  for i in [:32] do
    if b.get! i != 0 then return false
  return true

/-- Advance one Triple Ratchet epoch inside the isolated app, wiping the prior chain key. -/
def advanceAndEmit (st : RatchetAppState) (secrets : EpochSecrets)
    : Option (RatchetAppState × RatchetTransition × ByteArray) :=
  if !st.admitted then none
  else
    let res := stepEpoch st.epochState secrets
    if !isAllZero32 res.wipedPriorKey then none
    else
      let st' : RatchetAppState := {
        st with
        epochState := res.nextState
        wipedCount := st.wipedCount + 1
        lastMsgKeyTag := tag4 res.msgEncKey
      }
      some (st', res.transition, res.msgEncKey)

/-- Verify a peer's `RatchetTransition` using `TripleRatchetZkp.verifyRatchetTransition`
    (strict epoch monotonicity, transcript chaining, DH/PQ-KEM epoch progression, group root,
    and WHIR PQ ZKP proof). Updates `acceptedTransitions`/`rejectedTransitions` without mutating
    `epochState` on rejection. -/
def verifyStepProof (st : RatchetAppState) (tr : RatchetTransition) : (Bool × RatchetAppState) :=
  if !st.admitted then
    (false, { st with rejectedTransitions := st.rejectedTransitions + 1 })
  else if verifyRatchetTransition st.epochState tr then
    let nextEpochSt : RatchetEpochState := {
      st.epochState with
      dhPub := tr.nextDhPub
      dhEpoch := tr.nextDhEpoch
      pqKemEpoch := tr.nextPqKemEpoch
      epochCounter := tr.nextEpoch
      lastTranscriptHash := tr.nextTranscriptHash
    }
    (true, {
      st with
      epochState := nextEpochSt
      acceptedTransitions := st.acceptedTransitions + 1
    })
  else
    (false, { st with rejectedTransitions := st.rejectedTransitions + 1 })

/-- Build deterministic demo/test witness polynomial (16 `Fp2` evaluations). -/
def makeWitnessPoly (seed : Nat) : Array Fp2 := Id.run do
  let mut p : Array Fp2 := Array.mkEmpty 16
  for i in [:16] do
    p := p.push ⟨Fp.ofNat (i * 41 + seed * 7 + 3), Fp.ofNat (i * 67 + seed * 11 + 19)⟩
  return p

private def flipByte0 (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then b.set 0 ((b[0]'h) ^^^ 0x01) h else b

/-- Comprehensive positive & negative self-test exercising:
    1. Core 0 `WhirZkp.verifyManifestProof` via `ManifestV2.verifyAppAdmission`,
    2. Manifest tamper rejections (missing proof, bad ABI, mutated version, tampered `finalPoly`),
    3. Multi-epoch `0 -> 1 -> 2` `advanceAndEmit` + `verifyStepProof` + prior-key wipe check,
    4. Step tamper rejections (replay, rollback, fork, rogue group root, PQ epoch regression, tampered WHIR proof). -/
def selfTest : Bool := Id.run do
  let memberPoly := makeWitnessPoly 1
  let params := defaultPolicyParams
  let groupRoot := commitPolynomial ratchetWhirParams memberPoly
  let manifestRoot := commitPolynomial params memberPoly
  let m := manifest manifestRoot 0x0000000000000001
  let policy := CAP_CRYPTO_WHIR_VERIFIED
  let stmt := toPolicyStatement m coreAbiV2 manifestRoot
  let manProof := proveManifestProof stmt memberPoly params
  let initSec := Secp.Sha256.hash "silo-ratchet-app-init".toUTF8
  let dh0 := Secp.Sha256.hash "silo-ratchet-app-dh0".toUTF8

  -- 1. Positive admission
  let some sender0 := admitApp m coreAbiV2 policy manifestRoot (some manProof) initSec dh0 params
    | return false
  let sender0 := { sender0 with groupRoot := groupRoot, epochState := initEpochState initSec dh0 groupRoot }
  let recv0 := sender0

  -- 2. Negative admission tests
  let missingRej := (admitApp m coreAbiV2 policy manifestRoot none initSec dh0 params).isNone
  let badAbiRej  := (admitApp m coreAbiV1 policy manifestRoot (some manProof) initSec dh0 params).isNone
  let badVerRej  := (admitApp { m with appVerPatch := 9 } coreAbiV2 policy manifestRoot (some manProof) initSec dh0 params).isNone
  let badManProof :=
    if h : 0 < manProof.finalPoly.size then
      { manProof with finalPoly := manProof.finalPoly.set 0 (Fp2.add (manProof.finalPoly[0]'h) Fp2.one) h }
    else manProof
  let badProofRej := (admitApp m coreAbiV2 policy manifestRoot (some badManProof) initSec dh0 params).isNone
  let noCapRej := (admitApp m coreAbiV2 0 manifestRoot (some manProof) initSec dh0 params).isNone
  let admitNegOk := missingRej && badAbiRej && badVerRej && badProofRej && noCapRej

  -- 3. Multi-epoch 0 -> 1 -> 2 progression with key wipe verification
  let some (sender1, tr1, msgKey1) := advanceAndEmit sender0 {
      nextDhPub := Secp.Sha256.hash "silo-ratchet-dh-1".toUTF8
      dhSharedSecret := Secp.Sha256.hash "silo-ratchet-dh-ss-1".toUTF8
      pqKemSharedSecret := Secp.Sha256.hash "silo-ratchet-pq-ss-1".toUTF8
      memberWitnessPoly := memberPoly }
    | return false
  let (ok1, recv1) := verifyStepProof recv0 tr1
  if !ok1 || sender1.wipedCount != 1 || msgKey1.size != 32 then return false

  let some (sender2, tr2, msgKey2) := advanceAndEmit sender1 {
      nextDhPub := Secp.Sha256.hash "silo-ratchet-dh-2".toUTF8
      dhSharedSecret := Secp.Sha256.hash "silo-ratchet-dh-ss-2".toUTF8
      pqKemSharedSecret := Secp.Sha256.hash "silo-ratchet-pq-ss-2".toUTF8
      memberWitnessPoly := memberPoly }
    | return false
  let (ok2, recv2) := verifyStepProof recv1 tr2
  if !ok2 || sender2.wipedCount != 2 || msgKey2 == msgKey1 || recv2.acceptedTransitions != 2 then
    return false

  -- 4. Negative step tamper tests
  let (rReplay, recvA) := verifyStepProof recv1 tr1
  let (rRollback, _)   := verifyStepProof recv1 { tr2 with nextEpoch := 0 }
  let (rForkPrev, _)   := verifyStepProof recv1 { tr2 with prevTranscriptHash := flipByte0 tr2.prevTranscriptHash }
  let (rForkNext, _)   := verifyStepProof recv1 { tr2 with nextTranscriptHash := flipByte0 tr2.nextTranscriptHash }
  let (rRogueGrp, _)   := verifyStepProof { recv1 with epochState := { recv1.epochState with groupRoot := flipByte0 groupRoot } } tr2
  let (rPqReg, _)      := verifyStepProof recv1 { tr2 with nextPqKemEpoch := 0 }
  let badStepProof     := { tr2.zkpProof with initialOodEval := Fp2.add tr2.zkpProof.initialOodEval Fp2.one }
  let (rBadWhir, _)    := verifyStepProof recv1 { tr2 with zkpProof := badStepProof }
  let stepNegOk := !rReplay && recvA.rejectedTransitions == 1 && !rRollback && !rForkPrev &&
                   !rForkNext && !rRogueGrp && !rPqReg && !rBadWhir

  return admitNegOk && stepNegOk

end RatchetApp

end SiloApps
