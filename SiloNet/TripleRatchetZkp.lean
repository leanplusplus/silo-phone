import Secp.Sha256
import SiloNet.Goldilocks
import SiloNet.WhirZkp

/-! # SiloNet.TripleRatchetZkp — Pure Protocol Model for `silo.crypto.triple_ratchet_zkp`

Versioned isolated App protocol model combining:
1. Symmetric KDF chain ratchet (`symChainKey`),
2. Classical DH ratchet (`dhPub`, `dhEpoch`),
3. Post-Quantum KEM ratchet (`pqKemEpoch`, e.g. ML-KEM-1024),
4. Anonymous group authorization via Core 0's hash-only WHIR PQ ZKP (`WhirProof`)
   proving valid `epoch -> epoch + 1` transition under `groupRoot` without
   revealing device identity on the wire.

Prior epoch key material is explicitly overwritten/wiped on every transition
(designed for linear `@* SecretBuffer` wiping when compiled in EL1 / Ring-3).
Zero `BaseIO`, zero MMIO, zero `unsafe`, zero `partial`, zero `extern`, zero `sorry`. -/

namespace SiloNet

namespace TripleRatchetZkp

open SiloNet.Goldilocks
open SiloNet.WhirZkp

/-- App metadata constants for `SILO_MANIFEST` v2 binding. -/
def appId : String := "silo.crypto.triple_ratchet_zkp"
def appAbiVersion : UInt32 := 2
def appProtocolVersion : UInt32 := 0x00010000

/-- WHIR parameters used by the Triple Ratchet ZKP App. -/
def ratchetWhirParams : WhirParams :=
  { numVars := 4, numRounds := 2, logBlowup := 2, numQueries := 4, foldingFactor := 2 }

private def zero32 : ByteArray :=
  ByteArray.mk (Array.replicate 32 (0 : UInt8))

private def pushU32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

private def pushU64BE (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32BE (pushU32BE b (v >>> 32).toUInt32) v.toUInt32

/-- Domain-separated SHA-256 KDF for Triple Ratchet key derivation. -/
def kdfDerive (label : String) (ikm : ByteArray) : ByteArray :=
  Secp.Sha256.hash ("SILO-TRIPLE-RATCHET-KDF-V1:".toUTF8 ++ label.toUTF8 ++ ByteArray.mk #[0x00] ++ ikm)

/-- Per-device Triple Ratchet epoch state (linearly replaced & wiped on every step). -/
structure RatchetEpochState where
  symChainKey : ByteArray
  dhPub : ByteArray
  dhEpoch : UInt32
  pqKemEpoch : UInt32
  epochCounter : UInt64
  groupRoot : ByteArray
  lastTranscriptHash : ByteArray

/-- Ephemeral per-step ratchet inputs (zeroed after `stepEpoch` in EL1 / Ring-3). -/
structure EpochSecrets where
  nextDhPub : ByteArray
  dhSharedSecret : ByteArray
  pqKemSharedSecret : ByteArray
  bumpDhEpoch : Bool := true
  bumpPqKemEpoch : Bool := true
  memberWitnessPoly : Array Fp2

/-- Public wire transition message verified by peers & Core 0 without device identity. -/
structure RatchetTransition where
  prevEpoch : UInt64
  nextEpoch : UInt64
  nextDhPub : ByteArray
  nextDhEpoch : UInt32
  nextPqKemEpoch : UInt32
  prevTranscriptHash : ByteArray
  nextTranscriptHash : ByteArray
  groupRoot : ByteArray
  zkpProof : WhirProof

/-- Result of advancing one Triple Ratchet epoch. -/
structure StepResult where
  nextState : RatchetEpochState
  msgEncKey : ByteArray
  transition : RatchetTransition
  wipedPriorKey : ByteArray

/-- Explicitly zero secret key material in a prior `RatchetEpochState` (models `@* SecretBuffer` wipe). -/
def wipeState (s : RatchetEpochState) : RatchetEpochState :=
  { s with symChainKey := zero32 }

/-- Canonical domain-separated transcript binding for a `RatchetTransition`. -/
def transitionDomainContext (prevEpoch nextEpoch : UInt64)
    (nextDhPub : ByteArray) (nextDhEpoch nextPqKemEpoch : UInt32)
    (prevTranscriptHash nextTranscriptHash groupRoot : ByteArray) : ByteArray :=
  let b := "SILO-TRIPLE-RATCHET-ZKP-V1".toUTF8
  let b := pushU64BE (pushU64BE b prevEpoch) nextEpoch
  let b := pushU32BE (pushU32BE (b ++ nextDhPub) nextDhEpoch) nextPqKemEpoch
  b ++ prevTranscriptHash ++ nextTranscriptHash ++ groupRoot

/-- Derive the deterministic `Fp2` evaluation point for a Triple Ratchet transition proof. -/
def deriveTransitionEvalPoint (domainCtx : ByteArray) : Array Fp2 := Id.run do
  let mut tr := Transcript.init ("SILO-RATCHET-POINT-V1".toUTF8 ++ domainCtx)
  let mut pts := Array.mkEmpty ratchetWhirParams.numVars
  for _ in [:ratchetWhirParams.numVars] do
    let (p, tr') := tr.squeezeFp2
    pts := pts.push p
    tr := tr'
  return pts

/-- Construct the `WhirStatement` verified for a `RatchetTransition`. -/
def transitionToWhirStatement (tr : RatchetTransition) : WhirStatement :=
  let ctx := transitionDomainContext
    tr.prevEpoch tr.nextEpoch tr.nextDhPub tr.nextDhEpoch tr.nextPqKemEpoch
    tr.prevTranscriptHash tr.nextTranscriptHash tr.groupRoot
  { domainContext := ctx
    commitmentRoot := tr.groupRoot
    evalPoint := deriveTransitionEvalPoint ctx
    claimedVal := tr.zkpProof.claimedVal }

/-- Initialize an epoch-0 Triple Ratchet state for an authorized group root. -/
def initEpochState (initialSecret dhPub groupRoot : ByteArray) : RatchetEpochState :=
  let chain0 := kdfDerive "INIT-CHAIN" (initialSecret ++ groupRoot)
  let trHash0 := kdfDerive "INIT-TRANSCRIPT" (groupRoot ++ dhPub)
  { symChainKey := chain0
    dhPub := dhPub
    dhEpoch := 0
    pqKemEpoch := 0
    epochCounter := 0
    groupRoot := groupRoot
    lastTranscriptHash := trHash0 }

/-- Advance the Triple Ratchet by one epoch (`epoch -> epoch + 1`):
    combines Symmetric chain key + Classical DH secret + PQ KEM secret via domain-separated
    SHA-256 KDF, replaces prior state, and emits an anonymous WHIR ZKP transition proof. -/
def stepEpoch (state : RatchetEpochState) (secrets : EpochSecrets) : StepResult :=
  let nextEpoch := state.epochCounter + 1
  let nextDhEpoch := if secrets.bumpDhEpoch then state.dhEpoch + 1 else state.dhEpoch
  let nextPqKemEpoch := if secrets.bumpPqKemEpoch then state.pqKemEpoch + 1 else state.pqKemEpoch
  -- Combine all 3 ratchet entropy sources + prior transcript hash
  let ikm :=
    state.symChainKey ++
    secrets.dhSharedSecret ++
    secrets.pqKemSharedSecret ++
    secrets.nextDhPub ++
    pushU64BE ByteArray.empty nextEpoch ++
    pushU32BE (pushU32BE ByteArray.empty nextDhEpoch) nextPqKemEpoch ++
    state.lastTranscriptHash ++
    state.groupRoot
  let nextSymChainKey := kdfDerive "CHAIN-KEY" ikm
  let msgEncKey := kdfDerive "MSG-AEAD-KEY" ikm
  let nextTranscriptHash := kdfDerive "TRANSCRIPT"
    (state.lastTranscriptHash ++ secrets.nextDhPub ++
      pushU64BE ByteArray.empty nextEpoch ++
      pushU32BE (pushU32BE ByteArray.empty nextDhEpoch) nextPqKemEpoch ++
      state.groupRoot)
  let domainCtx := transitionDomainContext
    state.epochCounter nextEpoch secrets.nextDhPub nextDhEpoch nextPqKemEpoch
    state.lastTranscriptHash nextTranscriptHash state.groupRoot
  let evalPt := deriveTransitionEvalPoint domainCtx
  let proof := whirProve ratchetWhirParams domainCtx secrets.memberWitnessPoly evalPt
  let transition : RatchetTransition :=
    { prevEpoch := state.epochCounter
      nextEpoch := nextEpoch
      nextDhPub := secrets.nextDhPub
      nextDhEpoch := nextDhEpoch
      nextPqKemEpoch := nextPqKemEpoch
      prevTranscriptHash := state.lastTranscriptHash
      nextTranscriptHash := nextTranscriptHash
      groupRoot := state.groupRoot
      zkpProof := proof }
  let wiped := wipeState state
  let nextState : RatchetEpochState :=
    { symChainKey := nextSymChainKey
      dhPub := secrets.nextDhPub
      dhEpoch := nextDhEpoch
      pqKemEpoch := nextPqKemEpoch
      epochCounter := nextEpoch
      groupRoot := state.groupRoot
      lastTranscriptHash := nextTranscriptHash }
  { nextState := nextState
    msgEncKey := msgEncKey
    transition := transition
    wipedPriorKey := wiped.symChainKey }

/-- Verify a peer's `RatchetTransition` against the local `RatchetEpochState`.
    Enforces strict epoch monotonicity (anti-replay/anti-rollback), transcript chaining
    (anti-fork), DH/PQ-KEM epoch monotonicity, group membership root, and WHIR ZKP validity. -/
def verifyRatchetTransition (localState : RatchetEpochState) (tr : RatchetTransition) : Bool :=
  if tr.groupRoot.size != 32 || tr.nextDhPub.size != 32 ||
     tr.prevTranscriptHash.size != 32 || tr.nextTranscriptHash.size != 32 then false
  else if tr.groupRoot != localState.groupRoot then false
  else if tr.prevEpoch != localState.epochCounter then false
  else if tr.nextEpoch != localState.epochCounter + 1 then false
  else if tr.prevTranscriptHash != localState.lastTranscriptHash then false
  else if tr.nextDhEpoch < localState.dhEpoch || tr.nextPqKemEpoch < localState.pqKemEpoch then false
  else if tr.nextDhEpoch == localState.dhEpoch && tr.nextPqKemEpoch == localState.pqKemEpoch then false
  else
    let expectedTrHash := kdfDerive "TRANSCRIPT"
      (localState.lastTranscriptHash ++ tr.nextDhPub ++
        pushU64BE ByteArray.empty tr.nextEpoch ++
        pushU32BE (pushU32BE ByteArray.empty tr.nextDhEpoch) tr.nextPqKemEpoch ++
        localState.groupRoot)
    if tr.nextTranscriptHash != expectedTrHash then false
    else
      whirVerify ratchetWhirParams (transitionToWhirStatement tr) tr.zkpProof

private def flipFirstByte (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then
    b.set 0 ((b[0]'h) ^^^ 0x01) h
  else b

/-- End-to-end Triple Ratchet ZKP self-test covering multi-epoch progression,
    prior-key wiping, and replay / rollback / fork / rogue-group / tampered-proof rejection. -/
def selfTest : Bool := Id.run do
  -- 1. Build anonymous member witness polynomial & group root
  let mut memberPoly : Array Fp2 := Array.mkEmpty 16
  for i in [:16] do
    memberPoly := memberPoly.push ⟨Fp.ofNat (i * 41 + 7), Fp.ofNat (i * 67 + 19)⟩
  let groupRoot := commitPolynomial ratchetWhirParams memberPoly
  let initSecret := Secp.Sha256.hash "silo-group-psk-0".toUTF8
  let dhPub0 := Secp.Sha256.hash "silo-dh-pub-0".toUTF8
  let s0 := initEpochState initSecret dhPub0 groupRoot
  -- 2. Step epoch 0 -> 1
  let step1 := stepEpoch s0
    { nextDhPub := Secp.Sha256.hash "silo-dh-pub-1".toUTF8
      dhSharedSecret := Secp.Sha256.hash "silo-dh-ss-1".toUTF8
      pqKemSharedSecret := Secp.Sha256.hash "silo-mlkem-ss-1".toUTF8
      memberWitnessPoly := memberPoly }
  if !verifyRatchetTransition s0 step1.transition then return false
  if step1.wipedPriorKey != zero32 then return false
  if step1.nextState.symChainKey == s0.symChainKey then return false
  if step1.msgEncKey == step1.nextState.symChainKey then return false
  -- 3. Step epoch 1 -> 2
  let step2 := stepEpoch step1.nextState
    { nextDhPub := Secp.Sha256.hash "silo-dh-pub-2".toUTF8
      dhSharedSecret := Secp.Sha256.hash "silo-dh-ss-2".toUTF8
      pqKemSharedSecret := Secp.Sha256.hash "silo-mlkem-ss-2".toUTF8
      memberWitnessPoly := memberPoly }
  if !verifyRatchetTransition step1.nextState step2.transition then return false
  -- 4. Replay rejection: re-submitting transition 0->1 against epoch 1 state MUST fail
  if verifyRatchetTransition step1.nextState step1.transition then return false
  -- 5. Rollback rejection: forged transition targeting epoch 0 from epoch 1 MUST fail
  let rollbackTr := { step2.transition with nextEpoch := 0 }
  if verifyRatchetTransition step1.nextState rollbackTr then return false
  -- 6. Fork rejection: mutated prevTranscriptHash or nextTranscriptHash MUST fail
  let forkPrevTr := { step2.transition with prevTranscriptHash := flipFirstByte step2.transition.prevTranscriptHash }
  if verifyRatchetTransition step1.nextState forkPrevTr then return false
  let forkNextTr := { step2.transition with nextTranscriptHash := flipFirstByte step2.transition.nextTranscriptHash }
  if verifyRatchetTransition step1.nextState forkNextTr then return false
  -- 7. Rogue group root rejection MUST fail
  let badGroupState := { step1.nextState with groupRoot := flipFirstByte groupRoot }
  if verifyRatchetTransition badGroupState step2.transition then return false
  -- 8. PQ KEM epoch regression MUST fail
  let regressedPqTr := { step2.transition with nextPqKemEpoch := 0 }
  if verifyRatchetTransition step1.nextState regressedPqTr then return false
  -- 9. Tampered WHIR proof MUST fail
  let badProof := { step2.transition.zkpProof with initialOodEval := Fp2.add step2.transition.zkpProof.initialOodEval Fp2.one }
  if verifyRatchetTransition step1.nextState { step2.transition with zkpProof := badProof } then return false
  return true

end TripleRatchetZkp

end SiloNet
