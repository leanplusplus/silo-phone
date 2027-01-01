import Secp.Sha256
import SiloNet.Goldilocks

/-! # SiloNet.WhirZkp — Core 0 Hash-Only Post-Quantum ZKP Verifier (WHIR + Sumcheck)

Hash-only post-quantum zero-knowledge verifier and off-box prover over the
Goldilocks quadratic extension field `Fp2` (128-bit field soundness) and
FIPS 180-4 SHA-256 (`Secp.Sha256`).

Zero elliptic curves, zero lattices, zero trusted setup, zero `BaseIO`,
zero MMIO, zero `unsafe`, zero `partial`, zero `extern`, zero `sorry`. -/

namespace SiloNet

namespace WhirZkp

open SiloNet.Goldilocks

/-! ## 1. Domain-Separated SHA-256 Fiat-Shamir Transcript -/

/-- Domain-separated Fiat-Shamir sponge built strictly on SHA-256. -/
structure Transcript where
  state : ByteArray
  counter : UInt64

namespace Transcript

private def pushU32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

private def pushU64BE (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32BE (pushU32BE b (v >>> 32).toUInt32) v.toUInt32

private def readU64LE (b : ByteArray) (off : Nat) : UInt64 :=
  let g (i : Nat) : UInt64 :=
    if h : off + i < b.size then (b[off + i]'h).toUInt64 else 0
  g 0 ||| (g 1 <<< 8) ||| (g 2 <<< 16) ||| (g 3 <<< 24) |||
  (g 4 <<< 32) ||| (g 5 <<< 40) ||| (g 6 <<< 48) ||| (g 7 <<< 56)

def init (domainSep : ByteArray) : Transcript :=
  let seed := "SILO-WHIR-FS-V1".toUTF8 ++ pushU32BE ByteArray.empty domainSep.size.toUInt32 ++ domainSep
  ⟨Secp.Sha256.hash seed, 0⟩

def absorbBytes (t : Transcript) (tag : ByteArray) (data : ByteArray) : Transcript :=
  let msg :=
    t.state ++
    pushU32BE ByteArray.empty tag.size.toUInt32 ++ tag ++
    pushU32BE ByteArray.empty data.size.toUInt32 ++ data
  ⟨Secp.Sha256.hash msg, 0⟩

def absorbFp2 (t : Transcript) (x : Fp2) : Transcript :=
  t.absorbBytes "FP2".toUTF8 x.toBytes

def absorbFp2Array (t : Transcript) (xs : Array Fp2) : Transcript := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (xs.size * 16)
  for x in xs do
    buf := buf ++ x.toBytes
  return t.absorbBytes "FP2A".toUTF8 buf

def squeezeFp2 (t : Transcript) : Fp2 × Transcript :=
  let msg := t.state ++ "SQZ-FP2".toUTF8 ++ pushU64BE ByteArray.empty t.counter
  let digest := Secp.Sha256.hash msg
  (Fp2.fromBytesLE digest 0, ⟨digest, t.counter + 1⟩)

def squeezeIndex (t : Transcript) (bound : Nat) : Nat × Transcript :=
  let msg := t.state ++ "SQZ-IDX".toUTF8 ++ pushU64BE ByteArray.empty t.counter
  let digest := Secp.Sha256.hash msg
  let raw := (readU64LE digest 0).toNat
  let idx := if bound == 0 then 0 else raw % bound
  (idx, ⟨digest, t.counter + 1⟩)

end Transcript

/-! ## 2. Domain-Separated Binary SHA-256 Merkle Tree -/

/-- Strict leaf hash domain prefix (`0x00`) to prevent second-preimage attacks. -/
def merkleLeafTag : UInt8 := 0x00

/-- Strict internal node hash domain prefix (`0x01`) to prevent second-preimage attacks. -/
def merkleNodeTag : UInt8 := 0x01

/-- Domain-tagged preimage for a Merkle leaf. -/
def merkleLeafInput (payload : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (1 + payload.size)
  out := out.push merkleLeafTag
  for i in [:payload.size] do
    out := out.push (if h : i < payload.size then payload[i]'h else 0)
  return out

/-- Domain-tagged preimage for a Merkle internal node. -/
def merkleNodeInput (left right : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (1 + left.size + right.size)
  out := out.push merkleNodeTag
  for i in [:left.size] do
    out := out.push (if h : i < left.size then left[i]'h else 0)
  for i in [:right.size] do
    out := out.push (if h : i < right.size then right[i]'h else 0)
  return out

/-- Hash a Merkle leaf payload with prefix `0x00`. -/
def merkleHashLeaf (payload : ByteArray) : ByteArray :=
  Secp.Sha256.hash (merkleLeafInput payload)

/-- Hash two child digests with prefix `0x01`. -/
def merkleHashNode (left right : ByteArray) : ByteArray :=
  Secp.Sha256.hash (merkleNodeInput left right)

/-- Encode a paired codeword leaf `(cw[i], cw[i + half])` as 32 bytes. -/
def pairLeafBytes (v0 v1 : Fp2) : ByteArray :=
  v0.toBytes ++ v1.toBytes

/-- Complete binary Merkle tree stored level-by-level (`levels[0]` = leaf hashes). -/
structure MerkleTree where
  levels : Array (Array ByteArray)

def MerkleTree.root (tree : MerkleTree) : ByteArray :=
  if h : 0 < tree.levels.size then
    let top := tree.levels[tree.levels.size - 1]'(by omega)
    if h0 : 0 < top.size then top[0]'h0 else ByteArray.empty
  else ByteArray.empty

/-- Build a binary SHA-256 Merkle tree over `leaves` (power-of-two leaf count). -/
def merkleCommit (leaves : Array ByteArray) : MerkleTree := Id.run do
  if leaves.isEmpty then
    return ⟨#[]⟩
  let mut cur := leaves.map merkleHashLeaf
  let mut levels : Array (Array ByteArray) := #[cur]
  while cur.size > 1 do
    let pairs := cur.size / 2
    let mut next := Array.mkEmpty pairs
    for i in [:pairs] do
      let l := cur.getD (2 * i) ByteArray.empty
      let r := cur.getD (2 * i + 1) l
      next := next.push (merkleHashNode l r)
    levels := levels.push next
    cur := next
  return ⟨levels⟩

/-- Generate the bottom-up sibling authentication path for leaf `idx`. -/
def merkleOpen (tree : MerkleTree) (idx : Nat) : Array ByteArray := Id.run do
  if tree.levels.size <= 1 then
    return #[]
  let depth := tree.levels.size - 1
  let mut path := Array.mkEmpty depth
  let mut curIdx := idx
  for lvl in [:depth] do
    let row := tree.levels.getD lvl #[]
    let sibIdx := if curIdx % 2 == 0 then curIdx + 1 else curIdx - 1
    path := path.push (row.getD sibIdx ByteArray.empty)
    curIdx := curIdx / 2
  return path

/-- Verify a SHA-256 Merkle authentication path with strict `0x00`/`0x01` domain tags. -/
def merkleVerify (root : ByteArray) (idx : Nat) (leafPayload : ByteArray)
    (path : Array ByteArray) : Bool := Id.run do
  if root.size != 32 then
    return false
  if (idx >>> path.size) != 0 then
    return false
  let mut cur := merkleHashLeaf leafPayload
  let mut curIdx := idx
  for sib in path do
    if sib.size != 32 then
      return false
    if curIdx % 2 == 0 then
      cur := merkleHashNode cur sib
    else
      cur := merkleHashNode sib cur
    curIdx := curIdx / 2
  return cur == root

/-! ## 3. Polynomial Evaluation & Sumcheck Primitives -/

/-- Univariate polynomial evaluation `∑ coeffs[i] * x^i` via Horner's method. -/
def evalUnivariate (coeffs : Array Fp2) (x : Fp2) : Fp2 := Id.run do
  let mut acc := Fp2.zero
  let n := coeffs.size
  for k in [:n] do
    let i := n - 1 - k
    acc := Fp2.add (Fp2.mul acc x) (coeffs.getD i Fp2.zero)
  return acc

/-- Fold the LSB variable `X_0 = r` of a hypercube evaluation table:
    `out[j] = (1 - r) * f[2j] + r * f[2j + 1]`. -/
def foldTable (evals : Array Fp2) (r : Fp2) : Array Fp2 := Id.run do
  let half := evals.size / 2
  let oneMinusR := Fp2.sub Fp2.one r
  let mut out := Array.mkEmpty half
  for j in [:half] do
    let e0 := evals.getD (2 * j) Fp2.zero
    let e1 := evals.getD (2 * j + 1) Fp2.zero
    out := out.push (Fp2.add (Fp2.mul oneMinusR e0) (Fp2.mul r e1))
  return out

/-- Multilinear evaluation `f(point)` where `evals` stores hypercube values on `{0,1}^m`. -/
def evalMultilinear (evals : Array Fp2) (point : Array Fp2) : Fp2 := Id.run do
  let mut cur := evals
  for r in point do
    cur := foldTable cur r
  return cur.getD 0 Fp2.zero

/-- Degree-2/3 univariate sumcheck round polynomial `c0 + c1*X + c2*X^2 + c3*X^3`. -/
structure SumcheckRound where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2
  c3 : Fp2 := Fp2.zero
  deriving DecidableEq

namespace SumcheckRound

def eval (r : SumcheckRound) (x : Fp2) : Fp2 :=
  Fp2.add r.c0 (Fp2.mul x (Fp2.add r.c1 (Fp2.mul x (Fp2.add r.c2 (Fp2.mul x r.c3)))))

def absorb (r : SumcheckRound) (t : Transcript) : Transcript :=
  let buf := r.c0.toBytes ++ r.c1.toBytes ++ r.c2.toBytes ++ r.c3.toBytes
  t.absorbBytes "SC-RND".toUTF8 buf

end SumcheckRound

/-- Core Sumcheck round verifier: checks `p(0) + p(1) == claimedSum`. -/
def verifySumcheckRound (round : SumcheckRound) (claimedSum : Fp2) : Bool :=
  Fp2.add (round.eval Fp2.zero) (round.eval Fp2.one) == claimedSum

/-- Prover computes the degree-2 Sumcheck round polynomial for `∑ f(X, b') * w(X, b')`. -/
def proveSumcheckRound (f w : Array Fp2) : SumcheckRound := Id.run do
  let half := f.size / 2
  let mut c0 := Fp2.zero
  let mut c1 := Fp2.zero
  let mut c2 := Fp2.zero
  for j in [:half] do
    let f0 := f.getD (2 * j) Fp2.zero
    let f1 := f.getD (2 * j + 1) Fp2.zero
    let w0 := w.getD (2 * j) Fp2.zero
    let w1 := w.getD (2 * j + 1) Fp2.zero
    let df := Fp2.sub f1 f0
    let dw := Fp2.sub w1 w0
    c0 := Fp2.add c0 (Fp2.mul f0 w0)
    c1 := Fp2.add c1 (Fp2.add (Fp2.mul f0 dw) (Fp2.mul df w0))
    c2 := Fp2.add c2 (Fp2.mul df dw)
  return ⟨c0, c1, c2, Fp2.zero⟩

/-! ## 4. WHIR Protocol Structures & Tiny Core-0 Verifier -/

/-- WHIR public protocol parameters. -/
structure WhirParams where
  numVars : Nat
  numRounds : Nat
  logBlowup : Nat
  numQueries : Nat
  foldingFactor : Nat := 2
  deriving DecidableEq

/-- WHIR public statement bound into the Fiat-Shamir transcript. -/
structure WhirStatement where
  domainContext : ByteArray
  commitmentRoot : ByteArray
  evalPoint : Array Fp2
  claimedVal : Fp2

/-- Single STIR/WHIR folding-pair opening from a round's Merkle tree. -/
structure WhirQueryOpening where
  v0 : Fp2
  v1 : Fp2
  merklePath : Array ByteArray

/-- Per-round WHIR proof transcript (Sumcheck poly + next commitment/OOD + Merkle openings). -/
structure WhirRoundProof where
  sumcheck : SumcheckRound
  nextRoot : ByteArray
  nextOodEval : Fp2
  openings : Array WhirQueryOpening

/-- Complete WHIR proof verified by Core 0. -/
structure WhirProof where
  initialRoot : ByteArray
  claimedVal : Fp2
  initialOodEval : Fp2
  rounds : Array WhirRoundProof
  finalPoly : Array Fp2

/-- Compute a single WHIR binary folding evaluation at `x` with challenge `r`:
    `even = (v0 + v1)/2`, `odd = (v0 - v1)/(2x)`, `folded = (1 - r) * even + r * odd`. -/
def foldPairEval (v0 v1 : Fp2) (x : Fp) (r : Fp2) : Fp2 :=
  let even := Fp2.mul (Fp2.add v0 v1) Fp2.invTwo
  let odd := Fp2.scaleFp (Fp.inv x) (Fp2.mul (Fp2.sub v0 v1) Fp2.invTwo)
  Fp2.add (Fp2.mul (Fp2.sub Fp2.one r) even) (Fp2.mul r odd)

/-- Core 0 WHIR verification body (called after upfront structural checks). -/
def whirVerifyBody (params : WhirParams) (stmt : WhirStatement) (proof : WhirProof) : Bool := Id.run do
  let mut tr := Transcript.init stmt.domainContext
  tr := tr.absorbBytes "ROOT0".toUTF8 stmt.commitmentRoot
  tr := tr.absorbFp2Array stmt.evalPoint
  tr := tr.absorbFp2 stmt.claimedVal
  let (zOod0, tr1) := tr.squeezeFp2
  tr := tr1.absorbFp2 proof.initialOodEval
  let (alpha, tr2) := tr.squeezeFp2
  tr := tr2
  let mut runningSum := Fp2.add stmt.claimedVal (Fp2.mul alpha proof.initialOodEval)
  let mut powerConstraints : Array (Nat × Fp2 × Fp2) := #[(0, alpha, zOod0)]
  let mut challenges : Array Fp2 := Array.mkEmpty params.numRounds
  let mut curRoot := stmt.commitmentRoot
  for t in [:params.numRounds] do
    let rp := proof.rounds.getD t ⟨⟨Fp2.zero, Fp2.zero, Fp2.zero, Fp2.zero⟩, ByteArray.empty, Fp2.zero, #[]⟩
    if !verifySumcheckRound rp.sumcheck runningSum then
      return false
    tr := rp.sumcheck.absorb tr
    let (rT, trR) := tr.squeezeFp2
    tr := trR
    challenges := challenges.push rT
    runningSum := rp.sumcheck.eval rT
    let domainLog := params.numVars - t + params.logBlowup
    if domainLog == 0 then
      return false
    let treeDepth := domainLog - 1
    let halfDomain := 1 <<< treeDepth
    let omega := Fp.twoAdicRoot domainLog
    if rp.openings.size != params.numQueries then
      return false
    let isLast := t + 1 == params.numRounds
    let mut zOodNext := Fp2.zero
    if !isLast then
      if rp.nextRoot.size != 32 then
        return false
      tr := tr.absorbBytes "NEXT-ROOT".toUTF8 rp.nextRoot
      let (zNext, trZ) := tr.squeezeFp2
      zOodNext := zNext
      tr := trZ.absorbFp2 rp.nextOodEval
    else
      tr := tr.absorbFp2Array proof.finalPoly
    let mut foldedQueries : Array (Fp2 × Fp2) := Array.mkEmpty params.numQueries
    for q in [:params.numQueries] do
      let (idxQ, trQ) := tr.squeezeIndex halfDomain
      tr := trQ
      let op := rp.openings.getD q ⟨Fp2.zero, Fp2.zero, #[]⟩
      if op.merklePath.size != treeDepth then
        return false
      if !merkleVerify curRoot idxQ (pairLeafBytes op.v0 op.v1) op.merklePath then
        return false
      let x := Fp.pow omega idxQ
      let folded := foldPairEval op.v0 op.v1 x rT
      let xSq := Fp2.fromFp (Fp.mul x x)
      if isLast then
        if folded != evalUnivariate proof.finalPoly xSq then
          return false
      else
        foldedQueries := foldedQueries.push (folded, xSq)
    if !isLast then
      let (gamma, trG) := tr.squeezeFp2
      tr := trG
      runningSum := Fp2.add runningSum (Fp2.mul gamma rp.nextOodEval)
      powerConstraints := powerConstraints.push (t + 1, gamma, zOodNext)
      let mut gPow := Fp2.mul gamma gamma
      for (folded, xSq) in foldedQueries do
        runningSum := Fp2.add runningSum (Fp2.mul gPow folded)
        powerConstraints := powerConstraints.push (t + 1, gPow, xSq)
        gPow := Fp2.mul gPow gamma
      curRoot := rp.nextRoot
  -- Final Sumcheck weight evaluation check directly on `proof.finalPoly`
  let mut eqScale := Fp2.one
  for t in [:params.numRounds] do
    let zT := stmt.evalPoint.getD t Fp2.zero
    let rT := challenges.getD t Fp2.zero
    let term0 := Fp2.mul (Fp2.sub Fp2.one rT) (Fp2.sub Fp2.one zT)
    let term1 := Fp2.mul rT zT
    eqScale := Fp2.mul eqScale (Fp2.add term0 term1)
  let remZ : Array Fp2 := Id.run do
    let hi := min params.numVars stmt.evalPoint.size
    let mut out := Array.mkEmpty (hi - params.numRounds)
    for i in [params.numRounds:hi] do
      out := out.push (stmt.evalPoint.getD i Fp2.zero)
    return out
  let mut expectedSum := Fp2.mul eqScale (evalMultilinear proof.finalPoly remZ)
  for (startRound, coeff, pt) in powerConstraints do
    let mut scale := coeff
    let mut curPt := pt
    for u in [startRound:params.numRounds] do
      let rU := challenges.getD u Fp2.zero
      let factor := Fp2.add (Fp2.sub Fp2.one rU) (Fp2.mul rU curPt)
      scale := Fp2.mul scale factor
      curPt := Fp2.mul curPt curPt
    expectedSum := Fp2.add expectedSum (Fp2.mul scale (evalUnivariate proof.finalPoly curPt))
  return expectedSum == runningSum

/-- Tiny Core 0 WHIR verifier entry point with explicit boundary checks. -/
def whirVerify (params : WhirParams) (stmt : WhirStatement) (proof : WhirProof) : Bool :=
  if params.numRounds == 0 || params.numRounds > params.numVars then false
  else if params.numQueries == 0 then false
  else if params.foldingFactor != 2 then false
  else if params.numVars + params.logBlowup > 32 then false
  else if proof.rounds.size != params.numRounds then false
  else if stmt.commitmentRoot.size != 32 || proof.initialRoot != stmt.commitmentRoot then false
  else if stmt.evalPoint.size != params.numVars then false
  else if proof.claimedVal != stmt.claimedVal then false
  else if proof.finalPoly.size != (1 <<< (params.numVars - params.numRounds)) then false
  else whirVerifyBody params stmt proof

/-! ## 5. Off-Box WHIR Prover -/

/-- Build a paired-leaf Merkle tree over an RS codeword of length `D` (producing `D/2` leaves). -/
def commitCodeword (cw : Array Fp2) : MerkleTree := Id.run do
  let half := cw.size / 2
  let mut leaves := Array.mkEmpty half
  for i in [:half] do
    leaves := leaves.push (pairLeafBytes (cw.getD i Fp2.zero) (cw.getD (i + half) Fp2.zero))
  return merkleCommit leaves

/-- Compute the commitment Merkle root for a witness polynomial under `params`. -/
def commitPolynomial (params : WhirParams) (polyEvals : Array Fp2) : ByteArray :=
  let domainSize := 1 <<< (params.numVars + params.logBlowup)
  let cw := rsEncodeFp2 polyEvals domainSize
  (commitCodeword cw).root

/-- Build the `eq(z, b)` table in LSB-first indexing (`b_0` = LSB corresponds to `z[0]`). -/
private def buildEqTableLsb (z : Array Fp2) : Array Fp2 := Id.run do
  let m := z.size
  let n := 1 <<< m
  let mut out := Array.mkEmpty n
  for i in [:n] do
    let mut prod := Fp2.one
    for j in [:m] do
      let zJ := z.getD j Fp2.zero
      let factor := if ((i >>> j) &&& 1) == 0 then Fp2.sub Fp2.one zJ else zJ
      prod := Fp2.mul prod factor
    out := out.push prod
  return out

/-- Add `coeff * pt^i` into weight array `w[i]` for `0 ≤ i < w.size`. -/
private def addPowerWeight (w : Array Fp2) (coeff pt : Fp2) : Array Fp2 := Id.run do
  let mut out := Array.mkEmpty w.size
  let mut pwr := coeff
  for v in w do
    out := out.push (Fp2.add v pwr)
    pwr := Fp2.mul pwr pt
  return out

/-- Off-box WHIR prover: generates a `WhirProof` for multilinear polynomial `polyEvals`
    evaluated at `evalPoint` under `domainContext`. -/
def whirProve (params : WhirParams) (domainContext : ByteArray)
    (polyEvals : Array Fp2) (evalPoint : Array Fp2) : WhirProof := Id.run do
  let domainSize0 := 1 <<< (params.numVars + params.logBlowup)
  let mut curPoly := polyEvals
  let mut curCw := rsEncodeFp2 curPoly domainSize0
  let mut curTree := commitCodeword curCw
  let root0 := curTree.root
  let claimedVal := evalMultilinear curPoly evalPoint
  let mut tr := Transcript.init domainContext
  tr := tr.absorbBytes "ROOT0".toUTF8 root0
  tr := tr.absorbFp2Array evalPoint
  tr := tr.absorbFp2 claimedVal
  let (zOod0, tr1) := tr.squeezeFp2
  let initialOodEval := evalUnivariate curPoly zOod0
  tr := tr1.absorbFp2 initialOodEval
  let (alpha, tr2) := tr.squeezeFp2
  tr := tr2
  let mut curWeights := addPowerWeight (buildEqTableLsb evalPoint) alpha zOod0
  let mut rounds : Array WhirRoundProof := Array.mkEmpty params.numRounds
  for t in [:params.numRounds] do
    let scRound := proveSumcheckRound curPoly curWeights
    tr := scRound.absorb tr
    let (rT, trR) := tr.squeezeFp2
    tr := trR
    let nextPoly := foldTable curPoly rT
    let mut nextWeights := foldTable curWeights rT
    let domainLog := params.numVars - t + params.logBlowup
    let halfDomain := 1 <<< (domainLog - 1)
    let omega := Fp.twoAdicRoot domainLog
    let isLast := t + 1 == params.numRounds
    let mut nextCw : Array Fp2 := #[]
    let mut nextTree : MerkleTree := ⟨#[]⟩
    let mut nextRoot := ByteArray.empty
    let mut nextOodEval := Fp2.zero
    let mut zOodNext := Fp2.zero
    if !isLast then
      nextCw := rsEncodeFp2 nextPoly halfDomain
      nextTree := commitCodeword nextCw
      nextRoot := nextTree.root
      tr := tr.absorbBytes "NEXT-ROOT".toUTF8 nextRoot
      let (zNext, trZ) := tr.squeezeFp2
      zOodNext := zNext
      nextOodEval := evalUnivariate nextPoly zOodNext
      tr := trZ.absorbFp2 nextOodEval
    else
      tr := tr.absorbFp2Array nextPoly
    let mut openings : Array WhirQueryOpening := Array.mkEmpty params.numQueries
    let mut queryPoints : Array Fp2 := Array.mkEmpty params.numQueries
    for _ in [:params.numQueries] do
      let (idxQ, trQ) := tr.squeezeIndex halfDomain
      tr := trQ
      let v0 := curCw.getD idxQ Fp2.zero
      let v1 := curCw.getD (idxQ + halfDomain) Fp2.zero
      let path := merkleOpen curTree idxQ
      openings := openings.push ⟨v0, v1, path⟩
      if !isLast then
        let x := Fp.pow omega idxQ
        queryPoints := queryPoints.push (Fp2.fromFp (Fp.mul x x))
    if !isLast then
      let (gamma, trG) := tr.squeezeFp2
      tr := trG
      nextWeights := addPowerWeight nextWeights gamma zOodNext
      let mut gPow := Fp2.mul gamma gamma
      for xSq in queryPoints do
        nextWeights := addPowerWeight nextWeights gPow xSq
        gPow := Fp2.mul gPow gamma
      curCw := nextCw
      curTree := nextTree
    rounds := rounds.push ⟨scRound, nextRoot, nextOodEval, openings⟩
    curPoly := nextPoly
    curWeights := nextWeights
  return ⟨root0, claimedVal, initialOodEval, rounds, curPoly⟩

/-! ## 6. Core 0 Policy / Manifest Authorization Wrapper -/

/-- Policy & manifest authorization statement verified by Core 0 before loading an App. -/
structure PolicyStatement where
  manifestHash : ByteArray
  rootCommitment : ByteArray
  abiVersion : UInt32
  appVersion : UInt32

/-- Default Core 0 WHIR parameters for manifest/policy verification. -/
def defaultPolicyParams : WhirParams :=
  { numVars := 4, numRounds := 2, logBlowup := 2, numQueries := 4, foldingFactor := 2 }

private def pushU32BEPolicy (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

/-- Serialize `PolicyStatement` into a canonical domain-separated byte string. -/
def policyDomainContext (stmt : PolicyStatement) : ByteArray :=
  let hdr := "SILO-WHIR-MANIFEST-V1".toUTF8
  pushU32BEPolicy (pushU32BEPolicy (hdr ++ stmt.manifestHash ++ stmt.rootCommitment) stmt.abiVersion) stmt.appVersion

/-- Derive a deterministic `numVars`-dimensional `Fp2` evaluation point from `PolicyStatement`. -/
def derivePolicyEvalPoint (numVars : Nat) (stmt : PolicyStatement) : Array Fp2 := Id.run do
  let mut tr := Transcript.init ("SILO-POLICY-POINT-V1".toUTF8 ++ policyDomainContext stmt)
  let mut pts := Array.mkEmpty numVars
  for _ in [:numVars] do
    let (p, tr') := tr.squeezeFp2
    pts := pts.push p
    tr := tr'
  return pts

/-- Build the `WhirStatement` corresponding to a `PolicyStatement` and claimed evaluation. -/
def policyToWhirStatement (params : WhirParams) (stmt : PolicyStatement) (claimedVal : Fp2) : WhirStatement :=
  { domainContext := policyDomainContext stmt
    commitmentRoot := stmt.rootCommitment
    evalPoint := derivePolicyEvalPoint params.numVars stmt
    claimedVal := claimedVal }

/-- Off-box prover helper for a `PolicyStatement` given the authorized witness polynomial. -/
def proveManifestProof (stmt : PolicyStatement) (witnessPoly : Array Fp2)
    (params : WhirParams := defaultPolicyParams) : WhirProof :=
  let domainCtx := policyDomainContext stmt
  let evalPt := derivePolicyEvalPoint params.numVars stmt
  whirProve params domainCtx witnessPoly evalPt

/-- Single-call Core 0 manifest/policy WHIR proof verifier. -/
def verifyManifestProof (stmt : PolicyStatement) (proof : WhirProof)
    (params : WhirParams := defaultPolicyParams) : Bool :=
  if stmt.manifestHash.size != 32 || stmt.rootCommitment.size != 32 then false
  else
    let wStmt := policyToWhirStatement params stmt proof.claimedVal
    whirVerify params wStmt proof

/-! ## 7. End-to-End Self-Test & Negative Tamper Suite -/

private def flipFirstByte (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then
    b.set 0 ((b[0]'h) ^^^ 0x01) h
  else b

/-- End-to-end WHIR prover -> Core 0 verifier test + 6 negative tamper tests. -/
def selfTest : Bool := Id.run do
  let params := defaultPolicyParams
  -- Build a 16-element (2^4) witness polynomial over Fp2
  let mut witness : Array Fp2 := Array.mkEmpty 16
  for i in [:16] do
    witness := witness.push ⟨Fp.ofNat (i * 37 + 11), Fp.ofNat (i * 53 + 29)⟩
  let root := commitPolynomial params witness
  let manifestHash := Secp.Sha256.hash "silo.net.dns:v1.0.0:abi2".toUTF8
  let stmt : PolicyStatement :=
    { manifestHash := manifestHash
      rootCommitment := root
      abiVersion := 2
      appVersion := 0x00010000 }
  let proof := proveManifestProof stmt witness params
  -- 1. Valid proof MUST pass
  if !verifyManifestProof stmt proof params then return false
  -- 2. Flipped manifest byte MUST reject
  let badManifestStmt := { stmt with manifestHash := flipFirstByte stmt.manifestHash }
  if verifyManifestProof badManifestStmt proof params then return false
  -- 3. Tampered sumcheck coefficient MUST reject
  let badRoundsSc :=
    if h : 0 < proof.rounds.size then
      let r0 := proof.rounds[0]'h
      let r0Bad := { r0 with sumcheck := { r0.sumcheck with c1 := Fp2.add r0.sumcheck.c1 Fp2.one } }
      proof.rounds.set 0 r0Bad h
    else proof.rounds
  if verifyManifestProof stmt { proof with rounds := badRoundsSc } params then return false
  -- 4. Tampered Merkle sibling MUST reject
  let badRoundsMerkle :=
    if h : 0 < proof.rounds.size then
      let r0 := proof.rounds[0]'h
      let opsBad :=
        if ho : 0 < r0.openings.size then
          let op0 := r0.openings[0]'ho
          let pathBad :=
            if hp : 0 < op0.merklePath.size then
              op0.merklePath.set 0 (flipFirstByte (op0.merklePath[0]'hp)) hp
            else op0.merklePath
          r0.openings.set 0 { op0 with merklePath := pathBad } ho
        else r0.openings
      proof.rounds.set 0 { r0 with openings := opsBad } h
    else proof.rounds
  if verifyManifestProof stmt { proof with rounds := badRoundsMerkle } params then return false
  -- 5. Wrong root commitment MUST reject
  let badRootStmt := { stmt with rootCommitment := flipFirstByte stmt.rootCommitment }
  if verifyManifestProof badRootStmt proof params then return false
  -- 6. Tampered finalPoly MUST reject
  let badFinalPoly :=
    if h : 0 < proof.finalPoly.size then
      proof.finalPoly.set 0 (Fp2.add (proof.finalPoly[0]'h) Fp2.one) h
    else proof.finalPoly
  if verifyManifestProof stmt { proof with finalPoly := badFinalPoly } params then return false
  -- 7. Tampered abiVersion MUST reject
  let badAbiStmt := { stmt with abiVersion := stmt.abiVersion + 1 }
  if verifyManifestProof badAbiStmt proof params then return false
  return true

end WhirZkp

end SiloNet
