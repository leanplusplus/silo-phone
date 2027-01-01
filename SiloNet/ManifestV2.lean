import SiloNet.Packet
import Secp.Sha256
import SiloNet.WhirZkp

/-! # SiloNet.ManifestV2 — Versioned `SILO_MANIFEST` v2 Codec, Capabilities & Crash Rollback

Pure, hardware-agnostic Lean 4 specification for versioned Silo Network App manifests
shared between Core 0 (ARM64 EL2 / x86_64 Ring-0) and isolated Apps (Cores 1–3).

Strict TCB boundary:
- ZERO `BaseIO`, ZERO MMIO, ZERO `unsafe`, ZERO `partial`, ZERO `extern`.
- Binary wire layout (`headerBytes = 90` + TLV records):
  - `[0..7]`   `magic = "SLMN0002"`
  - `[8..11]`  `formatVersion = 2` (`UInt32` BE)
  - `[12..13]` `appVerMajor` (`UInt16` BE)
  - `[14..15]` `appVerMinor` (`UInt16` BE)
  - `[16..17]` `appVerPatch` (`UInt16` BE)
  - `[18..19]` `maxCrashesBeforeRevert` (`UInt16` BE)
  - `[20..23]` `maxCrashWindowSec` (`UInt32` BE)
  - `[24..31]` `gitSha8` (`UInt64` BE)
  - `[32..35]` `minCoreAbi` (`UInt32` BE)
  - `[36..39]` `maxCoreAbi` (`UInt32` BE)
  - `[40..47]` `capMask64` (`UInt64` BE)
  - `[48..51]` `zkpProofOff` (`UInt32` BE — offset of Core 0 WHIR PQ ZKP proof)
  - `[52..55]` `zkpProofLen` (`UInt32` BE — byte length of Core 0 WHIR PQ ZKP proof)
  - `[56..87]` `imageSha256` (32 B raw SHA-256 digest of app image)
  - `[88..89]` `tlvCount` (`UInt16` BE)
  - `[90..]`   TLV records `[type : UInt16 BE][len : UInt16 BE][value : len B]`
               (`0x0001` = UTF-8 `appId`, e.g. `"silo.net.dns"`, `"silo.net.uptime"`). -/

namespace SiloNet

namespace ManifestV2

/-! ## 1. Wire Constants & Network App Capability Bits -/

/-- ASCII `"SLMN0002"` magic bytes. -/
def magicBytes : List UInt8 :=
  [0x53, 0x4C, 0x4D, 0x4E, 0x30, 0x30, 0x30, 0x32]

def formatVersion : UInt32 := 2
def coreAbiV1     : UInt32 := 1
def coreAbiV2     : UInt32 := 2
def headerBytes   : Nat    := 90
def sha256Bytes   : Nat    := 32
def tlvTypeAppId  : UInt16 := 0x0001

/-- Capability bits (bits 32..37, strictly disjoint from CapBroker v1 bits 0..29 & 48). -/
def CAP_NET_DNS_BIND         : UInt64 := (1 : UInt64) <<< 32
def CAP_NET_TELEMETRY_READ   : UInt64 := (1 : UInt64) <<< 33
def CAP_NET_WAN_PROBE_TAG    : UInt64 := (1 : UInt64) <<< 34
def CAP_NET_FAILOVER_HINT    : UInt64 := (1 : UInt64) <<< 35
def CAP_NET_HTTP_INGEST      : UInt64 := (1 : UInt64) <<< 36
def CAP_CRYPTO_WHIR_VERIFIED : UInt64 := (1 : UInt64) <<< 37

/-- Default 32-byte zero SHA-256 placeholder. -/
def zeroSha256 : ByteArray :=
  ByteArray.mk (Array.replicate sha256Bytes 0)

/-! ## 2. Manifest Structure & Policy Predicates -/

structure ManifestV2 where
  appId                  : String    := ""
  appVerMajor            : UInt16    := 1
  appVerMinor            : UInt16    := 0
  appVerPatch            : UInt16    := 0
  gitSha8                : UInt64    := 0
  minCoreAbi             : UInt32    := coreAbiV2
  maxCoreAbi             : UInt32    := coreAbiV2
  capMask64              : UInt64    := 0
  imageSha256            : ByteArray := zeroSha256
  zkpProofOff            : UInt32    := 0
  zkpProofLen            : UInt32    := 0
  maxCrashWindowSec      : UInt32    := 60
  maxCrashesBeforeRevert : UInt16    := 3
  deriving Inhabited

instance : BEq ManifestV2 where
  beq a b :=
    a.appId == b.appId &&
    a.appVerMajor == b.appVerMajor &&
    a.appVerMinor == b.appVerMinor &&
    a.appVerPatch == b.appVerPatch &&
    a.gitSha8 == b.gitSha8 &&
    a.minCoreAbi == b.minCoreAbi &&
    a.maxCoreAbi == b.maxCoreAbi &&
    a.capMask64 == b.capMask64 &&
    Packet.bytesEq a.imageSha256 b.imageSha256 &&
    a.zkpProofOff == b.zkpProofOff &&
    a.zkpProofLen == b.zkpProofLen &&
    a.maxCrashWindowSec == b.maxCrashWindowSec &&
    a.maxCrashesBeforeRevert == b.maxCrashesBeforeRevert

/-- Core 0 ABI compatibility check: `minCoreAbi ≤ coreAbi ≤ maxCoreAbi`. -/
@[inline] def checkAbiCompat (coreAbi : UInt32) (m : ManifestV2) : Bool :=
  m.minCoreAbi <= coreAbi && coreAbi <= m.maxCoreAbi

/-- Effective capabilities granted to an app: intersection of manifest request & Core 0 policy. -/
@[inline] def grantCaps (manifestCaps policyCaps : UInt64) : UInt64 :=
  manifestCaps &&& policyCaps

/-- Bitmask subset predicate: every bit set in `sub` is set in `sup`. -/
@[inline] def capSubset (sub sup : UInt64) : Bool :=
  (sub &&& sup) == sub

/-- Checks whether a manifest requests a specific capability bit. -/
@[inline] def hasCap (mask capBit : UInt64) : Bool :=
  (mask &&& capBit) == capBit

/-! ## 3. Pure Big-Endian List Codec (Proof-Friendly, Zero `partial`) -/

def putU16Be (v : UInt16) : List UInt8 :=
  [(v >>> 8).toUInt8, v.toUInt8]

def putU32Be (v : UInt32) : List UInt8 :=
  [(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]

def putU64Be (v : UInt64) : List UInt8 :=
  putU32Be (v >>> 32).toUInt32 ++ putU32Be v.toUInt32

def rdU16Be : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: rest =>
    some ((b0.toUInt16 <<< 8) ||| b1.toUInt16, rest)
  | _ => none

def rdU32Be : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some ((b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32, rest)
  | _ => none

def rdU64Be (bs : List UInt8) : Option (UInt64 × List UInt8) := do
  let (hi, r1) ← rdU32Be bs
  let (lo, r2) ← rdU32Be r1
  some ((hi.toUInt64 <<< 32) ||| lo.toUInt64, r2)

def takeExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | n + 1, b :: bs => do
    let (hd, tl) ← takeExact n bs
    some (b :: hd, tl)

private def listTake : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: listTake n xs

private def listZeros : Nat → List UInt8
  | 0 => []
  | n + 1 => 0 :: listZeros n

theorem listTake_eq_take (n : Nat) (xs : List UInt8) : listTake n xs = xs.take n := by
  induction n generalizing xs with
  | zero => simp [listTake]
  | succ k ih =>
    cases xs with
    | nil => simp [listTake]
    | cons y ys => simp [listTake, ih]

def padOrTrim32 (b : ByteArray) : List UInt8 :=
  let xs := b.data.toList
  if xs.length == sha256Bytes then xs
  else if xs.length > sha256Bytes then listTake sha256Bytes xs
  else xs ++ listZeros (sha256Bytes - xs.length)

/-- Encodes a `ManifestV2` into canonical big-endian wire bytes (`SLMN0002` + TLV). -/
def encodeBytes (m : ManifestV2) : List UInt8 :=
  let idBytes := m.appId.toUTF8.data.toList
  let idLen : UInt16 := idBytes.length.toUInt16
  let idTrunc := listTake idLen.toNat idBytes
  magicBytes ++
  putU32Be formatVersion ++
  putU16Be m.appVerMajor ++
  putU16Be m.appVerMinor ++
  putU16Be m.appVerPatch ++
  putU16Be m.maxCrashesBeforeRevert ++
  putU32Be m.maxCrashWindowSec ++
  putU64Be m.gitSha8 ++
  putU32Be m.minCoreAbi ++
  putU32Be m.maxCoreAbi ++
  putU64Be m.capMask64 ++
  putU32Be m.zkpProofOff ++
  putU32Be m.zkpProofLen ++
  padOrTrim32 m.imageSha256 ++
  putU16Be 1 ++
  putU16Be tlvTypeAppId ++
  putU16Be idLen ++
  idTrunc

def encode (m : ManifestV2) : ByteArray :=
  ByteArray.mk (encodeBytes m).toArray

/-- Parses `n` TLV entries, extracting `tlvTypeAppId` (`0x0001`) and safely skipping unknown TLVs. -/
def parseTlvs : Nat → List UInt8 → Option String → Option (Option String × List UInt8)
  | 0, bs, appId => some (appId, bs)
  | n + 1, bs, appId => do
    let (ty, r1) ← rdU16Be bs
    let (len, r2) ← rdU16Be r1
    let (val, r3) ← takeExact len.toNat r2
    if ty == tlvTypeAppId then
      match String.fromUTF8? (ByteArray.mk val.toArray) with
      | some s => parseTlvs n r3 (some s)
      | none => none
    else
      parseTlvs n r3 appId

/-- Decodes a `ManifestV2` from canonical big-endian wire bytes (`SLMN0002` + TLV). -/
def decodeBytes (bs : List UInt8) : Option ManifestV2 := do
  let (magic, r0) ← takeExact 8 bs
  if magic != magicBytes then none
  let (ver, r1) ← rdU32Be r0
  if ver != formatVersion then none
  let (verMaj, r2) ← rdU16Be r1
  let (verMin, r3) ← rdU16Be r2
  let (verPat, r4) ← rdU16Be r3
  let (maxCrashes, r5) ← rdU16Be r4
  let (winSec, r6) ← rdU32Be r5
  let (gitSha, r7) ← rdU64Be r6
  let (minAbi, r8) ← rdU32Be r7
  let (maxAbi, r9) ← rdU32Be r8
  let (caps, r10) ← rdU64Be r9
  let (zkpOff, r11) ← rdU32Be r10
  let (zkpLen, r12) ← rdU32Be r11
  let (shaBytes, r13) ← takeExact sha256Bytes r12
  let (tlvCnt, r14) ← rdU16Be r13
  let (appId?, _) ← parseTlvs tlvCnt.toNat r14 none
  let appId ← appId?
  some {
    appId := appId
    appVerMajor := verMaj
    appVerMinor := verMin
    appVerPatch := verPat
    gitSha8 := gitSha
    minCoreAbi := minAbi
    maxCoreAbi := maxAbi
    capMask64 := caps
    imageSha256 := ByteArray.mk shaBytes.toArray
    zkpProofOff := zkpOff
    zkpProofLen := zkpLen
    maxCrashWindowSec := winSec
    maxCrashesBeforeRevert := maxCrashes
  }

def decode (b : ByteArray) : Option ManifestV2 :=
  decodeBytes b.data.toList

/-! ## 4. Crash-Window Auto-Revert State Machine -/

inductive AppRollbackMode where
  | bundled
  | hotSwapped
  | revertedFailOpen
  deriving Repr, BEq, DecidableEq

structure AppRollbackState where
  mode                   : AppRollbackMode := .bundled
  windowStartSec         : UInt64          := 0
  crashesInWindow        : UInt32          := 0
  totalCrashes           : UInt64          := 0
  maxCrashWindowSec      : UInt32          := 60
  maxCrashesBeforeRevert : UInt16          := 3
  hasBundledFallback     : Bool            := true
  deriving Repr, BEq, DecidableEq

/-- Creates an initial rollback state from a verified manifest. -/
def initRollbackState (m : ManifestV2) (mode : AppRollbackMode := .bundled)
    (hasBundledFallback : Bool := true) : AppRollbackState :=
  { mode := mode
    windowStartSec := 0
    crashesInWindow := 0
    totalCrashes := 0
    maxCrashWindowSec := if m.maxCrashWindowSec == 0 then 60 else m.maxCrashWindowSec
    maxCrashesBeforeRevert := if m.maxCrashesBeforeRevert == 0 then 3 else m.maxCrashesBeforeRevert
    hasBundledFallback := hasBundledFallback }

/-- Transitions an app into `.hotSwapped` with a clean crash window. -/
def beginHotSwap (st : AppRollbackState) (nowSec : UInt64) : AppRollbackState :=
  { st with
    mode := .hotSwapped
    windowStartSec := nowSec
    crashesInWindow := 0 }

/-- Safe target mode when an app exceeds `maxCrashesBeforeRevert` within `maxCrashWindowSec`. -/
@[inline] def revertTarget (st : AppRollbackState) : AppRollbackMode :=
  match st.mode with
  | .hotSwapped => if st.hasBundledFallback then .bundled else .revertedFailOpen
  | .bundled => .revertedFailOpen
  | .revertedFailOpen => .revertedFailOpen

/-- Predicate: `mode` is a safe fallback state (never an untrusted hot-swapped image). -/
@[inline] def isSafeFallback (mode : AppRollbackMode) : Bool :=
  match mode with
  | .bundled => true
  | .revertedFailOpen => true
  | .hotSwapped => false

/-- Records a guest crash at monotonic timestamp `nowSec` (seconds).
    If crashes within `maxCrashWindowSec` reach `maxCrashesBeforeRevert`,
    automatically reverts `.hotSwapped -> .bundled` (or `.revertedFailOpen`) and
    `.bundled -> .revertedFailOpen` (Core 0 fail-open stub). -/
def recordCrash (st : AppRollbackState) (nowSec : UInt64) : AppRollbackState :=
  match st.mode with
  | .revertedFailOpen =>
    { st with totalCrashes := st.totalCrashes + 1 }
  | _ =>
    let inWindow :=
      st.crashesInWindow > 0 &&
      nowSec >= st.windowStartSec &&
      (nowSec - st.windowStartSec) < st.maxCrashWindowSec.toUInt64
    let winStart := if inWindow then st.windowStartSec else nowSec
    let newCount : UInt32 := if inWindow then st.crashesInWindow + 1 else 1
    let threshold : UInt32 := st.maxCrashesBeforeRevert.toUInt32
    if threshold > 0 && newCount >= threshold then
      { st with
        mode := revertTarget st
        windowStartSec := nowSec
        crashesInWindow := 0
        totalCrashes := st.totalCrashes + 1 }
    else
      { st with
        windowStartSec := winStart
        crashesInWindow := newCount
        totalCrashes := st.totalCrashes + 1 }

/-- Returns `true` when Core 0 should route traffic to its fail-open stub rather than the app. -/
@[inline] def shouldFailOpen (st : AppRollbackState) : Bool :=
  st.mode == .revertedFailOpen

/-! ## 4b. Core 0 WHIR PQ ZKP Manifest Admission Bridge (`WhirZkp -> ManifestV2`) -/

/-- Canonical 32-byte SHA-256 digest of the encoded `SLMN0002` manifest. -/
def manifestDigest (m : ManifestV2) : ByteArray :=
  Secp.Sha256.hash (encode m)

/-- Deterministic 32-bit packed semantic version `(major[7:0], minor[7:0], patch[15:0])`. -/
@[inline] def packedAppVersion (m : ManifestV2) : UInt32 :=
  ((m.appVerMajor.toUInt32 &&& 0xFF) <<< 24) |||
  ((m.appVerMinor.toUInt32 &&& 0xFF) <<< 16) |||
  (m.appVerPatch.toUInt32 &&& 0xFFFF)

/-- Binds a `ManifestV2`, Core 0 ABI version, and WHIR witness commitment into a `PolicyStatement`. -/
def toPolicyStatement (m : ManifestV2) (coreAbi : UInt32) (rootCommitment : ByteArray)
    : WhirZkp.PolicyStatement :=
  { manifestHash := manifestDigest m
    rootCommitment := rootCommitment
    abiVersion := coreAbi
    appVersion := packedAppVersion m }

/-- Core 0 admission gate for loading or hot-swapping an isolated App:
    1. Enforces `checkAbiCompat coreAbi m` and 32-byte `imageSha256`.
    2. Computes effective capability mask `grantCaps m.capMask64 policyCaps`.
    3. If `CAP_CRYPTO_WHIR_VERIFIED` is requested OR `zkpProofLen > 0`, requires a valid
       Core 0 WHIR PQ ZKP proof bound to `(manifestDigest m, coreAbi, packedAppVersion m, rootCommitment)`.
    4. Otherwise strips `CAP_CRYPTO_WHIR_VERIFIED` so unverified apps can never obtain that bit. -/
def verifyAppAdmission (m : ManifestV2) (coreAbi : UInt32) (policyCaps : UInt64)
    (rootCommitment : ByteArray) (proof? : Option WhirZkp.WhirProof)
    (params : WhirZkp.WhirParams := WhirZkp.defaultPolicyParams) : Option UInt64 :=
  if !checkAbiCompat coreAbi m then none
  else if m.imageSha256.size != sha256Bytes then none
  else
    let granted := grantCaps m.capMask64 policyCaps
    let needsZkp := hasCap m.capMask64 CAP_CRYPTO_WHIR_VERIFIED || m.zkpProofLen > 0
    if needsZkp then
      if m.zkpProofLen == 0 then none
      else
        match proof? with
        | none => none
        | some proof =>
          let stmt := toPolicyStatement m coreAbi rootCommitment
          if WhirZkp.verifyManifestProof stmt proof params then some granted
          else none
    else
      some (granted &&& (~~~ CAP_CRYPTO_WHIR_VERIFIED))

/-! ## 5. Pure Deterministic Self-Test -/

def selfTest : Bool := Id.run do
  let mut sha := ByteArray.emptyWithCapacity 32
  for i in [:32] do sha := sha.push (0xA0 + i.toUInt8)
  let m : ManifestV2 := {
    appId := "silo.net.dns"
    appVerMajor := 1
    appVerMinor := 2
    appVerPatch := 3
    gitSha8 := 0xD9320BF012345678
    minCoreAbi := 2
    maxCoreAbi := 4
    capMask64 := CAP_NET_DNS_BIND ||| CAP_CRYPTO_WHIR_VERIFIED
    imageSha256 := sha
    zkpProofOff := 0x10000
    zkpProofLen := 4096
    maxCrashWindowSec := 60
    maxCrashesBeforeRevert := 3
  }
  let enc := encode m
  let rtOk := match decode enc with
    | some d => d == m
    | none => false
  -- Corrupt magic byte -> must reject
  let badMagic := if h : 0 < enc.size then enc.set 0 0x00 h else enc
  let badMagicOk := (decode badMagic).isNone
  -- ABI range check
  let abiOk :=
    !checkAbiCompat 1 m &&
    checkAbiCompat 2 m &&
    checkAbiCompat 3 m &&
    checkAbiCompat 4 m &&
    !checkAbiCompat 5 m
  -- Capability intersection check
  let policy := CAP_NET_DNS_BIND ||| CAP_NET_TELEMETRY_READ
  let granted := grantCaps m.capMask64 policy
  let capOk :=
    granted == CAP_NET_DNS_BIND &&
    capSubset granted m.capMask64 &&
    capSubset granted policy &&
    !hasCap granted CAP_CRYPTO_WHIR_VERIFIED
  -- Crash rollback state machine: 3 crashes within 60s -> hotSwapped -> bundled -> revertedFailOpen
  let s0 := beginHotSwap (initRollbackState m .bundled true) 100
  let s1 := recordCrash s0 110
  let s2 := recordCrash s1 125
  let s3 := recordCrash s2 150 -- 3rd crash within 60s -> auto-revert to bundled
  -- Outside window resets count
  let b1 := recordCrash s3 200
  let b2 := recordCrash b1 300 -- 100s later -> new window, count = 1
  let b3 := recordCrash b2 310 -- count = 2
  let b4 := recordCrash b3 320 -- count = 3 within 60s -> revertedFailOpen
  let rbOk :=
    s1.mode == .hotSwapped && s1.crashesInWindow == 1 &&
    s2.mode == .hotSwapped && s2.crashesInWindow == 2 &&
    s3.mode == .bundled && s3.crashesInWindow == 0 &&
    b1.crashesInWindow == 1 &&
    b2.mode == .bundled && b2.crashesInWindow == 1 &&
    b3.mode == .bundled && b3.crashesInWindow == 2 &&
    b4.mode == .revertedFailOpen && shouldFailOpen b4
  -- WHIR PQ ZKP manifest admission bridge (positive + negative tamper tests)
  let params := WhirZkp.defaultPolicyParams
  let mut witness : Array Goldilocks.Fp2 := Array.mkEmpty 16
  for i in [:16] do
    witness := witness.push ⟨Goldilocks.Fp.ofNat (i * 19 + 7), Goldilocks.Fp.ofNat (i * 41 + 13)⟩
  let root := WhirZkp.commitPolynomial params witness
  let stmt := toPolicyStatement m 2 root
  let proof := WhirZkp.proveManifestProof stmt witness params
  let zkpPolicy := CAP_NET_DNS_BIND ||| CAP_CRYPTO_WHIR_VERIFIED
  let admitOk := verifyAppAdmission m 2 zkpPolicy root (some proof) params == some zkpPolicy
  let missingRej := (verifyAppAdmission m 2 zkpPolicy root none params).isNone
  let badAbiRej := (verifyAppAdmission m 1 zkpPolicy root (some proof) params).isNone
  let badVerRej := (verifyAppAdmission { m with appVerPatch := m.appVerPatch + 1 } 2 zkpPolicy root (some proof) params).isNone
  let badProof :=
    if h : 0 < proof.finalPoly.size then
      { proof with finalPoly := proof.finalPoly.set 0 (Goldilocks.Fp2.add (proof.finalPoly[0]'h) Goldilocks.Fp2.one) h }
    else proof
  let badProofRej := (verifyAppAdmission m 2 zkpPolicy root (some badProof) params).isNone
  let unverifiedM := { m with capMask64 := CAP_NET_DNS_BIND, zkpProofLen := 0 }
  let unverifiedOk := verifyAppAdmission unverifiedM 2 zkpPolicy root none params == some CAP_NET_DNS_BIND
  let zkpOk := admitOk && missingRej && badAbiRej && badVerRej && badProofRej && unverifiedOk
  return rtOk && badMagicOk && abiOk && capOk && rbOk && zkpOk

end ManifestV2

end SiloNet
