import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Vault
import SiloEl2.Drbg
import SiloEl2.SecElem
import SiloEl2.Btc.Sha512
import SiloEl2.Btc.Keys

/-! # SiloEl2.Btc.Random — hardware-only entropy collector for BIP-39 wallet generation

Per `SiloEl2/Btc/DESIGN.md`:
- `Drbg` may start from clock counters alone (`SecElem.allowSlowHwSeedRef` is false during cold boot), which is
  acceptable for hedging a BIP-340 auxiliary nonce but never for generating new recovery words.
- On real silicon (`!isQemuVirt`), `hwEntropyBytes` returns `16` or `32` bytes ONLY when a genuine hardware TRNG
  source yields at least `8` non-trivial (`!= 0`, `!= allOnes`), strictly pairwise-distinct samples:
  1. ARM64 SMCCC Firmware TRNG v1.0+ (`TRNG_VERSION 0x84000050`, `TRNG_FEATURES 0x84000051`,
     `TRNG_RND64 0xC4000053` via EL2-private `Hal.rawSmc8Buf`, immediately zeroed after each read), or
  2. `ST54L` eSE / GSA hardware TRNG (`SecElem.readTrng48Safe false`, `>= 8` pairwise-distinct 48-bit challenge
     reads = 384 raw hardware bits).
- All collected hardware samples are mixed with 32 forward-secret bytes of `Drbg` output and `Hal.cntpct` via
  SHA-512 (`SecretSha512`) and BLAKE3-256 (`Vault.b3HashPublicBytes`).
- If NO hardware source yields `>= 8` valid, pairwise-distinct samples on `!isQemuVirt`, `hwEntropyBytes` fails
  closed and returns `none`.
- On QEMU (`isQemuVirt == true`), `Drbg` + SHA-512/BLAKE3 conditioning is permitted so QEMU tests run cleanly. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc.Random

/-- Minimum number of non-trivial, strictly pairwise-distinct hardware TRNG reads required (`8 * 48 = 384` bits
    for `ST54L`, `8 * 64 = 512` bits for ARM64 SMCCC `TRNG_RND64`). -/
def minHwSamples : Nat := 8

-- ARM DEN0098 v1.0 SMCCC TRNG function identifiers
private def smcccTrngVersionFid  : UInt64 := 0x84000050
private def smcccTrngFeaturesFid : UInt64 := 0x84000051
private def smcccTrngRnd64Fid    : UInt64 := 0xC4000053

-- Dedicated 64-byte SMC8 register buffer inside EL2-private 32 KiB `g_el2_scratch` (`0x7E80..0x7EBF`).
private def scratchSmc8Offset : UInt64 := 0x7E80

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  b |>.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 56).toUInt8

private def words4ToBytes (w : Vault.Words4) : ByteArray :=
  pushU64Le (pushU64Le (pushU64Le (pushU64Le (ByteArray.emptyWithCapacity 32) w.w0) w.w1) w.w2) w.w3

private def xorBytes (a b : @& ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push ((a.get! i) ^^^ (b.get! i))
  return out

private def sha512Left32 (msg : ByteArray) : ByteArray :=
  let p := padded 0 msg
  let s := absorb p 0 (p.size / 128) (SecretSha512.fresh 0)
  let d := SecretSha512.digestInPlace s (SecretDigest.filled 0)
  SecretDigest.revealLeft d

/-- Conditions `(domain, sourceTag, numBytes, hwSamples, drbg32, ticks)` through both SHA-512 (`SecretSha512`)
    and BLAKE3-256 (`Vault.b3HashPublicBytes`), returning `numBytes` (`16` or `32`) conditioned bytes and
    wiping the intermediate input buffer. -/
private def conditionEntropy (domain : String) (sourceTag : UInt8) (numBytes : Nat)
    (samples : List UInt64) (drbg32 : @& ByteArray) (ticks : UInt64) : Option ByteArray :=
  if (numBytes != 16 && numBytes != 32) || drbg32.size < 32 then
    none
  else
    let hdr := domain.toUTF8 |>.push sourceTag |>.push numBytes.toUInt8 |>.push samples.length.toUInt8
    let withSamples := samples.foldl pushU64Le hdr
    let withDrbg := Id.run do
      let mut buf := withSamples
      for i in [:32] do
        buf := buf.push (drbg32.get! i)
      return pushU64Le buf ticks
    let shaLeft := sha512Left32 withDrbg
    let b3Input := withDrbg ++ "SILO_BTC_RNG_B3_V1".toUTF8
    let b3Bytes := words4ToBytes (Vault.b3HashPublicBytes b3Input b3Input.size)
    let mixed32 := xorBytes shaLeft b3Bytes 32
    let out := if numBytes == 16 then mixed32.extract 0 16 else mixed32
    if (wiped withDrbg.size withDrbg).size == 0 || (wiped b3Input.size b3Input).size == 0 then
      none
    else
      some out

private def listContainsU64 (x : UInt64) : List UInt64 → Bool
  | [] => false
  | y :: ys => x == y || listContainsU64 x ys

/-- Collects `count` (`>= 8`) hardware TRNG samples in `(0, maxMask)` and fails closed (`none`) immediately
    if any read returns `none`, `0`, `maxMask`, out-of-mask bits, or repeats any earlier sample. -/
def collectDistinctSamples (maxMask : UInt64) (readOne : BaseIO (Option UInt64))
    (count : Nat := minHwSamples) : BaseIO (Option (List UInt64)) :=
  let rec loop (rem : Nat) (acc : List UInt64) : BaseIO (Option (List UInt64)) := do
    match rem with
    | 0 => return some acc.reverse
    | r + 1 =>
      match ← readOne with
      | none => return none
      | some v =>
        if v == 0 || v == maxMask || (v &&& maxMask) != v || listContainsU64 v acc then
          return none
        else
          loop r (v :: acc)
  loop count []

/-- Probes ARM64 SMCCC TRNG v1.0+ (`DEN0098`) and verified support for `TRNG_RND64` (`0xC4000053`). -/
private def probeSmcccTrngRnd64 (isQemuVirt : Bool) : BaseIO Bool := do
  if isQemuVirt then return false
  let ver ← Hal.rawSmc4 smcccTrngVersionFid 0 0 0
  -- Valid DEN0098 version returns positive 32-bit W0 >= 0x00010000 (v1.0+).
  let ver32 := ver &&& 0xFFFFFFFF
  if (ver32 &&& 0x80000000) != 0 || ver32 < 0x00010000 then
    return false
  let feat ← Hal.rawSmc4 smcccTrngFeaturesFid smcccTrngRnd64Fid 0 0
  return ((feat &&& 0x80000000) == 0)

/-- Reads one 64-bit word from ARM64 SMCCC `TRNG_RND64` (`0xC4000053`, `nbits = 64`) via EL2-private
    `g_el2_scratch`, immediately zeroing the 64-byte register transfer block before returning. -/
private def readSmcccTrng64Once (isQemuVirt : Bool) : BaseIO (Option UInt64) := do
  if isQemuVirt then return none
  let scratchBase ← Hal.scratchPa
  if scratchBase == 0 then return none
  let regsPa := scratchBase + scratchSmc8Offset
  Hal.memzero regsPa 64
  Hal.wr64 (regsPa + 0) smcccTrngRnd64Fid
  Hal.wr64 (regsPa + 8) 64
  let status ← Hal.rawSmc8Buf regsPa
  -- Per ARM DEN0098 §2.2.4, 64 requested bits are returned in X3 (offset 24), with X0 == 0 (TRNG_SUCCESS).
  let x3 ← Hal.rd64 (regsPa + 24)
  Hal.memzero regsPa 64
  if status == 0 then
    return some x3
  else
    return none

/-- Testable core hardware entropy collector parameterized over hardware & DRBG hooks. -/
def collectHwEntropyWith (isQemuVirt : Bool) (numBytes : Nat)
    (readSmccc64 : BaseIO (Option UInt64))
    (readSt54l48 : BaseIO (Option UInt64))
    (readDrbg32  : BaseIO ByteArray)
    (readTicks   : BaseIO UInt64) : BaseIO (Option ByteArray) := do
  if numBytes != 16 && numBytes != 32 then
    return none
  if isQemuVirt then
    let drbg32 ← readDrbg32
    let ticks ← readTicks
    return conditionEntropy "SILO_BTC_QEMU_ENTROPY_V1" 0x51 numBytes [] drbg32 ticks
  else
    -- 1. Primary silicon path: >= 8 good, pairwise-distinct 64-bit ARM SMCCC TRNG_RND64 reads.
    match ← collectDistinctSamples 0xFFFFFFFFFFFFFFFF readSmccc64 minHwSamples with
    | some smcSamples =>
      let drbg32 ← readDrbg32
      let ticks ← readTicks
      return conditionEntropy "SILO_BTC_HW_ENTROPY_V1" 0xA1 numBytes smcSamples drbg32 ticks
    | none =>
      -- 2. Secondary silicon path: >= 8 good, pairwise-distinct 48-bit ST54L eSE challenge reads.
      match ← collectDistinctSamples 0xFFFFFFFFFFFF readSt54l48 minHwSamples with
      | some eseSamples =>
        let drbg32 ← readDrbg32
        let ticks ← readTicks
        return conditionEntropy "SILO_BTC_HW_ENTROPY_V1" 0xE2 numBytes eseSamples drbg32 ticks
      | none =>
        -- Fail closed: never generate wallet mnemonic words without verified hardware entropy!
        return none

/-- Collects `16` bytes (12 BIP-39 words) or `32` bytes (24 BIP-39 words) of entropy.
    Fails closed (`none`) for any other byte length, or on real silicon (`!isQemuVirt`) when neither
    SMCCC `TRNG_RND64` nor `SecElem` (`ST54L`) yields `>= 8` non-trivial, pairwise-distinct hardware samples. -/
def hwEntropyBytes (isQemuVirt : Bool) (numBytes : Nat) : BaseIO (Option ByteArray) := do
  if numBytes != 16 && numBytes != 32 then
    return none
  if isQemuVirt then
    collectHwEntropyWith true numBytes
      (pure none)
      (pure none)
      (Drbg.fillBytes 32 0x4254435F51454D55 numBytes.toUInt64)
      Hal.cntpct
  else
    let hasSmccc ← probeSmcccTrngRnd64 false
    let smcccHook : BaseIO (Option UInt64) :=
      if hasSmccc then readSmcccTrng64Once false else pure none
    collectHwEntropyWith false numBytes
      smcccHook
      (SecElem.readTrng48Safe false)
      (Drbg.fillBytes 32 0x4254435F4857524E numBytes.toUInt64)
      Hal.cntpct

private def mkSeqReader (vals : List (Option UInt64)) : BaseIO (BaseIO (Option UInt64)) := do
  let ref ← IO.mkRef vals
  return do
    match ← ref.get with
    | [] => return none
    | x :: xs =>
      ref.set xs
      return x

private def fixedDrbg32 (seed : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 32
  for i in [:32] do
    b := b.push (seed + i.toUInt8 * 17)
  return b

/-- Pure `BaseIO` self-test (zero MMIO / `@[extern]` calls, runnable via `#eval` and on bare-metal EL2)
    verifying:
    1. Invalid byte counts (`0`, `15`, `20`, `24`, `64`) fail closed (`none`).
    2. `!isQemuVirt` fails closed (`none`) when both SMCCC TRNG and ST54L are absent.
    3. `!isQemuVirt` fails closed (`none`) when fewer than 8 samples succeed (`7` good + `none`).
    4. `!isQemuVirt` fails closed (`none`) when any SMCCC 64-bit sample repeats or is `0` / `0xFFFFFFFFFFFFFFFF`.
    5. `!isQemuVirt` fails closed (`none`) when any ST54L 48-bit sample repeats, overflows 48 bits, or is `0` / `0xFFFFFFFFFFFF`.
    6. `!isQemuVirt` succeeds when SMCCC fails/repeats and ST54L provides 8 distinct 48-bit samples (both 16 B & 32 B).
    7. `!isQemuVirt` succeeds when SMCCC provides 8 distinct 64-bit samples, and single-bit changes alter output.
    8. `isQemuVirt == true` `collectHwEntropyWith` produces distinct valid 16 B (12-word) and 32 B (24-word) BIP-39 entropy. -/
def runPureSelfTest : BaseIO Bool := do
  let drbg := pure (fixedDrbg32 0x3C)
  let drbgAlt := pure (fixedDrbg32 0x95)
  let ticks := pure (0x123456789ABCDEF0 : UInt64)

  -- 1. Reject unsupported byte sizes on both silicon and QEMU
  let badSize1 := (← collectHwEntropyWith true 0 (pure none) (pure none) drbg ticks).isNone
  let badSize2 := (← collectHwEntropyWith true 24 (pure none) (pure none) drbg ticks).isNone
  let badSize3 := (← collectHwEntropyWith false 20 (pure (some 1)) (pure (some 2)) drbg ticks).isNone
  let badSize4 := (← collectHwEntropyWith true 15 (pure none) (pure none) drbg ticks).isNone &&
                  (← collectHwEntropyWith true 64 (pure none) (pure none) drbg ticks).isNone

  -- 2. Fail closed when no hardware source answers on !isQemuVirt
  let noHwOk := (← collectHwEntropyWith false 16 (pure none) (pure none) drbg ticks).isNone &&
                (← collectHwEntropyWith false 32 (pure none) (pure none) drbg ticks).isNone

  -- 3. Fail closed when only 7 distinct samples arrive before failure
  let r7 ← mkSeqReader [some 0x101, some 0x202, some 0x303, some 0x404, some 0x505, some 0x606, some 0x707, none]
  let shortFailOk := (← collectHwEntropyWith false 16 (pure none) r7 drbg ticks).isNone

  -- 4. Fail closed on repeating SMCCC 64-bit sample (sample #7 repeats sample #2) + 0 / all-1s when ST54L is absent
  let rSmcDup ← mkSeqReader [
    some 0x1111111111111111, some 0x2222222222222222, some 0x3333333333333333, some 0x4444444444444444,
    some 0x5555555555555555, some 0x6666666666666666, some 0x2222222222222222, some 0x8888888888888888]
  let rSmcOnes ← mkSeqReader [
    some 0x1111111111111111, some 0xFFFFFFFFFFFFFFFF, some 0x3333333333333333, some 0x4444444444444444,
    some 0x5555555555555555, some 0x6666666666666666, some 0x7777777777777777, some 0x8888888888888888]
  let smcDupFailOk :=
    (← collectHwEntropyWith false 32 rSmcDup (pure none) drbg ticks).isNone &&
    (← collectHwEntropyWith false 32 rSmcOnes (pure none) drbg ticks).isNone

  -- 5. Fail closed on repeating ST54L 48-bit sample, stuck-at-0, stuck-at-all-1s, and >48-bit garbage
  let rEseDup ← mkSeqReader [
    some 0x010203040506, some 0x111213141516, some 0x212223242526, some 0x313233343536,
    some 0x414243444546, some 0x515253545556, some 0x616263646566, some 0x010203040506]
  let rEseZero ← mkSeqReader [
    some 0x010203040506, some 0, some 0x212223242526, some 0x313233343536,
    some 0x414243444546, some 0x515253545556, some 0x616263646566, some 0x717273747576]
  let rEseOnes ← mkSeqReader [
    some 0x010203040506, some 0x111213141516, some 0xFFFFFFFFFFFF, some 0x313233343536,
    some 0x414243444546, some 0x515253545556, some 0x616263646566, some 0x717273747576]
  let rEseOverflow ← mkSeqReader [
    some 0x1010203040506, some 0x111213141516, some 0x212223242526, some 0x313233343536,
    some 0x414243444546, some 0x515253545556, some 0x616263646566, some 0x717273747576]
  let eseRejectOk :=
    (← collectHwEntropyWith false 16 (pure none) rEseDup drbg ticks).isNone &&
    (← collectHwEntropyWith false 16 (pure none) rEseZero drbg ticks).isNone &&
    (← collectHwEntropyWith false 16 (pure none) rEseOnes drbg ticks).isNone &&
    (← collectHwEntropyWith false 16 (pure none) rEseOverflow drbg ticks).isNone

  -- 6. Succeed when SMCCC fails/repeats and ST54L delivers 8 distinct 48-bit samples
  let goodEse8 : List (Option UInt64) := [
    some 0xA10203040506, some 0xB11213141516, some 0xC12223242526, some 0xD13233343536,
    some 0xE14243444546, some 0xF15253545556, some 0x916263646566, some 0x817273747576]
  let goodEse8Perturbed : List (Option UInt64) := [
    some 0xA10203040506, some 0xB11213141516, some 0xC12223242526, some 0xD13233343536,
    some 0xE14243444546, some 0xF15253545556, some 0x916263646566, some 0x817273747577]
  let rSmcBad ← mkSeqReader [some 0x42, some 0x42]
  let rEseOk16 ← mkSeqReader goodEse8
  let rEseOk32 ← mkSeqReader goodEse8
  let rEsePert32 ← mkSeqReader goodEse8Perturbed
  let outEse16? ← collectHwEntropyWith false 16 rSmcBad rEseOk16 drbg ticks
  let outEse32? ← collectHwEntropyWith false 32 (pure none) rEseOk32 drbg ticks
  let outEsePert32? ← collectHwEntropyWith false 32 (pure none) rEsePert32 drbg ticks
  let eseSuccessOk :=
    match outEse16?, outEse32?, outEsePert32? with
    | some e16, some e32, some p32 =>
      e16.size == 16 && e32.size == 32 && p32.size == 32 && e32.data != p32.data &&
      (match wordsOfEntropy e16 with | some w => entropyOfWords w == some e16 | none => false) &&
      (match wordsOfEntropy e32 with | some w => entropyOfWords w == some e32 | none => false)
    | _, _, _ => false

  -- 7. Succeed when SMCCC TRNG_RND64 delivers 8 distinct 64-bit samples
  let rSmcOk32 ← mkSeqReader [
    some 0x0123456789ABCDEF, some 0x1123456789ABCDEF, some 0x2123456789ABCDEF, some 0x3123456789ABCDEF,
    some 0x4123456789ABCDEF, some 0x5123456789ABCDEF, some 0x6123456789ABCDEF, some 0x7123456789ABCDEF]
  let smcSuccessOk :=
    match ← collectHwEntropyWith false 32 rSmcOk32 (pure none) drbg ticks with
    | some b => b.size == 32 && (wordsOfEntropy b).isSome
    | none => false

  -- 8. Pure QEMU path (`isQemuVirt == true`) emits distinct valid 16 B and 32 B BIP-39 entropy
  let pQ16a? ← collectHwEntropyWith true 16 (pure none) (pure none) drbg ticks
  let pQ16b? ← collectHwEntropyWith true 16 (pure none) (pure none) drbgAlt ticks
  let pQ32?  ← collectHwEntropyWith true 32 (pure none) (pure none) drbg ticks
  let pureQemuOk :=
    match pQ16a?, pQ16b?, pQ32? with
    | some a16, some b16, some c32 =>
      a16.size == 16 && b16.size == 16 && c32.size == 32 && a16.data != b16.data &&
      (match wordsOfEntropy a16 with | some w => entropyOfWords w == some a16 | none => false) &&
      (match wordsOfEntropy c32 with | some w => entropyOfWords w == some c32 | none => false)
    | _, _, _ => false

  return badSize1 && badSize2 && badSize3 && badSize4 &&
         noHwOk && shortFailOk && smcDupFailOk && eseRejectOk &&
         eseSuccessOk && smcSuccessOk && pureQemuOk

/-- Full runtime self-test invoked from `SiloEl2/Btc/SelfTest.lean` (`runPureSelfTest` + live `Drbg`/`cntpct`
    QEMU `hwEntropyBytes` round-trip). -/
def runSelfTest (scratchBase : UInt64 := 0) : BaseIO Bool := do
  let pureOk ← runPureSelfTest
  let badLive := (← hwEntropyBytes true 15).isNone && (← hwEntropyBytes true 64).isNone
  let q16a? ← hwEntropyBytes true 16
  let q16b? ← hwEntropyBytes true 16
  let q32?  ← hwEntropyBytes true 32
  let qemuOk :=
    match q16a?, q16b?, q32? with
    | some a16, some b16, some c32 =>
      a16.size == 16 && b16.size == 16 && c32.size == 32 && a16.data != b16.data &&
      (match wordsOfEntropy a16 with | some w => entropyOfWords w == some a16 | none => false) &&
      (match wordsOfEntropy c32 with | some w => entropyOfWords w == some c32 | none => false)
    | _, _, _ => false
  let allOk := pureOk && badLive && qemuOk
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU BtcRandom   : "
    Console.println scratchBase
      (if allOk then "PASS (SMCCC/ST54L >=8 distinct + fail-closed repeat/none + BIP-39)" else "FAIL")
  return allOk

end SiloEl2.Btc.Random
