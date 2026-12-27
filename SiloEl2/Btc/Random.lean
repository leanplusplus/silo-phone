import Secp.Sha256
import SiloEl2.Drbg
import SiloEl2.SecElem

/-! # SiloEl2.Btc.Random — 32 bytes for a new wallet, from a hardware source or not at all

`Drbg` starts from the clock, and nothing in it says whether a hardware source was ever mixed in. New recovery
words may not rest on that. So this asks a source itself and counts its answers:

- the firmware's random generator (Arm DEN 0098, `TRNG_RND64`), if it has one: 64-bit words, three at a time;
- else the ST54L secure element's `GET CHALLENGE`: 48 bits at a time.

`count` is the rule for what counts. The answers that do are hashed together with 32 bytes of `Drbg` output, so
the result is as hard to guess as the harder of the two. -/

namespace SiloEl2.Btc.Random

/-! ## What counts (pure) -/

/-- A word of the firmware's: not a stuck line. -/
def goodWord (x : UInt64) : Bool := x != 0 && x != 0xFFFFFFFFFFFFFFFF

/-- An answer of the ST54L: not a stuck line either, nor the chip's serial data (CPLC), which begins with the tag
9F 7F and could be a late answer to somebody else's question. -/
def goodChallenge (x : UInt64) : Bool := x != 0 && x != 0xFFFFFFFFFFFF && x >>> 32 != 0x9F7F

def isIn (x : UInt64) : List UInt64 → Bool
  | [] => false
  | y :: t => x == y || isIn x t

/-- `seen` with those answers of one more read that count: good ones that were not there before. -/
def count (good : UInt64 → Bool) (seen : List UInt64) : List UInt64 → List UInt64
  | [] => seen
  | x :: t => count good (if good x && !isIn x seen then x :: seen else seen) t

/-- Whether the firmware has the generator: `TRNG_VERSION` is 1.0 or later and `TRNG_FEATURES` knows
`TRNG_RND64`. Both answer with 32 bits, negative for "no". -/
def hasGenerator (version feature : UInt64) : Bool :=
  let version := version &&& 0xFFFFFFFF
  version >= 0x10000 && version < 0x80000000 && feature &&& 0xFFFFFFFF < 0x80000000

/-- The answer to `TRNG_RND64` for 192 bits: three words if the status is 0. Any other status (such as "no
entropy yet") comes with registers that mean nothing. -/
def wordsOf (status x1 x2 x3 : UInt64) : List UInt64 := if status == 0 then [x1, x2, x3] else []

theorem isIn_iff (x : UInt64) : ∀ l, isIn x l = true ↔ x ∈ l
  | [] => by simp [isIn]
  | y :: t => by simp [isIn, isIn_iff x t]

/-- What was counted is good, and nothing was counted twice. -/
theorem count_sound {good : UInt64 → Bool} : ∀ (read seen : List UInt64),
    (∀ x ∈ seen, good x = true) → seen.Nodup →
    (∀ x ∈ count good seen read, good x = true) ∧ (count good seen read).Nodup
  | [], _, h, n => ⟨h, n⟩
  | x :: t, seen, h, n => by
    unfold count
    split
    · rename_i c
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, isIn_iff] at c
      exact count_sound t _ (by simpa using ⟨c.1, h⟩) (List.nodup_cons.mpr ⟨c.2, n⟩)
    · exact count_sound t _ h n

/-! ## Asking -/

/-- Reads until `need` answers count, or `none` after `tries` reads. -/
def collect (good : UInt64 → Bool) (read : BaseIO (List UInt64)) (need : Nat) (seen : List UInt64) :
    (tries : Nat) → BaseIO (Option (List UInt64))
  | 0 => return none
  | tries + 1 => do
    let seen := count good seen (← read)
    if seen.length >= need then return some seen else collect good read need seen tries

/-- Where the eight registers of a firmware call go in and come out: 64 bytes of EL2's scratch page that nothing
else uses (the console ends at 0x4300, the next user starts at 0x5000). -/
def registers : BaseIO UInt64 := return (← Hal.scratchPa) + 0x4F00

/-- One firmware call with one argument: x0 to x3 as it left them. The registers' memory is cleared after. -/
def firmware (function argument : UInt64) : BaseIO (UInt64 × UInt64 × UInt64 × UInt64) := do
  let regs ← registers
  Hal.memzero regs 64
  Hal.wr64 regs function
  Hal.wr64 (regs + 8) argument
  let x0 ← Hal.smc8Allowlisted false regs
  let x1 ← Hal.rd64 (regs + 8)
  let x2 ← Hal.rd64 (regs + 16)
  let x3 ← Hal.rd64 (regs + 24)
  Hal.memzero regs 64
  return (x0, x1, x2, x3)

def trngVersion  : UInt64 := 0x84000050
def trngFeatures : UInt64 := 0x84000051
def trngRnd64    : UInt64 := 0xC4000053

/-- 256 bits or more from the firmware: four words that count. -/
def fromFirmware : BaseIO (Option (List UInt64)) := do
  let (version, _) ← firmware trngVersion 0
  -- A firmware without the first function is not asked for the others.
  if !hasGenerator version 0 then return none
  let (feature, _) ← firmware trngFeatures trngRnd64
  if !hasGenerator version feature then return none
  let read := do
    let (status, x1, x2, x3) ← firmware trngRnd64 192
    if status != 0 then Hal.delayMs 1
    return wordsOf status x1 x2 x3
  collect goodWord read 4 [] 16

/-- 384 bits from the ST54L: eight answers that count, of at most twelve. -/
def fromSecureElement : BaseIO (Option (List UInt64)) :=
  let read := do
    match ← SecElem.readTrng48Safe false with
    | some x => return [x]
    | none => return []
  collect goodChallenge read 8 [] 12

/-- `n` bytes of `x`, lowest first, after `out`. -/
def pushWord (x : UInt64) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | n + 1 => pushWord (x >>> 8) (out.push x.toUInt8) n

def pushWords (out : ByteArray) : List UInt64 → ByteArray
  | [] => out
  | x :: t => pushWords (pushWord x out 8) t

/-- What the answers and the 32 bytes of `drbg` make: the hash of both. -/
def mix (words : List UInt64) (drbg : ByteArray) : ByteArray :=
  Secp.Sha256.hash (pushWords ("SILO BTC ENTROPY".toUTF8 ++ drbg) words)

/-- 32 bytes that a hardware source stands behind, or `none` if there is no such source now.

`isQemuVirt` comes from the device tree the machine was started with; no guest can set it. Only then is there a
test source, `Drbg` alone, and then the hardware is not touched. On a phone it is `false`, and the first line is
the only way to the test source. -/
def hardwareBytes (isQemuVirt : Bool) : BaseIO (Option ByteArray) := do
  if isQemuVirt then return some (mix [] (← Drbg.fillBytes 32))
  let words ← match ← fromFirmware with
    | some words => pure (some words)
    | none => fromSecureElement
  match words with
  | none => return none
  | some words => return some (mix words (← Drbg.fillBytes 32))

end SiloEl2.Btc.Random
