import SiloPlatform.Types
import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Vault
import SiloEl2.AeadKdf
import SiloEl2.VaultStore
import SiloEl2.TrustyTipc
import SiloEl2.SecElem

/-! # SiloEl2.KeyBackend — Unified 3-Tier NIST P-256 Key Backend

Provides the unified P-256 hardware/EL2 key backend matching `LeanNative.Native.Client.Key`:
  `create (appId, keyId, access, hardware)`
  `publicKey (appId, keyId) -> pub65 (0x04 || x32 || y32)`
  `agree (appId, keyId, peerPub65) -> dh32`
  `sign (appId, keyId, input) -> sig64 (raw r32 || s32)`
  `delete (appId, keyId)`
  `info (appId, keyId) -> { backed, access, pub65 }`

3-Tier Architecture:
  - **Tier 3 (Titan M2 / StrongBox eSE)**: `SecElem` TRNG entropy seed hook + reserved StrongBox APDU slot.
  - **Tier 2 (Trusty KeyMint `com.android.trusty.keymaster`)**: Parameterized `TrustyTipc` client for
    `KM_GET_VERSION_2`/`KM_GET_VERSION`, `KM_ADD_RNG_ENTROPY`, `KM_GENERATE_KEY`, `KM_EXPORT_KEY`,
    `KM_BEGIN_OPERATION` / `KM_UPDATE_OPERATION` / `KM_FINISH_OPERATION` (`AGREE_KEY` & `SIGN`),
    and `KM_DELETE_KEY`. Cleanly falls back to Tier 1 on QEMU or if TIPC port is unavailable.
  - **Tier 1 (EL2 `@[secret]` P-256)**: Constant-time 4-limb `UInt64` Montgomery NIST P-256
    (zero big-`Nat`, Renes–Costello–Batina complete addition, `@[secret scrub]` kernels,
    RFC 6979 deterministic + optional TRNG-hedged ECDSA-SHA256, ECDH), sealed inside `VaultStore`.
-/

namespace SiloEl2

namespace KeyBackend

/-! ## 1. Public Interface Types -/

inductive Access where
  | unlocked
  | userPresence
  deriving Inhabited

def Access.toUInt8 : Access → UInt8
  | .unlocked     => 0
  | .userPresence => 1

instance : BEq Access where
  beq a b := a.toUInt8 == b.toUInt8

def Access.ofUInt8? : UInt8 → Option Access
  | 0 => some .unlocked
  | 1 => some .userPresence
  | _ => none

inductive Hardware where
  | required
  | preferred
  deriving Inhabited

def Hardware.toUInt8 : Hardware → UInt8
  | .required  => 0
  | .preferred => 1

instance : BEq Hardware where
  beq a b := a.toUInt8 == b.toUInt8

inductive Backed where
  | secureEnclave
  | strongbox
  | keymint
  | el2Vault
  | software
  deriving Inhabited

def Backed.toUInt8 : Backed → UInt8
  | .secureEnclave => 0
  | .strongbox     => 1
  | .keymint       => 2
  | .el2Vault      => 3
  | .software      => 4

instance : BEq Backed where
  beq a b := a.toUInt8 == b.toUInt8

def Backed.ofUInt8? : UInt8 → Option Backed
  | 0 => some .secureEnclave
  | 1 => some .strongbox
  | 2 => some .keymint
  | 3 => some .el2Vault
  | 4 => some .software
  | _ => none

inductive SignInput where
  | message (msg : ByteArray)
  | digest32 (d : ByteArray)

structure KeyInfo where
  backed : Backed := .el2Vault
  access : Access := .unlocked
  pub65  : ByteArray := ByteArray.emptyWithCapacity 0
  deriving Inhabited

inductive KeyErr where
  | locked
  | notFound
  | alreadyExists
  | invalidInput
  | unsupported
  | backendError
  | cryptoError
  deriving Inhabited

def KeyErr.toUInt8 : KeyErr → UInt8
  | .locked        => 0
  | .notFound      => 1
  | .alreadyExists => 2
  | .invalidInput  => 3
  | .unsupported   => 4
  | .backendError  => 5
  | .cryptoError   => 6

instance : BEq KeyErr where
  beq a b := a.toUInt8 == b.toUInt8

inductive KeyPurpose where
  | agree
  | sign
  | agreeAndSign
  deriving Inhabited

def KeyPurpose.toUInt8 : KeyPurpose → UInt8
  | .agree        => 0
  | .sign         => 1
  | .agreeAndSign => 2

instance : BEq KeyPurpose where
  beq a b := a.toUInt8 == b.toUInt8

structure BackendConfig where
  isQemuVirt             : Bool := true
  useTrusty              : Bool := true
  trustyStorageProxyReady : Bool := false
  useStrongbox           : Bool := false
  trustyShmPa            : UInt64 := TrustyTipc.shmDefaultPa
  trustyShmSz            : UInt64 := TrustyTipc.shmDefaultSz
  drbgCtrRef             : IO.Ref UInt64
  storeRef               : IO.Ref VaultStore.Store
  diagRef?               : Option (IO.Ref String) := none

/-! ## 2. Pure-Lean SHA-256 & HMAC-SHA256 (FIPS 180-4 / RFC 2104, Zero MMIO) -/

private def sha256K (i : Nat) : UInt32 :=
  match i with
  | 0  => 0x428a2f98 | 1  => 0x71374491 | 2  => 0xb5c0fbcf | 3  => 0xe9b5dba5
  | 4  => 0x3956c25b | 5  => 0x59f111f1 | 6  => 0x923f82a4 | 7  => 0xab1c5ed5
  | 8  => 0xd807aa98 | 9  => 0x12835b01 | 10 => 0x243185be | 11 => 0x550c7dc3
  | 12 => 0x72be5d74 | 13 => 0x80deb1fe | 14 => 0x9bdc06a7 | 15 => 0xc19bf174
  | 16 => 0xe49b69c1 | 17 => 0xefbe4786 | 18 => 0x0fc19dc6 | 19 => 0x240ca1cc
  | 20 => 0x2de92c6f | 21 => 0x4a7484aa | 22 => 0x5cb0a9dc | 23 => 0x76f988da
  | 24 => 0x983e5152 | 25 => 0xa831c66d | 26 => 0xb00327c8 | 27 => 0xbf597fc7
  | 28 => 0xc6e00bf3 | 29 => 0xd5a79147 | 30 => 0x06ca6351 | 31 => 0x14292967
  | 32 => 0x27b70a85 | 33 => 0x2e1b2138 | 34 => 0x4d2c6dfc | 35 => 0x53380d13
  | 36 => 0x650a7354 | 37 => 0x766a0abb | 38 => 0x81c2c92e | 39 => 0x92722c85
  | 40 => 0xa2bfe8a1 | 41 => 0xa81a664b | 42 => 0xc24b8b70 | 43 => 0xc76c51a3
  | 44 => 0xd192e819 | 45 => 0xd6990624 | 46 => 0xf40e3585 | 47 => 0x106aa070
  | 48 => 0x19a4c116 | 49 => 0x1e376c08 | 50 => 0x2748774c | 51 => 0x34b0bcb5
  | 52 => 0x391c0cb3 | 53 => 0x4ed8aa4a | 54 => 0x5b9cca4f | 55 => 0x682e6ff3
  | 56 => 0x748f82ee | 57 => 0x78a5636f | 58 => 0x84c87814 | 59 => 0x8cc70208
  | 60 => 0x90befffa | 61 => 0xa4506ceb | 62 => 0xbef9a3f7 | _  => 0xc67178f2

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< ((32 : UInt32) - n))

private def mkFillBytes (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [:n] do out := out.push v
  return out

@[inline] private def readU32Be (b : @& ByteArray) (idx : Nat) : UInt32 :=
  let o := idx * 4
  ((b.get! o).toUInt32 <<< 24) |||
  ((b.get! (o + 1)).toUInt32 <<< 16) |||
  ((b.get! (o + 2)).toUInt32 <<< 8) |||
  (b.get! (o + 3)).toUInt32

@[inline] private def writeU32Be (b : ByteArray) (idx : Nat) (v : UInt32) : ByteArray :=
  let o := idx * 4
  let b0 := b.set! o (v >>> 24).toUInt8
  let b1 := b0.set! (o + 1) (v >>> 16).toUInt8
  let b2 := b1.set! (o + 2) (v >>> 8).toUInt8
  b2.set! (o + 3) v.toUInt8

def sha256 (msg : @& ByteArray) : ByteArray := Id.run do
  let n := msg.size
  let bitLen : UInt64 := n.toUInt64 <<< 3
  let padZero := (55 - (n % 64) + 64) % 64
  let total := n + 1 + padZero + 8
  let mut padded := ByteArray.emptyWithCapacity total
  for i in [:n] do
    padded := padded.push (msg.get! i)
  padded := padded.push 0x80
  for _ in [:padZero] do
    padded := padded.push 0
  for i in [:8] do
    padded := padded.push ((bitLen >>> ((7 - i) * 8).toUInt64).toUInt8)
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let blocks := total / 64
  for bi in [:blocks] do
    let off := bi * 64
    let mut w := mkFillBytes 256 0
    for i in [:16] do
      let j := off + i * 4
      let wi : UInt32 :=
        ((padded.get! j).toUInt32 <<< 24) |||
        ((padded.get! (j + 1)).toUInt32 <<< 16) |||
        ((padded.get! (j + 2)).toUInt32 <<< 8) |||
        (padded.get! (j + 3)).toUInt32
      w := writeU32Be w i wi
    for i in [16:64] do
      let w15 := readU32Be w (i - 15)
      let w2  := readU32Be w (i - 2)
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := writeU32Be w i (readU32Be w (i - 16) + s0 + readU32Be w (i - 7) + s1)
    let mut a := h0; let mut b := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:64] do
      let bigS1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + bigS1 + ch + sha256K i + readU32Be w i
      let bigS0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := bigS0 + maj
      h := g; g := f; f := e; e := d + temp1
      d := c; c := b; b := a; a := temp1 + temp2
    h0 := h0 + a; h1 := h1 + b; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 32
  for hw in [h0, h1, h2, h3, h4, h5, h6, h7] do
    out := (((out.push (hw >>> 24).toUInt8).push (hw >>> 16).toUInt8).push (hw >>> 8).toUInt8).push hw.toUInt8
  return out

def hmacSha256 (key msg : @& ByteArray) : ByteArray := Id.run do
  let k0 := if key.size > 64 then sha256 key else key
  let mut ipad := ByteArray.emptyWithCapacity (64 + msg.size)
  let mut opad := ByteArray.emptyWithCapacity (64 + 32)
  for i in [:64] do
    let kb : UInt8 := if i < k0.size then k0.get! i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5C)
  for i in [:msg.size] do
    ipad := ipad.push (msg.get! i)
  let inner := sha256 ipad
  for i in [:32] do
    opad := opad.push (inner.get! i)
  return sha256 opad

/-! ## 3. Tier 1: Constant-Time 4-Limb `UInt64` Montgomery NIST P-256 (`@[secret]`) -/

@[secret]
structure Fe256 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64

@[secret]
private structure Mul128 where
  lo : UInt64
  hi : UInt64

@[secret]
private structure Fe256Carry where
  val   : Fe256
  carry : UInt64

-- P-256 constants (4 little-endian UInt64 limbs)
private def pLimb0 : UInt64 := 0xFFFFFFFFFFFFFFFF
private def pLimb1 : UInt64 := 0x00000000FFFFFFFF
private def pLimb2 : UInt64 := 0x0000000000000000
private def pLimb3 : UInt64 := 0xFFFFFFFF00000001

private def nLimb0 : UInt64 := 0xF3B9CAC2FC632551
private def nLimb1 : UInt64 := 0xBCE6FAADA7179E84
private def nLimb2 : UInt64 := 0xFFFFFFFFFFFFFFFF
private def nLimb3 : UInt64 := 0xFFFFFFFF00000000

@[secret] private def mkFeP (_ : @pub Unit := ()) : @* Fe256 := ⟨pLimb0, pLimb1, pLimb2, pLimb3⟩
@[secret] private def mkFeN (_ : @pub Unit := ()) : @* Fe256 := ⟨nLimb0, nLimb1, nLimb2, nLimb3⟩

-- Montgomery constants mod p (R = 2^256 mod p)
@[secret] private def mkFeOneP (_ : @pub Unit := ()) : @* Fe256 := ⟨0x0000000000000001, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFF, 0x00000000FFFFFFFE⟩
@[secret] private def mkFeR2P  (_ : @pub Unit := ()) : @* Fe256 := ⟨0x0000000000000003, 0xFFFFFFFBFFFFFFFF, 0xFFFFFFFFFFFFFFFE, 0x00000004FFFFFFFD⟩
@[secret] private def mkFeBP   (_ : @pub Unit := ()) : @* Fe256 := ⟨0xD89CDF6229C4BDDF, 0xACF005CD78843090, 0xE5A220ABF7212ED6, 0xDC30061D04874834⟩
@[secret] private def mkFeGxP  (_ : @pub Unit := ()) : @* Fe256 := ⟨0x79E730D418A9143C, 0x75BA95FC5FEDB601, 0x79FB732B77622510, 0x18905F76A53755C6⟩
@[secret] private def mkFeGyP  (_ : @pub Unit := ()) : @* Fe256 := ⟨0xDDF25357CE95560A, 0x8B4AB8E4BA19E45C, 0xD2E88688DD21F325, 0x8571FF1825885D85⟩

-- Montgomery constants mod n (R = 2^256 mod n)
@[secret] private def mkFeOneN (_ : @pub Unit := ()) : @* Fe256 := ⟨0x0C46353D039CDAAF, 0x4319055258E8617B, 0x0000000000000000, 0x00000000FFFFFFFF⟩
@[secret] private def mkFeR2N  (_ : @pub Unit := ()) : @* Fe256 := ⟨0x83244C95BE79EEA2, 0x4699799C49BD6FA6, 0x2845B2392B6BEC59, 0x66E12D94F3D95620⟩

-- (-p)^(-1) mod 2^256 and (-n)^(-1) mod 2^256 for 256-bit Montgomery reduction
@[secret] private def mkMu256P (_ : @pub Unit := ()) : @* Fe256 :=
  ⟨0x0000000000000001, 0x0000000100000000, 0x0000000000000000, 0xFFFFFFFF00000002⟩

@[secret] private def mkMu256N (_ : @pub Unit := ()) : @* Fe256 :=
  ⟨0xCCD1C8AAEE00BC4F, 0x48C944087D74D2E4, 0x50FE77ECC588C6F6, 0x60D06633A9D6281C⟩

@[inline, secret]
private def eqMask64 (a b : @pub UInt64) : UInt64 :=
  let d : @pub UInt64 := a ^^^ b
  let nz : @pub UInt64 := (d ||| ((0 : UInt64) - d)) >>> (63 : UInt64)
  (0 : UInt64) - ((1 : UInt64) - nz)

@[inline, secret]
private def selectLimb4 (wordIdx : @pub UInt64) (o0 o1 o2 o3 : UInt64) : UInt64 :=
  let m0 := eqMask64 wordIdx 0
  let m1 := eqMask64 wordIdx 1
  let m2 := eqMask64 wordIdx 2
  let m3 := eqMask64 wordIdx 3
  (o0 &&& m0) ||| (o1 &&& m1) ||| (o2 &&& m2) ||| (o3 &&& m3)

/-- Branchless 64-bit add with carry-in `c ∈ {0, 1}` -> `(sum, cout ∈ {0, 1})`. -/
@[inline, secret]
private def addc64 (x y c : UInt64) : UInt64 × UInt64 :=
  let s1 := x + y
  let c1 := ((x &&& y) ||| ((x ||| y) &&& (s1 ^^^ 0xFFFFFFFFFFFFFFFF))) >>> 63
  let s2 := s1 + c
  let c2 := ((s1 &&& c) ||| ((s1 ||| c) &&& (s2 ^^^ 0xFFFFFFFFFFFFFFFF))) >>> 63
  (s2, c1 ||| c2)

/-- Branchless 64-bit subtract with borrow-in `br ∈ {0, 1}` -> `(diff, bout ∈ {0, 1})`. -/
@[inline, secret]
private def subb64 (x y br : UInt64) : UInt64 × UInt64 :=
  let nx := x ^^^ 0xFFFFFFFFFFFFFFFF
  let d1 := x - y
  let b1 := ((nx &&& y) ||| ((nx ||| y) &&& d1)) >>> 63
  let nd1 := d1 ^^^ 0xFFFFFFFFFFFFFFFF
  let d2 := d1 - br
  let b2 := ((nd1 &&& br) ||| ((nd1 ||| br) &&& d2)) >>> 63
  (d2, b1 ||| b2)

/-- Branchless 64x64 -> 128-bit unsigned product `(lo, hi)`. -/
@[inline, secret]
private def mul64x64 (a b : UInt64) : UInt64 × UInt64 :=
  let m32 : @pub UInt64 := 0xFFFFFFFF
  let s32 : @pub UInt64 := 32
  let a0 := a &&& m32
  let a1 := a >>> s32
  let b0 := b &&& m32
  let b1 := b >>> s32
  let p0 := a0 * b0
  let p1 := a0 * b1
  let p2 := a1 * b0
  let p3 := a1 * b1
  let mid := (p0 >>> s32) + (p1 &&& m32) + (p2 &&& m32)
  let lo := (p0 &&& m32) ||| (mid <<< s32)
  let hi := p3 + (p1 >>> s32) + (p2 >>> s32) + (mid >>> s32)
  (lo, hi)

/-- Constant-time 4-limb `(a + b) mod m` staying strictly inside `@[secret]` (zero `declassify%`). -/
@[noinline, secret scrub]
def feAddMod (a b m : @& Fe256) : @* Fe256 :=
  let (s0, c0) := addc64 a.l0 b.l0 0
  let (d0, r0) := subb64 s0 m.l0 0
  let (s1, c1) := addc64 a.l1 b.l1 c0
  let (d1, r1) := subb64 s1 m.l1 r0
  let (s2, c2) := addc64 a.l2 b.l2 c1
  let (d2, r2) := subb64 s2 m.l2 r1
  let (s3, c3) := addc64 a.l3 b.l3 c2
  let (d3, r3) := subb64 s3 m.l3 r2
  let (_, br)  := subb64 c3 0 r3
  let mask : UInt64 := (0 : UInt64) - br -- all-1s if (a + b) < m (add m back)
  let (o0, k0) := addc64 d0 (m.l0 &&& mask) 0
  let (o1, k1) := addc64 d1 (m.l1 &&& mask) k0
  let (o2, k2) := addc64 d2 (m.l2 &&& mask) k1
  let (o3, _)  := addc64 d3 (m.l3 &&& mask) k2
  ⟨o0, o1, o2, o3⟩

/-- Constant-time 4-limb `(a - b) mod m` staying strictly inside `@[secret]` (zero `declassify%`). -/
@[noinline, secret scrub]
def feSubMod (a b m : @& Fe256) : @* Fe256 :=
  let (d0, r0) := subb64 a.l0 b.l0 0
  let (d1, r1) := subb64 a.l1 b.l1 r0
  let (d2, r2) := subb64 a.l2 b.l2 r1
  let (d3, r3) := subb64 a.l3 b.l3 r2
  let mask : UInt64 := (0 : UInt64) - r3 -- all-1s if borrow (add m)
  let (s0, c0) := addc64 d0 (m.l0 &&& mask) 0
  let (s1, c1) := addc64 d1 (m.l1 &&& mask) c0
  let (s2, c2) := addc64 d2 (m.l2 &&& mask) c1
  let (s3, _)  := addc64 d3 (m.l3 &&& mask) c2
  ⟨s0, s1, s2, s3⟩

/-- Constant-time 64x64 -> 128-bit product `a[idxA] * b[idxB]` returning `@* Mul128` (zero `declassify%`). -/
@[noinline, secret scrub]
private def feMul64 (a b : @& Fe256) (idxA idxB : @pub UInt64) : @* Mul128 :=
  let aW := selectLimb4 idxA a.l0 a.l1 a.l2 a.l3
  let bW := selectLimb4 idxB b.l0 b.l1 b.l2 b.l3
  let (lo, hi) := mul64x64 aW bW
  ⟨lo, hi⟩

/-- Constant-time 256-bit `x + y` returning `@* Fe256Carry` (zero `declassify%`). -/
@[noinline, secret scrub]
private def feAdd256Carry (x y : @& Fe256) : @* Fe256Carry :=
  let (s0, c0) := addc64 x.l0 y.l0 0
  let (s1, c1) := addc64 x.l1 y.l1 c0
  let (s2, c2) := addc64 x.l2 y.l2 c1
  let (s3, c3) := addc64 x.l3 y.l3 c2
  ⟨⟨s0, s1, s2, s3⟩, c3⟩

/-- Constant-time 256-bit `x + y` mod `2^256` staying strictly inside `@[secret]` (zero `declassify%`). -/
@[noinline, secret scrub]
private def feAdd256 (x y : @& Fe256) : @* Fe256 :=
  let (s0, c0) := addc64 x.l0 y.l0 0
  let (s1, c1) := addc64 x.l1 y.l1 c0
  let (s2, c2) := addc64 x.l2 y.l2 c1
  let (s3, _)  := addc64 x.l3 y.l3 c2
  ⟨s0, s1, s2, s3⟩

/-- Constant-time final Montgomery reduction `(pHi + qmHi + (pLo != 0 ? 1 : 0)) mod m` (zero `declassify%`). -/
@[noinline, secret scrub]
private def feMontFinal (pHi qmHi m pLo : @& Fe256) : @* Fe256 :=
  let pLoAny := pLo.l0 ||| pLo.l1 ||| pLo.l2 ||| pLo.l3
  let cIn : UInt64 := (1 : UInt64) - CT.isZero64 pLoAny
  let (s0, c0) := addc64 pHi.l0 qmHi.l0 cIn
  let (d0, r0) := subb64 s0 m.l0 0
  let (s1, c1) := addc64 pHi.l1 qmHi.l1 c0
  let (d1, r1) := subb64 s1 m.l1 r0
  let (s2, c2) := addc64 pHi.l2 qmHi.l2 c1
  let (d2, r2) := subb64 s2 m.l2 r1
  let (s3, c3) := addc64 pHi.l3 qmHi.l3 c2
  let (d3, r3) := subb64 s3 m.l3 r2
  let (_, br)  := subb64 c3 0 r3
  let mask : UInt64 := (0 : UInt64) - br
  let (o0, k0) := addc64 d0 (m.l0 &&& mask) 0
  let (o1, k1) := addc64 d1 (m.l1 &&& mask) k0
  let (o2, k2) := addc64 d2 (m.l2 &&& mask) k1
  let (o3, _)  := addc64 d3 (m.l3 &&& mask) k2
  ⟨o0, o1, o2, o3⟩

/-- Constant-time bit-selected mux returning `@* Fe256`: `a` if `bit(bitSrc, bitIdx) == 1`, else `b`.
    Keeps secret scalar bit and both operands strictly inside `@[secret scrub]` (zero `declassify%`). -/
@[noinline, secret scrub]
def feCselectBit (bitSrc : @& Fe256) (bitIdx : @pub UInt64) (a b : @& Fe256) : @* Fe256 :=
  let limbIdx : @pub UInt64 := bitIdx >>> (6 : UInt64)
  let shift   : @pub UInt64 := bitIdx &&& (63 : UInt64)
  let w := selectLimb4 limbIdx bitSrc.l0 bitSrc.l1 bitSrc.l2 bitSrc.l3
  let bit := (w >>> shift) &&& 1
  let mask : UInt64 := (0 : UInt64) - bit
  let nmask := mask ^^^ 0xFFFFFFFFFFFFFFFF
  ⟨(a.l0 &&& mask) ||| (b.l0 &&& nmask),
   (a.l1 &&& mask) ||| (b.l1 &&& nmask),
   (a.l2 &&& mask) ||| (b.l2 &&& nmask),
   (a.l3 &&& mask) ||| (b.l3 &&& nmask)⟩

/-- Branchless constant-time single reduction `a mod n` (for 256-bit `a < 2n`), zero `declassify%`. -/
@[noinline, secret scrub]
private def feReduceModN (a : @& Fe256) : @* Fe256 :=
  let (d0, r0) := subb64 a.l0 nLimb0 0
  let (d1, r1) := subb64 a.l1 nLimb1 r0
  let (d2, r2) := subb64 a.l2 nLimb2 r1
  let (d3, r3) := subb64 a.l3 nLimb3 r2
  let mask : UInt64 := (0 : UInt64) - r3 -- all-1s if a < n (select a), 0 if a >= n (select a - n)
  let nmask := mask ^^^ 0xFFFFFFFFFFFFFFFF
  ⟨(a.l0 &&& mask) ||| (d0 &&& nmask),
   (a.l1 &&& mask) ||| (d1 &&& nmask),
   (a.l2 &&& mask) ||| (d2 &&& nmask),
   (a.l3 &&& mask) ||| (d3 &&& nmask)⟩

/-- Constant-time fresh unique copy of `@& Fe256` inside `@[secret scrub]` (zero `declassify%`). -/
@[noinline, secret scrub]
private def cloneFe (a : @& Fe256) : @* Fe256 :=
  let (s0, c0) := addc64 a.l0 0 0
  let (s1, c1) := addc64 a.l1 0 c0
  let (s2, c2) := addc64 a.l2 0 c1
  let (s3, _)  := addc64 a.l3 0 c2
  ⟨s0, s1, s2, s3⟩

/-- Constant-time `a == 0` check inside `@[secret scrub]`. Returns `1` iff zero. -/
@[noinline, secret scrub]
def feIsZeroKernel (a : @& Fe256) : UInt64 :=
  let acc := a.l0 ||| a.l1 ||| a.l2 ||| a.l3
  declassify% "p256 iszero" (CT.isZero64 acc)

/-- Constant-time unsigned `a < b` check inside `@[secret scrub]`. Returns `1` iff `a < b`. -/
@[noinline, secret scrub]
def feLtKernel (a b : @& Fe256) : UInt64 :=
  let (_, r0) := subb64 a.l0 b.l0 0
  let (_, r1) := subb64 a.l1 b.l1 r0
  let (_, r2) := subb64 a.l2 b.l2 r1
  let (_, r3) := subb64 a.l3 b.l3 r2
  declassify% "p256 lt" r3

/-- Constant-time `a == b` check inside `@[secret scrub]`. Returns `1` iff equal. -/
@[noinline, secret scrub]
def feEqKernel (a b : @& Fe256) : UInt64 :=
  let d := (a.l0 ^^^ b.l0) ||| (a.l1 ^^^ b.l1) ||| (a.l2 ^^^ b.l2) ||| (a.l3 ^^^ b.l3)
  declassify% "p256 eq" (CT.isZero64 d)

/-- Single boundary declassification ONLY for public outputs (`pub65`, `sig64`, `dh32`). -/
@[noinline, secret scrub]
private def feToPublicWords (a : @& Fe256) : Vault.Words4 :=
  declassify% "p256 pub output" ({ w0 := a.l0, w1 := a.l1, w2 := a.l2, w3 := a.l3 } : Vault.Words4)

/-! ### Secret 256-Bit Montgomery Multiplication & Point Arithmetic (Zero Intermediate `declassify%`) -/

@[secret]
private def feMul256Low (a b : @& Fe256) : @* Fe256 :=
  let p00 := feMul64 a b 0 0; let p02 := feMul64 a b 0 2
  let p01 := feMul64 a b 0 1; let p03 := feMul64 a b 0 3
  let p10 := feMul64 a b 1 0; let p12 := feMul64 a b 1 2
  let p11 := feMul64 a b 1 1; let p20 := feMul64 a b 2 0
  let p21 := feMul64 a b 2 1; let p30 := feMul64 a b 3 0
  let s0 : @* Fe256 := ⟨p00.lo, p00.hi, p02.lo, p02.hi⟩
  let t1 : @* Fe256 := ⟨0, p01.lo, p01.hi, p03.lo⟩
  let t2 : @* Fe256 := ⟨0, p10.lo, p10.hi, p12.lo⟩
  let t3 : @* Fe256 := ⟨0, 0, p11.lo, p11.hi⟩
  let t4 : @* Fe256 := ⟨0, 0, p20.lo, p20.hi⟩
  let t5 : @* Fe256 := ⟨0, 0, 0, p21.lo⟩
  let t6 : @* Fe256 := ⟨0, 0, 0, p30.lo⟩
  feAdd256 (feAdd256 (feAdd256 (feAdd256 (feAdd256 (feAdd256 s0 t1) t2) t3) t4) t5) t6

@[secret]
private def feMul256High (a b : @& Fe256) : @* Fe256 :=
  let p00 := feMul64 a b 0 0; let p02 := feMul64 a b 0 2
  let p01 := feMul64 a b 0 1; let p03 := feMul64 a b 0 3
  let p10 := feMul64 a b 1 0; let p12 := feMul64 a b 1 2
  let p11 := feMul64 a b 1 1; let p20 := feMul64 a b 2 0
  let p21 := feMul64 a b 2 1; let p30 := feMul64 a b 3 0
  let p13 := feMul64 a b 1 3; let p33 := feMul64 a b 3 3
  let p22 := feMul64 a b 2 2; let p31 := feMul64 a b 3 1
  let p23 := feMul64 a b 2 3; let p32 := feMul64 a b 3 2
  let s0 : @* Fe256 := ⟨p00.lo, p00.hi, p02.lo, p02.hi⟩
  let t1 : @* Fe256 := ⟨0, p01.lo, p01.hi, p03.lo⟩
  let r1 := feAdd256Carry s0 t1
  let t2 : @* Fe256 := ⟨0, p10.lo, p10.hi, p12.lo⟩
  let r2 := feAdd256Carry r1.val t2
  let t3 : @* Fe256 := ⟨0, 0, p11.lo, p11.hi⟩
  let r3 := feAdd256Carry r2.val t3
  let t4 : @* Fe256 := ⟨0, 0, p20.lo, p20.hi⟩
  let r4 := feAdd256Carry r3.val t4
  let t5 : @* Fe256 := ⟨0, 0, 0, p21.lo⟩
  let r5 := feAdd256Carry r4.val t5
  let t6 : @* Fe256 := ⟨0, 0, 0, p30.lo⟩
  let r6 := feAdd256Carry r5.val t6
  let cLoSum := r1.carry + r2.carry + r3.carry + r4.carry + r5.carry + r6.carry
  let h0 : @* Fe256 := ⟨p13.lo, p13.hi, p33.lo, p33.hi⟩
  let h1 : @* Fe256 := ⟨p22.lo, p22.hi, 0, 0⟩
  let h2 : @* Fe256 := ⟨p31.lo, p31.hi, 0, 0⟩
  let h3 : @* Fe256 := ⟨p03.hi, p23.lo, p23.hi, 0⟩
  let h4 : @* Fe256 := ⟨p12.hi, p32.lo, p32.hi, 0⟩
  let h5 : @* Fe256 := ⟨p21.hi, 0, 0, 0⟩
  let h6 : @* Fe256 := ⟨p30.hi, 0, 0, 0⟩
  let h7 : @* Fe256 := ⟨cLoSum, 0, 0, 0⟩
  feAdd256 (feAdd256 (feAdd256 (feAdd256 (feAdd256 (feAdd256 (feAdd256 h0 h1) h2) h3) h4) h5) h6) h7

@[secret]
private def feMontMulWithMu256 (a b m mu256 : @& Fe256) : @* Fe256 :=
  let pLo := feMul256Low a b
  let pHi := feMul256High a b
  let q := feMul256Low pLo mu256
  let qmHi := feMul256High q m
  feMontFinal pHi qmHi m pLo

@[inline, secret] private def feAddP (a b : @& Fe256) : @* Fe256 :=
  let m := mkFeP (); feAddMod a b m
@[inline, secret] private def feSubP (a b : @& Fe256) : @* Fe256 :=
  let m := mkFeP (); feSubMod a b m
@[inline, secret] private def feMulP (a b : @& Fe256) : @* Fe256 :=
  let m := mkFeP (); let mu := mkMu256P (); feMontMulWithMu256 a b m mu
@[inline, secret] private def feSqrP (a : @& Fe256) : @* Fe256 :=
  let m := mkFeP (); let mu := mkMu256P (); feMontMulWithMu256 a a m mu

@[inline, secret] private def feAddN (a b : @& Fe256) : @* Fe256 :=
  let m := mkFeN (); feAddMod a b m
@[inline, secret] private def feMulN (a b : @& Fe256) : @* Fe256 :=
  let m := mkFeN (); let mu := mkMu256N (); feMontMulWithMu256 a b m mu

@[inline, secret] private def feToMontP (a : @& Fe256) : @* Fe256 :=
  let r2 := mkFeR2P (); feMulP a r2
@[inline, secret] private def feFromMontP (a : @& Fe256) : @* Fe256 :=
  let one : @* Fe256 := ⟨1, 0, 0, 0⟩
  feMulP a one

@[inline, secret] private def feToMontN (a : @& Fe256) : @* Fe256 :=
  let r2 := mkFeR2N (); feMulN a r2
@[inline, secret] private def feFromMontN (a : @& Fe256) : @* Fe256 :=
  let one : @* Fe256 := ⟨1, 0, 0, 0⟩
  feMulN a one

@[inline, secret]
private def rdSecU64Be (sb : @& SecretBuffer) (p : @pub USize) : UInt64 :=
  ((SecretBuffer.uget sb p).toUInt64 <<< 56) |||
  ((SecretBuffer.uget sb (p + 1)).toUInt64 <<< 48) |||
  ((SecretBuffer.uget sb (p + 2)).toUInt64 <<< 40) |||
  ((SecretBuffer.uget sb (p + 3)).toUInt64 <<< 32) |||
  ((SecretBuffer.uget sb (p + 4)).toUInt64 <<< 24) |||
  ((SecretBuffer.uget sb (p + 5)).toUInt64 <<< 16) |||
  ((SecretBuffer.uget sb (p + 6)).toUInt64 <<< 8)  |||
  (SecretBuffer.uget sb (p + 7)).toUInt64

/-- Loads a 32-byte big-endian secret scalar directly from `@& SecretBuffer` into `@* Fe256`. -/
@[noinline, secret scrub]
private def feFromSecretBuffer (sb : @& SecretBuffer) (off : @pub USize) : @* Fe256 :=
  ⟨rdSecU64Be sb (off + 24), rdSecU64Be sb (off + 16), rdSecU64Be sb (off + 8), rdSecU64Be sb off⟩

@[inline, secret]
private def wrSecU64Be (sb : @* SecretBuffer) (off : @pub USize) (w : UInt64) : @* SecretBuffer :=
  let sb := SecretBuffer.uset sb off (w >>> 56).toUInt8
  let sb := SecretBuffer.uset sb (off + 1) (w >>> 48).toUInt8
  let sb := SecretBuffer.uset sb (off + 2) (w >>> 40).toUInt8
  let sb := SecretBuffer.uset sb (off + 3) (w >>> 32).toUInt8
  let sb := SecretBuffer.uset sb (off + 4) (w >>> 24).toUInt8
  let sb := SecretBuffer.uset sb (off + 5) (w >>> 16).toUInt8
  let sb := SecretBuffer.uset sb (off + 6) (w >>> 8).toUInt8
  SecretBuffer.uset sb (off + 7) w.toUInt8

/-- Writes a 256-bit `@& Fe256` in big-endian directly into a 32-byte `@* SecretBuffer` (zero `declassify%`). -/
@[noinline, secret scrub]
private def feToSecretBuffer (a : @& Fe256) : @* SecretBuffer :=
  let sb := SecretBuffer.alloc 32
  let sb := wrSecU64Be sb 0  a.l3
  let sb := wrSecU64Be sb 8  a.l2
  let sb := wrSecU64Be sb 16 a.l1
  wrSecU64Be sb 24 a.l0

/-- Loads a PUBLIC 32-byte big-endian value (`pub65`, `digest32`, `sig64`) into `@* Fe256`. -/
private def feFromPublicBytesBe (ba : @& ByteArray) (off : Nat := 0) : @* Fe256 :=
  let rd64Be := fun (p : Nat) =>
    ((ba.get! p).toUInt64 <<< 56) ||| ((ba.get! (p + 1)).toUInt64 <<< 48) |||
    ((ba.get! (p + 2)).toUInt64 <<< 40) ||| ((ba.get! (p + 3)).toUInt64 <<< 32) |||
    ((ba.get! (p + 4)).toUInt64 <<< 24) ||| ((ba.get! (p + 5)).toUInt64 <<< 16) |||
    ((ba.get! (p + 6)).toUInt64 <<< 8)  ||| (ba.get! (p + 7)).toUInt64
  ⟨rd64Be (off + 24), rd64Be (off + 16), rd64Be (off + 8), rd64Be off⟩

/-- Serializes a PUBLIC output `Fe256` (`pub65`, `sig64`, `dh32`) to 32 big-endian bytes. -/
private def feToPublicBytesBe (a : @& Fe256) : ByteArray := Id.run do
  let ws := feToPublicWords a
  let mut out := ByteArray.emptyWithCapacity 32
  for w in [ws.w3, ws.w2, ws.w1, ws.w0] do
    for i in [:8] do
      out := out.push ((w >>> ((7 - i) * 8).toUInt64).toUInt8)
  return out

@[secret]
private def fePowModLoop (base acc : @& Fe256) (exp : @& @pub Vault.Words4) (m mu256 : @& Fe256) (bit : @pub Nat) : @* Fe256 :=
  let acc' := feMontMulWithMu256 acc acc m mu256
  let acc'' :=
    let limb : @pub UInt64 := match bit / 64 with | 0 => exp.w0 | 1 => exp.w1 | 2 => exp.w2 | _ => exp.w3
    if ((limb >>> (bit % 64).toUInt64) &&& 1) != 0 then
      feMontMulWithMu256 acc' base m mu256
    else
      acc'
  match bit with
  | 0 => acc''
  | b + 1 => fePowModLoop base acc'' exp m mu256 b

/-- Constant-time modular inversion `x^(-1) mod p` (Montgomery domain) via Fermat `x^(p-2)`. -/
@[secret]
private def feInvMontP (x : @& Fe256) : @* Fe256 :=
  let expPMinus2 : @pub Vault.Words4 := ⟨pLimb0 - 2, pLimb1, pLimb2, pLimb3⟩
  let one := mkFeOneP ()
  let m := mkFeP ()
  let mu := mkMu256P ()
  fePowModLoop x one expPMinus2 m mu 255

/-- Constant-time modular inversion `x^(-1) mod n` (Montgomery domain) via Fermat `x^(n-2)`. -/
@[secret]
private def feInvMontN (x : @& Fe256) : @* Fe256 :=
  let expNMinus2 : @pub Vault.Words4 := ⟨nLimb0 - 2, nLimb1, nLimb2, nLimb3⟩
  let one := mkFeOneN ()
  let m := mkFeN ()
  let mu := mkMu256N ()
  fePowModLoop x one expNMinus2 m mu 255

/-! ### Complete Projective P-256 Point Arithmetic (Renes–Costello–Batina 2015, Alg. 4) -/

@[secret]
structure ProjPoint where
  x : Fe256
  y : Fe256
  z : Fe256

@[secret]
private def mkProjInf (_ : @pub Unit := ()) : @* ProjPoint :=
  let z0 : @* Fe256 := ⟨0, 0, 0, 0⟩
  let z1 := cloneFe z0
  ⟨z0, mkFeOneP (), z1⟩

@[secret]
private def mkProjG (_ : @pub Unit := ()) : @* ProjPoint :=
  ⟨mkFeGxP (), mkFeGyP (), mkFeOneP ()⟩

@[secret]
private def cloneProj (p : @& ProjPoint) : @* ProjPoint :=
  ⟨cloneFe p.x, cloneFe p.y, cloneFe p.z⟩

/-- Complete projective point addition on NIST P-256 (`a = -3`, Renes–Costello–Batina 2015 Alg. 4).
    Handles `P = O`, `Q = O`, `P = Q`, `P = -Q` identically with zero branches and zero `declassify%`. -/
@[secret]
private def pointAdd (p1 p2 : @& ProjPoint) : @* ProjPoint :=
  let bp := mkFeBP ()
  let t0 := feMulP p1.x p2.x
  let t1 := feMulP p1.y p2.y
  let t2 := feMulP p1.z p2.z
  let t3 := feAddP p1.x p1.y
  let t4 := feAddP p2.x p2.y
  let t3 := feMulP t3 t4
  let t4 := feAddP t0 t1
  let t3 := feSubP t3 t4
  let t4 := feAddP p1.y p1.z
  let x3 := feAddP p2.y p2.z
  let t4 := feMulP t4 x3
  let x3 := feAddP t1 t2
  let t4 := feSubP t4 x3
  let x3 := feAddP p1.x p1.z
  let y3 := feAddP p2.x p2.z
  let x3 := feMulP x3 y3
  let y3 := feAddP t0 t2
  let y3 := feSubP x3 y3
  let z3 := feMulP bp t2
  let x3 := feSubP y3 z3
  let z3 := feAddP x3 x3
  let x3 := feAddP x3 z3
  let z3 := feSubP t1 x3
  let x3 := feAddP t1 x3
  let y3 := feMulP bp y3
  let t1 := feAddP t2 t2
  let t2 := feAddP t1 t2
  let y3 := feSubP y3 t2
  let y3 := feSubP y3 t0
  let t1 := feAddP y3 y3
  let y3 := feAddP t1 y3
  let t1 := feAddP t0 t0
  let t0 := feAddP t1 t0
  let t0 := feSubP t0 t2
  let t1 := feMulP t4 y3
  let t2 := feMulP t0 y3
  let y3 := feMulP x3 z3
  let y3 := feAddP y3 t2
  let x3 := feMulP t3 x3
  let x3 := feSubP x3 t1
  let z3 := feMulP t4 z3
  let t1 := feMulP t3 t0
  let z3 := feAddP z3 t1
  ⟨x3, y3, z3⟩

@[secret]
private def pointCselectBit (k : @& Fe256) (bitIdx : @pub UInt64) (a b : @& ProjPoint) : @* ProjPoint :=
  ⟨feCselectBit k bitIdx a.x b.x,
   feCselectBit k bitIdx a.y b.y,
   feCselectBit k bitIdx a.z b.z⟩

@[secret]
private def pointMulLoop (k : @& Fe256) (r0 r1 : @& ProjPoint) (bit : @pub Nat) : @* ProjPoint :=
  let sum := pointAdd r0 r1
  let d0  := pointAdd r0 r0
  let d1  := pointAdd r1 r1
  let r0' := pointCselectBit k bit.toUInt64 sum d0
  let r1' := pointCselectBit k bit.toUInt64 d1 sum
  match bit with
  | 0 => r0'
  | b + 1 => pointMulLoop k r0' r1' b

/-- Constant-time 256-bit scalar multiplication `k * P` via complete-addition Montgomery ladder. -/
@[secret]
private def pointMul (k : @& Fe256) (base : @& ProjPoint) : @* ProjPoint :=
  let inf := mkProjInf ()
  let r1 := cloneProj base
  pointMulLoop k inf r1 255

/-- Validates uncompressed SEC1 `pub65` (`0x04 || x || y`), verifies `0 <= x, y < p`,
    `y^2 ≡ x^3 - 3x + b (mod p)`, and converts to Montgomery projective point. -/
private def parsePub65ToProj (pub65 : @& ByteArray) : Option (@* ProjPoint) :=
  if pub65.size != 65 || pub65.get! 0 != 0x04 then none
  else
    let x := feFromPublicBytesBe pub65 1
    let y := feFromPublicBytesBe pub65 33
    let fp := mkFeP ()
    if feLtKernel x fp != 1 || feLtKernel y fp != 1 then none
    else
      let xm := feToMontP x
      let ym := feToMontP y
      let lhs := feSqrP ym
      let x2 := feSqrP xm
      let x3 := feMulP x2 xm
      let threeX := feAddP (feAddP xm xm) xm
      let rhs := feAddP (feSubP x3 threeX) (mkFeBP ())
      if feEqKernel lhs rhs != 1 then none
      else some ⟨xm, ym, mkFeOneP ()⟩

/-- Converts non-infinity projective point to `(pub65, x32)`. -/
private def projToSec1AndX (pt : @& ProjPoint) : Option (ByteArray × ByteArray) :=
  if feIsZeroKernel pt.z == 1 then none
  else Id.run do
    let zi := feInvMontP pt.z
    let xm := feMulP pt.x zi
    let ym := feMulP pt.y zi
    let x := feFromMontP xm
    let y := feFromMontP ym
    let xBytes := feToPublicBytesBe x
    let yBytes := feToPublicBytesBe y
    let mut pub := ByteArray.emptyWithCapacity 65
    pub := pub.push 0x04
    for i in [:32] do pub := pub.push (xBytes.get! i)
    for i in [:32] do pub := pub.push (yBytes.get! i)
    return some (pub, xBytes)

/-- Validates scalar `d` (`1 <= d < n`). -/
@[secret]
private def isValidScalar (d : @& Fe256) : Bool :=
  let fn := mkFeN ()
  feIsZeroKernel d == 0 && feLtKernel d fn == 1

/-- Pure P-256 public key derivation `d * G -> pub65` taking `@& SecretBuffer` private key. -/
def p256PublicKeySecret (priv : @& SecretBuffer) : Option ByteArray :=
  if (SecretBuffer.size priv).toNat != 32 then none
  else
    let d := feFromSecretBuffer priv 0
    if !isValidScalar d then none
    else
      let g := mkProjG ()
      let pt := pointMul d g
      match projToSec1AndX pt with
      | some (pub65, _) => some pub65
      | none => none

/-- Pure P-256 ECDH (`d * peerPub65 -> dh32`) taking `@& SecretBuffer` private key. -/
def p256AgreeSecret (priv : @& SecretBuffer) (peerPub65 : @& ByteArray) : Option ByteArray :=
  if (SecretBuffer.size priv).toNat != 32 then none
  else
    let d := feFromSecretBuffer priv 0
    if !isValidScalar d then none
    else
      match parsePub65ToProj peerPub65 with
      | none => none
      | some peerPt =>
        let sharedPt := pointMul d peerPt
        match projToSec1AndX sharedPt with
        | some (_, dh32) => some dh32
        | none => none

@[secret]
private def buildRfc6979Input (v : @& SecretBuffer) (sep : @pub UInt8)
    (priv hBuf : @& SecretBuffer) (extra32 : @& @pub ByteArray) : @* SecretBuffer :=
  let tot : @pub Nat := 32 + 1 + 32 + 32 + extra32.size
  let b := SecretBuffer.alloc tot.toUSize
  let b := AeadKdf.copySecRange v 0 b 0 32
  let b := SecretBuffer.uset b 32 sep
  let b := AeadKdf.copySecRange priv 0 b 33 32
  let b := AeadKdf.copySecRange hBuf 0 b 65 32
  AeadKdf.copyBytesToSecAt extra32 0 b 97 extra32.size

/-- RFC 6979 Section 3.2 nonce search loop strictly in `@* SecretBuffer` / `@* Fe256`.
    Wipes old `K`, `V`, and intermediate HMAC buffers at every step. -/
@[secret]
private def rfc6979LoopSecret (kAcc vAcc : @* SecretBuffer) : @pub Nat → @* Fe256
  | 0 =>
    let _ := SecretBuffer.wipe kAcc
    let _ := SecretBuffer.wipe vAcc
    ⟨1, 0, 0, 0⟩
  | f + 1 =>
    let vNext := AeadKdf.hmacSha256Secret kAcc vAcc
    let cand := feFromSecretBuffer vNext 0
    if isValidScalar cand then
      let _ := SecretBuffer.wipe vNext
      let _ := SecretBuffer.wipe kAcc
      let _ := SecretBuffer.wipe vAcc
      cand
    else
      let inp0 := AeadKdf.copySecRange vNext 0 (SecretBuffer.alloc 33) 0 32
      let inp1 := SecretBuffer.uset inp0 32 0x00
      let kNext := AeadKdf.hmacSha256Secret kAcc inp1
      let _ := SecretBuffer.wipe inp1
      let _ := SecretBuffer.wipe kAcc
      let _ := SecretBuffer.wipe vAcc
      let vNext2 := AeadKdf.hmacSha256Secret kNext vNext
      let _ := SecretBuffer.wipe vNext
      rfc6979LoopSecret kNext vNext2 f

/-- RFC 6979 Section 2.3.2 `bits2octets` reduction (`mod n`) + Section 3.2 deterministic nonce `k`,
    with optional RFC 6979 Section 3.6 additional entropy `extra32`.
    All signing key material, `K`, `V`, and the resulting nonce `k` remain strictly inside
    `@[secret]` / `@* SecretBuffer` (zero plain `ByteArray` secret state). -/
private def rfc6979NonceSecret (priv : @& SecretBuffer) (digest32 extra32 : @& ByteArray) : @* Fe256 :=
  let hRed := feReduceModN (feFromPublicBytesBe digest32 0)
  let hBuf := feToSecretBuffer hRed
  let v0 := AeadKdf.secretBufFill 32 0x01
  let k0 := AeadKdf.secretBufFill 32 0x00
  let in1 := buildRfc6979Input v0 0x00 priv hBuf extra32
  let k1 := AeadKdf.hmacSha256Secret k0 in1
  let _ := SecretBuffer.wipe in1
  let _ := SecretBuffer.wipe k0
  let v1 := AeadKdf.hmacSha256Secret k1 v0
  let _ := SecretBuffer.wipe v0
  let in2 := buildRfc6979Input v1 0x01 priv hBuf extra32
  let _ := SecretBuffer.wipe hBuf
  let k2 := AeadKdf.hmacSha256Secret k1 in2
  let _ := SecretBuffer.wipe in2
  let _ := SecretBuffer.wipe k1
  let v2 := AeadKdf.hmacSha256Secret k2 v1
  let _ := SecretBuffer.wipe v1
  rfc6979LoopSecret k2 v2 1000

/-- Pure P-256 ECDSA signature over `digest32` taking `@& SecretBuffer` signing key and returning
    raw 64-byte `r || s`. All signing key and RFC 6979 state stay strictly under `@[secret]`. -/
def p256SignDigestSecret (priv : @& SecretBuffer) (digest32 : @& ByteArray)
    (extra32 : @& ByteArray := ByteArray.emptyWithCapacity 0) : Option ByteArray :=
  if (SecretBuffer.size priv).toNat != 32 || digest32.size != 32 then none
  else
    let d := feFromSecretBuffer priv 0
    if !isValidScalar d then none
    else
      let k := rfc6979NonceSecret priv digest32 extra32
      let g := mkProjG ()
      let rPt := pointMul k g
      match projToSec1AndX rPt with
      | none => none
      | some (_, rxBytes) =>
        let r := feReduceModN (feFromPublicBytesBe rxBytes 0)
        if feIsZeroKernel r == 1 then none
        else
          let z := feReduceModN (feFromPublicBytesBe digest32 0)
          let km := feToMontN k
          let kInvM := feInvMontN km
          let rm := feToMontN r
          let dm := feToMontN d
          let zm := feToMontN z
          let rdm := feMulN rm dm
          let numM := feAddN zm rdm
          let sm := feMulN kInvM numM
          let s := feFromMontN sm
          if feIsZeroKernel s == 1 then none
          else Id.run do
            let rBytes := feToPublicBytesBe r
            let sBytes := feToPublicBytesBe s
            let mut sig := ByteArray.emptyWithCapacity 64
            for i in [:32] do sig := sig.push (rBytes.get! i)
            for i in [:32] do sig := sig.push (sBytes.get! i)
            return some sig

/-- Pure P-256 ECDSA signature verification over `digest32`, `sig64` (`r || s`), and `pub65`. -/
def p256VerifyDigest (pub65 digest32 sig64 : @& ByteArray) : Bool :=
  if sig64.size != 64 || digest32.size != 32 then false
  else
    match parsePub65ToProj pub65 with
    | none => false
    | some qPt =>
      let r := feFromPublicBytesBe sig64 0
      let s := feFromPublicBytesBe sig64 32
      if !isValidScalar r || !isValidScalar s then false
      else
        let z := feReduceModN (feFromPublicBytesBe digest32 0)
        let sm := feToMontN s
        let w := feInvMontN sm
        let zm := feToMontN z
        let rm := feToMontN r
        let u1 := feFromMontN (feMulN zm w)
        let u2 := feFromMontN (feMulN rm w)
        let g := mkProjG ()
        let p1 := pointMul u1 g
        let p2 := pointMul u2 qPt
        let sumPt := pointAdd p1 p2
        match projToSec1AndX sumPt with
        | none => false
        | some (_, rxBytes) =>
          let v := feReduceModN (feFromPublicBytesBe rxBytes 0)
          feEqKernel v r == 1

@[secret]
private partial def genScalarSecretLoop (attempt : @pub Nat) (curSeed : @* SecretBuffer) : @* SecretBuffer :=
  let inp := SecretBuffer.uset (AeadKdf.copySecRange curSeed 0 (SecretBuffer.alloc 33) 0 32) 32 attempt.toUInt8
  let cand := AeadKdf.sha256Secret inp
  let _ := SecretBuffer.wipe inp
  let _ := SecretBuffer.wipe curSeed
  let fe := feFromSecretBuffer cand 0
  if isValidScalar fe then cand
  else genScalarSecretLoop (attempt + 1) cand

/-- SHA-256/BLAKE3-DRBG scalar generation `d ∈ [1, n-1]` seeded with `SecElem.seedBlake3Drbg`
    (hardware ST54L TRNG when available), returning `d` strictly inside `@* SecretBuffer`. -/
private def generateP256ScalarSecret (cfg : BackendConfig) (appId keyId : String) : BaseIO (@* SecretBuffer) := do
  let ctr ← cfg.drbgCtrRef.get
  cfg.drbgCtrRef.set (ctr + 1)
  let salt := ctr ^^^ Hal.fnv1a64Bytes (appId ++ ":" ++ keyId).toUTF8
  let (_, seed32) ← SecElem.seedBlake3Drbg cfg.isQemuVirt salt
  let seedBuf := AeadKdf.secretBufOfBytes seed32
  return genScalarSecretLoop 0 seedBuf

/-! ## 4. Tier 2: Trusty KeyMint 3.0 (`com.android.trusty.keymaster`, `message_version=4`) Client -/

def keymintPortName : String := "com.android.trusty.keymaster"

abbrev kmRespBit : UInt32 := 1
abbrev kmStopBit : UInt32 := 2
abbrev kmShift   : UInt32 := 2

-- Trusty Keymaster / KeyMint IPC commands (`trusty/app/keymaster/ipc/keymaster_ipc.h`)
abbrev kmCmdGenerateKey     : UInt32 := (0  <<< kmShift)
abbrev kmCmdBeginOp         : UInt32 := (1  <<< kmShift)
abbrev kmCmdUpdateOp        : UInt32 := (2  <<< kmShift)
abbrev kmCmdFinishOp        : UInt32 := (3  <<< kmShift)
abbrev kmCmdAbortOp         : UInt32 := (4  <<< kmShift)
abbrev kmCmdExportKey       : UInt32 := (6  <<< kmShift)
abbrev kmCmdGetVersion      : UInt32 := (7  <<< kmShift)
abbrev kmCmdAddRngEntropy   : UInt32 := (8  <<< kmShift)
abbrev kmCmdConfigure       : UInt32 := (18 <<< kmShift)
abbrev kmCmdDeleteKey       : UInt32 := (22 <<< kmShift)
abbrev kmCmdGetVersion2     : UInt32 := (28 <<< kmShift)

-- Keymaster / KeyMint Authorization Tags (`hardware/libhardware/include_all/hardware/keymaster_defs.h`)
abbrev kmTagPurpose          : UInt32 := 0x20000001 -- KM_ENUM_REP | 1
abbrev kmTagAlgorithm        : UInt32 := 0x10000002 -- KM_ENUM | 2
abbrev kmTagKeySize          : UInt32 := 0x30000003 -- KM_UINT | 3
abbrev kmTagDigest           : UInt32 := 0x20000005 -- KM_ENUM_REP | 5
abbrev kmTagEcCurve          : UInt32 := 0x1000000A -- KM_ENUM | 10
abbrev kmTagNoAuthRequired   : UInt32 := 0x700001F7 -- KM_BOOL | 503 (1-byte value!)
abbrev kmTagUserAuthType     : UInt32 := 0x100001F8 -- KM_ENUM | 504
abbrev kmTagAppId            : UInt32 := 0x90000259 -- KM_BYTES | 601
abbrev kmTagCreationDatetime : UInt32 := 0x600002BD -- KM_DATE | 701 (8-byte ms epoch)
abbrev kmTagCertNotBefore    : UInt32 := 0x600003F0 -- KM_DATE | 1008 (required for KeyMint cert gen)
abbrev kmTagCertNotAfter     : UInt32 := 0x600003F1 -- KM_DATE | 1009 (required for KeyMint cert gen)

abbrev kmPurposeSign        : UInt32 := 2
abbrev kmPurposeAgreeKey    : UInt32 := 6
abbrev kmAlgEc              : UInt32 := 3
abbrev kmCurveP256          : UInt32 := 1
abbrev kmDigestNone         : UInt32 := 0
abbrev kmDigestSha256       : UInt32 := 4
abbrev kmKeyFormatX509      : UInt32 := 0
abbrev kmUserAuthAny        : UInt32 := 3

-- Keymaster / KeyMint signed 32-bit error codes (`keymaster_error_t`)
abbrev kmErrOk                     : UInt32 := 0
abbrev kmErrIncompatiblePurpose    : UInt32 := 0xFFFFFFFD -- -3
abbrev kmErrKeymasterNotConfigured : UInt32 := 0xFFFFFFC0 -- -64

-- Default KeyMint 3.0 `KM_CONFIGURE` OS version/patchlevel & cert validity dates (ms since epoch)
abbrev kmDefaultOsVersion     : UInt32 := 150000
abbrev kmDefaultOsPatchlevel  : UInt32 := 202501
abbrev kmDefaultCreationMs    : UInt64 := 1735689600000 -- 2025-01-01T00:00:00Z
abbrev kmDefaultCertNotBefore : UInt64 := 0             -- 1970-01-01T00:00:00Z
abbrev kmDefaultCertNotAfter  : UInt64 := 4102444800000 -- 2100-01-01T00:00:00Z

/-- Standard 26-byte ASN.1 DER `SubjectPublicKeyInfo` prefix for uncompressed NIST P-256 (`prime256v1`).
    Followed immediately by 65-byte SEC1 `0x04 || x32 || y32` -> 91 bytes total. -/
def p256SpkiPrefix26 : ByteArray := ByteArray.mk #[
  0x30, 0x59, 0x30, 0x13,
  0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01,
  0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07,
  0x03, 0x42, 0x00
]

/-- Typed AOSP Keymaster/KeyMint `keymaster_key_param_t` for wire serialization. -/
inductive KmParam where
  | u32   (tag : UInt32) (v : UInt32)
  | u64   (tag : UInt32) (v : UInt64)
  | bool  (tag : UInt32) (v : Bool := true)
  | bytes (tag : UInt32) (v : ByteArray)

def fmtSignedU32 (v : UInt32) : String :=
  if v >= 0x80000000 then "-" ++ Nat.repr ((0 - v).toNat)
  else Nat.repr v.toNat

private def pushU32Le (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushU64Le (b : ByteArray) (v : UInt64) : ByteArray :=
  pushU32Le (pushU32Le b v.toUInt32) (v >>> 32).toUInt32

private def pushBytes (b : ByteArray) (src : @& ByteArray) : ByteArray := Id.run do
  let mut out := b
  for i in [:src.size] do out := out.push (src.get! i)
  return out

private def pushBlobU32 (b : ByteArray) (blob : @& ByteArray) : ByteArray :=
  pushBytes (pushU32Le b blob.size.toUInt32) blob

private def takeBlobU32 (b : @& ByteArray) (off : Nat) : Option (ByteArray × Nat) :=
  if off + 4 > b.size then none
  else
    let n := (SiloPlatform.read32Le b off).toNat
    if off + 4 + n > b.size then none
    else
      let out := Id.run do
        let mut a := ByteArray.emptyWithCapacity n
        for i in [:n] do a := a.push (b.get! (off + 4 + i))
        return a
      some (out, off + 4 + n)

/-- Serializes a Keymaster/KeyMint `AuthorizationSet` matching AOSP `authorization_set.cpp`:
    `indirect_data_size (u32) || indirect_data || elems_count (u32) || elems_size (u32) || elems`.
    `KM_BOOL` tags serialize as `tag (4B) + uint8_t (1B)`; `KM_DATE`/`KM_ULONG` as `tag (4B) + u64 (8B)`;
    `KM_ENUM`/`KM_UINT` as `tag (4B) + u32 (4B)`; `KM_BYTES`/`KM_BIGNUM` as `tag (4B) + len (4B) + off (4B)`. -/
def serializeAuthSet (params : List KmParam) : ByteArray := Id.run do
  let mut indirect := ByteArray.emptyWithCapacity 64
  let mut elems := ByteArray.emptyWithCapacity 160
  let mut cnt : Nat := 0
  for p in params do
    match p with
    | .u32 tag v =>
      elems := pushU32Le (pushU32Le elems tag) v
    | .u64 tag v =>
      elems := pushU64Le (pushU32Le elems tag) v
    | .bool tag v =>
      elems := (pushU32Le elems tag).push (if v then 1 else 0)
    | .bytes tag ba =>
      let off := indirect.size.toUInt32
      for i in [:ba.size] do indirect := indirect.push (ba.get! i)
      elems := pushU32Le (pushU32Le (pushU32Le elems tag) ba.size.toUInt32) off
    cnt := cnt + 1
  let mut out := pushBlobU32 (ByteArray.emptyWithCapacity (12 + indirect.size + elems.size)) indirect
  out := pushU32Le out cnt.toUInt32
  out := pushU32Le out elems.size.toUInt32
  for i in [:elems.size] do out := out.push (elems.get! i)
  return out

/-- Builds a Trusty Keymaster/KeyMint IPC request message (`keymaster_message`: `u32 cmd || payload`).
    Per AOSP `trusty_keymaster_ipc.cpp`, `KEYMASTER_STOP_BIT` is set only by the TA on responses. -/
def buildKmMsg (cmd : UInt32) (payload : @& ByteArray) : ByteArray :=
  pushBytes (pushU32Le (ByteArray.emptyWithCapacity (4 + payload.size)) cmd) payload

/-- Builds `KM_CONFIGURE` (`ConfigureRequest`: `u32 os_version || u32 os_patchlevel`). -/
def buildKmConfigureReq (osVersion : UInt32 := kmDefaultOsVersion)
    (osPatchlevel : UInt32 := kmDefaultOsPatchlevel) : ByteArray :=
  buildKmMsg kmCmdConfigure (pushU32Le (pushU32Le (ByteArray.emptyWithCapacity 8) osVersion) osPatchlevel)

/-- Builds `KM_GENERATE_KEY` (`GenerateKeyRequest`, `message_version = 4`):
    `key_description || attestation_signing_key_blob(empty) || attest_key_params(empty) || issuer_subject(empty)`. -/
def buildKmGenerateKeyReq (appId : String) (access : Access) (purpose : KeyPurpose)
    (msgVersion : UInt32 := 4) : ByteArray :=
  let purposeParams : List KmParam :=
    match purpose with
    | .agree =>
      [.u32 kmTagPurpose kmPurposeAgreeKey]
    | .sign =>
      [.u32 kmTagPurpose kmPurposeSign,
       .u32 kmTagDigest kmDigestNone,
       .u32 kmTagDigest kmDigestSha256]
    | .agreeAndSign =>
      [.u32 kmTagPurpose kmPurposeSign,
       .u32 kmTagPurpose kmPurposeAgreeKey,
       .u32 kmTagDigest kmDigestNone,
       .u32 kmTagDigest kmDigestSha256]
  let authParam : KmParam :=
    match access with
    | .unlocked     => .bool kmTagNoAuthRequired true
    | .userPresence => .u32 kmTagUserAuthType kmUserAuthAny
  let keyDesc := serializeAuthSet (
    purposeParams ++
    [.u32 kmTagAlgorithm kmAlgEc,
     .u32 kmTagKeySize 256,
     .u32 kmTagEcCurve kmCurveP256,
     authParam,
     .u64 kmTagCreationDatetime kmDefaultCreationMs,
     .u64 kmTagCertNotBefore kmDefaultCertNotBefore,
     .u64 kmTagCertNotAfter kmDefaultCertNotAfter,
     .bytes kmTagAppId appId.toUTF8]
  )
  let payload :=
    if msgVersion >= 4 then
      let emptyBlob := ByteArray.emptyWithCapacity 0
      let emptyAuth := serializeAuthSet []
      pushBlobU32 (pushBytes (pushBlobU32 keyDesc emptyBlob) emptyAuth) emptyBlob
    else
      keyDesc
  buildKmMsg kmCmdGenerateKey payload

/-- Builds `KM_EXPORT_KEY` (`ExportKeyRequest`, AOSP `android_keymaster_messages.cpp:650-654`):
    `additional_params (AuthorizationSet) || key_format (u32) || key_blob (u32 len + bytes)`. -/
def buildKmExportKeyReq (appId : String) (keyBlob : @& ByteArray) : ByteArray :=
  let addParams := serializeAuthSet [.bytes kmTagAppId appId.toUTF8]
  let payload := pushBlobU32 (pushU32Le addParams kmKeyFormatX509) keyBlob
  buildKmMsg kmCmdExportKey payload

/-- Builds `KM_BEGIN_OPERATION` (`BeginOperationRequest`, AOSP `android_keymaster_messages.cpp:421-425`):
    `purpose (u32) || key_blob (u32 len + bytes) || additional_params (AuthorizationSet inline)`. -/
def buildKmBeginOpReq (appId : String) (purpose : UInt32) (digest? : Option UInt32)
    (keyBlob : @& ByteArray) : ByteArray :=
  let digestParams : List KmParam :=
    match digest? with
    | some d => [.u32 kmTagDigest d]
    | none   => []
  let addParams := serializeAuthSet (digestParams ++ [.bytes kmTagAppId appId.toUTF8])
  let payload := pushBytes (pushBlobU32 (pushU32Le (ByteArray.emptyWithCapacity (64 + keyBlob.size)) purpose) keyBlob) addParams
  buildKmMsg kmCmdBeginOp payload

/-- Builds `KM_UPDATE_OPERATION` (`UpdateOperationRequest`, AOSP `android_keymaster_messages.cpp:459-464`):
    `op_handle (u64) || input (u32 len + bytes) || additional_params (AuthorizationSet inline)`. -/
def buildKmUpdateOpReq (opHandle : UInt64) (inputData : @& ByteArray) : ByteArray :=
  let emptyAuth := serializeAuthSet []
  let payload := pushBytes (pushBlobU32 (pushU64Le (ByteArray.emptyWithCapacity (32 + inputData.size)) opHandle) inputData) emptyAuth
  buildKmMsg kmCmdUpdateOp payload

/-- Builds `KM_FINISH_OPERATION` (`FinishOperationRequest`, `message_version >= 3`,
    AOSP `android_keymaster_messages.cpp:530-536`):
    `op_handle (u64) || signature (u32 len + bytes) || additional_params (AuthorizationSet inline) || input (u32 len + bytes)`. -/
def buildKmFinishOpReq (opHandle : UInt64) (inputData : @& ByteArray)
    (signature : @& ByteArray := ByteArray.emptyWithCapacity 0) : ByteArray :=
  let emptyAuth := serializeAuthSet []
  let p0 := pushU64Le (ByteArray.emptyWithCapacity (32 + signature.size + inputData.size)) opHandle
  let p1 := pushBlobU32 p0 signature
  let p2 := pushBytes p1 emptyAuth
  let p3 := pushBlobU32 p2 inputData
  buildKmMsg kmCmdFinishOp p3

/-- Builds `KM_ABORT_OPERATION` (`AbortOperationRequest`: `op_handle (u64)`). -/
def buildKmAbortOpReq (opHandle : UInt64) : ByteArray :=
  buildKmMsg kmCmdAbortOp (pushU64Le (ByteArray.emptyWithCapacity 8) opHandle)

/-- Builds `KM_DELETE_KEY` (`DeleteKeyRequest`: `key_blob (u32 len + bytes)`, cmd `22 << 2`). -/
def buildKmDeleteKeyReq (keyBlob : @& ByteArray) : ByteArray :=
  buildKmMsg kmCmdDeleteKey (pushBlobU32 (ByteArray.emptyWithCapacity (4 + keyBlob.size)) keyBlob)

/-- Parses Keymaster/KeyMint response header + signed `int32_t` error code.
    Returns `.ok body` on `KM_ERROR_OK`, or `.error (errCode?, diagText)` on mismatch/error. -/
def parseKmRspStatus (expectedCmd : UInt32) (rsp : @& ByteArray) :
    Except (Option UInt32 × String) ByteArray :=
  if rsp.size < 8 then
    .error (none, "short=" ++ Nat.repr rsp.size)
  else
    let hdr := SiloPlatform.read32Le rsp 0
    let err := SiloPlatform.read32Le rsp 4
    let expectHdr := expectedCmd ||| kmRespBit
    if (hdr &&& (kmStopBit ^^^ 0xFFFFFFFF)) != expectHdr then
      .error (none, "hdr=" ++ Console.hex64Str hdr.toUInt64)
    else if err != 0 then
      .error (some err, "kmErr=" ++ fmtSignedU32 err)
    else
      let out := Id.run do
        let mut a := ByteArray.emptyWithCapacity (rsp.size - 8)
        for i in [8:rsp.size] do a := a.push (rsp.get! i)
        return a
      .ok out

private def parseKmRsp (expectedCmd : UInt32) (rsp : @& ByteArray) : Option ByteArray :=
  match parseKmRspStatus expectedCmd rsp with
  | .ok body => some body
  | .error _ => none

/-- Encodes uncompressed 65-byte SEC1 P-256 public key (`0x04 || x32 || y32`) into a 91-byte
    ASN.1 DER `SubjectPublicKeyInfo` (required by KeyMint 3.0 `KM_PURPOSE_AGREE_KEY`). -/
def encodeP256Pub65ToSpki (pub65 : @& ByteArray) : Option ByteArray :=
  if pub65.size != 65 || pub65.get! 0 != 0x04 then none
  else some (pushBytes (pushBytes (ByteArray.emptyWithCapacity 91) p256SpkiPrefix26) pub65)

private def matchBytesAt (haystack needle : @& ByteArray) (off : Nat) : Bool :=
  if off + needle.size > haystack.size then false
  else Id.run do
    for i in [:needle.size] do
      if haystack.get! (off + i) != needle.get! i then return false
    return true

/-- Extracts uncompressed 65-byte SEC1 P-256 point (`0x04 || x || y`) from 91-byte X.509 SPKI DER,
    raw 65B, or an X.509 certificate / KeyMint `GenerateKeyResponse` containing the P-256 SPKI. -/
def extractP256Pub65FromSpki (der : @& ByteArray) : Option ByteArray :=
  if der.size == 65 && der.get! 0 == 0x04 then some der
  else if der.size == 91 && matchBytesAt der p256SpkiPrefix26 0 && der.get! 26 == 0x04 then
    let out := Id.run do
      let mut a := ByteArray.emptyWithCapacity 65
      for i in [:65] do a := a.push (der.get! (26 + i))
      return a
    some out
  else if der.size >= 68 then
    let tailOff := der.size - 65
    if der.get! (tailOff - 3) == 0x03 && der.get! (tailOff - 2) == 0x42 &&
       der.get! (tailOff - 1) == 0x00 && der.get! tailOff == 0x04 then
      let out := Id.run do
        let mut a := ByteArray.emptyWithCapacity 65
        for i in [:65] do a := a.push (der.get! (tailOff + i))
        return a
      some out
    else Id.run do
      -- Scan for embedded 91-byte P-256 SPKI inside an X.509 certificate chain
      let limit := if der.size >= 91 then der.size - 91 + 1 else 0
      for off in [:limit] do
        if matchBytesAt der p256SpkiPrefix26 off && der.get! (off + 26) == 0x04 then
          let mut a := ByteArray.emptyWithCapacity 65
          for i in [:65] do a := a.push (der.get! (off + 26 + i))
          if (parsePub65ToProj a).isSome then
            return some a
      return none
  else none

/-- Converts ASN.1 DER ECDSA `(r, s)` sequence to raw 64-byte `r || s`, or passes through raw 64B. -/
def derSigToRaw64 (sig : @& ByteArray) : Option ByteArray := Id.run do
  if sig.size == 64 then return some sig
  if sig.size < 8 || sig.get! 0 != 0x30 then return none
  let mut pos : Nat := 2
  if (sig.get! 1 &&& 0x80) != 0 then
    pos := 2 + (sig.get! 1 &&& 0x7F).toNat
  if pos + 2 > sig.size || sig.get! pos != 0x02 then return none
  let rLen := (sig.get! (pos + 1)).toNat
  let rOff := pos + 2
  if rOff + rLen + 2 > sig.size then return none
  let sPos := rOff + rLen
  if sig.get! sPos != 0x02 then return none
  let sLen := (sig.get! (sPos + 1)).toNat
  let sOff := sPos + 2
  if sOff + sLen > sig.size then return none
  let mut out := ByteArray.emptyWithCapacity 64
  let copyInt32 := fun (dst : ByteArray) (srcOff srcLen : Nat) => Id.run do
    let mut a := dst
    let mut off := srcOff
    let mut len := srcLen
    while len > 32 && sig.get! off == 0 do
      off := off + 1
      len := len - 1
    if len > 32 then return (false, a)
    for _ in [:32 - len] do a := a.push 0
    for i in [:len] do a := a.push (sig.get! (off + i))
    return (true, a)
  let (okR, out1) := copyInt32 out rOff rLen
  if !okR then return none
  let (okS, out2) := copyInt32 out1 sOff sLen
  if !okS then return none
  return some out2

private def recordKmDiag (cfg : BackendConfig) (msg : String) : BaseIO Unit := do
  match cfg.diagRef? with
  | none => pure ()
  | some r =>
    let cur ← r.get
    if cur.isEmpty then r.set msg
    else if cur.length < 180 then r.set (cur ++ ";" ++ msg)
    else pure ()

/-- Probes Trusty KeyMint (`com.android.trusty.keymaster`) version handshake (`KM_GET_VERSION_2` -> `KM_GET_VERSION`).
    Returns `none` on QEMU or if TIPC port is unavailable. -/
def kmHandshake (cfg : BackendConfig) : BaseIO (Option (UInt32 × UInt32 × UInt32)) := do
  if cfg.isQemuVirt || !cfg.useTrusty then return none
  let req := buildKmMsg kmCmdGetVersion2 (pushU32Le (ByteArray.emptyWithCapacity 4) 4)
  let (metaR, rsps) ← TrustyTipc.trustyCallPortSeq cfg.isQemuVirt keymintPortName
    cfg.trustyShmPa cfg.trustyShmSz [req] 256
  match rsps with
  | [rsp0] =>
    if (metaR >>> 63) == 1 then
      match parseKmRsp kmCmdGetVersion2 rsp0 with
      | some body =>
        if body.size >= 12 then
          return some (SiloPlatform.read32Le body 0, SiloPlatform.read32Le body 4, SiloPlatform.read32Le body 8)
      | none => pure ()
    pure ()
  | _ => pure ()
  let req1 := buildKmMsg kmCmdGetVersion (ByteArray.emptyWithCapacity 0)
  let (meta1, rsps1) ← TrustyTipc.trustyCallPortSeq cfg.isQemuVirt keymintPortName
    cfg.trustyShmPa cfg.trustyShmSz [req1] 256
  if (meta1 >>> 63) == 0 then return none
  match rsps1 with
  | [rsp1] =>
    match parseKmRsp kmCmdGetVersion rsp1 with
    | none => return none
    | some body =>
      if body.size < 3 then return none
      return some ((body.get! 0).toUInt32, (body.get! 1).toUInt32, (body.get! 2).toUInt32)
  | _ => return none

/-! ### 4b. KeyMint 3.0 CBOR Port (`com.android.trusty.keymint`, `kmr_wire`) Client -/

def keymintCborPortName : String := "com.android.trusty.keymint"

-- `kmr_wire::types::KeyMintOperation` discriminants
abbrev kmOpGetHwInfo     : UInt32 := 0x11
abbrev kmOpAddRngEntropy : UInt32 := 0x12
abbrev kmOpGenerateKey   : UInt32 := 0x13
abbrev kmOpDeleteKey     : UInt32 := 0x17
abbrev kmOpBegin         : UInt32 := 0x1A
abbrev kmOpFinish        : UInt32 := 0x33
abbrev kmOpAbort         : UInt32 := 0x34
abbrev kmOpSetHalInfo    : UInt32 := 0x81
abbrev kmOpSetHalVersion : UInt32 := 0x84

abbrev kmDefaultVendorPatchlevel : UInt32 := 20250105

/-- Minimal RFC 8949 CBOR AST for `kmr_wire` KeyMint 3.0 IPC messages (uses `List` for bare-metal EL2 runtime). -/
inductive CborVal where
  | uint  (v : UInt64)
  | neg   (n : UInt64) -- represents (-1 - n)
  | bytes (b : ByteArray)
  | text  (utf : ByteArray)
  | arr   (xs : List CborVal)
  | map   (kvs : List (CborVal × CborVal))
  | tag   (t : UInt64) (v : CborVal)
  | bool  (b : Bool)
  | null
  deriving BEq, Inhabited

def CborVal.i32 (w : UInt32) : CborVal :=
  if (w &&& 0x80000000) == 0 then .uint w.toUInt64
  else .neg (~~~w).toUInt64

def CborVal.asU64 : CborVal → Option UInt64
  | .uint v => some v
  | _ => none

def CborVal.asI32 : CborVal → Option UInt32
  | .uint v => if v <= 0x7FFFFFFF then some v.toUInt32 else none
  | .neg n  => if n <= 0x7FFFFFFF then some (~~~n.toUInt32) else none
  | _ => none

def CborVal.asBytes : CborVal → Option ByteArray
  | .bytes b => some b
  | _ => none

def CborVal.asTextBytes : CborVal → Option ByteArray
  | .text utf => some utf
  | _ => none

def CborVal.asBool : CborVal → Option Bool
  | .bool b => some b
  | _ => none

def CborVal.asArr : CborVal → Option (List CborVal)
  | .arr xs => some xs
  | _ => none

def asciiBytesToString (b : @& ByteArray) : String := Id.run do
  let mut chars : List Char := []
  for i in [:b.size] do
    let c := b.get! i
    if c >= 0x20 && c <= 0x7E then
      chars := Char.ofNat c.toNat :: chars
  return String.ofList chars.reverse

def CborVal.opt : Option CborVal → CborVal
  | none   => .arr []
  | some v => .arr [v]

private def copySlice (b : @& ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (stop - start)
  for i in [start:stop] do
    out := out.push (b.get! i)
  return out

private def cborPushHead (out : ByteArray) (major : UInt8) (val : UInt64) : ByteArray :=
  let m := major <<< 5
  if val <= 23 then
    out.push (m ||| val.toUInt8)
  else if val <= 0xFF then
    (out.push (m ||| 24)).push val.toUInt8
  else if val <= 0xFFFF then
    ((out.push (m ||| 25)).push (val >>> 8).toUInt8).push val.toUInt8
  else if val <= 0xFFFFFFFF then
    let b := out.push (m ||| 26)
    let b := b.push (val >>> 24).toUInt8
    let b := b.push (val >>> 16).toUInt8
    let b := b.push (val >>> 8).toUInt8
    b.push val.toUInt8
  else
    let b := out.push (m ||| 27)
    let b := b.push (val >>> 56).toUInt8
    let b := b.push (val >>> 48).toUInt8
    let b := b.push (val >>> 40).toUInt8
    let b := b.push (val >>> 32).toUInt8
    let b := b.push (val >>> 24).toUInt8
    let b := b.push (val >>> 16).toUInt8
    let b := b.push (val >>> 8).toUInt8
    b.push val.toUInt8

partial def cborEncodeInto (out : ByteArray) : @& CborVal → ByteArray
  | .uint v => cborPushHead out 0 v
  | .neg n  => cborPushHead out 1 n
  | .bytes b =>
    let h := cborPushHead out 2 b.size.toUInt64
    pushBytes h b
  | .text utf =>
    let h := cborPushHead out 3 utf.size.toUInt64
    pushBytes h utf
  | .arr xs => Id.run do
    let mut b := cborPushHead out 4 xs.length.toUInt64
    for x in xs do
      b := cborEncodeInto b x
    return b
  | .map kvs => Id.run do
    let mut b := cborPushHead out 5 kvs.length.toUInt64
    for (k, v) in kvs do
      b := cborEncodeInto b k
      b := cborEncodeInto b v
    return b
  | .tag t v =>
    cborEncodeInto (cborPushHead out 6 t) v
  | .bool true  => out.push 0xF5
  | .bool false => out.push 0xF4
  | .null       => out.push 0xF6

def cborEncode (v : @& CborVal) : ByteArray :=
  cborEncodeInto (ByteArray.emptyWithCapacity 64) v

private def cborReadArg (b : @& ByteArray) (off : Nat) (ai : UInt8) : Option (UInt64 × Nat) :=
  if ai < 24 then
    some (ai.toUInt64, off)
  else if ai == 24 then
    if off + 1 <= b.size then some ((b.get! off).toUInt64, off + 1) else none
  else if ai == 25 then
    if off + 2 <= b.size then
      let v := ((b.get! off).toUInt64 <<< 8) ||| (b.get! (off + 1)).toUInt64
      some (v, off + 2)
    else none
  else if ai == 26 then
    if off + 4 <= b.size then
      let v :=
        ((b.get! off).toUInt64 <<< 24) |||
        ((b.get! (off + 1)).toUInt64 <<< 16) |||
        ((b.get! (off + 2)).toUInt64 <<< 8) |||
        (b.get! (off + 3)).toUInt64
      some (v, off + 4)
    else none
  else if ai == 27 then
    if off + 8 <= b.size then
      let v :=
        ((b.get! off).toUInt64 <<< 56) |||
        ((b.get! (off + 1)).toUInt64 <<< 48) |||
        ((b.get! (off + 2)).toUInt64 <<< 40) |||
        ((b.get! (off + 3)).toUInt64 <<< 32) |||
        ((b.get! (off + 4)).toUInt64 <<< 24) |||
        ((b.get! (off + 5)).toUInt64 <<< 16) |||
        ((b.get! (off + 6)).toUInt64 <<< 8) |||
        (b.get! (off + 7)).toUInt64
      some (v, off + 8)
    else none
  else
    none

private def cborDecListLoop (dec : ByteArray → Nat → Option (CborVal × Nat))
    (b : @& ByteArray) (off : Nat) : Nat → Option (List CborVal × Nat)
  | 0 => some ([], off)
  | n + 1 => do
    let (v, off2) ← dec b off
    let (rest, off3) ← cborDecListLoop dec b off2 n
    some (v :: rest, off3)

private def cborDecMapLoop (dec : ByteArray → Nat → Option (CborVal × Nat))
    (b : @& ByteArray) (off : Nat) : Nat → Option (List (CborVal × CborVal) × Nat)
  | 0 => some ([], off)
  | n + 1 => do
    let (k, off2) ← dec b off
    let (v, off3) ← dec b off2
    let (rest, off4) ← cborDecMapLoop dec b off3 n
    some ((k, v) :: rest, off4)

partial def cborDecodeAt (b : @& ByteArray) (off : Nat) : Option (CborVal × Nat) := do
  if off >= b.size then none
  else
    let hdr := b.get! off
    let major := hdr >>> 5
    let ai := hdr &&& 0x1F
    let pos := off + 1
    if major == 7 then
      if ai == 20 then some (.bool false, pos)
      else if ai == 21 then some (.bool true, pos)
      else if ai == 22 || ai == 23 then some (.null, pos)
      else if ai == 24 && pos + 1 <= b.size then some (.null, pos + 1)
      else if ai == 25 && pos + 2 <= b.size then some (.null, pos + 2)
      else if ai == 26 && pos + 4 <= b.size then some (.null, pos + 4)
      else if ai == 27 && pos + 8 <= b.size then some (.null, pos + 8)
      else none
    else
      let (arg, pos2) ← cborReadArg b pos ai
      if major == 0 then some (.uint arg, pos2)
      else if major == 1 then some (.neg arg, pos2)
      else if major == 2 then
        let len := arg.toNat
        if pos2 + len <= b.size then
          some (.bytes (copySlice b pos2 (pos2 + len)), pos2 + len)
        else none
      else if major == 3 then
        let len := arg.toNat
        if pos2 + len <= b.size then
          some (.text (copySlice b pos2 (pos2 + len)), pos2 + len)
        else none
      else if major == 4 then
        let cnt := arg.toNat
        if cnt > 4096 then none
        else do
          let (xs, pos3) ← cborDecListLoop cborDecodeAt b pos2 cnt
          some (.arr xs, pos3)
      else if major == 5 then
        let cnt := arg.toNat
        if cnt > 4096 then none
        else do
          let (kvs, pos3) ← cborDecMapLoop cborDecodeAt b pos2 cnt
          some (.map kvs, pos3)
      else if major == 6 then do
        let (inner, pos3) ← cborDecodeAt b pos2
        some (.tag arg inner, pos3)
      else none

def cborDecode (b : @& ByteArray) : Option CborVal := do
  let (v, endOff) ← cborDecodeAt b 0
  if endOff == b.size then some v else none

private def kmParamToCbor : KmParam → CborVal
  | .u32 tag v   => .arr [CborVal.i32 tag, .uint v.toUInt64]
  | .u64 tag v   => .arr [CborVal.i32 tag, .uint v]
  | .bool tag b  => .arr [CborVal.i32 tag, .bool b]
  | .bytes tag v => .arr [CborVal.i32 tag, .bytes v]

private def kmParamsToCborList : List KmParam → List CborVal
  | [] => []
  | p :: rest => kmParamToCbor p :: kmParamsToCborList rest

private def kmReqCbor (opCode : UInt32) (fields : List CborVal) : ByteArray :=
  cborEncode (.arr [CborVal.i32 opCode, .arr fields])

def buildKmCborSetHalInfoReq (osVersion : UInt32 := kmDefaultOsVersion)
    (osPatchlevel : UInt32 := kmDefaultOsPatchlevel)
    (vendorPatchlevel : UInt32 := kmDefaultVendorPatchlevel) : ByteArray :=
  kmReqCbor kmOpSetHalInfo [
    .uint osVersion.toUInt64,
    .uint osPatchlevel.toUInt64,
    .uint vendorPatchlevel.toUInt64
  ]

def buildKmCborSetHalVersionReq (aidlVersion : UInt32 := 3) : ByteArray :=
  kmReqCbor kmOpSetHalVersion [.uint aidlVersion.toUInt64]

def buildKmCborGetHwInfoReq : ByteArray :=
  kmReqCbor kmOpGetHwInfo []

def parseKmCborGetHwInfo (rspBody : List CborVal) :
    Option (UInt32 × UInt32 × String × String × Bool) :=
  match rspBody with
  | [hwVal] =>
    match hwVal.asArr with
    | some [verVal, secVal, nameVal, authorVal, tsVal] => do
      let ver ← verVal.asI32
      let sec ← secVal.asI32
      let nameUtf ← nameVal.asTextBytes
      let authUtf ← authorVal.asTextBytes
      let tsReq ← tsVal.asBool
      return (ver, sec, asciiBytesToString nameUtf, asciiBytesToString authUtf, tsReq)
    | _ => none
  | _ => none

def buildKmCborAddRngEntropyReq (entropy : @& ByteArray) : ByteArray :=
  kmReqCbor kmOpAddRngEntropy [.bytes entropy]

def buildKmCborGenerateKeyReq (appId : String) (access : Access) (purpose : KeyPurpose) : ByteArray :=
  let purposeParams : List KmParam :=
    match purpose with
    | .agree => [.u32 kmTagPurpose kmPurposeAgreeKey]
    | .sign =>
      [.u32 kmTagPurpose kmPurposeSign,
       .u32 kmTagDigest kmDigestNone,
       .u32 kmTagDigest kmDigestSha256]
    | .agreeAndSign =>
      [.u32 kmTagPurpose kmPurposeSign,
       .u32 kmTagPurpose kmPurposeAgreeKey,
       .u32 kmTagDigest kmDigestNone,
       .u32 kmTagDigest kmDigestSha256]
  let authParam : KmParam :=
    match access with
    | .unlocked     => .bool kmTagNoAuthRequired true
    | .userPresence => .u32 kmTagUserAuthType kmUserAuthAny
  let allParams := purposeParams ++ [
    .u32 kmTagAlgorithm kmAlgEc,
    .u32 kmTagKeySize 256,
    .u32 kmTagEcCurve kmCurveP256,
    authParam,
    .u64 kmTagCreationDatetime kmDefaultCreationMs,
    .u64 kmTagCertNotBefore kmDefaultCertNotBefore,
    .u64 kmTagCertNotAfter kmDefaultCertNotAfter,
    .bytes kmTagAppId appId.toUTF8
  ]
  let cborParams := kmParamsToCborList allParams
  -- GenerateKeyRequest { key_params: Vec<KeyParam>, attestation_key: Option<AttestationKey> }
  kmReqCbor kmOpGenerateKey [.arr cborParams, CborVal.opt none]

def buildKmCborDeleteKeyReq (keyBlob : @& ByteArray) : ByteArray :=
  kmReqCbor kmOpDeleteKey [.bytes keyBlob]

def buildKmCborBeginReq (appId : String) (purpose : UInt32) (digest? : Option UInt32)
    (keyBlob : @& ByteArray) : ByteArray :=
  let digestParams : List KmParam :=
    match digest? with
    | some d => [.u32 kmTagDigest d]
    | none   => []
  let allParams : List KmParam := digestParams ++ [.bytes kmTagAppId appId.toUTF8]
  let addParams := kmParamsToCborList allParams
  -- BeginRequest { purpose: KeyPurpose, key_blob: Vec<u8>, params: Vec<KeyParam>, auth_token: Option<HardwareAuthToken> }
  kmReqCbor kmOpBegin [CborVal.i32 purpose, .bytes keyBlob, .arr addParams, CborVal.opt none]

def buildKmCborFinishReq (opHandle : CborVal) (inputData : @& ByteArray) : ByteArray :=
  -- FinishRequest { op_handle: i64, input: Option<Vec<u8>>, signature: Option<Vec<u8>>, auth_token, timestamp_token, confirmation_token }
  kmReqCbor kmOpFinish [
    opHandle,
    CborVal.opt (some (CborVal.bytes inputData)),
    CborVal.opt none,
    CborVal.opt none,
    CborVal.opt none,
    CborVal.opt none
  ]

def buildKmCborAbortReq (opHandle : CborVal) : ByteArray :=
  kmReqCbor kmOpAbort [opHandle]

/-- Decodes CBOR `PerformOpResponse` (`[ error_code (i32), Option<[ op_code (i32), rsp_struct ]> ]`)
    checking `op_code == expectedOp`. Returns `.ok rspStructList` or `.error (errCode?, diag)`. -/
def parseKmCborRsp (expectedOp : UInt32) (raw : @& ByteArray) :
    Except (Option UInt32 × String) (List CborVal) :=
  match cborDecode raw with
  | none => .error (none, "cbor_dec=" ++ Nat.repr raw.size)
  | some root =>
    match root.asArr with
    | none => .error (none, "cbor_not_arr")
    | some [errVal, optVal] =>
      match errVal.asI32 with
      | none => .error (none, "cbor_bad_err")
      | some errCode =>
        if errCode != kmErrOk then
          .error (some errCode, "km=" ++ fmtSignedU32 errCode)
        else
          match optVal.asArr with
          | none => .error (none, "cbor_rsp_opt")
          | some [enumVal] =>
            match enumVal.asArr with
            | none => .error (none, "cbor_enum_not_arr")
            | some [opVal, bodyVal] =>
              match opVal.asI32 with
              | none => .error (none, "cbor_bad_op")
              | some gotOp =>
                if gotOp != expectedOp then
                  .error (none, "cbor_op=" ++ Console.hex64Str gotOp.toUInt64)
                else
                  match bodyVal.asArr with
                  | none => .error (none, "cbor_body_not_arr")
                  | some bodyList => .ok bodyList
            | some other => .error (none, "cbor_enum_sz=" ++ Nat.repr other.length)
          | some other => .error (none, "cbor_opt_sz=" ++ Nat.repr other.length)
    | some other => .error (none, "cbor_top=" ++ Nat.repr other.length)

private def findCertPub65 : List CborVal → Option ByteArray
  | [] => none
  | cVal :: rest =>
    match cVal.asArr with
    | some [derVal] =>
      match derVal.asBytes with
      | some der =>
        match extractP256Pub65FromSpki der with
        | some pub65 => some pub65
        | none => findCertPub65 rest
      | none => findCertPub65 rest
    | _ => findCertPub65 rest

/-- Parses `GenerateKeyResponse { ret: KeyCreationResult { key_blob, key_characteristics, certificate_chain } }`. -/
def extractKmCborGeneratedKey (rspBody : List CborVal) : Option (ByteArray × ByteArray) := do
  match rspBody with
  | [kcrVal] =>
    match ← kcrVal.asArr with
    | [blobVal, _charsVal, certsVal] =>
      let keyBlob ← blobVal.asBytes
      let certs ← certsVal.asArr
      let pub65 ← findCertPub65 certs
      return (keyBlob, pub65)
    | _ => none
  | _ => none

/-- Queries Trusty KeyMint 3.0 CBOR port (`com.android.trusty.keymint`) hardware info (`DeviceGetHardwareInfo = 0x11`).
    Does not touch secure storage (`Port::TamperProof`), so it is safe to run before Linux `storageproxyd`. -/
def kmGetHardwareInfo (cfg : BackendConfig) :
    BaseIO (Except String (UInt32 × UInt32 × String × String × Bool)) := do
  if cfg.isQemuVirt || !cfg.useTrusty then
    return .error "unsup"
  let req := buildKmCborGetHwInfoReq
  let (metaR, rsps) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [req]
  if (metaR >>> 63) == 0 then
    return .error ("tipc=" ++ Console.hex64Str metaR)
  match rsps with
  | [rsp0] =>
    match parseKmCborRsp kmOpGetHwInfo rsp0 with
    | .ok body =>
      match parseKmCborGetHwInfo body with
      | some info => return .ok info
      | none => return .error "badHwBody"
    | .error (_, diag) => return .error diag
  | _ => return .error ("cnt=" ++ Nat.repr rsps.length)

/-- Feeds 32 bytes of hardware/DRBG entropy into Trusty KeyMint 3.0 CBOR port (`DeviceAddRngEntropy`). -/
def kmAddRngEntropy (cfg : BackendConfig) (entropy32 : @& ByteArray) : BaseIO Bool := do
  if cfg.isQemuVirt || !cfg.useTrusty || entropy32.size == 0 then return false
  let req := buildKmCborAddRngEntropyReq entropy32
  let (metaR, rsps) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [req]
  if (metaR >>> 63) == 0 then return false
  match rsps with
  | [rsp0] =>
    match parseKmCborRsp kmOpAddRngEntropy rsp0 with
    | .ok _ => return true
    | .error _ => return false
  | _ => return false

private def kmDeleteKeyBlob (cfg : BackendConfig) (keyBlob : @& ByteArray) : BaseIO Bool := do
  if cfg.isQemuVirt || !cfg.useTrusty || !cfg.trustyStorageProxyReady then return false
  let req := buildKmCborDeleteKeyReq keyBlob
  let (metaD, rspsD) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [req]
  if (metaD >>> 63) == 0 then
    recordKmDiag cfg ("del:tipc=" ++ Console.hex64Str metaD)
    return false
  match rspsD with
  | [rspD] =>
    match parseKmCborRsp kmOpDeleteKey rspD with
    | .ok _ => return true
    | .error (_, d) =>
      recordKmDiag cfg ("del:" ++ d)
      return false
  | _ =>
    recordKmDiag cfg "del:empty"
    return false

private def kmAbortOp (cfg : BackendConfig) (opHandle : CborVal) : BaseIO Unit := do
  if cfg.isQemuVirt || !cfg.useTrusty || !cfg.trustyStorageProxyReady then return ()
  let _ ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [buildKmCborAbortReq opHandle]

/-- Generates a hardware-backed NIST P-256 keypair inside Trusty TEE KeyMint 3.0
    (`com.android.trusty.keymint` CBOR AIDL IPC, `DeviceGenerateKey = 0x13`),
    automatically issuing `SetHalInfo` + `SetHalVersion` if KeyMint returns
    `KeymintNotConfigured (-64)`, and extracts the 65-byte uncompressed public key
    from `KeyCreationResult.certificate_chain[0]`.
    Gated on `cfg.trustyStorageProxyReady` so bare-metal EL2 never hangs `KeyMintTa`
    waiting on `Port::TamperProof` without `storageproxyd`. -/
private def kmGenerateAndExportP256 (cfg : BackendConfig) (appId : String) (access : Access)
    (purpose : KeyPurpose) : BaseIO (Option (ByteArray × ByteArray)) := do
  if cfg.isQemuVirt || !cfg.useTrusty || !cfg.trustyStorageProxyReady then return none
  let genReq := buildKmCborGenerateKeyReq appId access purpose
  let (metaG, rspsG) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [genReq]
  if (metaG >>> 63) == 0 then
    recordKmDiag cfg ("gen:tipc=" ++ Console.hex64Str metaG)
    return none
  let [rspG0] := rspsG
    | do recordKmDiag cfg ("gen:cnt=" ++ Nat.repr rspsG.length); return none
  let genBody? : Option (List CborVal) ←
    match parseKmCborRsp kmOpGenerateKey rspG0 with
    | .ok body => pure (some body)
    | .error (some errCode, d) =>
      if errCode == kmErrKeymasterNotConfigured then
        -- Bare-metal EL2 booted straight from ABL before Android HLOS called SetHalInfo
        let halInfoReq := buildKmCborSetHalInfoReq kmDefaultOsVersion kmDefaultOsPatchlevel kmDefaultVendorPatchlevel
        let halVerReq  := buildKmCborSetHalVersionReq 3
        let (metaC, rspsC) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
          cfg.trustyShmPa cfg.trustyShmSz [halInfoReq, halVerReq, genReq]
        if (metaC >>> 63) == 0 then
          recordKmDiag cfg ("cfg:tipc=" ++ Console.hex64Str metaC)
          pure none
        else
          match rspsC with
          | [rspInfo, rspVer, rspG1] =>
            match parseKmCborRsp kmOpSetHalInfo rspInfo with
            | .error (_, di) =>
              recordKmDiag cfg ("cfg_info:" ++ di)
              pure none
            | .ok _ =>
              match parseKmCborRsp kmOpSetHalVersion rspVer with
              | .error (_, dv) =>
                recordKmDiag cfg ("cfg_ver:" ++ dv)
                pure none
              | .ok _ =>
                match parseKmCborRsp kmOpGenerateKey rspG1 with
                | .ok body1 => pure (some body1)
                | .error (_, dg1) =>
                  recordKmDiag cfg ("gen2:" ++ dg1)
                  pure none
          | _ =>
            recordKmDiag cfg ("cfg:cnt=" ++ Nat.repr rspsC.length)
            pure none
      else
        recordKmDiag cfg ("gen:" ++ d)
        pure none
    | .error (none, d) =>
      recordKmDiag cfg ("gen:" ++ d)
      pure none
  let some genBody := genBody? | return none
  match extractKmCborGeneratedKey genBody with
  | some (keyBlob, pub65) =>
    -- Feed fresh hardware/DRBG entropy into KeyMint RNG pool (best-effort)
    let (_, seed32) ← SecElem.seedBlake3Drbg cfg.isQemuVirt (Hal.fnv1a64Bytes appId.toUTF8)
    let _ ← kmAddRngEntropy cfg seed32
    return some (keyBlob, pub65)
  | none =>
    recordKmDiag cfg "gen:badCertOrBlob"
    return none

/-- Executes a KeyMint 3.0 CBOR `DeviceBegin (0x1A)` -> `OperationFinish (0x33)` sequence on
    `com.android.trusty.keymint` (sending `inputData` in `FinishRequest::input` for `AgreeKey`
    and `Sign`). -/
private def kmBeginFinish (cfg : BackendConfig) (appId : String) (purpose : UInt32)
    (digest? : Option UInt32) (keyBlob inputData : @& ByteArray) : BaseIO (Option ByteArray) := do
  if cfg.isQemuVirt || !cfg.useTrusty || !cfg.trustyStorageProxyReady then return none
  let beginReq := buildKmCborBeginReq appId purpose digest? keyBlob
  let (metaB, rspsB) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [beginReq]
  if (metaB >>> 63) == 0 then
    recordKmDiag cfg ("beg:tipc=" ++ Console.hex64Str metaB)
    return none
  let [rspB] := rspsB
    | do recordKmDiag cfg ("beg:cnt=" ++ Nat.repr rspsB.length); return none
  let beginBody ←
    match parseKmCborRsp kmOpBegin rspB with
    | .ok b => pure b
    | .error (_, db) =>
      recordKmDiag cfg ("beg:" ++ db)
      return none
  -- BeginResponse { ret: InternalBeginResult [ challenge, params, op_handle ] }
  let [ibrVal] := beginBody
    | do recordKmDiag cfg ("beg:sz=" ++ Nat.repr beginBody.length); return none
  let some ibr := ibrVal.asArr
    | do recordKmDiag cfg "beg:ibr"; return none
  let [_, _, opHandle] := ibr
    | do recordKmDiag cfg ("beg:ibrSz=" ++ Nat.repr ibr.length); return none
  let finReq := buildKmCborFinishReq opHandle inputData
  let (metaF, rspsF) ← TrustyTipc.trustyCallKeymintCbor cfg.isQemuVirt keymintCborPortName
    cfg.trustyShmPa cfg.trustyShmSz [finReq]
  if (metaF >>> 63) == 0 then
    recordKmDiag cfg ("fin:tipc=" ++ Console.hex64Str metaF)
    kmAbortOp cfg opHandle
    return none
  let [rspF] := rspsF
    | do
      recordKmDiag cfg ("fin:cnt=" ++ Nat.repr rspsF.length)
      kmAbortOp cfg opHandle
      return none
  let finBody ←
    match parseKmCborRsp kmOpFinish rspF with
    | .ok b => pure b
    | .error (_, df) =>
      recordKmDiag cfg ("fin:" ++ df)
      kmAbortOp cfg opHandle
      return none
  -- FinishResponse { ret: Vec<u8> } -> [ bstr ]
  let [outVal] := finBody
    | do recordKmDiag cfg ("fin:sz=" ++ Nat.repr finBody.length); return none
  match outVal.asBytes with
  | some outBlob => return some outBlob
  | none =>
    recordKmDiag cfg "fin:notBstr"
    return none

/-! ## 5. Sealed `VaultStore` Key Record Format & Unified 3-Tier API -/

private abbrev keyRecMagic : UInt32 := 0x314B5053 -- "SPK1" LE

private structure SealedKeyRecord where
  backed  : Backed
  access  : Access
  pub65   : ByteArray
  material : ByteArray -- 32B P-256 scalar for el2Vault, or KeyMint keyBlob for keymint

private def pushU16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push v.toUInt8).push (v >>> 8).toUInt8

private def encodeEl2VaultKeyRecord (access : Access) (pub65 : @& ByteArray) (priv : @& SecretBuffer) : ByteArray := Id.run do
  let mLen := (SecretBuffer.size priv).toNat
  let mut b := pushU32Le (ByteArray.emptyWithCapacity (80 + mLen)) keyRecMagic
  b := b.push Backed.el2Vault.toUInt8
  b := b.push access.toUInt8
  b := pushU16Le b mLen.toUInt16
  for i in [:65] do b := b.push (pub65.get! i)
  -- VaultStore immediately encrypts this serialized record with 256-bit AEAD.
  let fe := feFromSecretBuffer priv 0
  let ws := feToPublicWords fe
  for w in [ws.w3, ws.w2, ws.w1, ws.w0] do
    for j in [:8] do
      b := b.push ((w >>> ((7 - j) * 8).toUInt64).toUInt8)
  return b

private def encodeKeyRecord (r : @& SealedKeyRecord) : ByteArray := Id.run do
  let mut b := pushU32Le (ByteArray.emptyWithCapacity (80 + r.material.size)) keyRecMagic
  b := b.push r.backed.toUInt8
  b := b.push r.access.toUInt8
  b := pushU16Le b r.material.size.toUInt16
  for i in [:65] do b := b.push (r.pub65.get! i)
  for i in [:r.material.size] do b := b.push (r.material.get! i)
  return b

private def decodeKeyRecord (b : @& ByteArray) : Option SealedKeyRecord := Id.run do
  if b.size < 73 then return none
  if SiloPlatform.read32Le b 0 != keyRecMagic then return none
  let some backed := Backed.ofUInt8? (b.get! 4) | return none
  let some access := Access.ofUInt8? (b.get! 5) | return none
  let mLen := (SiloPlatform.read16Le b 6).toNat
  if 73 + mLen != b.size then return none
  let mut pub := ByteArray.emptyWithCapacity 65
  for i in [:65] do pub := pub.push (b.get! (8 + i))
  let mut mat := ByteArray.emptyWithCapacity mLen
  for i in [:mLen] do mat := mat.push (b.get! (73 + i))
  return some { backed := backed, access := access, pub65 := pub, material := mat }

private def mapStoreErr : VaultStore.StoreErr → KeyErr
  | .locked => .locked
  | .notFound => .notFound
  | .badArg => .invalidInput
  | _ => .backendError

/-- Tier 3 StrongBox APDU slot (Titan M2 StrongBox KeyMint APDU reserved; `SecElem` handles TRNG/GSA). -/
private def tryStrongboxCreate (_cfg : BackendConfig) (_appId _keyId : String) (_access : Access) :
    BaseIO (Option SealedKeyRecord) :=
  pure none

/-- Creates a new P-256 keypair scoped to `(appId, keyId)` across Tier 3 -> Tier 2 -> Tier 1.
    Pass explicit `purpose := .agree` or `.sign` for strict KeyMint 3.0 (`km_version=300`) compliance
    (KeyMint 3.0 forbids combining `AGREE_KEY` + `SIGN` on one EC key with `KM_ERROR_INCOMPATIBLE_PURPOSE`). -/
def create (cfg : BackendConfig) (appId keyId : String) (access : Access) (hardware : Hardware)
    (purpose : KeyPurpose := .agreeAndSign) : BaseIO (Except KeyErr KeyInfo) := do
  if appId.isEmpty || keyId.isEmpty then return .error .invalidInput
  match ← VaultStore.getWrappedKey cfg.storeRef appId keyId with
  | .ok _ => return .error .alreadyExists
  | .error .locked => return .error .locked
  | .error .notFound => pure ()
  | .error e => return .error (mapStoreErr e)

  let _ := hardware
  -- Tier 3 (Titan M2 StrongBox APDU slot — reserved)
  let t3 ← if cfg.useStrongbox then tryStrongboxCreate cfg appId keyId access else pure none
  let rec : Option SealedKeyRecord ←
    match t3 with
    | some r => pure (some r)
    | none =>
      -- Tier 2 (Trusty KeyMint 3.0 over generalized TrustyTipc)
      match ← kmGenerateAndExportP256 cfg appId access purpose with
      | some (blob, pub65) =>
        pure (some { backed := .keymint, access := access, pub65 := pub65, material := blob })
      | none =>
        -- Tier 1 (EL2 @[secret] P-256 sealed inside VaultStore; scalar kept strictly in @* SecretBuffer)
        let privBuf ← generateP256ScalarSecret cfg appId keyId
        match p256PublicKeySecret privBuf with
        | some pub65 =>
          let blob := encodeEl2VaultKeyRecord access pub65 privBuf
          let _ := SecretBuffer.wipe privBuf
          match ← VaultStore.putWrappedKey cfg.storeRef appId keyId blob with
          | .ok () => return .ok { backed := .el2Vault, access := access, pub65 := pub65 }
          | .error e => return .error (mapStoreErr e)
        | none =>
          let _ := SecretBuffer.wipe privBuf
          pure none
  match rec with
  | none => return .error .cryptoError
  | some r =>
    let blob := encodeKeyRecord r
    match ← VaultStore.putWrappedKey cfg.storeRef appId keyId blob with
    | .ok () => return .ok { backed := r.backed, access := r.access, pub65 := r.pub65 }
    | .error e => return .error (mapStoreErr e)

private def loadRecord (cfg : BackendConfig) (appId keyId : String) :
    BaseIO (Except KeyErr SealedKeyRecord) := do
  if appId.isEmpty || keyId.isEmpty then return .error .invalidInput
  match ← VaultStore.getWrappedKey cfg.storeRef appId keyId with
  | .error e => return .error (mapStoreErr e)
  | .ok blob =>
    match decodeKeyRecord blob with
    | some r => return .ok r
    | none => return .error .backendError

def publicKey (cfg : BackendConfig) (appId keyId : String) : BaseIO (Except KeyErr ByteArray) := do
  match ← loadRecord cfg appId keyId with
  | .error e => return .error e
  | .ok r => return .ok r.pub65

def info (cfg : BackendConfig) (appId keyId : String) : BaseIO (Except KeyErr KeyInfo) := do
  match ← loadRecord cfg appId keyId with
  | .error e => return .error e
  | .ok r => return .ok { backed := r.backed, access := r.access, pub65 := r.pub65 }

def agree (cfg : BackendConfig) (appId keyId : String) (peerPub65 : @& ByteArray) :
    BaseIO (Except KeyErr ByteArray) := do
  if peerPub65.size != 65 || peerPub65.get! 0 != 0x04 then return .error .invalidInput
  if (parsePub65ToProj peerPub65).isNone then return .error .invalidInput
  match ← loadRecord cfg appId keyId with
  | .error e => return .error e
  | .ok r =>
    match r.backed with
    | .el2Vault =>
      let privBuf := AeadKdf.secretBufOfBytes r.material
      let res := p256AgreeSecret privBuf peerPub65
      let _ := SecretBuffer.wipe privBuf
      match res with
      | some dh32 => return .ok dh32
      | none => return .error .cryptoError
    | .keymint =>
      -- KeyMint 3.0 AGREE_KEY requires 91-byte X.509 SubjectPublicKeyInfo DER in FinishOperationRequest::input
      let some peerSpki91 := encodeP256Pub65ToSpki peerPub65 | return .error .invalidInput
      match ← kmBeginFinish cfg appId kmPurposeAgreeKey none r.material peerSpki91 with
      | some dh32 =>
        if dh32.size == 32 then return .ok dh32
        else do
          recordKmDiag cfg ("agree:sz=" ++ Nat.repr dh32.size)
          return .error .backendError
      | none => return .error .backendError
    | _ => return .error .unsupported

def sign (cfg : BackendConfig) (appId keyId : String) (input : SignInput) :
    BaseIO (Except KeyErr ByteArray) := do
  let digest32 ←
    match input with
    | .message msg => pure (sha256 msg)
    | .digest32 d =>
      if d.size != 32 then return .error .invalidInput
      pure d
  match ← loadRecord cfg appId keyId with
  | .error e => return .error e
  | .ok r =>
    match r.backed with
    | .el2Vault =>
      let privBuf := AeadKdf.secretBufOfBytes r.material
      let res := p256SignDigestSecret privBuf digest32
      let _ := SecretBuffer.wipe privBuf
      match res with
      | some sig64 => return .ok sig64
      | none => return .error .cryptoError
    | .keymint =>
      let rawOrDer? ← do
        match ← kmBeginFinish cfg appId kmPurposeSign (some kmDigestNone) r.material digest32 with
        | some s => pure (some s)
        | none =>
          match input with
          | .message msg => kmBeginFinish cfg appId kmPurposeSign (some kmDigestSha256) r.material msg
          | .digest32 _ => pure none
      match rawOrDer? with
      | some rawOrDer =>
        match derSigToRaw64 rawOrDer with
        | some sig64 => return .ok sig64
        | none =>
          recordKmDiag cfg ("sign:badDer=" ++ Nat.repr rawOrDer.size)
          return .error .backendError
      | none => return .error .backendError
    | _ => return .error .unsupported

def delete (cfg : BackendConfig) (appId keyId : String) : BaseIO (Except KeyErr Bool) := do
  match ← loadRecord cfg appId keyId with
  | .error .notFound => return .ok false
  | .error e => return .error e
  | .ok r =>
    if r.backed == .keymint then
      let _ ← kmDeleteKeyBlob cfg r.material
    match ← VaultStore.deleteWrappedKey cfg.storeRef appId keyId with
    | .ok b => return .ok b
    | .error e => return .error (mapStoreErr e)

private def backedTagStr : Backed → String
  | .secureEnclave => "secureEnclave"
  | .strongbox     => "strongbox"
  | .keymint       => "keymint"
  | .el2Vault      => "el2Vault"
  | .software      => "software"

private def keyErrTagStr : KeyErr → String
  | .locked        => "locked"
  | .notFound      => "notFound"
  | .alreadyExists => "alreadyExists"
  | .invalidInput  => "invalidInput"
  | .unsupported   => "unsupported"
  | .backendError  => "backendError"
  | .cryptoError   => "cryptoError"

/-- Safe read-only Trusty KeyMint (`com.android.trusty.keymaster`) version probe plus
    ephemeral KeyMint 3.0 smoke checks under synthetic `appId = "__diag_probe__"`:
    tests BOTH an `AGREE_KEY` P-256 key (`create -> public -> agree -> delete`) AND
    a `SIGN` P-256 key (`create -> public -> sign -> delete`), printing exact TIPC `meta`
    and signed AOSP `keymaster_error_t` if any KeyMint op fails or falls back. -/
def probeKeymint (isQemuVirt : Bool)
    (shmPa : UInt64 := TrustyTipc.shmDefaultPa)
    (shmSz : UInt64 := TrustyTipc.shmDefaultSz) : BaseIO String := do
  let (kmReady, kmStr) ←
    if isQemuVirt then
      pure (false, "UNSUP(qemu)")
    else do
      let apiVer ← TrustyTipc.trustyGetApiVersion
      if TrustyTipc.isSmErr apiVer || apiVer > 16 || apiVer < TrustyTipc.trustyApiVerMemObj then
        pure (false, "UNSUP(api=" ++ Console.hex64Str apiVer ++ ")")
      else do
        let req2 := buildKmMsg kmCmdGetVersion2 (pushU32Le (ByteArray.emptyWithCapacity 4) 4)
        let (meta2, rsps2) ← TrustyTipc.trustyCallPortSeq false keymintPortName shmPa shmSz [req2] 256
        if (meta2 >>> 63) == 1 then
          match rsps2 with
          | [rsp0] =>
            match parseKmRspStatus kmCmdGetVersion2 rsp0 with
            | .ok body =>
              if body.size >= 12 then
                let mMsg := SiloPlatform.read32Le body 0
                let kmV  := SiloPlatform.read32Le body 4
                let kmD  := SiloPlatform.read32Le body 8
                pure (true, "OK(api=" ++ Nat.repr apiVer.toNat ++ ",v2=" ++
                  Nat.repr mMsg.toNat ++ "/" ++ Nat.repr kmV.toNat ++ "/" ++ Nat.repr kmD.toNat)
              else
                pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",v2_short=" ++ Nat.repr body.size ++ ")")
            | .error (_, d2) =>
              let req1 := buildKmMsg kmCmdGetVersion (ByteArray.emptyWithCapacity 0)
              let (meta1, rsps1) ← TrustyTipc.trustyCallPortSeq false keymintPortName shmPa shmSz [req1] 256
              match rsps1 with
              | [rsp1] =>
                if (meta1 >>> 63) == 1 then
                  match parseKmRspStatus kmCmdGetVersion rsp1 with
                  | .ok b1 =>
                    if b1.size >= 3 then
                      pure (true, "OK(api=" ++ Nat.repr apiVer.toNat ++ ",v1=" ++
                        Nat.repr (b1.get! 0).toNat ++ "." ++ Nat.repr (b1.get! 1).toNat ++ "." ++
                        Nat.repr (b1.get! 2).toNat)
                    else
                      pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",v1_short)")
                  | .error (_, d1) =>
                    pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",v2=" ++ d2 ++ ",v1=" ++ d1 ++ ")")
                else
                  pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",v2=" ++ d2 ++ ",v1_tipc=" ++ Console.hex64Str meta1 ++ ")")
              | _ => pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",v2=" ++ d2 ++ ",v1_none)")
          | _ => pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",v2_empty)")
        else
          pure (false, "ERR(api=" ++ Nat.repr apiVer.toNat ++ ",tipc=" ++ Console.hex64Str meta2 ++ ")")

  let (be, _) ← VaultStore.mkRamBackend
  let stRef ← VaultStore.init be
  let unlocked ← VaultStore.unlock stRef 0x50524F42 0x45444941 0x1020304050607080 0x90A0B0C0D0E0F001
  if !unlocked then
    return "km=" ++ kmStr ++ " smoke=ERR(vault_unlock)"
  let ctrRef ← IO.mkRef 1
  let diagRef ← IO.mkRef ""
  let cfg : BackendConfig := {
    isQemuVirt := isQemuVirt
    useTrusty := kmReady
    trustyStorageProxyReady := false
    trustyShmPa := shmPa
    trustyShmSz := shmSz
    drbgCtrRef := ctrRef
    storeRef := stRef
    diagRef? := some diagRef
  }
  let cborSuffix ←
    if !isQemuVirt && kmReady then
      let hw ← kmGetHardwareInfo cfg
      let (_, seed32) ← SecElem.seedBlake3Drbg false 0x4B4D43424F525F52
      let rngOk ← kmAddRngEntropy cfg seed32
      let rngStr := ",rng=" ++ (if rngOk then "1" else "0")
      match hw with
      | .ok (ver, sec, name, _, _) =>
        pure (",cbor=v" ++ Nat.repr ver.toNat ++ "/s" ++ Nat.repr sec.toNat ++ "/" ++ name ++ rngStr)
      | .error diag =>
        pure (",cbor=ERR(" ++ diag ++ ")" ++ rngStr)
    else
      pure ""
  let kmFullStr := if kmReady then kmStr ++ cborSuffix ++ ")" else kmStr
  let diagApp := "__diag_probe__"

  -- 1. KeyMint 3.0 AGREE_KEY P-256 smoke check (create -> public -> agree -> delete)
  let a1 := "diag_a1"
  let a2 := "diag_a2"
  let ca1 ← create cfg diagApp a1 .unlocked .preferred .agree
  let ca2 ← create cfg diagApp a2 .unlocked .preferred .agree
  let agreeStr ←
    match ca1, ca2 with
    | .ok info1, .ok info2 => do
      let pubOk := match ← publicKey cfg diagApp a1 with
        | .ok p => p == info1.pub65 && p.size == 65
        | .error _ => false
      let agreeOk ← do
        let dh1 ← agree cfg diagApp a1 info2.pub65
        let dh2 ← agree cfg diagApp a2 info1.pub65
        match dh1, dh2 with
        | .ok a, .ok b => pure (a.size == 32 && a == b)
        | _, _ => pure false
      let d1 ← delete cfg diagApp a1
      let d2 ← delete cfg diagApp a2
      let gone1 := match ← publicKey cfg diagApp a1 with | .error .notFound => true | _ => false
      let delOk := (match d1 with | .ok true => true | _ => false) &&
                   (match d2 with | .ok true => true | _ => false) && gone1
      let allOk := pubOk && agreeOk && delOk
      pure ((if allOk then "OK" else "ERR") ++
        "(backed=" ++ backedTagStr info1.backed ++
        ",pub=" ++ (if pubOk then "1" else "0") ++
        ",agree=" ++ (if agreeOk then "1" else "0") ++
        ",del=" ++ (if delOk then "1" else "0") ++ ")")
    | .error e, _ => do
      let _ ← delete cfg diagApp a2
      pure ("ERR(create1=" ++ keyErrTagStr e ++ ")")
    | .ok _, .error e => do
      let _ ← delete cfg diagApp a1
      pure ("ERR(create2=" ++ keyErrTagStr e ++ ")")

  -- 2. KeyMint 3.0 SIGN P-256 smoke check (create -> public -> sign -> delete)
  let s1 := "diag_s1"
  let cs1 ← create cfg diagApp s1 .unlocked .preferred .sign
  let signStr ←
    match cs1 with
    | .ok infoS => do
      let pubOk := match ← publicKey cfg diagApp s1 with
        | .ok p => p == infoS.pub65 && p.size == 65
        | .error _ => false
      let msg := "silo_diag_probe".toUTF8
      let signOk := match ← sign cfg diagApp s1 (.message msg) with
        | .ok s64 => s64.size == 64 && p256VerifyDigest infoS.pub65 (sha256 msg) s64
        | .error _ => false
      let ds ← delete cfg diagApp s1
      let goneS := match ← publicKey cfg diagApp s1 with | .error .notFound => true | _ => false
      let delOk := (match ds with | .ok true => true | _ => false) && goneS
      let allOk := pubOk && signOk && delOk
      pure ((if allOk then "OK" else "ERR") ++
        "(backed=" ++ backedTagStr infoS.backed ++
        ",pub=" ++ (if pubOk then "1" else "0") ++
        ",sign=" ++ (if signOk then "1" else "0") ++
        ",del=" ++ (if delOk then "1" else "0") ++ ")")
    | .error e =>
      pure ("ERR(create=" ++ keyErrTagStr e ++ ")")

  let diagStr ← diagRef.get
  let diagTail := if diagStr.isEmpty then "" else " kmDiag=" ++ diagStr
  return "km=" ++ kmFullStr ++ " agree=" ++ agreeStr ++ " sign=" ++ signStr ++ diagTail

/-! ## 6. Known-Answer NIST P-256 ECDH + RFC 6979 ECDSA-SHA256 & KeyMint 3.0 Wire Self-Tests -/

private def hexByte (c1 c2 : UInt8) : UInt8 :=
  let nib := fun (c : UInt8) =>
    if c >= 48 && c <= 57 then c - 48
    else if c >= 97 && c <= 102 then c - 87
    else if c >= 65 && c <= 70 then c - 55
    else 0
  (nib c1 <<< 4) ||| nib c2

private def fromHex (s : String) : ByteArray := Id.run do
  let utf := s.toUTF8
  let n := utf.size / 2
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (hexByte (utf.get! (2 * i)) (utf.get! (2 * i + 1)))
  return out

private def selfTestKmCbor : Bool :=
  let blob := fromHex "deadbeef"
  let pubA := fromHex "04dad0b65394221cf9b051e1feca5787d098dfe637fc90b9ef945d0c37725811805271a0461cdb8252d61f1c456fa3e59ab1f45b33accf5f58389e0577b8990bb3"
  let pubB := fromHex "04d12dfb5289c8d4f81208b70270398c342296970a0bccb74c736fc7554494bf6356fbf3ca366cc23e8157854c13c58d6aac23f046ada30f8353e74f33039872ab"
  let dh   := fromHex "d6840f6b42f6edafd13116e0e12565202fef8e9ece7dce03812464d04b9442de"
  let cborSample : CborVal := .arr [
    CborVal.i32 kmOpGenerateKey,
    .arr [
      .arr [
        .arr [CborVal.i32 kmTagAppId, .bytes "app".toUTF8],
        .arr [CborVal.i32 kmTagNoAuthRequired, .bool true],
        .arr [CborVal.i32 kmTagCertNotAfter, .uint kmDefaultCertNotAfter]
      ],
      CborVal.opt none
    ]
  ]
  let encSample := cborEncode cborSample
  let appTagCbor := cborEncode (CborVal.i32 kmTagAppId)
  let err64Cbor  := cborEncode (CborVal.i32 kmErrKeymasterNotConfigured)
  let synFakeSpki := (encodeP256Pub65ToSpki pubA).getD (ByteArray.emptyWithCapacity 0)
  let synFakeCert := pushBytes (pushBytes (fromHex "308199a003020102") synFakeSpki) (fromHex "300a06082a8648ce3d040302")
  let synGenRsp := cborEncode (.arr [
    CborVal.i32 0,
    CborVal.opt (some (.arr [
      CborVal.i32 kmOpGenerateKey,
      .arr [
        .arr [
          .bytes blob,
          .arr [],
          .arr [.arr [.bytes synFakeCert]]
        ]
      ]
    ]))
  ])
  let synBeginRsp := cborEncode (.arr [
    CborVal.i32 0,
    CborVal.opt (some (.arr [
      CborVal.i32 kmOpBegin,
      .arr [.arr [.uint 0, .arr [], .neg 42]]
    ]))
  ])
  let synFinishRsp := cborEncode (.arr [
    CborVal.i32 0,
    CborVal.opt (some (.arr [
      CborVal.i32 kmOpFinish,
      .arr [.bytes dh]
    ]))
  ])
  let synErrRsp := cborEncode (.arr [CborVal.i32 kmErrKeymasterNotConfigured, CborVal.opt none])
  let synHwRsp := cborEncode (.arr [
    CborVal.i32 0,
    CborVal.opt (some (.arr [
      CborVal.i32 kmOpGetHwInfo,
      .arr [.arr [
        CborVal.i32 3,
        CborVal.i32 1,
        .text "TEE KeyMint in Rust".toUTF8,
        .text "Google".toUTF8,
        .bool false
      ]]
    ]))
  ])
  cborDecode encSample == some cborSample &&
  buildKmCborGetHwInfoReq == fromHex "821180" &&
  (match parseKmCborRsp kmOpGetHwInfo synHwRsp with
   | .ok bs => parseKmCborGetHwInfo bs == some (3, 1, "TEE KeyMint in Rust", "Google", false)
   | .error _ => false) &&
  appTagCbor == fromHex "3a6ffffda6" &&
  err64Cbor == fromHex "383f" &&
  (buildKmCborGenerateKeyReq "app" .unlocked .agree).size > 32 &&
  (match parseKmCborRsp kmOpGenerateKey synGenRsp with
   | .ok bs => extractKmCborGeneratedKey bs == some (blob, pubA)
   | .error _ => false) &&
  (match parseKmCborRsp kmOpBegin synBeginRsp with
   | .ok [ibrVal] =>
     match ibrVal.asArr with
     | some [_, _, opH] => (buildKmCborFinishReq opH pubB).get! 0 == 0x82
     | _ => false
   | _ => false) &&
  (match parseKmCborRsp kmOpFinish synFinishRsp with
   | .ok [outVal] => outVal.asBytes == some dh
   | _ => false) &&
  (match parseKmCborRsp kmOpGenerateKey synErrRsp with
   | .error (some e, msg) => e == kmErrKeymasterNotConfigured && msg == "km=-64"
   | _ => false)

private def runKatEcdhCheck (dABytes dBBytes expPubA expPubB expDh : ByteArray) : Bool :=
  let dA := AeadKdf.secretBufOfBytes dABytes
  let dB := AeadKdf.secretBufOfBytes dBBytes
  let ok :=
    match p256PublicKeySecret dA, p256PublicKeySecret dB with
    | some pubA, some pubB =>
      pubA == expPubA && pubB == expPubB &&
      p256AgreeSecret dA pubB == some expDh &&
      p256AgreeSecret dB pubA == some expDh &&
      (p256AgreeSecret dA (mkFillBytes 65 0)).isNone
    | _, _ => false
  let _ := SecretBuffer.wipe dA
  let _ := SecretBuffer.wipe dB
  ok

private def runKatEcdsaCheck (xBytes expPubRfc expSigRfc sampleDig : ByteArray) : Bool :=
  let xRfc := AeadKdf.secretBufOfBytes xBytes
  let ok :=
    p256PublicKeySecret xRfc == some expPubRfc &&
    p256SignDigestSecret xRfc sampleDig == some expSigRfc &&
    p256VerifyDigest expPubRfc sampleDig expSigRfc &&
    !p256VerifyDigest expPubRfc (sha256 "tamper".toUTF8) expSigRfc
  let _ := SecretBuffer.wipe xRfc
  ok

def selfTestKeyBackend (scratchBase : UInt64) : BaseIO Bool := do
  -- 1. NIST P-256 ECDH Known-Answer Test (2 keypairs in @* SecretBuffer, verify pub65 & shared secret symmetry + KAT)
  let ecdhOk := runKatEcdhCheck
    (fromHex "c88f01f510d9ac3f70a292daa2316de544e9aab8afe84049c62a9c57862d1433")
    (fromHex "c6ef9c5d78ae012a011164acb397ce2088685d8f06bf9be0b283ab46476bee53")
    (fromHex "04dad0b65394221cf9b051e1feca5787d098dfe637fc90b9ef945d0c37725811805271a0461cdb8252d61f1c456fa3e59ab1f45b33accf5f58389e0577b8990bb3")
    (fromHex "04d12dfb5289c8d4f81208b70270398c342296970a0bccb74c736fc7554494bf6356fbf3ca366cc23e8157854c13c58d6aac23f046ada30f8353e74f33039872ab")
    (fromHex "d6840f6b42f6edafd13116e0e12565202fef8e9ece7dce03812464d04b9442de")
  let expPubA := fromHex "04dad0b65394221cf9b051e1feca5787d098dfe637fc90b9ef945d0c37725811805271a0461cdb8252d61f1c456fa3e59ab1f45b33accf5f58389e0577b8990bb3"

  -- 2. RFC 6979 Section A.2.5 P-256 ECDSA-SHA256 Known-Answer Test ("sample")
  let expPubRfc := fromHex "0460fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb67903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"
  let expSigRfc := fromHex "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"
  let sampleDig := sha256 "sample".toUTF8
  let ecdsaOk := runKatEcdsaCheck
    (fromHex "c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721")
    expPubRfc expSigRfc sampleDig

  -- 3. KeyMint 3.0 wire serialization unit tests:
  --    (a) AuthorizationSet: KM_BOOL is 5B (tag4+u8), KM_DATE is 12B (tag4+u64), KM_BYTES uses indirect pool
  let emptyAuth := serializeAuthSet []
  let sampleAuth := serializeAuthSet [
    .u32 kmTagAlgorithm kmAlgEc,           -- 8 B
    .bool kmTagNoAuthRequired true,        -- 5 B
    .u64 kmTagCreationDatetime 0x0102030405060708, -- 12 B
    .bytes kmTagAppId "app".toUTF8         -- 12 B + 3 B indirect
  ]
  -- indirect: 4 + 3 = 7 B; count: 4 B (=4); elems_size: 4 B (=8+5+12+12=37); elems: 37 B -> total 52 B
  let authSetOk :=
    emptyAuth.size == 12 &&
    SiloPlatform.read32Le emptyAuth 0 == 0 &&
    SiloPlatform.read32Le emptyAuth 4 == 0 &&
    SiloPlatform.read32Le emptyAuth 8 == 0 &&
    sampleAuth.size == 52 &&
    SiloPlatform.read32Le sampleAuth 0 == 3 &&
    sampleAuth.get! 4 == 0x61 && sampleAuth.get! 5 == 0x70 && sampleAuth.get! 6 == 0x70 &&
    SiloPlatform.read32Le sampleAuth 7 == 4 &&
    SiloPlatform.read32Le sampleAuth 11 == 37 &&
    SiloPlatform.read32Le sampleAuth 15 == kmTagAlgorithm &&
    SiloPlatform.read32Le sampleAuth 19 == kmAlgEc &&
    SiloPlatform.read32Le sampleAuth 23 == kmTagNoAuthRequired &&
    sampleAuth.get! 27 == 1 &&
    SiloPlatform.read32Le sampleAuth 28 == kmTagCreationDatetime &&
    SiloPlatform.read64Le sampleAuth 32 == 0x0102030405060708 &&
    SiloPlatform.read32Le sampleAuth 40 == kmTagAppId &&
    SiloPlatform.read32Le sampleAuth 44 == 3 &&
    SiloPlatform.read32Le sampleAuth 48 == 0

  --    (b) KeyMint 3.0 command IDs (no STOP_BIT on req, KM_DELETE_KEY = 22<<2) & request framing
  let fakeBlob := fromHex "deadbeef"
  let genAgreeReq := buildKmGenerateKeyReq "app" .unlocked .agree 4
  let expReq := buildKmExportKeyReq "app" fakeBlob
  let delReq := buildKmDeleteKeyReq fakeBlob
  let finReq := buildKmFinishOpReq 0x1122334455667788 (fromHex "aabb")
  -- expReq = 4 (cmd) + [4+3+4+4+12=27 (addParams)] + 4 (fmt=0) + 8 (blob) = 43 B
  -- finReq = 4 (cmd) + 8 (opHandle) + 4 (sig empty) + 12 (emptyAuth) + 6 (input len=2 + 2B) = 34 B
  let kmWireOk :=
    SiloPlatform.read32Le genAgreeReq 0 == kmCmdGenerateKey &&
    (SiloPlatform.read32Le genAgreeReq 0 &&& kmStopBit) == 0 &&
    SiloPlatform.read32Le delReq 0 == kmCmdDeleteKey &&
    kmCmdDeleteKey == 88 &&
    expReq.size == 43 &&
    SiloPlatform.read32Le expReq 0 == kmCmdExportKey &&
    SiloPlatform.read32Le expReq 31 == kmKeyFormatX509 &&
    SiloPlatform.read32Le expReq 35 == 4 &&
    finReq.size == 34 &&
    SiloPlatform.read32Le finReq 0 == kmCmdFinishOp &&
    SiloPlatform.read64Le finReq 4 == 0x1122334455667788 &&
    SiloPlatform.read32Le finReq 12 == 0 &&
    SiloPlatform.read32Le finReq 28 == 2 &&
    fmtSignedU32 kmErrIncompatiblePurpose == "-3" &&
    fmtSignedU32 kmErrKeymasterNotConfigured == "-64"

  --    (c) 91-byte P-256 X.509 SPKI DER encode/decode round-trip + embedded cert scan
  let spkiOk :=
    match encodeP256Pub65ToSpki expPubA with
    | some spki91 =>
      let fakeCert := pushBytes (pushBytes (fromHex "308199a003020102") spki91) (fromHex "300a06082a8648ce3d040302")
      spki91.size == 91 &&
      spki91.get! 0 == 0x30 && spki91.get! 1 == 0x59 &&
      spki91.get! 25 == 0x00 && spki91.get! 26 == 0x04 &&
      extractP256Pub65FromSpki spki91 == some expPubA &&
      extractP256Pub65FromSpki fakeCert == some expPubA &&
      (encodeP256Pub65ToSpki (mkFillBytes 64 0x04)).isNone
    | none => false

  --    (d) ASN.1 DER ECDSA (r, s) -> raw 64-byte r||s (with leading-zero 33B int & short 31B int)
  let derSigSample := fromHex (
    "3045" ++
    "022100efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716" ++
    "0220f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"
  )
  let derSigShortR := fromHex (
    "3043" ++
    "021f" ++ "11223344556677889900aabbccddeeff11223344556677889900aabbccddee" ++
    "0220" ++ "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20"
  )
  let expShortRaw := fromHex (
    "0011223344556677889900aabbccddeeff11223344556677889900aabbccddee" ++
    "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20"
  )
  let derSigOk :=
    derSigToRaw64 derSigSample == some expSigRfc &&
    derSigToRaw64 derSigShortR == some expShortRaw &&
    derSigToRaw64 expSigRfc == some expSigRfc &&
    (derSigToRaw64 (fromHex "30020200")).isNone

  --    (e) KeyMint 3.0 CBOR AIDL (`kmr_wire`) encode/decode KATs
  let cborOk := selfTestKmCbor

  -- 4. End-to-end 3-tier KeyBackend + VaultStore lifecycle & cross-app isolation on QEMU
  let (be, _) ← VaultStore.mkRamBackend
  let stRef ← VaultStore.init be
  let unlocked ← VaultStore.unlock stRef 0x11223344 0x55667788 0x0102030405060708 0x1112131415161718
  let ctrRef ← IO.mkRef 1
  let cfg : BackendConfig := {
    isQemuVirt := true
    useTrusty := true
    drbgCtrRef := ctrRef
    storeRef := stRef
  }
  let c1 ← create cfg "app.one" "signing_key" .unlocked .preferred .sign
  let c2 ← create cfg "app.two" "agree_key" .unlocked .required .agree
  let c3 ← create cfg "app.one" "dual_key" .unlocked .preferred .agreeAndSign
  let backendOk ←
    match c1, c2, c3 with
    | .ok info1, .ok info2, .ok info3 =>
      let isoReject := match ← publicKey cfg "app.two" "signing_key" with | .error .notFound => true | _ => false
      let sig1 ← sign cfg "app.one" "signing_key" (.message "hello silo".toUTF8)
      let sigOk :=
        match sig1 with
        | .ok s64 => p256VerifyDigest info1.pub65 (sha256 "hello silo".toUTF8) s64
        | .error _ => false
      let dh1 ← agree cfg "app.one" "dual_key" info2.pub65
      let dh2 ← agree cfg "app.two" "agree_key" info3.pub65
      let dhSym :=
        match dh1, dh2 with
        | .ok a, .ok b => a == b && a.size == 32
        | _, _ => false
      let infoCheck :=
        match ← info cfg "app.one" "signing_key" with
        | .ok inf => inf.backed == .el2Vault && inf.pub65 == info1.pub65
        | .error _ => false
      let delCheck := match ← delete cfg "app.one" "signing_key" with | .ok true => true | _ => false
      let goneCheck := match ← publicKey cfg "app.one" "signing_key" with | .error .notFound => true | _ => false
      pure (info1.backed == .el2Vault && info2.backed == .el2Vault && info3.backed == .el2Vault &&
            isoReject && sigOk && dhSym && infoCheck && delCheck && goneCheck)
    | _, _, _ => pure false

  let probeQemu ← probeKeymint true
  let probeOk :=
    probeQemu == "km=UNSUP(qemu) agree=OK(backed=el2Vault,pub=1,agree=1,del=1) sign=OK(backed=el2Vault,pub=1,sign=1,del=1)"
  let allOk := unlocked && ecdhOk && ecdsaOk && authSetOk && kmWireOk && spkiOk && derSigOk && cborOk && backendOk && probeOk
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU KeyBackend : "
    Console.println scratchBase (if allOk then "PASS (P-256 KATs + KM3 wire/CBOR/SPKI/DER + VaultStore)" else "FAIL")
  return allOk

end KeyBackend

@[export silo_sec_self_test]
def selfTestSecAll (scratchBase : UInt64) : BaseIO Bool := do
  let v1 := Vault.selfTestNv1
  let v256 := Vault.selfTestNv1_256
  if scratchBase != 0 then
    Console.puts scratchBase "QEMU Vault256   : "
    Console.println scratchBase (if v1 && v256 then "PASS (SILO_NV1 v1 + 256-bit BLAKE3-KDF)" else "FAIL")
  let vs ← VaultStore.selfTestVaultStore scratchBase
  let se ← SecElem.selfTestSecElem scratchBase
  let tt ← TrustyTipc.selfTestTrustyTipc scratchBase
  let kb ← KeyBackend.selfTestKeyBackend scratchBase
  let ok := v1 && v256 && vs && se && tt && kb
  if scratchBase != 0 then
    if ok then
      Console.println scratchBase "STATUS: ALL SEC CHECKS PASSED!"
    else
      Console.println scratchBase "STATUS: SEC SELF-TEST FAILED!"
  return ok

end SiloEl2
