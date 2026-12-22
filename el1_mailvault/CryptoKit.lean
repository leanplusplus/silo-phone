import Secp.Sha256
import Winnow.Crypto.Sha2
import Winnow.Crypto.AESGCM

/-! # Freestanding Pure-Lean + Hardware CapBroker P-256 CryptoKit Backend for Silo EL1 MailVault v3

Drop-in API-compatible replacement for `mailvault-v3/libs/cryptokit/CryptoKit.lean`
targeting bare-metal ARM64 EL1 inside Silo EL2 Stage-2 (zero 256-bit `Nat` / GMP):
- CSPRNG: Silo EL2 unified `CapBroker` `random.bytes` (`HVC_CAP_CALL = 0x0200`)
- Hardware P-256 `Device.key`: Silo EL2 `CapBroker` `key.{create,public,agree,delete}` backed by
  EL2 `KeyBackend` (KeyMint / `@[secret]` EL2 Vault), so the long-lived device scalar never enters EL1 RAM
- Bulk Epoch NIST P-256 (secp256r1): Constant-time 4-limb `UInt64` Montgomery field + Jacobian curve +
  Okeya-Takagi signed fixed-window scalar multiplication (zero big-`Nat`)
- SHA-256 / HMAC-SHA256 / HKDF-SHA256 / PBKDF2-HMAC-SHA256: `Secp.Sha256` + `Winnow.hmacSha256`
- AES-256-GCM & AES-128-GCM (NIST SP 800-38D): `Winnow.AESGCM`
- HPKE Base Mode (RFC 9180): `DHKEM(P-256, HKDF-SHA256) + HKDF-SHA256 + AES-256-GCM`
  (`0x0010/0x0001/0x0002`, 81 B overhead = 65 B uncompressed `enc` + 16 B tag)
  plus AES-128-GCM (`0x0001`) for RFC 9180 Appendix A.3.1 self-test verification. -/

namespace CryptoKit

@[extern "mv_hvc_rng_bytes"]
private opaque hvcRngBytes (n : UInt32) : BaseIO ByteArray

@[extern "mv_cap_key_create"]
private opaque capKeyCreate (keyId : @& String) : BaseIO ByteArray

@[extern "mv_cap_key_public"]
private opaque capKeyPublic (keyId : @& String) : BaseIO ByteArray

@[extern "mv_cap_key_agree"]
private opaque capKeyAgreePure (keyId : @& String) (peerPub65 : @& ByteArray) : ByteArray

@[extern "mv_cap_key_delete"]
private opaque capKeyDelete (keyId : @& String) : BaseIO UInt8

/-- A key for AES-256-GCM, HMAC-SHA256 and HKDF. -/
structure SymmetricKey where private mk ::
  private bytes : ByteArray

/-- A P-256 key that opens what was sealed to its public key:
    either a pure-Lean software key (bulk epoch keys / ephemeral HPKE / passphrase opener)
    or a hardware-backed `CapBroker` key (`key.{create,public,agree,delete}`, non-exportable). -/
inductive PrivateKey where
  | private software (bytes : ByteArray)
  | private hardware (keyId : String) (pub65 : ByteArray)

/-- A P-256 public key: 65 bytes, uncompressed (X9.63). -/
structure PublicKey where
  bytes : ByteArray
  deriving BEq

instance : Nonempty SymmetricKey := ⟨⟨ByteArray.empty⟩⟩
instance : Nonempty PrivateKey := ⟨PrivateKey.software ByteArray.empty⟩

private def u16Be (v : UInt16) : ByteArray :=
  ByteArray.mk #[(v >>> 8).toUInt8, v.toUInt8]

private def u32Be (v : UInt32) : ByteArray :=
  ByteArray.mk #[(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]

/-! ## Constant-time 4-limb `UInt64` NIST P-256 (zero big-`Nat`) -/

namespace P256

private def m32 : UInt64 := 0xFFFFFFFF

@[inline] private def bit (b : Bool) : UInt64 := if b then 1 else 0

@[inline] private def readU64BE (b : @& ByteArray) (off : Nat) : UInt64 :=
  ((b.get! (off + 0)).toUInt64 <<< 56) |||
  ((b.get! (off + 1)).toUInt64 <<< 48) |||
  ((b.get! (off + 2)).toUInt64 <<< 40) |||
  ((b.get! (off + 3)).toUInt64 <<< 32) |||
  ((b.get! (off + 4)).toUInt64 <<< 24) |||
  ((b.get! (off + 5)).toUInt64 <<< 16) |||
  ((b.get! (off + 6)).toUInt64 <<< 8)  |||
  (b.get! (off + 7)).toUInt64

@[inline] private def pushU64BE (out : ByteArray) (v : UInt64) : ByteArray :=
  out.push (v >>> 56).toUInt8 |>.push (v >>> 48).toUInt8 |>.push (v >>> 40).toUInt8 |>.push (v >>> 32).toUInt8
     |>.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

@[inline] private def mulWide (a b : UInt64) : UInt64 × UInt64 :=
  let a0 := a &&& m32; let a1 := a >>> 32
  let b0 := b &&& m32; let b1 := b >>> 32
  let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& m32) + (p10 &&& m32)
  ((p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)), ((p00 &&& m32) + (mid <<< 32)))

@[inline] private def mulAdd (a b c d : UInt64) : UInt64 × UInt64 :=
  let (h, l) := mulWide a b
  let l1 := l + c
  let h := h + bit (l1 < l)
  let l2 := l1 + d
  (h + bit (l2 < l1), l2)

@[inline] private def adc (a b k : UInt64) : UInt64 × UInt64 :=
  let s := a + b
  let s2 := s + k
  (s2, bit (s < a) + bit (s2 < s))

@[inline] private def sbb (a b k : UInt64) : UInt64 × UInt64 :=
  let d := a - b
  let d2 := d - k
  (d2, bit (a < b) + bit (d < k))

@[inline] private def sel (mask a b : UInt64) : UInt64 := (a &&& mask) ||| (b &&& ~~~ mask)

/-- A field element `x·R mod p`, little-endian 64-bit limbs, always below `p`. -/
structure F where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  deriving BEq, Inhabited

-- Prime modulus p = 2^256 - 2^224 + 2^192 + 2^96 - 1
private def p0 : UInt64 := 0xFFFFFFFFFFFFFFFF
private def p1 : UInt64 := 0x00000000FFFFFFFF
private def p2 : UInt64 := 0x0000000000000000
private def p3 : UInt64 := 0xFFFFFFFF00000001

-- Group order n = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
private def n0 : UInt64 := 0xF3B9CAC2FC632551
private def n1 : UInt64 := 0xBCE6FAADA7179E84
private def n2 : UInt64 := 0xFFFFFFFFFFFFFFFF
private def n3 : UInt64 := 0xFFFFFFFF00000000

private def zero : F := ⟨0, 0, 0, 0⟩
private def one : F := ⟨0x0000000000000001, 0xFFFFFFFF00000000, 0xFFFFFFFFFFFFFFFF, 0x00000000FFFFFFFE⟩
private def R2 : F := ⟨0x0000000000000003, 0xFFFFFFFBFFFFFFFF, 0xFFFFFFFFFFFFFFFE, 0x00000004FFFFFFFD⟩
private def plainOne : F := ⟨1, 0, 0, 0⟩

@[inline] private def condSub (t0 t1 t2 t3 t4 : UInt64) : F :=
  let (s0, k) := sbb t0 p0 0
  let (s1, k) := sbb t1 p1 k
  let (s2, k) := sbb t2 p2 k
  let (s3, k) := sbb t3 p3 k
  let mask : UInt64 := 0 - (t4 ||| (k ^^^ 1))
  ⟨sel mask s0 t0, sel mask s1 t1, sel mask s2 t2, sel mask s3 t3⟩

@[inline] private def step (ai : UInt64) (b : F) (t0 t1 t2 t3 t4 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (c, t0) := mulAdd ai b.a0 t0 0
  let (c, t1) := mulAdd ai b.a1 t1 c
  let (c, t2) := mulAdd ai b.a2 t2 c
  let (c, t3) := mulAdd ai b.a3 t3 c
  let (t4, t5) := adc t4 c 0
  let m := t0
  let (c, _) := mulAdd m p0 t0 0
  let (c, u0) := mulAdd m p1 t1 c
  let (c, u1) := mulAdd m p2 t2 c
  let (c, u2) := mulAdd m p3 t3 c
  let (u3, c2) := adc t4 c 0
  (u0, u1, u2, u3, t5 + c2)

def mul (a b : F) : F :=
  let (t0, t1, t2, t3, t4) := step a.a0 b 0 0 0 0 0
  let (t0, t1, t2, t3, t4) := step a.a1 b t0 t1 t2 t3 t4
  let (t0, t1, t2, t3, t4) := step a.a2 b t0 t1 t2 t3 t4
  let (t0, t1, t2, t3, t4) := step a.a3 b t0 t1 t2 t3 t4
  condSub t0 t1 t2 t3 t4

def add (a b : F) : F :=
  let (s0, k) := adc a.a0 b.a0 0
  let (s1, k) := adc a.a1 b.a1 k
  let (s2, k) := adc a.a2 b.a2 k
  let (s3, k) := adc a.a3 b.a3 k
  condSub s0 s1 s2 s3 k

def sub (a b : F) : F :=
  let (d0, k) := sbb a.a0 b.a0 0
  let (d1, k) := sbb a.a1 b.a1 k
  let (d2, k) := sbb a.a2 b.a2 k
  let (d3, k) := sbb a.a3 b.a3 k
  let mask : UInt64 := 0 - k
  let (e0, c) := adc d0 (p0 &&& mask) 0
  let (e1, c) := adc d1 (p1 &&& mask) c
  let (e2, c) := adc d2 (p2 &&& mask) c
  let (e3, _) := adc d3 (p3 &&& mask) c
  ⟨e0, e1, e2, e3⟩

instance : Add F := ⟨add⟩
instance : Sub F := ⟨sub⟩
instance : Mul F := ⟨mul⟩

def F.neg (a : F) : F := zero - a

@[inline] def F.sel (mask : UInt64) (a b : F) : F :=
  ⟨P256.sel mask a.a0 b.a0, P256.sel mask a.a1 b.a1, P256.sel mask a.a2 b.a2, P256.sel mask a.a3 b.a3⟩

def F.isZero (a : F) : Bool := (a.a0 ||| a.a1 ||| a.a2 ||| a.a3) == 0

/-- `a^(p - 2) mod p` using 4 unboxed `UInt64` limbs of `p - 2` (zero big-`Nat`). -/
def F.inv? (a : F) : Option F :=
  if a.isZero then none
  else some <| Id.run do
    let expLimbs : Array UInt64 := #[p0 - 2, p1, p2, p3]
    let mut r := one
    let mut base := a
    for l in expLimbs do
      let mut w := l
      for _ in [0:64] do
        if (w &&& 1) == 1 then r := r * base
        base := base * base
        w := w >>> 1
    return r

/-- 32 bytes big-endian directly from limbs after leaving Montgomery form (zero big-`Nat`). -/
def F.toBytesBE (a : F) : ByteArray :=
  let b := mul a plainOne
  pushU64BE (pushU64BE (pushU64BE (pushU64BE (ByteArray.emptyWithCapacity 32) b.a3) b.a2) b.a1) b.a0

/-- 32-byte big-endian field element strictly below `p`, directly over 4 limbs (zero big-`Nat`). -/
def F.ofBytesBE? (b : @& ByteArray) (off : Nat := 0) : Option F :=
  if b.size < off + 32 then none
  else
    let x3 := readU64BE b off
    let x2 := readU64BE b (off + 8)
    let x1 := readU64BE b (off + 16)
    let x0 := readU64BE b (off + 24)
    let (_, k) := sbb x0 p0 0
    let (_, k) := sbb x1 p1 k
    let (_, k) := sbb x2 p2 k
    let (_, k) := sbb x3 p3 k
    if k == 0 then none else some (mul ⟨x0, x1, x2, x3⟩ R2)

private def bM : F := ⟨0xD89CDF6229C4BDDF, 0xACF005CD78843090, 0xE5A220ABF7212ED6, 0xDC30061D04874834⟩

structure A where
  x : F
  y : F
  deriving BEq, Inhabited

structure J where
  X : F
  Y : F
  Z : F
  deriving Inhabited

def G : A :=
  ⟨⟨0x79E730D418A9143C, 0x75BA95FC5FEDB601, 0x79FB732B77622510, 0x18905F76A53755C6⟩,
   ⟨0xDDF25357CE95560A, 0x8B4AB8E4BA19E45C, 0xD2E88688DD21F325, 0x8571FF1825885D85⟩⟩

private def J.inf : J := ⟨one, one, zero⟩
private def J.ofA (p : A) : J := ⟨p.x, p.y, one⟩

def onCurve (p : A) : Bool :=
  let x2 := p.x * p.x
  let rhs := x2 * p.x - (p.x + p.x + p.x) + bM
  p.y * p.y == rhs

private def J.double (j : J) : J :=
  let X := j.X; let Y := j.Y; let Z := j.Z
  let delta := Z * Z
  let gamma := Y * Y
  let beta := X * gamma
  let a1 := (X - delta) * (X + delta)
  let alpha := a1 + a1 + a1
  let beta2 := beta + beta; let beta4 := beta2 + beta2; let beta8 := beta4 + beta4
  let X3 := alpha * alpha - beta8
  let yz := Y + Z
  let Z3 := yz * yz - gamma - delta
  let g2 := gamma * gamma
  let g4 := g2 + g2; let g8 := g4 + g4; let g16 := g8 + g8
  let Y3 := alpha * (beta4 - X3) - g16
  ⟨X3, Y3, Z3⟩

private def J.addA (j : J) (p : A) : J :=
  if j.Z.isZero then J.ofA p else
  let X := j.X; let Y := j.Y; let Z := j.Z
  let Z1Z1 := Z * Z
  let H := p.x * Z1Z1 - X
  let R := p.y * Z * Z1Z1 - Y
  if H.isZero then (if R.isZero then j.double else J.inf) else
  let HH := H * H
  let I2 := HH + HH; let I := I2 + I2
  let Jm := H * I
  let r := R + R
  let V := X * I
  let X3 := r * r - Jm - (V + V)
  let Y3 := r * (V - X3) - (Y + Y) * Jm
  let zh := Z + H
  ⟨X3, Y3, zh * zh - Z1Z1 - HH⟩

private def J.add (a b : J) : J :=
  if a.Z.isZero then b else if b.Z.isZero then a else
  let Z1Z1 := a.Z * a.Z
  let Z2Z2 := b.Z * b.Z
  let U1 := a.X * Z2Z2
  let U2 := b.X * Z1Z1
  let S1 := a.Y * b.Z * Z2Z2
  let S2 := b.Y * a.Z * Z1Z1
  let H := U2 - U1
  let R := S2 - S1
  if H.isZero then (if R.isZero then a.double else J.inf) else
  let H2 := H + H
  let I := H2 * H2
  let Jm := H * I
  let r := R + R
  let V := U1 * I
  let X3 := r * r - Jm - (V + V)
  let Y3 := r * (V - X3) - (S1 + S1) * Jm
  let zz := a.Z + b.Z
  ⟨X3, Y3, (zz * zz - Z1Z1 - Z2Z2) * H⟩

private def J.toA? (j : J) : Option A :=
  if j.Z.isZero then none else
  match j.Z.inv? with
  | some w => let w2 := w * w; some ⟨j.X * w2, j.Y * w2 * w⟩
  | none => none

private def toAs? (js : Array J) : Option (Array A) := Id.run do
  let mut pre : Array F := Array.mkEmpty js.size
  let mut acc := one
  for j in js do
    acc := acc * j.Z
    pre := pre.push acc
  let some inv := acc.inv? | return none
  let mut out : Array A := Array.replicate js.size default
  let mut w := inv
  for i' in [0:js.size] do
    let i := js.size - 1 - i'
    let zi := if i == 0 then w else w * pre[i - 1]!
    w := w * js[i]!.Z
    let z2 := zi * zi
    out := out.set! i ⟨js[i]!.X * z2, js[i]!.Y * z2 * zi⟩
  return some out

private def scalarLimbs (k : @& ByteArray) : Array UInt64 :=
  #[readU64BE k 24, readU64BE k 16, readU64BE k 8, readU64BE k 0]

private def oddScalar (k : Array UInt64) : Array UInt64 :=
  let k0 : UInt64 := k[0]!
  let mask : UInt64 := (0 : UInt64) - ((k0 &&& 1) ^^^ 1)
  let (s0, c) := adc k[0]! (n0 &&& mask) 0
  let (s1, c) := adc k[1]! (n1 &&& mask) c
  let (s2, c) := adc k[2]! (n2 &&& mask) c
  let (s3, c) := adc k[3]! (n3 &&& mask) c
  #[s0, s1, s2, s3, c]

@[inline] private def window5 (k : Array UInt64) (b : Nat) : UInt64 :=
  let limb := b / 64
  let off := (b % 64).toUInt64
  let lo := k[limb]! >>> off
  let hi := if off ≥ 60 then k.getD (limb + 1) 0 <<< ((64 : UInt64) - off) else 0
  (lo ||| hi) &&& 31

@[inline] private def digit (k : Array UInt64) (i : Nat) : UInt64 × UInt64 :=
  let v := window5 k (4 * i) ||| 1
  let neg : UInt64 := 0 - bit (v < 16)
  let mag := sel neg (16 - v) (v - 16)
  ((mag - 1) >>> 1, neg)

private def selectA (tab : Array A) (idx : UInt64) : A := Id.run do
  let mut out : A := default
  for j in [0:tab.size] do
    let mask : UInt64 := 0 - bit (j.toUInt64 == idx)
    out := ⟨F.sel mask tab[j]!.x out.x, F.sel mask tab[j]!.y out.y⟩
  return out

private def oddTable? (p : A) : Option (Array A) := do
  let p2 := (J.ofA p).double
  let mut js : Array J := #[J.ofA p]
  for i in [1:8] do js := js.push (js[i - 1]!.add p2)
  toAs? js

def mulPt (k : @& ByteArray) (p : A) : Option A := do
  let tab ← oddTable? p
  let ks := oddScalar (scalarLimbs k)
  let r := Id.run do
    let mut acc := J.ofA tab[0]!
    for i' in [0:64] do
      let i := 63 - i'
      acc := acc.double.double.double.double
      let (idx, neg) := digit ks i
      let q := selectA tab idx
      acc := acc.addA ⟨q.x, F.sel neg q.y.neg q.y⟩
    return acc
  r.toA?

def mulG (k : @& ByteArray) : Option A := mulPt k G

def encode (p : A) : ByteArray := (ByteArray.mk #[4]) ++ p.x.toBytesBE ++ p.y.toBytesBE

def decode? (b : @& ByteArray) : Option A := do
  if b.size != 65 || b.get! 0 != 4 then none
  let x ← F.ofBytesBE? b 1
  let y ← F.ofBytesBE? b 33
  let p : A := ⟨x, y⟩
  if onCurve p then some p else none

def ecdh? (d : @& ByteArray) (q : A) : Option ByteArray :=
  (mulPt d q).map (·.x.toBytesBE)

/-- True iff `k` is 32 bytes representing `0 < k < n` (pure 4-limb check, zero big-`Nat`). -/
def validScalar (k : @& ByteArray) : Bool :=
  if k.size != 32 then false
  else
    let k3 := readU64BE k 0
    let k2 := readU64BE k 8
    let k1 := readU64BE k 16
    let k0 := readU64BE k 24
    if (k0 ||| k1 ||| k2 ||| k3) == 0 then false
    else
      let (_, borrow) := sbb k0 n0 0
      let (_, borrow) := sbb k1 n1 borrow
      let (_, borrow) := sbb k2 n2 borrow
      let (_, borrow) := sbb k3 n3 borrow
      borrow == 1

end P256

/-! ## Public CryptoKit API -/

/-- Raw deflate (RFC 1951): Phase 1 stub (search index compression unused on Silo). -/
def packed (_x : ByteArray) : Option ByteArray := none
def unpacked (_x : ByteArray) (_most : Nat := 256 * 1024 * 1024) : Option ByteArray := none

/-- `n` bytes from the Silo EL2 unified `CapBroker` (`random.bytes`). -/
def random (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  while out.size < n do
    let rem := n - out.size
    let take := if rem > 64 then 64 else rem
    let chunk ← hvcRngBytes take.toUInt32
    if chunk.size == 0 then
      throw (IO.userError "EL2 CSPRNG unavailable")
    for i in [:chunk.size] do
      out := out.push (chunk.get! i)
  return out

def sha256 (x : ByteArray) : ByteArray := Winnow.sha256 x

private def hkdfExtract (salt ikm : ByteArray) : ByteArray :=
  let s := if salt.isEmpty then ByteArray.mk (Array.replicate 32 0) else salt
  Winnow.hmacSha256 s ikm

private def hkdfExpand (prk info : ByteArray) (length : Nat) : ByteArray := Id.run do
  let blocks := (length + 31) / 32
  let mut out := ByteArray.emptyWithCapacity (blocks * 32)
  let mut t := ByteArray.empty
  for i in [1 : blocks + 1] do
    t := Winnow.hmacSha256 prk (t ++ info ++ ByteArray.mk #[i.toUInt8])
    out := out ++ t
  return out.extract 0 length

/-- HKDF-SHA256 over bytes that are no key yet (a passphrase's). `none` for a length of 0, or over 8,160. -/
def hkdf (ikm salt info : ByteArray) (length : Nat) : Option ByteArray :=
  if length == 0 || length > 8160 then none
  else some (hkdfExpand (hkdfExtract salt ikm) info length)

/-- Fast single-block (32-byte) PBKDF2-HMAC-SHA256 precomputing ipad/opad SHA-256 states. -/
private def pbkdf2HmacSha256 (password salt : ByteArray) (rounds : Nat) : ByteArray := Id.run do
  let key := if password.size > 64 then sha256 password else password
  let mut ipad := ByteArray.emptyWithCapacity 64
  let mut opad := ByteArray.emptyWithCapacity 64
  for i in [0:64] do
    let kb := if i < key.size then key.get! i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
  let stI := Secp.Sha256.compress Secp.Sha256.H0 ipad 0
  let stO := Secp.Sha256.compress Secp.Sha256.H0 opad 0
  let u1 := Winnow.hmacSha256 password (salt ++ u32Be 1)
  let mut t0 := (u1.get! 0).toUInt32 <<< 24 ||| (u1.get! 1).toUInt32 <<< 16 ||| (u1.get! 2).toUInt32 <<< 8 ||| (u1.get! 3).toUInt32
  let mut t1 := (u1.get! 4).toUInt32 <<< 24 ||| (u1.get! 5).toUInt32 <<< 16 ||| (u1.get! 6).toUInt32 <<< 8 ||| (u1.get! 7).toUInt32
  let mut t2 := (u1.get! 8).toUInt32 <<< 24 ||| (u1.get! 9).toUInt32 <<< 16 ||| (u1.get! 10).toUInt32 <<< 8 ||| (u1.get! 11).toUInt32
  let mut t3 := (u1.get! 12).toUInt32 <<< 24 ||| (u1.get! 13).toUInt32 <<< 16 ||| (u1.get! 14).toUInt32 <<< 8 ||| (u1.get! 15).toUInt32
  let mut t4 := (u1.get! 16).toUInt32 <<< 24 ||| (u1.get! 17).toUInt32 <<< 16 ||| (u1.get! 18).toUInt32 <<< 8 ||| (u1.get! 19).toUInt32
  let mut t5 := (u1.get! 20).toUInt32 <<< 24 ||| (u1.get! 21).toUInt32 <<< 16 ||| (u1.get! 22).toUInt32 <<< 8 ||| (u1.get! 23).toUInt32
  let mut t6 := (u1.get! 24).toUInt32 <<< 24 ||| (u1.get! 25).toUInt32 <<< 16 ||| (u1.get! 26).toUInt32 <<< 8 ||| (u1.get! 27).toUInt32
  let mut t7 := (u1.get! 28).toUInt32 <<< 24 ||| (u1.get! 29).toUInt32 <<< 16 ||| (u1.get! 30).toUInt32 <<< 8 ||| (u1.get! 31).toUInt32
  let mut cur : Secp.Sha256.State := ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩
  let mut blk := ByteArray.mk (Array.replicate 64 0)
  blk := blk.set! 32 0x80
  blk := blk.set! 62 0x03
  blk := blk.set! 63 0x00
  let setWord (b : ByteArray) (off : Nat) (w : UInt32) : ByteArray :=
    let b := b.set! (off + 0) (w >>> 24).toUInt8
    let b := b.set! (off + 1) (w >>> 16).toUInt8
    let b := b.set! (off + 2) (w >>> 8).toUInt8
    b.set! (off + 3) w.toUInt8
  let putState (b : ByteArray) (s : Secp.Sha256.State) : ByteArray :=
    setWord (setWord (setWord (setWord (setWord (setWord (setWord (setWord b 0 s.h0) 4 s.h1) 8 s.h2) 12 s.h3) 16 s.h4) 20 s.h5) 24 s.h6) 28 s.h7
  for _ in [1:rounds] do
    blk := putState blk cur
    let inner := Secp.Sha256.compress stI blk 0
    blk := putState blk inner
    cur := Secp.Sha256.compress stO blk 0
    t0 := t0 ^^^ cur.h0
    t1 := t1 ^^^ cur.h1
    t2 := t2 ^^^ cur.h2
    t3 := t3 ^^^ cur.h3
    t4 := t4 ^^^ cur.h4
    t5 := t5 ^^^ cur.h5
    t6 := t6 ^^^ cur.h6
    t7 := t7 ^^^ cur.h7
  return (⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ : Secp.Sha256.State).toBytes

namespace SymmetricKey

def random : IO SymmetricKey := return ⟨← CryptoKit.random 32⟩

def ofBytes? (x : ByteArray) : Option SymmetricKey :=
  if x.size == 32 then some ⟨x⟩ else none

def ofPassword? (password salt : ByteArray) (rounds : Nat) : Option SymmetricKey :=
  if password.isEmpty || salt.isEmpty || rounds == 0 || rounds ≥ UInt32.size then none
  else some ⟨pbkdf2HmacSha256 password salt rounds⟩

def toBytes (k : SymmetricKey) : ByteArray := k.bytes

def derive (k : SymmetricKey) (info : ByteArray) (salt : ByteArray := .empty) : SymmetricKey :=
  ⟨hkdfExpand (hkdfExtract salt k.bytes) info 32⟩

def hmac (k : SymmetricKey) (x : ByteArray) : ByteArray :=
  Winnow.hmacSha256 k.bytes x

def «seal» (k : SymmetricKey) (nonce aad plain : ByteArray) : Option ByteArray :=
  if nonce.size != 12 then none
  else match Winnow.AESGCM.seal k.bytes plain nonce aad with
    | .ok box => some (box.ciphertext ++ box.tag)
    | .error _ => none

def «open» (k : SymmetricKey) (nonce aad sealed : ByteArray) : Option ByteArray :=
  if nonce.size != 12 || sealed.size < 16 then none
  else
    let ct := sealed.extract 0 (sealed.size - 16)
    let tag := sealed.extract (sealed.size - 16) sealed.size
    match Winnow.AESGCM.open k.bytes { nonce, ciphertext := ct, tag } aad with
    | .ok pt => some pt
    | .error _ => none

end SymmetricKey

/-! ## RFC 9180 HPKE Base Mode: DHKEM(P-256, HKDF-SHA256) + HKDF-SHA256 + AES-GCM -/

private def kemSuite : ByteArray := "KEM".toUTF8 ++ u16Be 0x0010

private def hpkeSuite (aeadId : UInt16) : ByteArray :=
  "HPKE".toUTF8 ++ u16Be 0x0010 ++ u16Be 0x0001 ++ u16Be aeadId

private def labeledExtract (suite salt : ByteArray) (label : String) (ikm : ByteArray) : ByteArray :=
  hkdfExtract salt ("HPKE-v1".toUTF8 ++ suite ++ label.toUTF8 ++ ikm)

private def labeledExpand (suite prk : ByteArray) (label : String) (info : ByteArray) (len : Nat) : ByteArray :=
  hkdfExpand prk (u16Be len.toUInt16 ++ "HPKE-v1".toUTF8 ++ suite ++ label.toUTF8 ++ info) len

private def hpkeShared (dh enc pkR : ByteArray) : ByteArray :=
  let eaePrk := labeledExtract kemSuite .empty "eae_prk" dh
  labeledExpand kemSuite eaePrk "shared_secret" (enc ++ pkR) 32

private def hpkeKeyNonce (aeadId : UInt16) (keyLen : Nat) (shared info : ByteArray) : ByteArray × ByteArray :=
  let suite := hpkeSuite aeadId
  let pskIdHash := labeledExtract suite .empty "psk_id_hash" .empty
  let infoHash := labeledExtract suite .empty "info_hash" info
  let ctx := ByteArray.mk #[0] ++ pskIdHash ++ infoHash
  let secret := labeledExtract suite shared "secret" .empty
  (labeledExpand suite secret "key" ctx keyLen, labeledExpand suite secret "base_nonce" ctx 12)

private def hpkeOpenSuite (aeadId : UInt16) (keyLen : Nat) (skBytes info aad sealed : ByteArray) : Option ByteArray := do
  guard (P256.validScalar skBytes && sealed.size ≥ 65 + 16)
  let enc := sealed.extract 0 65
  let ctTag := sealed.extract 65 sealed.size
  let encPt ← P256.decode? enc
  let pkRPt ← P256.mulG skBytes
  let pkR := P256.encode pkRPt
  let dh ← P256.ecdh? skBytes encPt
  let shared := hpkeShared dh enc pkR
  let (key, nonce) := hpkeKeyNonce aeadId keyLen shared info
  let ct := ctTag.extract 0 (ctTag.size - 16)
  let tag := ctTag.extract (ctTag.size - 16) ctTag.size
  match Winnow.AESGCM.open key { nonce, ciphertext := ct, tag } aad with
  | .ok pt => some pt
  | .error _ => none

private def hpkeOpenHardware (aeadId : UInt16) (keyLen : Nat) (keyId : String) (pkR info aad sealed : ByteArray) : Option ByteArray := do
  guard (pkR.size == 65 && sealed.size ≥ 65 + 16)
  let enc := sealed.extract 0 65
  let ctTag := sealed.extract 65 sealed.size
  let _ ← P256.decode? enc
  let dh := capKeyAgreePure keyId enc
  guard (dh.size == 32)
  let shared := hpkeShared dh enc pkR
  let (key, nonce) := hpkeKeyNonce aeadId keyLen shared info
  let ct := ctTag.extract 0 (ctTag.size - 16)
  let tag := ctTag.extract (ctTag.size - 16) ctTag.size
  match Winnow.AESGCM.open key { nonce, ciphertext := ct, tag } aad with
  | .ok pt => some pt
  | .error _ => none

namespace PrivateKey

partial def generate : IO PrivateKey := do
  let b ← CryptoKit.random 32
  if P256.validScalar b then return .software b else generate

def ofBytes? (x : ByteArray) : Option PrivateKey :=
  if P256.validScalar x then some (.software x) else none

def createHardware (keyId : String) : IO (Option PrivateKey) := do
  let pub ← capKeyCreate keyId
  if pub.size == 65 && (P256.decode? pub).isSome then
    return some (.hardware keyId pub)
  return none

def loadHardware (keyId : String) : IO (Option PrivateKey) := do
  let pub ← capKeyPublic keyId
  if pub.size == 65 && (P256.decode? pub).isSome then
    return some (.hardware keyId pub)
  return none

def deleteHardware (keyId : String) : IO Bool := do
  let r ← capKeyDelete keyId
  return r != 0

def isHardware : PrivateKey → Bool
  | .hardware _ _ => true
  | .software _ => false

def toBytes : PrivateKey → ByteArray
  | .software bytes => bytes
  | .hardware _ _ => ByteArray.empty

def publicKey : PrivateKey → PublicKey
  | .software bytes => ⟨match P256.mulG bytes with | some p => P256.encode p | none => ByteArray.empty⟩
  | .hardware _ pub65 => ⟨pub65⟩

def «open» (k : PrivateKey) (info aad sealed : ByteArray) : Option ByteArray :=
  match k with
  | .software bytes => hpkeOpenSuite 0x0002 32 bytes info aad sealed
  | .hardware keyId pub65 => hpkeOpenHardware 0x0002 32 keyId pub65 info aad sealed

def openWithSuiteOfRFC9180A3 (k : PrivateKey) (info aad sealed : ByteArray) : Option ByteArray :=
  match k with
  | .software bytes => hpkeOpenSuite 0x0001 16 bytes info aad sealed
  | .hardware keyId pub65 => hpkeOpenHardware 0x0001 16 keyId pub65 info aad sealed

end PrivateKey

def PublicKey.seal (k : PublicKey) (info aad plain : ByteArray) : IO (Option ByteArray) := do
  let some pkRPt := P256.decode? k.bytes | return none
  let skE ← PrivateKey.generate
  let skBytes := skE.toBytes
  let some encPt := P256.mulG skBytes | return none
  let enc := P256.encode encPt
  let some dh := P256.ecdh? skBytes pkRPt | return none
  let shared := hpkeShared dh enc k.bytes
  let (key, nonce) := hpkeKeyNonce 0x0002 32 shared info
  match Winnow.AESGCM.seal key plain nonce aad with
  | .ok box => return some (enc ++ box.ciphertext ++ box.tag)
  | .error _ => return none

end CryptoKit
