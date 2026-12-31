import SiloNet.Packet
import Secp.Sha256

/-! # SiloNet.Wpa3Sae — Pure, Hardware-Agnostic WPA3-SAE (RFC 9380 H2E + HnP, NIST P-256 Group 19)

Self-contained freestanding Lean 4 implementation with ZERO `Nat > 2^64` (no GMP `mpz` symbols),
ZERO MMIO/HAL/`BaseIO`, and ZERO dependency on `SiloEl2.Tls13` or `SiloEl2.Console`:
- Constant-time NIST P-256 (`secp256r1`) `U256` / `U320` / `U512` modular arithmetic & complete
  projective `P256Pt` point operations (Renes-Costello-Batina 2015 Alg 4).
- Pure-ByteArray HMAC-SHA256, HKDF-SHA256, IEEE 802.11 KDF-SHA256, SSWU H2E, HnP,
  SAE Commit / Confirm, and SHA-256 PTK-384 derivation. -/

namespace SiloNet

namespace Wpa3Sae

open SiloNet.Packet

/-! ## 1. Self-Contained Constant-Time NIST P-256 (`U256` / `U320` / `U512` / `P256Pt`) -/

private def mask32 : UInt64 := 0xFFFFFFFF

structure U256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving Inhabited

structure U320 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  deriving Inhabited

structure U512 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  deriving Inhabited

def u256Zero : U256 := ⟨0, 0, 0, 0⟩
def u256One  : U256 := ⟨1, 0, 0, 0⟩

@[inline] def ctIsZero64 (x : UInt64) : UInt64 :=
  (((x ||| ((0 : UInt64) - x)) >>> 63) ^^^ 1)

@[inline] def u256IsZero (a : U256) : UInt64 :=
  ctIsZero64 (a.w0 ||| a.w1 ||| a.w2 ||| a.w3)

@[inline] def u256Eq (a b : U256) : UInt64 :=
  ctIsZero64 ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3))

@[inline] def u256Cmov (dst src : U256) (sel : UInt64) : U256 :=
  let m : UInt64 := (0 : UInt64) - (sel &&& 1)
  ⟨dst.w0 ^^^ (m &&& (dst.w0 ^^^ src.w0)),
   dst.w1 ^^^ (m &&& (dst.w1 ^^^ src.w1)),
   dst.w2 ^^^ (m &&& (dst.w2 ^^^ src.w2)),
   dst.w3 ^^^ (m &&& (dst.w3 ^^^ src.w3))⟩

@[inline] def u320Cmov (dst src : U320) (sel : UInt64) : U320 :=
  let m : UInt64 := (0 : UInt64) - (sel &&& 1)
  ⟨dst.w0 ^^^ (m &&& (dst.w0 ^^^ src.w0)),
   dst.w1 ^^^ (m &&& (dst.w1 ^^^ src.w1)),
   dst.w2 ^^^ (m &&& (dst.w2 ^^^ src.w2)),
   dst.w3 ^^^ (m &&& (dst.w3 ^^^ src.w3)),
   dst.w4 ^^^ (m &&& (dst.w4 ^^^ src.w4))⟩

@[inline] private def addc64 (a b cin : UInt64) : UInt64 × UInt64 :=
  let s1 := a + b
  let c1 : UInt64 := if s1 < a then 1 else 0
  let s2 := s1 + cin
  let c2 : UInt64 := if s2 < s1 then 1 else 0
  (s2, c1 + c2)

@[inline] private def subb64 (a b bin : UInt64) : UInt64 × UInt64 :=
  let d1 := a - b
  let b1 : UInt64 := if a < b then 1 else 0
  let d2 := d1 - bin
  let b2 : UInt64 := if d1 < bin then 1 else 0
  (d2, b1 + b2)

def u256AddC (a b : U256) : U256 × UInt64 :=
  let (r0, c0) := addc64 a.w0 b.w0 0
  let (r1, c1) := addc64 a.w1 b.w1 c0
  let (r2, c2) := addc64 a.w2 b.w2 c1
  let (r3, c3) := addc64 a.w3 b.w3 c2
  (⟨r0, r1, r2, r3⟩, c3)

def u256SubB (a b : U256) : U256 × UInt64 :=
  let (r0, b0) := subb64 a.w0 b.w0 0
  let (r1, b1) := subb64 a.w1 b.w1 b0
  let (r2, b2) := subb64 a.w2 b.w2 b1
  let (r3, b3) := subb64 a.w3 b.w3 b2
  (⟨r0, r1, r2, r3⟩, b3)

def u320Add (a b : U320) : U320 :=
  let (r0, c0) := addc64 a.w0 b.w0 0
  let (r1, c1) := addc64 a.w1 b.w1 c0
  let (r2, c2) := addc64 a.w2 b.w2 c1
  let (r3, c3) := addc64 a.w3 b.w3 c2
  let (r4, _)  := addc64 a.w4 b.w4 c3
  ⟨r0, r1, r2, r3, r4⟩

def u320SubB (a b : U320) : U320 × UInt64 :=
  let (r0, b0) := subb64 a.w0 b.w0 0
  let (r1, b1) := subb64 a.w1 b.w1 b0
  let (r2, b2) := subb64 a.w2 b.w2 b1
  let (r3, b3) := subb64 a.w3 b.w3 b2
  let (r4, b4) := subb64 a.w4 b.w4 b3
  (⟨r0, r1, r2, r3, r4⟩, b4)

@[inline] def u256Lt (a b : U256) : UInt64 := (u256SubB a b).2
@[inline] def u256Ge (a b : U256) : UInt64 := (u256Lt a b) ^^^ 1

@[inline] def u256Bit (a : U256) (idx : Nat) : UInt64 :=
  let w := if idx < 64 then a.w0 else if idx < 128 then a.w1 else if idx < 192 then a.w2 else a.w3
  (w >>> (idx &&& 63).toUInt64) &&& 1

@[inline] def u256Shl1 (a : U256) (inBit : UInt64) : U256 × UInt64 :=
  let top := a.w3 >>> 63
  let r0 := (a.w0 <<< 1) ||| (inBit &&& 1)
  let r1 := (a.w1 <<< 1) ||| (a.w0 >>> 63)
  let r2 := (a.w2 <<< 1) ||| (a.w1 >>> 63)
  let r3 := (a.w3 <<< 1) ||| (a.w2 >>> 63)
  (⟨r0, r1, r2, r3⟩, top)

@[inline] private def mul64to128 (a b : UInt64) : UInt64 × UInt64 :=
  let a0 := a &&& mask32; let a1 := a >>> 32
  let b0 := b &&& mask32; let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid : UInt64 := (p00 >>> 32) + (p01 &&& mask32) + (p10 &&& mask32)
  let lo := (p00 &&& mask32) ||| ((mid &&& mask32) <<< 32)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  (lo, hi)

@[inline] private def mulAcc (acc a b cin : UInt64) : UInt64 × UInt64 :=
  let (lo, hi) := mul64to128 a b
  let (s1, c1) := addc64 acc lo cin
  (s1, hi + c1)

def u256Mul (a b : U256) : U512 :=
  let (t0, c01) := mul64to128 a.w0 b.w0
  let (t1, c02) := mulAcc 0 a.w0 b.w1 c01
  let (t2, c03) := mulAcc 0 a.w0 b.w2 c02
  let (t3, t4a) := mulAcc 0 a.w0 b.w3 c03
  let (t1, c11) := mulAcc t1 a.w1 b.w0 0
  let (t2, c12) := mulAcc t2 a.w1 b.w1 c11
  let (t3, c13) := mulAcc t3 a.w1 b.w2 c12
  let (t4, t5a) := mulAcc t4a a.w1 b.w3 c13
  let (t2, c21) := mulAcc t2 a.w2 b.w0 0
  let (t3, c22) := mulAcc t3 a.w2 b.w1 c21
  let (t4, c23) := mulAcc t4 a.w2 b.w2 c22
  let (t5, t6a) := mulAcc t5a a.w2 b.w3 c23
  let (t3, c31) := mulAcc t3 a.w3 b.w0 0
  let (t4, c32) := mulAcc t4 a.w3 b.w1 c31
  let (t5, c33) := mulAcc t5 a.w3 b.w2 c32
  let (t6, t7)  := mulAcc t6a a.w3 b.w3 c33
  ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

@[inline] private def u512Word (x : U512) (wi : Nat) : UInt64 :=
  match wi with
  | 0 => x.w0 | 1 => x.w1 | 2 => x.w2 | 3 => x.w3
  | 4 => x.w4 | 5 => x.w5 | 6 => x.w6 | _ => x.w7

/-- Constant-time 512-to-256 modular reduction `x mod m` (valid for any `2^252 <= m < 2^256`). -/
def u512Mod256 (x : U512) (m : U256) : U256 := Id.run do
  let mut rem := u256Zero
  for wi in [:8] do
    let w := u512Word x (7 - wi)
    for bi in [:64] do
      let b := (w >>> (63 - bi).toUInt64) &&& 1
      let (sh, top) := u256Shl1 rem b
      let (sub, borrow) := u256SubB sh m
      let ge := top ||| (borrow ^^^ 1)
      rem := u256Cmov sh sub ge
  return rem

def u256FromBeBytes (ba : @& ByteArray) (off : Nat) : U256 := Id.run do
  let mut w3 : UInt64 := 0
  let mut w2 : UInt64 := 0
  let mut w1 : UInt64 := 0
  let mut w0 : UInt64 := 0
  for i in [:8] do
    w3 := (w3 <<< 8) ||| (byteAt ba (off + i)).toUInt64
    w2 := (w2 <<< 8) ||| (byteAt ba (off + 8 + i)).toUInt64
    w1 := (w1 <<< 8) ||| (byteAt ba (off + 16 + i)).toUInt64
    w0 := (w0 <<< 8) ||| (byteAt ba (off + 24 + i)).toUInt64
  return ⟨w0, w1, w2, w3⟩

def u256ToBeBytes (x : U256) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:8] do out := out.push ((x.w3 >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  for i in [:8] do out := out.push ((x.w2 >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  for i in [:8] do out := out.push ((x.w1 >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  for i in [:8] do out := out.push ((x.w0 >>> ((7 - i) * 8).toUInt64) &&& 0xFF).toUInt8
  return out

/-- Parses a big-endian byte array (up to 64 bytes, e.g. 32B or 48B) into a `U512`. -/
def u512FromBeBytes (ba : @& ByteArray) : U512 := Id.run do
  let n := min ba.size 64
  let pad := 64 - n
  let mut buf := ByteArray.emptyWithCapacity 64
  for _ in [:pad] do buf := buf.push 0
  for i in [:n] do buf := buf.push (byteAt ba (ba.size - n + i))
  let rdW (off : Nat) : UInt64 := Id.run do
    let mut w : UInt64 := 0
    for i in [:8] do
      w := (w <<< 8) ||| (byteAt buf (off + i)).toUInt64
    return w
  return ⟨rdW 56, rdW 48, rdW 40, rdW 32, rdW 24, rdW 16, rdW 8, rdW 0⟩

def p256P : U256 := ⟨0xFFFFFFFFFFFFFFFF, 0x00000000FFFFFFFF, 0x0000000000000000, 0xFFFFFFFF00000001⟩
def p256B : U256 := ⟨0x3BCE3C3E27D2604B, 0x651D06B0CC53B0F6, 0xB3EBBD55769886BC, 0x5AC635D8AA3A93E7⟩
def p256N : U256 := ⟨0xF3B9CAC2FC632551, 0xBCE6FAADA7179E84, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF00000000⟩
def p256NMinus1 : U256 := ⟨0xF3B9CAC2FC632550, 0xBCE6FAADA7179E84, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF00000000⟩
def p256PMinus2 : U256 := ⟨0xFFFFFFFFFFFFFFFD, 0x00000000FFFFFFFF, 0x0000000000000000, 0xFFFFFFFF00000001⟩
def p256P4_320 : U320 := ⟨0xFFFFFFFFFFFFFFFC, 0x00000003FFFFFFFF, 0x0000000000000000, 0xFFFFFFFC00000004, 3⟩
def p256P320   : U320 := ⟨p256P.w0, p256P.w1, p256P.w2, p256P.w3, 0⟩

def p256Add (a b : U256) : U256 :=
  let (s, c) := u256AddC a b
  let (d, br) := u256SubB s p256P
  let ge := c ||| (br ^^^ 1)
  u256Cmov s d ge

def p256Sub (a b : U256) : U256 :=
  let (d, br) := u256SubB a b
  let (dPlusP, _) := u256AddC d p256P
  u256Cmov d dPlusP br

@[inline] private def pack32x8 (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) : U320 :=
  ⟨(w0 &&& mask32) ||| ((w1 &&& mask32) <<< 32),
   (w2 &&& mask32) ||| ((w3 &&& mask32) <<< 32),
   (w4 &&& mask32) ||| ((w5 &&& mask32) <<< 32),
   (w6 &&& mask32) ||| ((w7 &&& mask32) <<< 32),
   0⟩

def p256Reduce (x : U512) : U256 := Id.run do
  let c0  := x.w0 &&& mask32; let c1  := x.w0 >>> 32
  let c2  := x.w1 &&& mask32; let c3  := x.w1 >>> 32
  let c4  := x.w2 &&& mask32; let c5  := x.w2 >>> 32
  let c6  := x.w3 &&& mask32; let c7  := x.w3 >>> 32
  let c8  := x.w4 &&& mask32; let c9  := x.w4 >>> 32
  let c10 := x.w5 &&& mask32; let c11 := x.w5 >>> 32
  let c12 := x.w6 &&& mask32; let c13 := x.w6 >>> 32
  let c14 := x.w7 &&& mask32; let c15 := x.w7 >>> 32
  let t  := pack32x8 c0  c1  c2  c3  c4  c5  c6  c7
  let s1 := pack32x8 0   0   0   c11 c12 c13 c14 c15
  let s2 := pack32x8 0   0   0   c12 c13 c14 c15 0
  let s3 := pack32x8 c8  c9  c10 0   0   0   c14 c15
  let s4 := pack32x8 c9  c10 c11 c13 c14 c15 c13 c8
  let d1 := pack32x8 c11 c12 c13 0   0   0   c8  c10
  let d2 := pack32x8 c12 c13 c14 c15 0   0   c9  c11
  let d3 := pack32x8 c13 c14 c15 c8  c9  c10 0   c12
  let d4 := pack32x8 c14 c15 0   c9  c10 c11 0   c13
  let mut acc := u320Add t s1
  acc := u320Add acc s1
  acc := u320Add acc s2
  acc := u320Add acc s2
  acc := u320Add acc s3
  acc := u320Add acc s4
  acc := u320Add acc p256P4_320
  acc := (u320SubB acc d1).1
  acc := (u320SubB acc d2).1
  acc := (u320SubB acc d3).1
  acc := (u320SubB acc d4).1
  for _ in [:12] do
    let (sub, br) := u320SubB acc p256P320
    acc := u320Cmov acc sub (br ^^^ 1)
  return ⟨acc.w0, acc.w1, acc.w2, acc.w3⟩

@[inline] def p256Mul (a b : U256) : U256 := p256Reduce (u256Mul a b)
@[inline] def p256Sq (a : U256) : U256 := p256Reduce (u256Mul a a)

def p256Inv (a : U256) : U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    let bit := u256Bit p256PMinus2 i
    res := u256Cmov res (p256Mul res base) bit
    base := p256Sq base
  return res

structure P256Pt where
  x : U256
  y : U256
  z : U256
  deriving Inhabited

def p256Id : P256Pt := ⟨u256Zero, u256One, u256Zero⟩

@[inline] def p256PtCmov (dst src : P256Pt) (sel : UInt64) : P256Pt :=
  ⟨u256Cmov dst.x src.x sel, u256Cmov dst.y src.y sel, u256Cmov dst.z src.z sel⟩

/-- Renes-Costello-Batina (2015, Alg 4) complete projective addition on P-256 (`a = -3`). -/
def p256PtAdd (p q : P256Pt) : P256Pt :=
  let t0 := p256Mul p.x q.x
  let t1 := p256Mul p.y q.y
  let t2 := p256Mul p.z q.z
  let t3 := p256Mul (p256Add p.x p.y) (p256Add q.x q.y)
  let t3 := p256Sub t3 (p256Add t0 t1)
  let t4 := p256Mul (p256Add p.y p.z) (p256Add q.y q.z)
  let t4 := p256Sub t4 (p256Add t1 t2)
  let y3 := p256Mul (p256Add p.x p.z) (p256Add q.x q.z)
  let y3 := p256Sub y3 (p256Add t0 t2)
  let z3 := p256Mul p256B t2
  let x3 := p256Sub y3 z3
  let z3 := p256Add x3 x3
  let x3 := p256Add x3 z3
  let z3 := p256Sub t1 x3
  let x3 := p256Add t1 x3
  let y3 := p256Mul p256B y3
  let t1 := p256Add t2 t2
  let t2 := p256Add t1 t2
  let y3 := p256Sub y3 t2
  let y3 := p256Sub y3 t0
  let t1 := p256Add y3 y3
  let y3 := p256Add t1 y3
  let t1 := p256Add t0 t0
  let t0 := p256Add t1 t0
  let t0 := p256Sub t0 t2
  let t1 := p256Mul t4 y3
  let t2 := p256Mul t0 y3
  let y3 := p256Add (p256Mul x3 z3) t2
  let x3 := p256Sub (p256Mul t3 x3) t1
  let z3 := p256Add (p256Mul t4 z3) (p256Mul t3 t0)
  ⟨x3, y3, z3⟩

def p256IsOnCurve (qx qy : U256) : Bool :=
  if u256Lt qx p256P == 0 || u256Lt qy p256P == 0 then false
  else
    let lhs := p256Sq qy
    let x2 := p256Sq qx
    let x3 := p256Mul x2 qx
    let ax := p256Add qx (p256Add qx qx)
    let rhs := p256Add (p256Sub x3 ax) p256B
    u256Eq lhs rhs == 1

def p256A : U256 := p256Sub p256P ⟨3, 0, 0, 0⟩
def p256Z : U256 := p256Sub p256P ⟨10, 0, 0, 0⟩

/-- `(p + 1) / 4 = 0x3fffffffc0000000400000000000000000000000400000000000000000000000`. -/
def p256SqrtExp : U256 :=
  ⟨0x0000000000000000, 0x0000000040000000, 0x4000000000000000, 0x3FFFFFFFC0000000⟩

def p256ModAddN (a b : U256) : U256 :=
  let (s, c) := u256AddC a b
  let (d, br) := u256SubB s p256N
  let ge := c ||| (br ^^^ 1)
  u256Cmov s d ge

def p256ModSubN (a b : U256) : U256 :=
  let (d, br) := u256SubB a b
  let (dPlusN, _) := u256AddC d p256N
  u256Cmov d dPlusN br

/-- `(x mod (n - 1)) + 1` in `[1, n - 1]`. -/
def p256ModNMinus1Plus1 (x : U512) : U256 :=
  let r := u512Mod256 x p256NMinus1
  (u256AddC r u256One).1

/-- Modular square root `a ^ ((p + 1) / 4) mod p`, returning `some y` iff `y^2 == a (mod p)`. -/
def p256Sqrt (a : U256) : Option U256 := Id.run do
  let mut res := u256One
  let mut base := a
  for i in [:256] do
    let bit := u256Bit p256SqrtExp i
    res := u256Cmov res (p256Mul res base) bit
    base := p256Sq base
  if u256Eq (p256Sq res) a == 1 then return some res else return none

def p256PtNeg (pt : P256Pt) : P256Pt :=
  ⟨pt.x, p256Sub u256Zero pt.y, pt.z⟩

/-- Constant-time scalar multiplication `k * pt` on NIST P-256 (complete projective addition). -/
def p256PtMul (k : U256) (pt : P256Pt) : P256Pt := Id.run do
  let mut acc := p256Id
  for i in [:256] do
    let bitIdx := 255 - i
    acc := p256PtAdd acc acc
    let added := p256PtAdd acc pt
    acc := p256PtCmov acc added (u256Bit k bitIdx)
  return acc

/-- Converts a projective `P256Pt` `(X:Y:Z)` to affine `(x, y)` (returns `none` at infinity). -/
def p256ToAffine (pt : P256Pt) : Option (U256 × U256) :=
  if u256IsZero pt.z == 1 then none
  else
    let zi := p256Inv pt.z
    some (p256Mul pt.x zi, p256Mul pt.y zi)

/-! ## 2. Pure-ByteArray HMAC-SHA256, HKDF-SHA256, and IEEE 802.11 KDF-SHA256 -/

def hmacSha256 (key msg : @& ByteArray) : ByteArray := Id.run do
  let k0 := if key.size > 64 then Secp.Sha256.hash key else key
  let mut ipad := ByteArray.emptyWithCapacity (64 + msg.size)
  let mut opad := ByteArray.emptyWithCapacity (64 + 32)
  for i in [:64] do
    let b := byteAt k0 i
    ipad := ipad.push (b ^^^ 0x36)
    opad := opad.push (b ^^^ 0x5C)
  for i in [:msg.size] do ipad := ipad.push (byteAt msg i)
  let inner := Secp.Sha256.hash ipad
  for i in [:32] do opad := opad.push (byteAt inner i)
  return Secp.Sha256.hash opad

def hkdfExtract (salt ikm : @& ByteArray) : ByteArray :=
  hmacSha256 salt ikm

def hkdfExpand (prk info : @& ByteArray) (outLen : Nat) : ByteArray := Id.run do
  let nBlocks := (outLen + 31) / 32
  let mut okm := ByteArray.emptyWithCapacity (nBlocks * 32)
  let mut prev := ByteArray.empty
  for i in [:nBlocks] do
    let ctr : UInt8 := (i + 1).toUInt8
    let mut inp := ByteArray.emptyWithCapacity (prev.size + info.size + 1)
    for j in [:prev.size] do inp := inp.push (byteAt prev j)
    for j in [:info.size] do inp := inp.push (byteAt info j)
    inp := inp.push ctr
    prev := hmacSha256 prk inp
    for j in [:32] do okm := okm.push (byteAt prev j)
  return sliceBytes okm 0 outLen

/-- IEEE 802.11-2020 §12.7.1.7.2 `KDF-Hash-Length` with HMAC-SHA256. -/
def kdfSha256 (key label context : @& ByteArray) (outBits : Nat) : ByteArray := Id.run do
  let nBlocks := (outBits + 255) / 256
  let mut out := ByteArray.emptyWithCapacity (nBlocks * 32)
  for i in [:nBlocks] do
    let iter : UInt16 := (i + 1).toUInt16
    let mut inp := ByteArray.emptyWithCapacity (2 + label.size + context.size + 2)
    inp := push16Le inp iter
    for j in [:label.size] do inp := inp.push (byteAt label j)
    for j in [:context.size] do inp := inp.push (byteAt context j)
    inp := push16Le inp outBits.toUInt16
    let blk := hmacSha256 key inp
    for j in [:32] do out := out.push (byteAt blk j)
  return sliceBytes out 0 (outBits / 8)

/-! ## 3. SAE Hash-to-Element (H2E, RFC 9380 SSWU) & Hunting-and-Pecking (HnP) -/

private def p256CurveRhs (x : U256) : U256 :=
  let x3 := p256Mul (p256Sq x) x
  let ax := p256Mul p256A x
  p256Add (p256Add x3 ax) p256B

/-- Simplified SWU map-to-curve for NIST P-256 (`a = -3`, `b = p256B`, `z = -10`). -/
def sswuP256 (u : U256) : P256Pt :=
  let u2 := p256Sq u
  let zu2 := p256Mul p256Z u2
  let m := p256Add (p256Sq zu2) zu2
  let mIsZero := u256IsZero m
  let t := p256Inv m
  let x1a := p256Mul p256B (p256Inv (p256Mul p256Z p256A))
  let negBOverA := p256Mul (p256Sub u256Zero p256B) (p256Inv p256A)
  let x1b := p256Mul negBOverA (p256Add u256One t)
  let x1 := u256Cmov x1b x1a mIsZero
  let gx1 := p256CurveRhs x1
  let x2 := p256Mul zu2 x1
  let gx2 := p256CurveRhs x2
  let (x, yRaw) :=
    match p256Sqrt gx1 with
    | some y1 => (x1, y1)
    | none => (x2, (p256Sqrt gx2).getD u256Zero)
  let y :=
    if (u.w0 &&& 1) == (yRaw.w0 &&& 1) then yRaw
    else p256Sub u256Zero yRaw
  ⟨x, y, u256One⟩

/-- Derives the SAE H2E Password Element `PT` for `(ssid, psk)` on NIST P-256. -/
def derivePtP256 (ssid psk : @& ByteArray) : P256Pt :=
  let pwdSeed := hkdfExtract ssid psk
  let u1Bytes := hkdfExpand pwdSeed "SAE Hash to Element u1 P1".toUTF8 48
  let u1 := u512Mod256 (u512FromBeBytes u1Bytes) p256P
  let p1 := sswuP256 u1
  let u2Bytes := hkdfExpand pwdSeed "SAE Hash to Element u2 P2".toUTF8 48
  let u2 := u512Mod256 (u512FromBeBytes u2Bytes) p256P
  let p2 := sswuP256 u2
  p256PtAdd p1 p2

/-- Derives the per-peer `PWE` from `PT` and the two 6-byte MAC addresses (SAE H2E). -/
def derivePweH2e (pt : P256Pt) (macA macB : @& ByteArray) : P256Pt :=
  let addrs := macMaxMin macA macB
  let valBytes := hkdfExtract (zeros 32) addrs
  let val := p256ModNMinus1Plus1 (u512FromBeBytes valBytes)
  p256PtMul val pt

/-- Derives the per-peer `PWE` using legacy SAE Hunting-and-Pecking (counter 1..40). -/
def derivePweHnp (psk macA macB : @& ByteArray) : P256Pt := Id.run do
  let addrs := macMaxMin macA macB
  let pBe := u256ToBeBytes p256P
  let label := "SAE Hunting and Pecking".toUTF8
  let mut found := false
  let mut res := p256Id
  for i in [:40] do
    if !found then
      let ctr : UInt8 := (i + 1).toUInt8
      let mut msg := ByteArray.emptyWithCapacity (psk.size + 1)
      for j in [:psk.size] do msg := msg.push (byteAt psk j)
      msg := msg.push ctr
      let pwdSeed := hmacSha256 addrs msg
      let pwdVal := kdfSha256 pwdSeed label pBe 256
      let x := u256FromBeBytes pwdVal 0
      if u256Lt x p256P == 1 then
        let rhs := p256CurveRhs x
        match p256Sqrt rhs with
        | some y0 =>
          let wantOdd : UInt64 := ((byteAt pwdSeed 31) &&& 1).toUInt64
          let y := if (y0.w0 &&& 1) == wantOdd then y0 else p256Sub u256Zero y0
          res := ⟨x, y, u256One⟩
          found := true
        | none => pure ()
  return res

/-! ## 4. SAE Commit, Shared Secret / KCK / PMK / PMKID, Confirm & SHA-256 PTK -/

/-- Generates `(rand, scalar, elemX, elemY)` for an SAE Commit message (`16 == maxUnboxFields` scalar leaves, 0 allocs).
    Ensures `2 <= scalar < n` and `elem = -(mask * PWE)`. -/
def generateCommit (pwe : P256Pt) (randSeed maskSeed : @& ByteArray) :
    U256 × U256 × U256 × U256 := Id.run do
  let rand := p256ModNMinus1Plus1 (u512FromBeBytes randSeed)
  let mut mask := p256ModNMinus1Plus1 (u512FromBeBytes maskSeed)
  let mut scalar := p256ModAddN rand mask
  let two : U256 := ⟨2, 0, 0, 0⟩
  if u256Lt scalar two == 1 then
    mask := p256ModAddN mask two
    scalar := p256ModAddN rand mask
  let elemPt := p256PtNeg (p256PtMul mask pwe)
  let (ex, ey) := (p256ToAffine elemPt).getD (u256Zero, u256Zero)
  return (rand, scalar, ex, ey)

/-- Validates a peer's SAE Commit `(peerScalar, peerElemX, peerElemY)` and derives
    `(kck[32], pmk[32], pmkid[16])` if valid. -/
def processPeerCommit (pwe : P256Pt) (ownRand ownScalar peerScalar peerElemX peerElemY : U256) :
    Option (ByteArray × ByteArray × ByteArray) := do
  if u256Lt u256One peerScalar == 0 || u256Lt peerScalar p256N == 0 then none
  if !p256IsOnCurve peerElemX peerElemY then none
  let peerPt : P256Pt := ⟨peerElemX, peerElemY, u256One⟩
  let sumPt := p256PtAdd (p256PtMul peerScalar pwe) peerPt
  let kPt := p256PtMul ownRand sumPt
  let (kx, _) ← p256ToAffine kPt
  let kBytes := u256ToBeBytes kx
  let scalarSum := u256ToBeBytes (p256ModAddN ownScalar peerScalar)
  let keyseed := hmacSha256 (zeros 32) kBytes
  let kckPmk := kdfSha256 keyseed "SAE KCK and PMK".toUTF8 scalarSum 512
  let kck := sliceBytes kckPmk 0 32
  let pmk := sliceBytes kckPmk 32 32
  let pmkid := sliceBytes scalarSum 0 16
  some (kck, pmk, pmkid)

/-- Computes the 32-byte SAE Confirm MAC:
    `HMAC-SHA256(kck, u16le(sendConfirm) || s1 || e1x || e1y || s2 || e2x || e2y)`. -/
def computeConfirm (kck : @& ByteArray) (sendConfirm : UInt16)
    (s1 e1x e1y s2 e2x e2y : U256) : ByteArray := Id.run do
  let appendU (dst : ByteArray) (u : U256) : ByteArray := Id.run do
    let b := u256ToBeBytes u
    let mut out := dst
    for j in [:32] do out := out.push (byteAt b j)
    return out
  let mut msg := ByteArray.emptyWithCapacity 194
  msg := push16Le msg sendConfirm
  msg := appendU msg s1
  msg := appendU msg e1x
  msg := appendU msg e1y
  msg := appendU msg s2
  msg := appendU msg e2x
  msg := appendU msg e2y
  return hmacSha256 kck msg

/-- IEEE 802.11-2020 §12.7.1.3 SHA-256 PTK derivation (`KDF-384`) for AKM 00-0F-AC:8 (SAE):
    returns 48 bytes = `KCK[16] || KEK[16] || TK[16]`. -/
def derivePtkSha256 (pmk aa spa anonce snonce : @& ByteArray) : ByteArray :=
  let ctx := appendBytes (macMinMax aa spa) (macMinMax anonce snonce)
  kdfSha256 pmk "Pairwise key expansion".toUTF8 ctx 384

/-! ## 5. Pure Self-Test: Bit-for-Bit RFC 9380 / hostap Reference Vectors + H2E & HnP Handshakes -/

private def hexNibVal (c : UInt8) : UInt8 :=
  if c >= 0x30 && c <= 0x39 then c - 0x30
  else if c >= 0x61 && c <= 0x66 then c - 0x61 + 10
  else if c >= 0x41 && c <= 0x46 then c - 0x41 + 10
  else 0

private def hexToBytes (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let n := b.size / 2
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let hi := hexNibVal (byteAt b (2 * i))
    let lo := hexNibVal (byteAt b (2 * i + 1))
    out := out.push ((hi <<< 4) ||| lo)
  return out

def selfTest : Bool := Id.run do
  let ssid := "fralex-next".toUTF8
  let psk  := "testpass1234".toUTF8
  let macA := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]
  let macB := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x01]

  let pwdSeed := hkdfExtract ssid psk
  let expPwdSeed := hexToBytes "7dde8d4efacdb59cc7742c56d58398d25abeae3353898273412cb684dd312b19"
  let pwdSeedOk := bytesEq pwdSeed expPwdSeed

  let pt := derivePtP256 ssid psk
  let ptOk := match p256ToAffine pt with
    | some (ptx, pty) =>
      bytesEq (u256ToBeBytes ptx) (hexToBytes "4ea76a6abda6045ca72091b733d311f63c1fa07df21db7e1a23484f78af638bf") &&
      bytesEq (u256ToBeBytes pty) (hexToBytes "5ad8bb8b9c294a5db9769ef453822a3e8653380de18f362cff1650c7d34f967a")
    | none => false

  let pwe := derivePweH2e pt macA macB
  let pweOk := match p256ToAffine pwe with
    | some (wx, wy) =>
      bytesEq (u256ToBeBytes wx) (hexToBytes "be2e94a57e465ed801e53223109e514bf7dda5043e1a09f0a9c75dfc3bde2e6c") &&
      bytesEq (u256ToBeBytes wy) (hexToBytes "43f533f620e0d79e9ceb99bf5838a2d73160fc0114851090b0583bfbd9616c81")
    | none => false

  let apRandSeed  := Secp.Sha256.hash "ap-rand-seed-1".toUTF8
  let apMaskSeed  := Secp.Sha256.hash "ap-mask-seed-1".toUTF8
  let staRandSeed := Secp.Sha256.hash "sta-rand-seed-1".toUTF8
  let staMaskSeed := Secp.Sha256.hash "sta-mask-seed-1".toUTF8
  let (apRand, apScalar, apEx, apEy) := generateCommit pwe apRandSeed apMaskSeed
  let (staRand, staScalar, staEx, staEy) := generateCommit pwe staRandSeed staMaskSeed
  let h2eOk := match
    processPeerCommit pwe apRand apScalar staScalar staEx staEy,
    processPeerCommit pwe staRand staScalar apScalar apEx apEy
  with
  | some (apKck, apPmk, apPmkid), some (staKck, staPmk, staPmkid) =>
    let apConf  := computeConfirm apKck 1 apScalar apEx apEy staScalar staEx staEy
    let staConf := computeConfirm staKck 1 staScalar staEx staEy apScalar apEx apEy
    let apCheckSta := computeConfirm apKck 1 staScalar staEx staEy apScalar apEx apEy
    let staCheckAp := computeConfirm staKck 1 apScalar apEx apEy staScalar staEx staEy
    bytesEq apKck staKck && bytesEq apPmk staPmk && bytesEq apPmkid staPmkid &&
    bytesEq staConf apCheckSta && bytesEq apConf staCheckAp
  | _, _ => false

  let pweHnp := derivePweHnp psk macA macB
  let (apR2, apS2, apEx2, apEy2) := generateCommit pweHnp apRandSeed apMaskSeed
  let (staR2, staS2, staEx2, staEy2) := generateCommit pweHnp staRandSeed staMaskSeed
  let hnpOk := match p256ToAffine pweHnp,
    processPeerCommit pweHnp apR2 apS2 staS2 staEx2 staEy2,
    processPeerCommit pweHnp staR2 staS2 apS2 apEx2 apEy2
  with
  | some (hx, hy), some (k1, p1, id1), some (k2, p2, id2) =>
    p256IsOnCurve hx hy && bytesEq k1 k2 && bytesEq p1 p2 && bytesEq id1 id2
  | _, _, _ => false

  let ptk1 := derivePtkSha256 pwdSeed macA macB apRandSeed staRandSeed
  let ptk2 := derivePtkSha256 pwdSeed macB macA staRandSeed apRandSeed
  let ptkOk := ptk1.size == 48 && bytesEq ptk1 ptk2

  return pwdSeedOk && ptOk && pweOk && h2eOk && hnpOk && ptkOk

end Wpa3Sae

end SiloNet
