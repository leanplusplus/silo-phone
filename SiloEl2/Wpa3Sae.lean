import SiloEl2.Tls13
import SiloEl2.Console
import Secp.Sha256

/-! # SiloEl2.Wpa3Sae — Pure-Lean 4 WPA3-SAE (RFC 9380 H2E + HnP, NIST P-256 Group 19)

Bare-metal ARM64 EL2 implementation with ZERO `Nat > 2^64` (no GMP `mpz` symbols):
all 256-bit / 512-bit modular arithmetic and P-256 projective point operations reuse
`SiloEl2.Tls13`'s constant-time `U256` / `U512` / `P256Pt` engine and `Secp.Sha256`.
-/

namespace SiloEl2

namespace Wpa3Sae

open SiloEl2.Tls13

/-! ## 1. ByteArray Helpers -/

@[inline] private def byteAt (b : @& ByteArray) (i : Nat) : UInt8 :=
  if i < b.size then b.get! i else 0

private def sliceB (b : @& ByteArray) (off len : Nat) : ByteArray := Id.run do
  let avail := if off < b.size then min len (b.size - off) else 0
  let mut out := ByteArray.emptyWithCapacity avail
  for i in [:avail] do
    out := out.push (byteAt b (off + i))
  return out

private def appendB (a b : @& ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (a.size + b.size)
  for i in [:a.size] do out := out.push (byteAt a i)
  for i in [:b.size] do out := out.push (byteAt b i)
  return out

private def zeros (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [:n] do out := out.push 0
  return out

private def push16Le (b : ByteArray) (v : UInt16) : ByteArray :=
  (b.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

private def bytesEq (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut diff : UInt8 := 0
  for i in [:a.size] do
    diff := diff ||| ((byteAt a i) ^^^ (byteAt b i))
  return diff == 0

private def bytesLt (a b : @& ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for i in [:n] do
    let x := byteAt a i
    let y := byteAt b i
    if x < y then return true
    if x > y then return false
  return a.size < b.size

private def macMaxMin (a b : @& ByteArray) : ByteArray :=
  if bytesLt a b then appendB b a else appendB a b

private def macMinMax (a b : @& ByteArray) : ByteArray :=
  if bytesLt a b then appendB a b else appendB b a

/-! ## 2. P-256 `U256` / `U512` / `P256Pt` Helpers -/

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

def p256NMinus1 : U256 :=
  ⟨0xF3B9CAC2FC632550, 0xBCE6FAADA7179E84, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF00000000⟩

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

/-! ## 3. Pure-ByteArray HMAC-SHA256, HKDF-SHA256, and IEEE 802.11 KDF-SHA256 -/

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
  return sliceB okm 0 outLen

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
  return sliceB out 0 (outBits / 8)

/-! ## 4. SAE Hash-to-Element (H2E, RFC 9380 SSWU) & Hunting-and-Pecking (HnP) -/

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

/-! ## 5. SAE Commit, Shared Secret / KCK / PMK / PMKID, Confirm & SHA-256 PTK -/

/-- Generates `(rand, scalar, elemX, elemY, mask)` for an SAE Commit message.
    Ensures `2 <= scalar < n` and `elem = -(mask * PWE)`. -/
def generateCommit (pwe : P256Pt) (randSeed maskSeed : @& ByteArray) :
    U256 × U256 × U256 × U256 × U256 := Id.run do
  let rand := p256ModNMinus1Plus1 (u512FromBeBytes randSeed)
  let mut mask := p256ModNMinus1Plus1 (u512FromBeBytes maskSeed)
  let mut scalar := p256ModAddN rand mask
  let two : U256 := ⟨2, 0, 0, 0⟩
  if u256Lt scalar two == 1 then
    mask := p256ModAddN mask two
    scalar := p256ModAddN rand mask
  let elemPt := p256PtNeg (p256PtMul mask pwe)
  let (ex, ey) := (p256ToAffine elemPt).getD (u256Zero, u256Zero)
  return (rand, scalar, ex, ey, mask)

/-- Validates a peer's SAE Commit `(peerScalar, peerElemX, peerElemY)` and derives
    `(kck[32], pmk[32], pmkid[16])` if valid. -/
def processPeerCommit (pwe : P256Pt) (ownRand ownScalar peerScalar peerElemX peerElemY : U256) :
    Option (ByteArray × ByteArray × ByteArray) := do
  -- Reject scalar <= 1 or scalar >= n, and reject off-curve peer elements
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
  let kck := sliceB kckPmk 0 32
  let pmk := sliceB kckPmk 32 32
  let pmkid := sliceB scalarSum 0 16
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
  let ctx := appendB (macMinMax aa spa) (macMinMax anonce snonce)
  kdfSha256 pmk "Pairwise key expansion".toUTF8 ctx 384

/-! ## 6. Self-Test: Bit-for-Bit RFC 9380 / hostap Reference Vectors + Full H2E & HnP Handshakes -/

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

def selfTestWpa3Sae (scratchBase : UInt64) : BaseIO Bool := do
  let ssid := "fralex-next".toUTF8
  let psk  := "testpass1234".toUTF8
  let macA := ByteArray.mk #[0x02, 0x51, 0x10, 0xB4, 0x00, 0x02]
  let macB := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF, 0x00, 0x01]

  -- 1. Bit-for-bit reference vector checks (pwd_seed, PT, PWE)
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

  -- 2. Full simulated AP <-> STA SAE H2E handshake
  let apRandSeed  := Secp.Sha256.hash "ap-rand-seed-1".toUTF8
  let apMaskSeed  := Secp.Sha256.hash "ap-mask-seed-1".toUTF8
  let staRandSeed := Secp.Sha256.hash "sta-rand-seed-1".toUTF8
  let staMaskSeed := Secp.Sha256.hash "sta-mask-seed-1".toUTF8
  let (apRand, apScalar, apEx, apEy, _) := generateCommit pwe apRandSeed apMaskSeed
  let (staRand, staScalar, staEx, staEy, _) := generateCommit pwe staRandSeed staMaskSeed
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

  -- 3. Full simulated AP <-> STA SAE HnP fallback handshake
  let pweHnp := derivePweHnp psk macA macB
  let (apR2, apS2, apEx2, apEy2, _) := generateCommit pweHnp apRandSeed apMaskSeed
  let (staR2, staS2, staEx2, staEy2, _) := generateCommit pweHnp staRandSeed staMaskSeed
  let hnpOk := match p256ToAffine pweHnp,
    processPeerCommit pweHnp apR2 apS2 staS2 staEx2 staEy2,
    processPeerCommit pweHnp staR2 staS2 apS2 apEx2 apEy2
  with
  | some (hx, hy), some (k1, p1, id1), some (k2, p2, id2) =>
    p256IsOnCurve hx hy && bytesEq k1 k2 && bytesEq p1 p2 && bytesEq id1 id2
  | _, _, _ => false

  -- 4. PTK-SHA256 sanity (48 bytes, symmetric in AA/SPA and ANonce/SNonce order)
  let ptk1 := derivePtkSha256 pwdSeed macA macB apRandSeed staRandSeed
  let ptk2 := derivePtkSha256 pwdSeed macB macA staRandSeed apRandSeed
  let ptkOk := ptk1.size == 48 && bytesEq ptk1 ptk2

  let ok := pwdSeedOk && ptOk && pweOk && h2eOk && hnpOk && ptkOk
  Console.puts scratchBase "BPI-R4 Wpa3Sae    : "
  Console.println scratchBase (if ok then "PASS" else "FAIL")
  return ok

end Wpa3Sae

end SiloEl2
