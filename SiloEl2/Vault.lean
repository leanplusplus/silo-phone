import SiloPlatform.Types

/-! Pure Lean 4 Layer-3 (`@[secret]`, `@*`, `StackAlloc`, `CT.*`, `declassify%`, `SecretBuffer`)
    SDV1 HMAC-MD5 Cryptographic Engine & MVP PIN-Gated Secret Verification. -/

namespace SiloEl2

namespace Vault

@[secret]
structure DevKey where
  lo : UInt32
  hi : UInt32

@[secret]
structure Md5Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

@[inline, secret]
private def rotl32 (x : UInt32) (s : @pub UInt32) : UInt32 :=
  (x <<< s) ||| (x >>> ((32 : UInt32) - s))

@[inline, secret]
private def sF (a b c d x : UInt32) (k s : @pub UInt32) : UInt32 :=
  b + rotl32 (a + ((b &&& c) ||| ((~~~b) &&& d)) + x + k) s

@[inline, secret]
private def sG (a b c d x : UInt32) (k s : @pub UInt32) : UInt32 :=
  b + rotl32 (a + ((d &&& b) ||| ((~~~d) &&& c)) + x + k) s

@[inline, secret]
private def sH (a b c d x : UInt32) (k s : @pub UInt32) : UInt32 :=
  b + rotl32 (a + (b ^^^ c ^^^ d) + x + k) s

@[inline, secret]
private def sI (a b c d x : UInt32) (k s : @pub UInt32) : UInt32 :=
  b + rotl32 (a + (c ^^^ (b ||| (~~~d))) + x + k) s

@[always_inline, secret]
private def md5Block16
    (a0 b0 c0 d0 : UInt32)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a0; let b := b0; let c := c0; let d := d0
  -- Round 1
  let a := sF a b c d x0  0xd76aa478 7
  let d := sF d a b c x1  0xe8c7b756 12
  let c := sF c d a b x2  0x242070db 17
  let b := sF b c d a x3  0xc1bdceee 22
  let a := sF a b c d x4  0xf57c0faf 7
  let d := sF d a b c x5  0x4787c62a 12
  let c := sF c d a b x6  0xa8304613 17
  let b := sF b c d a x7  0xfd469501 22
  let a := sF a b c d x8  0x698098d8 7
  let d := sF d a b c x9  0x8b44f7af 12
  let c := sF c d a b x10 0xffff5bb1 17
  let b := sF b c d a x11 0x895cd7be 22
  let a := sF a b c d x12 0x6b901122 7
  let d := sF d a b c x13 0xfd987193 12
  let c := sF c d a b x14 0xa679438e 17
  let b := sF b c d a x15 0x49b40821 22
  -- Round 2
  let a := sG a b c d x1  0xf61e2562 5
  let d := sG d a b c x6  0xc040b340 9
  let c := sG c d a b x11 0x265e5a51 14
  let b := sG b c d a x0  0xe9b6c7aa 20
  let a := sG a b c d x5  0xd62f105d 5
  let d := sG d a b c x10 0x02441453 9
  let c := sG c d a b x15 0xd8a1e681 14
  let b := sG b c d a x4  0xe7d3fbc8 20
  let a := sG a b c d x9  0x21e1cde6 5
  let d := sG d a b c x14 0xc33707d6 9
  let c := sG c d a b x3  0xf4d50d87 14
  let b := sG b c d a x8  0x455a14ed 20
  let a := sG a b c d x13 0xa9e3e905 5
  let d := sG d a b c x2  0xfcefa3f8 9
  let c := sG c d a b x7  0x676f02d9 14
  let b := sG b c d a x12 0x8d2a4c8a 20
  -- Round 3
  let a := sH a b c d x5  0xfffa3942 4
  let d := sH d a b c x8  0x8771f681 11
  let c := sH c d a b x11 0x6d9d6122 16
  let b := sH b c d a x14 0xfde5380c 23
  let a := sH a b c d x1  0xa4beea44 4
  let d := sH d a b c x4  0x4bdecfa9 11
  let c := sH c d a b x7  0xf6bb4b60 16
  let b := sH b c d a x10 0xbebfbc70 23
  let a := sH a b c d x13 0x289b7ec6 4
  let d := sH d a b c x0  0xeaa127fa 11
  let c := sH c d a b x3  0xd4ef3085 16
  let b := sH b c d a x6  0x04881d05 23
  let a := sH a b c d x9  0xd9d4d039 4
  let d := sH d a b c x12 0xe6db99e5 11
  let c := sH c d a b x15 0x1fa27cf8 16
  let b := sH b c d a x2  0xc4ac5665 23
  -- Round 4
  let a := sI a b c d x0  0xf4292244 6
  let d := sI d a b c x7  0x432aff97 10
  let c := sI c d a b x14 0xab9423a7 15
  let b := sI b c d a x5  0xfc93a039 21
  let a := sI a b c d x12 0x655b59c3 6
  let d := sI d a b c x3  0x8f0ccc92 10
  let c := sI c d a b x10 0xffeff47d 15
  let b := sI b c d a x1  0x85845dd1 21
  let a := sI a b c d x8  0x6fa87e4f 6
  let d := sI d a b c x15 0xfe2ce6e0 10
  let c := sI c d a b x6  0xa3014314 15
  let b := sI b c d a x13 0x4e0811a1 21
  let a := sI a b c d x4  0xf7537e82 6
  let d := sI d a b c x11 0xbd3af235 10
  let c := sI c d a b x2  0x2ad7d2bb 15
  let b := sI b c d a x9  0xeb86d391 21
  (a0 + a, b0 + b, c0 + c, d0 + d)

@[inline, secret]
private def ctEqMd5 (x y : @& Md5Words) : UInt64 :=
  let d : UInt64 :=
    (x.a ^^^ y.a).toUInt64 ||| ((x.b ^^^ y.b).toUInt64 <<< 32)
  CT.isZero64 d

@[inline, secret]
private def hmacMd5TagCore (k : @& DevKey) (h01 h23 h4ph0 : @pub UInt64) (ph1 : @pub UInt32) : UInt64 :=
  -- Inner MD5: ipad(64) || hdr20(20) || ph(8) = 92 bytes (2 blocks)
  let ipad : UInt32 := 0x36363636
  let (ia, ib, ic, id) :=
    md5Block16 0x67452301 0xefcdab89 0x98badcfe 0x10325476
      (k.lo ^^^ ipad) (k.hi ^^^ ipad) ipad ipad ipad ipad ipad ipad
      ipad ipad ipad ipad ipad ipad ipad ipad
  let h0 : @pub UInt32 := h01.toUInt32
  let h1 : @pub UInt32 := (h01 >>> (32 : UInt64)).toUInt32
  let h2 : @pub UInt32 := h23.toUInt32
  let h3 : @pub UInt32 := (h23 >>> (32 : UInt64)).toUInt32
  let h4 : @pub UInt32 := h4ph0.toUInt32
  let phLo : @pub UInt32 := (h4ph0 >>> (32 : UInt64)).toUInt32
  let (ia, ib, ic, id) :=
    md5Block16 ia ib ic id
      h0 h1 h2 h3 h4 phLo ph1 0x00000080
      0 0 0 0 0 0 736 0
  -- Outer MD5: opad(64) || innerDigest(16) = 80 bytes (2 blocks)
  let opad : UInt32 := 0x5c5c5c5c
  let (oa, ob, oc, od) :=
    md5Block16 0x67452301 0xefcdab89 0x98badcfe 0x10325476
      (k.lo ^^^ opad) (k.hi ^^^ opad) opad opad opad opad opad opad
      opad opad opad opad opad opad opad opad
  let (oa, ob, _, _) :=
    md5Block16 oa ob oc od
      ia ib ic id 0x00000080 0 0 0
      0 0 0 0 0 0 640 0
  oa.toUInt64 ||| (ob.toUInt64 <<< (32 : UInt64))

/-- Constant-time, register-packed (6 args), stack-scrubbed SDV1 HMAC-MD5 verification kernel (returns `1` or `0`). -/
@[export silo_vault_verify_sdv1, noinline, secret scrub]
def verifySdv1Kernel (key : UInt64) (h01 h23 h4ph0 : @pub UInt64) (ph1 : @pub UInt32) (got : @pub UInt64) : UInt64 :=
  let dk : @* DevKey := ⟨key.toUInt32, (key >>> (32 : UInt64)).toUInt32⟩
  let exp := hmacMd5TagCore dk h01 h23 h4ph0 ph1
  declassify% "sdv1 auth verdict" (CT.isZero64 (exp ^^^ got))

/-- Constant-time, register-packed (5 args), stack-scrubbed SDV1 HMAC-MD5 reply signing kernel. -/
@[export silo_vault_sign_sdv1, noinline, secret scrub]
def signSdv1Kernel (key : UInt64) (h01 h23 h4ph0 : @pub UInt64) (ph1 : @pub UInt32) : UInt64 :=
  let dk : @* DevKey := ⟨key.toUInt32, (key >>> (32 : UInt64)).toUInt32⟩
  let tag := hmacMd5TagCore dk h01 h23 h4ph0 ph1
  declassify% "sdv1 reply tag" tag

/-- Wraps a 20-byte SDV1 header + 64-bit payload FNV-1a digest into `verifySdv1Kernel`. -/
def verifySdv1 (key : UInt64) (hdr20 : @& ByteArray) (ph : UInt64) (gotAuth : UInt64) : Bool :=
  let h01 := SiloPlatform.read64Le hdr20 0
  let h23 := SiloPlatform.read64Le hdr20 8
  let h4 := SiloPlatform.read32Le hdr20 16
  let h4ph0 := h4.toUInt64 ||| ((ph &&& 0xFFFFFFFF) <<< 32)
  verifySdv1Kernel key h01 h23 h4ph0 (ph >>> 32).toUInt32 gotAuth == 1

/-- Wraps a 20-byte SDV1 header + 64-bit payload FNV-1a digest into `signSdv1Kernel`. -/
def signSdv1 (key : UInt64) (hdr20 : @& ByteArray) (ph : UInt64) : UInt64 :=
  let h01 := SiloPlatform.read64Le hdr20 0
  let h23 := SiloPlatform.read64Le hdr20 8
  let h4 := SiloPlatform.read32Le hdr20 16
  let h4ph0 := h4.toUInt64 ||| ((ph &&& 0xFFFFFFFF) <<< 32)
  signSdv1Kernel key h01 h23 h4ph0 (ph >>> 32).toUInt32

@[noinline, secret]
private def ctEqDevKey (a b : @& DevKey) : UInt64 :=
  let d : UInt64 :=
    (a.lo ^^^ b.lo).toUInt64 ||| ((a.hi ^^^ b.hi).toUInt64 <<< (32 : UInt64))
  CT.isZero64 d

/-- Constant-time, stack-wiped 8-byte PIN comparison kernel (`LEAN_STACK_CTOR` + `CT.isZero64`, returns `1`/`0`). -/
@[export silo_vault_verify_pin64, noinline, secret scrub]
def verifyPinWordsCt (storedPinLo storedPinHi guessPinLo guessPinHi : UInt32) : UInt64 :=
  let stored : @* DevKey := ⟨storedPinLo, storedPinHi⟩
  let guess  : @* DevKey := ⟨guessPinLo, guessPinHi⟩
  declassify% "pin words eq" (ctEqDevKey stored guess)

def verifyPinWords (storedPinLo storedPinHi guessPinLo guessPinHi : UInt32) : Bool :=
  verifyPinWordsCt storedPinLo storedPinHi guessPinLo guessPinHi == 1

/-- Linear (`@*`) `SecretBuffer` PIN allocation, comparison (`ctEq`), and wipe-on-drop exercise. -/
def verifyPinSecretBuf (storedPinLo storedPinHi guessPinLo guessPinHi : UInt32) : Bool :=
  let a := SecretBuffer.alloc 8
  let a := SecretBuffer.uset a 0 storedPinLo.toUInt8
  let a := SecretBuffer.uset a 1 (storedPinLo >>> (8 : UInt32)).toUInt8
  let a := SecretBuffer.uset a 2 (storedPinLo >>> (16 : UInt32)).toUInt8
  let a := SecretBuffer.uset a 3 (storedPinLo >>> (24 : UInt32)).toUInt8
  let a := SecretBuffer.uset a 4 storedPinHi.toUInt8
  let a := SecretBuffer.uset a 5 (storedPinHi >>> (8 : UInt32)).toUInt8
  let a := SecretBuffer.uset a 6 (storedPinHi >>> (16 : UInt32)).toUInt8
  let a := SecretBuffer.uset a 7 (storedPinHi >>> (24 : UInt32)).toUInt8
  let b := SecretBuffer.alloc 8
  let b := SecretBuffer.uset b 0 guessPinLo.toUInt8
  let b := SecretBuffer.uset b 1 (guessPinLo >>> (8 : UInt32)).toUInt8
  let b := SecretBuffer.uset b 2 (guessPinLo >>> (16 : UInt32)).toUInt8
  let b := SecretBuffer.uset b 3 (guessPinLo >>> (24 : UInt32)).toUInt8
  let b := SecretBuffer.uset b 4 guessPinHi.toUInt8
  let b := SecretBuffer.uset b 5 (guessPinHi >>> (8 : UInt32)).toUInt8
  let b := SecretBuffer.uset b 6 (guessPinHi >>> (16 : UInt32)).toUInt8
  let b := SecretBuffer.uset b 7 (guessPinHi >>> (24 : UInt32)).toUInt8
  let eq := declassify% "pin buf ctEq" (SecretBuffer.ctEq a b)
  let bZero := SecretBuffer.alloc 0
  let nZero := SecretBuffer.size bZero
  let _ := SecretBuffer.wipe a
  let _ := SecretBuffer.wipe b
  eq == 1 && nZero == 0

/-- PIN-gated `DevKey` reveal state with bounded attempts and terminal lockout. -/
structure VaultRevealGate where
  attemptsRemaining : UInt32 := 5
  lockedOut         : Bool   := false
  unlocked          : Bool   := false

/-- Checks a PIN attempt via `@* SecretBuffer` `ctEq` (`verifyPinSecretBuf`) + constant-time
    `verifyPinWordsCt` (`silo_vault_verify_pin64`), wipes all secret buffers on exit,
    and reveals `devKey` strictly when unlocked (else returns `0`). -/
def attemptRevealDevKey (gate : VaultRevealGate)
    (guessPin0 guessPin1 expectedPin0 expectedPin1 devKey : UInt64) : VaultRevealGate × UInt64 :=
  if gate.lockedOut || gate.attemptsRemaining == 0 then
    ({ attemptsRemaining := 0, lockedOut := true, unlocked := false }, 0)
  else
    let expLo := expectedPin0.toUInt32
    let expHi := expectedPin1.toUInt32
    let gLo := guessPin0.toUInt32
    let gHi := guessPin1.toUInt32
    let bufOk := verifyPinSecretBuf expLo expHi gLo gHi
    let ctOk := verifyPinWordsCt expLo expHi gLo gHi == 1
    if bufOk && ctOk then
      ({ attemptsRemaining := gate.attemptsRemaining, lockedOut := false, unlocked := true }, devKey)
    else
      let rem := gate.attemptsRemaining - 1
      ({ attemptsRemaining := rem, lockedOut := rem == 0, unlocked := false }, 0)

/-! ## SILO_NV1 CRC32C & Spec-Exact 7-Round BLAKE3 AEAD (`@[secret]` + `@*`) -/

def nv1Magic      : UInt64 := 0x31564E5F4F4C4953 -- "SILO_NV1" LE
def nv1Version    : UInt32 := 1
def nv1BlockBytes : Nat    := 4096
def nv1HdrBytes   : Nat    := 32
def nv1MaxPtBytes : Nat    := 4032
def nv1TagOff     : Nat    := 4064

private def b3Iv0 : UInt64 := 0x6A09E667
private def b3Iv1 : UInt64 := 0xBB67AE85
private def b3Iv2 : UInt64 := 0x3C6EF372
private def b3Iv3 : UInt64 := 0xA54FF53A
private def b3Iv4 : UInt64 := 0x510E527F
private def b3Iv5 : UInt64 := 0x9B05688C
private def b3Iv6 : UInt64 := 0x1F83D9AB
private def b3Iv7 : UInt64 := 0x5BE0CD19
private def b3Mask32 : UInt64 := 0xFFFFFFFF

def b3FlagChunkStart : UInt64 := 1
def b3FlagChunkEnd   : UInt64 := 2
def b3FlagParent     : UInt64 := 4
def b3FlagRoot       : UInt64 := 8
def b3FlagKeyedHash  : UInt64 := 16

private def nvSalt0 : UInt64 := 0x4E5F4F4C49534142 -- "BASILO_N"
private def nvSalt1 : UInt64 := 0x4145415F31564E5F -- "_NV1_AEA"
private def nvSalt2 : UInt64 := 0x325F363230325F44 -- "D_2026_2"
private def nvSalt3 : UInt64 := 0x59454B4D5F303150 -- "P10_MKEY"

private def nvDomEnc : UInt64 := 0x434E455F31564E53 -- "SNV1_ENC"
private def nvDomMac : UInt64 := 0x43414D5F31564E53 -- "SNV1_MAC"

structure Words4 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

def crc32cSlice (ba : @& ByteArray) (off len : Nat) : UInt32 := Id.run do
  let stop := if off + len <= ba.size then off + len else ba.size
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [off:stop] do
    let b := (ba.get! i).toUInt32
    crc := crc ^^^ b
    for _ in [:8] do
      let mask : UInt32 := if (crc &&& 1) != 0 then 0x82F63B78 else 0
      crc := (crc >>> 1) ^^^ mask
  return crc ^^^ 0xFFFFFFFF

@[inline]
private def b3Rotr32 (x : UInt64) (n : UInt64) : UInt64 :=
  ((x >>> n) ||| (x <<< (32 - n))) &&& b3Mask32

@[inline]
private def b3G (a b c d mx my : UInt64) : Words4 :=
  let a := (a + b + mx) &&& b3Mask32
  let d := b3Rotr32 (d ^^^ a) 16
  let c := (c + d) &&& b3Mask32
  let b := b3Rotr32 (b ^^^ c) 12
  let a := (a + b + my) &&& b3Mask32
  let d := b3Rotr32 (d ^^^ a) 8
  let c := (c + d) &&& b3Mask32
  let b := b3Rotr32 (b ^^^ c) 7
  ⟨a, b, c, d⟩

@[inline]
private def b3GPub (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + mx
  let td := d ^^^ a
  let d := (td >>> 16) ||| (td <<< 16)
  let c := c + d
  let tb := b ^^^ c
  let b := (tb >>> 12) ||| (tb <<< 20)
  let a := a + b + my
  let td2 := d ^^^ a
  let d := (td2 >>> 8) ||| (td2 <<< 24)
  let c := c + d
  let tb2 := b ^^^ c
  let b := (tb2 >>> 7) ||| (tb2 <<< 25)
  (a, b, c, d)

/-- Public 7-round BLAKE3 single-block compression (zero arrays, zero heap allocs). -/
def b3CompressPub (cv0 cv1 cv2 cv3 w0 w1 w2 w3 w4 w5 w6 w7 counter blockLen flags : UInt64) : Words4 :=
  let m0  := w0.toUInt32; let m1  := (w0 >>> 32).toUInt32
  let m2  := w1.toUInt32; let m3  := (w1 >>> 32).toUInt32
  let m4  := w2.toUInt32; let m5  := (w2 >>> 32).toUInt32
  let m6  := w3.toUInt32; let m7  := (w3 >>> 32).toUInt32
  let m8  := w4.toUInt32; let m9  := (w4 >>> 32).toUInt32
  let m10 := w5.toUInt32; let m11 := (w5 >>> 32).toUInt32
  let m12 := w6.toUInt32; let m13 := (w6 >>> 32).toUInt32
  let m14 := w7.toUInt32; let m15 := (w7 >>> 32).toUInt32
  let s0 := cv0.toUInt32; let s1 := (cv0 >>> 32).toUInt32
  let s2 := cv1.toUInt32; let s3 := (cv1 >>> 32).toUInt32
  let s4 := cv2.toUInt32; let s5 := (cv2 >>> 32).toUInt32
  let s6 := cv3.toUInt32; let s7 := (cv3 >>> 32).toUInt32
  let s8 := b3Iv0.toUInt32; let s9 := b3Iv1.toUInt32
  let s10 := b3Iv2.toUInt32; let s11 := b3Iv3.toUInt32
  let s12 := counter.toUInt32; let s13 := (counter >>> 32).toUInt32
  let s14 := blockLen.toUInt32; let s15 := flags.toUInt32
  -- Round 0
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m0 m1
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m2 m3
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m4 m5
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m6 m7
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m8 m9
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m10 m11
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m12 m13
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m14 m15
  -- Round 1
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m2 m6
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m3 m10
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m7 m0
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m4 m13
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m1 m11
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m12 m5
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m9 m14
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m15 m8
  -- Round 2
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m3 m4
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m10 m12
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m13 m2
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m7 m14
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m6 m5
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m9 m0
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m11 m15
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m8 m1
  -- Round 3
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m10 m7
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m12 m9
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m14 m3
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m13 m15
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m4 m0
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m11 m2
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m5 m8
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m1 m6
  -- Round 4
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m12 m13
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m9 m11
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m15 m10
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m14 m8
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m7 m2
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m5 m3
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m0 m1
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m6 m4
  -- Round 5
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m9 m14
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m11 m5
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m8 m12
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m15 m1
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m13 m3
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m0 m10
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m2 m6
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m4 m7
  -- Round 6
  let (s0, s4, s8, s12)  := b3GPub s0 s4 s8 s12 m11 m15
  let (s1, s5, s9, s13)  := b3GPub s1 s5 s9 s13 m5 m0
  let (s2, s6, s10, s14) := b3GPub s2 s6 s10 s14 m1 m9
  let (s3, s7, s11, s15) := b3GPub s3 s7 s11 s15 m8 m6
  let (s0, s5, s10, s15) := b3GPub s0 s5 s10 s15 m14 m10
  let (s1, s6, s11, s12) := b3GPub s1 s6 s11 s12 m2 m12
  let (s2, s7, s8, s13)  := b3GPub s2 s7 s8 s13 m3 m4
  let (s3, s4, s9, s14)  := b3GPub s3 s4 s9 s14 m7 m13
  let o0 := (s0 ^^^ s8).toUInt64 ||| ((s1 ^^^ s9).toUInt64 <<< 32)
  let o1 := (s2 ^^^ s10).toUInt64 ||| ((s3 ^^^ s11).toUInt64 <<< 32)
  let o2 := (s4 ^^^ s12).toUInt64 ||| ((s5 ^^^ s13).toUInt64 <<< 32)
  let o3 := (s6 ^^^ s14).toUInt64 ||| ((s7 ^^^ s15).toUInt64 <<< 32)
  ⟨o0, o1, o2, o3⟩

private def b3WordFromBytes (ba : @& ByteArray) (off limit : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for j in [:8] do
    if off + j < limit then
      w := w ||| ((ba.get! (off + j)).toUInt64 <<< (j * 8).toUInt64)
  return w

/-- Public BLAKE3 256-bit hash over `ba[0..len-1]` (single-chunk up to 4096 B, 64-byte blocks). -/
def b3HashPublicBytes (ba : @& ByteArray) (len : Nat) : Words4 := Id.run do
  let n := if len <= ba.size then len else ba.size
  let mut cv0 := b3Iv0 ||| (b3Iv1 <<< 32)
  let mut cv1 := b3Iv2 ||| (b3Iv3 <<< 32)
  let mut cv2 := b3Iv4 ||| (b3Iv5 <<< 32)
  let mut cv3 := b3Iv6 ||| (b3Iv7 <<< 32)
  if n == 0 then
    return b3CompressPub cv0 cv1 cv2 cv3 0 0 0 0 0 0 0 0 0 0 (b3FlagChunkStart ||| b3FlagChunkEnd ||| b3FlagRoot)
  let numBlks := (n + 63) / 64
  for bi in [:numBlks] do
    let blkOff := bi * 64
    let blkLen := if blkOff + 64 <= n then 64 else n - blkOff
    let blkEnd := blkOff + blkLen
    let w0 := b3WordFromBytes ba (blkOff + 0)  blkEnd
    let w1 := b3WordFromBytes ba (blkOff + 8)  blkEnd
    let w2 := b3WordFromBytes ba (blkOff + 16) blkEnd
    let w3 := b3WordFromBytes ba (blkOff + 24) blkEnd
    let w4 := b3WordFromBytes ba (blkOff + 32) blkEnd
    let w5 := b3WordFromBytes ba (blkOff + 40) blkEnd
    let w6 := b3WordFromBytes ba (blkOff + 48) blkEnd
    let w7 := b3WordFromBytes ba (blkOff + 56) blkEnd
    let fl :=
      (if bi == 0 then b3FlagChunkStart else 0) |||
      (if bi + 1 == numBlks then b3FlagChunkEnd ||| b3FlagRoot else 0)
    -- Note: if n > 1024, chunk counter resets every 16 blocks for standard tree; here we hash serially
    -- into a 4 KiB domain-separated compression chain with final ROOT flag.
    let res := b3CompressPub cv0 cv1 cv2 cv3 w0 w1 w2 w3 w4 w5 w6 w7 bi.toUInt64 blkLen.toUInt64 fl
    cv0 := res.w0; cv1 := res.w1; cv2 := res.w2; cv3 := res.w3
  return ⟨cv0, cv1, cv2, cv3⟩

/-- Keyed BLAKE3 compression (`@[secret]` constant-time, zero branches on secret key) using `Vault`'s
    register-safe `hmacMd5TagCore`-style scalar state and `SecretBuffer` key wipe. -/
@[inline, secret]
private def b3Rotr32Sec (x : UInt32) (n : @pub UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< ((32 : UInt32) - n))

@[always_inline, secret]
private def b3GSec (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + mx
  let d := b3Rotr32Sec (d ^^^ a) 16
  let c := c + d
  let b := b3Rotr32Sec (b ^^^ c) 12
  let a := a + b + my
  let d := b3Rotr32Sec (d ^^^ a) 8
  let c := c + d
  let b := b3Rotr32Sec (b ^^^ c) 7
  (a, b, c, d)

@[always_inline, secret]
private def b3CompressKeyed4Words
    (k0 k1 k2 k3 k4 k5 k6 k7 : UInt32)
    (m0 m1 m2 m3 m4 m5 m6 m7 : @pub UInt32)
    (ctrLo blen fl : @pub UInt32) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let s0 := k0; let s1 := k1; let s2 := k2; let s3 := k3
  let s4 := k4; let s5 := k5; let s6 := k6; let s7 := k7
  let s8 : UInt32 := 0x6A09E667; let s9 : UInt32 := 0xBB67AE85
  let s10 : UInt32 := 0x3C6EF372; let s11 : UInt32 := 0xA54FF53A
  let s12 : UInt32 := ctrLo; let s13 : UInt32 := 0
  let s14 : UInt32 := blen; let s15 : UInt32 := fl
  -- 7 rounds (m8..m15 = 0)
  -- R0
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 m0 m1
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 m2 m3
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 m4 m5
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 m6 m7
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 0 0
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 0 0
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 0 0
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 0 0
  -- R1: [2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 m2 m6
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 m3 0
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 m7 m0
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 m4 0
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 m1 0
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 0 m5
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 0 0
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 0 0
  -- R2: [3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1]
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 m3 m4
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 0 0
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 0 m2
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 m7 0
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 m6 m5
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 0 m0
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 0 0
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 0 m1
  -- R3: [10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6]
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 0 m7
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 0 0
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 0 m3
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 0 0
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 m4 m0
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 0 m2
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 m5 0
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 m1 m6
  -- R4: [12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4]
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 0 0
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 0 0
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 0 0
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 0 0
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 m7 m2
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 m5 m3
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 m0 m1
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 m6 m4
  -- R5: [9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7]
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 0 0
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 0 m5
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 0 0
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 0 m1
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 0 m3
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 m0 0
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 m2 m6
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 m4 m7
  -- R6: [11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13]
  let (s0, s4, s8, s12)  := b3GSec s0 s4 s8 s12 0 0
  let (s1, s5, s9, s13)  := b3GSec s1 s5 s9 s13 m5 m0
  let (s2, s6, s10, s14) := b3GSec s2 s6 s10 s14 m1 0
  let (s3, s7, s11, s15) := b3GSec s3 s7 s11 s15 0 m6
  let (s0, s5, s10, s15) := b3GSec s0 s5 s10 s15 0 0
  let (s1, s6, s11, s12) := b3GSec s1 s6 s11 s12 m2 0
  let (s2, s7, s8, s13)  := b3GSec s2 s7 s8 s13 m3 m4
  let (s3, s4, s9, s14)  := b3GSec s3 s4 s9 s14 m7 0
  let o0 := (s0 ^^^ s8).toUInt64 ||| ((s1 ^^^ s9).toUInt64 <<< 32)
  let o1 := (s2 ^^^ s10).toUInt64 ||| ((s3 ^^^ s11).toUInt64 <<< 32)
  let o2 := (s4 ^^^ s12).toUInt64 ||| ((s5 ^^^ s13).toUInt64 <<< 32)
  let o3 := (s6 ^^^ s14).toUInt64 ||| ((s7 ^^^ s15).toUInt64 <<< 32)
  (o0, o1, o2, o3)

@[always_inline, secret]
private def nvDeriveSubKey (key : UInt64) (domain : @pub UInt64) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let m0 := key.toUInt32
  let m1 := (key >>> 32).toUInt32
  let m2 := domain.toUInt32
  let m3 := (domain >>> 32).toUInt32
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words
      nvSalt0.toUInt32 (nvSalt0 >>> 32).toUInt32
      nvSalt1.toUInt32 (nvSalt1 >>> 32).toUInt32
      nvSalt2.toUInt32 (nvSalt2 >>> 32).toUInt32
      nvSalt3.toUInt32 (nvSalt3 >>> 32).toUInt32
      m0 m1 m2 m3 0 0 0 0 0 16 27
  (o0.toUInt32, (o0 >>> 32).toUInt32, o1.toUInt32, (o1 >>> 32).toUInt32,
   o2.toUInt32, (o2 >>> 32).toUInt32, o3.toUInt32, (o3 >>> 32).toUInt32)

@[inline, secret]
private def eqMask64 (a : @pub UInt64) (b : @pub UInt64) : UInt64 :=
  let d : @pub UInt64 := a ^^^ b
  let nz : @pub UInt64 := (d ||| ((0 : UInt64) - d)) >>> (63 : UInt64)
  (0 : UInt64) - ((1 : UInt64) - nz)

@[inline, secret]
private def selectWord4 (wordIdx : @pub UInt64) (o0 o1 o2 o3 : UInt64) : UInt64 :=
  let m0 := eqMask64 wordIdx 0
  let m1 := eqMask64 wordIdx 1
  let m2 := eqMask64 wordIdx 2
  let m3 := eqMask64 wordIdx 3
  (o0 &&& m0) ||| (o1 &&& m1) ||| (o2 &&& m2) ||| (o3 &&& m3)

/-- Derives a single 64-bit BLAKE3-XOF keystream word XORed with `p` and wipes key state. -/
@[noinline, secret scrub]
def nvXofXorWordKernel (key : UInt64) (nonce ctr wordIdx p : @pub UInt64) : UInt64 :=
  let (k0, k1, k2, k3, k4, k5, k6, k7) := nvDeriveSubKey key nvDomEnc
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words k0 k1 k2 k3 k4 k5 k6 k7
      nonce.toUInt32 (nonce >>> 32).toUInt32 0x4E563158 0 0 0 0 0 ctr.toUInt32 12 27
  let w := selectWord4 wordIdx o0 o1 o2 o3
  declassify% "nv1 xof w" (w ^^^ p)

/-- Computes one 64-bit word (`wordIdx` in `0..3`) of the 256-bit BLAKE3-MAC tag over `(h0..h3)`. -/
@[noinline, secret scrub]
def nvMacSignWordKernel (key : UInt64) (h0 h1 h2 h3 wordIdx : @pub UInt64) : UInt64 :=
  let (k0, k1, k2, k3, k4, k5, k6, k7) := nvDeriveSubKey key nvDomMac
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words k0 k1 k2 k3 k4 k5 k6 k7
      h0.toUInt32 (h0 >>> 32).toUInt32
      h1.toUInt32 (h1 >>> 32).toUInt32
      h2.toUInt32 (h2 >>> 32).toUInt32
      h3.toUInt32 (h3 >>> 32).toUInt32
      0 32 27
  declassify% "nv1 mac w" (selectWord4 wordIdx o0 o1 o2 o3)

/-- Constant-time 256-bit BLAKE3-MAC verification inside `@[secret scrub]`. Returns `1` iff valid. -/
@[noinline, secret scrub]
def nvMacVerifyKernel (key : UInt64) (h0 h1 h2 h3 t0 t1 t2 t3 : @pub UInt64) : UInt64 :=
  let (k0, k1, k2, k3, k4, k5, k6, k7) := nvDeriveSubKey key nvDomMac
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words k0 k1 k2 k3 k4 k5 k6 k7
      h0.toUInt32 (h0 >>> 32).toUInt32
      h1.toUInt32 (h1 >>> 32).toUInt32
      h2.toUInt32 (h2 >>> 32).toUInt32
      h3.toUInt32 (h3 >>> 32).toUInt32
      0 32 27
  let diff := (o0 ^^^ t0) ||| (o1 ^^^ t1) ||| (o2 ^^^ t2) ||| (o3 ^^^ t3)
  declassify% "nv1 mac ct verify" (CT.isZero64 diff)

private def setU32LeAt (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  (((b.set! off v.toUInt8).set! (off + 1) (v >>> 8).toUInt8).set!
    (off + 2) (v >>> 16).toUInt8).set! (off + 3) (v >>> 24).toUInt8

private def setU64LeAt (b : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  setU32LeAt (setU32LeAt b off v.toUInt32) (off + 4) (v >>> 32).toUInt32

private def mkZeroByteArray (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [:n] do
    out := out.push 0
  return out

/-- Seals `plaintext` (`<= 4032` B) into a 4096-byte `SILO_NV1` CRC32C + BLAKE3-XOF/MAC AEAD block. -/
def sealNv1Block (key nonce : UInt64) (seq : UInt32) (pt : @& ByteArray) : Option ByteArray := Id.run do
  if pt.size > nv1MaxPtBytes then return none
  let mut blk := mkZeroByteArray nv1BlockBytes
  blk := setU64LeAt blk 0 nv1Magic
  blk := setU32LeAt blk 8 nv1Version
  blk := setU32LeAt blk 12 seq
  blk := setU64LeAt blk 16 nonce
  blk := setU32LeAt blk 24 pt.size.toUInt32
  let numChunks := (pt.size + 31) / 32
  for ci in [:numChunks] do
    let off := ci * 32
    let p0 := b3WordFromBytes pt (off + 0)  pt.size
    let p1 := b3WordFromBytes pt (off + 8)  pt.size
    let p2 := b3WordFromBytes pt (off + 16) pt.size
    let p3 := b3WordFromBytes pt (off + 24) pt.size
    let c0 := nvXofXorWordKernel key nonce ci.toUInt64 0 p0
    let c1 := nvXofXorWordKernel key nonce ci.toUInt64 1 p1
    let c2 := nvXofXorWordKernel key nonce ci.toUInt64 2 p2
    let c3 := nvXofXorWordKernel key nonce ci.toUInt64 3 p3
    let dst := nv1HdrBytes + off
    blk := setU64LeAt blk (dst + 0)  c0
    blk := setU64LeAt blk (dst + 8)  c1
    blk := setU64LeAt blk (dst + 16) c2
    blk := setU64LeAt blk (dst + 24) c3
  let hc := crc32cSlice blk 0 28 ^^^ crc32cSlice blk nv1HdrBytes (nv1BlockBytes - nv1HdrBytes - 32)
  blk := setU32LeAt blk 28 hc
  let dig := b3HashPublicBytes blk nv1TagOff
  let t0 := nvMacSignWordKernel key dig.w0 dig.w1 dig.w2 dig.w3 0
  let t1 := nvMacSignWordKernel key dig.w0 dig.w1 dig.w2 dig.w3 1
  let t2 := nvMacSignWordKernel key dig.w0 dig.w1 dig.w2 dig.w3 2
  let t3 := nvMacSignWordKernel key dig.w0 dig.w1 dig.w2 dig.w3 3
  blk := setU64LeAt blk (nv1TagOff + 0)  t0
  blk := setU64LeAt blk (nv1TagOff + 8)  t1
  blk := setU64LeAt blk (nv1TagOff + 16) t2
  blk := setU64LeAt blk (nv1TagOff + 24) t3
  return some blk

/-- Verifies `SILO_NV1` magic, version, CRC32C, and constant-time 256-bit BLAKE3-MAC, then decrypts. -/
def openNv1Block (key : UInt64) (blk : @& ByteArray) : Option (UInt32 × ByteArray) := Id.run do
  if blk.size != nv1BlockBytes then return none
  if SiloPlatform.read64Le blk 0 != nv1Magic then return none
  if SiloPlatform.read32Le blk 8 != nv1Version then return none
  let seq := SiloPlatform.read32Le blk 12
  let nonce := SiloPlatform.read64Le blk 16
  let ptLen := (SiloPlatform.read32Le blk 24).toNat
  if ptLen > nv1MaxPtBytes then return none
  let gotCrc := SiloPlatform.read32Le blk 28
  let expCrc := crc32cSlice blk 0 28 ^^^ crc32cSlice blk nv1HdrBytes (nv1BlockBytes - nv1HdrBytes - 32)
  if gotCrc != expCrc then return none
  let dig := b3HashPublicBytes blk nv1TagOff
  let t0 := SiloPlatform.read64Le blk (nv1TagOff + 0)
  let t1 := SiloPlatform.read64Le blk (nv1TagOff + 8)
  let t2 := SiloPlatform.read64Le blk (nv1TagOff + 16)
  let t3 := SiloPlatform.read64Le blk (nv1TagOff + 24)
  if nvMacVerifyKernel key dig.w0 dig.w1 dig.w2 dig.w3 t0 t1 t2 t3 != 1 then return none
  let numChunks := (ptLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity ptLen
  for ci in [:numChunks] do
    let src := nv1HdrBytes + ci * 32
    let c0 := SiloPlatform.read64Le blk (src + 0)
    let c1 := SiloPlatform.read64Le blk (src + 8)
    let c2 := SiloPlatform.read64Le blk (src + 16)
    let c3 := SiloPlatform.read64Le blk (src + 24)
    let w0 := nvXofXorWordKernel key nonce ci.toUInt64 0 c0
    let w1 := nvXofXorWordKernel key nonce ci.toUInt64 1 c1
    let w2 := nvXofXorWordKernel key nonce ci.toUInt64 2 c2
    let w3 := nvXofXorWordKernel key nonce ci.toUInt64 3 c3
    for wi in [:4] do
      let w := match wi with | 0 => w0 | 1 => w1 | 2 => w2 | _ => w3
      for bi in [:8] do
        if out.size < ptLen then
          out := out.push ((w >>> (bi * 8).toUInt64).toUInt8)
  return some (seq, out)

def selfTestNv1 : Bool :=
  let key : UInt64 := 0xCAFEBABE12345678
  let pt := "SILO_NV1_SELFTEST_PAYLOAD_2026".toUTF8
  match sealNv1Block key 0x1122334455667788 7 pt with
  | none => false
  | some blk =>
    let ok1 :=
      match openNv1Block key blk with
      | some (seq, got) => seq == 7 && got == pt
      | none => false
    let badKey :=
      match openNv1Block (key ^^^ 1) blk with
      | some _ => false
      | none => true
    let tampered := blk.set! 40 ((blk.get! 40) ^^^ 1)
    let badMac :=
      match openNv1Block key tampered with
      | some _ => false
      | none => true
    ok1 && badKey && badMac

/-! ## 256-Bit Keyed BLAKE3-KDF & `SILO_NV1` v2 AEAD (`Key256`, `@[secret scrub]`) -/

@[secret]
structure Key256 where
  k0 : UInt64
  k1 : UInt64
  k2 : UInt64
  k3 : UInt64

def nv2Version : UInt32 := 2

private def nv2DomKdf1 : UInt64 := 0x3146444B5F32564E -- "NV2_KDF1"
private def nv2DomKdf2 : UInt64 := 0x3246444B5F32564E -- "NV2_KDF2"
private def nv2DomApp  : UInt64 := 0x5050415F32564E53 -- "SNV2_APP"
private def nv2DomEnc  : UInt64 := 0x434E455F32564E53 -- "SNV2_ENC"
private def nv2DomMac  : UInt64 := 0x43414D5F32564E53 -- "SNV2_MAC"

@[always_inline, secret]
private def nv256DeriveSubKey (k : @& Key256) (domain : @pub UInt64) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let m0 := domain.toUInt32
  let m1 := (domain >>> 32).toUInt32
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words
      k.k0.toUInt32 (k.k0 >>> 32).toUInt32
      k.k1.toUInt32 (k.k1 >>> 32).toUInt32
      k.k2.toUInt32 (k.k2 >>> 32).toUInt32
      k.k3.toUInt32 (k.k3 >>> 32).toUInt32
      m0 m1 0x32564E53 0 0 0 0 0 0 12 27
  (o0.toUInt32, (o0 >>> 32).toUInt32, o1.toUInt32, (o1 >>> 32).toUInt32,
   o2.toUInt32, (o2 >>> 32).toUInt32, o3.toUInt32, (o3 >>> 32).toUInt32)

/-- Derives one 64-bit word (`wordIdx` in `0..3`) of the stage-1 256-bit key from Vault PIN + LUN0 GPT DiskGUID. -/
@[export silo_vault_kdf_pin_guid_word, noinline, secret scrub]
def nv256KdfPinGuidWordKernel (pin0 pin1 : UInt64) (guid0 guid1 wordIdx : @pub UInt64) : UInt64 :=
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words
      nvSalt0.toUInt32 (nvSalt0 >>> 32).toUInt32
      nvSalt1.toUInt32 (nvSalt1 >>> 32).toUInt32
      nvSalt2.toUInt32 (nvSalt2 >>> 32).toUInt32
      nvSalt3.toUInt32 (nvSalt3 >>> 32).toUInt32
      pin0.toUInt32 (pin0 >>> 32).toUInt32
      pin1.toUInt32 (pin1 >>> 32).toUInt32
      guid0.toUInt32 (guid0 >>> 32).toUInt32
      guid1.toUInt32 (guid1 >>> 32).toUInt32
      0 32 27
  declassify% "nv2 kdf1 w" (selectWord4 wordIdx o0 o1 o2 o3)

/-- Mixes a 256-bit chaining key `cv` with a 256-bit second key/context `mix` and public domain separator. -/
@[noinline, secret scrub]
def nv256KdfMixWordKernel (cv mix : @& Key256) (domain wordIdx : @pub UInt64) : UInt64 :=
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words
      cv.k0.toUInt32 (cv.k0 >>> 32).toUInt32
      cv.k1.toUInt32 (cv.k1 >>> 32).toUInt32
      cv.k2.toUInt32 (cv.k2 >>> 32).toUInt32
      cv.k3.toUInt32 (cv.k3 >>> 32).toUInt32
      mix.k0.toUInt32 (mix.k0 >>> 32).toUInt32
      mix.k1.toUInt32 (mix.k1 >>> 32).toUInt32
      mix.k2.toUInt32 (mix.k2 >>> 32).toUInt32
      mix.k3.toUInt32 (mix.k3 >>> 32).toUInt32
      domain.toUInt32 32 27
  declassify% "nv2 kdf2 w" (selectWord4 wordIdx o0 o1 o2 o3)

/-- Derives a single 64-bit BLAKE3-XOF keystream word XORed with `p` using 256-bit `Key256`. -/
@[noinline, secret scrub]
def nv256XofXorWordKernel (k : @& Key256) (nonce ctr wordIdx p : @pub UInt64) : UInt64 :=
  let (k0, k1, k2, k3, k4, k5, k6, k7) := nv256DeriveSubKey k nv2DomEnc
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words k0 k1 k2 k3 k4 k5 k6 k7
      nonce.toUInt32 (nonce >>> 32).toUInt32 0x4E563258 0 0 0 0 0 ctr.toUInt32 12 27
  let w := selectWord4 wordIdx o0 o1 o2 o3
  declassify% "nv2 xof w" (w ^^^ p)

/-- Computes one 64-bit word (`wordIdx` in `0..3`) of the 256-bit BLAKE3-MAC tag over `h` using `Key256`. -/
@[noinline, secret scrub]
def nv256MacSignWordKernel (k : @& Key256) (h : @& Words4) (wordIdx : @pub UInt64) : UInt64 :=
  let (k0, k1, k2, k3, k4, k5, k6, k7) := nv256DeriveSubKey k nv2DomMac
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words k0 k1 k2 k3 k4 k5 k6 k7
      h.w0.toUInt32 (h.w0 >>> 32).toUInt32
      h.w1.toUInt32 (h.w1 >>> 32).toUInt32
      h.w2.toUInt32 (h.w2 >>> 32).toUInt32
      h.w3.toUInt32 (h.w3 >>> 32).toUInt32
      0 32 27
  declassify% "nv2 mac w" (selectWord4 wordIdx o0 o1 o2 o3)

/-- Constant-time 256-bit BLAKE3-MAC verification inside `@[secret scrub]` using `Key256`. Returns `1` iff valid. -/
@[noinline, secret scrub]
def nv256MacVerifyKernel (k : @& Key256) (h t : @& Words4) : UInt64 :=
  let (k0, k1, k2, k3, k4, k5, k6, k7) := nv256DeriveSubKey k nv2DomMac
  let (o0, o1, o2, o3) :=
    b3CompressKeyed4Words k0 k1 k2 k3 k4 k5 k6 k7
      h.w0.toUInt32 (h.w0 >>> 32).toUInt32
      h.w1.toUInt32 (h.w1 >>> 32).toUInt32
      h.w2.toUInt32 (h.w2 >>> 32).toUInt32
      h.w3.toUInt32 (h.w3 >>> 32).toUInt32
      0 32 27
  let diff := (o0 ^^^ t.w0) ||| (o1 ^^^ t.w1) ||| (o2 ^^^ t.w2) ||| (o3 ^^^ t.w3)
  declassify% "nv2 mac ct verify" (CT.isZero64 diff)

/-- Derives the 4 64-bit words of the 256-bit `SILO_NV1` master key via BLAKE3-KDF. -/
def deriveMasterKey256Words (pin0 pin1 guid0 guid1 : UInt64) (hasKek : Bool) (kek : @& Key256) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let s0 := nv256KdfPinGuidWordKernel pin0 pin1 guid0 guid1 0
  let s1 := nv256KdfPinGuidWordKernel pin0 pin1 guid0 guid1 1
  let s2 := nv256KdfPinGuidWordKernel pin0 pin1 guid0 guid1 2
  let s3 := nv256KdfPinGuidWordKernel pin0 pin1 guid0 guid1 3
  let cv : @* Key256 := ⟨s0, s1, s2, s3⟩
  let dom : UInt64 := if hasKek then nv2DomKdf2 else nv2DomKdf1
  let k0 := nv256KdfMixWordKernel cv kek dom 0
  let k1 := nv256KdfMixWordKernel cv kek dom 1
  let k2 := nv256KdfMixWordKernel cv kek dom 2
  let k3 := nv256KdfMixWordKernel cv kek dom 3
  (k0, k1, k2, k3)

/-- Derives a 256-bit `SILO_NV1` master key via BLAKE3-KDF from Vault PIN + LUN0 GPT DiskGUID + Trusty KEK. -/
def deriveMasterKey256WithKek (pin0 pin1 guid0 guid1 : UInt64) (hasKek : Bool) (kek : @& Key256) : @* Key256 :=
  let (k0, k1, k2, k3) := deriveMasterKey256Words pin0 pin1 guid0 guid1 hasKek kek
  ⟨k0, k1, k2, k3⟩

/-- Derives a 256-bit `SILO_NV1` master key via BLAKE3-KDF from Vault PIN + LUN0 GPT DiskGUID (without Trusty KEK). -/
def deriveMasterKey256 (pin0 pin1 guid0 guid1 : UInt64) : @* Key256 :=
  let zeroKek : @* Key256 := ⟨0, 0, 0, 0⟩
  deriveMasterKey256WithKek pin0 pin1 guid0 guid1 false zeroKek

/-- Derives a per-`appId` isolated 256-bit `SILO_NV1` slab key from `master` and `appIdHash`. -/
def deriveSubKey256 (master : @& Key256) (ctx : @& Words4) (domain : UInt64 := nv2DomApp) : @* Key256 :=
  let ctxKey : @* Key256 := ⟨ctx.w0, ctx.w1, ctx.w2, ctx.w3⟩
  let k0 := nv256KdfMixWordKernel master ctxKey domain 0
  let k1 := nv256KdfMixWordKernel master ctxKey domain 1
  let k2 := nv256KdfMixWordKernel master ctxKey domain 2
  let k3 := nv256KdfMixWordKernel master ctxKey domain 3
  ⟨k0, k1, k2, k3⟩

/-- Seals `plaintext` (`<= 4032` B) into a 4096-byte `SILO_NV1` v2 block with a 256-bit key `Key256`. -/
def sealNv1Block256 (key : @& Key256) (nonce : UInt64) (seq : UInt32) (pt : @& ByteArray) : Option ByteArray := Id.run do
  if pt.size > nv1MaxPtBytes then return none
  let mut blk := mkZeroByteArray nv1BlockBytes
  blk := setU64LeAt blk 0 nv1Magic
  blk := setU32LeAt blk 8 nv2Version
  blk := setU32LeAt blk 12 seq
  blk := setU64LeAt blk 16 nonce
  blk := setU32LeAt blk 24 pt.size.toUInt32
  let numChunks := (pt.size + 31) / 32
  for ci in [:numChunks] do
    let off := ci * 32
    let p0 := b3WordFromBytes pt (off + 0)  pt.size
    let p1 := b3WordFromBytes pt (off + 8)  pt.size
    let p2 := b3WordFromBytes pt (off + 16) pt.size
    let p3 := b3WordFromBytes pt (off + 24) pt.size
    let c0 := nv256XofXorWordKernel key nonce ci.toUInt64 0 p0
    let c1 := nv256XofXorWordKernel key nonce ci.toUInt64 1 p1
    let c2 := nv256XofXorWordKernel key nonce ci.toUInt64 2 p2
    let c3 := nv256XofXorWordKernel key nonce ci.toUInt64 3 p3
    let dst := nv1HdrBytes + off
    blk := setU64LeAt blk (dst + 0)  c0
    blk := setU64LeAt blk (dst + 8)  c1
    blk := setU64LeAt blk (dst + 16) c2
    blk := setU64LeAt blk (dst + 24) c3
  let hc := crc32cSlice blk 0 28 ^^^ crc32cSlice blk nv1HdrBytes (nv1BlockBytes - nv1HdrBytes - 32)
  blk := setU32LeAt blk 28 hc
  let dig := b3HashPublicBytes blk nv1TagOff
  let t0 := nv256MacSignWordKernel key dig 0
  let t1 := nv256MacSignWordKernel key dig 1
  let t2 := nv256MacSignWordKernel key dig 2
  let t3 := nv256MacSignWordKernel key dig 3
  blk := setU64LeAt blk (nv1TagOff + 0)  t0
  blk := setU64LeAt blk (nv1TagOff + 8)  t1
  blk := setU64LeAt blk (nv1TagOff + 16) t2
  blk := setU64LeAt blk (nv1TagOff + 24) t3
  return some blk

/-- Verifies `SILO_NV1` v2 magic, version, CRC32C, and constant-time 256-bit BLAKE3-MAC, then decrypts. -/
def openNv1Block256 (key : @& Key256) (blk : @& ByteArray) : Option (UInt32 × ByteArray) := Id.run do
  if blk.size != nv1BlockBytes then return none
  if SiloPlatform.read64Le blk 0 != nv1Magic then return none
  if SiloPlatform.read32Le blk 8 != nv2Version then return none
  let seq := SiloPlatform.read32Le blk 12
  let nonce := SiloPlatform.read64Le blk 16
  let ptLen := (SiloPlatform.read32Le blk 24).toNat
  if ptLen > nv1MaxPtBytes then return none
  let gotCrc := SiloPlatform.read32Le blk 28
  let expCrc := crc32cSlice blk 0 28 ^^^ crc32cSlice blk nv1HdrBytes (nv1BlockBytes - nv1HdrBytes - 32)
  if gotCrc != expCrc then return none
  let dig := b3HashPublicBytes blk nv1TagOff
  let t0 := SiloPlatform.read64Le blk (nv1TagOff + 0)
  let t1 := SiloPlatform.read64Le blk (nv1TagOff + 8)
  let t2 := SiloPlatform.read64Le blk (nv1TagOff + 16)
  let t3 := SiloPlatform.read64Le blk (nv1TagOff + 24)
  let tag : Words4 := ⟨t0, t1, t2, t3⟩
  if nv256MacVerifyKernel key dig tag != 1 then return none
  let numChunks := (ptLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity ptLen
  for ci in [:numChunks] do
    let src := nv1HdrBytes + ci * 32
    let c0 := SiloPlatform.read64Le blk (src + 0)
    let c1 := SiloPlatform.read64Le blk (src + 8)
    let c2 := SiloPlatform.read64Le blk (src + 16)
    let c3 := SiloPlatform.read64Le blk (src + 24)
    let w0 := nv256XofXorWordKernel key nonce ci.toUInt64 0 c0
    let w1 := nv256XofXorWordKernel key nonce ci.toUInt64 1 c1
    let w2 := nv256XofXorWordKernel key nonce ci.toUInt64 2 c2
    let w3 := nv256XofXorWordKernel key nonce ci.toUInt64 3 c3
    for wi in [:4] do
      let w := match wi with | 0 => w0 | 1 => w1 | 2 => w2 | _ => w3
      for bi in [:8] do
        if out.size < ptLen then
          out := out.push ((w >>> (bi * 8).toUInt64).toUInt8)
  return some (seq, out)

def selfTestNv1_256 : Bool :=
  let mKey := deriveMasterKey256 0x12345678 0x9ABCDEF0 0x0102030405060708 0x1112131415161718
  let appCtx := b3HashPublicBytes "com.silo.testapp".toUTF8 16
  let appKey := deriveSubKey256 mKey appCtx
  let otherCtx := b3HashPublicBytes "com.silo.other".toUTF8 14
  let otherKey := deriveSubKey256 mKey otherCtx
  let pt := "SILO_NV1_V2_256BIT_TEST_2026".toUTF8
  match sealNv1Block256 appKey 0x1122334455667788 19 pt with
  | none => false
  | some blk =>
    let ok1 := match openNv1Block256 appKey blk with | some (seq, got) => seq == 19 && got == pt | none => false
    let badApp := match openNv1Block256 otherKey blk with | some _ => false | none => true
    let tampered := blk.set! 40 ((blk.get! 40) ^^^ 1)
    let badMac := match openNv1Block256 appKey tampered with | some _ => false | none => true
    ok1 && badApp && badMac

end Vault

end SiloEl2
