import SecpCt.SecretOps

/-! # SiloEl2.Btc.Sha512Steps — SHA-512 on a secret cell, step by step

Everything BIP 39 and BIP 32 derive a key with is SHA-512 of something secret. This is
`SecpCt/SecretShaSteps.lean` once more with 64-bit words: a `SecretSha512` is one cell with the chaining value
(`h0`…`h7`), the working words of the rounds (`v0`…`v7`) and sixteen words of schedule (`w0`…`w15`), and every
step rewrites some of them in place, with additions, rotations by fixed amounts and bitwise operations only.
The rounds are in groups of sixteen, so that eight words are in registers and the rest stay in the cell.

Two smaller cells go with it. A `SecretDigest` is the eight words a hash ends with; it is also how a BIP 32
private key is held, the key in the left four words and the chain code in the right four. A `SecretBlock` is
the sixteen words a hash takes in. The steps between them are here too, `compress` and what uses it in
`Sha512.lean`. -/

namespace SiloEl2.Btc
open SecpCt

/-- What a SHA-512 or HMAC-SHA512 ends with, most significant word first. -/
@[secret]
structure SecretDigest where
  d0 : UInt64
  d1 : UInt64
  d2 : UInt64
  d3 : UInt64
  d4 : UInt64
  d5 : UInt64
  d6 : UInt64
  d7 : UInt64

/-- One block of a message, or an HMAC key filled up with zeros. -/
@[secret]
structure SecretBlock where
  b0 : UInt64
  b1 : UInt64
  b2 : UInt64
  b3 : UInt64
  b4 : UInt64
  b5 : UInt64
  b6 : UInt64
  b7 : UInt64
  b8 : UInt64
  b9 : UInt64
  b10 : UInt64
  b11 : UInt64
  b12 : UInt64
  b13 : UInt64
  b14 : UInt64
  b15 : UInt64

/-- The chaining value, the working words and the schedule of one SHA-512 computation. -/
@[secret]
structure SecretSha512 where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  v4 : UInt64
  v5 : UInt64
  v6 : UInt64
  v7 : UInt64
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  w8 : UInt64
  w9 : UInt64
  w10 : UInt64
  w11 : UInt64
  w12 : UInt64
  w13 : UInt64
  w14 : UInt64
  w15 : UInt64

/-! ## The rounds and the schedule, on words -/

@[inline, secret] def rotr64 (x : UInt64) (n : @pub UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- One round: the eight working words after it, for the round's constant `k` and schedule word `w`. -/
@[inline] def round (a b c d e f g h k w : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let S1 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41
  let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
  let t1 := h + S1 + ch + k + w
  let S0 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  (t1 + S0 + maj, a, b, c, d + t1, e, f, g)

/-- Rounds 0 to 15, on the sixteen schedule words for them. -/
@[inline] def rounds0 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x428a2f98d728ae22 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x7137449123ef65cd w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xb5c0fbcfec4d3b2f w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xe9b5dba58189dbbc w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x3956c25bf348b538 w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x59f111f1b605d019 w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x923f82a4af194f9b w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xab1c5ed5da6d8118 w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd807aa98a3030242 w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x12835b0145706fbe w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x243185be4ee4b28c w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x550c7dc3d5ffb4e2 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x72be5d74f27b896f w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x80deb1fe3b1696b1 w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x9bdc06a725c71235 w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc19bf174cf692694 w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 16 to 31, on the sixteen schedule words for them. -/
@[inline] def rounds1 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xe49b69c19ef14ad2 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xefbe4786384f25e3 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x0fc19dc68b8cd5b5 w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x240ca1cc77ac9c65 w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x2de92c6f592b0275 w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4a7484aa6ea6e483 w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x5cb0a9dcbd41fbd4 w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x76f988da831153b5 w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x983e5152ee66dfab w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa831c66d2db43210 w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xb00327c898fb213f w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xbf597fc7beef0ee4 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc6e00bf33da88fc2 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd5a79147930aa725 w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x06ca6351e003826f w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x142929670a0e6e70 w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 32 to 47, on the sixteen schedule words for them. -/
@[inline] def rounds2 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x27b70a8546d22ffc w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x2e1b21385c26c926 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4d2c6dfc5ac42aed w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x53380d139d95b3df w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x650a73548baf63de w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x766a0abb3c77b2a8 w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x81c2c92e47edaee6 w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x92722c851482353b w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa2bfe8a14cf10364 w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa81a664bbc423001 w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc24b8b70d0f89791 w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc76c51a30654be30 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd192e819d6ef5218 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd69906245565a910 w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xf40e35855771202a w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x106aa07032bbd1b8 w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 48 to 63, on the sixteen schedule words for them. -/
@[inline] def rounds3 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x19a4c116b8d2d0c8 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x1e376c085141ab53 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x2748774cdf8eeb99 w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x34b0bcb5e19b48a8 w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x391c0cb3c5c95a63 w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4ed8aa4ae3418acb w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x5b9cca4f7763e373 w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x682e6ff3d6b2b8a3 w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x748f82ee5defb2fc w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x78a5636f43172f60 w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x84c87814a1f0ab72 w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x8cc702081a6439ec w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x90befffa23631e28 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa4506cebde82bde9 w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xbef9a3f7b2c67915 w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc67178f2e372532b w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 64 to 79, on the sixteen schedule words for them. -/
@[inline] def rounds4 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xca273eceea26619c w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd186b8c721c0c207 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xeada7dd6cde0eb1e w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xf57d4f7fee6ed178 w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x06f067aa72176fba w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x0a637dc5a2c898a6 w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x113f9804bef90dae w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x1b710b35131c471b w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x28db77f523047d84 w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x32caab7b40c72493 w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x3c9ebe0a15c9bebc w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x431d67c49c100d4c w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4cc5d4becb3e42b6 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x597f299cfc657e2a w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x5fcb6fab3ad6faec w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x6c44198c4a475817 w15
  (a, b, c, d, e, f, g, h)

/-- One new schedule word, from the word sixteen before it, and those fifteen, seven and two before. -/
@[inline] def nextWord (w16 w15 w7 w2 : UInt64) : UInt64 :=
  w16 + (rotr64 w15 1 ^^^ rotr64 w15 8 ^^^ (w15 >>> 7)) + w7 + (rotr64 w2 19 ^^^ rotr64 w2 61 ^^^ (w2 >>> 6))

namespace SecretSha512

/-! ## The steps of one block -/

/-- The working words start as the chaining value. -/
@[noinline, secret]
def start (s : @* SecretSha512) : @* SecretSha512 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 0 to 15 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds0 (s : @* SecretSha512) : @* SecretSha512 :=
  let r := Btc.rounds0 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 16 to 31 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds1 (s : @* SecretSha512) : @* SecretSha512 :=
  let r := Btc.rounds1 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 32 to 47 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds2 (s : @* SecretSha512) : @* SecretSha512 :=
  let r := Btc.rounds2 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 48 to 63 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds3 (s : @* SecretSha512) : @* SecretSha512 :=
  let r := Btc.rounds3 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 64 to 79 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds4 (s : @* SecretSha512) : @* SecretSha512 :=
  let r := Btc.rounds4 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
    s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- The schedule's next sixteen words, over the last sixteen. -/
@[noinline, secret]
def schedule (s : @* SecretSha512) : @* SecretSha512 :=
  let w0 := nextWord s.w0 s.w1 s.w9 s.w14
  let w1 := nextWord s.w1 s.w2 s.w10 s.w15
  let w2 := nextWord s.w2 s.w3 s.w11 w0
  let w3 := nextWord s.w3 s.w4 s.w12 w1
  let w4 := nextWord s.w4 s.w5 s.w13 w2
  let w5 := nextWord s.w5 s.w6 s.w14 w3
  let w6 := nextWord s.w6 s.w7 s.w15 w4
  let w7 := nextWord s.w7 s.w8 w0 w5
  let w8 := nextWord s.w8 s.w9 w1 w6
  let w9 := nextWord s.w9 s.w10 w2 w7
  let w10 := nextWord s.w10 s.w11 w3 w8
  let w11 := nextWord s.w11 s.w12 w4 w9
  let w12 := nextWord s.w12 s.w13 w5 w10
  let w13 := nextWord s.w13 s.w14 w6 w11
  let w14 := nextWord s.w14 s.w15 w7 w12
  let w15 := nextWord s.w15 w0 w8 w13
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

/-- The chaining value takes the working words in: the end of a block. -/
@[noinline, secret]
def finish (s : @* SecretSha512) : @* SecretSha512 :=
  ⟨s.h0 + s.v0, s.h1 + s.v1, s.h2 + s.v2, s.h3 + s.v3, s.h4 + s.v4, s.h5 + s.v5, s.h6 + s.v6, s.h7 + s.v7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-! ## What goes in and what comes out -/

/-- A new cell at SHA-512's own starting value, with `fill` (not secret: zero) in the other words. A function
and not a constant: a constant is made once and shared, and a cell has one owner. -/
@[noinline]
def fresh (fill : UInt64) : @* SecretSha512 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
   fill, fill, fill, fill, fill, fill, fill, fill,
   fill, fill, fill, fill, fill, fill, fill, fill, fill, fill, fill, fill, fill, fill, fill, fill⟩

/-- The next block is `b`, each word exclusive-or'd with `pad`: HMAC's two pads, or 0 for a message. -/
@[noinline, secret]
def setBlock (b : @& SecretBlock) (pad : @pub UInt64) (s : @* SecretSha512) : @* SecretSha512 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   b.b0 ^^^ pad, b.b1 ^^^ pad, b.b2 ^^^ pad, b.b3 ^^^ pad, b.b4 ^^^ pad, b.b5 ^^^ pad, b.b6 ^^^ pad, b.b7 ^^^ pad,
   b.b8 ^^^ pad, b.b9 ^^^ pad, b.b10 ^^^ pad, b.b11 ^^^ pad, b.b12 ^^^ pad, b.b13 ^^^ pad, b.b14 ^^^ pad, b.b15 ^^^ pad⟩

/-- The chaining value is `d`: where an HMAC goes on after the block with its key. -/
@[noinline, secret]
def setState (d : @& SecretDigest) (s : @* SecretSha512) : @* SecretSha512 :=
  ⟨d.d0, d.d1, d.d2, d.d3, d.d4, d.d5, d.d6, d.d7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- The digest just made becomes the next message, with the padding for 64 bytes after a block of key
(1536 bits), and the chaining value is `d`. Both halves of an HMAC over a digest are this. -/
@[noinline, secret]
def feedDigest (d : @& SecretDigest) (s : @* SecretSha512) : @* SecretSha512 :=
  ⟨d.d0, d.d1, d.d2, d.d3, d.d4, d.d5, d.d6, d.d7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 1536⟩

/-- `out :=` the chaining value. `out`'s own words are read and discarded by a mask of all ones (see
`SecretSc.reduceWideInPlace`). -/
@[noinline, secret]
def digestInPlace (s : @& SecretSha512) (out : @* SecretDigest) : @* SecretDigest :=
  let m := sMask 1
  ⟨sSelect m s.h0 out.d0, sSelect m s.h1 out.d1, sSelect m s.h2 out.d2, sSelect m s.h3 out.d3,
   sSelect m s.h4 out.d4, sSelect m s.h5 out.d5, sSelect m s.h6 out.d6, sSelect m s.h7 out.d7⟩

/-- `out := out ^^^` the chaining value: PBKDF2's sum. -/
@[noinline, secret]
def xorDigestInPlace (s : @& SecretSha512) (out : @* SecretDigest) : @* SecretDigest :=
  ⟨s.h0 ^^^ out.d0, s.h1 ^^^ out.d1, s.h2 ^^^ out.d2, s.h3 ^^^ out.d3, s.h4 ^^^ out.d4, s.h5 ^^^ out.d5, s.h6 ^^^ out.d6, s.h7 ^^^ out.d7⟩

end SecretSha512

namespace SecretBlock

/-- The 128 bytes at `off`, straight into a cell. Bytes past the end read as zero, eight at a time. -/
@[noinline]
def ofBytes (b : @& ByteArray) (off : Nat) : @* SecretBlock :=
  ⟨wordAt b (off + 0), wordAt b (off + 8), wordAt b (off + 16), wordAt b (off + 24),
   wordAt b (off + 32), wordAt b (off + 40), wordAt b (off + 48), wordAt b (off + 56),
   wordAt b (off + 64), wordAt b (off + 72), wordAt b (off + 80), wordAt b (off + 88),
   wordAt b (off + 96), wordAt b (off + 104), wordAt b (off + 112), wordAt b (off + 120)⟩

/-- `out :=` the HMAC key that is a digest: a password longer than a block is hashed first. -/
@[noinline, secret]
def ofDigestInPlace (d : @& SecretDigest) (out : @* SecretBlock) : @* SecretBlock :=
  let m := sMask 1
  ⟨sSelect m d.d0 out.b0, sSelect m d.d1 out.b1, sSelect m d.d2 out.b2, sSelect m d.d3 out.b3,
   sSelect m d.d4 out.b4, sSelect m d.d5 out.b5, sSelect m d.d6 out.b6, sSelect m d.d7 out.b7, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `out :=` the HMAC key that is a private node's chain code. -/
@[noinline, secret]
def ofChainInPlace (n : @& SecretDigest) (out : @* SecretBlock) : @* SecretBlock :=
  let m := sMask 1
  ⟨sSelect m n.d4 out.b0, sSelect m n.d5 out.b1, sSelect m n.d6 out.b2, sSelect m n.d7 out.b3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `out :=` what BIP 32 hashes for a hardened child: a zero byte, the 32 of the private key, the four of the
child's number; then the padding for 37 bytes after a block of key (1320 bits). -/
@[noinline, secret]
def hardenedInPlace (n : @& SecretDigest) (child : @pub UInt64) (out : @* SecretBlock) : @* SecretBlock :=
  let m := sMask 1
  ⟨sSelect m (n.d0 >>> 8) out.b0, sSelect m (n.d0 <<< 56 ||| n.d1 >>> 8) out.b1,
   sSelect m (n.d1 <<< 56 ||| n.d2 >>> 8) out.b2, sSelect m (n.d2 <<< 56 ||| n.d3 >>> 8) out.b3,
   sSelect m (n.d3 <<< 56 ||| child <<< 24 ||| 0x800000) out.b4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1320⟩

end SecretBlock

namespace SecretDigest

/-- A new cell with `fill` (not secret: zero) in every word. -/
@[noinline]
def filled (fill : UInt64) : @* SecretDigest := ⟨fill, fill, fill, fill, fill, fill, fill, fill⟩

/-- `out :=` the left half as a number, not reduced: the key of a private node, or what BIP 32 adds to one. -/
@[noinline, secret]
def keyInPlace (n : @& SecretDigest) (out : @* SecretSc) : @* SecretSc :=
  let m := sMask 1
  ⟨sSelect m n.d3 out.a0, sSelect m n.d2 out.a1, sSelect m n.d1 out.a2, sSelect m n.d0 out.a3⟩

/-- The left half becomes `k`, the right half stays. -/
@[noinline, secret]
def setKeyInPlace (k : @& SecretSc) (n : @* SecretDigest) : @* SecretDigest :=
  ⟨k.a3, k.a2, k.a1, k.a0, n.d4, n.d5, n.d6, n.d7⟩

/-- The left half as 32 bytes, in the open: for a digest that has nothing secret in it. -/
@[noinline]
def revealLeft (n : @& SecretDigest) : ByteArray :=
  let w0 := declassify% "left half of a hash of public data, word 0" n.d0
  let w1 := declassify% "left half of a hash of public data, word 1" n.d1
  let w2 := declassify% "left half of a hash of public data, word 2" n.d2
  let w3 := declassify% "left half of a hash of public data, word 3" n.d3
  pushWord (pushWord (pushWord (pushWord (ByteArray.emptyWithCapacity 32) w0) w1) w2) w3

/-- The right half as 32 bytes, in the open: the chain code of the account, which the app is given, or of a
level below it, which the app can compute. -/
@[noinline]
def revealRight (n : @& SecretDigest) : ByteArray :=
  let w4 := declassify% "chain code of the account or below, word 0" n.d4
  let w5 := declassify% "chain code of the account or below, word 1" n.d5
  let w6 := declassify% "chain code of the account or below, word 2" n.d6
  let w7 := declassify% "chain code of the account or below, word 3" n.d7
  pushWord (pushWord (pushWord (pushWord (ByteArray.emptyWithCapacity 32) w4) w5) w6) w7

end SecretDigest

end SiloEl2.Btc
