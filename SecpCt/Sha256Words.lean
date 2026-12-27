import Secp.Sha256

/-! # SHA-256's compression, sixteen rounds at a time on words (`SecpCt.Sha256Words`)

`Secp.Sha256.compress` is the standard's own shape: a schedule of sixty-four words in a vector, then sixty-four
rounds over it. Here is the same arithmetic cut the way a function that keeps everything in registers needs it:
the schedule sixteen words at a time, each sixteen made from the sixteen before (`schedule`), and the rounds in
four groups with their constants written out (`rounds0` to `rounds3`). No vector, no loop, no byte.

`SecpCt/SecretShaSteps.lean` runs these on a secret cell. `SecpCt/SecretShaProofs.lean` proves that put
together they are `Secp.Sha256.compress`. -/

namespace SecpCt.Sha256
open Secp.Sha256 (rotr)

/-- One round: the eight working words after it, for the round's constant `k` and schedule word `w`. -/
@[inline] def round (a b c d e f g h k w : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
  let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
  let t1 := h + S1 + ch + k + w
  let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t2 := S0 + maj
  (t1 + t2, a, b, c, d + t1, e, f, g)

/-- Rounds 0 to 15, on the sixteen schedule words for them. -/
@[inline] def rounds0 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x428a2f98 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x71374491 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xb5c0fbcf w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xe9b5dba5 w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x3956c25b w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x59f111f1 w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x923f82a4 w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xab1c5ed5 w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd807aa98 w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x12835b01 w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x243185be w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x550c7dc3 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x72be5d74 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x80deb1fe w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x9bdc06a7 w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc19bf174 w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 16 to 31, on the sixteen schedule words for them. -/
@[inline] def rounds1 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xe49b69c1 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xefbe4786 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x0fc19dc6 w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x240ca1cc w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x2de92c6f w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4a7484aa w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x5cb0a9dc w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x76f988da w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x983e5152 w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa831c66d w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xb00327c8 w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xbf597fc7 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc6e00bf3 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd5a79147 w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x06ca6351 w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x14292967 w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 32 to 47, on the sixteen schedule words for them. -/
@[inline] def rounds2 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x27b70a85 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x2e1b2138 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4d2c6dfc w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x53380d13 w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x650a7354 w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x766a0abb w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x81c2c92e w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x92722c85 w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa2bfe8a1 w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa81a664b w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc24b8b70 w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc76c51a3 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd192e819 w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xd6990624 w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xf40e3585 w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x106aa070 w15
  (a, b, c, d, e, f, g, h)

/-- Rounds 48 to 63, on the sixteen schedule words for them. -/
@[inline] def rounds3 (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x19a4c116 w0
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x1e376c08 w1
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x2748774c w2
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x34b0bcb5 w3
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x391c0cb3 w4
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x4ed8aa4a w5
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x5b9cca4f w6
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x682e6ff3 w7
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x748f82ee w8
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x78a5636f w9
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x84c87814 w10
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x8cc70208 w11
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0x90befffa w12
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xa4506ceb w13
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xbef9a3f7 w14
  let (a, b, c, d, e, f, g, h) := round a b c d e f g h 0xc67178f2 w15
  (a, b, c, d, e, f, g, h)

/-- The next sixteen words of the schedule from the last sixteen: word `t` is word `t − 16`, plus two mixed
words (`t − 15`, `t − 2`) and word `t − 7`, some of which are among the new ones already made. -/
@[inline] def schedule (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 ×
    UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let w0 := w0 + (rotr w1 7 ^^^ rotr w1 18 ^^^ (w1 >>> 3)) + w9 + (rotr w14 17 ^^^ rotr w14 19 ^^^ (w14 >>> 10))
  let w1 := w1 + (rotr w2 7 ^^^ rotr w2 18 ^^^ (w2 >>> 3)) + w10 + (rotr w15 17 ^^^ rotr w15 19 ^^^ (w15 >>> 10))
  let w2 := w2 + (rotr w3 7 ^^^ rotr w3 18 ^^^ (w3 >>> 3)) + w11 + (rotr w0 17 ^^^ rotr w0 19 ^^^ (w0 >>> 10))
  let w3 := w3 + (rotr w4 7 ^^^ rotr w4 18 ^^^ (w4 >>> 3)) + w12 + (rotr w1 17 ^^^ rotr w1 19 ^^^ (w1 >>> 10))
  let w4 := w4 + (rotr w5 7 ^^^ rotr w5 18 ^^^ (w5 >>> 3)) + w13 + (rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10))
  let w5 := w5 + (rotr w6 7 ^^^ rotr w6 18 ^^^ (w6 >>> 3)) + w14 + (rotr w3 17 ^^^ rotr w3 19 ^^^ (w3 >>> 10))
  let w6 := w6 + (rotr w7 7 ^^^ rotr w7 18 ^^^ (w7 >>> 3)) + w15 + (rotr w4 17 ^^^ rotr w4 19 ^^^ (w4 >>> 10))
  let w7 := w7 + (rotr w8 7 ^^^ rotr w8 18 ^^^ (w8 >>> 3)) + w0 + (rotr w5 17 ^^^ rotr w5 19 ^^^ (w5 >>> 10))
  let w8 := w8 + (rotr w9 7 ^^^ rotr w9 18 ^^^ (w9 >>> 3)) + w1 + (rotr w6 17 ^^^ rotr w6 19 ^^^ (w6 >>> 10))
  let w9 := w9 + (rotr w10 7 ^^^ rotr w10 18 ^^^ (w10 >>> 3)) + w2 + (rotr w7 17 ^^^ rotr w7 19 ^^^ (w7 >>> 10))
  let w10 := w10 + (rotr w11 7 ^^^ rotr w11 18 ^^^ (w11 >>> 3)) + w3 + (rotr w8 17 ^^^ rotr w8 19 ^^^ (w8 >>> 10))
  let w11 := w11 + (rotr w12 7 ^^^ rotr w12 18 ^^^ (w12 >>> 3)) + w4 + (rotr w9 17 ^^^ rotr w9 19 ^^^ (w9 >>> 10))
  let w12 := w12 + (rotr w13 7 ^^^ rotr w13 18 ^^^ (w13 >>> 3)) + w5 + (rotr w10 17 ^^^ rotr w10 19 ^^^ (w10 >>> 10))
  let w13 := w13 + (rotr w14 7 ^^^ rotr w14 18 ^^^ (w14 >>> 3)) + w6 + (rotr w11 17 ^^^ rotr w11 19 ^^^ (w11 >>> 10))
  let w14 := w14 + (rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)) + w7 + (rotr w12 17 ^^^ rotr w12 19 ^^^ (w12 >>> 10))
  let w15 := w15 + (rotr w0 7 ^^^ rotr w0 18 ^^^ (w0 >>> 3)) + w8 + (rotr w13 17 ^^^ rotr w13 19 ^^^ (w13 >>> 10))
  (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15)

/-! ## A block's words, and what padding appends

Neither is secret work: a block read here is one whose bytes are not secret, and the padding depends on a
length. -/

/-- Word `t` of the sixteen in the block at `off`: four bytes, most significant first, as
`Secp.Sha256.compress` reads it. -/
@[inline] def wordAt (blk : ByteArray) (off t : Nat) (h : off + 64 ≤ blk.size) (ht : t < 16) : UInt32 :=
  (blk[off + 4 * t]'(by omega)).toUInt32 <<< 24 ||| (blk[off + 4 * t + 1]'(by omega)).toUInt32 <<< 16 |||
  (blk[off + 4 * t + 2]'(by omega)).toUInt32 <<< 8 ||| (blk[off + 4 * t + 3]'(by omega)).toUInt32

/-- The sixteen words of a block that is not secret. -/
structure Block where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

/-- The words of the 64 bytes at `off` (all zero if there are not 64). -/
def blockAt (p : ByteArray) (off : Nat) : Block :=
  if h : off + 64 ≤ p.size then
    ⟨wordAt p off 0 h (by decide), wordAt p off 1 h (by decide), wordAt p off 2 h (by decide), wordAt p off 3 h (by decide),
     wordAt p off 4 h (by decide), wordAt p off 5 h (by decide), wordAt p off 6 h (by decide), wordAt p off 7 h (by decide),
     wordAt p off 8 h (by decide), wordAt p off 9 h (by decide), wordAt p off 10 h (by decide), wordAt p off 11 h (by decide),
     wordAt p off 12 h (by decide), wordAt p off 13 h (by decide), wordAt p off 14 h (by decide), wordAt p off 15 h (by decide)⟩
  else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `b` with `n` zero bytes appended. -/
def pushZeros : Nat → ByteArray → ByteArray
  | 0, b => b
  | n + 1, b => pushZeros n (b.push 0)

/-- What SHA-256 appends to a message of `len` bytes: the byte 0x80, zeros up to eight bytes short of a
whole block, and the length in bits as eight bytes. `Secp.Sha256.pad m` is `m ++ padTail m.size`
(`pad_eq`, in `SecpCt/Sha256Proofs.lean`). -/
def padTail (len : Nat) : ByteArray :=
  let bits := len * 8
  (pushZeros ((119 - len % 64) % 64) (ByteArray.empty.push 0x80))
    |>.push (UInt8.ofNat (bits / 2 ^ 56)) |>.push (UInt8.ofNat (bits / 2 ^ 48))
    |>.push (UInt8.ofNat (bits / 2 ^ 40)) |>.push (UInt8.ofNat (bits / 2 ^ 32))
    |>.push (UInt8.ofNat (bits / 2 ^ 24)) |>.push (UInt8.ofNat (bits / 2 ^ 16))
    |>.push (UInt8.ofNat (bits / 2 ^ 8)) |>.push (UInt8.ofNat bits)

end SecpCt.Sha256
