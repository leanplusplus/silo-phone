import SecpCt.Sha256Words
import SecpCt.SecretOps

/-! # SHA-256 on a secret cell (`SecpCt.SecretShaSteps`)

A signature's secret number is a hash of the key. So the hash has to run without the key leaving cells the
compiler zeroes, and without a step that depends on what is hashed. SHA-256 is additions, rotations by fixed
amounts and bitwise operations on 32-bit words, so the second is its nature; this file is for the first.

A `SecretSha256` is one cell of thirty-two words: the chaining value (`h0`…`h7`), the eight working words of
the rounds (`v0`…`v7`) and sixteen words of schedule (`w0`…`w15`). Each step rewrites some of them in place.
One block is `start`, then `rounds0`, `schedule`, `rounds1`, `schedule`, `rounds2`, `schedule`, `rounds3`,
then `finish`: `SecretSha256.compress` in `SecpCt/SecretSha.lean`, a different file so that the C compiler
cannot fold a step into its caller (the binary audit judges each function as compiled).

The steps are separate functions for the audit too. One function for all sixty-four rounds has twenty-four
words to keep and some would go to the stack; in a step, eight are in registers and the rest stay in the cell.

`SecpCt/SecretShaProofs.lean`: a block compressed this way is `Secp.Sha256.compress`. -/

namespace SecpCt

/-- The chaining value, the working words and the schedule of one SHA-256 computation. -/
@[secret]
structure SecretSha256 where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  v0 : UInt32
  v1 : UInt32
  v2 : UInt32
  v3 : UInt32
  v4 : UInt32
  v5 : UInt32
  v6 : UInt32
  v7 : UInt32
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

namespace SecretSha256

/-- The working words start as the chaining value. -/
@[noinline, secret]
def start (s : @* SecretSha256) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 0 to 15 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds0 (s : @* SecretSha256) : @* SecretSha256 :=
  let r := Sha256.rounds0 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 16 to 31 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds1 (s : @* SecretSha256) : @* SecretSha256 :=
  let r := Sha256.rounds1 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 32 to 47 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds2 (s : @* SecretSha256) : @* SecretSha256 :=
  let r := Sha256.rounds2 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Rounds 48 to 63 on the working words, with the schedule words in the cell. -/
@[noinline, secret]
def rounds3 (s : @* SecretSha256) : @* SecretSha256 :=
  let r := Sha256.rounds3 s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- The schedule's next sixteen words, over the last sixteen. -/
@[noinline, secret]
def schedule (s : @* SecretSha256) : @* SecretSha256 :=
  let r := Sha256.schedule s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7 s.w8 s.w9 s.w10 s.w11 s.w12 s.w13 s.w14 s.w15
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The chaining value takes the working words in: the end of a block. -/
@[noinline, secret]
def finish (s : @* SecretSha256) : @* SecretSha256 :=
  ⟨s.h0 + s.v0, s.h1 + s.v1, s.h2 + s.v2, s.h3 + s.v3, s.h4 + s.v4, s.h5 + s.v5, s.h6 + s.v6, s.h7 + s.v7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- A cell whose chaining value is `st`, a value that is not secret: where a hash that will take a secret in
starts, after the blocks that have none. -/
@[noinline]
def ofState (st : Secp.Sha256.State) : @* SecretSha256 :=
  ⟨st.h0, st.h1, st.h2, st.h3, st.h4, st.h5, st.h6, st.h7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The schedule takes a block that is not secret. -/
@[noinline, secret]
def setBlock (b : @& Sha256.Block) (s : @* SecretSha256) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7, b.w8, b.w9, b.w10, b.w11, b.w12, b.w13, b.w14, b.w15⟩

/-- The schedule takes the block a signature's secret number is hashed from: the key's 32 bytes, as eight
words, each exclusive-or'd with a word of `b`, then `b`'s other eight words as they are. `b` is not secret:
its first half is the hash of the fresh randomness, its second the public key's x. -/
@[noinline, secret]
def keyBlock (d : @& SecretSc) (b : @& Sha256.Block) (s : @* SecretSha256) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7, s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, (d.a3 >>> 32).toUInt32 ^^^ b.w0, d.a3.toUInt32 ^^^ b.w1, (d.a2 >>> 32).toUInt32 ^^^ b.w2, d.a2.toUInt32 ^^^ b.w3, (d.a1 >>> 32).toUInt32 ^^^ b.w4, d.a1.toUInt32 ^^^ b.w5, (d.a0 >>> 32).toUInt32 ^^^ b.w6, d.a0.toUInt32 ^^^ b.w7, b.w8, b.w9, b.w10, b.w11, b.w12, b.w13, b.w14, b.w15⟩

/-- `out :=` the chaining value, read as a number of 32 bytes most significant first, modulo N: the digest as
a scalar. `out`'s own words are read and discarded by a mask of all ones (see `SecretSc.reduceWideInPlace`). -/
@[noinline, secret]
def digestInPlace (s : @& SecretSha256) (out : @* SecretSc) : @* SecretSc :=
  let r := Sc.reduceOnce (s.h6.toUInt64 <<< 32 ||| s.h7.toUInt64) (s.h4.toUInt64 <<< 32 ||| s.h5.toUInt64)
    (s.h2.toUInt64 <<< 32 ||| s.h3.toUInt64) (s.h0.toUInt64 <<< 32 ||| s.h1.toUInt64) 0
  let m := sMask 1
  ⟨sSelect m r.a0 out.a0, sSelect m r.a1 out.a1, sSelect m r.a2 out.a2, sSelect m r.a3 out.a3⟩

end SecretSha256

end SecpCt
