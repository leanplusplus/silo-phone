import Secp.Sha256
import SecpCt.Point
import SecpCt.SecretLadder
import SecpCt.SecretNonce

/-! # Signing (BIP 340), without the key showing in how it is done

The steps are BIP 340's default signing, in the order it gives them. What is secret here is the key, the
number the signature is made with, and everything computed from either until the signature itself; all of it
stays in `SecpCt`'s words, and the two places BIP 340 says "negate if odd" are done by a mask.

Whether the 32 bytes given are a key at all, and whether the number for the signature came out zero (which
does not happen), are the only questions answered by branching, and only after all the work is done.

The hashing is winnow's SHA-256, which works in 32-bit words with no step that depends on what is hashed. The
one hash that takes the key in, the one that makes the number the signature is made with, runs on a secret
cell (`SecpCt/SecretNonce.lean`).

This file signs and gives the public key; it does not verify. `signVerified` (`SecpCt/Keys.lean`) checks the
signature afterwards with code that has nothing to hide, as BIP 340 recommends. -/

namespace SecpCt

open Secp (Sha256.tagged)

def xor32 (a b : ByteArray) : ByteArray :=
  if h : a.size = 32 ∧ b.size = 32 then
    ⟨Array.ofFn fun (i : Fin 32) => a[i.val]'(by omega) ^^^ b[i.val]'(by omega)⟩
  else ByteArray.empty

/-! ## The work, with nothing decided by a secret

Each of these does all of its arithmetic whatever it is given and reports whether the result means anything
as a bit (1 or 0), which the caller looks at afterwards. They are what is run with the key marked as unknown
to check compiled code under Valgrind. The inputs must already have the right sizes. -/

/-- The public key's two coordinates for a 32-byte secret key, and whether the bytes are a key. The key is in
secret words from the moment it is read out of `secret` until its cell is zeroed and freed: whether it is a
key, its reduction modulo N, the 256 steps, the division by z. What comes back is public: the two coordinates
and the one bit. -/
def publicRaw (secret : ByteArray) : ByteArray × ByteArray × UInt64 :=
  let raw := SecretSc.load secret
  let ok := SecretSc.isKey raw
  let k := SecretSc.reduceInPlace raw
  let (x, y, _) := SecretSc.mulAffine k Point.generator
  (x.bytes, y.bytes, ok)

/-- The BIP 340 signature of `message` with 32 bytes `aux` under the key in the cell `raw`, four words as
they were read (they are reduced modulo N in a cell of their own); the x of the public key, which signing
computes on the way; and whether the signature is one: the words were a key and the number the signature is
made with was not zero.

The key and the number the signature is made with are in secret words throughout: the key as it is lent,
that number from the hash that makes it (`SecretSc.nonce`), each through its 256 steps on the curve and its
change of sign, and the two together in `k + e·d`. Each cell made here is zeroed when it is freed. What is let
out: the two points' coordinates (a public key and the signature's R), the signature's `s`, and two bits,
whether the words were a key and whether the number came out zero. -/
def signCellKeyed (raw : @& SecretSc) (message aux : ByteArray) : ByteArray × ByteArray × UInt64 :=
  let ok := SecretSc.isKey raw
  let d0 := SecretSc.reduceInPlace (SecretSc.chooseInPlace 1 raw (SecretSc.ofSc Sc.zero))
  let (px, py, _) := SecretSc.mulAffine d0 Point.generator
  let d := SecretSc.negIfInPlace py.isOdd d0
  let pxBytes := px.bytes
  let k0 := SecretSc.nonce d (Sha256.tagged "BIP0340/aux" aux) pxBytes message
  let zero := SecretSc.isZero k0
  let (rx, ry, _) := SecretSc.mulAffine k0 Point.generator
  let k := SecretSc.negIfInPlace ry.isOdd k0
  let rxBytes := rx.bytes
  let e := SecretSc.ofSc (Sc.ofBytes (Sha256.tagged "BIP0340/challenge" (rxBytes ++ pxBytes ++ message)))
  let wide := SecretWide.mulInPlace e (SecretWide.setLowInPlace d (SecretWide.filled 0))
  let s := SecretSc.addInPlace k (SecretSc.reduceWideInPlace wide (SecretSc.ofSc Sc.zero))
  (rxBytes ++ (SecretSc.reveal s).bytes, pxBytes, ok &&& (zero ^^^ 1))

/-- The BIP 340 signature of `message` under a 32-byte `secret` with 32 bytes `aux`; the x of the public key;
and whether the signature is one. The bytes are read into a secret cell and signed with there
(`signCellKeyed`). -/
def signRawKeyed (secret message aux : ByteArray) : ByteArray × ByteArray × UInt64 :=
  signCellKeyed (SecretSc.load secret) message aux

/-- The BIP 340 signature of `message` under a 32-byte `secret` with 32 bytes `aux`, and whether it is one:
the bytes were a key and the number the signature is made with was not zero. -/
def signRaw (secret message aux : ByteArray) : ByteArray × UInt64 :=
  let (signature, _, ok) := signRawKeyed secret message aux
  (signature, ok)

/-- `a + b` modulo N for two 32-byte numbers, and whether the sum is a key (not zero). -/
def addRaw (a b : ByteArray) : ByteArray × UInt64 :=
  let sum := Sc.add (Sc.ofBytes a) (Sc.ofBytes b)
  (sum.bytes, sum.isZero ^^^ 1)

/-! ## The same, as the rest of the signer uses them -/

/-- The public key for a secret key: its x, 32 bytes, and whether its y is odd (1 or 0). `none` if the bytes
are not a key. -/
def publicKey (secret : ByteArray) : Option (ByteArray × UInt64) :=
  if secret.size != 32 then none else
  let (x, y, ok) := publicRaw secret
  if h : ok == 1 ∧ 31 < y.size then some (x, (y[31]'h.2).toUInt64 &&& 1) else none

/-- The BIP 340 signature of `message` under `secret`, 64 bytes, with `aux` as the 32 bytes of fresh
randomness. `none` if `secret` is not a key or `aux` is not 32 bytes. -/
def sign (secret message aux : ByteArray) : Option ByteArray :=
  if secret.size != 32 || aux.size != 32 then none else
  let (signature, ok) := signRaw secret message aux
  if ok == 1 then some signature else none

/-- `a + b` modulo N for two secret keys as bytes: what deriving one key from another needs. `none` if the
sum is not a key. -/
def addKeys (a b : ByteArray) : Option ByteArray :=
  if a.size != 32 || b.size != 32 then none else
  let (sum, ok) := addRaw a b
  if ok == 1 then some sum else none

end SecpCt
