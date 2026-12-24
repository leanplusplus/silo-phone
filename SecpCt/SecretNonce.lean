import SecpCt.SecretSha

/-! # The number a signature is made with, hashed on a secret cell (`SecpCt.SecretNonce`)

`SecretSc.nonce` is BIP 340's line `rand = hash_BIP0340/nonce(t ‖ bytes(P) ‖ m)` with the key never out of
secret words: the block that holds it is put together in a `SecretSha256` cell, compressed there, and the
blocks after it (the message, the padding) are taken into the same cell.

Nothing in this file is marked `@[secret]`, and nothing here reads a secret word: these functions hand a cell
from one step to the next. The steps are in `SecpCt/SecretShaSteps.lean` and `SecpCt/SecretSha.lean`, and
those are what the binary audit judges.

`SecpCt/NonceProofs.lean`: the scalar this leaves is `Sc.ofBytes` of the reference's tagged hash. -/

namespace SecpCt

namespace SecretSha256

/-- The chaining value after `n` more blocks, the 64 bytes at `off` in `p` and those after them. `p` is not
secret; the chaining value may be. This function moves the cell from step to step and reads none of it. -/
def absorb (p : @& ByteArray) (off n : Nat) (s : @* SecretSha256) : @* SecretSha256 :=
  match n with
  | 0 => s
  | n + 1 => absorb p (off + 64) n (compress (setBlock (Sha256.blockAt p off) s))

end SecretSha256

/-- The chaining value after a tag's block (the tag's hash, twice), which has no secret in it. It is a function
of its own because the phone's compiler does not let `SecretSc.taggedNonce`, which returns a secret cell, use
one value twice. -/
@[noinline]
def tagState (tag : String) : Secp.Sha256.State :=
  let tagHash := Secp.Sha256.hash tag.toUTF8
  Secp.Sha256.compress Secp.Sha256.H0 (tagHash ++ tagHash) 0

/-- Tagged nonce derivation on a secret SHA-256 cell: `Sha256.tagged tag (xor32 d.bytes auxHash ‖ second32 ‖ message)`
as a scalar. `auxHash` and `second32` are 32 bytes each (e.g. `px` for BIP 340 or `digest` for ECDSA).

The first block of that hash is the tag's hash twice and has no secret in it, so it is compressed in the
open. The second holds the key: it is put together and compressed in the cell. The rest is `message` and
the padding, which are not secret, taken into a chaining value that is. -/
def SecretSc.taggedNonce (tag : String) (d : @& SecretSc) (auxHash second32 message : @& ByteArray) : @* SecretSc :=
  let s := SecretSha256.ofState (tagState tag)
  let s := SecretSha256.compress (SecretSha256.keyBlock d (Sha256.blockAt (auxHash ++ second32) 0) s)
  let rest := message ++ Sha256.padTail (128 + message.size)
  let s := SecretSha256.absorb rest 0 (rest.size / 64) s
  SecretSha256.digestInPlace s (SecretSc.ofSc Sc.zero)

/-- The number a BIP 340 signature is made with, before its sign is settled: the tagged hash
`BIP0340/nonce` of (the key's bytes exclusive-or `auxHash`) ‖ `px` ‖ `message`, as a scalar. -/
def SecretSc.nonce (d : @& SecretSc) (auxHash px message : @& ByteArray) : @* SecretSc :=
  SecretSc.taggedNonce "BIP0340/nonce" d auxHash px message

/-- The secret nonce an ECDSA signature is made with: the tagged hash `winnow/ecdsa/nonce` of
(the key's bytes exclusive-or `auxHash`) ‖ `digest`, as a scalar. -/
def SecretSc.ecdsaNonce (d : @& SecretSc) (auxHash digest : @& ByteArray) : @* SecretSc :=
  SecretSc.taggedNonce "winnow/ecdsa/nonce" d auxHash digest ByteArray.empty

end SecpCt
