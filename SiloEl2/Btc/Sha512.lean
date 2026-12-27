import SiloEl2.Btc.Sha512Block

/-! # SiloEl2.Btc.Sha512 — SHA-512, HMAC-SHA512 and PBKDF2 on secret cells

Nothing here is marked `@[secret]`, and nothing here reads a secret word: these functions hand cells from one
step to the next. The steps are in `Sha512Steps.lean` and `Sha512Block.lean`, and those are what the binary
audit judges. The only things branched on are lengths and a public count. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc
open SecretSha512

/-- `b` with `n` zero bytes appended. -/
def pushZeros : Nat → ByteArray → ByteArray
  | 0, b => b
  | n + 1, b => pushZeros n (b.push 0)

/-- `msg` with SHA-512's padding, for a message that `before` bytes were hashed ahead of. The length is written
in three bytes, enough for the two megabytes that nothing here comes near. -/
def padded (before : Nat) (msg : ByteArray) : ByteArray :=
  let bits := (before + msg.size) * 8
  let used := (msg.size + 17) % 128
  (pushZeros (13 + (128 - used) % 128) (msg.push 0x80))
    |>.push (UInt8.ofNat (bits / 65536)) |>.push (UInt8.ofNat (bits / 256)) |>.push (UInt8.ofNat bits)

/-- The chaining value after `n` more blocks, the 128 bytes at `off` in `p` and those after them. -/
def absorb (p : @& ByteArray) (off n : Nat) (s : @* SecretSha512) : @* SecretSha512 :=
  match n with
  | 0 => s
  | n + 1 => absorb p (off + 128) n (compress (setBlock (SecretBlock.ofBytes p off) 0 s))

/-- An HMAC key, as the two chaining values its two blocks leave. -/
@[secret]
structure HmacKey where
  inner : @* SecretDigest
  outer : @* SecretDigest

/-- The chaining value after the key's block under one of the two pads. -/
def keyState (key : @& SecretBlock) (pad : UInt64) : @* SecretDigest :=
  digestInPlace (compress (setBlock key pad (fresh 0))) (SecretDigest.filled 0)

def hmacKey (key : @& SecretBlock) : @* HmacKey :=
  ⟨keyState key 0x3636363636363636, keyState key 0x5C5C5C5C5C5C5C5C⟩

/-- HMAC of bytes that are not secret. The result is `s`'s chaining value, here and in the next two. -/
def hmacBytes (k : @& HmacKey) (msg : ByteArray) (s : @* SecretSha512) : @* SecretSha512 :=
  let p := padded 128 msg
  compress (feedDigest k.outer (absorb p 0 (p.size / 128) (setState k.inner s)))

/-- HMAC of a message of one block, its padding included. -/
def hmacBlock (k : @& HmacKey) (msg : @& SecretBlock) (s : @* SecretSha512) : @* SecretSha512 :=
  compress (feedDigest k.outer (compress (setBlock msg 0 (setState k.inner s))))

/-- HMAC of the 64 bytes that are `s`'s chaining value. -/
def hmacDigest (k : @& HmacKey) (s : @* SecretSha512) : @* SecretSha512 :=
  compress (feedDigest k.outer (compress (feedDigest k.inner s)))

/-- PBKDF2's loop: `n` more rounds from the one in `s`, each added into `sum`. -/
def stretch (k : @& HmacKey) (n : Nat) (s : @* SecretSha512) (sum : @* SecretDigest) : @* SecretDigest :=
  match n with
  | 0 => sum
  | n + 1 =>
    let s := hmacDigest k s
    let sum := xorDigestInPlace s sum
    stretch k n s sum

/-- PBKDF2-HMAC-SHA512 for 64 bytes. The password is in the key, the salt is not secret. -/
def pbkdf2 (k : @& HmacKey) (salt : ByteArray) (rounds : Nat) : @* SecretDigest :=
  let s := hmacBytes k (salt.push 0 |>.push 0 |>.push 0 |>.push 1) (fresh 0)
  let sum := digestInPlace s (SecretDigest.filled 0)
  stretch k (rounds - 1) s sum

/-- A password of `b.size` bytes made ready for `passwordKey`, in the same buffer: filled up with zeros to a
block, or with SHA-512's padding when it is longer than one. -/
def readyPassword (b : ByteArray) : ByteArray :=
  if b.size ≤ 128 then pushZeros (128 - b.size) b else padded 0 b

/-- The HMAC key for a password that `readyPassword` made ready: the bytes themselves if they are one block,
their hash if they are more (padding never leaves a longer password in one block). -/
def passwordKey (b : @& ByteArray) : @* SecretBlock :=
  if b.size ≤ 128 then SecretBlock.ofBytes b 0
  else SecretBlock.ofDigestInPlace
    (digestInPlace (absorb b 0 (b.size / 128) (fresh 0)) (SecretDigest.filled 0)) (SecretBlock.ofBytes ByteArray.empty 0)

end SiloEl2.Btc
