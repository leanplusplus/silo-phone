import SecpCt.Keys
import SiloEl2.Btc.Words
import SiloEl2.Btc.Sha512
import SiloEl2.Btc.Tx

/-! # SiloEl2.Btc.Keys — from the recovery words to a signature

BIP 39 (12 or 24 English words, no passphrase), BIP 32, and BIP 86 on signet (`m/86'/1'/0'`) and mainnet
(`m/86'/0'/0'`): an input's key is `change/index` below the account with the Taproot tweak of a key that has no
scripts.

The seed, the private nodes and every private key are in secret cells from the hash that makes them to the
signature. A private BIP 32 node is a `SecretDigest`, key left and chain code right. What the app is given, the
account's public key and chain code, is public, and so is everything it can compute from them: every key below
the account is the account's key plus numbers that are not secret, so only one secret ever has to be kept.

The words and the entropy are ordinary bytes in the hands of whoever calls (`DESIGN.md`). What is copied out of
them here goes into a cell or is overwritten, except in `entropyOfWords`, whose answer is itself such bytes. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc
open SecpCt

/-! ## BIP 39 -/

/-- The first byte of the SHA-256 in `s`, which the last word of a sentence carries. -/
@[noinline, secret]
def checkByteOf (s : @& SecretSha256) : UInt64 :=
  declassify% "checksum byte of the entropy, about to be written into the words" (s.h0 >>> 24).toUInt64

/-- The first byte of SHA-256 of 16 or 32 bytes of entropy, hashed in a secret cell. Its one block is the
entropy exclusive-or'd with the padding, which `keyBlock` makes: 16 bytes read as the first half of 32, with
the padding in the second; 32 bytes leave it to the second half of the block. -/
def checkByte (entropy : @& ByteArray) : UInt64 :=
  let short := entropy.size == 16
  let b : Sha256.Block :=
    { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := if short then 0x80000000 else 0, w5 := 0, w6 := 0, w7 := 0
      w8 := if short then 0 else 0x80000000, w9 := 0, w10 := 0, w11 := 0, w12 := 0, w13 := 0, w14 := 0
      w15 := if short then 128 else 256 }
  let s := SecretSha256.ofState Secp.Sha256.H0
  checkByteOf (SecretSha256.compress (SecretSha256.keyBlock (SecretSc.load entropy) b s))

/-- The eleven bits from bit `pos` of the entropy followed by its check byte. -/
def elevenBits (entropy : @& ByteArray) (check : UInt64) (pos : Nat) : UInt64 :=
  let byte (i : Nat) : UInt64 :=
    if h : i < entropy.size then (entropy[i]'h).toUInt64 else if i == entropy.size then check else 0
  let i := pos / 8
  ((byte i <<< 16 ||| byte (i + 1) <<< 8 ||| byte (i + 2)) >>> (13 - (pos % 8).toUInt64)) &&& 0x7FF

/-- `out` with the letters at the top of `word`, up to the first space. -/
def pushLetters : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, out => out
  | n + 1, word, out =>
    let c := (word >>> 56).toUInt8
    if c == 0x20 then out else pushLetters n (word <<< 8) (out.push c)

/-- The words from number `w` on, `left` of them, one space between. -/
def pushWords (entropy : @& ByteArray) (check : UInt64) (w : Nat) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | left + 1 =>
    let out := if w == 0 then out else out.push 0x20
    let word := wordAt Words.table (8 * (elevenBits entropy check (11 * w)).toNat)
    pushWords entropy check (w + 1) (pushLetters 8 word out) left

/-- The sentence for 16 or 32 bytes, in a buffer with room for all that is ever added to it, so that growing
it leaves no copy behind; empty for any other size. -/
def sentence (entropy : @& ByteArray) : ByteArray :=
  if entropy.size == 16 || entropy.size == 32 then
    pushWords entropy (checkByte entropy) 0 (ByteArray.emptyWithCapacity 256) (entropy.size / 4 * 3)
  else ByteArray.empty

/-- 16 bytes as 12 words, or 32 as 24. -/
def wordsOfEntropy (entropy : ByteArray) : Option String :=
  let s := sentence entropy
  if s.size == 0 then none else String.fromUTF8? s

/-- The number of a word, or 2048 if it is none: every one of the 2048 is compared, whatever is found. -/
def findWord (word : UInt64) : Nat → UInt64 → UInt64
  | 0, found => found
  | n + 1, found => findWord word n (CT.select64 (CT.mask64 (CT.isZero64 (wordAt Words.table (8 * n) ^^^ word))) n.toUInt64 found)

/-- Eight bytes with `n` letters in the low ones, moved to the top and filled up with spaces. -/
def fillWord : Nat → UInt64 → UInt64
  | 0, word => word
  | n + 1, word => fillWord n (word <<< 8 ||| 0x20)

/-- The numbers of the words in `b` from byte `i` on, last first, added to `acc`. `word` holds the `n` letters
read since the last space. Words are apart by one or more spaces or line ends. `none` for a word that is not in
the list. -/
def wordNumbers (b : @& ByteArray) (i : Nat) (word : UInt64) (n : Nat) (acc : List UInt64) : Nat → Option (List UInt64)
  | 0 => if n == 0 then some acc else
      let k := findWord (fillWord (8 - n) word) 2048 2048
      if k == 2048 then none else some (k :: acc)
  | left + 1 =>
    let c := if h : i < b.size then b[i]'h else 0
    if c == 0x20 || (c ≥ 9 && c ≤ 13) then
      if n == 0 then wordNumbers b (i + 1) 0 0 acc left else
      let k := findWord (fillWord (8 - n) word) 2048 2048
      if k == 2048 then none else wordNumbers b (i + 1) 0 0 (k :: acc) left
    else if n == 8 then none
    else wordNumbers b (i + 1) (word <<< 8 ||| c.toUInt64) (n + 1) acc left

/-- `out` with the whole bytes of `bits`, whose low `n` bits are still to be written. -/
def pushBits (out : ByteArray) (bits : UInt64) (n : UInt64) : List UInt64 → ByteArray
  -- What is left over is 4 bits for 12 words and none for 24.
  | [] => if n == 0 then out else out.push (bits <<< (8 - n)).toUInt8
  | k :: rest =>
    let bits := bits <<< 11 ||| k
    let n := n + 3
    let out := out.push (bits >>> n).toUInt8
    if n ≥ 8 then pushBits (out.push (bits >>> (n - 8)).toUInt8) bits (n - 8) rest else pushBits out bits n rest

/-- The entropy that 12 or 24 words stand for, if every word is in the list and the checksum is right. -/
def entropyOfWords (words : String) : Option ByteArray :=
  let b := words.toUTF8
  if b.size > 1024 then none else
  match wordNumbers b 0 0 0 [] b.size with
  | none => none
  | some last =>
    let numbers := last.reverse
    let count := numbers.length
    if count == 12 || count == 24 then
      let all := pushBits (ByteArray.emptyWithCapacity 40) 0 0 numbers
      let size := count / 3 * 4
      let entropy := all.extract 0 size
      let given := if h : size < all.size then (all[size]'h).toUInt64 else 0
      let check := checkByte entropy
      if (if count == 12 then check &&& 0xF0 else check) == given then some entropy else none
    else none

/-! ## BIP 32, private: the three hardened levels -/

/-- `b` with its first `n` bytes overwritten by zeros. -/
def wiped : Nat → ByteArray → ByteArray
  | 0, b => b
  | n + 1, b => wiped n (b.set! n 0)

/-- The key BIP 32 makes every master node with, filled up to a block. -/
def masterPassword : ByteArray := readyPassword "Bitcoin seed".toUTF8

/-- BIP 39's salt, with an empty passphrase. -/
def salt : ByteArray := "mnemonic".toUTF8

/-- The private node of a seed, and whether it is one (its key is a number from 1 to N − 1). -/
def masterNode (seed : @& SecretDigest) : Option (@* SecretDigest) :=
  let k := hmacKey (SecretBlock.ofBytes masterPassword 0)
  let s := hmacDigest k (SecretSha512.setState seed (SecretSha512.fresh 0))
  let node := SecretSha512.digestInPlace s (SecretDigest.filled 0)
  let key := SecretDigest.keyInPlace node (SecretSc.ofSc Sc.zero)
  if SecretSc.isKey key == 1 then some node else none

/-- The hardened child `i'` of a private node: its key is the node's plus the left half of the hash, which must
be below N, and the sum must not be zero. -/
def hardenedChild (node : @& SecretDigest) (i : UInt32) : Option (@* SecretDigest) :=
  let k := hmacKey (SecretBlock.ofChainInPlace node (SecretBlock.ofBytes ByteArray.empty 0))
  let msg := SecretBlock.hardenedInPlace node (i ||| 0x80000000).toUInt64 (SecretBlock.ofBytes ByteArray.empty 0)
  let s := hmacBlock k msg (SecretSha512.fresh 0)
  let child := SecretSha512.digestInPlace s (SecretDigest.filled 0)
  let add := SecretDigest.keyInPlace child (SecretSc.ofSc Sc.zero)
  let below := SecretSc.isBelowN add
  let key := SecretSc.addInPlace (SecretDigest.keyInPlace node (SecretSc.ofSc Sc.zero)) add
  if below &&& SecretSc.isKey key == 1 then some (SecretDigest.setKeyInPlace key child) else none

/-- The private key of the account, a number from 1 to N − 1. -/
@[secret]
structure AccountSecret where
  key : @* SecretSc

/-- What the app is given: the compressed public key of the account and its chain code, 33 and 32 bytes. -/
structure Account where
  key33 : ByteArray
  chain : ByteArray

/-- The private node m/86'/`coin`'/0' of a seed. -/
def accountNode (coin : UInt32) (seed : @& SecretDigest) : Option (@* SecretDigest) :=
  match masterNode seed with
  | none => none
  | some m =>
    match hardenedChild m 86 with
    | none => none
    | some purpose =>
      match hardenedChild purpose coin with
      | none => none
      | some c => hardenedChild c 0

/-- The seed of a wallet, from its sentence as `readyPassword` left it. -/
def seedOf (password : @& ByteArray) : @* SecretDigest :=
  pbkdf2 (hmacKey (passwordKey password)) salt 2048

/-- `accountOf` for any coin type, for the published vectors, which are for coin type 0. -/
def accountOfCoin (coin : UInt32) (entropy : ByteArray) : Option ((@* AccountSecret) × Account) :=
  if entropy.size != 16 && entropy.size != 32 then none else
  let password := readyPassword (sentence entropy)
  match accountNode coin (seedOf password) with
  | none => none
  | some node =>
    let key := SecretDigest.keyInPlace node (SecretSc.ofSc Sc.zero)
    match publicPointSecret key with
    | none => none
    | some p =>
      -- The sentence has been read into cells by now, and its buffer has no other owner: overwrite it. The size
      -- is asked for so that the compiler cannot drop the overwriting.
      if (wiped password.size password).size == 0 then none else some (⟨key⟩, { key33 := p.compressed, chain := SecretDigest.revealRight node })

/-- The BIP-86 account (`m/86'/coin_type'/0'`) for `net`, from 16 or 32 bytes of entropy. -/
def accountOfNet (net : Network) (entropy : ByteArray) : Option ((@* AccountSecret) × Account) :=
  accountOfCoin net.coinTypeHardened entropy

/-- The signet account of a wallet's entropy, 16 or 32 bytes. -/
def accountOf (entropy : ByteArray) : Option ((@* AccountSecret) × Account) :=
  accountOfNet .signet entropy

-- No cell is reused here: the compiler would put the answer in the cell that still holds the secret, and refuses.
set_option compiler.reuse false in
/-- Only the public part of `accountOfNet`. The secret is looked at, not ignored: the compiler frees a part of a
pair that is never named without zeroing it, and zeroes one that was in use. -/
def publicAccountOfNet (net : Network) (entropy : ByteArray) : Option Account :=
  match accountOfNet net entropy with
  | none => none
  | some (secret, a) => if SecretSc.isKey secret.key == 1 then some a else none

/-- Only the public part of `accountOf` (signet default). -/
def publicAccountOf (entropy : ByteArray) : Option Account :=
  publicAccountOfNet .signet entropy

/-! ## Below the account: public -/

/-- The unhardened child `i` of a public node: the number added to the key, the child's point and its chain
code. The hash runs in a secret cell because there is only that one; nothing in it is secret. -/
def publicChild (p : Affine) (chain : ByteArray) (i : UInt32) : Option (Sc × Affine × ByteArray) :=
  if i ≥ 0x80000000 then none else
  let msg := p.compressed |>.push (i >>> 24).toUInt8 |>.push (i >>> 16).toUInt8 |>.push (i >>> 8).toUInt8 |>.push i.toUInt8
  let k := hmacKey (SecretBlock.ofBytes (readyPassword chain) 0)
  let d := SecretSha512.digestInPlace (hmacBytes k msg (SecretSha512.fresh 0)) (SecretDigest.filled 0)
  match scalar? (SecretDigest.revealLeft d) with
  | none => none
  | some t =>
    match pointAdd p t with
    | none => none
    | some c => some (t, c, SecretDigest.revealRight d)

/-- What stands between the account's key and an output's: the two numbers added on the way down, whether the
key that gives has an odd y (BIP 341 then means its negative), the Taproot tweak, and the output key itself. -/
structure Path where
  add1 : Sc
  add2 : Sc
  odd : UInt64
  tweak : Sc
  output : ByteArray

def pathOf (a : Account) (change : Bool) (index : UInt32) : Option Path :=
  if a.chain.size != 32 then none else
  match parseCompressed a.key33 with
  | none => none
  | some p =>
    match publicChild p a.chain (if change then 1 else 0) with
    | none => none
    | some (t1, p1, c1) =>
      match publicChild p1 c1 index with
      | none => none
      | some (t2, p2, _) =>
        match scalar? (Secp.Sha256.tagged "TapTweak" p2.xBytes) with
        | none => none
        | some t =>
          match pointAdd (if p2.isOdd then p2.neg else p2) t with
          | none => none
          | some q => some { add1 := t1, add2 := t2, odd := if p2.isOdd then 1 else 0, tweak := t, output := q.xBytes }

/-- The BIP 86 output key of `change/index`, 32 bytes. `none` if `index` is 2³¹ or more. -/
def outputKey (a : Account) (change : Bool) (index : UInt32) : Option ByteArray :=
  (pathOf a change index).map (·.output)

/-! ## Signing -/

/-- The private key of an output: the account's, plus the two numbers, negated if the point it gives has an odd
y, plus the Taproot tweak. -/
def spendKey (secret : @& AccountSecret) (path : Path) : @* SecretSc :=
  let k := SecretSc.addInPlace secret.key (SecretSc.ofSc path.add1)
  let k := SecretSc.addInPlace k (SecretSc.ofSc path.add2)
  SecretSc.addInPlace (SecretSc.negIfInPlace path.odd k) (SecretSc.ofSc path.tweak)

/-- The BIP 340 signature of a 32-byte `sighash` by the key of `change/index`, with `aux` as 32 bytes of fresh
randomness. It is handed out only if it verifies under `outputKey`, so an `Account` with another public key than
the secret's gets nothing. (Another chain code only leads to other keys of the same wallet.) -/
def signInput (secret : @& AccountSecret) (a : @& Account) (change : Bool) (index : UInt32)
    (sighash aux : @& ByteArray) : Option ByteArray :=
  if sighash.size != 32 || aux.size != 32 then none else
  match pathOf a change index with
  | none => none
  | some path =>
    let (signature, _, ok) := signCellKeyed (spendKey secret path) sighash aux
    if ok == 1 && verify signature sighash path.output then some signature else none

end SiloEl2.Btc
