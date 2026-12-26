import Secp.Sha256

/-! # The payment: what is asked, what is shown, and what is signed

An app asks for a payment by its fields (`Request`). `check` decides whether the vault will consider it, and
answers with two things made together: the `Plan`, which is the transaction, and the `Review`, which is what
the person is shown. `sighashes` and `finish` take the `Plan` and nothing else, and a `Plan` can only be made
by `check`, so nothing can be signed that did not come with its review.

There is no secret in this file. The app's word is taken for the amounts of the coins being spent, because
BIP 341 signs over them: a lie makes the signature worthless. It is not taken for which output is change: a
change output is named by its index, and its script is worked out here from the wallet's own key.

Transactions are written as lists of bytes and turned into a `ByteArray` at the end. They are small (at most 64
inputs and 5 outputs), and lists are what `Btc/TxProofs.lean` can say the most about with the least work. Sums
are bounded before they are added to, so no `UInt64` here can wrap. -/

namespace SiloEl2
namespace Btc

/-- Bitcoin network selection for BIP-86 coin type (`1'` signet vs `0'` mainnet) and address encoding. -/
inductive Network where
  | signet
  | mainnet
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Network

/-- Unhardened SLIP-44 coin type (`1` for signet/testnet, `0` for mainnet). -/
def coinType : Network → UInt32
  | .signet  => 1
  | .mainnet => 0

/-- Hardened BIP-32 child index for `m/86'/coin_type'` (`0x80000001` signet, `0x80000000` mainnet). -/
def coinTypeHardened : Network → UInt32
  | .signet  => 0x80000001
  | .mainnet => 0x80000000

/-- BIP-173 / BIP-350 human-readable part (`"tb"` signet, `"bc"` mainnet). -/
def hrp : Network → String
  | .signet  => "tb"
  | .mainnet => "bc"

/-- Base58Check version byte for P2PKH (`0x6F` signet, `0x00` mainnet). -/
def p2pkhVersion : Network → UInt8
  | .signet  => 0x6F
  | .mainnet => 0x00

/-- Base58Check version byte for P2SH (`0xC4` signet, `0x05` mainnet). -/
def p2shVersion : Network → UInt8
  | .signet  => 0xC4
  | .mainnet => 0x05

/-- Network identifier string (`"signet"` or `"mainnet"`). -/
def name : Network → String
  | .signet  => "signet"
  | .mainnet => "mainnet"

end Network

/-- A coin to spend: `txid` as displayed (32 bytes, big-endian), and which of the wallet's keys holds it. -/
structure Input where
  txid : ByteArray
  vout : UInt32
  sats : UInt64
  change : Bool
  index : UInt32

inductive Dest where
  | script (spk : ByteArray)
  | change (index : UInt32)

structure Output where
  dest : Dest
  sats : UInt64

structure Request where
  inputs : List Input
  outputs : List Output
  lockTime : UInt32

structure Payment where
  address : String
  sats : UInt64

structure Review where
  payments : List Payment
  changeSats : UInt64
  feeSats : UInt64
  totalIn : UInt64
  vsize : Nat

/-- An input as it is signed. `spk` is the script of the wallet's own key `change`/`index`. -/
structure Coin where
  txid : ByteArray
  vout : UInt32
  sats : UInt64
  change : Bool
  index : UInt32
  spk : ByteArray

/-- An output as it is signed. `own` is the index of the change key, for change; `none` for a payment. -/
structure Out where
  spk : ByteArray
  sats : UInt64
  own : Option UInt32

/-- A transaction that passed `check`. Only `check` makes one. -/
structure Plan where
  private mk ::
  inputs : List Coin
  outputs : List Out
  lockTime : UInt32

namespace Tx

/-! ## Bytes -/

def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- `n` bytes of `b` from `i` on. -/
def slice (b : ByteArray) (i : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => byteAt b i :: slice b (i + 1) n

def bytes (b : ByteArray) : List UInt8 := slice b 0 b.size

def pushAll (out : ByteArray) : List UInt8 → ByteArray
  | [] => out
  | x :: t => pushAll (out.push x) t

def ofBytes (l : List UInt8) : ByteArray := pushAll (ByteArray.emptyWithCapacity 64) l

def le4 (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

def le8 (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
   (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]

def sha (l : List UInt8) : List UInt8 := bytes (Secp.Sha256.hash (ofBytes l))

/-! ## Addresses on signet and mainnet -/

def pick (alphabet : Array Char) (n : Nat) : Char := if h : n < alphabet.size then alphabet[n] else '?'

def bech32Alphabet : Array Char := #[
  'q', 'p', 'z', 'r', 'y', '9', 'x', '8', 'g', 'f', '2', 't', 'v', 'd', 'w', '0',
  's', '3', 'j', 'n', '5', '4', 'k', 'h', 'c', 'e', '6', 'm', 'u', 'a', '7', 'l']

def base58Alphabet : Array Char := #[
  '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'J', 'K', 'L', 'M', 'N',
  'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k',
  'm', 'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z']

def pushChars (s : String) : List Char → String
  | [] => s
  | c :: t => pushChars (s.push c) t

/-- Bytes as groups of five bits, padded with zeros at the end. Only for the two lengths a witness program has
here: 20 bytes are four whole blocks of five, 32 bytes are six and two bytes over. -/
def fiveBits : List UInt8 → List Nat
  | a :: b :: c :: d :: e :: t =>
    let n := a.toNat * 4294967296 + b.toNat * 16777216 + c.toNat * 65536 + d.toNat * 256 + e.toNat
    n / 34359738368 % 32 :: n / 1073741824 % 32 :: n / 33554432 % 32 :: n / 1048576 % 32 ::
      n / 32768 % 32 :: n / 1024 % 32 :: n / 32 % 32 :: n % 32 :: fiveBits t
  | [a, b] =>
    let n := (a.toNat * 256 + b.toNat) * 16
    [n / 32768 % 32, n / 1024 % 32, n / 32 % 32, n % 32]
  | _ => []

/-- One step of BIP 173's checksum. -/
def polymodStep (c : UInt32) (v : UInt32) : UInt32 :=
  let top := c >>> 25
  let c := ((c &&& 0x1ffffff) <<< 5) ^^^ v
  let c := if top &&& 1 != 0 then c ^^^ 0x3b6a57b2 else c
  let c := if top &&& 2 != 0 then c ^^^ 0x26508e6d else c
  let c := if top &&& 4 != 0 then c ^^^ 0x1ea119fa else c
  let c := if top &&& 8 != 0 then c ^^^ 0x3d4233dd else c
  if top &&& 16 != 0 then c ^^^ 0x2a1462b3 else c

def polymod (c : UInt32) : List Nat → UInt32
  | [] => c
  | v :: t => polymod (polymodStep c v.toUInt32) t

/-- BIP 173 HRP 5-bit expansion (`"tb"` -> `[3, 3, 0, 20, 2]`, `"bc"` -> `[3, 3, 0, 2, 3]`). -/
def hrpExpand : Network → List Nat
  | .signet  => [3, 3, 0, 20, 2]
  | .mainnet => [3, 3, 0, 2, 3]

/-- HRP character prefix including separator `'1'` (`"tb1"` vs `"bc1"`). -/
def hrpPrefix : Network → List Char
  | .signet  => ['t', 'b', '1']
  | .mainnet => ['b', 'c', '1']

/-- The six groups at the end of the address on `net`: BIP 173's for version 0, BIP 350's for later ones. -/
def checksumNet (net : Network) (version : Nat) (groups : List Nat) : List Nat :=
  let c := polymod 1 (hrpExpand net ++ (version :: groups ++ [0, 0, 0, 0, 0, 0]))
  let c := c ^^^ (if version == 0 then 1 else 0x2bc830a3)
  [((c >>> 25) &&& 31).toNat, ((c >>> 20) &&& 31).toNat, ((c >>> 15) &&& 31).toNat,
   ((c >>> 10) &&& 31).toNat, ((c >>> 5) &&& 31).toNat, (c &&& 31).toNat]

def checksum (version : Nat) (groups : List Nat) : List Nat :=
  checksumNet .signet version groups

def segwitCharsNet (net : Network) (version : Nat) (program : List UInt8) : List Char :=
  let groups := fiveBits program
  hrpPrefix net ++ (version :: groups ++ checksumNet net version groups).map (pick bech32Alphabet)

def segwitChars (version : Nat) (program : List UInt8) : List Char :=
  segwitCharsNet .signet version program

/-- `digits * 256 + carry` in base 58, lowest digit first. The carry stays below 256, so what is left of it at
the end is at most two digits. -/
def mulAdd : List Nat → Nat → List Nat
  | [], carry => if carry == 0 then [] else if carry < 58 then [carry] else [carry % 58, carry / 58]
  | d :: t, carry => (d * 256 + carry) % 58 :: mulAdd t ((d * 256 + carry) / 58)

def base58Digits (digits : List Nat) : List UInt8 → List Nat
  | [] => digits
  | b :: t => base58Digits (mulAdd digits b.toNat) t

/-- Leading `'1'` characters corresponding to leading `0x00` bytes in Base58Check (such as mainnet P2PKH `0x00`). -/
def leadingOnes : List UInt8 → List Char
  | [] => []
  | b :: t => if b == 0 then '1' :: leadingOnes t else []

/-- Base 58 with a 4-byte double-SHA-256 checksum and leading `'1'`s for leading zero bytes. -/
def base58Chars (version : UInt8) (hash : List UInt8) : List Char :=
  let payload := version :: hash
  let full := payload ++ slice (Secp.Sha256.hash (ofBytes (sha payload))) 0 4
  leadingOnes full ++ ((base58Digits [] full).map (pick base58Alphabet)).reverse

/-- The address on `net` as characters, for the five standard scripts and no other. -/
def addressCharsNet (net : Network) (s : ByteArray) : Option (List Char) :=
  if s.size == 34 && byteAt s 0 == 0x51 && byteAt s 1 == 0x20 then
    some (segwitCharsNet net 1 (slice s 2 32))                            -- P2TR
  else if s.size == 34 && byteAt s 0 == 0x00 && byteAt s 1 == 0x20 then
    some (segwitCharsNet net 0 (slice s 2 32))                            -- P2WSH
  else if s.size == 22 && byteAt s 0 == 0x00 && byteAt s 1 == 0x14 then
    some (segwitCharsNet net 0 (slice s 2 20))                            -- P2WPKH
  else if s.size == 25 && byteAt s 0 == 0x76 && byteAt s 1 == 0xa9 && byteAt s 2 == 0x14
      && byteAt s 23 == 0x88 && byteAt s 24 == 0xac then
    some (base58Chars net.p2pkhVersion (slice s 3 20))                    -- P2PKH
  else if s.size == 23 && byteAt s 0 == 0xa9 && byteAt s 1 == 0x14 && byteAt s 22 == 0x87 then
    some (base58Chars net.p2shVersion (slice s 2 20))                     -- P2SH
  else none

def addressChars (s : ByteArray) : Option (List Char) :=
  addressCharsNet .signet s

end Tx

/-- The address of a script on `net`, or `none` if it has no standard one. -/
def addressOfNet (net : Network) (spk : ByteArray) : Option String :=
  match Tx.addressCharsNet net spk with
  | some cs => some (Tx.pushChars "" cs)
  | none => none

/-- The signet address of a script, or `none` if it has no standard one. -/
def addressOf (spk : ByteArray) : Option String :=
  addressOfNet .signet spk

namespace Tx

/-! ## Writing the transaction

Every count and every script length here is below 253, so each is one byte. -/

/-- Replaceable (BIP 125), and the lock time counts. -/
def sequence : List UInt8 := [0xfd, 0xff, 0xff, 0xff]

def version2 : List UInt8 := [2, 0, 0, 0]

def outpointBytes (c : Coin) : List UInt8 := (bytes c.txid).reverse ++ le4 c.vout

def scriptBytes (spk : ByteArray) : List UInt8 := spk.size.toUInt8 :: bytes spk

def serializeInputs : List Coin → List UInt8
  | [] => []
  | c :: t => outpointBytes c ++ (0 :: sequence ++ serializeInputs t)

/-- The outputs, as they are in the transaction and as they are signed over: this is the only function that
writes them. -/
def serializeOutputs : List Out → List UInt8
  | [] => []
  | o :: t => le8 o.sats ++ (scriptBytes o.spk ++ serializeOutputs t)

/-- Inputs and outputs, each after its count. -/
def bodyBytes (p : Plan) : List UInt8 :=
  p.inputs.length.toUInt8 :: serializeInputs p.inputs ++
    (p.outputs.length.toUInt8 :: serializeOutputs p.outputs)

/-- The transaction without its signatures: what the txid is the hash of. -/
def strippedBytes (p : Plan) : List UInt8 := version2 ++ (bodyBytes p ++ le4 p.lockTime)

/-- One signature of 64 bytes for each input. -/
def witnessBytes : List ByteArray → List UInt8
  | [] => []
  | s :: t => 1 :: 64 :: bytes s ++ witnessBytes t

def rawBytes (p : Plan) (signatures : List ByteArray) : List UInt8 :=
  version2 ++ (0 :: 1 :: bodyBytes p ++ (witnessBytes signatures ++ le4 p.lockTime))

/-- Witness bytes count a quarter: two for the marker, and 66 for each input's signature. -/
def vsizeOf (p : Plan) : Nat :=
  let stripped := (strippedBytes p).length
  (4 * stripped + 2 + 66 * p.inputs.length + 3) / 4

/-! ## What is signed (BIP 341, key path, SIGHASH_DEFAULT, no annex) -/

def outpoints : List Coin → List UInt8
  | [] => []
  | c :: t => outpointBytes c ++ outpoints t

def amounts : List Coin → List UInt8
  | [] => []
  | c :: t => le8 c.sats ++ amounts t

def scripts : List Coin → List UInt8
  | [] => []
  | c :: t => scriptBytes c.spk ++ scripts t

def sequences : List Coin → List UInt8
  | [] => []
  | _ :: t => sequence ++ sequences t

/-- What the digests of all inputs begin with: the epoch and the hash type, both 0, the transaction's fields and
the hashes of its lists, then the spend type, 0. -/
def sharedMessage (p : Plan) : List UInt8 :=
  0 :: 0 :: version2 ++ (le4 p.lockTime ++ (sha (outpoints p.inputs) ++ (sha (amounts p.inputs) ++
    (sha (scripts p.inputs) ++ (sha (sequences p.inputs) ++ (sha (serializeOutputs p.outputs) ++ [0]))))))

def digests (shared : List UInt8) (i : UInt32) : List Coin → List ByteArray
  | [] => []
  | _ :: t => Secp.Sha256.tagged "TapSighash" (ofBytes (shared ++ le4 i)) :: digests shared (i + 1) t

/-! ## The checks -/

def refuseIf (b : Bool) (why : String) : Except String Unit := if b then .error why else .ok ()

/-- 21 million coins. -/
def maxSats : UInt64 := 2100000000000000

/-- `total` plus the amounts. Both sides of each addition are at most `maxSats` by the time it is made. -/
def sumFrom (total : UInt64) : List UInt64 → Except String UInt64
  | [] => .ok total
  | x :: t =>
    if x == 0 then .error "an amount is zero"
    else if x > maxSats then .error "an amount is above 21 million coins"
    else if total + x > maxSats then .error "the amounts add up to more than 21 million coins"
    else sumFrom (total + x) t

def samePoint (a b : Input) : Bool := a.vout == b.vout && bytes a.txid == bytes b.txid

def isIn (a : Input) : List Input → Bool
  | [] => false
  | b :: t => samePoint a b || isIn a t

def hasRepeat : List Input → Bool
  | [] => false
  | a :: t => isIn a t || hasRepeat t

def allTxids32 : List Input → Bool
  | [] => true
  | i :: t => i.txid.size == 32 && allTxids32 t

def inputSats : List Input → List UInt64
  | [] => []
  | i :: t => i.sats :: inputSats t

def outputSats : List Output → List UInt64
  | [] => []
  | o :: t => o.sats :: outputSats t

/-- The Taproot script of one of the wallet's own keys. -/
def ownScript (keyAt : Bool → UInt32 → Option ByteArray) (change : Bool) (index : UInt32) :
    Except String ByteArray := do
  refuseIf (index >= 0x80000000) "a key index is out of range"
  match keyAt change index with
  | none => .error "the wallet has no such key"
  | some key =>
    refuseIf (key.size != 32) "the wallet has no such key"
    return ofBytes (0x51 :: 0x20 :: bytes key)

def planInputs (keyAt : Bool → UInt32 → Option ByteArray) : List Input → Except String (List Coin)
  | [] => .ok []
  | i :: t => do
    let spk ← ownScript keyAt i.change i.index
    let rest ← planInputs keyAt t
    return ⟨i.txid, i.vout, i.sats, i.change, i.index, spk⟩ :: rest

def planOutput (keyAt : Bool → UInt32 → Option ByteArray) (o : Output) : Except String Out :=
  match o.dest with
  | .script spk => .ok ⟨spk, o.sats, none⟩
  | .change index => do
    let spk ← ownScript keyAt true index
    return ⟨spk, o.sats, some index⟩

def planOutputs (keyAt : Bool → UInt32 → Option ByteArray) : List Output → Except String (List Out)
  | [] => .ok []
  | o :: t => do
    let out ← planOutput keyAt o
    let rest ← planOutputs keyAt t
    return out :: rest

/-- What to show on `net`: every output of the plan that is not change, in order, with the address of the
script that is signed. An output that has no standard address on `net` stops everything. -/
def paymentsOfNet (net : Network) : List Out → Except String (List Payment)
  | [] => .ok []
  | o :: t =>
    match o.own with
    | some _ => paymentsOfNet net t
    | none =>
      match addressOfNet net o.spk with
      | none => .error "an output has no standard address"
      | some address => do
        let rest ← paymentsOfNet net t
        return ⟨address, o.sats⟩ :: rest

def paymentsOf : List Out → Except String (List Payment) :=
  paymentsOfNet .signet

/-- The amounts of the change outputs. -/
def changeOf : List Out → List UInt64
  | [] => []
  | o :: t =>
    match o.own with
    | some _ => o.sats :: changeOf t
    | none => changeOf t

def first : List UInt64 → UInt64
  | [] => 0
  | x :: _ => x

end Tx

open Tx in
/-- The one way to a `Plan` on `net`. `keyAt` gives the wallet's x-only output keys. Cheap refusals come first. -/
def checkNet (net : Network) (keyAt : Bool → UInt32 → Option ByteArray) (r : Request) :
    Except String (Plan × Review) := do
  refuseIf (r.inputs.length == 0) "there is nothing to spend"
  refuseIf (r.outputs.length == 0) "there is no output"
  refuseIf (r.inputs.length > 64) "more than 64 inputs"
  refuseIf (r.outputs.length > 5) "more than 4 payments and one change output"
  refuseIf (!allTxids32 r.inputs) "a transaction id is not 32 bytes"
  refuseIf (hasRepeat r.inputs) "the same coin is spent twice"
  let totalIn ← sumFrom 0 (inputSats r.inputs)
  let totalOut ← sumFrom 0 (outputSats r.outputs)
  refuseIf (totalOut > totalIn) "the outputs are more than the inputs"
  let outputs ← planOutputs keyAt r.outputs
  let payments ← paymentsOfNet net outputs
  refuseIf (payments.length > 4) "more than 4 payments"
  let change := changeOf outputs
  refuseIf (change.length > 1) "more than one change output"
  let inputs ← planInputs keyAt r.inputs
  let plan : Plan := ⟨inputs, outputs, r.lockTime⟩
  let vsize := vsizeOf plan
  let fee := totalIn - totalOut
  refuseIf (fee.toNat > 1000 * vsize) "the fee is above 1000 sat/vB"
  return (plan, ⟨payments, first change, fee, totalIn, vsize⟩)

/-- The one way to a `Plan` on signet (default network). -/
def check (keyAt : Bool → UInt32 → Option ByteArray) (r : Request) : Except String (Plan × Review) :=
  checkNet .signet keyAt r

/-- One 32-byte SIGHASH_DEFAULT digest for each input. -/
def sighashes (p : Plan) : List ByteArray := Tx.digests (Tx.sharedMessage p) 0 p.inputs

namespace Tx

def allSigs64 : List ByteArray → Bool
  | [] => true
  | s :: t => s.size == 64 && allSigs64 t

end Tx

/-- The signed transaction, and its id as displayed. One 64-byte signature for each input, in order. -/
def finish (p : Plan) (signatures : List ByteArray) : Option (ByteArray × ByteArray) :=
  if signatures.length == p.inputs.length && Tx.allSigs64 signatures then
    some (Tx.ofBytes (Tx.rawBytes p signatures),
      Tx.ofBytes (Tx.sha (Tx.sha (Tx.strippedBytes p))).reverse)
  else none

end Btc
end SiloEl2
