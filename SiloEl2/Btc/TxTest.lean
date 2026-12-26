import SiloEl2.Hal
import SiloEl2.Console
import SiloEl2.Btc.Tx

/-! # SiloEl2.Btc.TxTest: addresses, digests, serialization and refusals

- BIP 341's own wallet vector cannot be a `Plan` (its sequences differ and it spends other kinds of script), but
  four of the five list hashes in its digests can be compared, and are.
- `cases` comes from a separate implementation in Python, written from the BIP texts. That one reproduces BIP
  341's SIGHASH_DEFAULT digest and signed transaction.
- The addresses are those of BIP 173 and BIP 350, a P2SH one of BIP 49 and a P2PKH one.
- Every refusal of `check` is asked for by its own message, and the largest accepted value next to it is tried. -/

namespace SiloEl2
namespace Btc
namespace TxTest

open Tx

def nibble (c : UInt8) : UInt8 := if c <= 57 then c - 48 else c - 87

def hexFrom (s : ByteArray) (i : Nat) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | n + 1 => hexFrom s (i + 2) (out.push ((nibble (byteAt s i) <<< 4) ||| nibble (byteAt s (i + 1)))) n

def hex (s : String) : ByteArray :=
  let b := s.toUTF8
  hexFrom b 0 (ByteArray.emptyWithCapacity 32) (b.size / 2)

def same (a : ByteArray) (h : String) : Bool := bytes a == bytes (hex h)

/-- Stands for the wallet: 32 bytes that differ for every key. -/
def keyAt (change : Bool) (index : UInt32) : Option ByteArray :=
  some (ofBytes (sha ((if change then 1 else 0) :: le4 index)))

structure Case where
  inputs : List Input
  outputs : List Output
  lockTime : UInt32
  payments : List (String × UInt64)
  changeSats : UInt64
  fee : UInt64
  vsize : Nat
  digests : List String
  txid : String
  rawHash : String

def cases (_ : Unit) : List Case := [
  -- one input, one payment
  { inputs := [⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 0, 100000, false, 0⟩]
    outputs := [⟨.script (hex "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"), 99000⟩]
    lockTime := 0
    payments := [("tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c", 99000)]
    changeSats := 0, fee := 1000, vsize := 111
    digests := ["8a7a677eb5d245b84f1ad1d3f85a8065ecc45ee5da762395cd8af5246cc72ddc"]
    txid := "10031c2a3ed647aabf3d6aed542df3def2c845678676f3b6c8025a584a8dfb65"
    rawHash := "b7421e5f8acf8a7f3dc521701159ab2c07674f3767e3ae71b7f724f983abd048" },
  -- one input, a payment and change
  { inputs := [⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 0, 100000, false, 0⟩]
    outputs := [⟨.script (hex "0014751e76e8199196d454941c45d1b3a323f1433bd6"), 60000⟩, ⟨.change 5, 39000⟩]
    lockTime := 840000
    payments := [("tb1qw508d6qejxtdg4y5r3zarvary0c5xw7kxpjzsx", 60000)]
    changeSats := 39000, fee := 1000, vsize := 142
    digests := ["0070b0e3afc549d280250a3248030ff83feb8adb00523ee1e2ae10e43a12866b"]
    txid := "80d58187ca29844e0c865b31fc687dc3f314b394310c1e880b7b95a4838a38f9"
    rawHash := "e358d231ad9f0eff21ad907f85e5b356a7e75c69108187dad0c96a554bc335d7" },
  -- three inputs, one payment
  { inputs := [⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 7, 100000, false, 0⟩, ⟨hex "b7599e24d1d3c2f6ab7cd4d6df2468a2c843c8865f3af7cf680195607abb6dbf", 4294967294, 2099999999000000, true, 2147483647⟩, ⟨hex "f667be85bd09e8f7390aef4cde857787049c07ae50dde2359383297191c16304", 256, 546, false, 300⟩]
    outputs := [⟨.script (hex "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"), 2099999999100000⟩]
    lockTime := 0
    payments := [("tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy", 2099999999100000)]
    changeSats := 0, fee := 546, vsize := 226
    digests := ["7d788134a94b0ed25f9922106cecc33a90e259c688b8cc936b87112c737bf8c5", "27e57e05ffe767439a674683be1129c70fc8c82fe778b1c04a21c21a01dc5f0b", "6735f447e30fdaeebf1c528d99075d80a9004be3ecb2178635beba4c6b142261"]
    txid := "a6688adfa8d1c81b31d7c2f0970432babba6cb474bb587449b849314787877cf"
    rawHash := "694aa547a85563c46efa92699ea9173d3a3650b3d61aa1169155890be98786dd" },
  -- three inputs, change first, then a payment
  { inputs := [⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 7, 100000, false, 0⟩, ⟨hex "b7599e24d1d3c2f6ab7cd4d6df2468a2c843c8865f3af7cf680195607abb6dbf", 4294967294, 2099999999000000, true, 2147483647⟩, ⟨hex "f667be85bd09e8f7390aef4cde857787049c07ae50dde2359383297191c16304", 256, 546, false, 300⟩]
    outputs := [⟨.change 70000, 2099999999000001⟩, ⟨.script (hex "76a914243f1394f44554f4ce3fd68649c19adc483ce92488ac"), 99999⟩]
    lockTime := 4294967295
    payments := [("mipcBbFg9gMiCh81Kj8tqqdgoZub1ZJRfn", 99999)]
    changeSats := 2099999999000001, fee := 546, vsize := 260
    digests := ["458b4bd02edd0c08459253a6e780e0a83e59dd0c3e07125b70157bf180d9a867", "aee64efad2fb8ed66423d8bcc9bc7b3bf27a1e33900ca1c298ef2adeac0b7992", "d74007a8b2ea798e1461bb224c88abe47b24778357d55759adf2b786a1156495"]
    txid := "69061442f92a4a249ff53e393adf96b0da94c243e4871785480456ce627476ba"
    rawHash := "f405fa9afbd3dad53e206ebe0ecf134c7c37ae866888dc0a02ccfad877da5046" },
  -- three inputs, four payments of the other kinds, and change
  { inputs := [⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 7, 100000, false, 0⟩, ⟨hex "b7599e24d1d3c2f6ab7cd4d6df2468a2c843c8865f3af7cf680195607abb6dbf", 4294967294, 2099999999000000, true, 2147483647⟩, ⟨hex "f667be85bd09e8f7390aef4cde857787049c07ae50dde2359383297191c16304", 256, 546, false, 300⟩]
    outputs := [⟨.script (hex "76a914243f1394f44554f4ce3fd68649c19adc483ce92488ac"), 600⟩, ⟨.script (hex "a914336caa13e08b96080a32b5d818d59b4ab3b3674287"), 700⟩, ⟨.change 2147483647, 2099999999000000⟩, ⟨.script (hex "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"), 800⟩, ⟨.script (hex "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"), 90000⟩]
    lockTime := 1
    payments := [("mipcBbFg9gMiCh81Kj8tqqdgoZub1ZJRfn", 600), ("2Mww8dCYPUpKHofjgcXcBCEGmniw9CoaiD2", 700), ("tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy", 800), ("tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c", 90000)]
    changeSats := 2099999999000000, fee := 8446, vsize := 378
    digests := ["ee141b6a4d4cdf0adb346ca6bd65dee2d4f989e0cb728076b5c7490b17043d15", "ec66a19b6cbd7a6c0400861b4eb69175af50d8bad37e353ad4517938fe3f012e", "4e26b69c267484823d35153e3ebf47fcbc8153ef319d369412212ee55188558d"]
    txid := "eecef288ea6829af7a19e8a19fc4024e41efde9fe6bc87b78aa87c337ca0f0f5"
    rawHash := "15f1df5b269f5228503cca921e79871122167da081017afeab0cf723a06683d5" }]

/-- Mainnet transactions paying `bc1p`, `bc1q`, `1...` (P2PKH `0x00`), and `3...` (P2SH `0x05`) with change. -/
def mainnetCases (_ : Unit) : List Case := [
  -- one input -> bc1p5d7rjq7... (P2TR) + bc1qw508d6q... (P2WPKH) + change
  { inputs := [⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 0, 200000, false, 0⟩]
    outputs := [
      ⟨.script (hex "5120a37c3903c8d0db6512e2b40b0dffa05e5a3ab73603ce8c9c4b7771e5412328f9"), 100000⟩,
      ⟨.script (hex "0014751e76e8199196d454941c45d1b3a323f1433bd6"), 60000⟩,
      ⟨.change 5, 39000⟩]
    lockTime := 840000
    payments := [
      ("bc1p5d7rjq7g6rdk2yhzks9smlaqtedr4dekq08ge8ztwac72sfr9rusxg3297", 100000),
      ("bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4", 60000)]
    changeSats := 39000, fee := 1000, vsize := 185
    digests := ["efd3338d2c14a59e2c1c4f3e1874be7294f382235bea16e0433211c77ad0f7f7"]
    txid := "92150ff727e2f84675ee181900b4bc86c05914941c20c2a7455561f4754bec34"
    rawHash := "10cc2a11c3fdf50f8b75124609197ad13c765eaca779dea0c1d897903e0835e8" },
  -- two inputs -> mainnet P2PKH (0x00), P2SH (0x05), BIP-86 P2TR (bc1p), P2WSH (bc1q) + change
  { inputs := [
      ⟨hex "3644e00fd3196b1ad88f89473972558af0928fc5e2179c856081ea8a732ec9b6", 0, 150000, false, 0⟩,
      ⟨hex "b7599e24d1d3c2f6ab7cd4d6df2468a2c843c8865f3af7cf680195607abb6dbf", 1, 150000, true, 3⟩]
    outputs := [
      ⟨.script (hex "76a91462e907b15cbf27d5425399ebf6f0fb50ebb88f1888ac"), 50000⟩,
      ⟨.script (hex "a914336caa13e08b96080a32b5d818d59b4ab3b3674287"), 50000⟩,
      ⟨.script (hex "5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c"), 50000⟩,
      ⟨.script (hex "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"), 50000⟩,
      ⟨.change 7, 98500⟩]
    lockTime := 0
    payments := [
      ("1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa", 50000),
      ("36NvZTcMsMowbt78wPzJaHHWaNiyR73Y4g", 50000),
      ("bc1p5cyxnuxmeuwuvkwfem96lqzszd02n6xdcjrs20cac6yqjjwudpxqkedrcr", 50000),
      ("bc1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3qccfmv3", 50000)]
    changeSats := 98500, fee := 1500, vsize := 321
    digests := [
      "5bae6e040d8e569bc4b72c1f338c2ebb7cd818200176667cafe3556fd1fba82a",
      "94a6a837ba1c02b33220a3622291c7f7557d4aa3ea7cad3546363ec346643591"]
    txid := "051e19bb9c1b742f19d9178cd9c701e111837731b6b90b1536706aae7e2ea4f3"
    rawHash := "1cb9ae45fc2e2c0bbbf5b9ec1b823df3c34d43a577492ab77decad2b0703b672" }]

def allSame : List ByteArray → List String → Bool
  | [], [] => true
  | a :: s, h :: t => same a h && allSame s t
  | _, _ => false

def paymentsAre : List Payment → List (String × UInt64) → Bool
  | [], [] => true
  | p :: s, e :: t => p.address == e.1 && p.sats == e.2 && paymentsAre s t
  | _, _ => false

def fill (b : UInt8) : Nat → List UInt8
  | 0 => []
  | n + 1 => b :: fill b n

/-- Signatures of one repeated byte: 11.., 22.., 33.. -/
def signatures (b : UInt8) : Nat → List ByteArray
  | 0 => []
  | n + 1 => ofBytes (fill b 64) :: signatures (b + 0x11) n

def caseOkNet (net : Network) (c : Case) : Bool :=
  match checkNet net keyAt ⟨c.inputs, c.outputs, c.lockTime⟩ with
  | .error _ => false
  | .ok (plan, review) =>
    paymentsAre review.payments c.payments && review.changeSats == c.changeSats && review.feeSats == c.fee &&
    review.vsize == c.vsize && allSame (sighashes plan) c.digests &&
    match finish plan (signatures 0x11 c.inputs.length) with
    | none => false
    | some (raw, txid) => same (Secp.Sha256.hash raw) c.rawHash && same txid c.txid

def caseOk (c : Case) : Bool := caseOkNet .signet c

def casesOkNet (net : Network) : List Case → Bool
  | [] => true
  | c :: t => caseOkNet net c && casesOkNet net t

def casesOk : List Case → Bool := casesOkNet .signet

/-- The coins BIP 341's wallet vector spends, and what it pays. -/
def bip341Coins (_ : Unit) : List Coin := [
  ⟨hex "9c4e333b5f116359b5f5578fe4a74c6f58b3bab9d28149a583da86f6bf0ce27d", 1, 420000000, false, 0,
   hex "512053a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dda343"⟩,
  ⟨hex "99ddaf6d9b75447d5127e17312f6def68acba2d4f464d0e2ac93137bb5cab7d7", 0, 462000000, false, 0,
   hex "5120147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3"⟩,
  ⟨hex "4218a419542757d960174457dc82e06b3613ac8ed2c528926833433883f5e1f8", 0, 294000000, false, 0,
   hex "76a914751e76e8199196d454941c45d1b3a323f1433bd688ac"⟩,
  ⟨hex "3b8504d63a84a0fd1043e7ec832adaeeb7382a6d3ca762b10cb363aa809168f0", 1, 504000000, false, 0,
   hex "5120e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5450e"⟩,
  ⟨hex "6cbae03912ee525a3cfd5b5ea264921d46b7bbaf02020feed2ccd8f6bd0252aa", 0, 630000000, false, 0,
   hex "512091b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc21783605"⟩,
  ⟨hex "50d0ac326d44a3a29358214139fecb8a7129aa2f2dbeb28e96aa6fc6bd496195", 0, 378000000, false, 0,
   hex "00147dd65592d0ab2fe0d0257d571abf032cd9db93dc"⟩,
  ⟨hex "944c5f5d1dbb1b5348f8223bbab763ed0cdae4a3a270cb329cc0883b77b964e6", 1, 672000000, false, 0,
   hex "512075169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907b831"⟩,
  ⟨hex "bfead4dfeaf74ea732a677b64b697bbb9656e24a92a3e61976e69d6c8e6baae9", 0, 546000000, false, 0,
   hex "5120712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5"⟩,
  ⟨hex "f12ab8a18a051d836804111c0b726796a9b566c425d14c4690c03d266aeb78a7", 1, 588000000, false, 0,
   hex "512077e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220"⟩]

def bip341Outs (_ : Unit) : List Out := [
  ⟨hex "76a91406afd46bcdfd22ef94ac122aa11f241244a37ecc88ac", 1000000000, none⟩,
  ⟨hex "ac9a87f5594be208f8532db38cff670c450ed2fea8fcdefcc9a663f78bab962b", 3410000000, none⟩]

def bip341Ok (_ : Unit) : Bool :=
  let coins := bip341Coins ()
  same (ofBytes (sha (outpoints coins))) "e3b33bb4ef3a52ad1fffb555c0d82828eb22737036eaeb02a235d82b909c4c3f" &&
  same (ofBytes (sha (amounts coins))) "58a6964a4f5f8f0b642ded0a8a553be7622a719da71d1f5befcefcdee8e0fde6" &&
  same (ofBytes (sha (scripts coins))) "23ad0f61ad2bca5ba6a7693f50fce988e17c3780bf2b1e720cfbb38fbdd52e21" &&
  same (ofBytes (sha (serializeOutputs (bip341Outs ())))) "a2e6dab7c1f0dcd297c8d61647fd17d821541ea69c3cc37dcbad7f90d4eb4bc5"

def addressIsNet (net : Network) (spk address : String) : Bool :=
  match addressOfNet net (hex spk) with
  | some a => a == address
  | none => false

def addressIs (spk address : String) : Bool := addressIsNet .signet spk address

def addressesOk (_ : Unit) : Bool :=
  addressIs "0014751e76e8199196d454941c45d1b3a323f1433bd6" "tb1qw508d6qejxtdg4y5r3zarvary0c5xw7kxpjzsx" &&
  addressIs "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"
    "tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7" &&
  addressIs "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"
    "tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy" &&
  addressIs "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"
    "tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c" &&
  addressIs "a914336caa13e08b96080a32b5d818d59b4ab3b3674287" "2Mww8dCYPUpKHofjgcXcBCEGmniw9CoaiD2" &&
  addressIs "76a914243f1394f44554f4ce3fd68649c19adc483ce92488ac" "mipcBbFg9gMiCh81Kj8tqqdgoZub1ZJRfn" &&
  -- Mainnet Bech32 (`bc1q`), Bech32m (`bc1p`), P2PKH (`0x00`, including 20 leading zero hash bytes), and P2SH (`0x05`)
  addressIsNet .mainnet "5120a37c3903c8d0db6512e2b40b0dffa05e5a3ab73603ce8c9c4b7771e5412328f9"
    "bc1p5d7rjq7g6rdk2yhzks9smlaqtedr4dekq08ge8ztwac72sfr9rusxg3297" &&
  addressIsNet .mainnet "5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c"
    "bc1p5cyxnuxmeuwuvkwfem96lqzszd02n6xdcjrs20cac6yqjjwudpxqkedrcr" &&
  addressIsNet .mainnet "512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
    "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0" &&
  addressIsNet .mainnet "0014751e76e8199196d454941c45d1b3a323f1433bd6"
    "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4" &&
  addressIsNet .mainnet "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"
    "bc1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3qccfmv3" &&
  addressIsNet .mainnet "76a91462e907b15cbf27d5425399ebf6f0fb50ebb88f1888ac"
    "1A1zP1eP5QGefi2DMPTfTL5SLmv7DivfNa" &&
  addressIsNet .mainnet "76a914000000000000000000000000000000000000000088ac"
    "1111111111111111111114oLvT2" &&
  addressIsNet .mainnet "a914336caa13e08b96080a32b5d818d59b4ab3b3674287"
    "36NvZTcMsMowbt78wPzJaHHWaNiyR73Y4g" &&
  (addressOfNet .mainnet (hex "6a0401020304")).isNone

/-! ## Refusals -/

def txidOf (n : UInt8) : ByteArray := ofBytes (fill n 32)

def coin (n : UInt8) (sats : UInt64) : Input := ⟨txidOf n, 0, sats, false, 0⟩

def pay (sats : UInt64) : Output :=
  ⟨.script (hex "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"), sats⟩

def payTo (spk : String) : Output := ⟨.script (hex spk), 1000⟩

def coins (sats : UInt64) : Nat → List Input
  | 0 => []
  | n + 1 => coin n.toUInt8 sats :: coins sats n

def accepts (inputs : List Input) (outputs : List Output) : Bool :=
  match check keyAt ⟨inputs, outputs, 0⟩ with
  | .ok _ => true
  | .error _ => false

def refuses (inputs : List Input) (outputs : List Output) (why : String) : Bool :=
  match check keyAt ⟨inputs, outputs, 0⟩ with
  | .ok _ => false
  | .error e => e == why

def unknown (spk : String) : Bool := refuses [coin 1 2000] [payTo spk] "an output has no standard address"

def finishOk (_ : Unit) : Bool :=
  match check keyAt ⟨coins 2000 2, [pay 3000], 0⟩ with
  | .error _ => false
  | .ok (plan, _) =>
    (finish plan (signatures 1 2)).isSome && (finish plan (signatures 1 1)).isNone &&
    (finish plan (signatures 1 3)).isNone && (finish plan [ofBytes (fill 1 64), ofBytes (fill 1 65)]).isNone

/-- Each with its number, so that a failure can be named. -/
def refusals (_ : Unit) : List (UInt64 × Bool) := [
  (1, refuses [] [pay 1000] "there is nothing to spend"),
  (2, refuses [coin 1 2000] [] "there is no output"),
  -- 64 inputs are accepted, 65 are not
  (3, accepts (coins 2000 64) [pay 127000]),
  (4, refuses (coins 2000 65) [pay 127000] "more than 64 inputs"),
  -- 4 payments and change are accepted; 5 payments, or 6 outputs, are not
  (5, accepts [coin 1 9000] [pay 1000, pay 1000, ⟨.change 1, 1000⟩, pay 1000, pay 1000]),
  (6, refuses [coin 1 9000] [pay 1000, pay 1000, pay 1000, pay 1000, pay 1000] "more than 4 payments"),
  (7, refuses [coin 1 9000] [pay 1000, pay 1000, pay 1000, pay 1000, pay 1000, ⟨.change 1, 1000⟩]
        "more than 4 payments and one change output"),
  (8, refuses [coin 1 9000] [⟨.change 1, 1000⟩, pay 1000, ⟨.change 2, 1000⟩] "more than one change output"),
  -- the same coin twice, first and last, even if the rest is said to differ
  (9, refuses [coin 1 2000, coin 2 2000, ⟨txidOf 1, 0, 3000, true, 9⟩] [pay 1000] "the same coin is spent twice"),
  (10, accepts [coin 1 2000, ⟨txidOf 1, 1, 2000, false, 0⟩] [pay 3000]),
  (11, refuses [⟨ofBytes (fill 1 31), 0, 2000, false, 0⟩] [pay 1000] "a transaction id is not 32 bytes"),
  -- amounts
  (12, refuses [coin 1 2000, coin 2 0] [pay 1000] "an amount is zero"),
  (13, refuses [coin 1 2000] [pay 1000, pay 0] "an amount is zero"),
  (14, accepts [coin 1 2100000000000000] [pay 2099999999999000]),
  (15, refuses [coin 1 2100000000000001] [pay 1000] "an amount is above 21 million coins"),
  (16, refuses [coin 1 2000] [pay 2100000000000001] "an amount is above 21 million coins"),
  (17, refuses [coin 1 2099999999999999, coin 2 2] [pay 1000]
        "the amounts add up to more than 21 million coins"),
  (18, refuses [coin 1 2000] [pay 2099999999999999, pay 2] "the amounts add up to more than 21 million coins"),
  -- sums that come back to a small number modulo 2^64
  (19, refuses [coin 1 0x8000000000000000, coin 2 0x80000000000007d0] [pay 1000]
        "an amount is above 21 million coins"),
  (20, refuses [coin 1 2000] [pay 0xffffffffffffffff, pay 1001] "an amount is above 21 million coins"),
  (21, refuses [coin 1 2000] [pay 1001, pay 0xffffffffffffffff] "an amount is above 21 million coins"),
  -- outputs above inputs; a fee of nothing is accepted
  (22, refuses [coin 1 2000] [pay 1000, pay 1001] "the outputs are more than the inputs"),
  (23, accepts [coin 1 2000] [pay 2000]),
  -- the fee: this transaction is 111 vB
  (24, accepts [coin 1 112000] [pay 1000]),
  (25, refuses [coin 1 112001] [pay 1000] "the fee is above 1000 sat/vB"),
  -- key indexes
  (26, accepts [⟨txidOf 1, 0, 2000, false, 0x7fffffff⟩] [⟨.change 0x7fffffff, 1000⟩]),
  (27, refuses [⟨txidOf 1, 0, 2000, false, 0x80000000⟩] [pay 1000] "a key index is out of range"),
  (28, refuses [coin 1 2000] [⟨.change 0x80000000, 1000⟩] "a key index is out of range"),
  (29, refuses [coin 1 2000] [⟨.change 0xffffffff, 1000⟩] "a key index is out of range"),
  -- scripts with no standard address: nothing, OP_RETURN, a bare key, wrong lengths, a wrong last byte, version 2
  (30, unknown ""),
  (31, unknown "6a0401020304"),
  (32, unknown "2102c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5ac"),
  (33, unknown "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e864"),
  (34, unknown "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e8643300"),
  (35, unknown "76a914243f1394f44554f4ce3fd68649c19adc483ce92488ad"),
  (36, unknown "a914336caa13e08b96080a32b5d818d59b4ab3b3674288"),
  (37, unknown "5220000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433"),
  (38, unknown "5114751e76e8199196d454941c45d1b3a323f1433bd6"),
  -- a wallet that has no such key, or answers with something that is not one
  (39, match check (fun _ _ => none) ⟨[coin 1 2000], [pay 1000], 0⟩ with
       | .error e => e == "the wallet has no such key" | .ok _ => false),
  (40, match check (fun _ _ => some (ofBytes (fill 1 33))) ⟨[coin 1 2000], [pay 1000], 0⟩ with
       | .error e => e == "the wallet has no such key" | .ok _ => false),
  -- one signature of 64 bytes for each input, no fewer and no more
  (41, finishOk ()),
  -- a repeat that does not involve the first coin
  (42, refuses [coin 1 2000, coin 2 2000, coin 2 2000] [pay 1000] "the same coin is spent twice")]

/-- 0 if all hold, else the number of the first that does not. -/
def firstFailure : List (UInt64 × Bool) → UInt64
  | [] => 0
  | (n, ok) :: t => if ok then firstFailure t else n

/-- What failed: 0 nothing, 101 addresses, 102 BIP 341's hashes, 103 signet cases, 104 mainnet cases, else a refusal. -/
def failure (_ : Unit) : UInt64 :=
  if !addressesOk () then 101 else if !bip341Ok () then 102 else if !casesOk (cases ()) then 103
  else if !casesOkNet .mainnet (mainnetCases ()) then 104
  else firstFailure (refusals ())

end TxTest

def txOk (scratchBase : UInt64) : BaseIO Bool := do
  let failed := TxTest.failure ()
  if failed == 0 then
    Console.println scratchBase
      "QEMU BtcTx       : PASS (BIP 341 hashes, 7 signet+mainnet txs, 14 addresses, 42 checks of refusals)"
  else
    Console.puts scratchBase "QEMU BtcTx       : FAIL at "
    Console.putDec scratchBase failed
    Console.println scratchBase ""
  return failed == 0

end Btc
end SiloEl2
