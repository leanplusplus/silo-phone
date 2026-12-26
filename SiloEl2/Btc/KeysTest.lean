import SiloEl2.Btc.Keys
import SiloEl2.KeyBackend

/-! # SiloEl2.Btc.KeysTest — `Keys.lean` against published and independently computed values

Published: SHA-512 (FIPS 180-4), HMAC-SHA512 (RFC 4231), BIP 32's test vectors 2 and 3, BIP 86's wallet. The rest
(the seeds without a passphrase, the signet keys, the signatures) was computed with Python's `hashlib` and a
textbook secp256k1 that shares nothing with this code and reproduces the published values too. -/

set_option compiler.extract_closed false

namespace SiloEl2.Btc
open SecpCt

namespace KeysTest

private def nib (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87

private def hexGo (b : @& ByteArray) (i : Nat) (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | n + 1 => hexGo b (i + 2) (out.push ((nib (b.get! i) <<< 4) ||| nib (b.get! (i + 1)))) n

def hex (s : String) : ByteArray := let b := s.toUTF8; hexGo b 0 ByteArray.empty (b.size / 2)

def same (a b : ByteArray) : Bool := a.data == b.data

/-- FIPS 180-4 examples: the message, its SHA-512. -/
def shaVectors : List (ByteArray × String) := [
  ("".toUTF8,
   "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"),
  ("abc".toUTF8,
   "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"),
  ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8,
   "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909")]

/-- RFC 4231, cases 1 to 4, 6 and 7: key, message, HMAC-SHA512. -/
def hmacVectors : List (String × String × String) := [
  ("0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
   "4869205468657265",
   "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854"),
  ("4a656665",
   "7768617420646f2079612077616e7420666f72206e6f7468696e673f",
   "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea2505549758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737"),
  ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
   "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd",
   "fa73b0089d56a284efb0f0756c890be9b1b5dbdd8ee81a3655f83e33b2279d39bf3e848279a722c806b485a47e67c807b946a337bee8942674278859e13292fb"),
  ("0102030405060708090a0b0c0d0e0f10111213141516171819",
   "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd",
   "b0ba465637458c6990e5a8c5f61d4af7e576d97ff94b872de76f8050361ee3dba91ca5c11aa25eb4d679275cc5788063a5f19741120c4f2de2adebeb10a298dd"),
  ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
   "54657374205573696e67204c6172676572205468616e20426c6f636b2d53697a65204b6579202d2048617368204b6579204669727374",
   "80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f3526b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598"),
  ("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
   "5468697320697320612074657374207573696e672061206c6172676572207468616e20626c6f636b2d73697a65206b657920616e642061206c6172676572207468616e20626c6f636b2d73697a6520646174612e20546865206b6579206e6565647320746f20626520686173686564206265666f7265206265696e6720757365642062792074686520484d414320616c676f726974686d2e",
   "e37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58")]

/-- Entropy, its words, and the seed with an empty passphrase. The third and the fourth sentence are the two
sides of a block: 187 bytes, hashed before it is a key, and 96. -/
def seedVectors : List (String × String × String) := [
  ("00000000000000000000000000000000",
   "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about",
   "5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc19a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4"),
  ("000102030405060708090a0b0c0d0e0f",
   "abandon amount liar amount expire adjust cage candy arch gather drum buyer",
   "3779b041fab425e9c0fd55846b2a03e9a388fb12784067bd8ebdb464c2574a05bcc7a8eb54d7b2a2c8420ff60f630722ea5132d28605dbc996c8ca7d7a8311c0"),
  ("0000000000000000000000000000000000000000000000000000000000000000",
   "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art",
   "408b285c123836004f4b8842c89324c1f01382450c0d439af345ba7fc49acf705489c6fc77dbd4e3dc1dd8cc6bc9f043db8ada1e243c4a0eafb290d399480840"),
  ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
   "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo vote",
   "e28a37058c7f5112ec9e16a3437cf363a2572d70b6ceb3b6965447623d620f14d06bb321a26b33ec15fcd84a3b5ddfd5520e230c924c87aaa0d559749e044fef"),
  ("a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf",
   "pass artist pottery enable foil fatigue pencil crystal produce grace hill garage arch sun solution note repeat saddle common install rookie gain wife theme",
   "fac3bf28c2c3cd99f4c6409f1539fd4398aaa9fc5495a271e8d5c9a4292fba583dbf70810a94df0a5c48135d2f215bc437daa9a8881770faa7472d25c25fcad5")]

/-- Coin type, entropy, public key and chain code of m/86'/coin'/0', and the output keys at 0/0, 0/1, 1/0 and
1/2147483647. The first row is the wallet BIP 86 publishes, with its account and first three keys. -/
def accountVectors : List (UInt32 × String × String × String × List String) := [
  (0,
   "00000000000000000000000000000000",
   "03418278a2885c8bb98148158d1474634097a179c642f23cf1cc04da629ac6f0fb",
   "c61a8f27e98182314d2444da3e600eb5836ec8ad183c86c311f95df8082b18aa",
   ["a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c", "a82f29944d65b86ae6b5e5cc75e294ead6c59391a1edc5e016e3498c67fc7bbb", "882d74e5d0572d5a816cef0041a96b6c1de832f6f9676d9605c44d5e9a97d3dc", "16da076fa517b254d0f98a662f7c81da0419f93d013f4ae0771a509dd134e0f6"]),
  (0,
   "a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf",
   "03cc2a01e794021a7a97660d94493d3208fb25fd63d9254435aa8de107a8a7015c",
   "4c749a5a9308b2a3dfffdd38f033b239e9e2e80092a081fb615f4d85b85c5dfe",
   ["6e6b8d0f0db7e3e89c062b86bbae230346608b6ea8468d7849e6a9a474af11d6", "af8b18308dfc051e30fd5f0514a952112ada9391c5d79fe65df6e83fa71065ef", "dfe9a012ed0b01900fcf26108fa0d30a625c5173a9ede0c286aee34081c88152", "92239dfe39113d2cd335bee79dde0377986a0d188a2b2d5b48a5e5e428dd4449"]),
  (1,
   "00000000000000000000000000000000",
   "02cfbd7100311e0e85844c3738728314394eb8302a6b5070d692e41b14ba818090",
   "01835c0b51218376c61455428a9f47bfcce1f6ce8397ead7b00387e9d9ea5683",
   ["3b82b2b2a9185315da6f80da5f06d0440d8a5e1457fa93387c2d919c86ec8786", "2befa14431d4cb71889ea1df7a7eaa2f1d8b9107e60b01564e15dabe5c0dfd32", "d73acf6667b7850e6e00e21bb4525a2c5e2d88956a3d2c35b0bc06f4b0df01bc", "d60ef586d8171237b983206b952be44176c96b75c5ad867a982fcb419865076f"]),
  (1,
   "a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf",
   "02ebd22581a2824899b3e6b176c587203340ec952cafaa6825cb64d5f8d86c7c75",
   "ddd904a6721449a7105f2e1b22d0ab9e7be145ded536eb25c6bc166bd95eb294",
   ["31b0ebe821189eb24600af5488446f28be3d6cd0b51aa06cf74846f0e630a9e3", "1879c0bb0bcbadc1ec4a8a0019023a7be850fe62918a19807af72faedd6d13b8", "c223abf0cafaaff9dc296f433139379c84e09d2d1e35d2a7aecff6610018b69e", "282448cd568dea589f42492a30e44f14e1bda86ae78fe3820571940873bd04a5"])]

/-- For the signet account of `abandon … about`: change, index, digest, aux, output key, signature. -/
def signVectors : List (Bool × UInt32 × String × String × String × String) := [
  (false,
   0,
   "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
   "96a296d224f285c67bee93c30f8a309157f0daa35dc5b87e410b78630a09cfc7",
   "3b82b2b2a9185315da6f80da5f06d0440d8a5e1457fa93387c2d919c86ec8786",
   "4f7f86b54b257e300d0f131d6d31702204e11db225663935d91913150a099af347b40147d51b4a3da374e425ab676ee95fe61d89950c2a4e0ee6ba042b8074f8"),
  (false,
   1,
   "4bf5122f344554c53bde2ebb8cd2b7e3d1600ad631c385a5d7cce23c7785459a",
   "9dcf97a184f32623d11a73124ceb99a5709b083721e878a16d78f596718ba7b2",
   "2befa14431d4cb71889ea1df7a7eaa2f1d8b9107e60b01564e15dabe5c0dfd32",
   "62c7aac61ca75f7d484d5f71cf072b6de8aaf81f9552f98c8cf5a6e6dd17a9d8e6046ed83a407615f0c02923d2300959f7958ba45aa685601ac53e891b694f1a"),
  (true,
   0,
   "dbc1b4c900ffe48d575b5da5c638040125f65db0fe3e24494b76ea986457d986",
   "50cff72c8e550546d661ec235431888fb2f9f7bada40c17020d47f6ccc117aae",
   "d73acf6667b7850e6e00e21bb4525a2c5e2d88956a3d2c35b0bc06f4b0df01bc",
   "a96e63abefdad7cf7fc8fcafb37b66a7df875cc91caed1920237eced923e13db72a1b8a3621e72844e36402cd91f1bc2e940e0dd8459b4f1a5160b9cad04a3ee"),
  (true,
   5,
   "084fed08b978af4d7d196a7446a86b58009e636b611db16211b65a9aadff29c5",
   "8655173af1ec080de2dae0c6d0a7a2da5ade8b2cf8117645da18b90aaefd0ee2",
   "297a78f7c9f00cca191969e0df9df91f56d88d82fc2c265bcf142d19f0e41961",
   "265eb0e467e47fec573936bd7803b46520dead67e373ca6e934bf5e9b907329fadbfea6dc90f8c92cf9e8c3479d9a87f620af2e9a04175bf4a8c857674ccb372"),
  (false,
   1000,
   "e52d9c508c502347344d8c07ad91cbd6068afc75ff6292f062a09ca381c89e71",
   "b4cc09a903fa62a167ff8ad0e48085c54509806d3d259a89c43d2d3d16da6eb0",
   "ddf33f81098dc37772684712dc349d0a99b2b1c831c1c1ff7fd40447a9347e57",
   "78324c2821ee23156b94b06e9b30089bdaaed8d0aa54082e5f3f24e11782d5721f26a7d4e05dde311b9e54b698655ead143f61082a3a68861ce43793da4ccd04"),
  (true,
   2147483647,
   "e77b9a9ae9e30b0dbdb6f510a264ef9de781501d7b6b92ae89eb059c5ab743db",
   "4a35ad75f928b2364bae7003666ba0abff28135cb574fb49eeed9e68a1c418e6",
   "d60ef586d8171237b983206b952be44176c96b75c5ad867a982fcb419865076f",
   "7c7b7bc8d552eb2f980642d33ca4397b1ae8b3acbdd46580f58a6ae917e04f3fc3b833815177d36439ff80d78a2df8af2b146cd1559d34a79a8e94960c41490e")]

/-- For the mainnet account (`m/86'/0'/0'`) of `abandon … about`: change, index, digest, aux, output key, signature. -/
def mainnetSignVectors : List (Bool × UInt32 × String × String × String × String) := [
  (false,
   0,
   "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
   "96a296d224f285c67bee93c30f8a309157f0daa35dc5b87e410b78630a09cfc7",
   "a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c",
   "f1ccc99dd4035940ff60a0f8fed66f1f7443cb8a99b0d7d4780e5a3a5286951cf4be2f1effd290fc167b8f973a90a5091704b0693168bf262d0b898727f33650"),
  (true,
   0,
   "dbc1b4c900ffe48d575b5da5c638040125f65db0fe3e24494b76ea986457d986",
   "50cff72c8e550546d661ec235431888fb2f9f7bada40c17020d47f6ccc117aae",
   "882d74e5d0572d5a816cef0041a96b6c1de832f6f9676d9605c44d5e9a97d3dc",
   "444cc5adf8aad048cbbd8d8610ed57d45c617ceb15d36fe144a8de748dadfba207abb799a63348b6e25b3d32d166f09cc5fa484cb88f9029582931c515c5aab3")]

/-- All 64 bytes of a digest that is a test's. -/
def digestBytes (d : @& SecretDigest) : ByteArray := SecretDigest.revealLeft d ++ SecretDigest.revealRight d

def sha512 (msg : ByteArray) : ByteArray :=
  let p := padded 0 msg
  digestBytes (SecretSha512.digestInPlace (absorb p 0 (p.size / 128) (SecretSha512.fresh 0)) (SecretDigest.filled 0))

def hmac (key msg : ByteArray) : ByteArray :=
  let k := hmacKey (passwordKey (readyPassword key))
  digestBytes (SecretSha512.digestInPlace (hmacBytes k msg (SecretSha512.fresh 0)) (SecretDigest.filled 0))

/-- A 64-byte seed in a cell, as `seedOf` leaves one. -/
@[noinline]
def seedCell (b : @& ByteArray) : @* SecretDigest :=
  ⟨wordAt b 0, wordAt b 8, wordAt b 16, wordAt b 24, wordAt b 32, wordAt b 40, wordAt b 48, wordAt b 56⟩

def nodeBytes (n : Option (@* SecretDigest)) : ByteArray :=
  match n with
  | none => ByteArray.empty
  | some n => digestBytes n

def wordListOk (_ : Unit) : Bool :=
  same (sha512 Words.table) (hex "b1a168904aa229df9c4a6583525ce635f682962fd3f3f00332016aa9b3484ab11d307f26ef8ce0cfb95d8578cf31cdf14c0dda61bdaa1245309551f6fbe98369")

def shaOk (_ : Unit) : Bool := shaVectors.all fun (m, h) => same (sha512 m) (hex h)

def hmacOk (_ : Unit) : Bool := hmacVectors.all fun (k, m, h) => same (hmac (hex k) (hex m)) (hex h)

def wordsOk (_ : Unit) : Bool := seedVectors.all fun (e, w, _) =>
  wordsOfEntropy (hex e) == some w && (match entropyOfWords w with | some b => same b (hex e) | none => false)

def seedOk (_ : Unit) : Bool := seedVectors.all fun (e, _, s) =>
  same (digestBytes (seedOf (readyPassword (sentence (hex e))))) (hex s)

/-- What has to be refused, and spaces and line ends around the words, which are not. -/
def refusalsOk (_ : Unit) : Bool :=
  let eleven := "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon"
  let bad (s : String) : Bool := (entropyOfWords s).isNone
  bad "" && bad " " && bad eleven && bad (eleven ++ " abandon") && bad (eleven ++ " abandon about")
    && bad (eleven ++ " abou") && bad (eleven ++ " aboutx") && bad (eleven ++ " aboutabout") && bad (eleven ++ " About")
    && bad (eleven ++ " " ++ eleven ++ " abandon about")
    && (entropyOfWords ("  " ++ eleven ++ "\n about \n")).isSome
    && (wordsOfEntropy (hex "00")).isNone && (wordsOfEntropy ByteArray.empty).isNone
    && (accountOf (hex "0000000000000000000000000000000000000000")).isNone

/-- BIP 32's test vector 3 (m and m/0', keys and chain codes with leading zeros kept) through the private side,
and the step m to m/0 of its test vector 2 through the public one. -/
def bip32Ok (_ : Unit) : Bool :=
  let seed3 := hex "4b381541583be4423346c643850da4b320e46a87ae3d2a4e6da11eba819cd4acba45d239319ac14f863b8d5ab5a0d0c64d2e8a1e7d1457df2e5a3c51c73235be"
  let master := nodeBytes (masterNode (seedCell seed3))
  let child := match masterNode (seedCell seed3) with
    | none => ByteArray.empty
    | some m => nodeBytes (hardenedChild m 0)
  same master (hex "00ddb80b067e0d4993197fe10f2657a844a384589847602d56f0c629c81aae3201d28a3e53cffa419ec122c968b3259e16b65076495494d97cae10bbfec3c36f")
    && same child (hex "491f7a2eebc7b57028e0d3faa0acda02e75c33b03c48fb288c41e2ea44e1daefe5fea12a97b927fc9dc3d2cb0d1ea1cf50aa5a1fdc1f933e8906bb38df3377bd")
    && (match parseCompressed (hex "03cbcaa9c98c877a26977d00825c956a238e8dddfbd322cce4f74b0b5bd6ace4a7") with
        | none => false
        | some p =>
          match publicChild p (hex "60499f801b896d83179a4374aeb7822aaeaceaa0db1f85ee3e904c4defbd9689") 0 with
          | none => false
          | some (_, c, chain) => same c.compressed (hex "02fc9e5af0ac8d9b3cecfe2a888e2117ba3d089d8585886c9c826b6b22a98d12ea")
              && same chain (hex "f0909affaa7ee7abe5dd4e100598d4dc53cd709d5a5c2cac40e7412f232f7c9c"))

def outputsOk (a : Account) (keys : List String) : Bool :=
  match keys with
  | [k0, k1, k2, k3] =>
    let ok (change : Bool) (i : UInt32) (k : String) : Bool :=
      match outputKey a change i with | some x => same x (hex k) | none => false
    ok false 0 k0 && ok false 1 k1 && ok true 0 k2 && ok true 2147483647 k3 && (outputKey a false 2147483648).isNone
  | _ => false

def accountsOk (_ : Unit) : Bool :=
  let vecsOk := accountVectors.all fun (coin, e, key, chain, keys) =>
    let net : Network := if coin == 1 then .signet else .mainnet
    match publicAccountOfNet net (hex e) with
    | none => false
    | some a => same a.key33 (hex key) && same a.chain (hex chain) && outputsOk a keys
  -- Official BIP-86 mainnet vector (`abandon ... about` -> `m/86'/0'/0'/0/0` internal x-only pubkey
  -- `cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115`, tweaked output x-only pubkey
  -- `a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c`, Bech32m `bc1p` addresses)
  -- plus BIP-341/350 mainnet Taproot Bech32m address `bc1p5d7rjq7g6rdk2yhzks9smlaqtedr4dekq08ge8ztwac72sfr9rusxg3297`.
  let bip86MainnetOk :=
    Network.mainnet.coinTypeHardened == 0x80000000 &&
    Network.signet.coinTypeHardened == 0x80000001 &&
    Network.mainnet.hrp == "bc" &&
    Network.signet.hrp == "tb" &&
    (match publicAccountOfNet .mainnet (hex "00000000000000000000000000000000") with
     | none => false
     | some a =>
       let internalOk :=
         match parseCompressed a.key33 with
         | none => false
         | some p =>
           match publicChild p a.chain 0 with
           | none => false
           | some (_, p1, c1) =>
             match publicChild p1 c1 0 with
             | none => false
             | some (_, p2, _) =>
               same p2.xBytes (hex "cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115")
       let p2trAddr (change : Bool) (idx : UInt32) (want : String) : Bool :=
         match outputKey a change idx with
         | none => false
         | some q =>
           addressOfNet .mainnet (hex "5120" ++ q) == some want
       internalOk &&
       p2trAddr false 0 "bc1p5cyxnuxmeuwuvkwfem96lqzszd02n6xdcjrs20cac6yqjjwudpxqkedrcr" &&
       p2trAddr false 1 "bc1p4qhjn9zdvkux4e44uhx8tc55attvtyu358kutcqkudyccelu0was9fqzwh" &&
       p2trAddr true  0 "bc1p3qkhfews2uk44qtvauqyr2ttdsw7svhkl9nkm9s9c3x4ax5h60wqwruhk7" &&
       addressOfNet .mainnet (hex "5120a37c3903c8d0db6512e2b40b0dffa05e5a3ab73603ce8c9c4b7771e5412328f9") ==
         some "bc1p5d7rjq7g6rdk2yhzks9smlaqtedr4dekq08ge8ztwac72sfr9rusxg3297")
  vecsOk && bip86MainnetOk

def zero16 : ByteArray := hex "00000000000000000000000000000000"
def zero32 : ByteArray := zero16 ++ zero16

/-- An account with a public key that is not the secret's. -/
def otherAccount (a : Account) : Account :=
  { a with key33 := hex "03418278a2885c8bb98148158d1474634097a179c642f23cf1cc04da629ac6f0fb" }

/-- Every signature is the one BIP 340 gives, and verifies; a wrong public key, index or size gets none. -/
def signOk (secret : @& AccountSecret) (a : Account) : Bool :=
  (signVectors.all fun (change, i, m, aux, key, sig) =>
    match signInput secret a change i (hex m) (hex aux) with
    | none => false
    | some s => same s (hex sig) && verify s (hex m) (hex key))
  && (signInput secret (otherAccount a) false 0 zero32 zero32).isNone
  && (signInput secret a false 2147483648 zero32 zero32).isNone
  && (signInput secret a false 0 ByteArray.empty zero32).isNone
  && (signInput secret a false 0 zero32 ByteArray.empty).isNone

def mainnetSignOk (secret : @& AccountSecret) (a : Account) : Bool :=
  mainnetSignVectors.all fun (change, i, m, aux, key, sig) =>
    match signInput secret a change i (hex m) (hex aux) with
    | none => false
    | some s => same s (hex sig) && verify s (hex m) (hex key)

/-- The signing tests with the time of one `accountOf` and one `signInput`: which step failed (0 for none), and
the two times. The clock is read on the way into a branch on each result, so the work is between the readings.
Apart from `keysOk` because the compiler does not let a function that holds a secret cell pass on a text. -/
def signTimed (_ : Unit) : BaseIO (UInt64 × UInt64 × UInt64) := do
  let t0 ← Hal.timeMs
  match accountOf zero16 with
  | none => return (1, 0, 0)
  | some (secret, a) =>
    let t1 ← Hal.timeMs
    if (signInput secret a true 3 zero32 zero32).isNone then return (2, 0, 0) else
    let t2 ← Hal.timeMs
    if !signOk secret a then return (3, 0, 0) else
    match accountOfNet .mainnet zero16 with
    | none => return (4, 0, 0)
    | some (mSecret, mAcc) =>
      if !mainnetSignOk mSecret mAcc then return (5, 0, 0) else return (0, t1 - t0, t2 - t1)

end KeysTest
open KeysTest

/-- The first test that fails, or none. -/
def firstFailure : List (String × (Unit → Bool)) → Option String
  | [] => none
  | (name, test) :: rest => if test () then firstFailure rest else some name

/-- Runs everything and prints one line, with the time of `accountOf` and of one `signInput`. -/
def keysOk (scratchBase : UInt64) : BaseIO Bool := do
  let start ← Hal.timeMs
  match firstFailure [("word list", wordListOk), ("SHA-512", shaOk), ("HMAC", hmacOk), ("BIP 39 words", wordsOk),
      ("BIP 39 seed", seedOk), ("refusals", refusalsOk), ("BIP 32", bip32Ok), ("BIP 86", accountsOk)] with
  | some name =>
    Console.puts scratchBase "QEMU BtcKeys     : FAIL "
    Console.println scratchBase name
    return false
  | none =>
    let (failed, account, sign) ← signTimed ()
    if failed != 0 then
      Console.puts scratchBase "QEMU BtcKeys     : FAIL signing step "
      Console.putDec scratchBase failed
      Console.println scratchBase ""
      return false
    Console.puts scratchBase "QEMU BtcKeys     : PASS (SHA-512/HMAC/BIP 39/32/86, signInput x6; accountOf ms="
    Console.putDec scratchBase account
    Console.puts scratchBase " signInput ms="
    Console.putDec scratchBase sign
    Console.puts scratchBase ") ms="
    Console.putDec scratchBase ((← Hal.timeMs) - start)
    Console.println scratchBase ""
    return true

end SiloEl2.Btc
