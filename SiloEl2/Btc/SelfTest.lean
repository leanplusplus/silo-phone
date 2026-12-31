import SiloEl2.KeyBackend
import SecpCt.Keys
import SiloEl2.Btc.KeysTest
import SiloEl2.Btc.TxTest
import SiloEl2.Btc.Random
import SiloEl2.Btc.Signer
import SiloEl2.Btc.Screen

/-! # SiloEl2.Btc.SelfTest — the vault's Bitcoin signer checked against published vectors -/

namespace SiloEl2
namespace Btc

private def hexNib (c : UInt8) : UInt8 :=
  if c >= 48 && c <= 57 then c - 48 else if c >= 65 && c <= 70 then c - 55 else c - 87

def ofHex (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do
    out := out.push ((hexNib (b.get! (2 * i)) <<< 4) ||| hexNib (b.get! (2 * i + 1)))
  return out

/-- BIP 340's own signing vectors 0 to 3: secret key, aux, message, signature. -/
def bip340Vectors : List (String × String × String × String) := [
  ("0000000000000000000000000000000000000000000000000000000000000003",
   "0000000000000000000000000000000000000000000000000000000000000000",
   "0000000000000000000000000000000000000000000000000000000000000000",
   "E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0"),
  ("B7E151628AED2A6ABF7158809CF4F3C762E7160F38B4DA56A784D9045190CFEF",
   "0000000000000000000000000000000000000000000000000000000000000001",
   "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89",
   "6896BD60EEAE296DB48A229FF71DFE071BDE413E6D43F917DC8DCF8C78DE33418906D11AC976ABCCB20B091292BFF4EA897EFCB639EA871CFA95F6DE339E4B0A"),
  ("C90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B14E5C9",
   "C87AA53824B4D7AE2EB035A2B5BBBCCC080E76CDC6D1692C4B0B62D798E6D906",
   "7E2D58D8B3BCDF1ABADEC7829054F90DDA9805AAB56C77333024B9D0A508B75C",
   "5831AAEED7B44BB74E5EAB94BA9D4294C49BCF2A60728D8B4C200F50DD313C1BAB745879A5AD954A72C45A91C3A51D3C7ADEA98D82F8481E0E1E03674A6F3FB7"),
  ("0B432B2677937381AEF05BB02A66ECD012773062CF3FA2549E44F58ED2401710",
   "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF",
   "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF",
   "7EB0509757E246F19449885651611CB965ECC1A187DD51B64FDA1EDC9637D5EC97582B9CB13DB3933705B32BA982AF5AF25FD78881EBB32771FC5922EFC66EA3")]

/-- Whether the signer gives BIP 340's own signature for each vector. A function, and one the compiler may not
turn into a constant: a constant is computed when the module is loaded, before the clock below is read. -/
@[noinline, never_extract]
def bip340Ok (_ : Unit) : Bool :=
  bip340Vectors.all fun (sk, aux, msg, sig) =>
    match SecpCt.signVerified (ofHex sk) (ofHex msg) (ofHex aux) with
    | some s => s.data == (ofHex sig).data
    | none => false

@[export silo_btc_self_test]
def selfTest (scratchBase : UInt64) : BaseIO Bool := do
  let t0 ← Hal.timeMs
  let ok := bip340Ok ()
  Console.puts scratchBase (if ok then "QEMU BtcCurve    : PASS (BIP 340 x4) ms=" else "QEMU BtcCurve    : FAIL ms=")
  Console.putDec scratchBase ((← Hal.timeMs) - t0)
  Console.println scratchBase ""
  let keys ← keysOk scratchBase
  let tx ← txOk scratchBase
  let rng ← Random.runSelfTest scratchBase
  let signer ← Signer.runSelfTest scratchBase
  let screen ← Screen.runSelfTest scratchBase
  return ok && keys && tx && rng && signer && screen

end Btc
end SiloEl2
