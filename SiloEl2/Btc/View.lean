import SiloEl2.Btc.Tx

/-! # What the vault's own screen can show, and what a touch on it can mean

`Signer` makes a `View`, `Screen` draws it and says which `Button` a touch is on. Neither knows more of the other. -/

namespace SiloEl2.Btc

inductive View where
  /-- The recovery words, numbered. `fresh`: of a wallet that is only kept once they are confirmed. -/
  | words (net : Network) (words : List String) (fresh : Bool)
  /-- Take over a wallet typed in the app: how many words it has, and its first receiving address. -/
  | restore (net : Network) (count : Nat) (address : String)
  /-- Forget the wallet. `address` is its first receiving address, to tell which one it is. -/
  | erase (net : Network) (address : String)
  /-- Review a payment transaction (`lockTime = 0` means immediate; otherwise first valid block height). -/
  | pay (net : Network) (review : Review) (lockTime : UInt32)

inductive Button where
  | approve
  | decline
  | next
  | back
  deriving BEq, DecidableEq

end SiloEl2.Btc
