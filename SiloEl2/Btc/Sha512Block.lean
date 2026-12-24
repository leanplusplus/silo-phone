import SiloEl2.Btc.Sha512Steps

/-! # SiloEl2.Btc.Sha512Block — one block of SHA-512 on a secret cell

Alone in this file for the reason `SecpCt/SecretSha.lean` gives: the binary audit judges compiled functions by
name, and in one file with its callers this one could be folded into them. -/

namespace SiloEl2.Btc.SecretSha512

/-- The chaining value after the block whose sixteen words are in `w0`…`w15`. The schedule words are used up. -/
@[noinline, secret]
def compress (s : @* SecretSha512) : @* SecretSha512 :=
  finish (rounds4 (schedule (rounds3 (schedule (rounds2 (schedule (rounds1 (schedule (rounds0 (start s))))))))))

end SiloEl2.Btc.SecretSha512
