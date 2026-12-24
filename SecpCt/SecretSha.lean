import SecpCt.SecretShaSteps

/-! # One block of SHA-256 on a secret cell (`SecpCt.SecretSha`)

`SecretSha256.compress` is the steps of `SecpCt/SecretShaSteps.lean` in order, on the sixteen words that are
in the cell's schedule.

It is alone in this file. What calls it is in `SecpCt/SecretNonce.lean`: in one file with its callers the C
compiler folds it into them and the linker drops it, and the binary audit, which judges compiled functions by
name, would have no `compress` to judge. -/

namespace SecpCt

namespace SecretSha256

/-- The chaining value after the block whose sixteen words are in `w0`…`w15`. The schedule words are used up. -/
@[noinline, secret]
def compress (s : @* SecretSha256) : @* SecretSha256 :=
  finish (rounds3 (schedule (rounds2 (schedule (rounds1 (schedule (rounds0 (start s))))))))

end SecretSha256

end SecpCt
