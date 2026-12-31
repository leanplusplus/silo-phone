/-! # SiloEl2.TwoSlots — a change to the flash that no fault turns into a loss

The saved settings, the vault's wallet among them, are on the flash twice. A write can fail without a trace, spoil the
block, or do its work and still report an error; and the power can fail between any two writes. So one slot is written
first, and only when it has been read back is the other one touched. `SiloEl2/TwoSlotsProofs.lean` says what holds then,
for every such fault. The functions work in any monad: `NvConfig` and `Btc/Signer.lean` run them on the real flash, the
proofs on a model of it. -/

namespace SiloEl2.TwoSlots

inductive Saved where
  /-- Both slots hold the new block. -/
  | both
  /-- The first one does. The other may still hold the block from before. -/
  | one
  /-- The first write reported an error. The slot may hold the new block all the same. -/
  | unsure

/-- Writes a block to both slots, first over the older one. -/
@[inline] def save {m : Type → Type} [Monad m] {Slot : Type} (write : Slot → m Bool) (older newer : Slot) : m Saved := do
  if !(← write older) then return .unsure
  if ← write newer then return .both
  return .one

inductive Change where
  | done
  /-- It failed, and all is as it was. -/
  | undone
  /-- It failed, and so did taking it back: nobody knows what the flash holds now. -/
  | unsure

/-- Puts `new` in the place of `old` for good, or `old` back. `keep` sets what is in memory, and `save` says whether
both slots hold that now. -/
@[inline] def change {m : Type → Type} [Monad m] {α : Type} (keep : α → m Bool) (save : m Bool) (old new : α) :
    m Change := do
  if ← keep new then
    if ← save then return .done
  -- Part of the change may be on the flash, so what was there before is written out again.
  if ← keep old then
    if ← save then return .undone
  return .unsure

end SiloEl2.TwoSlots
