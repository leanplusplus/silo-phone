import SiloEl2.TwoSlots

/-! # What is proved about a change to the flash

`TwoSlots.save` and `TwoSlots.change` are the functions the phone runs. Here they run on a model of the flash whose
writes do what a flash can do. That the real flash does nothing worse, and that `NvConfig` numbers its blocks and picks
the newest as the model does, is tested (`tools/test_pin_limit.sh`), not proved. Not linked into the image. -/

namespace SiloEl2.TwoSlots.Proofs

/-- What becomes of one write. When the power fails, that write is `lost` or `spoiled` and all later ones are `lost`. -/
inductive Fate where
  | good
  /-- The block is on the flash, and the phone is told that the write failed. -/
  | late
  | lost
  /-- The write failed half-way: this slot does not open any more. -/
  | spoiled

structure Phone (α : Type) where
  memory : α
  /-- Number and content of the block in each slot; `none` if it does not open. -/
  slots : Bool → Option (Nat × α)
  /-- Where EL2 believes the newest block is, and its number. -/
  newest : Bool
  number : Nat
  /-- The fates of the writes to come. -/
  fates : List Fate

variable {α : Type}

def write (block : Nat × α) (slot : Bool) : StateM (Phone α) Bool := fun p =>
  let put (b : Option (Nat × α)) := fun s => if s = slot then b else p.slots s
  match p.fates with
  | .good :: t => (true, { p with slots := put (some block), fates := t })
  | .late :: t => (false, { p with slots := put (some block), fates := t })
  | .spoiled :: t => (false, { p with slots := put none, fates := t })
  | .lost :: t => (false, { p with fates := t })
  | [] => (false, p)

/-- As `NvConfig.writeSnapshot`: what is in memory, under the next number, to both slots. -/
def saveMemory : StateM (Phone α) Bool := do
  let p ← get
  match ← save (write (p.number + 1, p.memory)) (!p.newest) p.newest with
  | .both => modify fun q => { q with newest := !p.newest, number := p.number + 1 }; return true
  | .one => modify fun q => { q with newest := !p.newest, number := p.number + 1 }; return false
  | .unsure => return false

def keep (a : α) : StateM (Phone α) Bool := fun p => (true, { p with memory := a })

/-- What a start finds: the newest block that opens. -/
def start (p : Phone α) : Option α :=
  match p.slots false, p.slots true with
  | some a, some b => some (if b.1 > a.1 then b.2 else a.2)
  | some a, none => some a.2
  | none, some b => some b.2
  | none, none => none

/-- What a start finds if the slot `bad` cannot be read that time. -/
def startWithout (bad : Bool) (p : Phone α) : Option α := (p.slots !bad).map (·.2)

/-- A phone at rest: both slots hold `old`. A change writes at most four times, so four fates are all there are. -/
def atRest (old : α) (newest : Bool) (n : Nat) (a b c d : Fate) : Phone α :=
  { memory := old, slots := fun _ => some (n, old), newest, number := n, fates := [a, b, c, d] }

set_option maxHeartbeats 2000000 in -- 512 cases
/-- **What the phone says about a change is true, whatever becomes of each write.** If it says "done", every start finds
`new`, also one at which either slot cannot be read. If it says that nothing was changed, every start finds `old` in the
same way. And in every case, also after a power failure at any point, a start finds one of the two and never nothing. -/
theorem change_is_honest (old new : α) (newest : Bool) (n : Nat) (a b c d : Fate) :
    let (says, after) := (change keep saveMemory old new).run (atRest old newest n a b c d)
    (says = .done → start after = some new ∧ ∀ bad, startWithout bad after = some new) ∧
    (says = .undone → start after = some old ∧ ∀ bad, startWithout bad after = some old) ∧
    (start after = some old ∨ start after = some new) := by
  -- A run is over in a few steps, so each case is settled by computing it; only the numbers need a word.
  have first {k m : Nat} {x y : α} (h : k ≤ m) : some (if k > m then x else y) = some y := by simp [Nat.not_lt.mpr h]
  have second {k m : Nat} {x y : α} (h : k > m) : some (if k > m then x else y) = some x := by simp [h]
  cases newest <;> cases a <;> cases b <;> cases c <;> cases d <;>
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩ <;>
    first
    | exact ⟨first (Nat.le_refl _), fun bad => by cases bad <;> rfl⟩
    | exact .inl rfl
    | exact .inr rfl
    | exact .inl (first (by first | exact Nat.le_refl _ | exact Nat.le_succ _))
    | exact .inr (first (by first | exact Nat.le_refl _ | exact Nat.le_succ _))
    | exact .inl (second (Nat.lt_succ_self _))
    | exact .inr (second (Nat.lt_succ_self _))
    | cases h

/-- What is in memory after a change that did not work is `old` again, so the next save writes that. -/
theorem memory_goes_back (old new : α) (newest : Bool) (n : Nat) (a b c d : Fate) :
    let (says, after) := (change keep saveMemory old new).run (atRest old newest n a b c d)
    after.memory = match says with | .done => new | _ => old := by
  cases newest <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- And it does work: if the two writes are good, the change is done. -/
theorem good_writes_do_it (old new : α) (newest : Bool) (n : Nat) (c d : Fate) :
    ((change keep saveMemory old new).run (atRest old newest n .good .good c d)).1 = .done := by
  cases newest <;> rfl

end SiloEl2.TwoSlots.Proofs
