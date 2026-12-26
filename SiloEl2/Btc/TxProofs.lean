import SiloEl2.Btc.Tx

/-! # What `check`, `sighashes` and `finish` are proved to do

About the definitions in `Btc/Tx.lean` themselves, for every request and every `keyAt`. Not linked into the image. -/

namespace SiloEl2
namespace Btc
namespace TxProofs

open Tx

/-! ## Bytes -/

theorem slice_eq (b : ByteArray) (n : Nat) : ∀ i, i + n ≤ b.size → slice b i n = (b.data.toList.drop i).take n := by
  induction n with
  | zero => intro i _; simp [slice]
  | succ n ih =>
    intro i h
    have hi : i < b.size := by omega
    have hl : i < b.data.toList.length := by simpa using hi
    rw [slice, ih (i + 1) (by omega), List.drop_eq_getElem_cons hl, List.take_succ_cons]
    simp [byteAt, hi, ByteArray.getElem_eq_getElem_data]

theorem bytes_eq (b : ByteArray) : bytes b = b.data.toList := by
  rw [bytes, slice_eq b _ 0 (by omega), List.drop_zero, List.take_of_length_le]
  exact Nat.le_of_eq (Array.length_toList ..)

theorem bytes_inj {a b : ByteArray} (h : bytes a = bytes b) : a = b := by
  rw [bytes_eq, bytes_eq] at h
  exact ByteArray.ext (Array.toList_inj.mp h)

theorem slice_length (b : ByteArray) (n : Nat) : ∀ i, (slice b i n).length = n := by
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; simp [slice, ih]

theorem bytes_length (b : ByteArray) : (bytes b).length = b.size := slice_length b _ 0

theorem pushAll_toList (l : List UInt8) : ∀ b : ByteArray, (pushAll b l).data.toList = b.data.toList ++ l := by
  induction l with
  | nil => intro b; simp [pushAll]
  | cons x t ih => intro b; simp [pushAll, ih, ByteArray.push]

theorem bytes_ofBytes (l : List UInt8) : bytes (ofBytes l) = l := by
  rw [bytes_eq, ofBytes, pushAll_toList]
  rfl

theorem size_ofBytes (l : List UInt8) : (ofBytes l).size = l.length := by
  rw [← bytes_length, bytes_ofBytes]

/-! ## Taking `check` apart -/

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {α : Type} {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem refuseIf_ok {b : Bool} {why : String} {u : Unit} : refuseIf b why = .ok u ↔ b = false := by
  cases b <;> simp [refuseIf]

/-- Everything `checkNet` made sure of, in its own terms. -/
structure CheckedNet (net : Network) (keyAt : Bool → UInt32 → Option ByteArray) (r : Request) (p : Plan) (v : Review) : Prop where
  someInput : r.inputs.length ≠ 0
  someOutput : r.outputs.length ≠ 0
  inputs64 : r.inputs.length ≤ 64
  outputs5 : r.outputs.length ≤ 5
  txids : allTxids32 r.inputs = true
  repeats : hasRepeat r.inputs = false
  totals : ∃ out, sumFrom 0 (inputSats r.inputs) = .ok v.totalIn ∧ sumFrom 0 (outputSats r.outputs) = .ok out ∧
    out ≤ v.totalIn ∧ v.feeSats = v.totalIn - out
  outputs : planOutputs keyAt r.outputs = .ok p.outputs
  payments : paymentsOfNet net p.outputs = .ok v.payments
  payments4 : v.payments.length ≤ 4
  change1 : (changeOf p.outputs).length ≤ 1
  changeSats : v.changeSats = first (changeOf p.outputs)
  inputs : planInputs keyAt r.inputs = .ok p.inputs
  lockTime : p.lockTime = r.lockTime
  vsize : v.vsize = vsizeOf p
  rate : v.feeSats.toNat ≤ 1000 * v.vsize

abbrev Checked := CheckedNet .signet

theorem checked_net {net : Network} {keyAt} {r : Request} {p : Plan} {v : Review}
    (h : checkNet net keyAt r = .ok (p, v)) : CheckedNet net keyAt r p v := by
  simp only [checkNet, bind_ok, refuseIf_ok, pure_ok, Prod.mk.injEq] at h
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, tin, h7, tout, h8, _, h9, outs, h10, pays, h11, _, h12, _, h13,
    ins, h14, _, h15, h16, h17⟩ := h
  subst h16; subst h17
  exact {
    someInput := by simpa using h1
    someOutput := by simpa using h2
    inputs64 := by simpa using h3
    outputs5 := by simpa using h4
    txids := by simpa using h5
    repeats := h6
    totals := ⟨tout, h7, h8, by simpa using h9, rfl⟩
    outputs := h10
    payments := h11
    payments4 := by simpa using h12
    change1 := by simpa using h13
    changeSats := rfl
    inputs := h14
    lockTime := rfl
    vsize := rfl
    rate := by simpa using h15 }

theorem checked {keyAt} {r : Request} {p : Plan} {v : Review} (h : check keyAt r = .ok (p, v)) :
    Checked keyAt r p v :=
  checked_net h

/-! ## (a) What is signed is what is shown -/

theorem ownScript_ok {keyAt} {change : Bool} {index : UInt32} {spk : ByteArray}
    (h : ownScript keyAt change index = .ok spk) :
    index.toNat < 2 ^ 31 ∧ ∃ key, keyAt change index = some key ∧ key.size = 32 ∧
      bytes spk = 0x51 :: 0x20 :: bytes key := by
  simp only [ownScript, bind_ok, refuseIf_ok] at h
  obtain ⟨_, h1, h2⟩ := h
  have hi : index.toNat < 2 ^ 31 := by
    simpa [UInt32.le_iff_toNat_le] using h1
  refine ⟨hi, ?_⟩
  split at h2
  · cases h2
  · rename_i key hk
    simp only [bind_ok, refuseIf_ok, pure_ok] at h2
    obtain ⟨_, h3, h4⟩ := h2
    exact ⟨key, hk, by simpa using h3, by rw [← h4, bytes_ofBytes]⟩

/-- How an output of the plan comes from an output of the request: the amount is the same, a payment's script is
the one asked for, and a change script is made from the wallet's key. -/
def FromRequest (keyAt : Bool → UInt32 → Option ByteArray) (o : Output) (out : Out) : Prop :=
  out.sats = o.sats ∧
  match o.dest with
  | .script spk => out.own = none ∧ out.spk = spk
  | .change i => out.own = some i ∧ ownScript keyAt true i = .ok out.spk

theorem planOutputs_ok {keyAt} : ∀ {l : List Output} {outs : List Out}, planOutputs keyAt l = .ok outs →
    outs.length = l.length ∧ ∀ (i : Nat) (h1 : i < l.length) (h2 : i < outs.length), FromRequest keyAt l[i] outs[i]
  | [], outs, h => by
    simp only [planOutputs, Except.ok.injEq] at h; subst h; simp
  | o :: t, outs, h => by
    simp only [planOutputs, bind_ok, pure_ok] at h
    obtain ⟨out, h1, rest, h2, h3⟩ := h
    subst h3
    obtain ⟨hl, ih⟩ := planOutputs_ok h2
    refine ⟨by simp [hl], ?_⟩
    intro i hi1 hi2
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, FromRequest]
      unfold planOutput at h1
      split at h1
      · rename_i spk hd
        simp only [Except.ok.injEq] at h1; subst h1; simp [hd]
      · rename_i i hd
        simp only [bind_ok, pure_ok] at h1
        obtain ⟨spk, h4, h5⟩ := h1
        subst h5; simp [hd, h4]
    | succ i => simpa using ih i (by simpa using hi1) (by simpa using hi2)

/-- The plan's outputs are the request's, one for one and in order, on every network. -/
theorem outputs_from_request_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    p.outputs.length = r.outputs.length ∧
    ∀ (i : Nat) (h1 : i < r.outputs.length) (h2 : i < p.outputs.length),
      FromRequest keyAt r.outputs[i] p.outputs[i] :=
  planOutputs_ok (checked_net h).outputs

theorem outputs_from_request {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    p.outputs.length = r.outputs.length ∧
    ∀ (i : Nat) (h1 : i < r.outputs.length) (h2 : i < p.outputs.length),
      FromRequest keyAt r.outputs[i] p.outputs[i] :=
  outputs_from_request_net h

theorem paymentsOfNet_ok {net : Network} : ∀ {outs : List Out} {ps : List Payment}, paymentsOfNet net outs = .ok ps →
    (outs.filter (fun o => o.own.isNone)).map (fun o => (addressOfNet net o.spk, o.sats)) =
      ps.map (fun p => (some p.address, p.sats))
  | [], ps, h => by simp only [paymentsOfNet, Except.ok.injEq] at h; subst h; rfl
  | o :: t, ps, h => by
    unfold paymentsOfNet at h
    split at h
    · rename_i i ho
      simpa [ho] using paymentsOfNet_ok h
    · rename_i ho
      split at h
      · cases h
      · rename_i a ha
        simp only [bind_ok, pure_ok] at h
        obtain ⟨rest, h1, h2⟩ := h
        subst h2
        simp [ho, ha, paymentsOfNet_ok h1]

theorem paymentsOf_ok {outs : List Out} {ps : List Payment} (h : paymentsOf outs = .ok ps) :
    (outs.filter (fun o => o.own.isNone)).map (fun o => (addressOf o.spk, o.sats)) =
      ps.map (fun p => (some p.address, p.sats)) :=
  paymentsOfNet_ok h

/-- **The outputs of the plan that are not change are the payments shown**: as many, in the same order, each with
the address of the very script that is signed and the very amount, on any network. -/
theorem payments_are_shown_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    (p.outputs.filter (fun o => o.own.isNone)).map (fun o => (addressOfNet net o.spk, o.sats)) =
      v.payments.map (fun q => (some q.address, q.sats)) :=
  paymentsOfNet_ok (checked_net h).payments

theorem payments_are_shown {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    (p.outputs.filter (fun o => o.own.isNone)).map (fun o => (addressOf o.spk, o.sats)) =
      v.payments.map (fun q => (some q.address, q.sats)) :=
  payments_are_shown_net h

/-- The same, for one output on `net`. -/
theorem payment_is_shown_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) {o : Out} (ho : o ∈ p.outputs)
    (hn : o.own = none) : ∃ q ∈ v.payments, addressOfNet net o.spk = some q.address ∧ o.sats = q.sats := by
  have hm : (addressOfNet net o.spk, o.sats) ∈ v.payments.map (fun q => (some q.address, q.sats)) := by
    rw [← payments_are_shown_net h]
    exact List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hn]⟩, rfl⟩
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  exact ⟨q, hq, he.1.symm, he.2.symm⟩

theorem payment_is_shown {keyAt r p v} (h : check keyAt r = .ok (p, v)) {o : Out} (ho : o ∈ p.outputs)
    (hn : o.own = none) : ∃ q ∈ v.payments, addressOf o.spk = some q.address ∧ o.sats = q.sats :=
  payment_is_shown_net h ho hn

/-- **An output that is not shown as a payment pays the wallet**: its script is `0x51 0x20` and the wallet's own
change key of an index below 2^31. -/
theorem change_is_own_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) {o : Out} (ho : o ∈ p.outputs)
    {i : UInt32} (hi : o.own = some i) :
    i.toNat < 2 ^ 31 ∧ ∃ key, keyAt true i = some key ∧ key.size = 32 ∧
      bytes o.spk = 0x51 :: 0x20 :: bytes key := by
  obtain ⟨hl, hall⟩ := outputs_from_request_net h
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem ho
  have hf := hall n (by omega) hn
  rw [he] at hf
  unfold FromRequest at hf
  split at hf
  · simp [hi] at hf
  · obtain ⟨_, h1, h2⟩ := hf
    rw [hi] at h1
    cases h1
    exact ownScript_ok h2

theorem change_is_own {keyAt r p v} (h : check keyAt r = .ok (p, v)) {o : Out} (ho : o ∈ p.outputs) {i : UInt32}
    (hi : o.own = some i) :
    i.toNat < 2 ^ 31 ∧ ∃ key, keyAt true i = some key ∧ key.size = 32 ∧
      bytes o.spk = 0x51 :: 0x20 :: bytes key :=
  change_is_own_net h ho hi

theorem changeOf_eq : ∀ outs : List Out, changeOf outs = (outs.filter (fun o => o.own.isSome)).map (·.sats)
  | [] => rfl
  | o :: t => by
    unfold changeOf
    split <;> rename_i ho <;> simp [ho, changeOf_eq t]

/-- **At most one output is change**, and its amount (0 if there is none) is the one shown as change. -/
theorem at_most_one_change_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    (p.outputs.filter (fun o => o.own.isSome)).length ≤ 1 ∧
    v.changeSats.toNat = ((p.outputs.filter (fun o => o.own.isSome)).map (·.sats.toNat)).sum := by
  have c := checked_net h
  have h1 := c.change1
  have h2 := c.changeSats
  rw [changeOf_eq] at h1 h2
  rw [List.length_map] at h1
  refine ⟨h1, ?_⟩
  rw [h2]
  generalize p.outputs.filter (fun o => o.own.isSome) = l at h1
  match l, h1 with
  | [], _ => rfl
  | [o], _ => simp [first]

theorem at_most_one_change {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    (p.outputs.filter (fun o => o.own.isSome)).length ≤ 1 ∧
    v.changeSats.toNat = ((p.outputs.filter (fun o => o.own.isSome)).map (·.sats.toNat)).sum :=
  at_most_one_change_net h

/-! ## (b) The sums -/

/-- The amounts added up as natural numbers, where nothing wraps. -/
def total (l : List UInt64) : Nat := (l.map (·.toNat)).sum

theorem sumFrom_ok : ∀ {l : List UInt64} {t s : UInt64}, t.toNat ≤ 2100000000000000 → sumFrom t l = .ok s →
    s.toNat = t.toNat + total l ∧ s.toNat ≤ 2100000000000000 ∧ ∀ x ∈ l, x ≠ 0
  | [], t, s, ht, h => by
    simp only [sumFrom, Except.ok.injEq] at h; subst h; simp [total, ht]
  | x :: l, t, s, ht, h => by
    unfold sumFrom at h
    split at h
    · cases h
    · rename_i h0
      split at h
      · cases h
      · rename_i hx
        split at h
        · cases h
        · rename_i hs
          simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, maxSats, UInt64.toNat_add, UInt64.reduceToNat,
            Nat.not_lt] at hx hs
          have hsum : (t + x).toNat = t.toNat + x.toNat := by rw [UInt64.toNat_add]; omega
          obtain ⟨h1, h2, h3⟩ := sumFrom_ok (by rw [hsum]; omega) h
          refine ⟨by simp only [total, List.map_cons, List.sum_cons] at h1 ⊢; omega, h2, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simpa using h0
          · exact h3 y hy

theorem inputSats_eq : ∀ l : List Input, inputSats l = l.map (·.sats)
  | [] => rfl
  | _ :: t => by simp [inputSats, inputSats_eq t]

theorem outputSats_eq : ∀ l : List Output, outputSats l = l.map (·.sats)
  | [] => rfl
  | _ :: t => by simp [outputSats, outputSats_eq t]

/-- How an input of the plan comes from an input of the request. -/
def CoinFrom (keyAt : Bool → UInt32 → Option ByteArray) (i : Input) (c : Coin) : Prop :=
  c.txid = i.txid ∧ c.vout = i.vout ∧ c.sats = i.sats ∧ c.change = i.change ∧ c.index = i.index ∧
  ownScript keyAt i.change i.index = .ok c.spk

theorem planInputs_ok {keyAt} : ∀ {l : List Input} {cs : List Coin}, planInputs keyAt l = .ok cs →
    cs.length = l.length ∧ ∀ (i : Nat) (h1 : i < l.length) (h2 : i < cs.length), CoinFrom keyAt l[i] cs[i]
  | [], cs, h => by
    simp only [planInputs, Except.ok.injEq] at h; subst h; simp
  | i :: t, cs, h => by
    simp only [planInputs, bind_ok, pure_ok] at h
    obtain ⟨spk, h1, rest, h2, h3⟩ := h
    subst h3
    obtain ⟨hl, ih⟩ := planInputs_ok h2
    refine ⟨by simp [hl], ?_⟩
    intro n hn1 hn2
    cases n with
    | zero => simp [CoinFrom, h1]
    | succ n => simpa using ih n (by simpa using hn1) (by simpa using hn2)

/-- The plan's inputs are the request's, one for one and in order, each with the script of the wallet's key it
names. No script of an input is ever the app's word. -/
theorem inputs_from_request_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    p.inputs.length = r.inputs.length ∧
    ∀ (i : Nat) (h1 : i < r.inputs.length) (h2 : i < p.inputs.length), CoinFrom keyAt r.inputs[i] p.inputs[i] :=
  planInputs_ok (checked_net h).inputs

theorem inputs_from_request {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    p.inputs.length = r.inputs.length ∧
    ∀ (i : Nat) (h1 : i < r.inputs.length) (h2 : i < p.inputs.length), CoinFrom keyAt r.inputs[i] p.inputs[i] :=
  inputs_from_request_net h

theorem input_is_own_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) {c : Coin} (hc : c ∈ p.inputs) :
    c.index.toNat < 2 ^ 31 ∧ ∃ key, keyAt c.change c.index = some key ∧ key.size = 32 ∧
      bytes c.spk = 0x51 :: 0x20 :: bytes key := by
  obtain ⟨hl, hall⟩ := inputs_from_request_net h
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hc
  have hf := hall n (by omega) hn
  rw [he] at hf
  obtain ⟨_, _, _, h4, h5, h6⟩ := hf
  rw [h4, h5]
  exact ownScript_ok h6

theorem input_is_own {keyAt r p v} (h : check keyAt r = .ok (p, v)) {c : Coin} (hc : c ∈ p.inputs) :
    c.index.toNat < 2 ^ 31 ∧ ∃ key, keyAt c.change c.index = some key ∧ key.size = 32 ∧
      bytes c.spk = 0x51 :: 0x20 :: bytes key :=
  input_is_own_net h hc

theorem plan_input_sats_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    p.inputs.map (·.sats) = r.inputs.map (·.sats) := by
  obtain ⟨hl, hall⟩ := inputs_from_request_net h
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  simpa using (hall i h2 h1).2.2.1

theorem plan_input_sats {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    p.inputs.map (·.sats) = r.inputs.map (·.sats) :=
  plan_input_sats_net h

theorem plan_output_sats_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    p.outputs.map (·.sats) = r.outputs.map (·.sats) := by
  obtain ⟨hl, hall⟩ := outputs_from_request_net h
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map] at h1 h2
  simpa using (hall i h2 h1).1

theorem plan_output_sats {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    p.outputs.map (·.sats) = r.outputs.map (·.sats) :=
  plan_output_sats_net h

/-- **The fee shown is what the inputs are worth less what the outputs pay**, and `totalIn` is what the inputs are
worth, both added up without wrapping, over the plan that is signed. The outputs are never more than the inputs,
so the subtraction is a true one. -/
theorem fee_is_the_difference_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    v.totalIn.toNat = total (p.inputs.map (·.sats)) ∧
    total (p.outputs.map (·.sats)) ≤ total (p.inputs.map (·.sats)) ∧
    v.feeSats.toNat = total (p.inputs.map (·.sats)) - total (p.outputs.map (·.sats)) := by
  obtain ⟨out, h1, h2, h3, h4⟩ := (checked_net h).totals
  obtain ⟨hin, _, _⟩ := sumFrom_ok (by decide) h1
  obtain ⟨hout, _, _⟩ := sumFrom_ok (by decide) h2
  rw [inputSats_eq, ← plan_input_sats_net h] at hin
  rw [outputSats_eq, ← plan_output_sats_net h] at hout
  have hle := UInt64.le_iff_toNat_le.mp h3
  have hsub := UInt64.toNat_sub_of_le _ _ h3
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [h4]
  omega

theorem fee_is_the_difference {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    v.totalIn.toNat = total (p.inputs.map (·.sats)) ∧
    total (p.outputs.map (·.sats)) ≤ total (p.inputs.map (·.sats)) ∧
    v.feeSats.toNat = total (p.inputs.map (·.sats)) - total (p.outputs.map (·.sats)) :=
  fee_is_the_difference_net h

/-- No amount in the plan is zero, and the inputs are worth at most 21 million coins. -/
theorem no_amount_is_zero_or_huge_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    (∀ c ∈ p.inputs, c.sats ≠ 0) ∧ (∀ o ∈ p.outputs, o.sats ≠ 0) ∧ v.totalIn.toNat ≤ 2100000000000000 := by
  obtain ⟨out, h1, h2, _, _⟩ := (checked_net h).totals
  obtain ⟨_, hb, hin⟩ := sumFrom_ok (by decide) h1
  obtain ⟨_, _, hout⟩ := sumFrom_ok (by decide) h2
  rw [inputSats_eq, ← plan_input_sats_net h] at hin
  rw [outputSats_eq, ← plan_output_sats_net h] at hout
  exact ⟨fun c hc => hin _ (List.mem_map_of_mem hc), fun o ho => hout _ (List.mem_map_of_mem ho), hb⟩

theorem no_amount_is_zero_or_huge {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    (∀ c ∈ p.inputs, c.sats ≠ 0) ∧ (∀ o ∈ p.outputs, o.sats ≠ 0) ∧ v.totalIn.toNat ≤ 2100000000000000 :=
  no_amount_is_zero_or_huge_net h

theorem fee_rate_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) : v.feeSats.toNat ≤ 1000 * vsizeOf p := by
  have c := checked_net h
  rw [← c.vsize]; exact c.rate

theorem fee_rate {keyAt r p v} (h : check keyAt r = .ok (p, v)) : v.feeSats.toNat ≤ 1000 * vsizeOf p :=
  fee_rate_net h

/-! ## No coin twice -/

theorem isIn_false {a : Input} : ∀ {l : List Input}, isIn a l = false →
    ∀ b ∈ l, ¬ (a.txid = b.txid ∧ a.vout = b.vout)
  | [], _, b, hb => by cases hb
  | c :: t, h, b, hb => by
    simp only [isIn, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · rintro ⟨h1, h2⟩; simp [samePoint, h1, h2] at h
    · exact isIn_false h.2 b hb

theorem no_coin_twice_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    r.inputs.Pairwise (fun a b => ¬ (a.txid = b.txid ∧ a.vout = b.vout)) := by
  have hr := (checked_net h).repeats
  generalize r.inputs = l at hr
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    simp only [hasRepeat, Bool.or_eq_false_iff] at hr
    exact .cons (isIn_false hr.1) (ih hr.2)

theorem no_coin_twice {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    r.inputs.Pairwise (fun a b => ¬ (a.txid = b.txid ∧ a.vout = b.vout)) :=
  no_coin_twice_net h

/-! ## (c) What `finish` writes, read back

A reader of signed transactions, written from the format and sharing nothing with the functions that write
them. It reads only counts and lengths of one byte (below 253); anything else is `none`. -/

/-- A number from its bytes, lowest first. -/
def number : List UInt8 → Nat
  | [] => 0
  | b :: t => b.toNat + 256 * number t

/-- The first `n` bytes and the rest, if there are that many. -/
def cut (n : Nat) (l : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ l.length then some (l.take n, l.drop n) else none

/-- A count or length of one byte. -/
def readCount : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: t => if b.toNat < 253 then some (b.toNat, t) else none

/-- A length, then that many bytes. -/
def readBlob (l : List UInt8) : Option (List UInt8 × List UInt8) :=
  (readCount l).bind fun (n, l) => cut n l

/-- `n` things, each read by `item`. -/
def readMany {α : Type} (item : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, l => some ([], l)
  | n + 1, l => (item l).bind fun (a, l) => (readMany item n l).bind fun (as, l) => some (a :: as, l)

structure ReadInput where
  /-- As displayed: the bytes of the transaction in reverse. -/
  txid : List UInt8
  vout : Nat
  scriptSig : List UInt8
  sequence : Nat

def readInput (l : List UInt8) : Option (ReadInput × List UInt8) :=
  (cut 32 l).bind fun (h, l) => (cut 4 l).bind fun (n, l) => (readBlob l).bind fun (s, l) =>
    (cut 4 l).bind fun (q, l) => some (⟨h.reverse, number n, s, number q⟩, l)

/-- An output: its script and its amount. -/
def readOutput (l : List UInt8) : Option ((List UInt8 × Nat) × List UInt8) :=
  (cut 8 l).bind fun (a, l) => (readBlob l).bind fun (s, l) => some ((s, number a), l)

/-- One input's witness: a count of items, then the items. -/
def readWitness (l : List UInt8) : Option (List (List UInt8) × List UInt8) :=
  (readCount l).bind fun (n, l) => readMany readBlob n l

structure ReadTx where
  version : Nat
  inputs : List ReadInput
  outputs : List (List UInt8 × Nat)
  witnesses : List (List (List UInt8))
  lockTime : Nat

/-- A whole signed transaction (BIP 144), with nothing after it. -/
def readTx (l : List UInt8) : Option ReadTx :=
  (cut 4 l).bind fun (v, l) => (cut 2 l).bind fun (m, l) =>
    if m = [0, 1] then
      (readCount l).bind fun (n, l) => (readMany readInput n l).bind fun (ins, l) =>
      (readCount l).bind fun (k, l) => (readMany readOutput k l).bind fun (outs, l) =>
      (readMany readWitness n l).bind fun (ws, l) => (cut 4 l).bind fun (t, l) =>
      if l = [] then some ⟨number v, ins, outs, ws, number t⟩ else none
    else none

theorem cut_append {n : Nat} {a b : List UInt8} (h : a.length = n) : cut n (a ++ b) = some (a, b) := by
  subst h; simp [cut]

theorem readCount_cons {n : Nat} {l : List UInt8} (h : n < 253) : readCount (n.toUInt8 :: l) = some (n, l) := by
  have : n.toUInt8.toNat = n := by simp only [UInt8.toNat_ofNat']; omega
  simp [readCount, this, h]

theorem readMany_append {α β : Type} {item : List UInt8 → Option (α × List UInt8)} {write : β → List UInt8}
    {value : β → α} : ∀ {l : List β} {rest : List UInt8},
    (∀ b ∈ l, ∀ rest, item (write b ++ rest) = some (value b, rest)) →
    readMany item l.length (l.flatMap write ++ rest) = some (l.map value, rest)
  | [], rest, _ => by simp [readMany]
  | b :: t, rest, h => by
    have h1 := h b List.mem_cons_self
    have h2 := readMany_append (rest := rest) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [readMany, List.append_assoc, h1, h2]

theorem number_le4 (x : UInt32) : number (le4 x) = x.toNat := by
  have := x.toNat_lt
  simp only [le4, number, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem number_le8 (x : UInt64) : number (le8 x) = x.toNat := by
  have := x.toNat_lt
  simp only [le8, number, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem readBlob_script {spk : ByteArray} {rest : List UInt8} (h : spk.size < 253) :
    readBlob (scriptBytes spk ++ rest) = some (bytes spk, rest) := by
  simp [readBlob, scriptBytes, readCount_cons h, cut_append (bytes_length spk)]

theorem serializeOutputs_eq : ∀ l : List Out,
    serializeOutputs l = l.flatMap (fun o => le8 o.sats ++ scriptBytes o.spk)
  | [] => rfl
  | o :: t => by simp [serializeOutputs, serializeOutputs_eq t]

theorem serializeInputs_eq : ∀ l : List Coin,
    serializeInputs l = l.flatMap (fun c => outpointBytes c ++ 0 :: sequence)
  | [] => rfl
  | c :: t => by simp [serializeInputs, serializeInputs_eq t]

theorem witnessBytes_eq : ∀ l : List ByteArray, witnessBytes l = l.flatMap (fun s => 1 :: 64 :: bytes s)
  | [] => rfl
  | s :: t => by simp [witnessBytes, witnessBytes_eq t]

theorem readOutput_append {o : Out} {rest : List UInt8} (h : o.spk.size < 253) :
    readOutput (le8 o.sats ++ scriptBytes o.spk ++ rest) = some ((bytes o.spk, o.sats.toNat), rest) := by
  rw [List.append_assoc]
  simp [readOutput, cut_append (show (le8 o.sats).length = 8 from rfl), readBlob_script h, number_le8]

theorem readInput_append {c : Coin} {rest : List UInt8} (h : c.txid.size = 32) :
    readInput (outpointBytes c ++ 0 :: sequence ++ rest) =
      some (⟨bytes c.txid, c.vout.toNat, [], 0xfffffffd⟩, rest) := by
  have h1 : (bytes c.txid).reverse.length = 32 := by rw [List.length_reverse, bytes_length, h]
  have h2 : readBlob (0 :: (sequence ++ rest)) = some ([], sequence ++ rest) := by
    simp [readBlob, readCount, cut]
  simp only [outpointBytes, List.append_assoc, readInput, cut_append h1, Option.bind_some,
    cut_append (show (le4 c.vout).length = 4 from rfl), List.cons_append, h2,
    cut_append (show sequence.length = 4 from rfl), List.reverse_reverse, number_le4]
  rfl

theorem readWitness_append {s : ByteArray} {rest : List UInt8} (h : s.size = 64) :
    readWitness (1 :: 64 :: bytes s ++ rest) = some ([bytes s], rest) := by
  have h1 : (bytes s).length = 64 := by rw [bytes_length, h]
  simp [readWitness, readCount, readMany, readBlob, cut_append h1]

theorem allSigs64_ok : ∀ {l : List ByteArray}, allSigs64 l = true → ∀ s ∈ l, s.size = 64
  | [], _, s, hs => by cases hs
  | a :: t, h, s, hs => by
    simp only [allSigs64, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact allSigs64_ok h.2 s hs

theorem allTxids32_ok : ∀ {l : List Input}, allTxids32 l = true → ∀ i ∈ l, i.txid.size = 32
  | [], _, s, hs => by cases hs
  | a :: t, h, s, hs => by
    simp only [allTxids32, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1
    · exact allTxids32_ok h.2 s hs

/-- The scripts an address stands for, by their sizes, on any network. -/
theorem addressOfNet_size {net : Network} {s : ByteArray} {a : String} (h : addressOfNet net s = some a) : s.size ≤ 34 := by
  unfold addressOfNet at h
  split at h
  · rename_i cs hc
    unfold addressCharsNet at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    repeat' split at hc
    all_goals first | omega | cases hc
  · cases h

theorem addressOf_size {s : ByteArray} {a : String} (h : addressOf s = some a) : s.size ≤ 34 :=
  addressOfNet_size h

theorem plan_sizes_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) :
    (∀ c ∈ p.inputs, c.txid.size = 32) ∧ (∀ o ∈ p.outputs, o.spk.size < 253) := by
  constructor
  · intro c hc
    obtain ⟨hl, hall⟩ := inputs_from_request_net h
    obtain ⟨n, hn, he⟩ := List.getElem_of_mem hc
    have hf := hall n (by omega) hn
    rw [he] at hf
    rw [hf.1]
    exact allTxids32_ok (checked_net h).txids _ (List.getElem_mem _)
  · intro o ho
    match hw : o.own with
    | none =>
      obtain ⟨q, _, ha, _⟩ := payment_is_shown_net h ho hw
      have := addressOfNet_size ha
      omega
    | some i =>
      obtain ⟨_, key, _, hk, hb⟩ := change_is_own_net h ho hw
      have := congrArg List.length hb
      simp only [List.length_cons, bytes_length, hk] at this
      omega

theorem plan_sizes {keyAt r p v} (h : check keyAt r = .ok (p, v)) :
    (∀ c ∈ p.inputs, c.txid.size = 32) ∧ (∀ o ∈ p.outputs, o.spk.size < 253) :=
  plan_sizes_net h

/-- **The transaction that `finish` answers with, read back, has exactly the plan's outputs**, its inputs, the
given signatures and its lock time, and nothing else. -/
theorem finish_reads_back_net {net keyAt r p v} (h : checkNet net keyAt r = .ok (p, v)) {sigs : List ByteArray}
    {raw txid : ByteArray} (hf : finish p sigs = some (raw, txid)) :
    readTx (bytes raw) = some {
      version := 2
      inputs := p.inputs.map fun c => ⟨bytes c.txid, c.vout.toNat, [], 0xfffffffd⟩
      outputs := p.outputs.map fun o => (bytes o.spk, o.sats.toNat)
      witnesses := sigs.map fun s => [bytes s]
      lockTime := p.lockTime.toNat } := by
  obtain ⟨hs1, hs2⟩ := plan_sizes_net h
  have hi : p.inputs.length < 253 := by
    have := (checked_net h).inputs64; have := (inputs_from_request_net h).1; omega
  have ho : p.outputs.length < 253 := by
    have := (checked_net h).outputs5; have := (outputs_from_request_net h).1; omega
  unfold finish at hf
  split at hf
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rw [← hf.1, bytes_ofBytes, rawBytes, bodyBytes, serializeInputs_eq, serializeOutputs_eq, witnessBytes_eq]
    have r1 := fun rest => readMany_append (item := readInput) (rest := rest)
      (fun c hc rest => readInput_append (rest := rest) (hs1 c hc))
    have r2 := fun rest => readMany_append (item := readOutput) (rest := rest)
      (fun o ho rest => readOutput_append (rest := rest) (hs2 o ho))
    have r3 := fun rest => readMany_append (item := readWitness) (rest := rest)
      (fun s hs rest => readWitness_append (rest := rest) (allSigs64_ok hc.2 s hs))
    rw [hc.1] at r3
    have hz : cut 4 (le4 p.lockTime) = some (le4 p.lockTime, []) := by
      simpa using cut_append (b := []) (show (le4 p.lockTime).length = 4 from rfl)
    have hm : ∀ l, cut 2 (0 :: 1 :: l) = some ([0, 1], l) := fun l => by simp [cut]
    simp only [readTx, cut_append (show version2.length = 4 from rfl), Option.bind_some, List.cons_append,
      List.append_assoc, hm, ite_true, readCount_cons hi] at r1 r2 r3 ⊢
    simp only [r1, r2, r3, hz, readCount_cons ho, Option.bind_some, ite_true, number_le4]
    rfl
  · cases hf

theorem finish_reads_back {keyAt r p v} (h : check keyAt r = .ok (p, v)) {sigs : List ByteArray}
    {raw txid : ByteArray} (hf : finish p sigs = some (raw, txid)) :
    readTx (bytes raw) = some {
      version := 2
      inputs := p.inputs.map fun c => ⟨bytes c.txid, c.vout.toNat, [], 0xfffffffd⟩
      outputs := p.outputs.map fun o => (bytes o.spk, o.sats.toNat)
      witnesses := sigs.map fun s => [bytes s]
      lockTime := p.lockTime.toNat } :=
  finish_reads_back_net h hf

/-- The txid is the hash of the same version, inputs, outputs and lock time, and every digest signs over the hash
of the same `serializeOutputs p.outputs`. Both hold by definition; what is said is that there is one function
that writes outputs, and that it is given the plan's. -/
theorem same_outputs_everywhere (p : Plan) :
    (∀ sigs, rawBytes p sigs = version2 ++ 0 :: 1 :: (p.inputs.length.toUInt8 :: serializeInputs p.inputs ++
      p.outputs.length.toUInt8 :: serializeOutputs p.outputs) ++ (witnessBytes sigs ++ le4 p.lockTime)) ∧
    strippedBytes p = version2 ++ (p.inputs.length.toUInt8 :: serializeInputs p.inputs ++
      p.outputs.length.toUInt8 :: serializeOutputs p.outputs) ++ le4 p.lockTime ∧
    sighashes p = digests ([0, 0] ++ version2 ++ le4 p.lockTime ++ sha (outpoints p.inputs) ++
      sha (amounts p.inputs) ++ sha (scripts p.inputs) ++ sha (sequences p.inputs) ++
      sha (serializeOutputs p.outputs) ++ [0]) 0 p.inputs := by
  refine ⟨fun sigs => ?_, ?_, ?_⟩ <;>
    simp [rawBytes, strippedBytes, bodyBytes, sighashes, sharedMessage, List.append_assoc]

/-! ## (d) Two scripts never have the same address -/

theorem pushChars_toList : ∀ (cs : List Char) (s : String), (pushChars s cs).toList = s.toList ++ cs
  | [], s => by simp [pushChars]
  | c :: t, s => by simp [pushChars, pushChars_toList t]

theorem slice_get {a b : ByteArray} : ∀ {n i : Nat}, slice a i n = slice b i n →
    ∀ j, i ≤ j → j < i + n → byteAt a j = byteAt b j
  | 0, i, _, j, h1, h2 => by omega
  | n + 1, i, h, j, h1, h2 => by
    simp only [slice, List.cons.injEq] at h
    by_cases hj : j = i
    · rw [hj]; exact h.1
    · exact slice_get h.2 j (by omega) (by omega)

theorem eq_of_byteAt {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i, i < a.size → byteAt a i = byteAt b i) :
    a = b := by
  apply ByteArray.ext_getElem hs
  intro i h1 h2
  simpa [byteAt, h1, h2] using h i h1

theorem bech32_pick : ∀ a b : Fin 32, pick bech32Alphabet a = pick bech32Alphabet b → a = b := by decide

set_option maxRecDepth 4000 in
theorem base58_pick : ∀ a b : Fin 58, pick base58Alphabet a = pick base58Alphabet b → a = b := by decide

theorem map_pick_inj {alphabet : Array Char} {n : Nat}
    (hp : ∀ a b : Fin n, pick alphabet a = pick alphabet b → a = b) : ∀ {x y : List Nat},
    (∀ d ∈ x, d < n) → (∀ d ∈ y, d < n) → x.map (pick alphabet) = y.map (pick alphabet) → x = y
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: s, b :: t, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have h1 := hp ⟨a, hx a List.mem_cons_self⟩ ⟨b, hy b List.mem_cons_self⟩ h.1
    have h2 := map_pick_inj hp (fun d hd => hx d (List.mem_cons_of_mem _ hd))
      (fun d hd => hy d (List.mem_cons_of_mem _ hd)) h.2
    rw [Fin.mk.injEq] at h1
    rw [h1, h2]

/-! ### Bech32 -/

theorem fiveBits_lt : ∀ (l : List UInt8), ∀ d ∈ fiveBits l, d < 32
  | a :: b :: c :: d :: e :: t, x, hx => by
    simp only [fiveBits, List.mem_cons] at hx
    rcases hx with h | h | h | h | h | h | h | h | h
    iterate 8 (· rw [h]; exact Nat.mod_lt _ (by decide))
    exact fiveBits_lt t x h
  | [a, b], x, hx => by
    simp only [fiveBits, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h <;> (rw [h]; exact Nat.mod_lt _ (by decide))
  | [], x, hx => by simp [fiveBits] at hx
  | [a], x, hx => by simp [fiveBits] at hx
  | [a, b, c], x, hx => by simp [fiveBits] at hx
  | [a, b, c, d], x, hx => by simp [fiveBits] at hx

/-- Lengths that lose nothing: whole blocks of five bytes, or two bytes over. -/
def Whole : List UInt8 → Prop
  | _ :: _ :: _ :: _ :: _ :: t => Whole t
  | [_, _] => True
  | [] => True
  | _ => False

theorem whole_of_length : ∀ (l : List UInt8), l.length % 5 = 0 ∨ l.length % 5 = 2 → Whole l
  | a :: b :: c :: d :: e :: t, h => by
    simp only [List.length_cons] at h
    exact whole_of_length t (by omega)
  | [a, b], _ => trivial
  | [], _ => trivial
  | [a], h => by simp at h
  | [a, b, c], h => by simp at h
  | [a, b, c, d], h => by simp at h

theorem digits40 {n m : Nat} (hn : n < 1099511627776) (hm : m < 1099511627776)
    (h7 : n / 34359738368 % 32 = m / 34359738368 % 32) (h6 : n / 1073741824 % 32 = m / 1073741824 % 32)
    (h5 : n / 33554432 % 32 = m / 33554432 % 32) (h4 : n / 1048576 % 32 = m / 1048576 % 32)
    (h3 : n / 32768 % 32 = m / 32768 % 32) (h2 : n / 1024 % 32 = m / 1024 % 32)
    (h1 : n / 32 % 32 = m / 32 % 32) (h0 : n % 32 = m % 32) : n = m := by
  have e1 : n % 1024 = m % 1024 := by omega
  have e2 : n % 32768 = m % 32768 := by omega
  have e3 : n % 1048576 = m % 1048576 := by omega
  have e4 : n % 33554432 = m % 33554432 := by omega
  have e5 : n % 1073741824 = m % 1073741824 := by omega
  have e6 : n % 34359738368 = m % 34359738368 := by omega
  omega

theorem fiveBits_inj : ∀ {l k : List UInt8}, Whole l → Whole k → fiveBits l = fiveBits k → l = k
  | a :: b :: c :: d :: e :: t, a' :: b' :: c' :: d' :: e' :: t', hl, hk, h => by
    simp only [fiveBits, List.cons.injEq] at h
    obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0, ht⟩ := h
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt; have := e.toNat_lt
    have := a'.toNat_lt; have := b'.toNat_lt; have := c'.toNat_lt; have := d'.toNat_lt; have := e'.toNat_lt
    have hn := digits40 (by omega) (by omega) h7 h6 h5 h4 h3 h2 h1 h0
    have ha : a = a' := UInt8.toNat_inj.mp (by omega)
    have hb : b = b' := UInt8.toNat_inj.mp (by omega)
    have hc : c = c' := UInt8.toNat_inj.mp (by omega)
    have hd : d = d' := UInt8.toNat_inj.mp (by omega)
    have he : e = e' := UInt8.toNat_inj.mp (by omega)
    rw [ha, hb, hc, hd, he, fiveBits_inj (l := t) (k := t') hl hk ht]
  | [a, b], [a', b'], _, _, h => by
    simp only [fiveBits, List.cons.injEq, and_true] at h
    obtain ⟨h3, h2, h1, h0⟩ := h
    have := a.toNat_lt; have := b.toNat_lt; have := a'.toNat_lt; have := b'.toNat_lt
    have hn := digits40 (n := (a.toNat * 256 + b.toNat) * 16) (m := (a'.toNat * 256 + b'.toNat) * 16)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3 h2 h1 h0
    have ha : a = a' := UInt8.toNat_inj.mp (by omega)
    have hb : b = b' := UInt8.toNat_inj.mp (by omega)
    rw [ha, hb]
  | [], [], _, _, _ => rfl
  | a :: b :: c :: d :: e :: t, [a', b'], _, _, h => by simp [fiveBits] at h
  | [a, b], a' :: b' :: c' :: d' :: e' :: t', _, _, h => by simp [fiveBits] at h
  | a :: b :: c :: d :: e :: t, [], _, _, h => by simp [fiveBits] at h
  | [], a :: b :: c :: d :: e :: t, _, _, h => by simp [fiveBits] at h
  | [a, b], [], _, _, h => by simp [fiveBits] at h
  | [], [a, b], _, _, h => by simp [fiveBits] at h
  | [_], _, hl, _, _ => hl.elim
  | [_, _, _], _, hl, _, _ => hl.elim
  | [_, _, _, _], _, hl, _, _ => hl.elim
  | _, [_], _, hk, _ => hk.elim
  | _, [_, _, _], _, hk, _ => hk.elim
  | _, [_, _, _, _], _, hk, _ => hk.elim

theorem segwitNet_length (net : Network) (v : Nat) (p : List UInt8) :
    (segwitCharsNet net v p).length = (fiveBits p).length + 10 := by
  cases net <;> simp [segwitCharsNet, hrpPrefix, checksumNet]

theorem segwit_length (v : Nat) (p : List UInt8) : (segwitChars v p).length = (fiveBits p).length + 10 :=
  segwitNet_length .signet v p

theorem fiveBits_length : ∀ (l : List UInt8), 8 * l.length ≤ 5 * (fiveBits l).length + 32
  | a :: b :: c :: d :: e :: t => by
    have := fiveBits_length t
    simp only [fiveBits, List.length_cons]; omega
  | [a, b] => by simp [fiveBits]
  | [] => by simp
  | [a] => by simp
  | [a, b, c] => by simp
  | [a, b, c, d] => by simp

theorem segwitNet_inj {net : Network} {v w : Nat} {p q : List UInt8} (hv : v < 32) (hw : w < 32)
    (hp : Whole p) (hq : Whole q) (h : segwitCharsNet net v p = segwitCharsNet net w q) : v = w ∧ p = q := by
  have hl : (fiveBits p).length = (fiveBits q).length := by
    have := congrArg List.length h
    rw [segwitNet_length, segwitNet_length] at this
    omega
  have hTail : (v :: fiveBits p ++ checksumNet net v (fiveBits p)).map (pick bech32Alphabet) =
      (w :: fiveBits q ++ checksumNet net w (fiveBits q)).map (pick bech32Alphabet) := by
    cases net <;> simpa [segwitCharsNet, hrpPrefix] using h
  simp only [List.map_cons, List.map_append, List.cons_append, List.cons.injEq] at hTail
  have h2 := (List.append_inj hTail.2 (by simp [hl])).1
  have h3 : (v :: fiveBits p).map (pick bech32Alphabet) = (w :: fiveBits q).map (pick bech32Alphabet) := by
    simp [hTail.1, h2]
  have h4 := map_pick_inj bech32_pick (x := v :: fiveBits p) (y := w :: fiveBits q)
    (by intro d hd; rcases List.mem_cons.mp hd with rfl | hd
        · exact hv
        · exact fiveBits_lt p d hd)
    (by intro d hd; rcases List.mem_cons.mp hd with rfl | hd
        · exact hw
        · exact fiveBits_lt q d hd) h3
  simp only [List.cons.injEq] at h4
  exact ⟨h4.1, fiveBits_inj hp hq h4.2⟩

theorem segwit_inj {v w : Nat} {p q : List UInt8} (hv : v < 32) (hw : w < 32) (hp : Whole p) (hq : Whole q)
    (h : segwitChars v p = segwitChars w q) : v = w ∧ p = q :=
  segwitNet_inj hv hw hp hq h

/-! ### Base 58 -/

/-- The number that base 58 digits stand for, lowest first. -/
def value58 : List Nat → Nat
  | [] => 0
  | d :: t => d + 58 * value58 t

theorem mulAdd_value : ∀ (ds : List Nat) (c : Nat), value58 (mulAdd ds c) = value58 ds * 256 + c
  | [], c => by
    unfold mulAdd
    split
    · rename_i h; simp only [beq_iff_eq] at h; simp [value58, h]
    · split
      · simp [value58]
      · simp only [value58]; omega
  | d :: t, c => by
    simp only [mulAdd, value58, mulAdd_value t]
    omega

theorem mulAdd_lt : ∀ {ds : List Nat} {c : Nat}, (∀ d ∈ ds, d < 58) → c < 256 → ∀ d ∈ mulAdd ds c, d < 58
  | [], c, _, hc, d, hd => by
    unfold mulAdd at hd
    split at hd
    · cases hd
    · split at hd
      · simp only [List.mem_singleton] at hd; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  | x :: t, c, hds, hc, d, hd => by
    have hx := hds x List.mem_cons_self
    simp only [mulAdd, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact mulAdd_lt (fun d hd => hds d (List.mem_cons_of_mem _ hd)) (by omega) d hd

/-- The highest digit is not zero. -/
def TopNotZero : List Nat → Prop
  | [] => True
  | [d] => d ≠ 0
  | _ :: t => TopNotZero t

theorem topNotZero_cons {d : Nat} {t : List Nat} (h : t ≠ []) : TopNotZero (d :: t) = TopNotZero t := by
  cases t with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem mulAdd_ne_nil {d : Nat} {t : List Nat} {c : Nat} : mulAdd (d :: t) c ≠ [] := by simp [mulAdd]

theorem mulAdd_top : ∀ {ds : List Nat} {c : Nat}, TopNotZero ds → TopNotZero (mulAdd ds c)
  | [], c, _ => by
    unfold mulAdd
    split
    · trivial
    · rename_i h; simp only [beq_iff_eq] at h
      split
      · exact h
      · show c / 58 ≠ 0
        omega
  | [d], c, h => by
    have hd : d ≠ 0 := h
    have ih := mulAdd_top (ds := []) (c := (d * 256 + c) / 58) trivial
    by_cases hz : mulAdd [] ((d * 256 + c) / 58) = []
    · have hv := mulAdd_value [] ((d * 256 + c) / 58)
      rw [hz] at hv
      simp only [value58] at hv
      simp only [mulAdd] at hz ⊢
      rw [hz]
      show (d * 256 + c) % 58 ≠ 0
      omega
    · simp only [mulAdd] at hz ih ⊢
      rw [topNotZero_cons hz]; exact ih
  | d :: e :: t, c, h => by
    have ih := mulAdd_top (ds := e :: t) (c := (d * 256 + c) / 58) h
    show TopNotZero ((d * 256 + c) % 58 :: mulAdd (e :: t) ((d * 256 + c) / 58))
    rw [topNotZero_cons mulAdd_ne_nil]; exact ih

theorem value58_big : ∀ {ds : List Nat}, TopNotZero ds → ds ≠ [] → 58 ^ (ds.length - 1) ≤ value58 ds
  | [], _, h => absurd rfl h
  | [d], h, _ => by
    have hd : d ≠ 0 := h
    simp only [List.length_singleton, Nat.sub_self, Nat.pow_zero, value58]; omega
  | d :: e :: t, h, _ => by
    have ih := value58_big (ds := e :: t) h (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [Nat.pow_succ]
    simp only [value58] at ih ⊢
    omega

/-- A number from its bytes, highest first, after `a`. -/
def value256 (a : Nat) : List UInt8 → Nat
  | [] => a
  | b :: t => value256 (a * 256 + b.toNat) t

theorem base58Digits_ok : ∀ (l : List UInt8) {ds : List Nat}, (∀ d ∈ ds, d < 58) → TopNotZero ds →
    value58 (base58Digits ds l) = value256 (value58 ds) l ∧ (∀ d ∈ base58Digits ds l, d < 58) ∧
    TopNotZero (base58Digits ds l)
  | [], ds, h1, h2 => ⟨rfl, h1, h2⟩
  | b :: t, ds, h1, h2 => by
    have := base58Digits_ok t (mulAdd_lt h1 b.toNat_lt) (mulAdd_top (c := b.toNat) h2)
    rw [mulAdd_value] at this
    exact this

theorem value256_inj : ∀ {l k : List UInt8} {a b : Nat}, l.length = k.length → value256 a l = value256 b k →
    a = b ∧ l = k
  | [], [], _, _, _, h => ⟨h, rfl⟩
  | x :: l, y :: k, a, b, hl, h => by
    obtain ⟨h1, h2⟩ := value256_inj (l := l) (k := k) (by simpa using hl) h
    have := x.toNat_lt; have := y.toNat_lt
    exact ⟨by omega, by rw [h2, UInt8.toNat_inj.mp (show x.toNat = y.toNat by omega)]⟩

theorem value256_lt : ∀ (l : List UInt8) (a : Nat), value256 a l < (a + 1) * 256 ^ l.length
  | [], a => by simp [value256]
  | b :: t, a => by
    have h := value256_lt t (a * 256 + b.toNat)
    have := b.toNat_lt
    have h2 : (a * 256 + b.toNat + 1) * 256 ^ t.length ≤ ((a + 1) * 256) * 256 ^ t.length :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [value256, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ t.length), ← Nat.mul_assoc]
    omega

/-- What is encoded: the version, the hash and four bytes of checksum. -/
def payload58 (v : UInt8) (h : List UInt8) : List UInt8 :=
  v :: h ++ slice (Secp.Sha256.hash (ofBytes (sha (v :: h)))) 0 4

def dropOnes : List Char → List Char
  | [] => []
  | c :: t => if c = '1' then dropOnes t else c :: t

def dropZeros : List UInt8 → List UInt8
  | [] => []
  | b :: t => if b == 0 then dropZeros t else b :: t

theorem dropOnes_leadingOnes : ∀ (l : List UInt8) (rest : List Char),
    dropOnes (leadingOnes l ++ rest) = dropOnes rest
  | [], rest => rfl
  | b :: t, rest => by
    unfold leadingOnes
    split
    · simp [dropOnes, dropOnes_leadingOnes t rest]
    · rfl

theorem pick58_ne_one {d : Nat} (hlt : d < 58) (hne : d ≠ 0) : pick base58Alphabet d ≠ '1' := by
  intro heq
  have h0 : pick base58Alphabet (0 : Fin 58) = '1' := by decide
  have hd := base58_pick ⟨d, hlt⟩ ⟨0, by decide⟩ (heq.trans h0.symm)
  simp only [Fin.mk.injEq] at hd
  exact hne hd

theorem no_leading_one_of_top : ∀ {ds : List Nat}, (∀ d ∈ ds, d < 58) → TopNotZero ds →
    ∀ t, ((ds.map (pick base58Alphabet)).reverse) ≠ '1' :: t
  | [], _, _, t, h => by simp at h
  | [d], hlt, htop, t, h => by
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons.injEq] at h
    exact pick58_ne_one (hlt d List.mem_cons_self) htop h.1
  | a :: b :: s, hlt, htop, t, h => by
    have ih := no_leading_one_of_top (ds := b :: s) (fun d hd => hlt d (List.mem_cons_of_mem _ hd)) htop
    simp only [List.map_cons, List.reverse_cons] at ih h
    cases hrev : (List.map (pick base58Alphabet) s).reverse ++ [pick base58Alphabet b] with
    | nil =>
      have := congrArg List.length hrev
      simp at this
    | cons c cs =>
      rw [hrev] at ih h
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih cs (by rw [h.1])

theorem dropOnes_of_no_leading_one {l : List Char} (h : ∀ t, l ≠ '1' :: t) : dropOnes l = l := by
  cases l with
  | nil => rfl
  | cons c t =>
    simp only [dropOnes]
    split
    · rename_i hc; exact absurd (by rw [hc]) (h t)
    · rfl

theorem dropOnes_base58Chars (v : UInt8) (p : List UInt8) :
    dropOnes (base58Chars v p) = ((base58Digits [] (payload58 v p)).map (pick base58Alphabet)).reverse := by
  obtain ⟨_, a2, a3⟩ := base58Digits_ok (payload58 v p) (ds := []) (by simp) trivial
  show dropOnes (leadingOnes (payload58 v p) ++ ((base58Digits [] (payload58 v p)).map (pick base58Alphabet)).reverse) = _
  rw [dropOnes_leadingOnes]
  exact dropOnes_of_no_leading_one (no_leading_one_of_top a2 a3)

theorem base58_inj {v w : UInt8} {p q : List UInt8} (hl : p.length = q.length)
    (h : base58Chars v p = base58Chars w q) : v = w ∧ p = q := by
  have hd := congrArg dropOnes h
  rw [dropOnes_base58Chars, dropOnes_base58Chars] at hd
  have h1 := List.reverse_inj.mp hd
  obtain ⟨a1, a2, _⟩ := base58Digits_ok (payload58 v p) (ds := []) (by simp) trivial
  obtain ⟨b1, b2, _⟩ := base58Digits_ok (payload58 w q) (ds := []) (by simp) trivial
  have h2 : base58Digits [] (payload58 v p) = base58Digits [] (payload58 w q) :=
    map_pick_inj base58_pick a2 b2 h1
  rw [h2, b1] at a1
  have h3 := (value256_inj (by simp [payload58, slice_length, hl]) a1.symm).2
  simp only [payload58, List.cons_append, List.cons.injEq] at h3
  exact ⟨h3.1, (List.append_inj h3.2 hl).1⟩

theorem leadingOnes_dropZeros_len : ∀ (l : List UInt8),
    (leadingOnes l).length + (dropZeros l).length = l.length
  | [] => rfl
  | b :: t => by
    unfold leadingOnes dropZeros
    split
    · simp only [List.length_cons]
      have := leadingOnes_dropZeros_len t
      omega
    · simp

theorem value256_dropZeros : ∀ (l : List UInt8), value256 0 l = value256 0 (dropZeros l)
  | [] => rfl
  | b :: t => by
    unfold dropZeros
    split
    · rename_i hb
      simp only [beq_iff_eq] at hb
      subst hb
      simpa [value256] using value256_dropZeros t
    · rfl

theorem base58_length {v : UInt8} {p : List UInt8} (hp : p.length = 20) : (base58Chars v p).length ≤ 35 := by
  obtain ⟨a1, _, a3⟩ := base58Digits_ok (payload58 v p) (ds := []) (by simp) trivial
  have hlen : (base58Chars v p).length =
      (leadingOnes (payload58 v p)).length + (base58Digits [] (payload58 v p)).length := by
    simp [base58Chars, payload58]
  rw [hlen]
  have hplen : (payload58 v p).length = 25 := by simp [payload58, slice_length, hp]
  have hsplit := leadingOnes_dropZeros_len (payload58 v p)
  rw [hplen] at hsplit
  by_cases hz : base58Digits [] (payload58 v p) = []
  · simp only [hz, List.length_nil]; omega
  · have hb := value58_big a3 hz
    have hu := value256_lt (dropZeros (payload58 v p)) 0
    have hv0 : value58 [] = 0 := rfl
    rw [a1, hv0, value256_dropZeros] at hb
    simp only [Nat.zero_add, Nat.one_mul] at hu
    have hlt1 : 58 ^ ((base58Digits [] (payload58 v p)).length - 1) < 256 ^ (dropZeros (payload58 v p)).length :=
      Nat.lt_of_le_of_lt hb hu
    let z := (leadingOnes (payload58 v p)).length
    let r := (dropZeros (payload58 v p)).length
    let d := (base58Digits [] (payload58 v p)).length
    have hd_pos : 1 ≤ d := by
      cases hds : base58Digits [] (payload58 v p) with
      | nil => exact absurd hds hz
      | cons _ _ => simp [d, hds]
    have hz_pos : 0 < 58 ^ z := Nat.pow_pos (by decide)
    have hpow_le : 58 ^ z ≤ 256 ^ z := Nat.pow_le_pow_left (by decide) z
    have hmul1 : 58 ^ z * 58 ^ (d - 1) < 58 ^ z * 256 ^ r :=
      Nat.mul_lt_mul_of_pos_left hlt1 hz_pos
    have hmul2 : 58 ^ z * 256 ^ r ≤ 256 ^ z * 256 ^ r :=
      Nat.mul_le_mul_right (256 ^ r) hpow_le
    have hpow25 : 256 ^ z * 256 ^ r = 256 ^ 25 := by
      rw [← Nat.pow_add, show z + r = 25 from hsplit]
    have hpow58 : 58 ^ (z + (d - 1)) = 58 ^ z * 58 ^ (d - 1) := Nat.pow_add 58 z (d - 1)
    have hlt35 : 58 ^ (z + (d - 1)) < 58 ^ 35 := by
      rw [hpow58]
      have h1 : 58 ^ z * 58 ^ (d - 1) < 256 ^ 25 := by
        rw [← hpow25]
        exact Nat.lt_of_lt_of_le hmul1 hmul2
      exact Nat.lt_trans h1 (by decide)
    have := (Nat.pow_lt_pow_iff_right (by decide)).mp hlt35
    omega

/-! ### The five kinds together -/

/-- A script with an address on `net`, by its kind: its size, its fixed bytes, and the characters. -/
inductive KindNet (net : Network) (s : ByteArray) (cs : List Char) : Prop where
  | witness (v n : Nat) (hv : v < 2) (hn : n = 20 ∨ n = 32) (size : s.size = n + 2)
      (b0 : (byteAt s 0).toNat = if v = 0 then 0 else 0x51) (b1 : (byteAt s 1).toNat = n)
      (chars : cs = segwitCharsNet net v (slice s 2 n))
  | p2pkh (size : s.size = 25) (b0 : byteAt s 0 = 0x76) (b1 : byteAt s 1 = 0xa9) (b2 : byteAt s 2 = 0x14)
      (b23 : byteAt s 23 = 0x88) (b24 : byteAt s 24 = 0xac)
      (chars : cs = base58Chars net.p2pkhVersion (slice s 3 20))
  | p2sh (size : s.size = 23) (b0 : byteAt s 0 = 0xa9) (b1 : byteAt s 1 = 0x14) (b22 : byteAt s 22 = 0x87)
      (chars : cs = base58Chars net.p2shVersion (slice s 2 20))

abbrev Kind := KindNet .signet

theorem kind_of_net {net : Network} {s : ByteArray} {cs : List Char} (h : addressCharsNet net s = some cs) :
    KindNet net s cs := by
  unfold addressCharsNet at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  split at h
  · rename_i c
    exact .witness 1 32 (by decide) (.inr rfl) c.1.1 (by rw [c.1.2]; rfl) (by rw [c.2]; rfl) (Option.some.inj h).symm
  · split at h
    · rename_i c
      exact .witness 0 32 (by decide) (.inr rfl) c.1.1 (by rw [c.1.2]; rfl) (by rw [c.2]; rfl) (Option.some.inj h).symm
    · split at h
      · rename_i c
        exact .witness 0 20 (by decide) (.inl rfl) c.1.1 (by rw [c.1.2]; rfl) (by rw [c.2]; rfl)
          (Option.some.inj h).symm
      · split at h
        · rename_i c
          exact .p2pkh c.1.1.1.1.1 c.1.1.1.1.2 c.1.1.1.2 c.1.1.2 c.1.2 c.2 (Option.some.inj h).symm
        · split at h
          · rename_i c; exact .p2sh c.1.1.1 c.1.1.2 c.1.2 c.2 (Option.some.inj h).symm
          · cases h

theorem kind_of {s : ByteArray} {cs : List Char} (h : addressChars s = some cs) : Kind s cs :=
  kind_of_net h

theorem segwitNet_long {net : Network} {v n : Nat} (s : ByteArray) (hn : n = 20 ∨ n = 32) :
    35 < (segwitCharsNet net v (slice s 2 n)).length := by
  have := fiveBits_length (slice s 2 n)
  rw [slice_length] at this
  rw [segwitNet_length]
  omega

theorem segwit_long {v n : Nat} (s : ByteArray) (hn : n = 20 ∨ n = 32) :
    35 < (segwitChars v (slice s 2 n)).length :=
  segwitNet_long s hn

theorem p2pkh_ne_p2sh (net : Network) : net.p2pkhVersion ≠ net.p2shVersion := by
  cases net <;> decide

/-- **An address names one script on every network**: two scripts that `addressOfNet net` accepts and gives the same
address are the same script. So the address on the screen says exactly which script is paid, on both signet and
mainnet. -/
theorem addressOfNet_inj {net : Network} {s t : ByteArray} {a : String}
    (hs : addressOfNet net s = some a) (ht : addressOfNet net t = some a) : s = t := by
  have chars : ∀ {u : ByteArray}, addressOfNet net u = some a → addressCharsNet net u = some a.toList := by
    intro u hu
    unfold addressOfNet at hu
    split at hu
    · rename_i cs hc
      rw [Option.some.injEq] at hu
      rw [hc, ← hu, pushChars_toList]
      simp
    · cases hu
  have whole : ∀ (u : ByteArray) (n : Nat), n = 20 ∨ n = 32 → Whole (slice u 2 n) := fun u n hn =>
    whole_of_length _ (by rw [slice_length]; omega)
  cases kind_of_net (chars hs) with
  | witness v n hv hn size b0 b1 c =>
    cases kind_of_net (chars ht) with
    | witness w m hw hm size' b0' b1' c' =>
      obtain ⟨rfl, hp⟩ := segwitNet_inj (by omega) (by omega) (whole s n hn) (whole t m hm) (c.symm.trans c')
      have hnm : n = m := by simpa [slice_length] using congrArg List.length hp
      subst hnm
      refine eq_of_byteAt (by omega) fun i hi => ?_
      by_cases h0 : i = 0
      · subst h0; exact UInt8.toNat_inj.mp (by rw [b0, b0'])
      · by_cases h1 : i = 1
        · subst h1; exact UInt8.toNat_inj.mp (by rw [b1, b1'])
        · exact slice_get hp i (by omega) (by omega)
    | p2pkh _ _ _ _ _ _ c' =>
      have := segwitNet_long (net := net) (v := v) s hn
      have := base58_length (v := net.p2pkhVersion) (slice_length t 20 3)
      rw [← c, c'] at *; omega
    | p2sh _ _ _ _ c' =>
      have := segwitNet_long (net := net) (v := v) s hn
      have := base58_length (v := net.p2shVersion) (slice_length t 20 2)
      rw [← c, c'] at *; omega
  | p2pkh size b0 b1 b2 b23 b24 c =>
    cases kind_of_net (chars ht) with
    | witness w m hw hm _ _ _ c' =>
      have := segwitNet_long (net := net) (v := w) t hm
      have := base58_length (v := net.p2pkhVersion) (slice_length s 20 3)
      rw [← c', c] at *; omega
    | p2pkh size' b0' b1' b2' b23' b24' c' =>
      have hp := (base58_inj (by simp [slice_length]) (c.symm.trans c')).2
      refine eq_of_byteAt (by omega) fun i hi => ?_
      by_cases h : 3 ≤ i ∧ i < 23
      · exact slice_get hp i h.1 h.2
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [*]
    | p2sh _ _ _ _ c' =>
      exact absurd (base58_inj (by simp [slice_length]) (c.symm.trans c')).1 (p2pkh_ne_p2sh net)
  | p2sh size b0 b1 b22 c =>
    cases kind_of_net (chars ht) with
    | witness w m hw hm _ _ _ c' =>
      have := segwitNet_long (net := net) (v := w) t hm
      have := base58_length (v := net.p2shVersion) (slice_length s 20 2)
      rw [← c', c] at *; omega
    | p2pkh _ _ _ _ _ _ c' =>
      exact absurd (base58_inj (by simp [slice_length]) (c.symm.trans c')).1 (p2pkh_ne_p2sh net).symm
    | p2sh size' b0' b1' b22' c' =>
      have hp := (base58_inj (by simp [slice_length]) (c.symm.trans c')).2
      refine eq_of_byteAt (by omega) fun i hi => ?_
      by_cases h : 2 ≤ i ∧ i < 22
      · exact slice_get hp i h.1 h.2
      · have : i = 0 ∨ i = 1 ∨ i = 22 := by omega
        rcases this with rfl | rfl | rfl <;> simp only [*]

theorem addressOf_inj {s t : ByteArray} {a : String} (hs : addressOf s = some a) (ht : addressOf t = some a) :
    s = t :=
  addressOfNet_inj hs ht

theorem witness_length : ∀ {l : List ByteArray}, allSigs64 l = true → (witnessBytes l).length = 66 * l.length
  | [], _ => rfl
  | s :: t, h => by
    simp only [allSigs64, Bool.and_eq_true, beq_iff_eq] at h
    simp only [witnessBytes, List.length_append, List.length_cons, bytes_length, h.1, witness_length h.2]
    omega

/-- The size the fee is measured against is BIP 141's virtual size of the transaction that comes out, and the
txid is the double hash of the bytes without the witness, in display order. -/
theorem finish_size_and_txid {p : Plan} {sigs : List ByteArray} {raw txid : ByteArray}
    (hf : finish p sigs = some (raw, txid)) :
    vsizeOf p = (3 * (strippedBytes p).length + raw.size + 3) / 4 ∧
    bytes txid = (sha (sha (strippedBytes p))).reverse := by
  unfold finish at hf
  split at hf
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    refine ⟨?_, by rw [← hf.2, bytes_ofBytes]⟩
    rw [← hf.1, size_ofBytes]
    simp only [vsizeOf, strippedBytes, rawBytes, List.length_append, List.length_cons, witness_length hc.2, hc.1]
    omega
  · cases hf

theorem digests_length (m : List UInt8) : ∀ (l : List Coin) (i : UInt32), (digests m i l).length = l.length
  | [], _ => rfl
  | _ :: t, i => by simp [digests, digests_length m t]

/-- One digest for each input. -/
theorem sighashes_length (p : Plan) : (sighashes p).length = p.inputs.length := digests_length _ _ _

end TxProofs
end Btc
end SiloEl2
