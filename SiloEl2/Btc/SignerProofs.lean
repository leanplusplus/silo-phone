import SiloEl2.Btc.Signer

/-! # What is proved about the signer's decisions

About `next` and `order` in `Btc/Signer.lean`, for every sequence of events. The shell changes the state only
with `next` and does only what `order` says (`Signer.happen`), so these hold of a run of it too; that the shell
does the work well (storage, signing, randomness) is not proved here. What a storage that fails does to a wallet is in
`SiloEl2/TwoSlotsProofs.lean`. Not linked into the image. -/

namespace SiloEl2.Btc.SignerProofs

/-- The state after some events, from the start. -/
def run (es : List Event) : State := es.foldl next .idle

theorem run_snoc (es : List Event) (e : Event) : run (es ++ [e]) = next (run es) e := by simp [run]

/-! ## Only Approve orders anything -/

/-- An order comes from one kind of event: Approve, with the ticket of the request that is asked, in time, on the
last page and with every page seen. It is the order of what was asked. -/
theorem order_means {s : State} {e : Event} {o : Order} (h : order s e = some o) :
    ∃ a now, s = .asked a ∧ e = .press a.ticket .approve now ∧ a.late now = false ∧ a.ready = true ∧
      a.what.order = some o := by
  unfold order at h
  split at h
  · rename_i a ticket now
    split at h
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c
      exact ⟨a, now, rfl, by rw [c.1.1], c.1.2, c.2, h⟩
    · cases h
  · cases h

/-- **Time passing, leaving, a view that does not fit, Decline, a wrong ticket, a late or an early Approve order nothing.** -/
theorem nothing_else_orders (a : Asked) :
    (∀ now, order (.asked a) (.time now) = none) ∧ order (.asked a) .leave = none ∧
    (∀ t, order (.asked a) (.cannotShow t) = none) ∧
    (∀ t now, order (.asked a) (.press t .decline now) = none) ∧
    (∀ t b now, t ≠ a.ticket → order (.asked a) (.press t b now) = none) ∧
    (∀ t b now, a.late now = true → order (.asked a) (.press t b now) = none) ∧
    (∀ t b now, a.ready = false → order (.asked a) (.press t b now) = none) := by
  refine ⟨fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩ <;>
  · intro t b now h
    cases b <;> simp [order, h]

/-- After two minutes, on leaving and on Decline the request is over, and the answer is "declined". -/
theorem ends_declined (a : Asked) :
    (∀ now, a.late now = true → next (.asked a) (.time now) = .finished a.ticket .declined) ∧
    next (.asked a) .leave = .finished a.ticket .declined ∧
    (∀ now, next (.asked a) (.press a.ticket .decline now) = .finished a.ticket .declined) ∧
    (∀ b now, a.late now = true → next (.asked a) (.press a.ticket b now) = .finished a.ticket .declined) := by
  refine ⟨fun now h => ?_, rfl, fun now => ?_, fun b now h => ?_⟩
  · simp [next, Asked.next, h]
  · simp [next, Asked.next]
  · simp [next, Asked.next, h]

/-! ## Every page was shown -/

/-- The page of request `t` that was drawn last, and of how many. -/
def lastShown (t : UInt64) (es : List Event) : Option (Nat × Nat) :=
  es.foldl (fun last e => match e with
    | .shown ticket page pages => if ticket == t then some (page, pages) else last
    | _ => last) none

/-- What the events say of a request that is being asked. -/
def Told (es : List Event) (a : Asked) : Prop :=
  ∃ before after, es = before ++ .ask a.ticket a.what a.since :: after ∧
    (∀ k < a.seen, .shown a.ticket k a.pages ∈ after) ∧
    (lastShown a.ticket after = some (a.page, a.pages) ∨ a.pages = 0)

theorem told_more {es : List Event} {a : Asked} (e : Event) (h : Told es a)
    (hs : ∀ page pages, e ≠ .shown a.ticket page pages) : Told (es ++ [e]) a := by
  obtain ⟨before, after, rfl, seen, last⟩ := h
  refine ⟨before, after ++ [e], by simp, fun k hk => List.mem_append_left _ (seen k hk), ?_⟩
  have : lastShown a.ticket (after ++ [e]) = lastShown a.ticket after := by
    simp only [lastShown, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | shown t page pages =>
      have : t ≠ a.ticket := fun h => hs page pages (by rw [h])
      simp [this]
    | _ => rfl
  rw [this]; exact last

theorem told_shown {es : List Event} {a : Asked} (page pages : Nat) (h : Told es a) :
    Told (es ++ [.shown a.ticket page pages]) (a.see page pages) := by
  obtain ⟨before, after, rfl, seen, _⟩ := h
  refine ⟨before, after ++ [.shown a.ticket page pages], by simp [Asked.see], ?_, .inl (by simp [lastShown, Asked.see])⟩
  -- the pages that counted before still do, if the layout is the same
  have old : ∀ k < (if pages == a.pages then a.seen else 0), Event.shown a.ticket k pages ∈ after := by
    intro k hk
    split at hk
    · rename_i same
      rw [beq_iff_eq.mp same]; exact seen k hk
    · omega
  intro k hk
  simp only [Asked.see] at hk ⊢
  generalize (if pages == a.pages then a.seen else 0) = seen at old hk
  split at hk
  · rename_i new
    by_cases hp : k = page
    · subst hp; simp
    · exact List.mem_append_left _ (old k (by have := beq_iff_eq.mp new; omega))
  · exact List.mem_append_left _ (old k hk)

/-- A request that is asked was made, and the pages it counts as seen were drawn after that. -/
theorem told : ∀ (n : Nat) (es : List Event), es.length = n → ∀ a, run es = .asked a → Told es a
  | 0, es, hn, a, h => by
    have : es = [] := List.length_eq_zero_iff.mp hn
    subst this; cases h
  | n + 1, es, hn, a, h => by
    obtain ⟨es', e, rfl⟩ : ∃ es' e, es = es' ++ [e] := by
      have hne : es ≠ [] := by intro h0; simp [h0] at hn
      exact ⟨es.dropLast, es.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have ih := told n es' (by simpa using hn)
    rw [run_snoc] at h
    have fresh : ∀ t w now, State.asked { ticket := t, what := w, since := now } = .asked a →
        e = .ask t w now → Told (es' ++ [e]) a := by
      intro t w now ha he
      cases ha; subst he
      exact ⟨es', [], rfl, by simp, .inr rfl⟩
    match hs : run es' with
    | .idle =>
      rw [hs] at h
      cases e <;> simp only [next] at h <;> first | exact fresh _ _ _ h rfl | cases h
    | .finished t answer =>
      rw [hs] at h
      cases e <;> simp only [next] at h <;> first | exact fresh _ _ _ h rfl | cases h | (split at h <;> cases h)
    | .working t => rw [hs] at h; cases e <;> cases h
    | .asked b =>
      rw [hs] at h
      have hb := ih b hs
      cases e with
      | shown t page pages =>
        simp only [next, Asked.next, State.asked.injEq] at h
        split at h
        · rename_i ht
          rw [beq_iff_eq.mp ht, ← h]
          exact told_shown page pages hb
        · rename_i ht
          subst h
          exact told_more _ hb (by intro p q hc; cases hc; simp at ht)
      | press t button now =>
        have : a = b := by
          simp only [next, Asked.next] at h
          repeat' split at h
          all_goals first | cases h; rfl | cases h
        subst this
        exact told_more _ hb (by intros; intro hc; cases hc)
      | time now =>
        have : a = b := by
          simp only [next, Asked.next] at h
          split at h <;> cases h
          rfl
        subst this
        exact told_more _ hb (by intros; intro hc; cases hc)
      | leave => cases h
      | cannotShow t =>
        have : a = b := by
          simp only [next, Asked.next] at h
          split at h <;> cases h
          rfl
        subst this
        exact told_more _ hb (by intros; intro hc; cases hc)
      | ask | done | read => cases h; exact told_more _ hb (by intros; intro hc; cases hc)

/-- **What is done was asked for, shown to the end and approved.** If an event orders something after the events
`es`, then it is Approve; `es` holds the request with that order; after the request every page of it was drawn;
the page drawn last is the last one; and less than two minutes have passed. -/
theorem order_was_approved {es : List Event} {e : Event} {o : Order} (h : order (run es) e = some o) :
    ∃ ticket what since now pages before after,
      e = .press ticket .approve now ∧ es = before ++ .ask ticket what since :: after ∧ what.order = some o ∧
      0 < pages ∧ (∀ k < pages, .shown ticket k pages ∈ after) ∧
      lastShown ticket after = some (pages - 1, pages) ∧ now - since < patience := by
  obtain ⟨a, now, hs, he, hl, hr, ho⟩ := order_means h
  obtain ⟨before, after, hes, seen, last⟩ := told _ es rfl a hs
  simp only [Asked.ready, Bool.and_eq_true, beq_iff_eq] at hr
  refine ⟨a.ticket, a.what, a.since, now, a.pages, before, after, he, hes, ho, by omega, ?_, ?_, ?_⟩
  · intro k hk; exact seen k (by omega)
  · rcases last with last | last
    · rw [last]; congr 2; omega
    · omega
  · simpa [Asked.late] using hl

/-- **A payment is signed only as it was shown**: the order to sign `p` comes from a request whose view is the
review of `p`, and `p`'s plan and review come out of one run of `check`. -/
theorem signed_is_shown {es : List Event} {e : Event} {p : Proposal} (h : order (run es) e = some (.sign p)) :
    ∃ ticket since before after, es = before ++ .ask ticket (.sign p) since :: after ∧
      (Ask.sign p).view = .pay p.review ∧
      ∃ request, check (outputKey p.account) request = .ok (p.plan, p.review) := by
  obtain ⟨ticket, what, since, _, _, before, after, _, hes, ho, _⟩ := order_was_approved h
  cases what <;> simp only [Ask.order, Option.some.injEq, Order.sign.injEq, reduceCtorEq] at ho
  rw [ho] at hes
  exact ⟨ticket, since, before, after, hes, rfl, p.checked⟩

/-! ## At most once -/

/-- All that is ordered from the state `s` on, in order. -/
def orders (s : State) : List Event → List Order
  | [] => []
  | e :: es => (order s e).toList ++ orders (next s e) es

def isAsk : Event → Bool
  | .ask .. => true
  | _ => false

/-- After an order the request is over for good: until there is a new one, nothing can bring it back. -/
theorem order_ends_request {s : State} {e : Event} {o : Order} (h : order s e = some o) :
    ∃ ticket, next s e = .working ticket := by
  obtain ⟨a, now, rfl, rfl, hl, hr, ho⟩ := order_means h
  exact ⟨a.ticket, by simp [next, Asked.next, hl, hr, ho]⟩

/-- How many orders a state can still give without a new request. -/
def left : State → Nat
  | .asked _ => 1
  | _ => 0

theorem left_next (s : State) (e : Event) :
    (order s e).toList.length + left (next s e) ≤ left s + (if isAsk e then 1 else 0) := by
  cases ho : order s e with
  | some o =>
    obtain ⟨t, hn⟩ := order_ends_request ho
    obtain ⟨a, _, rfl, _⟩ := order_means ho
    simp [hn, left]
  | none =>
    cases s with
    | asked a =>
      have : ∀ s, left s ≤ 1 := by intro s; cases s <;> simp [left]
      have := this (next (.asked a) e)
      simp only [Option.toList_none, List.length_nil, left] at *
      omega
    | idle => cases e <;> simp [next, left, isAsk]
    | working t => cases e <;> simp [next, left]
    | finished t answer =>
      cases e with
      | read t' => cases ht : t' == t <;> simp [next, left, ht]
      | _ => simp [next, left, isAsk]

theorem orders_bound (es : List Event) : ∀ s, (orders s es).length ≤ left s + es.countP isAsk := by
  induction es with
  | nil => intro s; simp [orders]
  | cons e es ih =>
    intro s
    have h1 := left_next s e
    have h2 := ih (next s e)
    simp only [orders, List.length_append, List.countP_cons]
    omega

/-- **At most one order for each request**, whatever happens: never more signatures than requests. -/
theorem at_most_one_each (es : List Event) : (orders .idle es).length ≤ es.countP isAsk := by
  simpa [left] using orders_bound es .idle

/-- **After an order there is no other one until a new request.** -/
theorem once {s : State} {e : Event} {o : Order} (h : order s e = some o) (es : List Event)
    (hn : es.countP isAsk = 0) : orders (next s e) es = [] := by
  obtain ⟨t, hw⟩ := order_ends_request h
  have := orders_bound es (next s e)
  rw [hw] at this ⊢
  simp only [left, hn, Nat.add_zero, Nat.le_zero] at this
  exact List.length_eq_zero_iff.mp this

/-! ## The wallet

A model, which the image does not run: the wallet that is kept, if each order is carried out as it says or not at all.
`ok` is whether the storage worked. On the phone there is a third case, a storage that does not know; and at start-up
`Signer.adopt` puts the wallet of the snapshot into the vault without asking. -/

def obey (ok : Bool) (wallet : Option ByteArray) : Option Order → Option ByteArray
  | some (.keep entropy) => if ok && wallet.isNone then some entropy else wallet
  | some .forget => if ok then none else wallet
  | _ => wallet

/-- **An order changes the wallet only after Approve on a request to create, restore or erase** (in the model `obey`),
and into what that request holds: the entropy whose words, or whose address, were shown. A wallet is never replaced by another. -/
theorem order_changes_wallet {s : State} {e : Event} {ok : Bool} {wallet : Option ByteArray}
    (h : obey ok wallet (order s e) ≠ wallet) :
    ∃ a now, s = .asked a ∧ e = .press a.ticket .approve now ∧ a.ready = true ∧
      ((∃ entropy, wallet = none ∧ obey ok wallet (order s e) = some entropy ∧
          (a.what = .create entropy ∨ ∃ address, a.what = .restore entropy address)) ∨
        (obey ok wallet (order s e) = none ∧ ∃ address, a.what = .erase address)) := by
  cases ho : order s e with
  | none => simp [ho, obey] at h
  | some o =>
    obtain ⟨a, now, hs, he, _, hr, hw⟩ := order_means ho
    refine ⟨a, now, hs, he, hr, ?_⟩
    rw [ho] at h
    cases o with
    | sign p => simp [obey] at h
    | keep entropy =>
      left
      cases wallet with
      | some w => simp [obey] at h
      | none =>
        cases ok with
        | false => simp [obey] at h
        | true =>
          refine ⟨entropy, rfl, by simp [obey], ?_⟩
          cases hq : a.what <;> rw [hq] at hw <;> simp [Ask.order] at hw
          · exact .inl (by rw [hw])
          · exact .inr ⟨_, by rw [hw]⟩
    | forget =>
      right
      cases ok with
      | false => simp [obey] at h
      | true =>
        refine ⟨by simp [obey], ?_⟩
        cases hq : a.what <;> rw [hq] at hw <;> simp [Ask.order] at hw
        exact ⟨_, rfl⟩

/-! ## One at a time -/

/-- While the person is asked, another request changes nothing. -/
theorem busy_keeps (s : State) (h : s.busy = true) (t : UInt64) (w : Ask) (now : UInt64) :
    next s (.ask t w now) = s := by
  cases s <;> first | rfl | cases h

/-- An answer that nobody read never blocks a new request. -/
theorem unread_gives_way (t : UInt64) (answer : Answer) (t' : UInt64) (w : Ask) (now : UInt64) :
    next (.finished t answer) (.ask t' w now) = .asked { ticket := t', what := w, since := now } := rfl

/-- The answer is forgotten once it is read, and only by its own ticket. -/
theorem read_once (t t' : UInt64) (answer : Answer) :
    next (.finished t answer) (.read t') = if t' == t then .idle else .finished t answer := rfl

end SiloEl2.Btc.SignerProofs
