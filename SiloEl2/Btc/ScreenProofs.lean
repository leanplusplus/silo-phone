import SiloEl2.Btc.Screen
import SiloEl2.Btc.TxProofs

/-! # What is true of every page of the vault's screen

For every view, every page and every size of screen, with no assumption about any of them:

- `lines_fit`, `keys_fit`, `nothing_overlaps`: all of it is inside the screen, can be read, and covers nothing else;
- `approve_only_on_the_last_page`, `approve_on_the_last_page`, `decline_on_every_page`, `approve_stays_apart`:
  the buttons;
- `payment_is_shown`, `sum_is_shown`, `btcText_reads_back`, `leaving_is_what_leaves`: a payment;
- `word_is_shown`, `restore_address_is_shown`, `erase_address_is_shown`: the other views.

A view that cannot be shown like this has no pages. That the views the signer makes do have pages, on the real
screens, is not proved here: `Btc/ScreenTest.lean` tries it. -/

namespace SiloEl2.Btc.ScreenProofs

open Screen

/-! ## Pages that are used have passed the check -/

theorem allFit_mem {z : Size} : ∀ {ps : List Page}, allFit z ps = true → ∀ p ∈ ps, fits z p = true
  | [], _, _, h => nomatch h
  | q :: t, ht, p, h => by
    simp only [allFit, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ht.1
    · exact allFit_mem ht.2 p h

theorem nth_mem : ∀ {ps : List Page} {i : Nat} {p : Page}, nth ps i = some p → p ∈ ps
  | [], _, _, h => nomatch h
  | q :: t, 0, p, h => by simp only [nth, Option.some.injEq] at h; exact h ▸ List.mem_cons_self
  | q :: t, i + 1, p, h => List.mem_cons_of_mem _ (nth_mem (ps := t) h)

theorem nth_eq : ∀ (ps : List Page) (i : Nat), nth ps i = ps[i]?
  | [], _ => by simp [nth]
  | _ :: _, 0 => by simp [nth]
  | _ :: t, i + 1 => by simp [nth, nth_eq t i]

/-- Every page there is comes from `makePages`, for a view that is sound, and fits. -/
theorem page_ok {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) :
    sound v = true ∧ pages v z = makePages z v 1 (bodies z v).length (bodies z v) ∧ fits z p = true := by
  have hm := nth_mem h
  unfold pages at hm ⊢
  split at hm
  · rename_i hs
    simp only at hm
    split at hm
    · rename_i hf
      exact ⟨hs, by simp [hs, hf], allFit_mem hf p hm⟩
    · cases hm
  · cases hm

/-! ## Inside the screen, readable, and nothing over anything else -/

theorem inside_iff {a b : Rect} :
    inside a b = true ↔ b.x ≤ a.x ∧ a.right ≤ b.right ∧ b.y ≤ a.y ∧ a.bottom ≤ b.bottom := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- On the screen, all of it. -/
def OnScreen (z : Size) (r : Rect) : Prop := r.x + r.w ≤ z.width ∧ r.y + r.h ≤ z.height

theorem onScreen_page {z : Size} {r : Rect} (hz : bandHeight ≤ z.height) (h : inside r (pageArea z) = true) :
    OnScreen z r := by
  simp only [inside_iff, pageArea, Rect.right, Rect.bottom] at h
  exact ⟨by omega, by omega⟩

theorem onScreen_band {z : Size} {r : Rect} (hz : bandHeight ≤ z.height) (h : inside r (bandArea z) = true) :
    OnScreen z r := by
  simp only [inside_iff, bandArea, Rect.right, Rect.bottom] at h
  exact ⟨by omega, by omega⟩

theorem allGlyphs_mem : ∀ {t : Text}, allGlyphs t = true → ∀ c ∈ t, 0x20 ≤ c ∧ c ≤ 0x7E
  | [], _, _, h => nomatch h
  | d :: t, ht, c, h => by
    simp only [allGlyphs, hasGlyph, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ht.1
    · exact allGlyphs_mem ht.2 c h

theorem bandFits_mem {a : Rect} : ∀ {ls : List Line}, bandFits a ls = true → ∀ l ∈ ls, lineFits l a = true
  | [], _, _, h => nomatch h
  | q :: t, ht, l, h => by
    simp only [bandFits, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ht.1
    · exact bandFits_mem ht.2 l h

theorem itemsFit_mem {a : Rect} : ∀ {is : List Item}, itemsFit a is = true →
    ∀ i ∈ is, inside i.rect a = true ∧ ∀ l, i = .line l → readable l = true
  | [], _, _, h => nomatch h
  | .line q :: t, ht, i, h => by
    simp only [itemsFit, lineFits, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ht.1.2, fun l hl => by cases hl; exact ht.1.1⟩
    · exact itemsFit_mem ht.2 i h
  | .rule q :: t, ht, i, h => by
    simp only [itemsFit, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨ht.1, fun l hl => by cases hl⟩
    · exact itemsFit_mem ht.2 i h

theorem keysFit_mem {a : Rect} : ∀ {ks : List Key}, keysFit a ks = true →
    ∀ k ∈ ks, lineFits (labelLine k) k.rect = true ∧ inside k.rect a = true
  | [], _, _, h => nomatch h
  | q :: t, ht, k, h => by
    simp only [keysFit, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ht.1
    · exact keysFit_mem ht.2 k h

theorem fits_parts {z : Size} {p : Page} (h : fits z p = true) :
    bandHeight ≤ z.height ∧ bandFits (bandArea z) p.band = true ∧ allApart (bandRects p.band) = true ∧
    itemsFit (pageArea z) p.items = true ∧ keysFit (pageArea z) p.keys = true ∧
    allApart (itemRects (keyRects p.keys) p.items) = true := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

/-- What it takes to read a line: glyphs for all its characters, 24 points high or more, in a colour of its own. -/
theorem readable_iff {l : Line} : readable l = true ↔
    allGlyphs l.text = true ∧ 3 ≤ l.scale ∧ l.ink ≠ l.paper := by
  simp [readable, and_assoc]

/-- Every text of every page is on the screen, whole, and can be read. -/
theorem lines_fit {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) {l : Line}
    (hl : l ∈ p.band ∨ .line l ∈ p.items) :
    OnScreen z l.rect ∧ (∀ c ∈ l.text, 0x20 ≤ c ∧ c ≤ 0x7E) ∧ 3 ≤ l.scale ∧ l.ink ≠ l.paper := by
  obtain ⟨hz, hb, _, hi, _, _⟩ := fits_parts (page_ok h).2.2
  rcases hl with hl | hl
  · have := bandFits_mem hb l hl
    simp only [lineFits, Bool.and_eq_true, readable_iff] at this
    exact ⟨onScreen_band hz this.2, allGlyphs_mem this.1.1, this.1.2⟩
  · have := itemsFit_mem hi _ hl
    have hr := readable_iff.mp (this.2 l rfl)
    exact ⟨onScreen_page hz this.1, allGlyphs_mem hr.1, hr.2⟩

/-- Every button of every page is on the screen, with its label inside it. -/
theorem keys_fit {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) {k : Key}
    (hk : k ∈ p.keys) : OnScreen z k.rect ∧ inside (labelLine k).rect k.rect = true := by
  obtain ⟨hz, _, _, _, hk', _⟩ := fits_parts (page_ok h).2.2
  have := keysFit_mem hk' k hk
  simp only [lineFits, Bool.and_eq_true] at this
  exact ⟨onScreen_page hz this.2, this.1.2⟩

theorem holds_iff {r : Rect} {x y : Nat} :
    r.holds x y = true ↔ r.x ≤ x ∧ x < r.x + r.w ∧ r.y ≤ y ∧ y < r.y + r.h := by
  simp only [Rect.holds, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact Iff.rfl

theorem apart_no_point {a b : Rect} (h : apart a b = true) (x y : Nat) :
    ¬ (a.holds x y = true ∧ b.holds x y = true) := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Rect.holds, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem apartFrom_mem {r : Rect} : ∀ {rs : List Rect}, apartFrom r rs = true → ∀ a ∈ rs, apart r a = true
  | [], _, _, h => nomatch h
  | q :: t, ht, a, h => by
    simp only [apartFrom, Bool.and_eq_true] at ht
    rcases List.mem_cons.mp h with rfl | h
    · exact ht.1
    · exact apartFrom_mem ht.2 a h

theorem allApart_pairwise : ∀ {rs : List Rect}, allApart rs = true → rs.Pairwise (apart · · = true)
  | [], _ => .nil
  | _ :: _, h => by
    simp only [allApart, Bool.and_eq_true] at h
    exact .cons (apartFrom_mem h.1) (allApart_pairwise h.2)

theorem keyRects_eq : ∀ ks : List Key, keyRects ks = ks.map (·.rect)
  | [] => rfl
  | _ :: t => by simp [keyRects, keyRects_eq t]

theorem itemRects_eq (ks : List Rect) : ∀ is : List Item, itemRects ks is = is.map Item.rect ++ ks
  | [] => rfl
  | _ :: t => by simp [itemRects, itemRects_eq ks t]

theorem bandRects_eq : ∀ ls : List Line, bandRects ls = ls.map Line.rect
  | [] => rfl
  | _ :: t => by simp [bandRects, bandRects_eq t]

/-- No two of the texts, lines and buttons of a page have a point in common, nor do two texts in the band. -/
theorem nothing_overlaps {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) :
    (p.items.map Item.rect ++ p.keys.map (·.rect)).Pairwise (apart · · = true) ∧
    (p.band.map Line.rect).Pairwise (apart · · = true) := by
  obtain ⟨_, _, hb, _, _, ha⟩ := fits_parts (page_ok h).2.2
  rw [itemRects_eq, keyRects_eq] at ha
  rw [bandRects_eq] at hb
  exact ⟨allApart_pairwise ha, allApart_pairwise hb⟩

/-! ## Buttons -/

theorem makePages_length (z : Size) (v : View) (n : Nat) : ∀ (bs : List (List Block)) (i : Nat),
    (makePages z v i n bs).length = bs.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: t, i => by simp [makePages, makePages_length z v n (b :: t) (i + 1)]

/-- Page `j` of the ones made holds body `j`, and Decline; it has Approve if it is the last, else Next. -/
theorem makePages_get {z : Size} {v : View} {n : Nat} : ∀ {bs : List (List Block)} {i j : Nat} {p : Page},
    (makePages z v i n bs)[j]? = some p →
    (∃ body, bs[j]? = some body ∧ p.items = itemsOf z body) ∧
    ∃ rest, p.keys = declineKey z v :: (if j + 1 = bs.length then approveKey z v else nextKey z) :: rest ∧
      (rest = [] ∨ rest = [backKey z])
  | [], _, _, _, h => by simp [makePages] at h
  | [body], i, j, p, h => by
    match j with
    | 0 =>
      simp only [makePages, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨⟨body, rfl, rfl⟩, _, rfl, ?_⟩
      by_cases hi : (i == 1) = true <;> simp [hi]
    | j + 1 => simp [makePages] at h
  | body :: b :: t, i, j, p, h => by
    match j with
    | 0 =>
      simp only [makePages, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨⟨body, rfl, rfl⟩, if i == 1 then [] else [backKey z], by simp, ?_⟩
      by_cases hi : (i == 1) = true <;> simp [hi]
    | j + 1 =>
      simp only [makePages, List.getElem?_cons_succ] at h
      obtain ⟨h1, h2⟩ := makePages_get h
      exact ⟨by simpa using h1, by simpa using h2⟩

/-- What page `i` of a view is. -/
theorem page_is {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) :
    (∃ body, (bodies z v)[i]? = some body ∧ p.items = itemsOf z body) ∧
    ∃ rest, p.keys = declineKey z v :: (if i + 1 = pageCount v z then approveKey z v else nextKey z) :: rest ∧
      (rest = [] ∨ rest = [backKey z]) := by
  have hp := (page_ok h).2.1
  rw [pageAt, hp, nth_eq] at h
  rw [pageCount, hp, makePages_length]
  exact makePages_get h

theorem approveKey_is (z : Size) (v : View) : (approveKey z v).button = .approve ∧ (approveKey z v).rect = approveRect z := by
  cases v <;> exact ⟨rfl, rfl⟩

theorem mem_keys {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) {k : Key}
    (hk : k ∈ p.keys) :
    k = declineKey z v ∨ (k = approveKey z v ∧ i + 1 = pageCount v z) ∨
      (k = nextKey z ∧ i + 1 ≠ pageCount v z) ∨ k = backKey z := by
  obtain ⟨_, rest, hks, hr⟩ := page_is h
  rw [hks] at hk
  rcases List.mem_cons.mp hk with hk | hk
  · exact .inl hk
  rcases List.mem_cons.mp hk with hk | hk
  · split at hk
    · exact .inr (.inl ⟨hk, by assumption⟩)
    · exact .inr (.inr (.inl ⟨hk, by assumption⟩))
  · rcases hr with rfl | rfl
    · cases hk
    · exact .inr (.inr (.inr (by simpa using hk)))

theorem decline_on_every_page {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) :
    ∃ k ∈ p.keys, k.button = .decline := by
  obtain ⟨_, rest, hks, _⟩ := page_is h
  exact ⟨declineKey z v, by simp [hks], rfl⟩

theorem approve_on_the_last_page {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p)
    (hl : i + 1 = pageCount v z) : ∃ k ∈ p.keys, k.button = .approve := by
  obtain ⟨_, rest, hks, _⟩ := page_is h
  exact ⟨approveKey z v, by simp [hks, hl], (approveKey_is z v).1⟩

theorem keyAt_mem {x y : Nat} {b : Button} : ∀ {ks : List Key}, keyAt x y ks = some b →
    ∃ k ∈ ks, k.button = b ∧ k.rect.holds x y = true
  | [], h => nomatch h
  | k :: t, h => by
    unfold keyAt at h
    split at h
    · rename_i hh
      exact ⟨k, List.mem_cons_self, by simpa using h, hh⟩
    · obtain ⟨k', hk, h'⟩ := keyAt_mem h
      exact ⟨k', List.mem_cons_of_mem _ hk, h'⟩

/-- A touch means a button only if it is on that button of that page. -/
theorem touch_is_on_the_button {v : View} {z : Size} {i x y : Nat} {b : Button} (h : buttonAt v z i x y = some b) :
    ∃ p, pageAt v z i = some p ∧ ∃ k ∈ p.keys, k.button = b ∧ k.rect.holds x y = true := by
  unfold buttonAt at h
  split at h
  · cases h
  · rename_i p hp
    exact ⟨p, hp, keyAt_mem h⟩

/-- No touch on any page but the last can be Approve. -/
theorem approve_only_on_the_last_page {v : View} {z : Size} {i x y : Nat}
    (h : buttonAt v z i x y = some .approve) : i + 1 = pageCount v z := by
  obtain ⟨p, hp, k, hk, hb, _⟩ := touch_is_on_the_button h
  rcases mem_keys hp hk with rfl | ⟨_, hl⟩ | ⟨rfl, _⟩ | rfl
  · cases hb
  · exact hl
  · cases hb
  · cases hb

/-- A place on the screen that is another button on one page is not Approve on any page: tapping twice on Next
cannot approve. -/
theorem approve_stays_apart {v : View} {z : Size} {i j x y : Nat} {b : Button}
    (h : buttonAt v z i x y = some b) (hb : b ≠ .approve) : buttonAt v z j x y ≠ some .approve := by
  intro h'
  obtain ⟨p, hp, k, hk, hkb, hh⟩ := touch_is_on_the_button h
  obtain ⟨p', hp', k', hk', hkb', hh'⟩ := touch_is_on_the_button h'
  have hr : k'.rect = approveRect z := by
    rcases mem_keys hp' hk' with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl
    · cases hkb'
    · exact (approveKey_is z v).2
    · cases hkb'
    · cases hkb'
  have hy : bandHeight ≤ k.rect.y := by
    have := (keysFit_mem (fits_parts (page_ok hp).2.2).2.2.2.2.1 k hk).2
    exact (inside_iff.mp this).2.2.1
  rw [hr] at hh'
  rw [holds_iff] at hh hh'
  simp only [approveRect] at hh'
  rcases mem_keys hp hk with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl
  · simp only [declineKey, declineRect, keyWidth, column] at hh hh'; omega
  · exact hb (hkb ▸ (approveKey_is z v).1)
  · simp only [nextKey, nextRect, bandHeight] at hh hy; omega
  · simp only [backKey, backRect, keyWidth, column] at hh hh'; omega

/-- Between Decline and Approve there are 216 points. -/
theorem wide_gap (z : Size) : (declineRect z).right + 216 = (approveRect z).x := by
  simp only [Rect.right, declineRect, approveRect, keyWidth, column]

/-! ## Amounts can be read back -/

def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- The number that the digits of a text make, whatever is between them. -/
def readNumber (acc : Nat) : Text → Nat
  | [] => acc
  | c :: t => readNumber (if isDigit c then acc * 10 + (c.toNat - 48) else acc) t

theorem readNumber_append (a b : Text) : ∀ acc, readNumber acc (a ++ b) = readNumber (readNumber acc a) b := by
  induction a with
  | nil => intro _; rfl
  | cons c t ih => intro acc; simp only [List.cons_append, readNumber, ih]

theorem digit_toNat (n : UInt64) : (48 + n % 10).toUInt8.toNat = 48 + n.toNat % 10 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]
  omega

theorem digit_isDigit (n : UInt64) : isDigit (48 + n % 10).toUInt8 = true := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, digit_toNat, UInt8.reduceToNat]
  omega

theorem readNumber_digits : ∀ (k : Nat) (n : UInt64) (rest : Text) (acc : Nat),
    readNumber acc (digits k n rest) = readNumber (acc * 10 ^ k + n.toNat % 10 ^ k) rest
  | 0, n, rest, acc => by simp [digits, Nat.mod_one]
  | k + 1, n, rest, acc => by
    rw [digits, readNumber_digits k, readNumber, digit_isDigit, ite_eq_left rfl, digit_toNat, UInt64.toNat_div,
      show UInt64.toNat 10 = 10 from rfl]
    congr 1
    have h : n.toNat % 10 ^ (k + 1) = n.toNat % 10 + 10 * (n.toNat / 10 % 10 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, Nat.mod_mul]
    rw [h, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega

theorem readNumber_trim : ∀ t : Text, readNumber 0 (trim t) = readNumber 0 t
  | [] => rfl
  | [_] => rfl
  | d :: e :: t => by
    unfold trim
    split
    · rename_i h
      rw [readNumber_trim (e :: t), eq_of_beq h]
      simp [readNumber, isDigit]
    · rfl

theorem readNumber_commas : ∀ (t : Text) (acc : Nat), readNumber acc (commas t) = readNumber acc t
  | [], _ => rfl
  | d :: t, acc => by
    unfold commas
    split
    · simp only [readNumber, readNumber_commas t, show isDigit 44 = false from rfl]
      simp
    · simp only [readNumber, readNumber_commas t]

/-- The digits of a number are the number. -/
theorem number_reads_back (n : UInt64) : readNumber 0 (number n) = n.toNat := by
  have := n.toNat_lt
  rw [number, readNumber_trim, readNumber_digits]
  simp only [readNumber, Nat.zero_mul, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

/-- A text that has no digits. -/
theorem readNumber_plain : ∀ (t : Text), t.all (fun c => !isDigit c) = true → ∀ acc, readNumber acc t = acc
  | [], _, _ => rfl
  | c :: t, h, acc => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [readNumber, h.1, readNumber_plain t (by simpa using h.2)]

theorem satsText_reads_back (n : UInt64) : readNumber 0 (satsText n) = n.toNat := by
  rw [satsText, readNumber_append, readNumber_commas, number_reads_back,
    readNumber_plain (text " sats") (by decide +kernel)]

/-- The amount in BTC, read without its point, is the amount in sats; and the point is 8 digits from the end. -/
theorem btcText_reads_back (n : UInt64) :
    readNumber 0 (btcText n) = n.toNat ∧
    ∃ whole parts, btcText n = whole ++ 46 :: parts ++ text " BTC" ∧ parts.length = 8 := by
  constructor
  · have := n.toNat_lt
    rw [btcText, readNumber_append, readNumber_plain (text " BTC") (by decide +kernel), readNumber_append,
      readNumber_trim, readNumber_digits]
    show readNumber (0 * 10 ^ 12 + (n / 100000000).toNat % 10 ^ 12) (digits 8 n []) = n.toNat
    rw [readNumber_digits]
    simp only [readNumber, UInt64.toNat_div, show UInt64.toNat 100000000 = 100000000 from rfl]
    omega
  · exact ⟨_, digits 8 n [], rfl, rfl⟩

/-- Two amounts that look the same are the same. -/
theorem btcText_inj {a b : UInt64} (h : btcText a = btcText b) : a = b :=
  UInt64.toNat_inj.mp (by rw [← (btcText_reads_back a).1, ← (btcText_reads_back b).1, h])

theorem satsText_inj {a b : UInt64} (h : satsText a = satsText b) : a = b :=
  UInt64.toNat_inj.mp (by rw [← satsText_reads_back a, ← satsText_reads_back b, h])

/-! ## What a payment's pages say -/

/-- One line of the page is this text. -/
def Shows (p : Page) (t : Text) : Prop := ∃ l, Item.line l ∈ p.items ∧ l.text = t

/-- Lines that follow each other on the page, of at most four characters each, make up this text. -/
def ShowsInGroups (p : Page) (t : Text) : Prop :=
  ∃ ls : List Line, ls.map Item.line <:+: p.items ∧ (ls.map (·.text)).flatten = t ∧ ∀ l ∈ ls, l.text.length ≤ 4

theorem stack_infix : ∀ {bs : List Block} {b : Block} (y : Nat), b ∈ bs → ∃ y', b.items y' <:+: stack y bs
  | [], _, _, h => nomatch h
  | c :: t, b, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, (List.prefix_append _ _).isInfix⟩
    · obtain ⟨y', hy⟩ := stack_infix (y + c.height) h
      exact ⟨y', hy.trans (List.suffix_append _ _).isInfix⟩

/-- A block of a page's body is on that page. -/
theorem block_infix {z : Size} {p : Page} {body : List Block} {b : Block} (hp : p.items = itemsOf z body)
    (hb : b ∈ body) : ∃ y, b.items y <:+: p.items := by
  rw [hp]
  exact stack_infix _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))

theorem groups_ok : ∀ t : Text, (groups t).flatten = t ∧ ∀ g ∈ groups t, g.length ≤ 4
  | a :: b :: c :: d :: t => by simp [groups, (groups_ok t).1]; exact (groups_ok t).2
  | [] => by simp [groups]
  | [_] => by simp [groups]
  | [_, _] => by simp [groups]
  | [_, _, _] => by simp [groups]

theorem placeGroups_lines (z : Size) (y n : Nat) : ∀ (gs : List Text) (i : Nat),
    ∃ ls : List Line, placeGroups z y n i gs = ls.map Item.line ∧ ls.map (·.text) = gs
  | [], _ => ⟨[], rfl, rfl⟩
  | g :: t, i => by
    obtain ⟨ls, h1, h2⟩ := placeGroups_lines z y n t (i + 1)
    exact ⟨_ :: ls, by rw [placeGroups, h1]; rfl, by simp [h2]⟩

/-- An address on a page is there whole. -/
theorem address_whole {z : Size} {p : Page} {body : List Block} {a : Text} (hp : p.items = itemsOf z body)
    (hb : address z a ∈ body) : ShowsInGroups p a := by
  obtain ⟨y, hy⟩ := block_infix hp hb
  obtain ⟨ls, h1, h2⟩ := placeGroups_lines z y (groups a).length (groups a) 0
  refine ⟨ls, by rw [← h1]; exact hy, by rw [h2]; exact (groups_ok a).1, fun l hl => ?_⟩
  exact (groups_ok a).2 _ (h2 ▸ List.mem_map_of_mem hl)

theorem shows_of {z : Size} {p : Page} {body : List Block} {b : Block} (hp : p.items = itemsOf z body)
    (hb : b ∈ body) {t : Text} (ht : ∀ y, ∃ l, Item.line l ∈ b.items y ∧ l.text = t) : Shows p t := by
  obtain ⟨y, hy⟩ := block_infix hp hb
  obtain ⟨l, hl, h⟩ := ht y
  exact ⟨l, hy.subset hl, h⟩

theorem amount_shown {z : Size} {p : Page} {body : List Block} {n : UInt64} (hp : p.items = itemsOf z body)
    (hb : amount z n ∈ body) : Shows p (btcText n) ∧ Shows p (satsText n ++ text ", signet") :=
  ⟨shows_of hp hb fun _ => ⟨_, List.mem_cons_self, rfl⟩,
    shows_of hp hb fun _ => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩

/-- The three lines of a row are next to each other: the name belongs to the amount. -/
theorem row_shown {z : Size} {p : Page} {body : List Block} {name : String} {n : UInt64}
    (hp : p.items = itemsOf z body) (hb : row z name n ∈ body) :
    ∃ a b c, [Item.line a, .line b, .line c] <:+: p.items ∧
      a.text = text name ∧ b.text = btcText n ∧ c.text = satsText n := by
  obtain ⟨y, hy⟩ := block_infix hp hb
  exact ⟨_, _, _, hy, rfl, rfl, rfl⟩

/-- Page `i` of a payment has payment `i`, and the last page has the sum. -/
theorem payBodies_get {z : Size} {r : Review} : ∀ {ps : List Payment} {k i : Nat} {body : List Block},
    (payBodies z r k ps)[i]? = some body →
    ∃ q, ps[i]? = some q ∧ (∀ b ∈ payment z q, b ∈ body) ∧ (i + 1 = ps.length → ∀ b ∈ sum z r, b ∈ body)
  | [], _, _, _, h => by simp [payBodies] at h
  | [q], k, i, body, h => by
    match i with
    | 0 =>
      simp only [payBodies, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨q, rfl, fun b hb => by simp [hb], fun _ b hb => by simp [hb]⟩
    | i + 1 => simp [payBodies] at h
  | q :: q' :: t, k, i, body, h => by
    match i with
    | 0 =>
      simp only [payBodies, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨q, rfl, fun b hb => List.mem_cons_of_mem _ hb, fun hl => by simp at hl⟩
    | i + 1 =>
      simp only [payBodies, List.getElem?_cons_succ] at h
      simpa using payBodies_get h

theorem payBodies_length (z : Size) (r : Review) : ∀ (ps : List Payment) (k : Nat),
    (payBodies z r k ps).length = ps.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: q :: t, k => by simp [payBodies, payBodies_length z r (q :: t) (k + 1)]

theorem pay_bodies {z : Size} {r : Review} (h : r.payments ≠ []) :
    bodies z (.pay r) = payBodies z r 1 r.payments := by
  simp only [bodies]

theorem pageCount_eq {v : View} {z : Size} {i : Nat} {p : Page} (h : pageAt v z i = some p) :
    pageCount v z = (bodies z v).length := by
  rw [pageCount, (page_ok h).2.1, makePages_length]

/-- If a payment can be shown at all, there is one page for each: page `i` has the whole address of payment `i`
and its amount, in BTC and in sats. -/
theorem payment_is_shown {r : Review} {z : Size} (h : pageCount (.pay r) z ≠ 0) {i : Nat} {q : Payment}
    (hq : r.payments[i]? = some q) :
    ∃ p, pageAt (.pay r) z i = some p ∧ ShowsInGroups p (text q.address) ∧
      Shows p (btcText q.sats) ∧ Shows p (satsText q.sats ++ text ", signet") := by
  have hne : r.payments ≠ [] := by intro h0; simp [h0] at hq
  obtain ⟨p0, h0⟩ : ∃ p0, pageAt (.pay r) z 0 = some p0 := by
    unfold pageCount at h
    unfold pageAt
    cases hp : pages (.pay r) z with
    | nil => simp [hp] at h
    | cons a t => exact ⟨a, rfl⟩
  have hlen : (pages (.pay r) z).length = r.payments.length := by
    have := pageCount_eq h0
    rwa [pay_bodies hne, payBodies_length] at this
  have hi : i < r.payments.length := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨p, hp⟩ : ∃ p, pageAt (.pay r) z i = some p := by
    rw [pageAt, nth_eq]
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨⟨body, hb, hit⟩, _⟩ := page_is hp
  rw [pay_bodies hne] at hb
  obtain ⟨q', hq', hpay, _⟩ := payBodies_get hb
  obtain rfl : q = q' := by rw [hq] at hq'; exact Option.some.inj hq'
  exact ⟨p, hp, address_whole hit (hpay _ (by simp [payment])), amount_shown hit (hpay _ (by simp [payment]))⟩

/-- The page with Approve has the fee and what leaves the wallet; the change if there is any; the number of its
address and what that means, if it is 1000 or more; the block before which it cannot arrive, if there is one; and
the warning, if the fee is high. -/
theorem sum_is_shown {r : Review} {z : Size} {i : Nat} {p : Page} (h : pageAt (.pay r) z i = some p)
    (hl : i + 1 = pageCount (.pay r) z) :
    (∃ a b c, [Item.line a, .line b, .line c] <:+: p.items ∧
      a.text = text "Fee" ∧ b.text = btcText r.feeSats ∧ c.text = satsText r.feeSats) ∧
    Shows p (btcText (leaving r)) ∧ Shows p (satsText (leaving r) ++ text ", signet") ∧
    (r.changeSats ≠ 0 → ∃ a b c, [Item.line a, .line b, .line c] <:+: p.items ∧
      a.text = text "Back to you" ∧ b.text = btcText r.changeSats ∧ c.text = satsText r.changeSats) ∧
    (r.changeSats ≠ 0 → 1000 ≤ r.changeIndex →
      Shows p (text "To your address number " ++ commas (number r.changeIndex.toUInt64)) ∧
      ∃ a b, [Item.line a, .line b] <:+: p.items ∧
        a.text = text "Other wallets may not find" ∧ b.text = text "it from your recovery words.") ∧
    (r.lockTime ≠ 0 → Shows p (text "Not before block " ++ commas (number r.lockTime.toUInt64))) ∧
    (feeIsHigh r = true → Shows p (text "High fee: over 10% of amount")) := by
  obtain ⟨⟨body, hb, hit⟩, _⟩ := page_is h
  have hsum : ∀ b ∈ sum z r, b ∈ body := by
    by_cases hne : r.payments = []
    · have hown : bodies z (.pay r) = [ownMove z r] := by simp [bodies, hne]
      rw [hown] at hb
      match i with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        exact fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
      | i + 1 => simp at hb
    · rw [pageCount_eq h, pay_bodies hne, payBodies_length] at hl
      rw [pay_bodies hne] at hb
      obtain ⟨_, _, _, hs⟩ := payBodies_get hb
      exact hs hl
  refine ⟨row_shown hit (hsum _ (by simp [sum])), ?_⟩
  have ht := amount_shown (n := leaving r) hit (hsum _ (by simp [sum]))
  refine ⟨ht.1, ht.2, fun hc => row_shown hit (hsum _ ?_), fun hc hi => ⟨?_, ?_⟩, fun hc => ?_, fun hc => ?_⟩
  · simp [sum, changeRow, hc]
  · have hb : notice z night gold (farText r.changeIndex) ∈ sum z r := by simp [sum, changeRow, changeIsFar, hc, hi]
    exact shows_of hit (hsum _ hb) fun _ => ⟨_, List.mem_cons_self, rfl⟩
  · have hb : say z 4 grey ["Other wallets may not find", "it from your recovery words."] ∈ sum z r := by
      simp [sum, changeRow, changeIsFar, hc, hi]
    obtain ⟨y, hy⟩ := block_infix hit (hsum _ hb)
    exact ⟨_, _, hy, rfl, rfl⟩
  · have hb : notice z night gold (text "Not before block " ++ commas (number r.lockTime.toUInt64)) ∈ sum z r := by
      simp [sum, warnings, hc]
    exact shows_of hit (hsum _ hb) fun _ => ⟨_, List.mem_cons_self, rfl⟩
  · have hb : notice z white red (text "High fee: over 10% of amount") ∈ sum z r := by simp [sum, warnings, hc]
    exact shows_of hit (hsum _ hb) fun _ => ⟨_, List.mem_cons_self, rfl⟩

theorem paid_small : ∀ {ps : List Payment}, paymentsOk ps = true → ps.length ≤ 4 →
    (paid ps).toNat = (ps.map (·.sats.toNat)).sum ∧ (paid ps).toNat ≤ ps.length * 2100000000000000
  | [], _, _ => ⟨rfl, by decide⟩
  | q :: t, h, hl => by
    simp only [paymentsOk, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le] at h
    have hm : Tx.maxSats.toNat = 2100000000000000 := rfl
    simp only [List.length_cons] at hl
    obtain ⟨h1, h2⟩ := paid_small h.2 (by omega)
    simp only [paid, UInt64.toNat_add, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- "Leaves your wallet" is the payments and the fee, and is what goes in minus what comes back. No addition
wraps. -/
theorem leaving_is_what_leaves {r : Review} {z : Size} (h : pageCount (.pay r) z ≠ 0) :
    (leaving r).toNat = (r.payments.map (·.sats.toNat)).sum + r.feeSats.toNat ∧
    (leaving r).toNat + r.changeSats.toNat = r.totalIn.toNat := by
  have hs : sound (.pay r) = true := by
    cases hs : sound (.pay r) with
    | true => rfl
    | false => simp [pageCount, pages, hs] at h
  simp only [sound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le] at hs
  obtain ⟨⟨⟨⟨h4, hp⟩, hf⟩, hc⟩, ht⟩ := hs
  have hm : Tx.maxSats.toNat = 2100000000000000 := rfl
  obtain ⟨h1, h2⟩ := paid_small hp h4
  have hl : (leaving r).toNat = (paid r.payments).toNat + r.feeSats.toNat := by
    rw [leaving, UInt64.toNat_add]; omega
  refine ⟨by omega, ?_⟩
  rw [← ht, UInt64.toNat_add]
  omega

/-! ## The other views -/

theorem placeWords_pair {z : Size} {y rows pitch : Nat} : ∀ {ws : List String} {k i : Nat} {w : String},
    ws[i]? = some w → ∃ a b, [Item.line a, .line b] <:+: placeWords z y rows pitch k ws ∧
      a.text = number (k + i + 1).toUInt64 ∧ b.text = text w
  | [], _, _, _, h => by simp at h
  | w' :: t, k, i, w, h => by
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, ⟨[], _, rfl⟩, rfl, rfl⟩
    | i + 1 =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨a, b, hi, ha, hb⟩ := placeWords_pair (z := z) (y := y) (rows := rows) (pitch := pitch) (k := k + 1) h
      refine ⟨a, b, hi.trans ⟨[_, _], [], by rw [List.append_nil]; rfl⟩, ?_, hb⟩
      rw [ha, show k + 1 + i + 1 = k + (i + 1) + 1 by omega]

/-- Every word is there, whole, right after its number, on the only page. -/
theorem word_is_shown {ws : List String} {fresh : Bool} {z : Size} {i : Nat} {p : Page}
    (h : pageAt (.words ws fresh) z i = some p) {j : Nat} {w : String} (hw : ws[j]? = some w) :
    ∃ a b, [Item.line a, .line b] <:+: p.items ∧ a.text = number (j + 1).toUInt64 ∧ b.text = text w := by
  obtain ⟨⟨body, hb, hit⟩, _⟩ := page_is h
  match i with
  | 0 =>
    simp only [bodies, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    obtain ⟨y, hy⟩ := block_infix (b := wordTable z ws) hit (by cases fresh <;> simp [wordsBody])
    obtain ⟨a, b, hi, ha, hb⟩ := placeWords_pair (z := z) (y := y) (rows := ws.length / 2)
      (pitch := if ws.length / 2 ≤ 6 then 128 else 92) (k := 0) hw
    exact ⟨a, b, hi.trans hy, by simpa using ha, hb⟩
  | i + 1 => simp [bodies] at hb

theorem restore_address_is_shown {n : Nat} {a : String} {z : Size} {i : Nat} {p : Page}
    (h : pageAt (.restore n a) z i = some p) : ShowsInGroups p (text a) := by
  obtain ⟨⟨body, hb, hit⟩, _⟩ := page_is h
  match i with
  | 0 =>
    simp only [bodies, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact address_whole hit (by simp [restoreBody])
  | i + 1 => simp [bodies] at hb

theorem erase_address_is_shown {a : String} {z : Size} {i : Nat} {p : Page}
    (h : pageAt (.erase a) z i = some p) : ShowsInGroups p (text a) := by
  obtain ⟨⟨body, hb, hit⟩, _⟩ := page_is h
  match i with
  | 0 =>
    simp only [bodies, List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    exact address_whole hit (by simp [eraseBody])
  | i + 1 => simp [bodies] at hb

end SiloEl2.Btc.ScreenProofs
