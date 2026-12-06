import PowerProducts.Basic
import Mathlib.Tactic

/-!
# A one-dimensional absorber (research/elegant_absorber, E5; scratch, not part of the library)

Part 1 (pure arithmetic, no products):
* `Complete l`: the list, read from the back (oldest) to the front (newest), has each entry at most
  one more than the sum of the entries before it (a *complete sequence*, e.g. `[4,4,…,4,2,1]`).
* `Reach l t`: `t` is a signed sum `Σ ±cᵢ` of the entries of `l`.
* `complete_reach`: a complete list reaches every `t` with `|t| ≤ Σ` and `t ≡ Σ (mod 2)`.
* `absorber`: complete *coins* `C` plus arbitrary further terms `D`, each at most `ΣC + 1`, reach
  every `t` with `|t| ≤ ΣC + ΣD` of the right parity. (`absorber_zero`: the target `0`.)

Part 2 (products): a *2-adic item* is a pair of lists of (base, exponent) pairs with
`prodPow lhs · 2^dl = prodPow rhs · 2^dr`; it may be flipped (sides exchanged). Its defect is
`dl − dr`. `solution_of_items2`: if the items use `1..2n` exactly once and the absolute defects
split into complete coins and terms bounded by the coin sum + 1, with even total, then some
choice of flips is a solution. Only the prime 2 appears; nothing about M3 is used.

Part 3 (binary design): every column group `(k, entries)` of the binary design (bases `k·2^i`)
with equal exponent sums on both sides is a 2-adic item (`colItem_valid`). Hence
`binary_absorber`: the 2-adic balance (D) of the binary design is automatic once the column
groups' defects contain a complete coin bank (e.g. one coin 1, one coin 2, and the L = 3
triples, each a coin 4) and their total is even.
-/

namespace PowerProducts.Absorber1D

open PowerProducts

/-! ## Part 1: complete sequences and signed sums -/

/-- Newest entry first: each entry is at most one more than the sum of the older ones. -/
def Complete : List ℕ → Prop
  | [] => True
  | c :: l => c ≤ l.sum + 1 ∧ Complete l

@[simp] theorem complete_nil : Complete [] := trivial

@[simp] theorem complete_cons {c : ℕ} {l : List ℕ} :
    Complete (c :: l) ↔ c ≤ l.sum + 1 ∧ Complete l := Iff.rfl

/-- Signed sums of a list of naturals. -/
inductive Reach : List ℕ → ℤ → Prop
  | nil : Reach [] 0
  | plus {l : List ℕ} {t : ℤ} (c : ℕ) : Reach l t → Reach (c :: l) (t + c)
  | minus {l : List ℕ} {t : ℤ} (c : ℕ) : Reach l t → Reach (c :: l) (t - c)

/-- **Complete sequences reach every target of the right size and parity.** -/
theorem complete_reach : ∀ (l : List ℕ), Complete l → ∀ t : ℤ,
    |t| ≤ (l.sum : ℤ) → Even (t + l.sum) → Reach l t
  | [], _, t, ht, _ => by
      simp at ht
      subst ht; exact Reach.nil
  | c :: l, hc, t, ht, hp => by
      obtain ⟨hcS, hl⟩ := hc
      simp only [List.sum_cons, Nat.cast_add] at ht hp
      obtain ⟨k, hk⟩ := hp
      rcases le_or_gt 0 t with h0 | h0
      · -- use `+c`
        have hrange : |t - c| ≤ (l.sum : ℤ) := by
          rw [abs_le] at ht ⊢
          constructor
          · by_contra hcon
            push Not at hcon
            have : t = 0 := by omega
            subst this
            omega
          · omega
        have := complete_reach l hl (t - c) hrange ⟨k - c, by omega⟩
        have h := Reach.plus c this
        simpa using h
      · -- use `-c`
        have hrange : |t + c| ≤ (l.sum : ℤ) := by
          rw [abs_le] at ht ⊢
          constructor
          · omega
          · by_contra hcon
            push Not at hcon
            omega
        have := complete_reach l hl (t + c) hrange ⟨k, by omega⟩
        have h := Reach.minus c this
        simpa using h

theorem reach_append : ∀ {l m : List ℕ} {t u : ℤ}, Reach l t → Reach m u → Reach (l ++ m) (t + u)
  | _, _, _, _, Reach.nil, hm => by rw [zero_add]; exact hm
  | _, _, _, u, Reach.plus c h, hm => by
      rw [show _ + _ + u = _ + u + (c : ℤ) by ring]
      exact Reach.plus c (reach_append h hm)
  | _, _, _, u, Reach.minus c h, hm => by
      rw [show _ - _ + u = _ + u - (c : ℤ) by ring]
      exact Reach.minus c (reach_append h hm)

/-- Signed sums do not depend on the order. -/
theorem Reach.perm {l l' : List ℕ} (hp : l.Perm l') : ∀ {t : ℤ}, Reach l t → Reach l' t := by
  induction hp with
  | nil => exact id
  | cons x _ ih =>
      intro t h
      cases h with
      | plus _ h => exact Reach.plus x (ih h)
      | minus _ h => exact Reach.minus x (ih h)
  | swap x y l =>
      intro t h
      cases h with
      | plus _ h =>
          cases h with
          | plus _ h => rw [show _ + (x : ℤ) + y = _ + y + x by ring]; exact Reach.plus x (Reach.plus y h)
          | minus _ h => rw [show _ - (x : ℤ) + y = _ + y - x by ring]; exact Reach.minus x (Reach.plus y h)
      | minus _ h =>
          cases h with
          | plus _ h => rw [show _ + (x : ℤ) - y = _ - y + x by ring]; exact Reach.plus x (Reach.minus y h)
          | minus _ h => rw [show _ - (x : ℤ) - y = _ - y - x by ring]; exact Reach.minus x (Reach.minus y h)
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

/-- Appending (as newer entries) terms bounded by the old sum + 1 keeps completeness. -/
theorem complete_append_of_le : ∀ (D : List ℕ) {C : List ℕ}, Complete C →
    (∀ d ∈ D, d ≤ C.sum + 1) → Complete (D ++ C)
  | [], _, hC, _ => hC
  | d :: D, C, hC, hD => by
      refine ⟨?_, complete_append_of_le D hC (fun x hx => hD x (List.mem_cons_of_mem _ hx))⟩
      have := hD d List.mem_cons_self
      show d ≤ (D ++ C).sum + 1
      rw [List.sum_append]
      omega

/-- **The one-dimensional absorber.** Coins `C` (complete) and further terms `D`, each at most
`ΣC + 1`, reach every target `t` with `|t| ≤ ΣC + ΣD` and `t ≡ ΣC + ΣD (mod 2)`. -/
theorem absorber (C D : List ℕ) (hC : Complete C) (hD : ∀ d ∈ D, d ≤ C.sum + 1) (t : ℤ)
    (ht : |t| ≤ (C.sum : ℤ) + D.sum) (hpar : Even (t + C.sum + D.sum)) : Reach (D ++ C) t := by
  apply complete_reach _ (complete_append_of_le D hC hD) t
  · simp only [List.sum_append, Nat.cast_add]; linarith
  · simp only [List.sum_append, Nat.cast_add]
    have : t + (↑D.sum + ↑C.sum) = t + ↑C.sum + ↑D.sum := by ring
    rwa [this]

/-- Target zero: only the total parity matters. -/
theorem absorber_zero (C D : List ℕ) (hC : Complete C) (hD : ∀ d ∈ D, d ≤ C.sum + 1)
    (hpar : Even (C.sum + D.sum)) : Reach (D ++ C) 0 :=
  absorber C D hC hD 0 (by rw [abs_zero]; positivity)
    (by rw [zero_add, ← Nat.cast_add]; exact (Int.even_natCast _).2 hpar)

/-- The standard coin bank: one coin 1, one coin 2, then any number of coins 4. -/
theorem complete_coins_124 (k : ℕ) : Complete (List.replicate k 4 ++ [2, 1]) := by
  apply complete_append_of_le _ (by simp [Complete])
  intro d hd
  rw [List.eq_of_mem_replicate hd]
  simp

theorem sum_coins_124 (k : ℕ) : (List.replicate k 4 ++ [2, 1]).sum = 4 * k + 3 := by
  simp [List.sum_replicate]; ring

/-! ## Part 2: 2-adic items -/

/-- A 2-adic item: `prodPow lhs · 2^dl = prodPow rhs · 2^dr` when valid. -/
structure Item2 where
  lhs : List (ℕ × ℕ)
  rhs : List (ℕ × ℕ)
  dl : ℕ
  dr : ℕ

namespace Item2

def Valid (i : Item2) : Prop := prodPow i.lhs * 2 ^ i.dl = prodPow i.rhs * 2 ^ i.dr

def flip (i : Item2) : Item2 := ⟨i.rhs, i.lhs, i.dr, i.dl⟩

/-- The (unsigned) size of the defect. -/
def size (i : Item2) : ℕ := ((i.dl : ℤ) - i.dr).natAbs

theorem Valid.flip {i : Item2} (h : i.Valid) : i.flip.Valid := h.symm

end Item2

/-- Valid items with equal total defects on both sides balance. -/
theorem balanced_of_items2 : ∀ (items : List Item2), (∀ i ∈ items, i.Valid) →
    prodPow (items.flatMap Item2.lhs) * 2 ^ (items.map Item2.dl).sum =
      prodPow (items.flatMap Item2.rhs) * 2 ^ (items.map Item2.dr).sum
  | [], _ => rfl
  | i :: items, hv => by
      have h1 := hv i List.mem_cons_self
      have h2 := balanced_of_items2 items (fun j hj => hv j (List.mem_cons_of_mem _ hj))
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, prodPow_append, pow_add]
      unfold Item2.Valid at h1
      calc prodPow i.lhs * prodPow (items.flatMap Item2.lhs) *
            (2 ^ i.dl * 2 ^ (items.map Item2.dl).sum)
          = (prodPow i.lhs * 2 ^ i.dl) *
            (prodPow (items.flatMap Item2.lhs) * 2 ^ (items.map Item2.dl).sum) := by ring
        _ = (prodPow i.rhs * 2 ^ i.dr) *
            (prodPow (items.flatMap Item2.rhs) * 2 ^ (items.map Item2.dr).sum) := by rw [h1, h2]
        _ = _ := by ring

/-- Flip-or-keep relation between item lists. -/
def FlipOf (i j : Item2) : Prop := j = i ∨ j = i.flip

/-- From a signed sum of the defect sizes to an orientation with that total defect. -/
theorem orient_of_reach : ∀ (items : List Item2) {t : ℤ}, Reach (items.map Item2.size) t →
    ∃ its : List Item2, List.Forall₂ FlipOf items its ∧
      ((its.map Item2.dl).sum : ℤ) - (its.map Item2.dr).sum = t
  | [], t, h => by
      cases h
      exact ⟨[], List.Forall₂.nil, by simp⟩
  | i :: items, t, h => by
      simp only [List.map_cons] at h
      cases h with
      | plus _ h =>
          obtain ⟨its, hf, hs⟩ := orient_of_reach items h
          by_cases hz : (i.dr : ℤ) ≤ i.dl
          · refine ⟨i :: its, List.Forall₂.cons (Or.inl rfl) hf, ?_⟩
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, Item2.size]
            rw [← hs]; omega
          · refine ⟨i.flip :: its, List.Forall₂.cons (Or.inr rfl) hf, ?_⟩
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, Item2.size, Item2.flip]
            rw [← hs]; omega
      | minus _ h =>
          obtain ⟨its, hf, hs⟩ := orient_of_reach items h
          by_cases hz : (i.dr : ℤ) ≤ i.dl
          · refine ⟨i.flip :: its, List.Forall₂.cons (Or.inr rfl) hf, ?_⟩
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, Item2.size, Item2.flip]
            rw [← hs]; omega
          · refine ⟨i :: its, List.Forall₂.cons (Or.inl rfl) hf, ?_⟩
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, Item2.size]
            rw [← hs]; omega

theorem flip_count : ∀ {items its : List Item2}, List.Forall₂ FlipOf items its → ∀ a : ℕ × ℕ,
    (its.flatMap Item2.lhs).count a + (its.flatMap Item2.rhs).count a =
      (items.flatMap Item2.lhs).count a + (items.flatMap Item2.rhs).count a
  | _, _, List.Forall₂.nil, _ => rfl
  | i :: items, j :: its, List.Forall₂.cons hij h, a => by
      have ih := flip_count h a
      simp only [List.flatMap_cons, List.count_append]
      rcases hij with rfl | rfl
      · omega
      · simp only [Item2.flip]; omega

/-- Flipping items does not change the multiset of numbers used. -/
theorem flip_perm {items its : List Item2} (h : List.Forall₂ FlipOf items its) :
    (its.flatMap Item2.lhs ++ its.flatMap Item2.rhs).Perm
      (items.flatMap Item2.lhs ++ items.flatMap Item2.rhs) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  exact flip_count h a

theorem flip_valid : ∀ {items its : List Item2}, List.Forall₂ FlipOf items its →
    (∀ i ∈ items, i.Valid) → ∀ j ∈ its, j.Valid
  | _, _, List.Forall₂.nil, _ => by simp
  | i :: items, j :: its, List.Forall₂.cons hij h, hv => by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hij with rfl | rfl
        · exact hv _ List.mem_cons_self
        · exact (hv i List.mem_cons_self).flip
      · exact flip_valid h (fun k hk => hv k (List.mem_cons_of_mem _ hk)) x hx

/-- **1-D absorber ⇒ solution.** Items (each valid, flippable) that use `1..2n` exactly once,
whose defect sizes are (up to order) complete coins `C` followed by terms `D` bounded by
`ΣC + 1`, with even total, give a solution. -/
theorem solution_of_items2 (n : ℕ) (items : List Item2) (hv : ∀ i ∈ items, i.Valid)
    (hperm : isPermOfRange
      (flattenPairs (items.flatMap Item2.lhs ++ items.flatMap Item2.rhs)) (2 * n) = true)
    (C D : List ℕ) (hCD : (items.map Item2.size).Perm (D ++ C)) (hC : Complete C)
    (hD : ∀ d ∈ D, d ≤ C.sum + 1) (hpar : Even (C.sum + D.sum)) : Nonempty (Solution n) := by
  have hr : Reach (items.map Item2.size) 0 :=
    Reach.perm hCD.symm (absorber_zero C D hC hD hpar)
  obtain ⟨its, hf, hs⟩ := orient_of_reach items hr
  have hv' := flip_valid hf hv
  have hbal := balanced_of_items2 its hv'
  have hsum : (its.map Item2.dl).sum = (its.map Item2.dr).sum := by omega
  rw [hsum] at hbal
  have heq : prodPow (its.flatMap Item2.lhs) = prodPow (its.flatMap Item2.rhs) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) hbal
  refine ⟨Solution.ofPerm n _ _ ?_ heq⟩
  exact (flattenPairs_perm (flip_perm hf)).trans (isPermOfRange_iff.mp hperm)

/-! ## Part 3: the binary design (bases `k · 2^i`) -/

/-- A column group: odd part `k` and entries `(i, e, side)`: base `k · 2^i`, exponent `e`.
(Same format as `research/elegant/Binary.lean`.) -/
abbrev Col := ℕ × List (ℕ × ℕ × Bool)

def colSide (b : Bool) (c : Col) : List (ℕ × ℕ) :=
  (c.2.filter (fun t => t.2.2 == b)).map fun t => (c.1 * 2 ^ t.1, t.2.1)

def eSum (b : Bool) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  ((es.filter (fun t => t.2.2 == b)).map fun t => t.2.1).sum

def iSumCol (b : Bool) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  ((es.filter (fun t => t.2.2 == b)).map fun t => t.1 * t.2.1).sum

/-- Column rule (Z): the group is in column 1, or its exponent sums agree. -/
def colOK (c : Col) : Prop := c.1 = 1 ∨ eSum true c.2 = eSum false c.2

theorem prodPow_colSide (b : Bool) (k : ℕ) (es : List (ℕ × ℕ × Bool)) :
    prodPow (colSide b (k, es)) = k ^ eSum b es * 2 ^ iSumCol b es := by
  induction es with
  | nil => simp [colSide, eSum, iSumCol]
  | cons t es ih =>
      obtain ⟨i, e, c⟩ := t
      by_cases h : c = b
      · subst h
        simp only [colSide, eSum, iSumCol, List.filter_cons, beq_self_eq_true, ite_true,
          List.map_cons, prodPow_cons, List.sum_cons] at ih ⊢
        rw [ih, mul_pow, pow_add, pow_add, ← pow_mul]
        ring
      · have hb : (c == b) = false := by simpa using h
        simp only [colSide, eSum, iSumCol, List.filter_cons, hb] at ih ⊢
        simpa using ih

/-- A column group as a 2-adic item: defect `iSum(false) − iSum(true)` (positions weighted). -/
def colItem (c : Col) : Item2 := ⟨colSide true c, colSide false c, iSumCol false c.2, iSumCol true c.2⟩

theorem colItem_valid (c : Col) (h : colOK c) : (colItem c).Valid := by
  obtain ⟨k, es⟩ := c
  simp only [colItem, Item2.Valid, prodPow_colSide]
  rcases h with h | h
  · simp only at h; subst h; simp only [one_pow, one_mul]; ring
  · simp only at h; rw [h]; ring

/-- **Binary absorber.** Column groups satisfying (Z), using `1..2n` exactly once, whose 2-adic
defect sizes contain a complete coin bank `C` with every other size `≤ ΣC + 1` and even total:
some choice of sides (flipping whole groups) is a solution. -/
theorem binary_absorber (n : ℕ) (cols : List Col) (hz : ∀ c ∈ cols, colOK c)
    (hperm : isPermOfRange (flattenPairs ((cols.map colItem).flatMap Item2.lhs ++
      (cols.map colItem).flatMap Item2.rhs)) (2 * n) = true)
    (C D : List ℕ) (hCD : ((cols.map colItem).map Item2.size).Perm (D ++ C)) (hC : Complete C)
    (hD : ∀ d ∈ D, d ≤ C.sum + 1) (hpar : Even (C.sum + D.sum)) : Nonempty (Solution n) := by
  refine solution_of_items2 n (cols.map colItem) ?_ hperm C D hCD hC hD hpar
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
  exact colItem_valid c (hz c hc)

/-! ## Examples: the coins of the binary design -/

/-- An L = 3 triple `(k, 2k, 4k)` with exponents `a, a + b, b` (on sides `+, −, +`) is a
column group with defect `|b − a|` (here `b = a + 4`: a coin 4). -/
example (k a : ℕ) : (colItem (k, [(0, a, true), (1, 2 * a + 4, false), (2, a + 4, true)])).size = 4 := by
  simp [colItem, Item2.size, iSumCol]; omega

theorem triple_ok (k a : ℕ) : colOK (k, [(0, a, true), (1, 2 * a + 4, false), (2, a + 4, true)]) := by
  right; simp [eSum]; ring


/-- Parity of the total defect size = parity of the total 2-weight `Σ dl + Σ dr` (it does not
depend on the orientations). For a design with (Z) it is the parity of `Σ v₂(a)·b` over all
pairs, i.e. condition (P): the product of all `a^b` is a perfect square. -/
theorem even_sizes_iff : ∀ items : List Item2,
    Even (items.map Item2.size).sum ↔ Even ((items.map Item2.dl).sum + (items.map Item2.dr).sum)
  | [] => by simp
  | i :: items => by
      have ih := even_sizes_iff items
      have hi : Even i.size ↔ Even (i.dl + i.dr) := by
        unfold Item2.size
        rw [Int.natAbs_even, ← Int.even_natCast (i.dl + i.dr), Nat.cast_add, Int.even_sub,
          Int.even_add]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.even_add, hi, ih]
      have : i.dl + (items.map Item2.dl).sum + (i.dr + (items.map Item2.dr).sum) =
          (i.dl + i.dr) + ((items.map Item2.dl).sum + (items.map Item2.dr).sum) := by ring
      rw [this]
      exact Nat.even_add.symm

/-- **Concrete binary absorber**: coins `1, 2` and `k` coins `4` (the L = 3 triples); every other
group has defect size `≤ 4k + 4`; the total is even. -/
theorem binary_absorber_124 (n k : ℕ) (cols : List Col) (hz : ∀ c ∈ cols, colOK c)
    (hperm : isPermOfRange (flattenPairs ((cols.map colItem).flatMap Item2.lhs ++
      (cols.map colItem).flatMap Item2.rhs)) (2 * n) = true)
    (D : List ℕ) (hCD : ((cols.map colItem).map Item2.size).Perm (D ++ (List.replicate k 4 ++ [2, 1])))
    (hD : ∀ d ∈ D, d ≤ 4 * k + 4) (hpar : Even (((cols.map colItem).map Item2.size).sum)) :
    Nonempty (Solution n) := by
  refine binary_absorber n cols hz hperm _ D hCD (complete_coins_124 k) ?_ ?_
  · intro d hd; rw [sum_coins_124]; exact hD d hd
  · rw [hCD.sum_eq, List.sum_append] at hpar
    rwa [Nat.add_comm]

/-- A `(1,3)`-square `{x, x+1, x+3, x+4}` placed on four consecutive positions of any column
(outer pair on one side, inner pair on the other) is a coin 1. -/
theorem sq13_coin1 (k i x : ℕ) :
    colOK (k, [(i, x + 3, false), (i + 1, x + 4, true), (i + 2, x, true), (i + 3, x + 1, false)]) ∧
    (colItem (k, [(i, x + 3, false), (i + 1, x + 4, true), (i + 2, x, true),
      (i + 3, x + 1, false)])).size = 1 := by
  refine ⟨Or.inr (by simp [eSum]; ring), ?_⟩
  simp only [colItem, Item2.size, iSumCol, List.filter]
  simp
  have : ((i * (x + 3) + (i + 3) * (x + 1) : ℕ) : ℤ) - ((i + 1) * (x + 4) + (i + 2) * x : ℕ) = -1 := by
    push_cast; ring
  rw [show (i * (x + 3) + (i + 3) * (x + 1) : ℤ) - ((i + 1) * (x + 4) + (i + 2) * x) = -1 by
    exact_mod_cast this]
  rfl

/-- A `(1,4)`-square `{x, x+1, x+4, x+5}` on four consecutive positions is a coin 2 (its other
x-independent placements give 6, 7, 9, so it is also a parity switch). -/
theorem sq14_coin2 (k i x : ℕ) :
    colOK (k, [(i, x + 4, false), (i + 1, x + 5, true), (i + 2, x, true), (i + 3, x + 1, false)]) ∧
    (colItem (k, [(i, x + 4, false), (i + 1, x + 5, true), (i + 2, x, true),
      (i + 3, x + 1, false)])).size = 2 := by
  refine ⟨Or.inr (by simp [eSum]; ring), ?_⟩
  simp only [colItem, Item2.size, iSumCol, List.filter]
  simp
  have : ((i * (x + 4) + (i + 3) * (x + 1) : ℕ) : ℤ) - ((i + 1) * (x + 5) + (i + 2) * x : ℕ) = -2 := by
    push_cast; ring
  rw [show (i * (x + 4) + (i + 3) * (x + 1) : ℤ) - ((i + 1) * (x + 5) + (i + 2) * x) = -2 by
    exact_mod_cast this]
  rfl

/-- The same `(1,4)`-square placed as a coin 7 (parity switch with `sq14_coin2`). -/
theorem sq14_coin7 (k i x : ℕ) :
    colOK (k, [(i, x + 1, false), (i + 1, x + 5, true), (i + 2, x, true), (i + 3, x + 4, false)]) ∧
    (colItem (k, [(i, x + 1, false), (i + 1, x + 5, true), (i + 2, x, true),
      (i + 3, x + 4, false)])).size = 7 := by
  refine ⟨Or.inr (by simp [eSum]; ring), ?_⟩
  simp only [colItem, Item2.size, iSumCol, List.filter]
  simp
  have : ((i * (x + 1) + (i + 3) * (x + 4) : ℕ) : ℤ) - ((i + 1) * (x + 5) + (i + 2) * x : ℕ) = 7 := by
    push_cast; ring
  rw [show (i * (x + 1) + (i + 3) * (x + 4) : ℤ) - ((i + 1) * (x + 5) + (i + 2) * x) = 7 by
    exact_mod_cast this]
  rfl

/-! ## Part 4: several independent directions (for 2-D designs such as E3's twin quad design)

If every absorbing item moves the defect along *one* fixed direction `w` (an item of size `c`
contributes `± c • w`), the problem splits into independent 1-D problems, one per direction.
(This is the opposite of M3's AB gadgets, where one item feeds two coordinates at once.) -/

/-- Signed sums of vectors `c • w` in an additive group. -/
inductive ReachV {V : Type*} [AddCommGroup V] : List (ℕ × V) → V → Prop
  | nil : ReachV [] 0
  | plus {l : List (ℕ × V)} {v : V} (c : ℕ) (w : V) : ReachV l v → ReachV ((c, w) :: l) (v + (c : ℤ) • w)
  | minus {l : List (ℕ × V)} {v : V} (c : ℕ) (w : V) : ReachV l v → ReachV ((c, w) :: l) (v - (c : ℤ) • w)

theorem reachV_of_reach {V : Type*} [AddCommGroup V] (w : V) :
    ∀ {l : List ℕ} {t : ℤ}, Reach l t → ReachV (l.map (fun c => (c, w))) (t • w)
  | _, _, Reach.nil => by simpa using ReachV.nil
  | _, _, Reach.plus c h => by
      have := ReachV.plus c w (reachV_of_reach w h)
      simpa [add_smul] using this
  | _, _, Reach.minus c h => by
      have := ReachV.minus c w (reachV_of_reach w h)
      simpa [sub_smul] using this

theorem reachV_append {V : Type*} [AddCommGroup V] :
    ∀ {l m : List (ℕ × V)} {v u : V}, ReachV l v → ReachV m u → ReachV (l ++ m) (v + u)
  | _, _, _, u, ReachV.nil, hm => by rw [zero_add]; exact hm
  | _, _, _, u, ReachV.plus c w h, hm => by
      rw [show _ + (c : ℤ) • w + u = _ + u + (c : ℤ) • w by abel]
      exact ReachV.plus c w (reachV_append h hm)
  | _, _, _, u, ReachV.minus c w h, hm => by
      rw [show _ - (c : ℤ) • w + u = _ + u - (c : ℤ) • w by abel]
      exact ReachV.minus c w (reachV_append h hm)

/-- One direction: `(w, C, D, t)` = direction, complete coins, further sizes, target coefficient. -/
def DirOK {V : Type*} (d : V × List ℕ × List ℕ × ℤ) : Prop :=
  Complete d.2.1 ∧ (∀ x ∈ d.2.2.1, x ≤ d.2.1.sum + 1) ∧
    |d.2.2.2| ≤ (d.2.1.sum : ℤ) + d.2.2.1.sum ∧ Even (d.2.2.2 + d.2.1.sum + d.2.2.1.sum)

/-- **Multi-direction absorber.** If every direction satisfies the 1-D conditions, the items of
all directions reach the target `Σ tⱼ • wⱼ` (any abelian group, e.g. `ℤ²` for the primes 2, 3). -/
theorem absorber_dirs {V : Type*} [AddCommGroup V] :
    ∀ dirs : List (V × List ℕ × List ℕ × ℤ), (∀ d ∈ dirs, DirOK d) →
      ReachV (dirs.flatMap (fun d => (d.2.2.1 ++ d.2.1).map (fun c => (c, d.1))))
        (dirs.map (fun d => d.2.2.2 • d.1)).sum
  | [], _ => by simpa using ReachV.nil
  | d :: dirs, h => by
      obtain ⟨hC, hD, ht, hp⟩ := h d List.mem_cons_self
      have h1 := reachV_of_reach d.1 (absorber d.2.1 d.2.2.1 hC hD d.2.2.2 ht hp)
      have h2 := absorber_dirs dirs (fun e he => h e (List.mem_cons_of_mem _ he))
      simpa using reachV_append h1 h2

#print axioms complete_reach
#print axioms absorber
#print axioms solution_of_items2
#print axioms binary_absorber
#print axioms binary_absorber_124
#print axioms even_sizes_iff
#print axioms sq13_coin1
#print axioms sq14_coin2
#print axioms sq14_coin7
#print axioms absorber_dirs

end PowerProducts.Absorber1D

/-! # Part 5 (research/binary_final): the conditional end-to-end theorem

Everything above this line is `Absorber1D.lean` (E5) verbatim. Below:

* `isBase`, `baseList`, `expList`: the base/exponent split of the binary design for `n`.
* family constructors (`t1A`, `t1B`, `tri`, `five`, `quad`, `six`, `cell1`, `ghost`) with their
  zero-sum identities and 2-adic defects (all LEAN);
* `complete_of_smaller`: "every defect ≤ 1 + sum of the strictly smaller defects" gives a complete
  ordering; `smaller_of_bank`: coins `1, 2`, `m` coins `4`, `t` coins `w ≤ 4m+4`, and every defect
  `≤ 4m + 4 + t·w` give that condition;
* `DesignOK` / `Obligations` and the conditional theorem `binary_solution`.
-/

namespace PowerProducts.BinaryFinal

open PowerProducts PowerProducts.Absorber1D

/-! ## The base/exponent split -/

/-- Odd part of a natural number (`oddPart 0 = 0`). -/
def oddPart (x : ℕ) : ℕ :=
  if h : x ≠ 0 ∧ x % 2 = 0 then oddPart (x / 2) else x
decreasing_by omega

/-- Bases of the binary design for `n` (`N = 2n`): every `x ≤ N` whose odd part `k` has
`4k ≤ N` (column `k` holds `k, 2k, 4k, …`), except `x = 1` when `n ≡ 2 (mod 4)`; plus the extra
base `3j` when `n ≡ 1 (mod 4)`. -/
def isBase (n j x : ℕ) : Bool :=
  (decide (4 * oddPart x ≤ 2 * n) && !(n % 4 == 2 && x == 1)) || (n % 4 == 1 && x == j * j)

def baseList (n j : ℕ) : List ℕ := (List.range' 1 (2 * n)).filter (isBase n j)

def expList (n j : ℕ) : List ℕ := (List.range' 1 (2 * n)).filter (fun x => !isBase n j x)

theorem base_exp_perm (n j : ℕ) : (baseList n j ++ expList n j).Perm (List.range' 1 (2 * n)) :=
  List.filter_append_perm _ _

/-- cells (bases) and exponents of a column group -/
def cells (c : Col) : List ℕ := c.2.map fun t => c.1 * 2 ^ t.1

def exps (c : Col) : List ℕ := c.2.map fun t => t.2.1

def itemBases (i : Item2) : List ℕ := (i.lhs ++ i.rhs).map Prod.fst

def itemExps (i : Item2) : List ℕ := (i.lhs ++ i.rhs).map Prod.snd

/-- all flippable items: the column groups and the extra items -/
def items (gs : List Col) (xs : List Item2) : List Item2 := gs.map colItem ++ xs

/-- their 2-adic defect sizes -/
def sizes (gs : List Col) (xs : List Item2) : List ℕ := (items gs xs).map Item2.size

/-! ## Bookkeeping lemmas -/

theorem flattenPairs_perm_fst_snd : ∀ ps : List (ℕ × ℕ),
    (flattenPairs ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd)
  | [] => by simp
  | (a, b) :: ps => by
      simp only [flattenPairs_cons, List.map_cons, List.cons_append]
      exact (((flattenPairs_perm_fst_snd ps).cons b).trans List.perm_middle.symm).cons a

theorem flatten_items (its : List Item2) :
    (flattenPairs (its.flatMap Item2.lhs ++ its.flatMap Item2.rhs)).Perm
      (its.flatMap itemBases ++ its.flatMap itemExps) := by
  refine (flattenPairs_perm_fst_snd _).trans ?_
  rw [List.perm_iff_count]
  intro x
  induction its with
  | nil => simp
  | cons i its ih =>
      simp only [List.flatMap_cons, List.map_append, List.count_append, itemBases,
        itemExps] at ih ⊢
      omega

theorem split_perm {α : Type*} (es : List (ℕ × ℕ × Bool)) (g : ℕ × ℕ × Bool → α) :
    ((es.filter (fun t => t.2.2 == true)).map g ++ (es.filter (fun t => t.2.2 == false)).map g).Perm
      (es.map g) := by
  have h : (fun t : ℕ × ℕ × Bool => t.2.2 == false) = (fun t => !(t.2.2 == true)) := by
    funext t; cases t.2.2 <;> rfl
  rw [h, ← List.map_append]
  exact (List.filter_append_perm _ _).map g

theorem colItem_bases (c : Col) : (itemBases (colItem c)).Perm (cells c) := by
  obtain ⟨k, es⟩ := c
  simp only [itemBases, colItem, colSide, cells, List.map_append, List.map_map]
  exact split_perm es _

theorem colItem_exps (c : Col) : (itemExps (colItem c)).Perm (exps c) := by
  obtain ⟨k, es⟩ := c
  simp only [itemExps, colItem, colSide, exps, List.map_append, List.map_map]
  exact split_perm es _

theorem flatMap_colItem_bases : ∀ gs : List Col,
    ((gs.map colItem).flatMap itemBases).Perm (gs.flatMap cells)
  | [] => by simp
  | c :: gs => by
      simpa using (colItem_bases c).append (flatMap_colItem_bases gs)

theorem flatMap_colItem_exps : ∀ gs : List Col,
    ((gs.map colItem).flatMap itemExps).Perm (gs.flatMap exps)
  | [] => by simp
  | c :: gs => by
      simpa using (colItem_exps c).append (flatMap_colItem_exps gs)

/-! ## Completeness from "each defect ≤ 1 + sum of the strictly smaller ones" -/

theorem exists_max : ∀ l : List ℕ, l ≠ [] → ∃ M ∈ l, ∀ x ∈ l, x ≤ M
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
      obtain ⟨M, hM, hle⟩ := exists_max (b :: l) (by simp)
      rcases le_total a M with h | h
      · exact ⟨M, List.mem_cons_of_mem _ hM, by
          intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · exact h
          · exact hle x hx⟩
      · exact ⟨a, by simp, by
          intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · exact le_rfl
          · exact (hle x hx).trans h⟩

theorem filter_sum_le (l : List ℕ) (p : ℕ → Bool) : (l.filter p).sum ≤ l.sum :=
  (List.filter_sublist (p := p) (l := l)).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- If every entry is at most one more than the sum of the strictly smaller entries, some
ordering of the list is complete. -/
theorem complete_of_smaller : ∀ (k : ℕ) (l : List ℕ), l.length = k →
    (∀ d ∈ l, d ≤ 1 + (l.filter (fun x => decide (x < d))).sum) →
      ∃ o : List ℕ, o.Perm l ∧ Complete o
  | 0, l, hk, _ => ⟨[], by rw [List.length_eq_zero_iff.1 hk], trivial⟩
  | k + 1, l, hk, hl => by
      have hne : l ≠ [] := by rintro rfl; simp at hk
      obtain ⟨M, hM, hle⟩ := exists_max l hne
      have hp : l.Perm (M :: l.erase M) := List.perm_cons_erase hM
      have hfil : ∀ d, d ≤ M → ((l.erase M).filter (fun x => decide (x < d))).sum =
          (l.filter (fun x => decide (x < d))).sum := by
        intro d hd
        rw [(hp.filter _).sum_eq, List.filter_cons]
        have : ¬ (M < d) := by omega
        simp [this]
      obtain ⟨o, ho, hc⟩ := complete_of_smaller k (l.erase M)
        (by have := hp.length_eq; simp at this; omega)
        (by
          intro d hd
          rw [hfil d (hle d (List.mem_of_mem_erase hd))]
          exact hl d (List.mem_of_mem_erase hd))
      refine ⟨M :: o, (ho.cons M).trans hp.symm, ?_, hc⟩
      have h1 := hl M hM
      rw [← hfil M le_rfl] at h1
      have h2 := filter_sum_le (l.erase M) (fun x => decide (x < M))
      rw [ho.sum_eq]
      omega

/-- A sub-multiset of the entries below `d` bounds their sum from below. -/
theorem sum_le_filter (l B : List ℕ) (d : ℕ)
    (hB : ∀ x ∈ B, x < d ∧ B.count x ≤ l.count x) :
    B.sum ≤ (l.filter (fun x => decide (x < d))).sum := by
  have hs : B.Subperm (l.filter (fun x => decide (x < d))) := by
    rw [List.subperm_ext_iff]
    intro x hx
    rw [List.count_filter (by simpa using (hB x hx).1)]
    exact (hB x hx).2
  obtain ⟨l', hp, hsub⟩ := hs
  rw [← hp.sum_eq]
  exact hsub.sum_le_sum (fun _ _ => Nat.zero_le _)

/-- **Coin bank ⇒ completeness condition.** Defects `1`, `2`, at least `m` defects `4`, at least
`t` defects `w` with `4 < w ≤ 4m+4`, and every defect `≤ 4m + 4 + t·w`. -/
theorem smaller_of_bank (l : List ℕ) (m t w : ℕ) (h1 : 1 ∈ l) (h2 : 2 ∈ l)
    (h4 : m ≤ l.count 4) (hw : t ≤ l.count w) (hw4 : 4 < w) (hwm : w ≤ 4 * m + 4)
    (hmax : ∀ d ∈ l, d ≤ 4 * m + 4 + t * w) :
    ∀ d ∈ l, d ≤ 1 + (l.filter (fun x => decide (x < d))).sum := by
  have c1 : 1 ≤ l.count 1 := List.count_pos_iff.2 h1
  have c2 : 1 ≤ l.count 2 := List.count_pos_iff.2 h2
  intro d hd
  by_cases hd1 : d ≤ 1
  · omega
  by_cases hd2 : d = 2
  · have := sum_le_filter l [1] d (by intro x hx; simp at hx; subst hx; refine ⟨by omega, ?_⟩; simpa using c1)
    simp at this; omega
  by_cases hd4 : d ≤ 4
  · have := sum_le_filter l [1, 2] d (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, by simpa using c1⟩
      · exact ⟨by omega, by simpa using c2⟩)
    simp at this; omega
  by_cases hdw : d ≤ w
  · have := sum_le_filter l ([1, 2] ++ List.replicate m 4) d (by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
      rcases hx with (rfl | rfl | h) | ⟨-, rfl⟩
      · refine ⟨by omega, ?_⟩; simp [List.count_replicate]; (try split_ifs) <;> first | assumption | omega
      · refine ⟨by omega, ?_⟩; simp [List.count_replicate]; (try split_ifs) <;> first | assumption | omega
      · simp at h
      · refine ⟨by omega, ?_⟩; simp [List.count_replicate]; (try split_ifs) <;> first | assumption | omega)
    simp [List.sum_replicate] at this
    have := hmax d hd
    omega
  · have := sum_le_filter l ([1, 2] ++ List.replicate m 4 ++ List.replicate t w) d (by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
      rcases hx with ((rfl | rfl | h) | ⟨-, rfl⟩) | ⟨-, rfl⟩
      · refine ⟨by omega, ?_⟩; simp [List.count_replicate]; (try split_ifs) <;> first | assumption | omega
      · refine ⟨by omega, ?_⟩; simp [List.count_replicate]; (try split_ifs) <;> first | assumption | omega
      · simp at h
      · refine ⟨by omega, ?_⟩; simp [List.count_replicate]; (try split_ifs) <;> first | assumption | omega
      · refine ⟨by omega, ?_⟩
        have a1 : (1 == x) = false := by simp; omega
        have a2 : (2 == x) = false := by simp; omega
        have a4 : (4 == x) = false := by simp; omega
        simp [List.count_replicate, List.count_cons, a1, a2, a4]
        exact hw)
    simp [List.sum_replicate] at this
    have := hmax d hd
    omega

/-! ## Family constructors: zero-sum identities (Z) and defects (all positions `i` arbitrary) -/

/-- `T1 = {3a | a, 2a}` in the order `(a, 3a, 2a)`: defect `a`. -/
def t1A (k i a : ℕ) : Col := (k, [(i, a, false), (i + 1, 3 * a, true), (i + 2, 2 * a, false)])

/-- the same triple in the order `(a, 2a, 3a)`: defect `4a` (the parity switch). -/
def t1B (k i a : ℕ) : Col := (k, [(i, a, false), (i + 1, 2 * a, false), (i + 2, 3 * a, true)])

/-- `T2 = {s + s' | s, s'}`, `s' = s + u`, in the order `(s, s+s', s')`: defect `u`. -/
def tri (k i s u : ℕ) : Col := (k, [(i, s, false), (i + 1, 2 * s + u, true), (i + 2, s + u, false)])

/-- `F = {y, y+4 | x, x+2, 2(y−x)+2}`, `y = x + u`, in the order `(x, y, v, y+4, x+2)`: defect 0. -/
def five (k i x u : ℕ) : Col :=
  (k, [(i, x, false), (i + 1, x + u, true), (i + 2, 2 * u + 2, false), (i + 3, x + u + 4, true),
    (i + 4, x + 2, false)])

/-- Quad from the dominoes `(p, p+d)`, `(p+w, p+w+d)`, order `(p+d, p, p+w+d, p+w)`:
defect `|w − 2d|` (a block quad, `w = 4d`, has defect `2d`). -/
def quad (k i p d w : ℕ) : Col :=
  (k, [(i, p + d, false), (i + 1, p, true), (i + 2, p + w + d, true), (i + 3, p + w, false)])

/-- 6-group `{a+2, b+2, c | a, b, c+4}` (two D2, one D4), order `(a+2, a, b, b+2, c+4, c)`:
defect `|a − b − c + 10|`. -/
def six (k i a b c : ℕ) : Col :=
  (k, [(i, a + 2, true), (i + 1, a, false), (i + 2, b, false), (i + 3, b + 2, true),
    (i + 4, c + 4, false), (i + 5, c, true)])

/-- a single junk cell of column 1 (base `2^i`, exponent `e`): defect `i·e`. -/
def cell1 (i e : ℕ) : Col := (1, [(i, e, true)])

/-- integer defect of a column group -/
def defect (c : Col) : ℤ := (iSumCol false c.2 : ℤ) - iSumCol true c.2

theorem size_eq (c : Col) : (colItem c).size = (defect c).natAbs := rfl

theorem t1A_ok (k i a : ℕ) : colOK (t1A k i a) ∧ defect (t1A k i a) = a := by
  refine ⟨Or.inr (by simp [t1A, eSum]; ring), ?_⟩
  simp [t1A, defect, iSumCol]; push_cast; ring

theorem t1B_ok (k i a : ℕ) : colOK (t1B k i a) ∧ defect (t1B k i a) = -(4 * a) := by
  refine ⟨Or.inr (by simp [t1B, eSum]; ring), ?_⟩
  simp [t1B, defect, iSumCol]; push_cast; ring

theorem tri_ok (k i s u : ℕ) : colOK (tri k i s u) ∧ defect (tri k i s u) = u := by
  refine ⟨Or.inr (by simp [tri, eSum]; ring), ?_⟩
  simp [tri, defect, iSumCol]; push_cast; ring

theorem five_ok (k i x u : ℕ) : colOK (five k i x u) ∧ defect (five k i x u) = 0 := by
  refine ⟨Or.inr (by simp [five, eSum]; ring), ?_⟩
  simp [five, defect, iSumCol]; push_cast; ring

/-- The five in the order `(x+2, y, v, y+4, x)`: defect `−8` identically (a coin 8). -/
def five8 (k i x u : ℕ) : Col :=
  (k, [(i, x + 2, false), (i + 1, x + u, true), (i + 2, 2 * u + 2, false), (i + 3, x + u + 4, true),
    (i + 4, x, false)])

theorem five8_ok (k i x u : ℕ) : colOK (five8 k i x u) ∧ defect (five8 k i x u) = -8 := by
  refine ⟨Or.inr (by simp [five8, eSum]; ring), ?_⟩
  simp [five8, defect, iSumCol]; push_cast; ring

theorem quad_ok (k i p d w : ℕ) :
    colOK (quad k i p d w) ∧ defect (quad k i p d w) = (w : ℤ) - 2 * d := by
  refine ⟨Or.inr (by simp [quad, eSum]; ring), ?_⟩
  simp [quad, defect, iSumCol]; push_cast; ring

theorem six_ok (k i a b c : ℕ) :
    colOK (six k i a b c) ∧ defect (six k i a b c) = (a : ℤ) - b - c + 10 := by
  refine ⟨Or.inr (by simp [six, eSum]; ring), ?_⟩
  simp [six, defect, iSumCol]; push_cast; ring

theorem cell1_ok (i e : ℕ) : colOK (cell1 i e) ∧ defect (cell1 i e) = -((i * e : ℕ) : ℤ) := by
  refine ⟨Or.inl rfl, ?_⟩
  simp [cell1, defect, iSumCol]

/-- The coins of E5 in this language: `sq13_coin1` (`{x, x+1, x+3, x+4}`, defect 1) and
`sq14_coin2` (`{x, x+1, x+4, x+5}`, defect 2), proven in Part 3 above. -/
example (k i x : ℕ) : (colItem (k, [(i, x + 3, false), (i + 1, x + 4, true), (i + 2, x, true),
    (i + 3, x + 1, false)])).size = 1 := (sq13_coin1 k i x).2

/-! ## The extra base `3j` for `n ≡ 1 (mod 4)` (ghost item) -/

/-- Extra pair `(3j, e)` on the left together with a column-`j` group and a column-`3` group
whose right sums exceed their left sums by `e`. -/
def ghost (j e : ℕ) (cj c3 : Col) : Item2 :=
  ⟨colSide true cj ++ colSide true c3 ++ [(3 * j, e)], colSide false cj ++ colSide false c3,
    iSumCol false cj.2 + iSumCol false c3.2, iSumCol true cj.2 + iSumCol true c3.2⟩

theorem ghost_valid (j e : ℕ) (esj es3 : List (ℕ × ℕ × Bool))
    (hj : eSum true esj + e = eSum false esj) (h3 : eSum true es3 + e = eSum false es3) :
    (ghost j e (j, esj) (3, es3)).Valid := by
  simp only [ghost, Item2.Valid, prodPow_append, prodPow_colSide, prodPow_singleton]
  rw [← hj, ← h3]
  ring

/-- E1's ghost: column `j` gets `(e+6 | e+2, e+4)`, column 3 (cells 3, 6, 12) gets
`(e+18 | e+8, e+10)`, and the extra base `3j` carries `e`. -/
theorem e1_ghost_valid (j e : ℕ) :
    (ghost j e (j, [(0, e + 6, true), (1, e + 2, false), (2, e + 4, false)])
      (3, [(0, e + 8, false), (1, e + 10, false), (2, e + 18, true)])).Valid :=
  ghost_valid j e _ _ (by simp [eSum]; ring) (by simp [eSum]; ring)

/-! ## Obligations and the conditional theorem -/

/-- The obligations for one design: column groups `gs`, extra items `xs` (the ghost), the
extra-base parameter `j`, and a coin bank `(m, t, w)`. -/
structure DesignOK (n j : ℕ) (gs : List Col) (xs : List Item2) : Prop where
  /-- (Z) every column group is zero-sum (or lies in column 1) -/
  zeroSum : ∀ c ∈ gs, colOK c
  /-- the extra items are balanced up to their 2-adic defect -/
  extraValid : ∀ i ∈ xs, i.Valid
  /-- (T) the groups tile the columns: their cells are exactly the bases -/
  tiling : (gs.flatMap cells ++ xs.flatMap itemBases).Perm (baseList n j)
  /-- (E) the groups' exponents are exactly the non-bases -/
  cover : (gs.flatMap exps ++ xs.flatMap itemExps).Perm (expList n j)
  /-- (C) completeness: every defect is at most one more than the sum of the strictly smaller
  defects (see `smaller_of_bank` and, in `ComposePart.lean`, `smaller_of_levels`) -/
  smaller : ∀ d ∈ sizes gs xs, d ≤ 1 + ((sizes gs xs).filter (fun x => decide (x < d))).sum
  /-- (P) the total defect is even -/
  parity : Even (sizes gs xs).sum

/-- The obligations for `n`. -/
def Obligations (n : ℕ) : Prop :=
  ∃ (j : ℕ) (gs : List Col) (xs : List Item2), DesignOK n j gs xs

/-- **Conditional end-to-end theorem.** A design meeting the obligations yields a solution. -/
theorem binary_solution (n : ℕ) (H : Obligations n) : Nonempty (Solution n) := by
  obtain ⟨j, gs, xs, h⟩ := H
  obtain ⟨o, ho, hc⟩ := complete_of_smaller _ _ rfl h.smaller
  refine solution_of_items2 n (items gs xs) ?_ ?_ o [] ?_ hc (by simp) ?_
  · intro i hi
    simp only [items, List.mem_append, List.mem_map] at hi
    rcases hi with ⟨c, hc, rfl⟩ | hi
    · exact colItem_valid c (h.zeroSum c hc)
    · exact h.extraValid i hi
  · rw [isPermOfRange_iff]
    refine (flatten_items _).trans ?_
    simp only [items, List.flatMap_append]
    refine (((flatMap_colItem_bases gs).append (List.Perm.refl _)).append
      ((flatMap_colItem_exps gs).append (List.Perm.refl _))).trans ?_
    exact (h.tiling.append h.cover).trans (base_exp_perm n j)
  · simpa [sizes] using ho.symm
  · rw [List.sum_nil, Nat.add_zero, ho.sum_eq]
    exact h.parity

end PowerProducts.BinaryFinal

#print axioms PowerProducts.BinaryFinal.binary_solution
#print axioms PowerProducts.BinaryFinal.e1_ghost_valid
#print axioms PowerProducts.BinaryFinal.t1A_ok
#print axioms PowerProducts.BinaryFinal.t1B_ok
#print axioms PowerProducts.BinaryFinal.tri_ok
#print axioms PowerProducts.BinaryFinal.five_ok
#print axioms PowerProducts.BinaryFinal.five8_ok
#print axioms PowerProducts.BinaryFinal.quad_ok
#print axioms PowerProducts.BinaryFinal.six_ok
#print axioms PowerProducts.BinaryFinal.cell1_ok
