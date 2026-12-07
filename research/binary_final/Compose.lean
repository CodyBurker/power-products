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

/-!
# Binary design: the obligations interface (research/binary_final)

FROZEN INTERFACE (2026-12-06). Agents proving an obligation copy the `Defs` section verbatim
into their own file (research files cannot import each other) and prove the named `Prop`.
Do not edit the definitions; propose changes in HANDOFF.md.

Picture. `N = 2n`. Column `k` (odd, `3 ≤ k`, `4k ≤ N`) holds the bases `k, 2k, …, k·2^(L_k − 1)`,
`L_k = colLen n k`; column 1 holds `1, 2, …, 2^(L₁−1)` (without `1` when `n ≡ 2 mod 4`). The
exponents are the other numbers, `expList n j`. A `Layout` puts a list of signed groups
(exponent, side) on each column, consecutively; column 1 gets single junk cells. When
`n ≡ 1 (mod 4)` the number `j·j` is an extra base (interface v2, square gadget of L2): it carries
exponent `e` on the left and the base `j` (cell 0 of column `j`) carries `2e` on the right,
`(j²)^e = j^(2e)`, defect 0; the other groups of column `j` start at position 1.

Obligations (see HANDOFF.md for owners/status):
* `O1_baseEnum`  (pure arithmetic, construction-independent): column cells enumerate the bases.
* `O2_exactCover` (generic list lemma): pieces with membership predicates, pairwise disjoint and
  covering, concatenate to a permutation of the target.
* `LayoutOK n L`  (construction-specific, one per construction): fields
  `len` (counting), `ghost` (arithmetic, square gadget), `zero` (identities), `cover` (exact cover of the
  exponents), `bank1`/`bank2`/`bank4`/`lvDistinct`/`bankLv`/`chain`/`maxBound` (absorber
  hypotheses, interface v3: a chain of coin levels), `parity` (absorber hypothesis).
* `Composition` (proved by the interface owner): `O1_baseEnum → ∀ n L, LayoutOK n L → Solution n`.
* `E1Layout` (to be defined) + `∀ n ≥ n0, LayoutOK n (e1Layout n)`: split per field.
-/

namespace PowerProducts.BinaryObligations

open PowerProducts

/-! ## Defs (frozen) -/

/-- Odd part of a natural number (`oddPart 0 = 0`). -/
def oddPart (x : ℕ) : ℕ :=
  if h : x ≠ 0 ∧ x % 2 = 0 then oddPart (x / 2) else x
decreasing_by omega

/-- Base predicate for `n` with extra-base parameter `j` (used only when `n ≡ 1 mod 4`). -/
def isBase (n j x : ℕ) : Bool :=
  (decide (4 * oddPart x ≤ 2 * n) && !(n % 4 == 2 && x == 1)) || (n % 4 == 1 && x == j * j)

/-- the exponents: `1..2n` minus the bases -/
def expList (n j : ℕ) : List ℕ := (List.range' 1 (2 * n)).filter (fun x => !isBase n j x)

/-- odd `k` with `3 ≤ k` and `4k ≤ 2n`, increasing -/
def colKeys (n : ℕ) : List ℕ :=
  (List.range (n / 2 + 1)).filter (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)

/-- number of `i` with `k·2^i ≤ 2n` (for `k ≥ 1`) -/
def colLen (n k : ℕ) : ℕ := Nat.log 2 (2 * n / k) + 1

/-- first used position of column 1: base `1` is an exponent when `n ≡ 2 (mod 4)` -/
def start1 (n : ℕ) : ℕ := if n % 4 = 2 then 1 else 0

/-- a signed group: (exponent, side), `true` = left-hand side -/
abbrev SignedGroup := List (ℕ × Bool)

def lhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => t.2)).map Prod.fst).sum

def rhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => !t.2)).map Prod.fst).sum

/-- (Z) for one group -/
def ZeroSum (g : SignedGroup) : Prop := lhsSum g = rhsSum g

/-- 2-adic defect of `g` placed on positions `s, s+1, …`: `Σ_right pos·e − Σ_left pos·e` -/
def defectAt : ℕ → SignedGroup → ℤ
  | _, [] => 0
  | s, (e, b) :: g => (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)) + defectAt (s + 1) g

/-- local defect (position 0); for a zero-sum group it does not depend on the start -/
def gDefect (g : SignedGroup) : ℤ := defectAt 0 g

/-- sizes `pos·e` of single junk cells on positions `s, s+1, …` -/
def junkSizes : ℕ → List ℕ → List ℕ
  | _, [] => []
  | s, e :: l => s * e :: junkSizes (s + 1) l

/-- A layout of the binary design for one `n`. -/
structure Layout where
  /-- groups of column `k` (for `k ∈ colKeys n`), in position order -/
  groups : ℕ → List SignedGroup
  /-- exponents of column 1, in position order from `start1 n` -/
  junk : List ℕ
  /-- root of the extra base `j·j` (used only when `n % 4 = 1`) -/
  j : ℕ
  /-- exponent of `j·j`; the base `j` (cell 0 of column `j`) gets `2e` on the other side -/
  e : ℕ

/-- first free position of column `k` (after the square gadget's cell) -/
def colStart (n : ℕ) (L : Layout) (k : ℕ) : ℕ := if n % 4 = 1 ∧ k = L.j then 1 else 0

/-- all exponents used by the layout -/
def layoutExps (n : ℕ) (L : Layout) : List ℕ :=
  (colKeys n).flatMap (fun k => ((L.groups k).flatMap id).map Prod.fst) ++ L.junk ++
    (if n % 4 = 1 then [L.e, 2 * L.e] else [])

/-- the defect sizes of all flippable items: groups, junk cells (the square gadget has defect 0) -/
def layoutSizes (n : ℕ) (L : Layout) : List ℕ :=
  (colKeys n).flatMap (fun k => (L.groups k).map (fun g => (gDefect g).natAbs)) ++
    junkSizes (start1 n) L.junk

/-- Coin levels `(count, value)`: each value exceeds 4 and is at most the running bank `S`
(initially `4m + 4`), which then grows by `count · value`. -/
def LevelChain : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | S, (c, w) :: l => 4 < w ∧ w ≤ S ∧ LevelChain (S + c * w) l

/-- `Σ count · value` over the levels -/
def levelTotal (levels : List (ℕ × ℕ)) : ℕ := (levels.map (fun p => p.1 * p.2)).sum

/-! ## Construction-independent obligations -/

/-- **O1** (pure arithmetic). The cells `k·2^i` (`k ∈ colKeys n`, `i < colLen n k`) and the
powers `2^i` (`i < colLen n 1`) enumerate exactly the `x ∈ [1, 2n]` with `4·oddPart x ≤ 2n`. -/
def O1_baseEnum : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((colKeys n).flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) ++
      (List.range (colLen n 1)).map (fun i => 2 ^ i)).Perm
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)))

/-- **O2** (generic list lemma). Pieces `(l, p)`: each `l` is nodup with membership `p`; the
`p` are pairwise disjoint; every target element satisfies some `p`, and every `p`-element is in
the target. Then the concatenation is a permutation of the (nodup) target. -/
def O2_exactCover : Prop :=
  ∀ (pieces : List (List ℕ × (ℕ → Bool))) (target : List ℕ), target.Nodup →
    (∀ q ∈ pieces, q.1.Nodup ∧ ∀ x, x ∈ q.1 ↔ q.2 x = true) →
    pieces.Pairwise (fun a b => ∀ x, ¬ (a.2 x = true ∧ b.2 x = true)) →
    (∀ x, x ∈ target ↔ ∃ q ∈ pieces, q.2 x = true) →
    (pieces.flatMap Prod.fst).Perm target

/-! ## Construction-specific obligations: `LayoutOK n L` -/

structure LayoutOK (n : ℕ) (L : Layout) (m : ℕ) (levels : List (ℕ × ℕ)) : Prop where
  /-- **len** (counting): each column is filled exactly; column 1 too -/
  len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
    start1 n + L.junk.length = colLen n 1
  /-- **ghost** (arithmetic, square gadget): for `n ≡ 1 (mod 4)`, `j ∈ colKeys n` and `j·j` is
  an exponent of the plain design (`2n < 4j²`, `j² ≤ 2n`) -/
  ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ 2 * n < 4 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n
  /-- **zero** (identities): every group of a column `k ≥ 3` is zero-sum -/
  zero : ∀ k ∈ colKeys n, ∀ g ∈ L.groups k, ZeroSum g
  /-- **cover** (exact cover): the exponents used are exactly `expList n L.j` -/
  cover : (layoutExps n L).Perm (expList n L.j)
  /-- **bank** (absorber): defects 1 and 2, `m` defects 4, and for each level `(c, w)` at least
  `c` defects `w`; level values distinct; the levels form a chain from `4m + 4` -/
  bank1 : 1 ∈ layoutSizes n L
  /-- base coins `1, 2` or `1, 1, 1` (interface v4) -/
  bank2 : 2 ∈ layoutSizes n L ∨ 3 ≤ (layoutSizes n L).count 1
  bank4 : m ≤ (layoutSizes n L).count 4
  lvDistinct : (levels.map Prod.snd).Nodup
  bankLv : ∀ q ∈ levels, q.1 ≤ (layoutSizes n L).count q.2
  chain : LevelChain (4 * m + 4) levels
  /-- **maxBound** (absorber): every defect is at most `4m + 4 + Σ c·w` -/
  maxBound : ∀ d ∈ layoutSizes n L, d ≤ 4 * m + 4 + levelTotal levels
  /-- **parity** (absorber): the total defect is even -/
  parity : Even (layoutSizes n L).sum

/-- **Composition** (interface owner): O1 and a layout meeting the obligations give a solution. -/
def Composition : Prop :=
  O1_baseEnum → ∀ (n : ℕ) (L : Layout) (m : ℕ) (levels : List (ℕ × ℕ)), 2 ≤ n →
    LayoutOK n L m levels →
    Nonempty (Solution n)

/-- the target threshold -/
def n0 : ℕ := 4096

/-- **Final statement** (what the project wants): -/
def BinaryTheorem : Prop := ∀ n : ℕ, n0 ≤ n → Nonempty (Solution n)

/-- How the pieces combine (trivial; recorded for the record). -/
theorem binaryTheorem_of (hc : Composition) (h1 : O1_baseEnum)
    (hL : ∀ n, n0 ≤ n → ∃ (L : Layout) (m : ℕ) (levels : List (ℕ × ℕ)), LayoutOK n L m levels) :
    BinaryTheorem := by
  intro n hn
  obtain ⟨L, m, levels, h⟩ := hL n hn
  exact hc h1 n L m levels (by unfold n0 at hn; omega) h

end PowerProducts.BinaryObligations

/-! # Part 7: proof of `Composition` (layout ⇒ column groups ⇒ `BinaryFinal.binary_solution`) -/

namespace PowerProducts.BinaryObligations

open PowerProducts PowerProducts.Absorber1D

/-! ## The two copies of the base predicate agree -/

theorem oddPart_eq : ∀ x, BinaryFinal.oddPart x = oddPart x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [BinaryFinal.oddPart, oddPart]
    split_ifs with h
    · exact ih _ (by omega)
    · rfl

theorem isBase_eq (n j : ℕ) : BinaryFinal.isBase n j = isBase n j := by
  funext x; simp [BinaryFinal.isBase, isBase, oddPart_eq]

/-! ## Placing groups on consecutive positions -/

def placeAt : ℕ → SignedGroup → List (ℕ × ℕ × Bool)
  | _, [] => []
  | s, (e, b) :: g => (s, e, b) :: placeAt (s + 1) g

def placeCol (k : ℕ) : ℕ → List SignedGroup → List Col
  | _, [] => []
  | s, g :: gs => (k, placeAt s g) :: placeCol k (s + g.length) gs

def junkCols : ℕ → List ℕ → List Col
  | _, [] => []
  | s, e :: l => (1, [(s, e, true)]) :: junkCols (s + 1) l

theorem eSum_true_placeAt : ∀ (s : ℕ) (g : SignedGroup), eSum true (placeAt s g) = lhsSum g
  | _, [] => by simp [placeAt, eSum, lhsSum]
  | s, (e, b) :: g => by
      have ih := eSum_true_placeAt (s + 1) g
      cases b <;> simp_all [placeAt, eSum, lhsSum]

theorem eSum_false_placeAt : ∀ (s : ℕ) (g : SignedGroup), eSum false (placeAt s g) = rhsSum g
  | _, [] => by simp [placeAt, eSum, rhsSum]
  | s, (e, b) :: g => by
      have ih := eSum_false_placeAt (s + 1) g
      cases b <;> simp_all [placeAt, eSum, rhsSum]

theorem defect_placeAt : ∀ (s : ℕ) (g : SignedGroup),
    (iSumCol false (placeAt s g) : ℤ) - iSumCol true (placeAt s g) = defectAt s g
  | _, [] => by simp [placeAt, iSumCol, defectAt]
  | s, (e, b) :: g => by
      have ih := defect_placeAt (s + 1) g
      cases b <;> simp_all [placeAt, iSumCol, defectAt] <;> push_cast <;> linarith

theorem lhsSum_cons (e : ℕ) (b : Bool) (g : SignedGroup) :
    lhsSum ((e, b) :: g) = (if b then e else 0) + lhsSum g := by
  cases b <;> simp [lhsSum]

theorem rhsSum_cons (e : ℕ) (b : Bool) (g : SignedGroup) :
    rhsSum ((e, b) :: g) = (if b then 0 else e) + rhsSum g := by
  cases b <;> simp [rhsSum]

theorem defectAt_shift : ∀ (g : SignedGroup) (s : ℕ),
    defectAt s g = defectAt 0 g + s * ((rhsSum g : ℤ) - lhsSum g)
  | [], s => by simp [defectAt, lhsSum, rhsSum]
  | (e, b) :: g, s => by
      have h1 := defectAt_shift g (s + 1)
      have h2 := defectAt_shift g 1
      simp only [defectAt, lhsSum_cons, rhsSum_cons]
      rw [h1, h2]
      cases b <;> simp <;> push_cast <;> ring

theorem defectAt_zeroSum (g : SignedGroup) (hg : ZeroSum g) (s : ℕ) :
    defectAt s g = gDefect g := by
  rw [defectAt_shift, gDefect, hg]; simp

theorem cells_placeAt (k : ℕ) : ∀ (s : ℕ) (g : SignedGroup),
    BinaryFinal.cells (k, placeAt s g) = (List.range' s g.length).map (fun i => k * 2 ^ i)
  | _, [] => by simp [placeAt, BinaryFinal.cells]
  | s, (e, b) :: g => by
      have ih := cells_placeAt k (s + 1) g
      simp only [BinaryFinal.cells, placeAt, List.map_cons, List.length_cons,
        List.range'_succ] at ih ⊢
      rw [ih]

theorem exps_placeAt (k : ℕ) : ∀ (s : ℕ) (g : SignedGroup),
    BinaryFinal.exps (k, placeAt s g) = g.map Prod.fst
  | _, [] => by simp [placeAt, BinaryFinal.exps]
  | s, (e, b) :: g => by
      have ih := exps_placeAt k (s + 1) g
      simp only [BinaryFinal.exps, placeAt, List.map_cons] at ih ⊢
      rw [ih]

theorem cells_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup),
    (placeCol k s gs).flatMap BinaryFinal.cells =
      (List.range' s (gs.map List.length).sum).map (fun i => k * 2 ^ i)
  | s, [] => by simp [placeCol]
  | s, g :: gs => by
      simp only [placeCol, List.flatMap_cons, cells_placeAt, cells_placeCol k (s + g.length) gs,
        List.map_cons, List.sum_cons, ← List.map_append, List.range'_append_1]

theorem exps_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup),
    (placeCol k s gs).flatMap BinaryFinal.exps = (gs.flatMap id).map Prod.fst
  | s, [] => by simp [placeCol]
  | s, g :: gs => by
      simp [placeCol, exps_placeAt, exps_placeCol k (s + g.length) gs]

theorem ok_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup), (∀ g ∈ gs, ZeroSum g) →
    ∀ c ∈ placeCol k s gs, colOK c
  | s, [], _ => by simp [placeCol]
  | s, g :: gs, h => by
      intro c hc
      simp only [placeCol, List.mem_cons] at hc
      rcases hc with rfl | hc
      · right
        simp only
        rw [eSum_true_placeAt, eSum_false_placeAt]
        exact h g (by simp)
      · exact ok_placeCol k _ gs (fun g' hg' => h g' (by simp [hg'])) c hc

theorem sizes_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup), (∀ g ∈ gs, ZeroSum g) →
    (placeCol k s gs).map (fun c => (colItem c).size) = gs.map (fun g => (gDefect g).natAbs)
  | s, [], _ => by simp [placeCol]
  | s, g :: gs, h => by
      simp only [placeCol, List.map_cons]
      rw [sizes_placeCol k _ gs (fun g' hg' => h g' (by simp [hg']))]
      congr 1
      simp only [colItem, Item2.size]
      rw [defect_placeAt, defectAt_zeroSum g (h g (by simp))]

theorem cells_junkCols : ∀ (s : ℕ) (l : List ℕ),
    (junkCols s l).flatMap BinaryFinal.cells = (List.range' s l.length).map (fun i => 2 ^ i)
  | _, [] => by simp [junkCols]
  | s, e :: l => by
      simp [junkCols, BinaryFinal.cells, cells_junkCols (s + 1) l, List.range'_succ]

theorem exps_junkCols : ∀ (s : ℕ) (l : List ℕ),
    (junkCols s l).flatMap BinaryFinal.exps = l
  | _, [] => by simp [junkCols]
  | s, e :: l => by simp [junkCols, BinaryFinal.exps, exps_junkCols (s + 1) l]

theorem ok_junkCols : ∀ (s : ℕ) (l : List ℕ), ∀ c ∈ junkCols s l, colOK c
  | _, [] => by simp [junkCols]
  | s, e :: l => by
      intro c hc
      simp only [junkCols, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact ok_junkCols (s + 1) l c hc

theorem sizes_junkCols : ∀ (s : ℕ) (l : List ℕ),
    (junkCols s l).map (fun c => (colItem c).size) = junkSizes s l
  | _, [] => by simp [junkCols, junkSizes]
  | s, e :: l => by
      simp only [junkCols, junkSizes, List.map_cons, sizes_junkCols (s + 1) l]
      congr 1
      simp [colItem, Item2.size, iSumCol, Int.natAbs_mul]

/-! ## The column groups of a layout -/

def layoutCols (n : ℕ) (L : Layout) : List Col :=
  (colKeys n).flatMap (fun k => placeCol k (colStart n L k) (L.groups k)) ++
    junkCols (start1 n) L.junk

/-- the square gadget `(j·j)^e = j^(2e)` (interface v2): defect 0 -/
def ghostItem (L : Layout) : Item2 := ⟨[(L.j * L.j, L.e)], [(L.j, 2 * L.e)], 0, 0⟩

def layoutXs (n : ℕ) (L : Layout) : List Item2 := if n % 4 = 1 then [ghostItem L] else []

theorem ghostItem_valid (L : Layout) : (ghostItem L).Valid := by
  simp only [ghostItem, Item2.Valid, prodPow_singleton, pow_zero, mul_one]
  rw [pow_mul, sq]

theorem ghostItem_size (L : Layout) : (ghostItem L).size = 0 := rfl

theorem colKeys_nodup (n : ℕ) : (colKeys n).Nodup :=
  List.nodup_range.filter _

theorem flatMap_two (K : List ℕ) (hK : K.Nodup) (a b : ℕ) (ha : a ∈ K) (hb : b ∈ K)
    (hab : a ≠ b) (f : ℕ → List ℕ) (hf : ∀ k ∈ K, k ≠ a → k ≠ b → f k = []) :
    (K.flatMap f).Perm (f a ++ f b) := by
  have h1 : K.Perm (a :: K.erase a) := List.perm_cons_erase ha
  have hb' : b ∈ K.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have h2 : (K.erase a).Perm (b :: (K.erase a).erase b) := List.perm_cons_erase hb'
  have h3 : ((K.erase a).erase b).flatMap f = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hx1 : x ∈ K.erase a := List.mem_of_mem_erase hx
    have hxK : x ∈ K := List.mem_of_mem_erase hx1
    have hxa : x ≠ a := fun h => by
      subst h; exact (List.Nodup.not_mem_erase hK) hx1
    have hxb : x ≠ b := fun h => by
      subst h; exact (List.Nodup.not_mem_erase (hK.erase a)) hx
    exact hf x hxK hxa hxb
  refine (h1.flatMap_right f).trans ?_
  simp only [List.flatMap_cons]
  refine List.Perm.append_left _ ((h2.flatMap_right f).trans ?_)
  simp [h3]

theorem flatMap_append_perm {α β : Type*} (K : List α) (f g : α → List β) :
    (K.flatMap (fun k => f k ++ g k)).Perm (K.flatMap f ++ K.flatMap g) := by
  induction K with
  | nil => simp
  | cons k K ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine (List.Perm.append_left _ ih).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

/-- the cell that a column `k` gives to the square gadget -/
def ghostCells (n : ℕ) (L : Layout) (k : ℕ) : List ℕ :=
  if n % 4 = 1 ∧ k = L.j then (List.range' 0 1).map (fun i => k * 2 ^ i) else []

theorem ghostCells_colPart (n : ℕ) (L : Layout) (k : ℕ)
    (hlen : colStart n L k + ((L.groups k).map List.length).sum = colLen n k) :
    ghostCells n L k ++ (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells =
      (List.range (colLen n k)).map (fun i => k * 2 ^ i) := by
  rw [cells_placeCol, ← hlen, List.range_eq_range']
  unfold ghostCells colStart
  split_ifs <;> simp only [← List.map_append, List.nil_append] <;>
    first | rfl | (congr 1; rw [← List.range'_append_1]; try simp)

theorem flatMap_one (K : List ℕ) (hK : K.Nodup) (a : ℕ) (ha : a ∈ K) (f : ℕ → List ℕ)
    (hf : ∀ k ∈ K, k ≠ a → f k = []) : (K.flatMap f).Perm (f a) := by
  have h1 : K.Perm (a :: K.erase a) := List.perm_cons_erase ha
  have h3 : (K.erase a).flatMap f = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hxK : x ∈ K := List.mem_of_mem_erase hx
    have hxa : x ≠ a := fun h => by
      subst h; exact (List.Nodup.not_mem_erase hK) hx
    exact hf x hxK hxa
  refine (h1.flatMap_right f).trans ?_
  simp [h3]

theorem flatMap_congr_mem {α β : Type*} : ∀ (K : List α) (f g : α → List β),
    (∀ k ∈ K, f k = g k) → K.flatMap f = K.flatMap g
  | [], _, _, _ => rfl
  | k :: K, f, g, h => by
      simp only [List.flatMap_cons]
      rw [h k (by simp), flatMap_congr_mem K f g (fun x hx => h x (by simp [hx]))]

theorem oddPart_one : oddPart 1 = 1 := by
  rw [oddPart]; simp

theorem oddPart_odd (x : ℕ) (hx : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]; simp [hx]

theorem range'_nodup' (s m : ℕ) : (List.range' s m).Nodup := List.nodup_range'

/-- n ≢ 1, 2 (mod 4): the base list is the plain filter -/
theorem baseList_plain (n j : ℕ) (h1 : n % 4 ≠ 1) (h2 : n % 4 ≠ 2) :
    BinaryFinal.baseList n j =
      (List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)) := by
  unfold BinaryFinal.baseList
  rw [isBase_eq]
  apply List.filter_congr
  intro x _
  have a : (n % 4 == 2) = false := by simpa using h2
  have b : (n % 4 == 1) = false := by simpa using h1
  simp [isBase, a, b]

theorem baseList_one (n j : ℕ) (h1 : n % 4 = 1) (hj1 : 1 ≤ j * j) (hj2 : j * j ≤ 2 * n)
    (hp : 2 * n < 4 * oddPart (j * j)) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)) ++ [j * j]).Perm
      (BinaryFinal.baseList n j) := by
  unfold BinaryFinal.baseList
  rw [isBase_eq]
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_append, List.mem_filter, List.mem_range'_1, List.mem_singleton, isBase]
    have a : (n % 4 == 2) = false := by simp; omega
    have b : (n % 4 == 1) = true := by simp; omega
    simp only [a, b, Bool.false_and, Bool.not_false, Bool.and_true, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (⟨h, h'⟩ | rfl)
      · exact ⟨h, Or.inl h'⟩
      · exact ⟨by omega, Or.inr rfl⟩
    · rintro ⟨h, h' | rfl⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr rfl
  · rw [List.nodup_append]
    refine ⟨range'_nodup' _ _ |>.filter _, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    omega
  · exact (range'_nodup' _ _).filter _

theorem baseList_two (n j : ℕ) (h2 : n % 4 = 2) (hn : 2 ≤ n) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n))).Perm
      (1 :: BinaryFinal.baseList n j) := by
  unfold BinaryFinal.baseList
  rw [isBase_eq]
  have a : (n % 4 == 2) = true := by simp; omega
  have b : (n % 4 == 1) = false := by simp; omega
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_cons, List.mem_filter, List.mem_range'_1, isBase, a, b,
      Bool.false_and, Bool.or_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro ⟨h, h'⟩
      by_cases hx : x = 1
      · exact Or.inl hx
      · exact Or.inr ⟨h, h', hx⟩
    · rintro (rfl | ⟨h, h', -⟩)
      · exact ⟨by omega, by rw [oddPart_one]; omega⟩
      · exact ⟨h, h'⟩
  · exact (range'_nodup' _ _).filter _
  · refine List.nodup_cons.2 ⟨?_, (range'_nodup' _ _).filter _⟩
    simp [isBase, a]
    intros; omega

/-! ## Coin levels (interface v3) ⇒ completeness condition -/

theorem chain_gt : ∀ (levels : List (ℕ × ℕ)) (S : ℕ), LevelChain S levels → ∀ q ∈ levels, 4 < q.2
  | [], _, _ => by simp
  | (c, w) :: l, S, hc => by
      obtain ⟨hw, -, hl⟩ := hc
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hw
      · exact chain_gt l _ hl q hq

theorem chain_bound : ∀ (levels : List (ℕ × ℕ)) (S d : ℕ), LevelChain S levels →
    d ≤ S + levelTotal levels →
    d ≤ S + ((levels.filter (fun q => decide (q.2 < d))).map (fun q => q.1 * q.2)).sum
  | [], S, d, _, h => by simpa [levelTotal] using h
  | (c, w) :: l, S, d, hc, h => by
      obtain ⟨-, hwS, hl⟩ := hc
      unfold levelTotal at h
      simp only [List.map_cons, List.sum_cons] at h
      by_cases hwd : w < d
      · have := chain_bound l (S + c * w) d hl (by unfold levelTotal; omega)
        simp only [List.filter_cons, hwd, decide_true, ite_true, List.map_cons, List.sum_cons]
        omega
      · omega

/-- the multiset of a list of levels -/
def lvList (L : List (ℕ × ℕ)) : List ℕ := L.flatMap (fun q => List.replicate q.1 q.2)

theorem lvList_sum : ∀ L : List (ℕ × ℕ), (lvList L).sum = (L.map (fun q => q.1 * q.2)).sum
  | [] => rfl
  | q :: L => by
      have := lvList_sum L
      simp only [lvList, List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul,
        List.map_cons, List.sum_cons] at this ⊢
      rw [this]

theorem lvList_count_not : ∀ (L : List (ℕ × ℕ)) (x : ℕ), x ∉ L.map Prod.snd →
    (lvList L).count x = 0
  | [], _, _ => rfl
  | q :: L, x, hx => by
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      have := lvList_count_not L x hx.2
      simp only [lvList, List.flatMap_cons, List.count_append, List.count_replicate] at this ⊢
      rw [this]
      have hne : q.2 ≠ x := fun h => hx.1 h.symm
      simp [hne]

theorem lvList_count_mem : ∀ (L : List (ℕ × ℕ)), (L.map Prod.snd).Nodup →
    ∀ q ∈ L, (lvList L).count q.2 = q.1
  | [], _, q, hq => by simp at hq
  | p :: L, hd, q, hq => by
      simp only [List.map_cons, List.nodup_cons] at hd
      simp only [lvList, List.flatMap_cons, List.count_append, List.count_replicate]
      rcases List.mem_cons.1 hq with rfl | hq
      · have := lvList_count_not L q.2 hd.1
        simp only [lvList] at this
        simp [this]
      · have h1 := lvList_count_mem L hd.2 q hq
        simp only [lvList] at h1
        have hne : (p.2 == q.2) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          exact hd.1 (h ▸ List.mem_map_of_mem hq)
        simp [hne, h1]

/-- **Coin levels ⇒ completeness condition.** -/
theorem smaller_of_levels (l : List ℕ) (m : ℕ) (levels : List (ℕ × ℕ))
    (h1 : 1 ∈ l) (h2 : 2 ∈ l ∨ 3 ≤ l.count 1) (h4 : m ≤ l.count 4)
    (hd : (levels.map Prod.snd).Nodup)
    (hlv : ∀ q ∈ levels, q.1 ≤ l.count q.2) (hch : LevelChain (4 * m + 4) levels)
    (hmax : ∀ d ∈ l, d ≤ 4 * m + 4 + levelTotal levels) :
    ∀ d ∈ l, d ≤ 1 + (l.filter (fun x => decide (x < d))).sum := by
  have c1 : 1 ≤ l.count 1 := List.count_pos_iff.2 h1
  -- the base coins: `1, 2` or `1, 1, 1`
  obtain ⟨base, hbs, hb⟩ : ∃ base : List ℕ, base.sum = 3 ∧
      ∀ x ∈ base, 1 ≤ x ∧ x ≤ 2 ∧ base.count x ≤ l.count x := by
    rcases h2 with h2 | h2
    · have c2 : 1 ≤ l.count 2 := List.count_pos_iff.2 h2
      refine ⟨[1, 2], rfl, ?_⟩
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by omega, by simpa using c1⟩
      · exact ⟨by omega, le_rfl, by simpa using c2⟩
    · refine ⟨[1, 1, 1], rfl, ?_⟩
      intro x hx; simp at hx; subst hx
      exact ⟨le_rfl, by omega, by simpa using h2⟩
  have hbase0 : ∀ x, 2 < x → base.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem (fun h => by have := (hb x h).2.1; omega)
  have hgt := chain_gt levels _ hch
  intro d hdl
  by_cases hd1 : d ≤ 1
  · omega
  by_cases hd2 : d = 2
  · have := BinaryFinal.sum_le_filter l [1] d (by
      intro x hx; simp at hx; subst hx; refine ⟨by omega, ?_⟩; simpa using c1)
    simp at this; omega
  by_cases hd4 : d ≤ 4
  · have := BinaryFinal.sum_le_filter l base d (by
      intro x hx; have := hb x hx; exact ⟨by omega, this.2.2⟩)
    omega
  set F := levels.filter (fun q => decide (q.2 < d)) with hF
  have hFsub : F.Sublist levels := List.filter_sublist
  have hFd : (F.map Prod.snd).Nodup := hd.sublist (hFsub.map Prod.snd)
  have hFgt : ∀ q ∈ F, 4 < q.2 := fun q hq => hgt q (hFsub.subset hq)
  have hFlt : ∀ q ∈ F, q.2 < d := fun q hq => by
    simp only [hF, List.mem_filter, decide_eq_true_eq] at hq; exact hq.2
  have hlow : ∀ x, x ≤ 4 → (lvList F).count x = 0 := fun x hx =>
    lvList_count_not F x (by
      intro hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      have := hFgt q hq; omega)
  have hsum := BinaryFinal.sum_le_filter l (base ++ List.replicate m 4 ++ lvList F) d (by
    intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | ⟨-, rfl⟩) | hx
    · have hx' := hb x hx
      refine ⟨by omega, ?_⟩
      have a4 : (4 == x) = false := by simp; omega
      simp only [List.count_append, List.count_replicate, a4, hlow x (by omega)]
      simp; exact hx'.2.2
    · refine ⟨by omega, ?_⟩
      simp only [List.count_append, List.count_replicate, hbase0 4 (by omega), hlow 4 le_rfl]
      simp; exact h4
    · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      rw [List.eq_of_mem_replicate hxq]
      have hq4 := hFgt q hq
      refine ⟨hFlt q hq, ?_⟩
      have a4 : (4 == q.2) = false := by simp; omega
      simp only [List.count_append, List.count_replicate, a4, hbase0 q.2 (by omega),
        lvList_count_mem F hFd q hq]
      simp
      exact hlv q (hFsub.subset hq))
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, lvList_sum, hbs] at hsum
  have hb := chain_bound levels (4 * m + 4) d hch (hmax d hdl)
  rw [← hF] at hb
  omega

/-- **The composition theorem.** -/
theorem composition : Composition := by
  intro hO1 n L m levels hn h
  set K := colKeys n with hK
  set gs := layoutCols n L
  set xs := layoutXs n L
  -- sizes
  have hsizes : BinaryFinal.sizes gs xs =
      layoutSizes n L ++ (if n % 4 = 1 then [0] else []) := by
    simp only [BinaryFinal.sizes, BinaryFinal.items, List.map_append, List.map_map, gs, xs,
      layoutCols, layoutSizes, List.map_flatMap]
    have e1 : K.flatMap (fun k => (placeCol k (colStart n L k) (L.groups k)).map
        (Item2.size ∘ colItem)) = K.flatMap (fun k => (L.groups k).map
          (fun g => (gDefect g).natAbs)) :=
      flatMap_congr_mem K _ _ (fun k hk => sizes_placeCol k _ _ (h.zero k hk))
    have e2 : (junkCols (start1 n) L.junk).map (Item2.size ∘ colItem) =
        junkSizes (start1 n) L.junk := sizes_junkCols _ _
    simp only [List.append_assoc]
    rw [← hK, e1, e2]
    congr 2
    unfold layoutXs
    split_ifs <;> simp [ghostItem_size]
  refine BinaryFinal.binary_solution n ⟨L.j, gs, xs, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- zeroSum
    intro c hc
    simp only [gs, layoutCols, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨k, hk, hc⟩ | hc
    · exact ok_placeCol k _ _ (h.zero k hk) c hc
    · exact ok_junkCols _ _ c hc
  · -- extraValid
    intro i hi
    simp only [xs, layoutXs] at hi
    split_ifs at hi with h4
    · simp only [List.mem_singleton] at hi
      subst hi
      exact ghostItem_valid L
    · simp at hi
  · -- tiling
    have hO := hO1 n hn
    rw [← hK] at hO
    have hfull : K.flatMap (fun k => ghostCells n L k ++
        (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells) =
        K.flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) :=
      flatMap_congr_mem K _ _ (fun k hk => ghostCells_colPart n L k (h.len.1 k hk))
    have hsplit := flatMap_append_perm K (ghostCells n L)
      (fun k => (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells)
    rw [hfull] at hsplit
    have hgs : gs.flatMap BinaryFinal.cells =
        K.flatMap (fun k => (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells)
          ++ (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) := by
      simp only [gs, layoutCols, List.flatMap_append, List.flatMap_assoc, cells_junkCols]
      rw [← hK]
    have hlen1 := h.len.2
    rw [hgs]
    by_cases h1 : n % 4 = 1
    · obtain ⟨hjK, hp, hj2⟩ := h.ghost h1
      have hgc := flatMap_one K (colKeys_nodup n) L.j hjK (ghostCells n L)
        (fun k _ ha => by simp [ghostCells, ha])
      have hs0 : start1 n = 0 := by simp [start1]; omega
      have hjunk : (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) =
          (List.range (colLen n 1)).map (fun i => 2 ^ i) := by
        rw [List.range_eq_range', hs0]; congr 2; omega
      have hxs : xs.flatMap BinaryFinal.itemBases = [L.j * L.j, L.j] := by
        simp [xs, layoutXs, h1, ghostItem, BinaryFinal.itemBases]
      have hjodd : L.j % 2 = 1 := by
        simp only [hK, colKeys, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hjK
        exact hjK.2.1.1
      have hjK3 : 1 ≤ L.j := by omega
      have hodd : oddPart (L.j * L.j) = L.j * L.j :=
        oddPart_odd _ (by rw [Nat.mul_mod, hjodd])
      have hfin := baseList_one n L.j h1 (Nat.one_le_iff_ne_zero.2 (by positivity)) hj2
        (by rw [hodd]; exact hp)
      rw [hxs, hjunk]
      have hgj : ghostCells n L L.j = [L.j] := by simp [ghostCells, h1]
      rw [hgj] at hgc
      refine List.Perm.trans ?_ hfin
      rw [List.perm_iff_count] at hO hsplit hgc ⊢
      intro x
      have := hO x; have := hsplit x; have := hgc x
      simp only [List.count_append, List.count_cons, List.count_nil] at *
      omega
    · have hg0 : K.flatMap (ghostCells n L) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; simp [ghostCells, h1]
      have hxs : xs.flatMap BinaryFinal.itemBases = [] := by simp [xs, layoutXs, h1]
      rw [hxs]
      rw [hg0] at hsplit
      by_cases h2 : n % 4 = 2
      · have hs1 : start1 n = 1 := by simp [start1, h2]
        have hjunk : (List.range (colLen n 1)).map (fun i => 2 ^ i) =
            1 :: (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) := by
          rw [List.range_eq_range', hs1]
          have : colLen n 1 = L.junk.length + 1 := by omega
          rw [this, List.range'_succ]; simp
        have hfin := baseList_two n L.j h2 hn
        rw [hjunk] at hO
        have hc : (1 :: (K.flatMap (fun k => (placeCol k (colStart n L k)
            (L.groups k)).flatMap BinaryFinal.cells) ++
            (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) ++
            [])).Perm (1 :: BinaryFinal.baseList n L.j) := by
          refine List.Perm.trans ?_ (hO.trans hfin)
          rw [List.perm_iff_count] at hsplit ⊢
          intro x
          have := hsplit x
          simp only [List.count_append, List.count_cons, List.nil_append, List.count_nil] at *
          omega
        exact hc.cons_inv
      · have hs0 : start1 n = 0 := by simp [start1, h2]
        have hjunk : (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) =
            (List.range (colLen n 1)).map (fun i => 2 ^ i) := by
          rw [List.range_eq_range', hs0]; congr 2; omega
        rw [hjunk, baseList_plain n L.j h1 h2]
        refine List.Perm.trans ?_ hO
        rw [List.perm_iff_count] at hsplit ⊢
        intro x
        have := hsplit x
        simp only [List.count_append, List.nil_append, List.count_nil] at *
        omega
  · -- cover
    have hexp : BinaryFinal.expList n L.j = expList n L.j := by
      unfold BinaryFinal.expList expList; rw [isBase_eq]
    rw [hexp]
    refine List.Perm.trans ?_ h.cover
    have hgs : gs.flatMap BinaryFinal.exps =
        K.flatMap (fun k => ((L.groups k).flatMap id).map Prod.fst) ++ L.junk := by
      simp only [gs, layoutCols, List.flatMap_append, List.flatMap_assoc, exps_junkCols,
        exps_placeCol]
      rw [← hK]
    rw [hgs]
    unfold layoutExps
    by_cases h1 : n % 4 = 1
    · have hxs : xs.flatMap BinaryFinal.itemExps = BinaryFinal.itemExps (ghostItem L) := by
        simp [xs, layoutXs, h1]
      rw [hxs, if_pos h1]
      simp [ghostItem, BinaryFinal.itemExps, hK]
    · have hxs : xs.flatMap BinaryFinal.itemExps = [] := by simp [xs, layoutXs, h1]
      rw [hxs, if_neg h1]
  · -- completeness, from the chain of coin levels
    rw [hsizes]
    apply smaller_of_levels _ m levels (List.mem_append_left _ h.bank1)
      (h.bank2.imp (List.mem_append_left _) (fun h' => by rw [List.count_append]; omega))
      (by rw [List.count_append]; exact le_add_right h.bank4) h.lvDistinct
      (fun q hq => by rw [List.count_append]; exact le_add_right (h.bankLv q hq)) h.chain
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact h.maxBound d hd
    · split_ifs at hd <;> simp_all
  · rw [hsizes, List.sum_append]
    have : (if n % 4 = 1 then [0] else []).sum = 0 := by split_ifs <;> rfl
    rw [this, Nat.add_zero]; exact h.parity

end PowerProducts.BinaryObligations

#print axioms PowerProducts.BinaryObligations.composition

/-! # Part 8: the construction-independent top-level obligation (multiset form)

A *partition* is a list of signed groups (no column assignment) plus, for each column, the list
of group sizes it needs (`demand`). If the multiset of group lengths equals the multiset of
demanded sizes, groups can be assigned to columns (`assign_groups`), so `PartitionOK` implies a
`LayoutOK` layout. All absorber conditions are permutation-invariant. -/

namespace PowerProducts.BinaryObligations

open PowerProducts PowerProducts.Absorber1D

/-- A zero-sum partition of the exponents, with the column demands. -/
structure Partition where
  /-- the signed groups (each to be zero-sum) -/
  groups : List SignedGroup
  /-- the group sizes column `k` needs, in position order -/
  demand : ℕ → List ℕ
  /-- column-1 exponents in position order from `start1 n` -/
  junk : List ℕ
  /-- square gadget data (used only when `n % 4 = 1`), as in `Layout` -/
  j : ℕ
  e : ℕ

/-- the ghost/junk part of a partition as a layout with no column groups -/
def Partition.frame (P : Partition) : Layout := ⟨fun _ => [], P.junk, P.j, P.e⟩

def partExps (n : ℕ) (P : Partition) : List ℕ :=
  (P.groups.flatMap id).map Prod.fst ++ P.junk ++
    (if n % 4 = 1 then [P.e, 2 * P.e] else [])

def partSizes (n : ℕ) (P : Partition) : List ℕ :=
  P.groups.map (fun g => (gDefect g).natAbs) ++ junkSizes (start1 n) P.junk

/-- **Top-level obligation** (construction-independent): a signed zero-sum partition of the
exponent set whose size multiset matches the column lengths, with the absorber's numeric
conditions on the defects. -/
structure PartitionOK (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ)) : Prop where
  /-- (counting) the demands fill each column; the junk fills column 1 -/
  len : (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k) ∧
    start1 n + P.junk.length = colLen n 1
  /-- (counting) group sizes = demanded sizes, as multisets -/
  sizesMatch : (P.groups.map List.length).Perm ((colKeys n).flatMap P.demand)
  /-- (arithmetic) square gadget conditions, as in `LayoutOK.ghost` -/
  ghost : n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n
  /-- (identities) every group is zero-sum -/
  zero : ∀ g ∈ P.groups, ZeroSum g
  /-- (exact cover) the exponents used are exactly `expList n P.j` -/
  cover : (partExps n P).Perm (expList n P.j)
  bank1 : 1 ∈ partSizes n P
  bank2 : 2 ∈ partSizes n P ∨ 3 ≤ (partSizes n P).count 1
  bank4 : m ≤ (partSizes n P).count 4
  lvDistinct : (levels.map Prod.snd).Nodup
  bankLv : ∀ q ∈ levels, q.1 ≤ (partSizes n P).count q.2
  chain : LevelChain (4 * m + 4) levels
  maxBound : ∀ d ∈ partSizes n P, d ≤ 4 * m + 4 + levelTotal levels
  parity : Even (partSizes n P).sum

/-- Extract groups of prescribed lengths `d` from `G`. -/
theorem extract : ∀ (d rest : List ℕ) (G : List SignedGroup),
    (G.map List.length).Perm (d ++ rest) →
    ∃ G1 G2 : List SignedGroup, G.Perm (G1 ++ G2) ∧ G1.map List.length = d ∧
      (G2.map List.length).Perm rest
  | [], rest, G, h => ⟨[], G, by simp, rfl, by simpa using h⟩
  | a :: d, rest, G, h => by
      have ha : a ∈ G.map List.length := h.symm.subset (by simp)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
      have hp : G.Perm (g :: G.erase g) := List.perm_cons_erase hg
      have h' : ((G.erase g).map List.length).Perm (d ++ rest) := by
        have := (hp.map List.length).symm.trans h
        simpa using this
      obtain ⟨G1, G2, hG, h1, h2⟩ := extract d rest (G.erase g) h'
      exact ⟨g :: G1, G2, hp.trans (hG.cons g), by simp [h1], h2⟩

/-- Assign groups to columns so that column `k` receives groups of lengths `dem k`. -/
theorem assign_groups : ∀ (K : List ℕ) (dem : ℕ → List ℕ) (G : List SignedGroup), K.Nodup →
    (G.map List.length).Perm (K.flatMap dem) →
    ∃ A : ℕ → List SignedGroup, (∀ k ∈ K, (A k).map List.length = dem k) ∧
      (K.flatMap A).Perm G
  | [], dem, G, _, h => ⟨fun _ => [], by simp, by
      simp at h; simp [h]⟩
  | k :: K, dem, G, hK, h => by
      rw [List.flatMap_cons] at h
      obtain ⟨G1, G2, hG, h1, h2⟩ := extract (dem k) (K.flatMap dem) G h
      obtain ⟨A, hA, hAp⟩ := assign_groups K dem G2 (List.nodup_cons.1 hK).2 h2
      have hk : k ∉ K := (List.nodup_cons.1 hK).1
      refine ⟨fun x => if x = k then G1 else A x, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [h1]
        · have : x ≠ k := fun h => hk (h ▸ hx)
          simp [this, hA x hx]
      · rw [List.flatMap_cons]
        simp only [ite_true]
        have : K.flatMap (fun x => if x = k then G1 else A x) = K.flatMap A :=
          flatMap_congr_mem K _ _ (fun x hx => by
            have : x ≠ k := fun h => hk (h ▸ hx)
            simp [this])
        rw [this]
        exact (hAp.append_left G1).trans hG.symm

theorem flatMap_map_eq {α β γ : Type*} (K : List α) (A : α → List β) (f : β → γ) :
    K.flatMap (fun k => (A k).map f) = (K.flatMap A).map f := by
  induction K with
  | nil => simp
  | cons k K ih => simp [ih]

/-- **PartitionOK ⇒ LayoutOK.** -/
theorem layout_of_partition (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ))
    (h : PartitionOK n P m levels) : ∃ L : Layout, LayoutOK n L m levels := by
  obtain ⟨A, hA, hAp⟩ := assign_groups (colKeys n) P.demand P.groups (colKeys_nodup n)
    h.sizesMatch.symm.symm
  let L : Layout := ⟨A, P.junk, P.j, P.e⟩
  have hstart : ∀ k, colStart n L k = colStart n P.frame k := fun k => rfl
  have hsz : (layoutSizes n L).Perm (partSizes n P) := by
    unfold layoutSizes partSizes
    refine List.Perm.append_right _ ?_
    rw [flatMap_map_eq]
    exact hAp.map _
  have hex : (layoutExps n L).Perm (partExps n P) := by
    unfold layoutExps partExps
    refine List.Perm.append_right _ (List.Perm.append_right _ ?_)
    have : (colKeys n).flatMap (fun k => (L.groups k).flatMap id) =
        ((colKeys n).flatMap A).flatMap id := by rw [List.flatMap_assoc]
    rw [flatMap_map_eq (colKeys n) (fun k => (L.groups k).flatMap id) Prod.fst, this]
    exact (hAp.flatMap_right id).map _
  have hmem : ∀ k ∈ colKeys n, ∀ g ∈ A k, g ∈ P.groups := fun k hk g hg =>
    hAp.subset (List.mem_flatMap.2 ⟨k, hk, hg⟩)
  refine ⟨L, ⟨?_, h.len.2⟩, h.ghost, ?_, hex.trans h.cover, hsz.symm.subset h.bank1,
    h.bank2.imp (fun h' => hsz.symm.subset h') (fun h' => by rw [hsz.count_eq]; exact h'), ?_, h.lvDistinct, ?_, h.chain, ?_, ?_⟩
  · intro k hk
    rw [hstart, ← h.len.1 k hk, ← hA k hk]; try rfl
  · exact fun k hk g hg => h.zero g (hmem k hk g hg)
  · rw [hsz.count_eq]; exact h.bank4
  · intro q hq; rw [hsz.count_eq]; exact h.bankLv q hq
  · exact fun d hd => h.maxBound d (hsz.subset hd)
  · rw [hsz.sum_eq]; exact h.parity

/-- **Final conditional theorem (multiset form).** -/
theorem binary_of_partition (h1 : O1_baseEnum)
    (hP : ∀ n, n0 ≤ n → ∃ (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ)),
      PartitionOK n P m levels) :
    BinaryTheorem := by
  apply binaryTheorem_of composition h1
  intro n hn
  obtain ⟨P, m, levels, h⟩ := hP n hn
  obtain ⟨L, hL⟩ := layout_of_partition n P m levels h
  exact ⟨L, m, levels, hL⟩

end PowerProducts.BinaryObligations

#print axioms PowerProducts.BinaryObligations.binary_of_partition
