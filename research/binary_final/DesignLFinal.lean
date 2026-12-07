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

/-!
# Design L v4 as Lean definitions (`exp/binary-design` DESIGN.md §2 and `verify.py`, with the v4
coin block 1, 2, 4 and the sixes before it, as sent by the coordinator on 2026-12-07)

Checked as `DesignLCheck.lean = Obligations.lean ++ DesignL.lean` (see `assemble.sh`); this file
uses `SignedGroup`, `ZeroSum`, `gDefect`, `colKeys`, `colLen`, `start1`, `Partition` of the
interface (`Partition` comes from `PartitionPart.lean`, so the `designL` partition is in
`DesignLCheck.lean` only through a local copy of the structure; see `DPartition` below).

Status labels: definitions and the theorems below are LEAN; agreement with `verify.py` on sample
`n` is TESTED (`#eval` at the end); cover / counts / absorber conditions are stated in HANDOFF.md
and are not proven here.

Sign convention: `verify.py` writes a group as `[(x, ±1)]`; here `+1` is `(x, false)` (right-hand
side) and `-1` is `(x, true)` (left-hand side), so `gDefect` equals `verify.py`'s
`Σ v2(cell)·(±x)` for a group placed from position 0 (and, being zero-sum, from any position).
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-! ## 1. Group shapes (generic, affine in their parameters) -/

/-- A-triple `{s, v | s+v}`, defect `v - s` -/
def tri (s v : ℕ) : SignedGroup := [(s, false), (s + v, true), (v, false)]
/-- five `{s, v, x+2 | s+v+2, x}`, defect `v - s - x - 6` -/
def five (x s v : ℕ) : SignedGroup :=
  [(x + 2, false), (x, true), (s, false), (s + v + 2, true), (v, false)]
/-- C-triple `{s, b | v}` with `s + b = v`, placed `(s, v, b)`: defect `2b - v = b - s` -/
def ctr (s v b : ℕ) : SignedGroup := [(s, false), (v, true), (b, false)]
/-- the parity switch: the same C-triple placed `(v, b, s)`: defect `b + 2s` -/
def ctrSw (s v b : ℕ) : SignedGroup := [(v, true), (b, false), (s, false)]
/-- six (Design L v4) `{y+1, y+2, y+6 | y, y+4, y+5}`, placed `(y+2, y, y+4, y+6, y+1, y+5)`,
defect `-(y + 11)` -/
def six (y : ℕ) : SignedGroup :=
  [(y + 2, false), (y, true), (y + 4, true), (y + 6, false), (y + 1, false), (y + 5, true)]
/-- block quad `{x, x+3d | x+d, x+2d}`, defect `4d` -/
def quad (x d : ℕ) : SignedGroup := [(x, false), (x + d, true), (x + 2 * d, true), (x + 3 * d, false)]
/-- two equal dominoes `A < B` of difference `d`: `{A, B+d | A+d, B}`, placed `(A+d, A, B+d, B)`,
defect `A - B + 2d` (loose quads of the runs, and the three coins of Design L v4) -/
def loose (A B d : ℕ) : SignedGroup := [(A + d, true), (A, false), (B + d, false), (B, true)]

section shapes
variable (s v b x y w d A B : ℕ)

theorem tri_zero : ZeroSum (tri s v) := by simp [ZeroSum, lhsSum, rhsSum, tri] <;> omega
theorem five_zero : ZeroSum (five x s v) := by simp [ZeroSum, lhsSum, rhsSum, five] <;> omega
theorem ctr_zero (h : s + b = v) : ZeroSum (ctr s v b) := by
  simp [ZeroSum, lhsSum, rhsSum, ctr] <;> omega
theorem ctrSw_zero (h : s + b = v) : ZeroSum (ctrSw s v b) := by
  simp [ZeroSum, lhsSum, rhsSum, ctrSw] <;> omega
theorem six_zero : ZeroSum (six y) := by simp [ZeroSum, lhsSum, rhsSum, six] <;> omega
theorem quad_zero : ZeroSum (quad x d) := by simp [ZeroSum, lhsSum, rhsSum, quad] <;> omega
theorem loose_zero : ZeroSum (loose A B d) := by simp [ZeroSum, lhsSum, rhsSum, loose] <;> omega

theorem tri_defect : gDefect (tri s v) = (v : ℤ) - s := by
  simp [gDefect, defectAt, tri] <;> push_cast <;> ring
theorem five_defect : gDefect (five x s v) = (v : ℤ) - s - x - 6 := by
  simp [gDefect, defectAt, five] <;> push_cast <;> ring
theorem ctr_defect : gDefect (ctr s v b) = 2 * (b : ℤ) - v := by
  simp [gDefect, defectAt, ctr] <;> push_cast <;> ring
theorem ctrSw_defect : gDefect (ctrSw s v b) = (b : ℤ) + 2 * s := by
  simp [gDefect, defectAt, ctrSw] <;> push_cast <;> ring
theorem six_defect : gDefect (six y) = -((y : ℤ) + 11) := by
  simp [gDefect, defectAt, six] <;> push_cast <;> ring
theorem quad_defect : gDefect (quad x d) = 4 * (d : ℤ) := by
  simp [gDefect, defectAt, quad] <;> push_cast <;> ring
theorem loose_defect : gDefect (loose A B d) = (A : ℤ) - B + 2 * d := by
  simp [gDefect, defectAt, loose] <;> push_cast <;> ring

end shapes

/-! ## 2. Parameters (`N = 2n`) -/

/-- `σ`: least odd `> N/4` -/
def sig (n : ℕ) : ℕ := 2 * n / 4 + 1 + (2 * n / 4) % 2
/-- `τ`: greatest odd `≤ N/2` -/
def tau (n : ℕ) : ℕ := n - 1 + n % 2
/-- the square-gadget root of Design L v4: `s = ⌊√(87N/128)⌋`, `p = s` if odd else `s - 1`.
NB: differs from L2's `Residues.pOf` (`5N/8`); L2's general `ghost_field_of` applies. -/
def pD (n : ℕ) : ℕ :=
  if Nat.sqrt (87 * (2 * n) / 128) % 2 = 1 then Nat.sqrt (87 * (2 * n) / 128)
  else Nat.sqrt (87 * (2 * n) / 128) - 1
/-- `1` iff the square gadget is used (`n ≡ 1 mod 4`) -/
def gad (n : ℕ) : ℕ := if n % 4 = 1 then 1 else 0
/-- effective length of column `k` (column `p` loses cell 0 to the gadget) -/
def leff (n k : ℕ) : ℕ := colLen n k - (if n % 4 = 1 ∧ k = pD n then 1 else 0)
/-- `m` = number of odd effective column lengths -/
def mD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 2 == 1)).length
/-- `F` = number of effective lengths `≡ 1 (mod 4)` -/
def FD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 4 == 1)).length
/-- `H` = number of effective lengths `≡ 2 (mod 4)` -/
def HD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 4 == 2)).length
/-- `c = ⌊N/32⌋` -/
def cD (n : ℕ) : ℕ := 2 * n / 32
/-- `a = m - c` -/
def aD (n : ℕ) : ℕ := mD n - cD n
/-- sixes start `x₀ = 2σ + 4a + 4ε`, `ε = [n ≡ 1 mod 4]` -/
def x0 (n : ℕ) : ℕ := 2 * sig n + 4 * aD n + 4 * gad n
/-- five dominoes start `ξ = τ + 2c + 2` -/
def xi (n : ℕ) : ℕ := tau n + 2 * cD n + 2
/-- coin block start `x₁ = x₀ + 8H` -/
def x1 (n : ℕ) : ℕ := x0 n + 8 * HD n
/-- the hole `h = 3σ + 4a - 2F - 2` (junk) -/
def hole (n : ℕ) : ℕ := 3 * sig n + 4 * aD n - 2 * FD n - 2
/-- gadget exponent `e = σ + 2a` (and `2e = 2σ + 4a`) -/
def eD (n : ℕ) : ℕ := sig n + 2 * aD n

/-! ## 3. The pieces -/

/-- A-run: `s_i = σ + 2i`, `v_i = 2σ + 4(a-1-i)`, for `F ≤ i < a` -/
def triples (n : ℕ) : List SignedGroup :=
  (List.range (aD n - FD n)).map fun t =>
    tri (sig n + 2 * (FD n + t)) (2 * sig n + 4 * (aD n - 1 - (FD n + t)))
/-- fives, `i < F`: `x = ξ + 4i` with `s_i, v_i` of the A-run -/
def fives (n : ℕ) : List SignedGroup :=
  (List.range (FD n)).map fun i =>
    five (xi n + 4 * i) (sig n + 2 * i) (2 * sig n + 4 * (aD n - 1 - i))
/-- C-run data, `j < c`: `b' = τ + 2 + 2j`, `v' = 2τ - 4(c-1-j)`, `s' = v' - b'` -/
def cB (n j : ℕ) : ℕ := tau n + 2 + 2 * j
def cV (n j : ℕ) : ℕ := 2 * tau n - 4 * (cD n - 1 - j)
def cS (n j : ℕ) : ℕ := cV n j - cB n j
def ctrs (n : ℕ) : List SignedGroup :=
  (List.range (cD n)).map fun j => ctr (cS n j) (cV n j) (cB n j)
/-- C-run with the parity switch applied to `j = 0` -/
def ctrsSw (n : ℕ) : List SignedGroup :=
  (List.range (cD n)).map fun j =>
    if j = 0 then ctrSw (cS n j) (cV n j) (cB n j) else ctr (cS n j) (cV n j) (cB n j)
/-- sixes, `j < H`: windows `y = x₀ - 1 + 8j` -/
def sixes (n : ℕ) : List SignedGroup :=
  (List.range (HD n)).map fun j => six (x0 n - 1 + 8 * j)
/-- coins `1, 2, 4` (Design L v4): `V {x₁, x₁+4}` and the odds `x₁-1 .. x₁+17` -/
def coins (n : ℕ) : List SignedGroup :=
  [loose (x1 n) (x1 n + 3) 1, loose (x1 n + 9) (x1 n + 15) 2, loose (x1 n - 1) (x1 n + 7) 6]

/-- the free runs `(lo, hi, d)`: R1, R2, U, W', M'', M' (M' split at the hole `p²` with the
gadget: `p² ≤ 87N/128` lands in M' in Design L v4) -/
def runs (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(sig n + 2 * aD n + 2 * gad n, tau n - 4 * cD n, 2), (tau n - 2 * cD n + 2, tau n, 2),
   (3 * sig n + 4 * aD n, 2 * n - 1, 2), (x1 n + 8, 2 * tau n - 4 * cD n, 4),
   (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2)] ++
  (if n % 4 = 1 then
    [(xi n + 4 * FD n, pD n * pD n - 2, 2), (pD n * pD n + 2, x0 n - 3, 2)]
  else [(xi n + 4 * FD n, x0 n - 3, 2)])

/-- number of elements of a run -/
def runCount (r : ℕ × ℕ × ℕ) : ℕ := (r.2.1 - r.1) / r.2.2 + 1
/-- block quads of a run -/
def runQuads (r : ℕ × ℕ × ℕ) : List SignedGroup :=
  (List.range (runCount r / 4)).map fun t => quad (r.1 + 4 * r.2.2 * t) r.2.2
/-- first element after the quads -/
def runRest (r : ℕ × ℕ × ℕ) : ℕ := r.1 + 4 * r.2.2 * (runCount r / 4)
/-- spare pair start (remainder 2 or 3) -/
def runSpare (r : ℕ × ℕ × ℕ) : List ℕ := if 2 ≤ runCount r % 4 then [runRest r] else []
/-- single junk (remainder 1 or 3) -/
def runJunk (r : ℕ × ℕ × ℕ) : List ℕ :=
  if runCount r % 4 = 1 then [runRest r]
  else if runCount r % 4 = 3 then [runRest r + 2 * r.2.2] else []

/-- pair up spare pairs of step `d` into loose quads; an odd one out becomes two junk cells -/
def pairUp (d : ℕ) : List ℕ → List SignedGroup × List ℕ
  | A :: B :: l => (loose A B d :: (pairUp d l).1, (pairUp d l).2)
  | [A] => ([], [A, A + d])
  | [] => ([], [])

def spares (n d : ℕ) : List ℕ := ((runs n).filter (fun r => r.2.2 == d)).flatMap runSpare
def looses (n : ℕ) : List SignedGroup := (pairUp 2 (spares n 2)).1 ++ (pairUp 4 (spares n 4)).1
def quads (n : ℕ) : List SignedGroup := (runs n).flatMap runQuads
/-- all 4-groups in `verify.py`'s order: coins, loose, block quads -/
def allq (n : ℕ) : List SignedGroup := coins n ++ looses n ++ quads n

/-- the junk (column-1 singletons) of `verify.py`, before the leftover quads -/
def junkRaw (n : ℕ) : List ℕ :=
  (if n % 4 = 2 then [1] else []) ++ [hole n] ++ (runs n).flatMap runJunk ++
    (pairUp 2 (spares n 2)).2 ++ (pairUp 4 (spares n 4)).2

/-- column demand for an effective length `L`: one atom (`5, 6, 3` or none) then 4-groups -/
def demandOf (L : ℕ) : List ℕ :=
  if L % 4 = 1 then 5 :: List.replicate ((L - 5) / 4) 4
  else if L % 4 = 2 then 6 :: List.replicate ((L - 6) / 4) 4
  else if L % 4 = 3 then 3 :: List.replicate ((L - 3) / 4) 4
  else List.replicate (L / 4) 4

/-- number of 4-groups the columns `k ≥ 3` take -/
def qNeed (n : ℕ) : ℕ := ((colKeys n).map fun k => ((demandOf (leff n k)).filter (· == 4)).length).sum

/-- the atoms (one per column with `L ≢ 0 mod 4`) -/
def atoms (n : ℕ) (sw : Bool) : List SignedGroup :=
  fives n ++ sixes n ++ (if sw then ctrsSw n else ctrs n) ++ triples n

/-- Column 1 in the frozen interface holds singletons only: sorted junk, then the cells of the
leftover 4-groups (in `verify.py` these stay zero-sum quads; see HANDOFF.md, "column 1"). -/
def junk1 (n : ℕ) : List ℕ :=
  (junkRaw n).mergeSort (fun a b => decide (a ≤ b)) ++ ((allq n).drop (qNeed n)).flatMap (·.map Prod.fst)

/-- local copy of `Partition` (the structure lives in `PartitionPart.lean`) -/
structure DPartition where
  groups : List SignedGroup
  demand : ℕ → List ℕ
  junk : List ℕ
  j : ℕ
  e : ℕ

def designL0 (n : ℕ) (sw : Bool) : DPartition :=
  ⟨atoms n sw ++ (allq n).take (qNeed n), fun k => demandOf (leff n k), junk1 n, pD n, eD n⟩

def dSizes (n : ℕ) (P : DPartition) : List ℕ :=
  P.groups.map (fun g => (gDefect g).natAbs) ++ junkSizes (start1 n) P.junk

/-- switch iff the unswitched total defect is odd -/
def needSw (n : ℕ) : Bool := (dSizes n (designL0 n false)).sum % 2 == 1

/-- **Design L** as a partition -/
def designL (n : ℕ) : DPartition := designL0 n (needSw n)

/-! ## 4. The `zero` field -/

theorem cS_add (n j : ℕ) (hn : 4096 ≤ n) (hj : j < cD n) : cS n j + cB n j = cV n j := by
  unfold cS cV cB cD tau at *; omega

theorem pairUp_fst (d : ℕ) : ∀ l : List ℕ, ∀ g ∈ (pairUp d l).1, ∃ A B, g = loose A B d
  | A :: B :: l, g, hg => by
      simp only [pairUp, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨A, B, rfl⟩
      · exact pairUp_fst d l g hg
  | [_], g, hg => by simp [pairUp] at hg
  | [], g, hg => by simp [pairUp] at hg

theorem allq_zero (n : ℕ) : ∀ g ∈ allq n, ZeroSum g := by
  intro g hg
  simp only [allq, coins, looses, quads, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.mem_singleton, List.mem_flatMap, runQuads, List.not_mem_nil, or_false]
    at hg
  rcases hg with ((rfl | rfl | rfl) | hg | hg) | ⟨r, -, t, -, rfl⟩
  · exact loose_zero _ _ _
  · exact loose_zero _ _ _
  · exact loose_zero _ _ _
  · obtain ⟨A, B, rfl⟩ := pairUp_fst 2 _ g hg; exact loose_zero _ _ _
  · obtain ⟨A, B, rfl⟩ := pairUp_fst 4 _ g hg; exact loose_zero _ _ _
  · exact quad_zero _ _

theorem atoms_zero (n : ℕ) (hn : 4096 ≤ n) (sw : Bool) : ∀ g ∈ atoms n sw, ZeroSum g := by
  intro g hg
  simp only [atoms, fives, sixes, triples, ctrs, ctrsSw, List.mem_append, List.mem_map,
    List.mem_range] at hg
  rcases hg with ((⟨i, -, rfl⟩ | ⟨j, -, rfl⟩) | hg) | ⟨t, -, rfl⟩
  · exact five_zero _ _ _
  · exact six_zero _
  · cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      exact ctr_zero _ _ _ (cS_add n j hn hj)
    · simp only [↓reduceIte, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      split_ifs
      · exact ctrSw_zero _ _ _ (cS_add n j hn hj)
      · exact ctr_zero _ _ _ (cS_add n j hn hj)
  · exact tri_zero _ _

/-- **zero** (LEAN): every group of Design L is zero-sum. -/
theorem designL_zero (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ (designL n).groups, ZeroSum g := by
  intro g hg
  simp only [designL, designL0, List.mem_append] at hg
  rcases hg with hg | hg
  · exact atoms_zero n hn _ g hg
  · exact allq_zero n g (List.mem_of_mem_take hg)

/-! ## 5. Exact defects of the pieces (LEAN) -/

theorem ctrs_defect (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ ctrs n, gDefect g = 4 * (cD n : ℤ) := by
  intro g hg
  simp only [ctrs, List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  rw [ctr_defect]
  have := cS_add n j hn hj
  have h2 : cV n j + 4 * cD n = 2 * cB n j := by unfold cV cB cD tau at *; omega
  zify at h2 ⊢; omega

/-- the switched C-triple (`j = 0`): `b' + 2s' = 3τ - 8c + 6`, odd -/
theorem ctrSw0_defect (n : ℕ) (hn : 4096 ≤ n) :
    gDefect (ctrSw (cS n 0) (cV n 0) (cB n 0)) = 3 * (tau n : ℤ) - 8 * cD n + 6 := by
  rw [ctrSw_defect]
  have h1 : cS n 0 + 4 * cD n = tau n + 2 := by unfold cS cV cB cD tau; omega
  have h2 : cB n 0 = tau n + 2 := by unfold cB; omega
  zify at h1 h2; omega

theorem coins_defect (n : ℕ) : (coins n).map (fun g => gDefect g) = [-1, -2, 4] := by
  have h : 1 ≤ x1 n := by unfold x1 x0 sig; omega
  obtain ⟨y, hy⟩ : ∃ y, x1 n = y + 1 := ⟨x1 n - 1, by omega⟩
  simp only [coins, List.map_cons, List.map_nil, loose_defect, hy, Nat.add_sub_cancel]
  push_cast
  simp only [List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring⟩

theorem runs_step (n : ℕ) : ∀ r ∈ runs n, r.2.2 = 2 ∨ r.2.2 = 4 := by
  unfold runs; split_ifs <;> simp

theorem quads_defect (n : ℕ) : ∀ g ∈ quads n, (gDefect g).natAbs = 8 ∨ (gDefect g).natAbs = 16 := by
  intro g hg
  simp only [quads, List.mem_flatMap, runQuads, List.mem_map, List.mem_range] at hg
  obtain ⟨r, hr, t, -, rfl⟩ := hg
  rw [quad_defect]
  rcases runs_step n r hr with h | h <;> rw [h] <;> simp

theorem fives_defect (n : ℕ) : ∀ i < FD n,
    gDefect (five (xi n + 4 * i) (sig n + 2 * i) (2 * sig n + 4 * (aD n - 1 - i))) =
      ((2 * sig n + 4 * (aD n - 1 - i) : ℕ) : ℤ) - (sig n + 2 * i : ℕ) - (xi n + 4 * i : ℕ) - 6 :=
  fun _ _ => five_defect _ _ _

theorem triples_defect (n : ℕ) : ∀ i, gDefect (tri (sig n + 2 * i) (2 * sig n + 4 * (aD n - 1 - i))) =
      ((2 * sig n + 4 * (aD n - 1 - i) : ℕ) : ℤ) - (sig n + 2 * i : ℕ) :=
  fun _ => tri_defect _ _

theorem sixes_defect (n : ℕ) : ∀ j, gDefect (six (x0 n - 1 + 8 * j)) =
    -(((x0 n - 1 + 8 * j : ℕ) : ℤ) + 11) := fun _ => six_defect _

/-! ## 5b. The `len` field for columns `k ≥ 3` (LEAN) -/

theorem demandOf_sum (L : ℕ) (h : 3 ≤ L) : (demandOf L).sum = L := by
  unfold demandOf; split_ifs <;> simp [List.sum_replicate] <;> omega

theorem colLen_ge_of (n k t : ℕ) (hk : 1 ≤ k) (h : 2 ^ t * k ≤ 2 * n) : t + 1 ≤ colLen n k := by
  unfold colLen
  have h1 : 2 ^ t ≤ 2 * n / k := (Nat.le_div_iff_mul_le (by omega)).2 h
  have h2 : t ≤ Nat.log 2 (2 * n / k) := Nat.le_log_of_pow_le (by norm_num) h1
  omega

theorem mem_colKeys {n k : ℕ} (hk : k ∈ colKeys n) : k % 2 = 1 ∧ 3 ≤ k ∧ 4 * k ≤ 2 * n := by
  simp only [colKeys, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hk
  omega

theorem pD_bounds (n : ℕ) (hn : 4096 ≤ n) : 1 ≤ pD n ∧ 8 * pD n ≤ 2 * n := by
  set s := Nat.sqrt (87 * (2 * n) / 128) with hs
  have hs1 := Nat.sqrt_le' (87 * (2 * n) / 128)
  have hs2 := Nat.lt_succ_sqrt' (87 * (2 * n) / 128)
  rw [← hs] at hs1 hs2
  have hp : pD n ≤ s ∧ s ≤ pD n + 1 := by unfold pD; rw [← hs]; split_ifs <;> omega
  have hd := Nat.div_mul_le_self (87 * (2 * n)) 128
  have hd2 := Nat.lt_div_mul_add (a := 87 * (2 * n)) (b := 128) (by norm_num)
  have hs3 : 2 ≤ s := by
    by_contra h
    interval_cases s <;> simp at hs2 <;> omega
  refine ⟨by omega, ?_⟩
  by_contra h
  have h8 : 2 * n < 8 * s := by omega
  have : 4 * n * n < 64 * (s * s) := by nlinarith
  nlinarith

/-- **len**, columns `k ≥ 3` (LEAN): each demand fills its column after the gadget cell. -/
theorem designL_len_cols (n : ℕ) (hn : 4096 ≤ n) : ∀ k ∈ colKeys n,
    (if n % 4 = 1 ∧ k = pD n then 1 else 0) + ((designL n).demand k).sum = colLen n k := by
  intro k hk
  obtain ⟨_, hk3, hk4⟩ := mem_colKeys hk
  have hL : 3 ≤ colLen n k := colLen_ge_of n k 2 (by omega) (by simpa using hk4)
  show (if n % 4 = 1 ∧ k = pD n then 1 else 0) + (demandOf (leff n k)).sum = colLen n k
  by_cases hp : n % 4 = 1 ∧ k = pD n
  · obtain ⟨h1, h8⟩ := pD_bounds n hn
    have hL4 : 4 ≤ colLen n k := colLen_ge_of n k 3 (by omega) (by rw [hp.2]; simpa using h8)
    have hl : leff n k = colLen n k - 1 := by unfold leff; rw [if_pos hp]
    rw [hl, demandOf_sum _ (by omega), if_pos hp]; omega
  · have hl : leff n k = colLen n k := by unfold leff; rw [if_neg hp]; simp
    rw [hl, demandOf_sum _ hL, if_neg hp]; simp

/-! ## 5c. `lvDistinct` and `parity` (LEAN) -/

theorem cD_ge (n : ℕ) (hn : 4096 ≤ n) : 256 ≤ cD n := by unfold cD; omega

/-- **lvDistinct** for the Design L levels -/
theorem designL_lvDistinct (n K8 K16 c' : ℕ) (hn : 4096 ≤ n) :
    ([(K8, 8), (K16, 16), (c', 4 * cD n)].map Prod.snd).Nodup := by
  have := cD_ge n hn
  simp <;> omega

theorem natAbs_eq_of {z : ℤ} {k : ℕ} (h : z = k) : z.natAbs = k := by rw [h]; rfl

theorem ctrsSw_sum (n : ℕ) (hn : 4096 ≤ n) :
    ((ctrsSw n).map fun g => (gDefect g).natAbs).sum + 4 * cD n =
    ((ctrs n).map fun g => (gDefect g).natAbs).sum + (3 * tau n - 8 * cD n + 6) := by
  have hc := cD_ge n hn
  have ht : 8 * cD n ≤ 3 * tau n := by unfold cD tau; omega
  have h0 : (gDefect (ctrSw (cS n 0) (cV n 0) (cB n 0))).natAbs = 3 * tau n - 8 * cD n + 6 :=
    natAbs_eq_of (by rw [ctrSw0_defect n hn]; push_cast [ht]; ring)
  have h1 : (gDefect (ctr (cS n 0) (cV n 0) (cB n 0))).natAbs = 4 * cD n :=
    natAbs_eq_of (by
      rw [ctrs_defect n hn _ (by
        simp only [ctrs, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩)]
      push_cast; ring)
  obtain ⟨c', hc'⟩ : ∃ c', cD n = c' + 1 := ⟨cD n - 1, by omega⟩
  unfold ctrsSw ctrs
  rw [hc', List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map, ↓reduceIte, if_true]
  rw [← hc', h0, h1]
  have htail : ((List.range c').map ((fun g => (gDefect g).natAbs) ∘
        (fun j => if j = 0 then ctrSw (cS n j) (cV n j) (cB n j) else ctr (cS n j) (cV n j) (cB n j))
        ∘ Nat.succ)) =
      (List.range c').map ((fun g => (gDefect g).natAbs) ∘
        (fun j => ctr (cS n j) (cV n j) (cB n j)) ∘ Nat.succ) := by
    apply List.map_congr_left
    intro j _
    simp
  rw [htail]
  omega

/-- **parity** (LEAN): the total defect of Design L is even. -/
theorem designL_parity (n : ℕ) (hn : 4096 ≤ n) : Even (dSizes n (designL n)).sum := by
  unfold designL
  cases hsw : needSw n
  · unfold needSw at hsw
    rw [Nat.even_iff]
    simpa using hsw
  · unfold needSw at hsw
    have hodd : (dSizes n (designL0 n false)).sum % 2 = 1 := by simpa using hsw
    have key := ctrsSw_sum n hn
    have ht : 8 * cD n ≤ 3 * tau n := by unfold cD tau; omega
    have htau : tau n % 2 = 1 := by unfold tau; omega
    simp only [dSizes, designL0, atoms, Bool.false_eq_true, ↓reduceIte, List.map_append,
      List.sum_append] at hodd ⊢
    rw [Nat.even_iff]
    omega

/-! ## 5d. `ghost` (LEAN): the root `p` of Design L v4 -/

/-- **ghost** for Design L v4 (Lemma 5 of PROOF.md, the part the interface needs). -/
theorem designL_ghost (n : ℕ) (hn : 4096 ≤ n) :
    pD n ∈ colKeys n ∧ 2 * n < 4 * (pD n * pD n) ∧ pD n * pD n ≤ 2 * n := by
  obtain ⟨_, h8⟩ := pD_bounds n hn
  set X := 87 * (2 * n) / 128 with hX
  set s := Nat.sqrt X with hs
  set p := pD n with hpd
  have hs1 : s * s ≤ X := Nat.sqrt_le X
  have hs2 : X < (s + 1) * (s + 1) := Nat.lt_succ_sqrt X
  have h74 : 74 ≤ s := by
    rw [hs]; apply Nat.le_sqrt.2; rw [hX]; omega
  have hp : p ≤ s ∧ s ≤ p + 1 ∧ p % 2 = 1 := by
    rw [hpd]; unfold pD; rw [← hX, ← hs]; split_ifs <;> omega
  have e1 : p * p ≤ s * s := Nat.mul_le_mul hp.1 hp.1
  have e2 : (s + 1) * (s + 1) ≤ (p + 2) * (p + 2) := Nat.mul_le_mul (by omega) (by omega)
  have e3 : (p + 2) * (p + 2) = p * p + 4 * p + 4 := by ring
  have e4 : 73 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  refine ⟨?_, by omega, by omega⟩
  simp only [colKeys, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  omega

/-! ## 5e. `bank1`, `bank2`, `bank4` (LEAN): the coins are among the groups -/

theorem demandOf_fours (L : ℕ) (h : 11 ≤ L) : 2 ≤ ((demandOf L).filter (· == 4)).length := by
  unfold demandOf
  split_ifs <;> simp [List.filter_cons, List.filter_replicate] <;> omega

theorem colKeys_filter_le5 (n : ℕ) (hn : 4096 ≤ n) : (colKeys n).filter (· ≤ 5) = [3, 5] := by
  unfold colKeys
  obtain ⟨r, hr⟩ : ∃ r, n / 2 + 1 = 6 + r := ⟨n / 2 + 1 - 6, by omega⟩
  rw [hr, List.range_add, List.filter_append, List.filter_append]
  have h2 : ((List.map (fun x => 6 + x) (List.range r)).filter
      (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)).filter (· ≤ 5) = [] := by
    rw [List.filter_filter, List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.decide_and]
    simp
    intros
    omega
  rw [h2, List.append_nil]
  have a12 : 12 ≤ 2 * n := by omega
  have a20 : 20 ≤ 2 * n := by omega
  simp [List.range_succ, List.filter_append, List.filter_cons, a12, a20]

theorem pD_gt5 (n : ℕ) (hn : 4096 ≤ n) : 5 < pD n := by
  obtain ⟨_, h2, _⟩ := designL_ghost n hn
  by_contra h
  have : pD n * pD n ≤ 5 * pD n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem qNeed_ge (n : ℕ) (hn : 4096 ≤ n) : 3 ≤ qNeed n := by
  have h5 := pD_gt5 n hn
  have hsub : ((colKeys n).filter (· ≤ 5)).Sublist (colKeys n) := List.filter_sublist
  rw [colKeys_filter_le5 n hn] at hsub
  have hle := (hsub.map (fun k => ((demandOf (leff n k)).filter (· == 4)).length)).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  have l3 : leff n 3 = colLen n 3 := by unfold leff; rw [if_neg (by omega)]; rfl
  have l5 : leff n 5 = colLen n 5 := by unfold leff; rw [if_neg (by omega)]; rfl
  have c3 : 11 ≤ colLen n 3 := colLen_ge_of n 3 10 (by omega) (by norm_num; omega)
  have c5 : 11 ≤ colLen n 5 := colLen_ge_of n 5 10 (by omega) (by norm_num; omega)
  have f3 := demandOf_fours (leff n 3) (by omega)
  have f5 := demandOf_fours (leff n 5) (by omega)
  unfold qNeed
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  omega

theorem coins_mem (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ coins n, g ∈ (designL n).groups := by
  intro g hg
  have hq := qNeed_ge n hn
  show g ∈ atoms n (needSw n) ++ (allq n).take (qNeed n)
  apply List.mem_append_right
  unfold allq
  obtain ⟨r, hr⟩ : ∃ r, qNeed n = (coins n).length + r := ⟨qNeed n - 3, by simp [coins]; omega⟩
  rw [List.append_assoc, hr, List.take_append]
  exact List.mem_append_left _ (by rw [List.take_of_length_le (by omega)]; exact hg)

theorem x1_pos (n : ℕ) : 1 ≤ x1 n := by unfold x1 x0 sig; omega

/-- **bank1, bank2, bank4** for Design L v4 -/
theorem designL_bank (n : ℕ) (hn : 4096 ≤ n) :
    1 ∈ dSizes n (designL n) ∧ 2 ∈ dSizes n (designL n) ∧ 1 ≤ (dSizes n (designL n)).count 4 := by
  have h1 := x1_pos n
  have m1 := coins_mem n hn (loose (x1 n) (x1 n + 3) 1) (by simp [coins])
  have m2 := coins_mem n hn (loose (x1 n + 9) (x1 n + 15) 2) (by simp [coins])
  have m4 := coins_mem n hn (loose (x1 n - 1) (x1 n + 7) 6) (by simp [coins])
  have d1 : (gDefect (loose (x1 n) (x1 n + 3) 1)).natAbs = 1 := by
    rw [loose_defect]; push_cast; ring_nf; rfl
  have d2 : (gDefect (loose (x1 n + 9) (x1 n + 15) 2)).natAbs = 2 := by
    rw [loose_defect]; push_cast; ring_nf; rfl
  have d4 : (gDefect (loose (x1 n - 1) (x1 n + 7) 6)).natAbs = 4 := by
    rw [loose_defect]; push_cast [h1]; ring_nf; rfl
  have k : ∀ g ∈ (designL n).groups, (gDefect g).natAbs ∈ dSizes n (designL n) := fun g hg =>
    List.mem_append_left _ (List.mem_map_of_mem hg)
  refine ⟨d1 ▸ k _ m1, d2 ▸ k _ m2, List.count_pos_iff.2 (d4 ▸ k _ m4)⟩

#print axioms designL_bank

/-! ## 5f. `bankLv` (LEAN): levels `[(count 8, 8), (count 16, 16), (c - 1, 4c)]` -/

theorem ctrsX_count (n : ℕ) (hn : 4096 ≤ n) (sw : Bool) :
    cD n - 1 ≤ ((if sw then ctrsSw n else ctrs n).map (fun g => (gDefect g).natAbs)).count (4 * cD n) := by
  have hc := cD_ge n hn
  obtain ⟨k, hk⟩ : ∃ k, cD n = k + 1 := ⟨cD n - 1, by omega⟩
  set T : List SignedGroup :=
    (List.range k).map fun j => ctr (cS n (j + 1)) (cV n (j + 1)) (cB n (j + 1)) with hT
  have hTmem : ∀ g ∈ T, (gDefect g).natAbs = 4 * cD n := by
    intro g hg
    have hg' : g ∈ ctrs n := by
      simp only [hT, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      simp only [ctrs, List.mem_map, List.mem_range]
      exact ⟨j + 1, by omega, rfl⟩
    rw [ctrs_defect n hn g hg']
    rfl
  have hsplit : ∃ X, (if sw then ctrsSw n else ctrs n) = X :: T := by
    cases sw
    · refine ⟨ctr (cS n 0) (cV n 0) (cB n 0), ?_⟩
      simp only [Bool.false_eq_true, ite_false, ctrs, hk, List.range_succ_eq_map, List.map_cons,
        List.map_map, hT]
      rfl
    · refine ⟨ctrSw (cS n 0) (cV n 0) (cB n 0), ?_⟩
      simp only [ite_true, ctrsSw, hk, List.range_succ_eq_map, List.map_cons, List.map_map, hT]
      simp
  obtain ⟨X, hX⟩ := hsplit
  rw [hX, List.map_cons]
  have hcnt : (T.map (fun g => (gDefect g).natAbs)).count (4 * cD n) = k := by
    rw [List.count_eq_length.mpr]
    · simp [hT]
    · intro b hb
      simp only [List.mem_map] at hb
      obtain ⟨g, hg, rfl⟩ := hb
      exact (hTmem g hg).symm
  have := (List.sublist_cons_self (gDefect X).natAbs
    (T.map (fun g => (gDefect g).natAbs))).count_le (4 * cD n)
  omega

theorem ctrsX_sub (n : ℕ) (sw : Bool) :
    ((if sw then ctrsSw n else ctrs n).map (fun g => (gDefect g).natAbs)).Sublist
      (dSizes n (designL0 n sw)) := by
  unfold dSizes designL0 atoms
  simp only [List.map_append, List.append_assoc]
  exact (List.sublist_append_left _ _).trans
    ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

/-- **bankLv** for Design L with levels `[(count 8, 8), (count 16, 16), (c - 1, 4c)]` -/
theorem designL_bankLv (n : ℕ) (hn : 4096 ≤ n) :
    ∀ q ∈ [((dSizes n (designL n)).count 8, 8), ((dSizes n (designL n)).count 16, 16),
      (cD n - 1, 4 * cD n)], q.1 ≤ (dSizes n (designL n)).count q.2 := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact le_refl _
  · exact le_refl _
  · exact (ctrsX_count n hn (needSw n)).trans ((ctrsX_sub n (needSw n)).count_le _)

#print axioms designL_bankLv

/-! ## 6. TESTED: numerical check of the remaining fields on sample `n` (`#eval`) -/

def srt (l : List ℕ) : List ℕ := l.mergeSort (fun a b => decide (a ≤ b))

def dExps (n : ℕ) (P : DPartition) : List ℕ :=
  (P.groups.flatMap id).map Prod.fst ++ P.junk ++ (if n % 4 = 1 then [P.e, 2 * P.e] else [])

def report (n : ℕ) : String :=
  let P := designL n
  let zero := P.groups.all (fun g => lhsSum g == rhsSum g)
  let cover := srt (dExps n P) == srt (expList n P.j)
  let lenk := (colKeys n).all (fun k =>
    (if n % 4 = 1 ∧ k = P.j then 1 else 0) + (P.demand k).sum == colLen n k)
  let len1 := start1 n + P.junk.length == colLen n 1
  let sm := srt (P.groups.map List.length) == srt ((colKeys n).flatMap P.demand)
  let par := (dSizes n P).sum % 2 == 0
  s!"n={n} zero={zero} cover={cover} lenk={lenk} len1={len1} sizes={sm} parity={par} m={mD n} F={FD n} H={HD n} c={cD n} a={aD n} junkRaw={(junkRaw n).length} junk1={P.junk.length} q={(allq n).length} qNeed={qNeed n} sw={needSw n} p={pD n}"

#eval report 4096
#eval report 4097
#eval report 4098
#eval report 4099
#eval report 5001
#eval report 6002
#eval report 10001

#print axioms designL_zero
#print axioms ctrs_defect
#print axioms coins_defect
#print axioms quads_defect
#print axioms designL_len_cols
#print axioms designL_lvDistinct
#print axioms designL_parity
#print axioms designL_ghost

end PowerProducts.DesignL

/-!
# Exact-cover engine for the binary design (research/binary_cover; scratch, not in the library)

Goal: turn "the cells are a bounded number of explicit pieces, each an interval condition plus a
congruence" into the permutation statement of the specification,
`isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true`, or into
`(layoutExps n L).Perm (expList n L.j)` of `research/binary_final/Obligations.lean`.

## Part 1: generic criteria
* `isPermOfRange_of_nodup_mem`: nodup + membership `1 ≤ x ≤ m`  ⇒ `isPermOfRange`.
* `isPermOfRange_of_cover`: length `≤ m` + every `x ∈ [1, m]` occurs ⇒ `isPermOfRange`
  (no nodup, no disjointness: counting replaces them).
* `isPermOfRange_congr`: `isPermOfRange` only depends on the list up to `List.Perm`.
* `perm_of_nodup_mem`, `perm_of_cover`: the same with an arbitrary nodup target list.

## Part 2: pieces
* `Piece`: cells, a membership predicate, `mem`, `nodup`.
* `perm_of_pieces`: pairwise disjoint predicates whose union is the target ⇒ the concatenation is
  a permutation of the target. `isPermOfRange_of_pieces`: the target `1..m`.
* `O2_exactCover_proof`: obligation O2 of `research/binary_final/Obligations.lean`, verbatim.
-/

namespace PowerProducts.Cover

open PowerProducts

/-! ## Part 1: generic criteria -/

/-- Two nodup lists with the same members are permutations of each other (restated). -/
theorem perm_of_nodup_mem {xs target : List ℕ} (hnd : xs.Nodup) (ht : target.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ x ∈ target) : xs.Perm target :=
  (List.perm_ext_iff_of_nodup hnd ht).mpr hmem

/-- Counting version: a list that is not longer than the nodup target and contains every element
of the target is a permutation of it. No nodup or disjointness hypothesis on `xs`. -/
theorem perm_of_cover {xs target : List ℕ} (ht : target.Nodup)
    (hlen : xs.length ≤ target.length) (hcov : ∀ x ∈ target, x ∈ xs) : xs.Perm target :=
  ((List.subperm_of_subset ht hcov).perm_of_length_le hlen).symm

/-- **Generic theorem.** A nodup list whose members are exactly `1, …, m` passes the
specification's check `isPermOfRange`. -/
theorem isPermOfRange_of_nodup_mem {xs : List ℕ} {m : ℕ} (hnd : xs.Nodup)
    (hmem : ∀ x, x ∈ xs ↔ 1 ≤ x ∧ x ≤ m) : isPermOfRange xs m = true := by
  rw [isPermOfRange_iff]
  refine perm_of_nodup_mem hnd List.nodup_range' (fun x => ?_)
  rw [hmem, List.mem_range'_1]
  omega

/-- **Generic theorem, counting version.** At most `m` entries, and every `x ∈ [1, m]` occurs. -/
theorem isPermOfRange_of_cover {xs : List ℕ} {m : ℕ} (hlen : xs.length ≤ m)
    (hcov : ∀ x, 1 ≤ x → x ≤ m → x ∈ xs) : isPermOfRange xs m = true := by
  rw [isPermOfRange_iff]
  refine perm_of_cover List.nodup_range' (by simpa using hlen) (fun x hx => ?_)
  rw [List.mem_range'_1] at hx
  exact hcov x hx.1 (by omega)

/-- `isPermOfRange` is invariant under permutations of the list. -/
theorem isPermOfRange_congr {xs ys : List ℕ} {m : ℕ} (h : xs.Perm ys) :
    isPermOfRange xs m = isPermOfRange ys m := by
  rw [Bool.eq_iff_iff, isPermOfRange_iff, isPermOfRange_iff]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

/-- Transfer along a permutation. -/
theorem isPermOfRange_of_perm {xs ys : List ℕ} {m : ℕ} (h : xs.Perm ys)
    (hy : isPermOfRange ys m = true) : isPermOfRange xs m = true := by
  rw [isPermOfRange_congr h]; exact hy

/-- The flattened pairs are, up to order, the first components followed by the second ones. -/
theorem flattenPairs_perm_fst_snd (ps : List (ℕ × ℕ)) :
    (flattenPairs ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [flattenPairs_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons a ?_
    exact (List.Perm.cons b ih).trans List.perm_middle.symm

/-- Membership in the flattened pairs of both sides. -/
theorem mem_flattenPairs_append {x : ℕ} {lhs rhs : List (ℕ × ℕ)} :
    x ∈ flattenPairs (lhs ++ rhs) ↔
      (∃ p ∈ lhs, x = p.1 ∨ x = p.2) ∨ (∃ p ∈ rhs, x = p.1 ∨ x = p.2) := by
  rw [flattenPairs_append, List.mem_append, mem_flattenPairs, mem_flattenPairs]

/-- **Specification-level criterion, counting version.** `lhs` and `rhs` have at most `n` pairs in
total and every `x ∈ [1, 2n]` is a base or an exponent of some pair. -/
theorem valid_of_cover {n : ℕ} {lhs rhs : List (ℕ × ℕ)} (hlen : lhs.length + rhs.length ≤ n)
    (hcov : ∀ x, 1 ≤ x → x ≤ 2 * n → x ∈ flattenPairs (lhs ++ rhs)) :
    isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true :=
  isPermOfRange_of_cover (by simp; omega) hcov

/-- **Specification-level criterion, bases/exponents version.** Bases and exponents of all pairs
together are a permutation of a list `cells` that passes the check. -/
theorem valid_of_bases_exps {n : ℕ} {lhs rhs : List (ℕ × ℕ)} {cells : List ℕ}
    (hperm : ((lhs ++ rhs).map Prod.fst ++ (lhs ++ rhs).map Prod.snd).Perm cells)
    (hcells : isPermOfRange cells (2 * n) = true) :
    isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true :=
  isPermOfRange_of_perm ((flattenPairs_perm_fst_snd _).trans hperm) hcells

/-! ## Part 2: pieces -/

/-- A piece of a cover: a list of cells without repetition and a predicate describing exactly
which numbers occur. Keep `P` a plain arithmetic statement (interval + congruence with literal
modulus) so that `omega` can decide disjointness and coverage. -/
structure Piece where
  /-- the cells, in the order in which the construction lists them -/
  cells : List ℕ
  /-- the membership predicate -/
  P : ℕ → Prop
  mem : ∀ x, x ∈ cells ↔ P x
  nodup : cells.Nodup

namespace Piece

/-- Pairwise disjointness of the predicates of a list of pieces, as plain `∀`-statements. -/
def PairwiseDisjoint (ps : List Piece) : Prop :=
  ps.Pairwise (fun p q => ∀ x, p.P x → q.P x → False)

/-- All cells of a list of pieces. -/
def allCells (ps : List Piece) : List ℕ := ps.flatMap Piece.cells

theorem mem_allCells {ps : List Piece} {x : ℕ} : x ∈ allCells ps ↔ ∃ p ∈ ps, p.P x := by
  simp only [allCells, List.mem_flatMap]
  exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, hp, (p.mem x).mp hx⟩, fun ⟨p, hp, hx⟩ => ⟨p, hp, (p.mem x).mpr hx⟩⟩

theorem nodup_allCells {ps : List Piece} (hd : PairwiseDisjoint ps) : (allCells ps).Nodup := by
  unfold allCells
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => p.nodup, hd.imp ?_⟩
  intro p q hpq
  simp only [Function.onFun, List.disjoint_left]
  intro x hxp hxq
  exact hpq x ((p.mem x).mp hxp) ((q.mem x).mp hxq)

/-- The empty piece. -/
def empty : Piece := ⟨[], fun _ => False, by simp, List.nodup_nil⟩

/-- The union of two disjoint pieces is a piece (cells concatenated, predicates joined by `∨`). -/
def union (p q : Piece) (h : ∀ x, p.P x → q.P x → False) : Piece where
  cells := p.cells ++ q.cells
  P := fun x => p.P x ∨ q.P x
  mem := fun x => by rw [List.mem_append, p.mem, q.mem]
  nodup := List.Nodup.append p.nodup q.nodup
    (fun x hxp hxq => h x ((p.mem x).mp hxp) ((q.mem x).mp hxq))

/-- A piece with its predicate replaced by an equivalent one (e.g. an `omega`-friendly form). -/
def congr (p : Piece) (Q : ℕ → Prop) (h : ∀ x, p.P x ↔ Q x) : Piece :=
  ⟨p.cells, Q, fun x => (p.mem x).trans (h x), p.nodup⟩

/-- A piece with its cells reordered. -/
def reorder (p : Piece) (l : List ℕ) (h : l.Perm p.cells) : Piece :=
  ⟨l, p.P, fun x => (h.mem_iff).trans (p.mem x), h.nodup_iff.mpr p.nodup⟩

/-- A piece from any nodup list (predicate: membership). -/
def ofList (l : List ℕ) (h : l.Nodup) : Piece := ⟨l, fun x => x ∈ l, fun _ => Iff.rfl, h⟩

end Piece

open Piece in
/-- **Pieces ⇒ permutation of a target.** Pairwise disjoint pieces whose predicates cover
exactly the members of a nodup `target`: the concatenation of the cells is a permutation of
`target`. -/
theorem perm_of_pieces {ps : List Piece} {target : List ℕ} (ht : target.Nodup)
    (hd : PairwiseDisjoint ps) (hcov : ∀ x, x ∈ target ↔ ∃ p ∈ ps, p.P x) :
    (allCells ps).Perm target :=
  perm_of_nodup_mem (nodup_allCells hd) ht (fun x => mem_allCells.trans (hcov x).symm)

open Piece in
/-- **Pieces ⇒ `isPermOfRange`.** Pairwise disjoint pieces whose predicates cover exactly
`1, …, m`. -/
theorem isPermOfRange_of_pieces {ps : List Piece} {m : ℕ} (hd : PairwiseDisjoint ps)
    (hcov : ∀ x, (1 ≤ x ∧ x ≤ m) ↔ ∃ p ∈ ps, p.P x) :
    isPermOfRange (allCells ps) m = true :=
  isPermOfRange_of_nodup_mem (nodup_allCells hd) (fun x => mem_allCells.trans (hcov x).symm)

open Piece in
/-- **Pieces ⇒ `Solution.valid`.** The flattened pairs are, up to order, the cells of pairwise
disjoint pieces covering exactly `1, …, 2n`. -/
theorem valid_of_pieces {n : ℕ} {lhs rhs : List (ℕ × ℕ)} {ps : List Piece}
    (hperm : (flattenPairs (lhs ++ rhs)).Perm (allCells ps)) (hd : PairwiseDisjoint ps)
    (hcov : ∀ x, (1 ≤ x ∧ x ≤ 2 * n) ↔ ∃ p ∈ ps, p.P x) :
    isPermOfRange (flattenPairs (lhs ++ rhs)) (2 * n) = true :=
  isPermOfRange_of_perm hperm (isPermOfRange_of_pieces hd hcov)

/-- **Obligation O2** of `research/binary_final/Obligations.lean` (statement copied verbatim from
`PowerProducts.BinaryObligations.O2_exactCover`). -/
theorem O2_exactCover_proof :
    ∀ (pieces : List (List ℕ × (ℕ → Bool))) (target : List ℕ), target.Nodup →
      (∀ q ∈ pieces, q.1.Nodup ∧ ∀ x, x ∈ q.1 ↔ q.2 x = true) →
      pieces.Pairwise (fun a b => ∀ x, ¬ (a.2 x = true ∧ b.2 x = true)) →
      (∀ x, x ∈ target ↔ ∃ q ∈ pieces, q.2 x = true) →
      (pieces.flatMap Prod.fst).Perm target := by
  intro pieces target ht hq hd hcov
  refine perm_of_nodup_mem ?_ ht (fun x => ?_)
  · rw [List.nodup_flatMap]
    refine ⟨fun q hqm => (hq q hqm).1, ?_⟩
    refine (List.Pairwise.and_mem.mp hd).imp ?_
    rintro a b ⟨ha, hb, hab⟩
    simp only [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    exact hab x ⟨((hq a ha).2 x).mp hxa, ((hq b hb).2 x).mp hxb⟩
  · rw [hcov, List.mem_flatMap]
    exact ⟨fun ⟨q, hqm, hx⟩ => ⟨q, hqm, ((hq q hqm).2 x).mp hx⟩,
      fun ⟨q, hqm, hx⟩ => ⟨q, hqm, ((hq q hqm).2 x).mpr hx⟩⟩

end PowerProducts.Cover


/-! ## Part 3a: binary columns (generic) -/

namespace PowerProducts.Cover

/-- Unique binary decomposition: `k·2^i = k'·2^i'` with `k`, `k'` odd forces `k = k'`, `i = i'`. -/
theorem odd_mul_two_pow_inj {k k' : ℕ} (hk : k % 2 = 1) (hk' : k' % 2 = 1) :
    ∀ {i i' : ℕ}, k * 2 ^ i = k' * 2 ^ i' → k = k' ∧ i = i'
  | 0, 0, h => by simpa using h
  | 0, i' + 1, h => by simp only [pow_succ, pow_zero, mul_one, ← mul_assoc] at h; omega
  | i + 1, 0, h => by simp only [pow_succ, pow_zero, mul_one, ← mul_assoc] at h; omega
  | i + 1, i' + 1, h => by
      simp only [pow_succ, ← mul_assoc] at h
      have := odd_mul_two_pow_inj hk hk' (i := i) (i' := i') (by omega)
      omega

/-- Every positive number is `k·2^i` with `k` odd. -/
theorem exists_odd_mul_two_pow : ∀ x : ℕ, 1 ≤ x → ∃ k i, k % 2 = 1 ∧ x = k * 2 ^ i := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · obtain ⟨k, i, hk, hki⟩ := ih (x / 2) (by omega) (by omega)
      exact ⟨k, i + 1, hk, by rw [pow_succ, ← mul_assoc]; omega⟩
    · exact ⟨x, 0, h, by simp⟩

/-- For `x = k·2^i ≤ N` with `k` odd: `4k ≤ N` is a linear condition on `x`. -/
theorem four_mul_odd_le_iff {k i N x : ℕ} (hk : k % 2 = 1) (hx : x = k * 2 ^ i) (hN : x ≤ N) :
    4 * k ≤ N ↔ (x % 2 = 1 → 4 * x ≤ N) ∧ (x % 4 = 2 → 2 * x ≤ N) := by
  rcases i with _ | _ | i
  · simp at hx; subst hx; omega
  · simp at hx; omega
  · have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : k ≤ k * 2 ^ i := Nat.le_mul_of_pos_right k hpos
    have hx' : x = 4 * (k * 2 ^ i) := by rw [hx]; ring
    generalize k * 2 ^ i = y at hx' hle
    omega

/-- The cells of the columns `k ∈ ks`: column `k` consists of `k, 2k, …, k·2^(L k − 1)`. -/
def columnCells (ks : List ℕ) (L : ℕ → ℕ) : List ℕ :=
  ks.flatMap (fun k => (List.range (L k)).map (fun i => k * 2 ^ i))

theorem mem_columnCells {ks : List ℕ} {L : ℕ → ℕ} {x : ℕ} :
    x ∈ columnCells ks L ↔ ∃ k ∈ ks, ∃ i < L k, x = k * 2 ^ i := by
  simp only [columnCells, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩; exact ⟨k, hk, i, hi, rfl⟩
  · rintro ⟨k, hk, i, hi, rfl⟩; exact ⟨k, hk, i, hi, rfl⟩

theorem nodup_columnCells {ks : List ℕ} {L : ℕ → ℕ} (hks : ks.Nodup)
    (hodd : ∀ k ∈ ks, k % 2 = 1) : (columnCells ks L).Nodup := by
  unfold columnCells
  rw [List.nodup_flatMap]
  constructor
  · intro k hk
    refine List.Nodup.map ?_ List.nodup_range
    intro i i' h
    exact (odd_mul_two_pow_inj (hodd k hk) (hodd k hk) h).2
  · refine (List.Pairwise.and_mem.mp hks).imp ?_
    rintro k k' ⟨hk, hk', hne⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro x ⟨i, _, rfl⟩ ⟨i', _, h⟩
    exact hne (odd_mul_two_pow_inj (hodd k hk) (hodd k' hk') h.symm).1

theorem length_columnCells (ks : List ℕ) (L : ℕ → ℕ) :
    (columnCells ks L).length = (ks.map L).sum := by
  simp [columnCells, List.length_flatMap]

/-- **Column piece.** The columns of the odd numbers `k ∈ ks` with `L k` cells each. -/
def Piece.columns (ks : List ℕ) (L : ℕ → ℕ) (hks : ks.Nodup) (hodd : ∀ k ∈ ks, k % 2 = 1) :
    Piece :=
  ⟨columnCells ks L, fun x => ∃ k ∈ ks, ∃ i < L k, x = k * 2 ^ i, fun _ => mem_columnCells,
    nodup_columnCells hks hodd⟩

/-- **Single binary column** `k, 2k, …, k·2^(L−1)` (`k` odd). -/
def Piece.column (k L : ℕ) (hk : k % 2 = 1) : Piece :=
  (Piece.columns [k] (fun _ => L) (List.nodup_singleton k) (by simpa using hk)).congr
    (fun x => ∃ i < L, x = k * 2 ^ i) (fun x => by simp [Piece.columns])

end PowerProducts.Cover


/-! ## Part O1: the base enumeration -/

namespace PowerProducts.Cover

open PowerProducts.BinaryObligations

theorem oddPart_of_odd {k : ℕ} (hk : k % 2 = 1) : oddPart k = k := by
  rw [oddPart]
  split_ifs with h
  · omega
  · rfl

theorem oddPart_two_mul {x : ℕ} (hx : x ≠ 0) : oddPart (2 * x) = oddPart x := by
  rw [oddPart]
  split_ifs with h
  · congr 1
    omega
  · omega

/-- `oddPart (k·2^i) = k` for odd `k`. -/
theorem oddPart_mul_two_pow {k : ℕ} (hk : k % 2 = 1) (i : ℕ) : oddPart (k * 2 ^ i) = k := by
  induction i with
  | zero => simpa using oddPart_of_odd hk
  | succ i ih =>
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : k ≤ k * 2 ^ i := Nat.le_mul_of_pos_right k hpos
    rw [pow_succ, show k * (2 ^ i * 2) = 2 * (k * 2 ^ i) by ring, oddPart_two_mul (by omega), ih]

/-- `x = oddPart x · 2^i` with `oddPart x` odd, for `x ≥ 1`. -/
theorem oddPart_spec {x : ℕ} (hx : 1 ≤ x) : oddPart x % 2 = 1 ∧ ∃ i, x = oddPart x * 2 ^ i := by
  obtain ⟨k, i, hk, rfl⟩ := exists_odd_mul_two_pow x hx
  rw [oddPart_mul_two_pow hk]
  exact ⟨hk, i, rfl⟩

/-- **Linear form of the base condition** (valid for every `x ≤ N`, including `x = 0`). -/
theorem four_oddPart_le_iff {N x : ℕ} (hN : x ≤ N) :
    4 * oddPart x ≤ N ↔ (x % 2 = 1 → 4 * x ≤ N) ∧ (x % 4 = 2 → 2 * x ≤ N) := by
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · subst h0
    have : oddPart 0 = 0 := by rw [oddPart]; simp
    simp [this]
  · obtain ⟨hodd, i, hi⟩ := oddPart_spec hpos
    exact four_mul_odd_le_iff hodd hi hN

theorem mem_colKeys {n k : ℕ} : k ∈ colKeys n ↔ k % 2 = 1 ∧ 3 ≤ k ∧ 4 * k ≤ 2 * n := by
  simp only [colKeys, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  omega

theorem nodup_colKeys (n : ℕ) : (colKeys n).Nodup := List.Nodup.filter _ List.nodup_range

/-- `i < colLen n k ↔ k·2^i ≤ 2n` for `1 ≤ k ≤ 2n`. -/
theorem lt_colLen {n k i : ℕ} (hk : 1 ≤ k) (hkn : k ≤ 2 * n) :
    i < colLen n k ↔ k * 2 ^ i ≤ 2 * n := by
  have hne : 2 * n / k ≠ 0 := by
    have := (Nat.le_div_iff_mul_le hk).mpr (show 1 * k ≤ 2 * n by omega)
    omega
  unfold colLen
  rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hne, Nat.le_div_iff_mul_le hk,
    Nat.mul_comm]

/-- The base enumeration is the column piece over `colKeys n ++ [1]`. -/
theorem baseEnum_eq (n : ℕ) :
    (colKeys n).flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) ++
      (List.range (colLen n 1)).map (fun i => 2 ^ i) =
    columnCells (colKeys n ++ [1]) (colLen n) := by
  simp [columnCells]

/-- **Obligation O1** of `research/binary_final/Obligations.lean`. -/
theorem O1_baseEnum_proof : O1_baseEnum := by
  intro n hn
  rw [baseEnum_eq]
  have hks : (colKeys n ++ [1]).Nodup := by
    refine List.Nodup.append (nodup_colKeys n) (List.nodup_singleton 1) ?_
    intro k hk h1
    rw [List.mem_singleton] at h1
    rw [mem_colKeys] at hk
    omega
  have hodd : ∀ k ∈ colKeys n ++ [1], k % 2 = 1 := by
    intro k hk
    rw [List.mem_append, List.mem_singleton, mem_colKeys] at hk
    omega
  refine perm_of_nodup_mem (nodup_columnCells hks hodd) (List.Nodup.filter _ List.nodup_range') (fun x => ?_)
  rw [mem_columnCells, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    have hk1 := hodd k hk
    rw [List.mem_append, List.mem_singleton, mem_colKeys] at hk
    rw [lt_colLen (by omega) (by omega)] at hi
    rw [oddPart_mul_two_pow hk1]
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hle : k ≤ k * 2 ^ i := Nat.le_mul_of_pos_right k hpos
    omega
  · rintro ⟨⟨hx1, hx2⟩, hb⟩
    obtain ⟨hodd', i, hi⟩ := oddPart_spec hx1
    refine ⟨oddPart x, ?_, i, ?_, hi⟩
    · rw [List.mem_append, List.mem_singleton, mem_colKeys]
      omega
    · rw [lt_colLen (by omega) (by omega), ← hi]
      omega

/-! ## Part E: the exponent list in linear form -/

/-- **Linear form of `isBase`** for `x ≤ 2n`. -/
theorem isBase_iff {n j x : ℕ} (hx : x ≤ 2 * n) : isBase n j x = true ↔
    (((x % 2 = 1 → 2 * x ≤ n) ∧ (x % 4 = 2 → x ≤ n)) ∧ ¬ (n % 4 = 2 ∧ x = 1)) ∨
      (n % 4 = 1 ∧ x = j * j) := by
  simp [isBase, four_oddPart_le_iff hx]
  omega

/-- **Linear form of the exponent list.** `x` is an exponent iff `1 ≤ x ≤ 2n` and
(`x` odd with `2x > n`, or `x ≡ 2 (mod 4)` with `x > n`, or `x = 1` when `n ≡ 2 (mod 4)`), and
`x` is not the extra base `j·j` when `n ≡ 1 (mod 4)` (interface v2). All conditions are
`omega`-decidable (`j * j` is an atom for `omega`). -/
theorem mem_expList {n j x : ℕ} : x ∈ expList n j ↔
    1 ≤ x ∧ x ≤ 2 * n ∧
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) ∧
      ¬ (n % 4 = 1 ∧ x = j * j) := by
  unfold expList
  rw [List.mem_filter, List.mem_range'_1, Bool.not_eq_true', ← Bool.not_eq_true]
  by_cases hx : x ≤ 2 * n
  · rw [isBase_iff hx]
    omega
  · constructor
    · rintro ⟨⟨_, _⟩, _⟩; omega
    · rintro ⟨_, _, _⟩; omega

theorem nodup_expList (n j : ℕ) : (expList n j).Nodup := List.Nodup.filter _ List.nodup_range'

open Piece in
/-- **Pieces ⇒ the `cover` field of `LayoutOK`** (up to the order of the cells): pairwise disjoint
pieces whose predicates cover exactly the exponents, in linear form. -/
theorem perm_expList_of_pieces {n j : ℕ} {ps : List Piece} (hd : PairwiseDisjoint ps)
    (hcov : ∀ x, (1 ≤ x ∧ x ≤ 2 * n ∧
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) ∧
      ¬ (n % 4 = 1 ∧ x = j * j)) ↔ ∃ p ∈ ps, p.P x) :
    (allCells ps).Perm (expList n j) :=
  perm_of_pieces (nodup_expList n j) hd (fun x => mem_expList.trans (hcov x))

/-! ## Part 3b: arithmetic progressions, intervals, families -/

/-- The cells `a, a + d, …, a + d(m − 1)`. -/
def apCells (a d m : ℕ) : List ℕ := (List.range m).map (fun i => a + d * i)

@[simp] theorem length_apCells (a d m : ℕ) : (apCells a d m).length = m := by simp [apCells]

/-- **Closed-form membership in an arithmetic progression** (`d ≥ 1`). -/
theorem mem_apCells {a d m x : ℕ} (hd : 0 < d) :
    x ∈ apCells a d m ↔ a ≤ x ∧ x < a + d * m ∧ x % d = a % d := by
  simp only [apCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Nat.le_add_right _ _, ?_, Nat.add_mul_mod_self_left _ _ _⟩
    have := Nat.mul_lt_mul_of_pos_left hi hd
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' h1).mp h3.symm
    refine ⟨i, ?_, by omega⟩
    have : d * i < d * m := by omega
    exact Nat.lt_of_mul_lt_mul_left this

theorem nodup_apCells {a d m : ℕ} (hd : 0 < d) : (apCells a d m).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro i i' h
  have : d * i = d * i' := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hd this

/-- **Arithmetic-progression piece** `{a + d·i : i < m}`; membership: `a ≤ x < a + d·m` and
`x ≡ a (mod d)`. With a literal `d` the predicate is `omega`-decidable. -/
def Piece.ap (a d m : ℕ) (hd : 0 < d) : Piece :=
  ⟨apCells a d m, fun x => a ≤ x ∧ x < a + d * m ∧ x % d = a % d, fun _ => mem_apCells hd,
    nodup_apCells hd⟩

@[simp] theorem Piece.ap_cells (a d m : ℕ) (hd : 0 < d) :
    (Piece.ap a d m hd).cells = (List.range m).map (fun i => a + d * i) := rfl

@[simp] theorem Piece.ap_P (a d m : ℕ) (hd : 0 < d) (x : ℕ) :
    (Piece.ap a d m hd).P x ↔ a ≤ x ∧ x < a + d * m ∧ x % d = a % d := Iff.rfl

/-- **Interval piece** `{a, a + 1, …, a + m − 1}` (cells `List.range' a m`). -/
def Piece.interval (a m : ℕ) : Piece :=
  ⟨List.range' a m, fun x => a ≤ x ∧ x < a + m, fun _ => List.mem_range'_1, List.nodup_range'⟩

@[simp] theorem Piece.interval_cells (a m : ℕ) : (Piece.interval a m).cells = List.range' a m := rfl

@[simp] theorem Piece.interval_P (a m x : ℕ) : (Piece.interval a m).P x ↔ a ≤ x ∧ x < a + m :=
  Iff.rfl

/-- The cells of a family: step `j < J` contributes the list `f j`. -/
def familyCells (J : ℕ) (f : ℕ → List ℕ) : List ℕ := (List.range J).flatMap f

theorem mem_familyCells {J : ℕ} {f : ℕ → List ℕ} {x : ℕ} :
    x ∈ familyCells J f ↔ ∃ j < J, x ∈ f j := by
  simp [familyCells]

/-- A family is nodup if every step is and a *decoding function* recovers the step from a cell. -/
theorem nodup_familyCells {J : ℕ} {f : ℕ → List ℕ} (dec : ℕ → ℕ)
    (hnd : ∀ j < J, (f j).Nodup) (hdec : ∀ j < J, ∀ x ∈ f j, dec x = j) :
    (familyCells J f).Nodup := by
  unfold familyCells
  rw [List.nodup_flatMap]
  refine ⟨fun j hj => hnd j (List.mem_range.mp hj), ?_⟩
  refine (List.Pairwise.and_mem.mp List.nodup_range).imp ?_
  rintro j j' ⟨hj, hj', hne⟩
  simp only [Function.onFun, List.disjoint_left]
  intro x hx hx'
  exact hne ((hdec j (List.mem_range.mp hj) x hx).symm.trans (hdec j' (List.mem_range.mp hj') x hx'))

theorem length_familyCells {J r : ℕ} {f : ℕ → List ℕ} (h : ∀ j < J, (f j).length = r) :
    (familyCells J f).length = J * r := by
  unfold familyCells
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    simp [h J (Nat.lt_succ_self J), Nat.succ_mul]

/-- **Family piece with a decoder.** Step `j < J` contributes the explicit list `f j`
(e.g. `[x₀ + 8j, x₀ + 8j + 2]`); `dec` recovers `j` from a cell (e.g. `(x − x₀) / 8`); `P` is the
closed-form membership predicate. With affine `f` and literal moduli the three side conditions
are closed by `simp only [List.mem_cons, …]` and `omega` (see `family_example`). -/
def Piece.family (J : ℕ) (f : ℕ → List ℕ) (dec : ℕ → ℕ) (P : ℕ → Prop)
    (hnd : ∀ j < J, (f j).Nodup)
    (hfwd : ∀ j < J, ∀ x ∈ f j, dec x = j ∧ P x)
    (hbwd : ∀ x, P x → dec x < J ∧ x ∈ f (dec x)) : Piece :=
  ⟨familyCells J f, P,
    fun x => mem_familyCells.trans
      ⟨fun ⟨j, hj, hx⟩ => (hfwd j hj x hx).2, fun hx => ⟨dec x, (hbwd x hx).1, (hbwd x hx).2⟩⟩,
    nodup_familyCells dec hnd (fun j hj x hx => (hfwd j hj x hx).1)⟩

@[simp] theorem Piece.family_cells (J : ℕ) (f : ℕ → List ℕ) (dec : ℕ → ℕ) (P : ℕ → Prop)
    (hnd hfwd hbwd) : (Piece.family J f dec P hnd hfwd hbwd).cells = (List.range J).flatMap f :=
  rfl

@[simp] theorem Piece.family_P (J : ℕ) (f : ℕ → List ℕ) (dec : ℕ → ℕ) (P : ℕ → Prop)
    (hnd hfwd hbwd) (x : ℕ) : (Piece.family J f dec P hnd hfwd hbwd).P x ↔ P x := Iff.rfl

/-- A family whose steps are `[f₁ j, f₂ j, …]` is, up to order, the first function's values
followed by the family of the remaining ones. Peel repeatedly to reduce an affine family with
different slopes (e.g. `[a + 2j, 2a + 4j, 3a + 6j]`) to arithmetic progressions. -/
theorem familyCells_cons_perm (J : ℕ) (f : ℕ → ℕ) (g : ℕ → List ℕ) :
    (familyCells J (fun j => f j :: g j)).Perm ((List.range J).map f ++ familyCells J g) := by
  unfold familyCells
  have h := List.flatMap_append_perm (List.range J) (fun j => [f j]) g
  have h1 : (List.range J).flatMap (fun j => [f j]) = (List.range J).map f := by
    induction (List.range J) with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  rw [h1] at h
  exact h.symm

theorem familyCells_nil (J : ℕ) : familyCells J (fun _ => []) = [] := by
  simp [familyCells]

/-- Two interleaved affine functions: `[f j, g j]` for `j < J` is the two progressions. -/
theorem familyCells_pair_perm (J a d b e : ℕ) :
    (familyCells J (fun j => [a + d * j, b + e * j])).Perm (apCells a d J ++ apCells b e J) := by
  refine (familyCells_cons_perm J _ _).trans (List.Perm.append_left _ ?_)
  refine (familyCells_cons_perm J _ _).trans ?_
  rw [familyCells_nil, List.append_nil]
  rfl

/-- Three interleaved affine functions. -/
theorem familyCells_triple_perm (J a d b e c g : ℕ) :
    (familyCells J (fun j => [a + d * j, b + e * j, c + g * j])).Perm
      (apCells a d J ++ (apCells b e J ++ apCells c g J)) := by
  refine (familyCells_cons_perm J _ _).trans (List.Perm.append_left _ ?_)
  refine (familyCells_cons_perm J _ _).trans (List.Perm.append_left _ ?_)
  refine (familyCells_cons_perm J _ _).trans ?_
  rw [familyCells_nil, List.append_nil]
  rfl

/-! ### The `pieces_omega` tactic

Closes the side conditions `Piece.PairwiseDisjoint [p₁, …, p_r]` and
`∀ x, target x ↔ ∃ p ∈ [p₁, …, p_r], p.P x` when every `pᵢ.P` unfolds (by the `@[simp]` lemmas
`Piece.ap_P`, `Piece.interval_P`, `Piece.family_P` and the extra lemmas passed in brackets) to
linear arithmetic with literal moduli. -/

/-- `pieces_omega` or `pieces_omega [lemmas]`: unfold a literal list of pieces and call `omega`. -/
syntax "pieces_omega" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| pieces_omega) => `(tactic| pieces_omega [])
  | `(tactic| pieces_omega [$ls,*]) => `(tactic| (
      simp only [Piece.PairwiseDisjoint, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
        List.not_mem_nil, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left,
        or_false, and_true, false_imp_iff, implies_true, exists_false, false_and,
        Piece.ap_P, Piece.interval_P, Piece.family_P, $ls,*]
      repeat' apply And.intro
      all_goals (intros; omega)))

/-! ## Part 4: worked examples -/

/-- **Toy cover.** For every `n`, the numbers `1..2n` are the odd numbers, the numbers
`≡ 2 (mod 4)` and the multiples of 4: three progressions, two one-line side conditions. -/
theorem toy_cover (n : ℕ) :
    isPermOfRange
      (Piece.allCells [Piece.ap 1 2 n (by norm_num), Piece.ap 2 4 ((n + 1) / 2) (by norm_num),
        Piece.ap 4 4 (n / 2) (by norm_num)]) (2 * n) = true := by
  apply isPermOfRange_of_pieces
  · pieces_omega
  · pieces_omega

/-- The same cover through the counting criterion: no disjointness, only a length identity. -/
theorem toy_cover_counting (n : ℕ) :
    isPermOfRange (apCells 1 2 n ++ apCells 2 4 ((n + 1) / 2) ++ apCells 4 4 (n / 2)) (2 * n)
      = true := by
  apply isPermOfRange_of_cover
  · simp only [List.length_append, length_apCells]; omega
  · intro x h1 h2
    simp only [List.mem_append, mem_apCells (show 0 < 2 by norm_num),
      mem_apCells (show 0 < 4 by norm_num)]
    omega

/-- **Family with a decoder.** Blocks `{x₀ + 8j, x₀ + 8j + 2, x₀ + 8j + 4, x₀ + 8j + 6}` for
`j < J` are the numbers `≡ x₀ (mod 2)` of `[x₀, x₀ + 8J)`; the decoder is `(x − x₀) / 8`. -/
def family_example (x₀ J : ℕ) : Piece :=
  Piece.family J (fun j => [x₀ + 8 * j, x₀ + 8 * j + 2, x₀ + 8 * j + 4, x₀ + 8 * j + 6])
    (fun x => (x - x₀) / 8) (fun x => x₀ ≤ x ∧ x < x₀ + 8 * J ∧ x % 2 = x₀ % 2)
    (fun j _ => by simp)
    (fun j hj x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)

/-- **Affine family with three slopes.** The triples `{a + 2j, 2a + 4j, 3a + 6j}`, `j < J`
(`a` odd, `J ≤ a` so that `3a ≥ a + 2J`), i.e. `{u, 2u, 3u}` for the odd `u ∈ [a, a + 2J)`, as
a piece: reorder the union of three progressions. -/
def triple_example (a J : ℕ) (ha : a % 2 = 1) (hJ : J ≤ a) : Piece :=
  (((Piece.ap a 2 J (by norm_num)).union
      ((Piece.ap (2 * a) 4 J (by norm_num)).union (Piece.ap (3 * a) 6 J (by norm_num))
        (by simp only [Piece.ap_P]; omega))
      (by simp only [Piece.union, Piece.ap_P]; omega)).reorder
    (familyCells J (fun j => [a + 2 * j, 2 * a + 4 * j, 3 * a + 6 * j]))
    (familyCells_triple_perm J a 2 (2 * a) 4 (3 * a) 6))

/-! ## Part C: counting. `(expList n j).length = n` and the surjective form of `cover` -/

theorem length_filter_add_filter_not (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp only [List.filter_cons, h, Bool.not_true, ite_true, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have h' : p a = false := by simpa using h
      simp only [List.filter_cons, h', Bool.not_false, ite_true, List.length_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- **Base count (R1), general form.** A nodup list whose members are the binary bases in linear
form, without `1` when `s = 1` and with one extra odd number `q > n/2` when `t = 1`, has
`⌈(n/2)/2⌉ − s + ⌊(n+2)/4⌋ + ⌊n/2⌋ + t` elements: three arithmetic progressions and a point. -/
theorem length_of_baseLin {n s t q : ℕ} {l : List ℕ} (hl : l.Nodup) (hn : 2 ≤ n) (hs : s ≤ 1)
    (ht : t ≤ 1) (hq : t = 1 → q % 2 = 1 ∧ n < 2 * q ∧ q ≤ 2 * n)
    (hmem : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ 2 * n ∧
      ((((x % 2 = 1 → 2 * x ≤ n) ∧ (x % 4 = 2 → x ≤ n)) ∧ ¬ (s = 1 ∧ x = 1)) ∨
        (t = 1 ∧ x = q))) :
    l.length = (n / 2 + 1) / 2 - s + (n + 2) / 4 + n / 2 + t := by
  have hp := perm_of_pieces
    (ps := [Piece.ap (1 + 2 * s) 2 ((n / 2 + 1) / 2 - s) (by norm_num),
      Piece.ap 2 4 ((n + 2) / 4) (by norm_num), Piece.ap 4 4 (n / 2) (by norm_num),
      Piece.ap q 1 t (by norm_num)]) hl (by pieces_omega)
    (by intro x; rw [hmem]; pieces_omega)
  rw [← hp.length_eq]
  simp [Piece.allCells]
  omega

/-- **R1 in Lean.** The plain binary bases `{x ∈ [1, 2n] : 4·oddPart x ≤ 2n}` number
`n + δ`, `δ = 0, −1, +1, 0` for `n ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem length_baseList {n : ℕ} (hn : 2 ≤ n) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n))).length =
      (n / 2 + 1) / 2 + (n + 2) / 4 + n / 2 := by
  have h := length_of_baseLin (n := n) (s := 0) (t := 0) (q := 0)
    (l := (List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)))
    (List.Nodup.filter _ List.nodup_range') hn (by norm_num) (by norm_num) (by norm_num)
    (fun x => by
      rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
      by_cases hx : x ≤ 2 * n
      · rw [four_oddPart_le_iff hx]; omega
      · constructor
        · rintro ⟨⟨_, _⟩, _⟩; omega
        · rintro ⟨_, _, _⟩; omega)
  omega

/-- **The exponent list has exactly `n` elements**, provided that for `n ≡ 1 (mod 4)` the extra
base `j·j` is an odd number of `(n/2, 2n]` (which the `ghost` field of `LayoutOK` gives). -/
theorem length_expList {n j : ℕ} (hn : 2 ≤ n)
    (hj : n % 4 = 1 → (j * j) % 2 = 1 ∧ n < 2 * (j * j) ∧ j * j ≤ 2 * n) :
    (expList n j).length = n := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, (n % 4 = 2 → s = 1) ∧ (¬ n % 4 = 2 → s = 0) := by
    by_cases h : n % 4 = 2
    · exact ⟨1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, (n % 4 = 1 → t = 1) ∧ (¬ n % 4 = 1 → t = 0) := by
    by_cases h : n % 4 = 1
    · exact ⟨1, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩
  have hb := length_of_baseLin (n := n) (s := s) (t := t) (q := j * j)
    (l := (List.range' 1 (2 * n)).filter (fun x => isBase n j x))
    (List.Nodup.filter _ List.nodup_range') hn (by omega) (by omega) (by omega)
    (fun x => by
      rw [List.mem_filter, List.mem_range'_1]
      by_cases hx : x ≤ 2 * n
      · rw [isBase_iff hx]; omega
      · constructor
        · rintro ⟨⟨_, _⟩, _⟩; omega
        · rintro ⟨_, _, _⟩; omega)
  have hsum := length_filter_add_filter_not (fun x => isBase n j x) (List.range' 1 (2 * n))
  rw [List.length_range'] at hsum
  unfold expList
  omega

theorem sum_map_ite_eq (l : List ℕ) (j : ℕ) :
    (l.map (fun k => if k = j then 1 else 0)).sum = l.count j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = j
    · subst h; simp [ih]; omega
    · simp [h, ih]

/-- Total length of the columns: `Σ_{k ∈ colKeys n} colLen n k + colLen n 1` is the number of
plain bases (by O1). -/
theorem sum_colLen {n : ℕ} (hn : 2 ≤ n) :
    ((colKeys n).map (colLen n)).sum + colLen n 1 = (n / 2 + 1) / 2 + (n + 2) / 4 + n / 2 := by
  have h := (O1_baseEnum_proof n hn).length_eq
  rw [length_baseList hn] at h
  rw [← h]
  simp [List.length_flatMap]

/-- **The layout uses exactly `n` exponents** (from the `len` and `ghost` fields alone). -/
theorem length_layoutExps {n : ℕ} {L : Layout} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
      start1 n + L.junk.length = colLen n 1)
    (ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ 2 * n < 4 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n) :
    (layoutExps n L).length = n := by
  obtain ⟨len1, len2⟩ := len
  have hcols : ((colKeys n).map (fun k => (((L.groups k).flatMap id).map Prod.fst).length)).sum +
      ((colKeys n).map (colStart n L)).sum = ((colKeys n).map (colLen n)).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hg : (((L.groups k).flatMap id).map Prod.fst).length =
        ((L.groups k).map List.length).sum := by
      rw [List.length_map, List.length_flatMap]
      rfl
    rw [← len1 k hk, hg, Nat.add_comm]
  have hstart : ((colKeys n).map (colStart n L)).sum = if n % 4 = 1 then 1 else 0 := by
    by_cases h1 : n % 4 = 1
    · have : (colKeys n).map (colStart n L) = (colKeys n).map (fun k => if k = L.j then 1 else 0) := by
        apply List.map_congr_left
        intro k _
        simp [colStart, h1]
      rw [this, sum_map_ite_eq, List.count_eq_one_of_mem (nodup_colKeys n) (ghost h1).1]
      simp [h1]
    · have : (colKeys n).map (colStart n L) = (colKeys n).map (fun _ => 0) := by
        apply List.map_congr_left
        intro k _
        simp [colStart, h1]
      rw [this]
      simp [h1]
  have htot := sum_colLen hn
  have hlen : (layoutExps n L).length =
      ((colKeys n).map (fun k => (((L.groups k).flatMap id).map Prod.fst).length)).sum +
        L.junk.length + (if n % 4 = 1 then 2 else 0) := by
    unfold layoutExps
    rw [List.length_append, List.length_append, List.length_flatMap]
    congr 1
    split_ifs <;> rfl
  rw [hlen]
  unfold start1 at len2
  split_ifs at hstart len2 ⊢ <;> omega

/-- **Counting reduction of `LayoutOK.cover`.** Given the `len` and `ghost` fields, it suffices
that every exponent (in linear form) occurs somewhere in the layout: no nodup, no disjointness. -/
theorem cover_of_surj {n : ℕ} {L : Layout} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n L k + ((L.groups k).map List.length).sum = colLen n k) ∧
      start1 n + L.junk.length = colLen n 1)
    (ghost : n % 4 = 1 → L.j ∈ colKeys n ∧ 2 * n < 4 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n)
    (surj : ∀ x, 1 ≤ x → x ≤ 2 * n →
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) →
      ¬ (n % 4 = 1 ∧ x = L.j * L.j) → x ∈ layoutExps n L) :
    (layoutExps n L).Perm (expList n L.j) := by
  have hj : n % 4 = 1 → (L.j * L.j) % 2 = 1 ∧ n < 2 * (L.j * L.j) ∧ L.j * L.j ≤ 2 * n := by
    intro h1
    obtain ⟨hmem, h2, h3⟩ := ghost h1
    rw [mem_colKeys] at hmem
    refine ⟨?_, by omega, h3⟩
    rw [Nat.mul_mod, hmem.1]
  refine perm_of_cover (nodup_expList n L.j) ?_ (fun x hx => ?_)
  · rw [length_layoutExps hn len ghost, length_expList hn hj]
  · rw [mem_expList] at hx
    exact surj x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

end PowerProducts.Cover


/-! ## Part C2: the counting reduction for `PartitionOK.cover`, membership unfolding -/

namespace PowerProducts.Cover

open PowerProducts.BinaryObligations

/-- **Column demand count.** If the columns `k ∈ colKeys n` are filled by `d k` cells (plus the
square-gadget cell of column `j` when `n ≡ 1 mod 4`) and column 1 by `c` cells from `start1 n`,
then `Σ d k + c`, plus the two gadget exponents when `n ≡ 1 (mod 4)`, is exactly `n`. -/
theorem column_demand_count {n j : ℕ} (hn : 2 ≤ n) (d : ℕ → ℕ) (c : ℕ)
    (hd : ∀ k ∈ colKeys n, (if n % 4 = 1 ∧ k = j then 1 else 0) + d k = colLen n k)
    (hc : start1 n + c = colLen n 1) (hj : n % 4 = 1 → j ∈ colKeys n) :
    ((colKeys n).map d).sum + c + (if n % 4 = 1 then 2 else 0) = n := by
  have hcols : ((colKeys n).map d).sum +
      ((colKeys n).map (fun k => if n % 4 = 1 ∧ k = j then 1 else 0)).sum =
      ((colKeys n).map (colLen n)).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [← hd k hk, Nat.add_comm]
  have hstart : ((colKeys n).map (fun k => if n % 4 = 1 ∧ k = j then 1 else 0)).sum =
      if n % 4 = 1 then 1 else 0 := by
    by_cases h1 : n % 4 = 1
    · have : (colKeys n).map (fun k => if n % 4 = 1 ∧ k = j then 1 else 0) =
          (colKeys n).map (fun k => if k = j then 1 else 0) := by
        apply List.map_congr_left
        intro k _
        simp [h1]
      rw [this, sum_map_ite_eq, List.count_eq_one_of_mem (nodup_colKeys n) (hj h1)]
      simp [h1]
    · simp [h1]
  have htot := sum_colLen hn
  unfold start1 at hc
  split_ifs at hstart hc ⊢ <;> omega

theorem sum_flatMap_eq (K : List ℕ) (f : ℕ → List ℕ) :
    (K.flatMap f).sum = (K.map (fun k => (f k).sum)).sum := by
  induction K with
  | nil => rfl
  | cons k K ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem mem_map_fst_flatMap_id {G : List SignedGroup} {x : ℕ} :
    x ∈ (G.flatMap id).map Prod.fst ↔ ∃ g ∈ G, ∃ b, (x, b) ∈ g := by
  simp only [List.mem_map, List.mem_flatMap, id]
  constructor
  · rintro ⟨⟨y, b⟩, ⟨g, hg, hp⟩, rfl⟩
    exact ⟨g, hg, b, hp⟩
  · rintro ⟨g, hg, b, hp⟩
    exact ⟨(x, b), ⟨g, hg, hp⟩, rfl⟩

/-- **Membership in the exponents of a partition**, unfolded. -/
theorem mem_partExps {n : ℕ} {P : Partition} {x : ℕ} :
    x ∈ partExps n P ↔ (∃ g ∈ P.groups, ∃ b, (x, b) ∈ g) ∨ x ∈ P.junk ∨
      (n % 4 = 1 ∧ (x = P.e ∨ x = 2 * P.e)) := by
  unfold partExps
  rw [List.mem_append, List.mem_append, mem_map_fst_flatMap_id, or_assoc]
  split_ifs with h <;> simp [h]

/-- **Membership in the exponents of a layout**, unfolded. -/
theorem mem_layoutExps {n : ℕ} {L : Layout} {x : ℕ} :
    x ∈ layoutExps n L ↔ (∃ k ∈ colKeys n, ∃ g ∈ L.groups k, ∃ b, (x, b) ∈ g) ∨ x ∈ L.junk ∨
      (n % 4 = 1 ∧ (x = L.e ∨ x = 2 * L.e)) := by
  unfold layoutExps
  rw [List.mem_append, List.mem_append, List.mem_flatMap, or_assoc]
  simp only [mem_map_fst_flatMap_id]
  split_ifs with h <;> simp [h]

/-- **A partition uses exactly `n` exponents** (from `len`, `sizesMatch` and `ghost` alone). -/
theorem length_partExps {n : ℕ} {P : Partition} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k) ∧
      start1 n + P.junk.length = colLen n 1)
    (sizesMatch : (P.groups.map List.length).Perm ((colKeys n).flatMap P.demand))
    (ghost : n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n) :
    (partExps n P).length = n := by
  have hg : ((P.groups.flatMap id).map Prod.fst).length =
      ((colKeys n).map (fun k => (P.demand k).sum)).sum := by
    rw [List.length_map, List.length_flatMap, ← sum_flatMap_eq, ← sizesMatch.sum_eq]
    rfl
  have hcount := column_demand_count (j := P.j) hn (fun k => (P.demand k).sum) P.junk.length
    (fun k hk => len.1 k hk) len.2 (fun h1 => (ghost h1).1)
  have hlen : (partExps n P).length = ((P.groups.flatMap id).map Prod.fst).length +
      P.junk.length + (if n % 4 = 1 then 2 else 0) := by
    unfold partExps
    rw [List.length_append, List.length_append]
    congr 1
    split_ifs <;> rfl
  rw [hlen, hg]
  exact hcount

/-- **Counting reduction of `PartitionOK.cover`.** Given the `len`, `sizesMatch` and `ghost`
fields, it suffices that every exponent (in linear form) occurs in some group, in the junk or in
the square gadget: no nodup, no disjointness. -/
theorem cover_of_surj_partition {n : ℕ} {P : Partition} (hn : 2 ≤ n)
    (len : (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k) ∧
      start1 n + P.junk.length = colLen n 1)
    (sizesMatch : (P.groups.map List.length).Perm ((colKeys n).flatMap P.demand))
    (ghost : n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n)
    (surj : ∀ x, 1 ≤ x → x ≤ 2 * n →
      ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) →
      ¬ (n % 4 = 1 ∧ x = P.j * P.j) → x ∈ partExps n P) :
    (partExps n P).Perm (expList n P.j) := by
  have hj : n % 4 = 1 → (P.j * P.j) % 2 = 1 ∧ n < 2 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n := by
    intro h1
    obtain ⟨hmem, h2, h3⟩ := ghost h1
    rw [mem_colKeys] at hmem
    refine ⟨?_, by omega, h3⟩
    rw [Nat.mul_mod, hmem.1]
  refine perm_of_cover (nodup_expList n P.j) ?_ (fun x hx => ?_)
  · rw [length_partExps hn len sizesMatch ghost, length_expList hn hj]
  · rw [mem_expList] at hx
    exact surj x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

/-- Surjective half of `mem_apCells`, for the counting route: a number in the right interval and
residue class is a cell of the progression. -/
theorem mem_apCells_of {a d m x : ℕ} (hd : 0 < d) (h1 : a ≤ x) (h2 : x < a + d * m)
    (h3 : x % d = a % d) : x ∈ apCells a d m :=
  (mem_apCells hd).mpr ⟨h1, h2, h3⟩

/-- Surjective half of `mem_familyCells`: exhibit the step. -/
theorem mem_familyCells_of {J : ℕ} {f : ℕ → List ℕ} {x : ℕ} (j : ℕ) (hj : j < J)
    (hx : x ∈ f j) : x ∈ familyCells J f :=
  mem_familyCells.mpr ⟨j, hj, hx⟩

end PowerProducts.Cover

section Axioms
open PowerProducts.Cover
#print axioms isPermOfRange_of_nodup_mem
#print axioms isPermOfRange_of_cover
#print axioms valid_of_cover
#print axioms valid_of_bases_exps
#print axioms perm_of_pieces
#print axioms isPermOfRange_of_pieces
#print axioms valid_of_pieces
#print axioms O2_exactCover_proof
#print axioms O1_baseEnum_proof
#print axioms four_oddPart_le_iff
#print axioms mem_expList
#print axioms perm_expList_of_pieces
#print axioms mem_apCells
#print axioms nodup_familyCells
#print axioms familyCells_triple_perm
#print axioms toy_cover
#print axioms toy_cover_counting
#print axioms family_example
#print axioms triple_example
#print axioms length_baseList
#print axioms length_expList
#print axioms length_layoutExps
#print axioms cover_of_surj
#print axioms column_demand_count
#print axioms mem_partExps
#print axioms mem_layoutExps
#print axioms length_partExps
#print axioms cover_of_surj_partition
end Axioms

/-! # Part 9: Design L, end to end (conditional on the fields still open)

`binary_of_designLOpen` proves `BinaryTheorem` (every `n ≥ 4096` has a solution) from the
`PartitionOK` fields of `designL n` that are not yet proven, collected in `DesignLOpen`.
Everything else (O1, zero, len for columns `k ≥ 3`, ghost, bank1/2/4, lvDistinct, bankLv, len1, maxBound,
parity) is discharged here by theorems above. -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- `DPartition` (local copy in `DesignL.lean`) as the interface's `Partition` -/
def toPart (P : DPartition) : Partition := ⟨P.groups, P.demand, P.junk, P.j, P.e⟩

/-- the coin levels of Design L: eights, sixteens, then the `c - 1` C-triples of size `4c` -/
def levelsL (n : ℕ) : List (ℕ × ℕ) :=
  [((dSizes n (designL n)).count 8, 8), ((dSizes n (designL n)).count 16, 16),
    (cD n - 1, 4 * cD n)]

end PowerProducts.DesignL

/-! ## Part 9a: `maxBound` from `cover` and `len1` (LEAN) -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

theorem two_natAbs_defectAt_le (M : ℕ) : ∀ (s : ℕ) (g : SignedGroup), (∀ t ∈ g, t.1 ≤ M) →
    2 * (defectAt s g).natAbs ≤ g.length * (2 * s + g.length - 1) * M
  | _, [], _ => by simp [defectAt]
  | s, (e, b) :: g, h => by
      have he : e ≤ M := h (e, b) (by simp)
      have ih := two_natAbs_defectAt_le M (s + 1) g (fun t ht => h t (by simp [ht]))
      have h1 : (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)).natAbs = s * e := by
        split_ifs <;> simp [Int.natAbs_mul]
      have h2 := Int.natAbs_add_le (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ))
        (defectAt (s + 1) g)
      rw [h1] at h2
      have h3 : s * e ≤ s * M := Nat.mul_le_mul_left _ he
      have h4 : g.length * (2 * (s + 1) + g.length - 1) * M + 2 * (s * M)
          = (g.length + 1) * (2 * s + (g.length + 1) - 1) * M := by
        rcases Nat.eq_zero_or_pos g.length with hg | hg
        · rw [hg]; simp only [zero_mul, zero_add, one_mul, Nat.add_sub_cancel]; ring
        · obtain ⟨l, hl⟩ : ∃ l, g.length = l + 1 := ⟨g.length - 1, by omega⟩
          rw [hl]
          have e1 : 2 * (s + 1) + (l + 1) - 1 = 2 * s + l + 2 := by omega
          have e2 : 2 * s + (l + 1 + 1) - 1 = 2 * s + l + 1 := by omega
          rw [e1, e2]; ring
      show 2 * ((if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)) + defectAt (s + 1) g).natAbs
        ≤ (g.length + 1) * (2 * s + (g.length + 1) - 1) * M
      rw [← h4]
      omega

theorem junkSizes_le (M : ℕ) : ∀ (s : ℕ) (l : List ℕ), (∀ e ∈ l, e ≤ M) →
    ∀ d ∈ junkSizes s l, d ≤ (s + l.length) * M
  | _, [], _, d, hd => by simp [junkSizes] at hd
  | s, e :: l, h, d, hd => by
      simp only [junkSizes, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := h e (by simp)
        simp only [List.length_cons]
        nlinarith
      · have := junkSizes_le M (s + 1) l (fun x hx => h x (by simp [hx])) d hd
        simp only [List.length_cons]
        have e1 : s + 1 + l.length = s + (l.length + 1) := by omega
        rw [e1] at this; exact this

theorem demandOf_le6 (L : ℕ) : ∀ x ∈ demandOf L, x ≤ 6 := by
  intro x hx
  unfold demandOf at hx
  split_ifs at hx <;> simp only [List.mem_cons, List.mem_replicate] at hx <;> omega

theorem pow_ge_lin (t : ℕ) (ht : 13 ≤ t) : 512 * (t + 1) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem colLen_one_le (n : ℕ) (hn : 4096 ≤ n) : 512 * colLen n 1 ≤ 2 * n := by
  unfold colLen
  rw [Nat.div_one]
  have hp := Nat.pow_log_le_self 2 (show 2 * n ≠ 0 by omega)
  rcases Nat.lt_or_ge (Nat.log 2 (2 * n)) 13 with h | h
  · omega
  · have := pow_ge_lin _ h; omega

theorem mem_le_of_cover {n : ℕ} {P : Partition} (hc : (partExps n P).Perm (expList n P.j))
    {x : ℕ} (hx : x ∈ partExps n P) : x ≤ 2 * n := by
  have := hc.subset hx
  simp only [expList, List.mem_filter, List.mem_range'] at this
  omega

/-- **maxBound** for Design L, from `cover`, `len1` and `sizesMatch` -/
theorem designL_maxBound (n : ℕ) (hn : 4096 ≤ n)
    (hlen1 : start1 n + (designL n).junk.length = colLen n 1)
    (hsz : ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand))
    (hcov : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)) :
    ∀ d ∈ dSizes n (designL n), d ≤ 4 * 1 + 4 + levelTotal (levelsL n) := by
  have hc := cD_ge n hn
  obtain ⟨c', hc'⟩ : ∃ c', cD n = c' + 1 := ⟨cD n - 1, by omega⟩
  have hcN : 2 * n < 32 * (c' + 2) := by unfold cD at hc'; omega
  have hc255 : 255 ≤ c' := by omega
  have hLT : (cD n - 1) * (4 * cD n) ≤ levelTotal (levelsL n) := by
    unfold levelTotal levelsL; simp; omega
  rw [hc', Nat.add_sub_cancel] at hLT
  have hL := colLen_one_le n hn
  intro d hd
  simp only [dSizes, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨g, hg, rfl⟩ | hd
  · -- a group: length ≤ 6, entries ≤ 2n
    have hlen : g.length ≤ 6 := by
      have : g.length ∈ (colKeys n).flatMap (designL n).demand :=
        hsz.subset (List.mem_map_of_mem hg)
      simp only [List.mem_flatMap] at this
      obtain ⟨k, -, hk⟩ := this
      exact demandOf_le6 _ _ hk
    have hent : ∀ t ∈ g, t.1 ≤ 2 * n := fun t ht => mem_le_of_cover hcov (by
      simp only [partExps, toPart, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨t, ⟨g, hg, ht⟩, rfl⟩))
    have hb := two_natAbs_defectAt_le (2 * n) 0 g hent
    have h30 : g.length * (2 * 0 + g.length - 1) ≤ 30 := by
      interval_cases h : g.length <;> omega
    have hb2 : 2 * (gDefect g).natAbs ≤ 30 * (2 * n) :=
      hb.trans (Nat.mul_le_mul_right _ h30)
    have : 15 * (2 * n) ≤ c' * (4 * (c' + 1)) := by nlinarith
    omega
  · -- a junk cell: position < colLen n 1, entry ≤ 2n
    have hent : ∀ e ∈ (designL n).junk, e ≤ 2 * n := fun e he => mem_le_of_cover hcov (by
      simp only [partExps, toPart, List.mem_append]
      exact Or.inl (Or.inr he))
    have hb := junkSizes_le (2 * n) _ _ hent d hd
    rw [hlen1] at hb
    have h1 : 512 * (colLen n 1 * (2 * n)) ≤ (2 * n) * (2 * n) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hL
    have h2 : (2 * n) * (2 * n) ≤ (32 * (c' + 2)) * (32 * (c' + 2)) :=
      Nat.mul_le_mul hcN.le hcN.le
    have h3 : (32 * (c' + 2)) * (32 * (c' + 2)) ≤ 512 * (c' * (4 * (c' + 1))) := by nlinarith
    omega

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_maxBound

/-! ## Part 9b: `len1` from `cover` and `sizesMatch` (LEAN): a counting argument -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- **len (column 1)** for Design L: the exponent count `n` (from `cover`, O1 and the base
count) minus the cells of the columns `k ≥ 3` (from `sizesMatch` and `len` for `k ≥ 3`). -/
theorem designL_len1 (n : ℕ) (hn : 4096 ≤ n)
    (hsz : ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand))
    (hcov : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)) :
    start1 n + (designL n).junk.length = colLen n 1 := by
  have hghost := designL_ghost n hn
  have hj : n % 4 = 1 → ((designL n).j * (designL n).j) % 2 = 1 ∧
      n < 2 * ((designL n).j * (designL n).j) ∧ (designL n).j * (designL n).j ≤ 2 * n := by
    intro _
    have hjeq : (designL n).j = pD n := rfl
    rw [hjeq]
    obtain ⟨hmem, h2, h3⟩ := hghost
    have hodd := (mem_colKeys hmem).1
    refine ⟨?_, by omega, h3⟩
    rw [Nat.mul_mod, hodd]
  have hlenE := Cover.length_expList (show 2 ≤ n by omega) hj
  have hP := hcov.length_eq
  have hg : (((toPart (designL n)).groups.flatMap id).map Prod.fst).length =
      ((colKeys n).map (fun k => ((designL n).demand k).sum)).sum := by
    rw [List.length_map, List.length_flatMap, ← Cover.sum_flatMap_eq, ← hsz.sum_eq]
    rfl
  have hlen : (partExps n (toPart (designL n))).length =
      (((toPart (designL n)).groups.flatMap id).map Prod.fst).length +
      (designL n).junk.length + (if n % 4 = 1 then 2 else 0) := by
    unfold partExps
    rw [List.length_append, List.length_append]
    congr 1
    split_ifs <;> rfl
  have hcols : ∀ k ∈ colKeys n, (if n % 4 = 1 ∧ k = (designL n).j then 1 else 0) +
      ((designL n).demand k).sum = colLen n k := by
    intro k hk
    have := designL_len_cols n hn k hk
    convert this using 2 <;> rfl
  have h1 : start1 n ≤ colLen n 1 := by unfold start1 colLen; split_ifs <;> omega
  have hcount := Cover.column_demand_count (j := (designL n).j) (show 2 ≤ n by omega)
    (fun k => ((designL n).demand k).sum) (colLen n 1 - start1 n) hcols (by omega)
    (fun _ => hghost.1)
  omega

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_len1

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- **The obligations still open for Design L** (OPEN; paper proofs in B's PROOF.md on
`exp/binary-design`; TESTED at 3226 values of `n`, see `exp/binary-referee`). -/
structure DesignLOpen (n : ℕ) : Prop where
  /-- group lengths = column demands (PROOF.md §4; needs `qNeed n ≤ (allq n).length`) -/
  sizesMatch : ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand)
  /-- exact cover (PROOF.md Lemma 2; `Cover.cover_of_surj_partition` reduces it to surjectivity) -/
  cover : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)
  /-- the level chain (PROOF.md (K′): `4c ≤ 8 + 8·count 8 + 16·count 16`) -/
  chain : LevelChain (4 * 1 + 4) (levelsL n)

theorem designL_partitionOK (n : ℕ) (hn : 4096 ≤ n) (h : DesignLOpen n) :
    PartitionOK n (toPart (designL n)) 1 (levelsL n) where
  len := ⟨fun k hk => by
      have := designL_len_cols n hn k hk
      convert this using 2 <;> rfl, designL_len1 n hn h.sizesMatch h.cover⟩
  sizesMatch := h.sizesMatch
  ghost := fun _ => designL_ghost n hn
  zero := designL_zero n hn
  cover := h.cover
  bank1 := (designL_bank n hn).1
  bank2 := Or.inl (designL_bank n hn).2.1
  bank4 := (designL_bank n hn).2.2
  lvDistinct := designL_lvDistinct n _ _ _ hn
  bankLv := designL_bankLv n hn
  chain := h.chain
  maxBound := designL_maxBound n hn (designL_len1 n hn h.sizesMatch h.cover) h.sizesMatch h.cover
  parity := designL_parity n hn

/-- **Design L, end to end**: if the three open fields hold for every `n ≥ 4096`, then every
`n ≥ 4096` has a solution. O1 is discharged by `Cover.O1_baseEnum_proof`; len1 and maxBound follow from
sizesMatch and cover (`designL_len1`, `designL_maxBound`). -/
theorem binary_of_designLOpen (h : ∀ n, 4096 ≤ n → DesignLOpen n) : BinaryTheorem :=
  binary_of_partition Cover.O1_baseEnum_proof fun n hn =>
    ⟨toPart (designL n), 1, levelsL n, designL_partitionOK n hn (h n hn)⟩

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_partitionOK
#print axioms PowerProducts.DesignL.binary_of_designLOpen
