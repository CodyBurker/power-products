import Mathlib

/-!
# Lemma H: an interval with sparse holes is a union of additive squares

`research/proof_draft.md` §3, Step 5; `research/scratch/holes_lemma.py`.

An *additive square* is a quadruple `(a, b, c, d)` with `a + d = b + c` (in the construction,
`{x, x + p, x + q, x + p + q}`). Let `[start, hi]` contain holes `h₁ < h₂ < …` with
`hᵢ₊₁ ≥ hᵢ + 7`, `h₁ ≥ start + 3` and `hᵢ + 3 ≤ hi`. If the remaining set has size `≡ 0 (mod 4)` and
an even number of odd elements, it is a disjoint union of squares (as multisets:
`holes_lemma`).

Proof (left to right, carrying at most one *pending pair* `(t, t + 2)`): before each hole `h`
cut the segment into blocks `{x, x+1, x+2, x+3}`. With `c = (h − start) mod 4`:
* `c = 0`: nothing more;
* `c = 2`: the square `(h−2, h−1, h+1, h+2)`;
* `c = 1`: the pair `(h−1, h+1)`; `c = 3`: the square `(h−3, h−2, h+2, h+3)` and the pair
  `(h−1, h+1)`.
Two pairs `(t, t+2)`, `(u, u+2)` form the square `(t, t+2, u, u+2)`. At the end a pending pair
is impossible: the last segment would have length `≡ 2 (mod 4)` and an odd number of odd
elements, while a pair has 0 or 2 odd elements.
-/

namespace PowerProducts

/-- Squares are quadruples `(a, b, c, d)` with `a + d = b + c`. -/
def IsSq (q : ℕ × ℕ × ℕ × ℕ) : Prop := q.1 + q.2.2.2 = q.2.1 + q.2.2.1

/-- The four entries of a quadruple. -/
def sqList (q : ℕ × ℕ × ℕ × ℕ) : List ℕ := [q.1, q.2.1, q.2.2.1, q.2.2.2]

/-- `[start, hi]` with the holes `hs` (assumed increasing, inside the interval) removed. -/
def holed : ℕ → List ℕ → ℕ → List ℕ
  | start, [], hi => List.range' start (hi + 1 - start)
  | start, h :: rest, hi => List.range' start (h - start) ++ holed (h + 1) rest hi

/-- Number of odd elements. -/
def oddc (l : List ℕ) : ℕ := l.countP (fun x => x % 2 == 1)

/-- Blocks `(s + 4k, …, s + 4k + 3)` for `k < m`. -/
def blocks : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | _, 0 => []
  | s, m + 1 => (s, s + 1, s + 2, s + 3) :: blocks (s + 4) m

/-- The pending pair, as a list. -/
def pendList : Option ℕ → List ℕ
  | none => []
  | some t => [t, t + 2]

theorem blocks_isSq : ∀ (s m : ℕ), ∀ q ∈ blocks s m, IsSq q
  | _, 0 => by simp [blocks]
  | s, m + 1 => by
    intro q hq
    simp only [blocks, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [IsSq]; omega
    · exact blocks_isSq (s + 4) m q hq

theorem blocks_flat : ∀ (s m : ℕ), (blocks s m).flatMap sqList = List.range' s (4 * m)
  | _, 0 => by simp [blocks]
  | s, m + 1 => by
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
    simp only [blocks, List.flatMap_cons, blocks_flat (s + 4) m, sqList, List.range'_succ]
    simp [add_assoc]

theorem oddc_append (a b : List ℕ) : oddc (a ++ b) = oddc a + oddc b := by
  simp [oddc, List.countP_append]

theorem oddc_cons (x : ℕ) (l : List ℕ) :
    oddc (x :: l) = oddc l + if x % 2 = 1 then 1 else 0 := by
  simp [oddc, List.countP_cons]

theorem oddc_range'_two_mul : ∀ (s m : ℕ), oddc (List.range' s (2 * m)) = m
  | _, 0 => by simp [oddc]
  | s, m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [List.range'_succ, oddc_cons]
    rw [show s + 1 + 1 = s + 2 by ring, oddc_range'_two_mul (s + 2) m]
    split_ifs <;> omega

theorem oddc_range'_four_mul (s m : ℕ) : oddc (List.range' s (4 * m)) = 2 * m := by
  rw [show 4 * m = 2 * (2 * m) by ring, oddc_range'_two_mul]

/-- Splitting `range' s (a + b)`. -/
theorem range'_split (s a b : ℕ) :
    List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  simp

/-- Peel `k` elements off the front of `holed s rest hi` when the first hole is far enough. -/
theorem holed_peel (s k hi : ℕ) (rest : List ℕ)
    (hhead : ∀ h ∈ rest.head?, s + k ≤ h) (hnil : rest = [] → s + k ≤ hi + 1) :
    holed s rest hi = List.range' s k ++ holed (s + k) rest hi := by
  cases rest with
  | nil =>
    simp only [holed]
    have := hnil rfl
    rw [show hi + 1 - s = k + (hi + 1 - (s + k)) by omega, range'_split]
  | cons h r =>
    simp only [holed, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at hhead ⊢
    rw [show h - s = k + (h - (s + k)) by omega, range'_split, List.append_assoc]

theorem flat_append (L M : List (ℕ × ℕ × ℕ × ℕ)) :
    (((L ++ M).flatMap sqList : List ℕ) : Multiset ℕ) =
      ((L.flatMap sqList : List ℕ) : Multiset ℕ) + ((M.flatMap sqList : List ℕ) : Multiset ℕ) := by
  simp [List.flatMap_append]

theorem coe_blocks (s m : ℕ) :
    (((blocks s m).flatMap sqList : List ℕ) : Multiset ℕ) = (List.range' s (4 * m) : Multiset ℕ) := by
  rw [blocks_flat]

theorem flat_single (q : ℕ × ℕ × ℕ × ℕ) :
    ((([q].flatMap sqList : List ℕ)) : Multiset ℕ) =
      {q.1} + {q.2.1} + {q.2.2.1} + {q.2.2.2} := by
  simp [sqList, Multiset.singleton_add]; rfl

theorem range'_three (x : ℕ) :
    ((List.range' x 3 : List ℕ) : Multiset ℕ) = {x} + {x + 1} + {x + 2} := by
  simp [List.range'_succ, Multiset.singleton_add]; rfl

theorem range'_two (x : ℕ) :
    ((List.range' x 2 : List ℕ) : Multiset ℕ) = {x} + {x + 1} := by
  simp [List.range'_succ, Multiset.singleton_add]; rfl

theorem range'_one (x : ℕ) : ((List.range' x 1 : List ℕ) : Multiset ℕ) = {x} := by
  simp [List.range'_succ]

theorem pend_some (t : ℕ) : ((pendList (some t) : List ℕ) : Multiset ℕ) = {t} + {t + 2} := by
  simp [pendList, Multiset.singleton_add]; rfl

theorem oddc_nil : oddc [] = 0 := rfl

theorem oddc_range'_two (x : ℕ) : oddc (List.range' x 2) = 1 := by
  simpa using oddc_range'_two_mul x 1

theorem oddc_pend_even (p : Option ℕ) : oddc (pendList p) % 2 = 0 := by
  cases p with
  | none => simp [pendList, oddc]
  | some t =>
    simp only [pendList, oddc_cons, oddc_nil]
    split_ifs <;> omega

theorem oddc_range'_three (x : ℕ) : oddc (List.range' x 3) =
    (if x % 2 = 1 then 1 else 0) + (if (x + 1) % 2 = 1 then 1 else 0) +
      (if (x + 2) % 2 = 1 then 1 else 0) := by
  simp only [List.range'_succ, List.range'_zero, oddc_cons, oddc_nil]
  split_ifs <;> omega

theorem oddc_range'_one (x : ℕ) : oddc (List.range' x 1) = if x % 2 = 1 then 1 else 0 := by
  simp only [List.range'_succ, List.range'_zero, oddc_cons, oddc_nil]
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- The induction behind Lemma H, with a pending pair. -/
theorem holes_main (hi : ℕ) : ∀ (hs : List ℕ) (start : ℕ) (pend : Option ℕ),
    hs.Pairwise (fun a b => a + 7 ≤ b) →
    (∀ h ∈ hs.head?, start + 3 ≤ h) →
    (∀ h ∈ hs, h + 3 ≤ hi) →
    (∀ t ∈ pend, t + 2 < start) →
    ((holed start hs hi).length + (pendList pend).length) % 4 = 0 →
    (oddc (holed start hs hi) + oddc (pendList pend)) % 2 = 0 →
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), (∀ q ∈ L, IsSq q) ∧
      ((L.flatMap sqList : List ℕ) : Multiset ℕ) =
        (holed start hs hi : Multiset ℕ) + (pendList pend : Multiset ℕ)
  | [], start, none, _, _, _, _, hlen, _ => by
    simp only [holed, List.length_range', pendList, List.length_nil, add_zero] at hlen
    refine ⟨blocks start ((hi + 1 - start) / 4), blocks_isSq _ _, ?_⟩
    rw [coe_blocks, show 4 * ((hi + 1 - start) / 4) = hi + 1 - start by omega]
    simp [holed, pendList]
  | [], start, some t, _, _, _, _, hlen, hodd => by
    exfalso
    simp only [holed, List.length_range', pendList, List.length_cons, List.length_nil] at hlen
    have hp := oddc_pend_even (some t)
    simp only [holed] at hodd
    rw [show hi + 1 - start = 2 * ((hi + 1 - start) / 2) by omega, oddc_range'_two_mul] at hodd
    simp only [pendList] at hp hodd
    omega
  | h :: rest, start, pend, hch, hhead, hin, hpend, hlen, hodd => by
    have hh : start + 3 ≤ h := hhead h (by simp)
    have hhi : h + 3 ≤ hi := hin h (by simp)
    have hrest_in : ∀ h' ∈ rest, h' + 3 ≤ hi := fun h' hm => hin h' (by simp [hm])
    have hrest_ch : rest.Pairwise (fun a b => a + 7 ≤ b) := hch.of_cons
    have hrest_head : ∀ h' ∈ rest.head?, h + 7 ≤ h' := by
      intro h' hm
      cases rest with
      | nil => simp at hm
      | cons x r =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hm
        subst hm
        exact (List.pairwise_cons.1 hch).1 _ (by simp)
    have hpeel : ∀ k, k ≤ 3 → holed (h + 1) rest hi =
        List.range' (h + 1) k ++ holed (h + 1 + k) rest hi := by
      intro k hk
      apply holed_peel
      · intro h' hm; have := hrest_head h' hm; omega
      · intro _; omega
    have hsplit : ∀ j, j ≤ 3 → List.range' start (h - start) =
        List.range' start (h - start - j) ++ List.range' (h - j) j := by
      intro j hj
      rw [show h - j = start + (h - start - j) by omega, ← range'_split,
        show h - start - j + j = h - start by omega]
    simp only [holed] at hlen hodd ⊢
    rw [List.length_append, List.length_range'] at hlen
    rw [oddc_append] at hodd
    have hpe := oddc_pend_even pend
    -- case on (h - start) % 4
    have hc : (h - start) % 4 = 0 ∨ (h - start) % 4 = 1 ∨ (h - start) % 4 = 2 ∨
        (h - start) % 4 = 3 := by omega
    rcases hc with hc | hc | hc | hc
    · -- c = 0
      obtain ⟨L, hL, hLe⟩ := holes_main hi rest (h + 1) pend hrest_ch
        (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
        (fun t ht => by have := hpend t ht; omega)
        (by omega)
        (by
          rw [show h - start = 2 * ((h - start) / 2) by omega, oddc_range'_two_mul] at hodd
          omega)
      refine ⟨blocks start ((h - start) / 4) ++ L, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact blocks_isSq _ _ q hq
        · exact hL q hq
      · rw [flat_append, coe_blocks, hLe, show 4 * ((h - start) / 4) = h - start by omega,
          ← Multiset.coe_add, add_assoc]
    · -- c = 1: the pair (h - 1, h + 1)
      have hs1 := hsplit 1 (by omega)
      have hp1 := hpeel 1 (by omega)
      rw [hs1, hp1] at hodd
      rw [hp1] at hlen
      simp only [oddc_append, oddc_range'_one] at hodd
      rw [show h - start - 1 = 2 * ((h - start - 1) / 2) by omega, oddc_range'_two_mul] at hodd
      simp only [List.length_append, List.length_range'] at hlen
      rw [hs1, hp1]
      cases pend with
      | none =>
        obtain ⟨L, hL, hLe⟩ := holes_main hi rest (h + 1 + 1) (some (h - 1)) hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht; omega)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd ⊢
            split_ifs at hodd ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 1) / 4) ++ L, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact blocks_isSq _ _ q hq
          · exact hL q hq
        · rw [flat_append, coe_blocks, hLe, show 4 * ((h - start - 1) / 4) = h - start - 1 by omega,
            pend_some]
          simp only [← Multiset.coe_add, range'_one, pendList, Multiset.coe_nil, add_zero]
          rw [show h - 1 + 2 = h + 1 by omega]
          abel
      | some t =>
        have ht := hpend t (by simp)
        obtain ⟨L, hL, hLe⟩ := holes_main hi rest (h + 1 + 1) none hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd hpe ⊢
            split_ifs at hodd hpe ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 1) / 4) ++ [(t, t + 2, h - 1, h + 1)] ++ L, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · rcases List.mem_append.1 hq with hq | hq
            · exact blocks_isSq _ _ q hq
            · simp at hq; subst hq; simp [IsSq]; omega
          · exact hL q hq
        · rw [flat_append, flat_append, coe_blocks, hLe, flat_single,
            show 4 * ((h - start - 1) / 4) = h - start - 1 by omega, pend_some]
          simp only [← Multiset.coe_add, range'_one, pendList, Multiset.coe_nil, add_zero]
          abel
    · -- c = 2: the square (h - 2, h - 1, h + 1, h + 2)
      have hs2 := hsplit 2 (by omega)
      have hp2 := hpeel 2 (by omega)
      rw [hs2, hp2] at hodd
      rw [hp2] at hlen
      simp only [oddc_append, oddc_range'_two] at hodd
      rw [show h - start - 2 = 2 * ((h - start - 2) / 2) by omega, oddc_range'_two_mul] at hodd
      simp only [List.length_append, List.length_range'] at hlen
      have hpt : ∀ t ∈ pend, t + 2 < h + 1 + 2 := fun t ht => by have := hpend t ht; omega
      obtain ⟨L, hL, hLe⟩ := holes_main hi rest (h + 1 + 2) pend hrest_ch
        (fun h' hm => by have := hrest_head h' hm; omega) hrest_in hpt (by omega) (by omega)
      refine ⟨blocks start ((h - start - 2) / 4) ++ [(h - 2, h - 1, h + 1, h + 2)] ++ L, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · rcases List.mem_append.1 hq with hq | hq
          · exact blocks_isSq _ _ q hq
          · simp at hq; subst hq; simp [IsSq]; omega
        · exact hL q hq
      · rw [hs2, hp2, flat_append, flat_append, coe_blocks, hLe, flat_single,
          show 4 * ((h - start - 2) / 4) = h - start - 2 by omega]
        simp only [← Multiset.coe_add, range'_two]
        rw [show h - 2 + 1 = h - 1 by omega, show h + 1 + 1 = h + 2 by omega]
        abel
    · -- c = 3: the square (h - 3, h - 2, h + 2, h + 3) and the pair (h - 1, h + 1)
      have hs3 := hsplit 3 (by omega)
      have hp3 := hpeel 3 (by omega)
      rw [hs3, hp3] at hodd
      rw [hp3] at hlen
      simp only [oddc_append, oddc_range'_three] at hodd
      rw [show h - start - 3 = 2 * ((h - start - 3) / 2) by omega, oddc_range'_two_mul] at hodd
      simp only [List.length_append, List.length_range'] at hlen
      rw [hs3, hp3]
      cases pend with
      | none =>
        obtain ⟨L, hL, hLe⟩ := holes_main hi rest (h + 1 + 3) (some (h - 1)) hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht; omega)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd ⊢
            split_ifs at hodd ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 3) / 4) ++ [(h - 3, h - 2, h + 2, h + 3)] ++ L, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · rcases List.mem_append.1 hq with hq | hq
            · exact blocks_isSq _ _ q hq
            · simp at hq; subst hq; simp [IsSq]; omega
          · exact hL q hq
        · rw [flat_append, flat_append, coe_blocks, hLe, flat_single,
            show 4 * ((h - start - 3) / 4) = h - start - 3 by omega, pend_some]
          simp only [← Multiset.coe_add, range'_three, pendList, Multiset.coe_nil, add_zero]
          rw [show h - 3 + 1 = h - 2 by omega, show h - 3 + 2 = h - 1 by omega,
            show h - 1 + 2 = h + 1 by omega, show h + 1 + 1 = h + 2 by omega,
            show h + 1 + 2 = h + 3 by omega]
          abel
      | some t =>
        have ht := hpend t (by simp)
        obtain ⟨L, hL, hLe⟩ := holes_main hi rest (h + 1 + 3) none hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd hpe ⊢
            split_ifs at hodd hpe ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 3) / 4) ++
          [(h - 3, h - 2, h + 2, h + 3), (t, t + 2, h - 1, h + 1)] ++ L, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · rcases List.mem_append.1 hq with hq | hq
            · exact blocks_isSq _ _ q hq
            · simp at hq; rcases hq with rfl | rfl <;> simp [IsSq] <;> omega
          · exact hL q hq
        · have h2 : ([(h - 3, h - 2, h + 2, h + 3), (t, t + 2, h - 1, h + 1)] :
              List (ℕ × ℕ × ℕ × ℕ)) = [(h - 3, h - 2, h + 2, h + 3)] ++ [(t, t + 2, h - 1, h + 1)] :=
            rfl
          rw [flat_append, flat_append, h2, flat_append, coe_blocks, hLe, flat_single, flat_single,
            show 4 * ((h - start - 3) / 4) = h - start - 3 by omega, pend_some]
          simp only [← Multiset.coe_add, range'_three, pendList, Multiset.coe_nil, add_zero]
          rw [show h - 3 + 1 = h - 2 by omega, show h - 3 + 2 = h - 1 by omega,
            show h + 1 + 1 = h + 2 by omega, show h + 1 + 2 = h + 3 by omega]
          abel

/-- `holed` is the interval with the holes filtered out. -/
theorem holed_eq_filter (hi : ℕ) : ∀ (hs : List ℕ) (lo : ℕ), hs.Pairwise (· < ·) →
    (∀ h ∈ hs, lo ≤ h ∧ h ≤ hi) →
    holed lo hs hi = (List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs))
  | [], lo, _, _ => by simp [holed]
  | h :: rest, lo, hp, hr => by
    have hh := hr h (by simp)
    have hrest : ∀ x ∈ rest, h < x := (List.pairwise_cons.1 hp).1
    have ih := holed_eq_filter hi rest (h + 1) hp.of_cons
      (fun x hx => ⟨hrest x hx, (hr x (by simp [hx])).2⟩)
    simp only [holed]
    rw [show hi + 1 - lo = (h - lo) + ((hi - h) + 1) by omega, range'_split, List.filter_append,
      show lo + (h - lo) = h by omega, List.range'_succ, List.filter_cons_of_neg (by simp)]
    congr 1
    · symm
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_range'_1] at hx
      simp only [List.mem_cons, not_or, decide_eq_true_eq]
      exact ⟨by omega, fun hx' => by have := hrest x hx'; omega⟩
    · rw [ih, show hi + 1 - (h + 1) = hi - h by omega]
      apply List.filter_congr
      intro x hx
      rw [List.mem_range'_1] at hx
      simp only [List.mem_cons, not_or]
      have : x ≠ h := by omega
      simp [this]

/-- **Lemma H** (`research/proof_draft.md` §3, Step 5). Let the holes `hs` in `[lo, hi]` be
increasing with gaps `≥ 7` and lie in `[lo + 3, hi − 3]`. If `[lo, hi] \ hs` has size `≡ 0 (mod 4)`
and an even number of odd elements, it is the disjoint union of additive squares
`(a, b, c, d)`, `a + d = b + c`: the multiset of their entries is exactly `[lo, hi] \ hs` (so the
squares' entries are distinct and cover it). -/
theorem holes_lemma (lo hi : ℕ) (hs : List ℕ) (hgap : hs.Pairwise (fun a b => a + 7 ≤ b))
    (hrange : ∀ h ∈ hs, lo + 3 ≤ h ∧ h + 3 ≤ hi)
    (hcard : ((List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs))).length % 4 = 0)
    (hodd : (((List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs))).countP
      (fun x => x % 2 == 1)) % 2 = 0) :
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), (∀ q ∈ L, IsSq q) ∧
      ((L.flatMap sqList : List ℕ) : Multiset ℕ) =
        ((List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs)) : Multiset ℕ) := by
  have hlt : hs.Pairwise (· < ·) := hgap.imp (fun h => by omega)
  rw [← holed_eq_filter hi hs lo hlt (fun h hm => ⟨by have := (hrange h hm).1; omega,
    by have := (hrange h hm).2; omega⟩)] at hcard hodd ⊢
  obtain ⟨L, hL, hLe⟩ := holes_main hi hs lo none hgap
    (fun h hm => (hrange h (List.mem_of_mem_head? hm)).1)
    (fun h hm => (hrange h hm).2) (fun t ht => by simp at ht)
    (by simpa [pendList] using hcard) (by simpa [pendList, oddc] using hodd)
  exact ⟨L, hL, by simpa [pendList] using hLe⟩

end PowerProducts
