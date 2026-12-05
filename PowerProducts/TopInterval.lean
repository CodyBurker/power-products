import Mathlib
import PowerProducts.Holes

/-!
# The top interval (construction M1, `research/asymptotic_proof.md` §3.4)

Inside an interval `[lo, hi]` we place, for given outside *pairs* `(y, y + D)` (`7 ≤ D ≤ Dmax`)
a partner pair `(t, t + D)` (square `(y, y + D, t, t + D)`), and for given outside *singles* `z`
a triple `a, b, c = a + b − z` (square `(z, a, b, c)`). The rest of `[lo, hi]` is cut into
squares: the top part into blocks `(x, x+1, x+2, x+3)`, the lower part by Lemma H
(`holes_lemma`), with a count of its non-block squares (`holes_main_nb`).

Main result: `top_interval`.
-/

namespace PowerProducts

/-- A block `(x, x + 1, x + 2, x + 3)`. -/
def IsBlock (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  q.2.1 = q.1 + 1 ∧ q.2.2.1 = q.1 + 2 ∧ q.2.2.2 = q.1 + 3

instance : DecidablePred IsBlock := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Number of non-block squares in a list. -/
def nbc (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := (L.filter (fun q => !decide (IsBlock q))).length

theorem nbc_append (L M : List (ℕ × ℕ × ℕ × ℕ)) : nbc (L ++ M) = nbc L + nbc M := by
  simp [nbc, List.filter_append]

theorem nbc_cons_le (q : ℕ × ℕ × ℕ × ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) :
    nbc (q :: L) ≤ nbc L + 1 := by
  unfold nbc
  rw [List.filter_cons]
  split_ifs <;> simp

theorem nbc_nil : nbc [] = 0 := rfl

theorem nbc_le_length : ∀ L : List (ℕ × ℕ × ℕ × ℕ), nbc L ≤ L.length
  | [] => by simp [nbc_nil]
  | q :: L => by
    have := nbc_cons_le q L
    have := nbc_le_length L
    simp only [List.length_cons]; omega

theorem blocks_all_block : ∀ (s m : ℕ), ∀ q ∈ blocks s m, IsBlock q
  | _, 0 => by simp [blocks]
  | s, m + 1 => by
    intro q hq
    simp only [blocks, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp [IsBlock]
    · exact blocks_all_block (s + 4) m q hq

theorem nbc_blocks (s m : ℕ) : nbc (blocks s m) = 0 := by
  unfold nbc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  simp [blocks_all_block s m q hq]

theorem length_blocks : ∀ (s m : ℕ), (blocks s m).length = m
  | _, 0 => by simp [blocks]
  | s, m + 1 => by simp [blocks, length_blocks (s + 4) m]

theorem blocks_filter_block (s m : ℕ) :
    ((blocks s m).filter (fun q => decide (IsBlock q))).length = m := by
  rw [List.filter_eq_self.2 (fun q hq => by simp [blocks_all_block s m q hq]), length_blocks]

set_option maxHeartbeats 4000000 in
/-- `holes_main` (Holes.lean) with a count of the non-block squares: `2·#non-blocks ≤ 3·#holes`
(+1 if a pair is pending at the start). -/
theorem holes_main_nb (hi : ℕ) : ∀ (hs : List ℕ) (start : ℕ) (pend : Option ℕ),
    hs.Pairwise (fun a b => a + 7 ≤ b) →
    (∀ h ∈ hs.head?, start + 3 ≤ h) →
    (∀ h ∈ hs, h + 3 ≤ hi) →
    (∀ t ∈ pend, t + 2 < start) →
    ((holed start hs hi).length + (pendList pend).length) % 4 = 0 →
    (oddc (holed start hs hi) + oddc (pendList pend)) % 2 = 0 →
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), (∀ q ∈ L, IsSq q) ∧
      ((L.flatMap sqList : List ℕ) : Multiset ℕ) =
        (holed start hs hi : Multiset ℕ) + (pendList pend : Multiset ℕ) ∧
      2 * nbc L ≤ 3 * hs.length + (pendList pend).length / 2
  | [], start, none, _, _, _, _, hlen, _ => by
    simp only [holed, List.length_range', pendList, List.length_nil, add_zero] at hlen
    refine ⟨blocks start ((hi + 1 - start) / 4), blocks_isSq _ _, ?_, by simp [nbc_blocks]⟩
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
      obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi rest (h + 1) pend hrest_ch
        (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
        (fun t ht => by have := hpend t ht; omega)
        (by omega)
        (by
          rw [show h - start = 2 * ((h - start) / 2) by omega, oddc_range'_two_mul] at hodd
          omega)
      refine ⟨blocks start ((h - start) / 4) ++ L, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact blocks_isSq _ _ q hq
        · exact hL q hq
      · rw [flat_append, coe_blocks, hLe, show 4 * ((h - start) / 4) = h - start by omega,
          ← Multiset.coe_add, add_assoc]
      · simp only [nbc_append, nbc_blocks, pendList, List.length_cons] at hLn ⊢
        omega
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
        obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi rest (h + 1 + 1) (some (h - 1)) hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht; omega)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd ⊢
            split_ifs at hodd ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 1) / 4) ++ L, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact blocks_isSq _ _ q hq
          · exact hL q hq
        · rw [flat_append, coe_blocks, hLe, show 4 * ((h - start - 1) / 4) = h - start - 1 by omega,
            pend_some]
          simp only [← Multiset.coe_add, range'_one, pendList, Multiset.coe_nil, add_zero]
          rw [show h - 1 + 2 = h + 1 by omega]
          abel
        · simp only [nbc_append, nbc_blocks, pendList, List.length_cons, List.length_nil] at hLn ⊢
          omega
      | some t =>
        have ht := hpend t (by simp)
        obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi rest (h + 1 + 1) none hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd hpe ⊢
            split_ifs at hodd hpe ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 1) / 4) ++ [(t, t + 2, h - 1, h + 1)] ++ L, ?_, ?_, ?_⟩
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
        · have h1 := nbc_le_length [(t, t + 2, h - 1, h + 1)]
          simp only [nbc_append, nbc_blocks, pendList, List.length_cons, List.length_nil] at hLn h1 ⊢
          omega
    · -- c = 2: the square (h - 2, h - 1, h + 1, h + 2)
      have hs2 := hsplit 2 (by omega)
      have hp2 := hpeel 2 (by omega)
      rw [hs2, hp2] at hodd
      rw [hp2] at hlen
      simp only [oddc_append, oddc_range'_two] at hodd
      rw [show h - start - 2 = 2 * ((h - start - 2) / 2) by omega, oddc_range'_two_mul] at hodd
      simp only [List.length_append, List.length_range'] at hlen
      have hpt : ∀ t ∈ pend, t + 2 < h + 1 + 2 := fun t ht => by have := hpend t ht; omega
      obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi rest (h + 1 + 2) pend hrest_ch
        (fun h' hm => by have := hrest_head h' hm; omega) hrest_in hpt (by omega) (by omega)
      refine ⟨blocks start ((h - start - 2) / 4) ++ [(h - 2, h - 1, h + 1, h + 2)] ++ L, ?_, ?_, ?_⟩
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
      · have h1 := nbc_le_length [(h - 2, h - 1, h + 1, h + 2)]
        simp only [nbc_append, nbc_blocks, pendList, List.length_cons, List.length_nil] at hLn h1 ⊢
        omega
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
        obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi rest (h + 1 + 3) (some (h - 1)) hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht; omega)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd ⊢
            split_ifs at hodd ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 3) / 4) ++ [(h - 3, h - 2, h + 2, h + 3)] ++ L, ?_, ?_, ?_⟩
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
        · have h1 := nbc_le_length [(h - 3, h - 2, h + 2, h + 3)]
          simp only [nbc_append, nbc_blocks, pendList, List.length_cons, List.length_nil] at hLn h1 ⊢
          omega
      | some t =>
        have ht := hpend t (by simp)
        obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi rest (h + 1 + 3) none hrest_ch
          (fun h' hm => by have := hrest_head h' hm; omega) hrest_in
          (fun t ht => by simp at ht)
          (by simp only [pendList, List.length_cons, List.length_nil] at hlen ⊢; omega)
          (by
            simp only [pendList, oddc_cons, oddc_nil] at hodd hpe ⊢
            split_ifs at hodd hpe ⊢ <;> omega)
        refine ⟨blocks start ((h - start - 3) / 4) ++
          [(h - 3, h - 2, h + 2, h + 3), (t, t + 2, h - 1, h + 1)] ++ L, ?_, ?_, ?_⟩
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
        · have h1 := nbc_le_length [(h - 3, h - 2, h + 2, h + 3), (t, t + 2, h - 1, h + 1)]
          simp only [nbc_append, nbc_blocks, pendList, List.length_cons, List.length_nil] at hLn h1 ⊢
          omega
/-- **Lemma H** with a count of non-block squares (`holes_lemma` in Holes.lean, strengthened):
at most `3/2` non-block squares per hole. -/
theorem holes_lemma_nb (lo hi : ℕ) (hs : List ℕ) (hgap : hs.Pairwise (fun a b => a + 7 ≤ b))
    (hrange : ∀ h ∈ hs, lo + 3 ≤ h ∧ h + 3 ≤ hi)
    (hcard : ((List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs))).length % 4 = 0)
    (hodd : (((List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs))).countP
      (fun x => x % 2 == 1)) % 2 = 0) :
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), (∀ q ∈ L, IsSq q) ∧
      ((L.flatMap sqList : List ℕ) : Multiset ℕ) =
        ((List.range' lo (hi + 1 - lo)).filter (fun x => decide (x ∉ hs)) : Multiset ℕ) ∧
      2 * nbc L ≤ 3 * hs.length := by
  have hlt : hs.Pairwise (· < ·) := hgap.imp (fun h => by omega)
  rw [← holed_eq_filter hi hs lo hlt (fun h hm => ⟨by have := (hrange h hm).1; omega,
    by have := (hrange h hm).2; omega⟩)] at hcard hodd ⊢
  obtain ⟨L, hL, hLe, hLn⟩ := holes_main_nb hi hs lo none hgap
    (fun h hm => (hrange h (List.mem_of_mem_head? hm)).1)
    (fun h hm => (hrange h hm).2) (fun t ht => by simp at ht)
    (by simpa [pendList] using hcard) (by simpa [pendList, oddc] using hodd)
  exact ⟨L, hL, by simpa [pendList] using hLe, by simpa [pendList] using hLn⟩

/-! ### Counting free positions -/

/-- `x` is at distance `≥ 7` from every element of `H`. -/
def freeB (x : ℕ) (H : List ℕ) : Bool := H.all (fun h => decide (x + 7 ≤ h ∨ h + 7 ≤ x))

theorem freeB_iff (x : ℕ) (H : List ℕ) : freeB x H = true ↔ ∀ h ∈ H, x + 7 ≤ h ∨ h + 7 ≤ x := by
  simp [freeB]

theorem countP_or_le {α : Type*} (p q : α → Bool) :
    ∀ l : List α, l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q
  | [] => by simp
  | a :: l => by
    have := countP_or_le p q l
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem count_near (h k s W : ℕ) :
    (List.range' s W).countP (fun x => decide (h < x + k + 7 ∧ x + k < h + 7)) ≤ 13 := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range' s W).filter
      (fun x => decide (h < x + k + 7 ∧ x + k < h + 7))).Nodup := (List.nodup_range').filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc _ ≤ (Finset.Ico (h + 1 - (k + 7)) (h + 7 - k)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
        simp only [Finset.mem_Ico]
        omega
    _ ≤ 13 := by rw [Nat.card_Ico]; omega

theorem count_bad (k s W : ℕ) : ∀ H : List ℕ,
    (List.range' s W).countP (fun x => !freeB (x + k) H) ≤ 13 * H.length
  | [] => by simp [freeB]
  | h :: H => by
    have e : (fun x => !freeB (x + k) (h :: H)) =
        (fun x => decide (h < x + k + 7 ∧ x + k < h + 7) || !freeB (x + k) H) := by
      funext x
      simp only [freeB, List.all_cons, Bool.not_and]
      congr 1
      by_cases hx : h < x + k + 7 ∧ x + k < h + 7
      · simp only [hx]; simp; omega
      · simp only [hx, decide_false]; simp; omega
    rw [e]
    have := countP_or_le (fun x => decide (h < x + k + 7 ∧ x + k < h + 7))
      (fun x => !freeB (x + k) H) (List.range' s W)
    have := count_near h k s W
    have := count_bad k s W H
    simp only [List.length_cons]
    omega

theorem exists_of_countP_lt {p : ℕ → Bool} {l : List ℕ} (h : l.countP p < l.length) :
    ∃ x ∈ l, p x = false := by
  by_contra hc
  push Not at hc
  have : l.countP p = l.length := List.countP_eq_length.2 (fun a ha => by simpa using hc a ha)
  omega

theorem exists_free1 (H : List ℕ) (s W : ℕ) (hW : 13 * H.length < W) :
    ∃ x, s ≤ x ∧ x < s + W ∧ freeB x H = true := by
  have := count_bad 0 s W H
  obtain ⟨x, hx, hb⟩ := exists_of_countP_lt (p := fun x => !freeB (x + 0) H)
    (l := List.range' s W) (by simp only [List.length_range']; omega)
  rw [List.mem_range'_1] at hx
  exact ⟨x, hx.1, hx.2, by simpa using hb⟩

theorem exists_free2 (H : List ℕ) (k s W : ℕ) (hW : 26 * H.length < W) :
    ∃ x, s ≤ x ∧ x < s + W ∧ freeB x H = true ∧ freeB (x + k) H = true := by
  have h1 := count_bad 0 s W H
  have h2 := count_bad k s W H
  have h3 := countP_or_le (fun x => !freeB (x + 0) H) (fun x => !freeB (x + k) H)
    (List.range' s W)
  obtain ⟨x, hx, hb⟩ := exists_of_countP_lt
    (p := fun x => (!freeB (x + 0) H) || !freeB (x + k) H)
    (l := List.range' s W) (by simp only [List.length_range']; omega)
  rw [List.mem_range'_1] at hx
  simp only [Nat.add_zero, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hb
  exact ⟨x, hx.1, hx.2, hb.1, hb.2⟩

/-! ### Greedy placement of the holes -/

/-- Pairwise distance `≥ 7`. -/
def Sep (H : List ℕ) : Prop := H.Pairwise (fun x y => x + 7 ≤ y ∨ y + 7 ≤ x)

theorem sep_cons {x : ℕ} {H : List ℕ} (hx : freeB x H = true) (hH : Sep H) : Sep (x :: H) :=
  List.pairwise_cons.2 ⟨(freeB_iff x H).1 hx, hH⟩

theorem freeB_cons {x y : ℕ} {H : List ℕ} (hxy : x + 7 ≤ y ∨ y + 7 ≤ x) (hx : freeB x H = true) :
    freeB x (y :: H) = true := by
  simp only [freeB, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  exact ⟨hxy, hx⟩

theorem cons4_swap (a b c d : ℕ) (m : Multiset ℕ) :
    a ::ₘ b ::ₘ c ::ₘ d ::ₘ m = c ::ₘ d ::ₘ a ::ₘ b ::ₘ m := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c, Multiset.cons_swap b d,
    Multiset.cons_swap a d]

/-- Partner pairs `(t, t + D)` for the outside pairs `(y, y + D)`. -/
theorem place_pairs (lo M h0 Dmax : ℕ) (hM : lo + 26 * h0 + 4 + Dmax ≤ M) :
    ∀ (pairs : List (ℕ × ℕ)) (H : List ℕ),
    (∀ p ∈ pairs, 7 ≤ p.2 - p.1 ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ Dmax) →
    Sep H → (∀ h ∈ H, lo + 3 ≤ h ∧ h ≤ M) → H.length + 2 * pairs.length ≤ h0 →
    ∃ (H' : List ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)),
      Sep H' ∧ (∀ h ∈ H', lo + 3 ≤ h ∧ h ≤ M) ∧ H'.length = H.length + 2 * pairs.length ∧
      (∀ q ∈ Q, IsSq q) ∧ Q.length = pairs.length ∧
      ((Q.flatMap sqList : List ℕ) : Multiset ℕ) + (H : Multiset ℕ) =
        ((pairs.flatMap (fun p => [p.1, p.2]) : List ℕ) : Multiset ℕ) + (H' : Multiset ℕ)
  | [], H, _, hH, hr, _ => ⟨H, [], hH, hr, by simp, by simp, rfl, by simp⟩
  | p :: rest, H, hp, hH, hr, hlen => by
    obtain ⟨hD7, hle, hDm⟩ := hp p (by simp)
    simp only [List.length_cons] at hlen
    obtain ⟨t, ht1, ht2, hft, hftD⟩ :=
      exists_free2 H (p.2 - p.1) (lo + 3) (26 * h0 + 1) (by omega)
    have hH1 : Sep (t :: (t + (p.2 - p.1)) :: H) :=
      sep_cons (freeB_cons (Or.inl (by omega)) hft) (sep_cons hftD hH)
    have hr1 : ∀ h ∈ t :: (t + (p.2 - p.1)) :: H, lo + 3 ≤ h ∧ h ≤ M := by
      intro h hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · omega
      · omega
      · exact hr h hm
    obtain ⟨H', Q, hH', hr', hl', hQ, hQl, hQe⟩ := place_pairs lo M h0 Dmax hM rest
      (t :: (t + (p.2 - p.1)) :: H) (fun p hm => hp p (by simp [hm])) hH1 hr1
      (by simp only [List.length_cons]; omega)
    refine ⟨H', (p.1, p.2, t, t + (p.2 - p.1)) :: Q, hH', hr', ?_, ?_, ?_, ?_⟩
    · simp only [hl', List.length_cons]; omega
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp only [IsSq]; omega
      · exact hQ q hq
    · simp [hQl]
    · simp only [List.flatMap_cons, sqList, ← Multiset.coe_add] at hQe ⊢
      rw [add_assoc _ _ (H' : Multiset ℕ), ← hQe]
      simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, Multiset.add_cons,
        zero_add]
      exact cons4_swap _ _ _ _ _

/-- Triples `a, b, c = b + (a − z)` for the outside singles `z`: squares `(z, a, b, c)`. -/
theorem place_singles (lo M h0 Y : ℕ) (hM : lo + 39 * h0 + Y + 8 ≤ M) :
    ∀ (singles : List ℕ) (H : List ℕ),
    (∀ z ∈ singles, z + 7 ≤ lo ∧ lo ≤ z + Y) →
    Sep H → (∀ h ∈ H, lo + 3 ≤ h ∧ h ≤ M) → H.length + 3 * singles.length ≤ h0 →
    ∃ (H' : List ℕ) (Q : List (ℕ × ℕ × ℕ × ℕ)),
      Sep H' ∧ (∀ h ∈ H', lo + 3 ≤ h ∧ h ≤ M) ∧ H'.length = H.length + 3 * singles.length ∧
      (∀ q ∈ Q, IsSq q) ∧ Q.length = singles.length ∧
      ((Q.flatMap sqList : List ℕ) : Multiset ℕ) + (H : Multiset ℕ) =
        (singles : Multiset ℕ) + (H' : Multiset ℕ)
  | [], H, _, hH, hr, _ => ⟨H, [], hH, hr, by simp, by simp, rfl, by simp⟩
  | z :: rest, H, hz, hH, hr, hlen => by
    obtain ⟨hz1, hz2⟩ := hz z (by simp)
    simp only [List.length_cons] at hlen
    obtain ⟨a, ha1, ha2, hfa⟩ := exists_free1 H (lo + 3) (13 * h0 + 1) (by omega)
    obtain ⟨b, hb1, hb2, hfb, hfc⟩ :=
      exists_free2 (a :: H) (a - z) (lo + 3) (26 * h0 + 1) (by simp only [List.length_cons]; omega)
    have hH1 : Sep (b :: (b + (a - z)) :: a :: H) :=
      sep_cons (freeB_cons (Or.inl (by omega)) hfb) (sep_cons hfc (sep_cons hfa hH))
    have hr1 : ∀ h ∈ b :: (b + (a - z)) :: a :: H, lo + 3 ≤ h ∧ h ≤ M := by
      intro h hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | hm
      · omega
      · omega
      · omega
      · exact hr h hm
    obtain ⟨H', Q, hH', hr', hl', hQ, hQl, hQe⟩ := place_singles lo M h0 Y hM rest
      (b :: (b + (a - z)) :: a :: H) (fun z hm => hz z (by simp [hm])) hH1 hr1
      (by simp only [List.length_cons]; omega)
    refine ⟨H', (z, a, b, b + (a - z)) :: Q, hH', hr', ?_, ?_, ?_, ?_⟩
    · simp only [hl', List.length_cons]; omega
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp only [IsSq]; omega
      · exact hQ q hq
    · simp [hQl]
    · simp only [List.flatMap_cons, sqList, ← Multiset.coe_add, ← Multiset.cons_coe,
        Multiset.cons_add] at hQe ⊢
      rw [← hQe]
      simp only [Multiset.coe_nil, Multiset.add_cons, zero_add]
      rw [Multiset.cons_swap a b, Multiset.cons_swap a (b + (a - z))]

/-! ### Parity and multiset bookkeeping -/

theorem oddc_sq_even (q : ℕ × ℕ × ℕ × ℕ) (hq : IsSq q) : oddc (sqList q) % 2 = 0 := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [IsSq] at hq
  simp only [sqList, oddc_cons, oddc_nil]
  split_ifs <;> omega

theorem oddc_flat_even : ∀ Q : List (ℕ × ℕ × ℕ × ℕ), (∀ q ∈ Q, IsSq q) →
    oddc (Q.flatMap sqList) % 2 = 0
  | [], _ => by simp [oddc]
  | q :: Q, h => by
    have h1 := oddc_sq_even q (h q (by simp))
    have h2 := oddc_flat_even Q (fun q hq => h q (by simp [hq]))
    rw [List.flatMap_cons, oddc_append]
    omega

theorem oddc_coe {l₁ l₂ : List ℕ} (h : (l₁ : Multiset ℕ) = l₂) : oddc l₁ = oddc l₂ :=
  (Multiset.coe_eq_coe.1 h).countP_eq _

theorem filter_holes (l hs : List ℕ) (hl : l.Nodup) (hh : hs.Nodup) (hsub : ∀ x ∈ hs, x ∈ l) :
    ((l.filter (fun x => decide (x ∉ hs)) : List ℕ) : Multiset ℕ) + (hs : Multiset ℕ) = l := by
  have h1 := List.filter_append_perm (fun x => decide (x ∉ hs)) l
  have h2 : (l.filter (fun x => !decide (x ∉ hs))).Perm hs := by
    rw [List.perm_ext_iff_of_nodup (hl.filter _) hh]
    intro a
    simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  rw [Multiset.coe_add, Multiset.coe_eq_coe]
  exact (h2.symm.append_left _).trans h1

/-! ### The top interval -/

/-- **The top interval** (`research/asymptotic_proof.md` §3.4). `[lo, hi]` together with the
outside pairs `(y, y + D)` and singles `z` is a disjoint union of squares (as multisets), among
them at least `(hi − lo)/8` blocks, and at most `4·#pairs + 5.5·#singles` non-block squares
(`#pairs + #singles` partner/triple squares and `≤ 3/2` Lemma H squares per hole). -/
theorem top_interval (lo hi Dmax Y : ℕ) (pairs : List (ℕ × ℕ)) (singles : List ℕ)
    (hp : ∀ p ∈ pairs, 7 ≤ p.2 - p.1 ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ Dmax ∧ p.2 < lo)
    (hs : ∀ z ∈ singles, z + 7 ≤ lo ∧ lo ≤ z + Y)
    (hroom : 100 * (2 * pairs.length + 3 * singles.length + 2) + 2 * Dmax + 2 * Y + 1000 ≤ hi - lo)
    (hcard : ((hi + 1 - lo) + 2 * pairs.length + singles.length) % 4 = 0)
    (hodd : (oddc (List.range' lo (hi + 1 - lo)) + oddc (pairs.flatMap (fun p => [p.1, p.2])) +
      oddc singles) % 2 = 0) :
    ∃ Q : List (ℕ × ℕ × ℕ × ℕ), (∀ q ∈ Q, IsSq q) ∧
      (Q.flatMap sqList).Perm (List.range' lo (hi + 1 - lo) ++
        pairs.flatMap (fun p => [p.1, p.2]) ++ singles) ∧
      (hi - lo) / 8 ≤ (Q.filter (fun q => decide (IsBlock q))).length ∧
      2 * (Q.filter (fun q => !decide (IsBlock q))).length ≤
        8 * pairs.length + 11 * singles.length := by
  -- the top part `(hstar, hi]` of `4 b` elements is cut into blocks
  obtain ⟨b, hb⟩ : ∃ b, b = (hi - lo) / 8 := ⟨_, rfl⟩
  obtain ⟨hstar, hhs⟩ : ∃ hstar, hstar = hi - 4 * b := ⟨_, rfl⟩
  have hroom' : lo + 50 * (2 * pairs.length + 3 * singles.length) + 600 + Dmax + Y ≤ hstar := by
    omega
  -- holes: first triples for the singles, then partner pairs
  obtain ⟨H1, Qs, hH1, hr1, hl1, hQs, hQsl, hQse⟩ :=
    place_singles lo (hstar - 3) (2 * pairs.length + 3 * singles.length) Y (by omega) singles []
      hs (by simp [Sep]) (by simp) (by simp)
  obtain ⟨H2, Qp, hH2, hr2, hl2, hQp, hQpl, hQpe⟩ :=
    place_pairs lo (hstar - 3) (2 * pairs.length + 3 * singles.length) Dmax (by omega) pairs H1
      (fun p hm => ⟨(hp p hm).1, (hp p hm).2.1, (hp p hm).2.2.1⟩) hH1 hr1 (by simp at hl1; omega)
  -- sort the holes
  set hsl := H2.mergeSort (fun a b => decide (a ≤ b)) with hhsl
  have hperm : hsl.Perm H2 := List.mergeSort_perm _ _
  have hsorted : hsl.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) H2
  have hsep : Sep hsl := (hperm.pairwise_iff (fun h => h.symm)).2 hH2
  have hgap : hsl.Pairwise (fun a b => a + 7 ≤ b) :=
    (hsorted.and hsep).imp (fun h => by have := h.1; have := h.2; simp at *; omega)
  have hrange : ∀ h ∈ hsl, lo + 3 ≤ h ∧ h + 3 ≤ hstar := fun h hm => by
    have := hr2 h (hperm.subset hm); omega
  have hnd : hsl.Nodup := hgap.imp (fun h => by omega)
  have hlen : hsl.length = 2 * pairs.length + 3 * singles.length := by
    rw [hperm.length_eq, hl2, hl1]; simp; omega
  -- the lower part minus the holes
  have hFe := filter_holes (List.range' lo (hstar + 1 - lo)) hsl List.nodup_range' hnd
    (fun x hx => by have := hrange x hx; rw [List.mem_range'_1]; omega)
  set F := (List.range' lo (hstar + 1 - lo)).filter (fun x => decide (x ∉ hsl)) with hF
  have hFlen : F.length + hsl.length = hstar + 1 - lo := by
    have := congrArg Multiset.card hFe
    simpa using this
  have hFodd : oddc F + oddc hsl = oddc (List.range' lo (hstar + 1 - lo)) := by
    rw [← oddc_append]; apply oddc_coe; simpa using hFe
  -- the partner/triple squares
  have hQe : (((Qs ++ Qp).flatMap sqList : List ℕ) : Multiset ℕ) =
      (singles : Multiset ℕ) + ((pairs.flatMap (fun p => [p.1, p.2]) : List ℕ) : Multiset ℕ) +
        (hsl : Multiset ℕ) := by
    simp only [Multiset.coe_nil, add_zero] at hQse
    rw [Multiset.coe_eq_coe.2 hperm, List.flatMap_append, ← Multiset.coe_add, hQse, add_assoc,
      add_comm (H1 : Multiset ℕ), hQpe, add_assoc]
  have hQodd : oddc ((Qs ++ Qp).flatMap sqList) % 2 = 0 :=
    oddc_flat_even _ (fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact hQs q hq
      · exact hQp q hq)
  have hQodd' : oddc ((Qs ++ Qp).flatMap sqList) =
      oddc singles + oddc (pairs.flatMap (fun p => [p.1, p.2])) + oddc hsl := by
    rw [← oddc_append, ← oddc_append]; apply oddc_coe; simpa using hQe
  -- the whole interval
  have hfull : List.range' lo (hi + 1 - lo) =
      List.range' lo (hstar + 1 - lo) ++ List.range' (hstar + 1) (4 * b) := by
    rw [show hi + 1 - lo = (hstar + 1 - lo) + 4 * b by omega, range'_split,
      show lo + (hstar + 1 - lo) = hstar + 1 by omega]
  have hoddfull : oddc (List.range' lo (hi + 1 - lo)) =
      oddc (List.range' lo (hstar + 1 - lo)) + 2 * b := by
    rw [hfull, oddc_append, oddc_range'_four_mul]
  -- Lemma H on the lower part
  obtain ⟨L, hL, hLe, hLn⟩ := holes_lemma_nb lo hstar hsl hgap hrange
    (by rw [← hF]; omega) (by rw [← hF]; show oddc F % 2 = 0; omega)
  refine ⟨L ++ blocks (hstar + 1) b ++ (Qs ++ Qp), ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact hL q hq
      · exact blocks_isSq _ _ q hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact hQs q hq
      · exact hQp q hq
  · rw [← Multiset.coe_eq_coe]
    rw [List.flatMap_append, List.flatMap_append, ← Multiset.coe_add, ← Multiset.coe_add, hLe,
      coe_blocks, hQe, ← hF, ← Multiset.coe_add, ← Multiset.coe_add, hfull, ← Multiset.coe_add,
      ← hFe]
    abel
  · simp only [List.filter_append, List.length_append, blocks_filter_block]
    omega
  · change 2 * nbc _ ≤ _
    rw [nbc_append, nbc_append, nbc_blocks]
    have := nbc_le_length (Qs ++ Qp)
    simp only [List.length_append, hQsl, hQpl] at this
    omega

end PowerProducts
