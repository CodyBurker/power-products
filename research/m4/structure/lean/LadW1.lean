import W1U
import PoolLadder

/-!
# W1: `LadPickU 10332 12821 (fun _ => 33)` from H3's pool ladder

The pool `P` is the sorted list of pair starts of the gap-1 squares of the gap pairing.
* density (`hD`): H3's `ER.density_of_runs` from `ERuns`;
* the leftover gap-1 pair lies below `A` (GPInv clause 6 + density at `X = A`), so every gap-1
  neighbour pair above `A` is a pair of a gap-1 square (`start_in_P`);
* seed: the first start `p0 ≥ max (Atop + 1) (A + 44)`, then 22 consecutive starts (hole-free
  run, `p0 + 43 ≤ A + 145 ≤ B` by room 457);
* uppers: one start from each `{A+2+2k, A+3+2k}`, `k < 20`, away from `Atop` (≥ 18 of them);
* `m = 7` (A ≤ 10752) or `8`, `npad = 17 − m`, so `|Lad| = 33`.
-/

namespace PowerProducts
namespace W1

open M3I XP Classical

section
variable {E L : List ℕ} {A hi Atop kh B : ℕ} {SQ : List Quad} {LP : List (ℕ × ℕ)}

theorem idx_next {L : List ℕ} (hs : L.Pairwise (· < ·)) (k : ℕ) (hk : k < L.length) (y : ℕ)
    (ey : L[k] = y) (hy : y + 1 ∈ L) : ∃ hk' : k + 1 < L.length, L[k + 1] = y + 1 := by
  have hpw := List.pairwise_iff_getElem.1 hs
  obtain ⟨k', hk', ey'⟩ := List.getElem_of_mem hy
  have hkk : k < k' := by
    by_contra hc
    rcases Nat.lt_or_ge k' k with h | h
    · have := hpw _ _ hk' hk h; omega
    · have : k = k' := by omega
      subst this; omega
  have hk1 : k + 1 < L.length := by omega
  refine ⟨hk1, ?_⟩
  rcases Nat.lt_or_ge (k + 1) k' with h | h
  · have a1 := hpw _ _ hk hk1 (by omega)
    have a2 := hpw _ _ hk1 hk' h
    omega
  · have : k + 1 = k' := by omega
    subst this; exact ey'

theorem nb_next {L : List ℕ} (hs : L.Pairwise (· < ·)) {a : ℕ} (h : NbPair L a (a + 1))
    (h2 : a + 2 ∈ L) (h3 : a + 3 ∈ L) : NbPair L (a + 2) (a + 3) := by
  obtain ⟨i, -, e2⟩ := h
  obtain ⟨hk, ek⟩ := List.getElem?_eq_some_iff.1 e2
  obtain ⟨hk2, ek2⟩ := idx_next hs (2 * i + 1) hk (a + 1) ek (by simpa using h2)
  obtain ⟨hk3, ek3⟩ := idx_next hs (2 * i + 1 + 1) hk2 (a + 1 + 1) ek2 (by simpa using h3)
  refine ⟨i + 1, ?_, ?_⟩
  · rw [List.getElem?_eq_some_iff]
    exact ⟨by omega, by simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]; rw [ek2]⟩
  · rw [List.getElem?_eq_some_iff]
    exact ⟨by omega, by simp only [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring]; rw [ek3]⟩

/-- The gap-1 leftover pair lies below `A`. -/
theorem lp_low (G : GSet E L A hi Atop kh B SQ LP) (hAB : A ≤ B) (hA : 1280 ≤ A)
    (hRun : ERuns A E) {y : ℕ} (hy : (y, 1) ∈ LP) : y + 1 < A := by
  obtain ⟨y', ⟨s, hs, hg, hsy⟩, hy1, -⟩ :=
    ER.density_of_runs G hAB hRun A (by omega) le_rfl
  have h6 := G.hGP.2.2.2.2.2 _ hy s hs (by simpa using hg)
  obtain ⟨a, g, q, rfl, h0, hq, -⟩ := G.hGP.2.1 s hs
  simp only at h6 hsy
  omega

theorem start_in_P (G : GSet E L A hi Atop kh B SQ LP) (hAB : A ≤ B) (hA : 1280 ≤ A)
    (hRun : ERuns A E) {y : ℕ} (hy : NbPair L y (y + 1)) (hyA : A ≤ y) :
    ∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y) := by
  rcases ER.nb_classify G hy with h | h
  · exact h
  · have := lp_low G hAB hA hRun h; omega

end

/-- Pair starts of a list of squares. -/
def starts (l : List Quad) : List ℕ := l.flatMap (fun s => [s.1, s.2.2.1])

theorem length_starts : ∀ l : List Quad, (starts l).length = 2 * l.length
  | [] => rfl
  | s :: l => by
    have := length_starts l
    simp only [starts, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at this ⊢
    omega

theorem mem_starts {l : List Quad} {y : ℕ} : y ∈ starts l ↔ ∃ s ∈ l, s.1 = y ∨ s.2.2.1 = y := by
  simp only [starts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s, hs, h | h⟩ <;> exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, h | h⟩ <;> exact ⟨s, hs, by omega⟩

theorem cells_starts : ∀ l : List Quad, (∀ s ∈ l, s.2.1 = s.1 + 1 ∧ s.2.2.2 = s.2.2.1 + 1) →
    PL.cells (starts l) = l.flatMap sqList
  | [] => fun _ => rfl
  | s :: l => fun h => by
    have ih := cells_starts l (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨h1, h2⟩ := h s (List.mem_cons_self ..)
    simp only [PL.cells, starts, List.flatMap_cons, List.flatMap_append] at ih ⊢
    rw [ih]
    simp [sqList, h1, h2]

theorem pairwise_two_of_cells {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hn : (PL.cells l).Nodup) :
    l.Pairwise (fun a b => a + 2 ≤ b) := by
  unfold PL.cells at hn
  have hd := (List.nodup_flatMap.1 hn).2
  refine (hs.and hd).imp ?_
  rintro a b ⟨hab, hdis⟩
  by_contra hc
  rcases Nat.lt_or_ge b (a + 1) with h | h
  · exact hdis (show a ∈ [a, a + 1] by simp) (show a ∈ [b, b + 1] by simp; omega)
  · exact hdis (show a + 1 ∈ [a, a + 1] by simp) (show a + 1 ∈ [b, b + 1] by simp; omega)

/-- `goodK a k`: the slot pair `{A+2+2k, A+3+2k}` (with `A+4+2k`) avoids `Atop = A + a`. -/
def goodK (a k : ℕ) : Bool := !(decide (2 + 2 * k ≤ a) && decide (a ≤ 4 + 2 * k))

theorem goodK_count : ∀ a < 101, 18 ≤ ((List.range 20).filter (goodK a)).length := by
  decide +kernel

/-- **The pool ladder for W1** at room 457, `10332 ≤ A ≤ 12821`, `|Lad| = 33`. -/
theorem ladPickU_33 : LadPickU 10332 12821 (fun _ => 33) := by
  intro E L A hi Atop kh B SQ LP hA hA₁ hroom hhi2 hB hAAt hAt100 hEmem hRun hEtop G
  have hAB : A ≤ B := by omega
  have hA1280 : 1280 ≤ A := by omega
  have hs := G.hsort
  have hnd : L.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have memL : ∀ x, A < x → x ≤ B → x ≠ Atop → x ∈ L := fun x h1 h2 h3 =>
    (G.hL x).2 ⟨hEtop x h1 (by omega) h3, h2⟩
  -- the pool
  set F := SQ.filter (fun q => sqP q = 1) with hF
  have hFsq : ∀ s ∈ F, s.2.1 = s.1 + 1 ∧ s.2.2.2 = s.2.2.1 + 1 := by
    intro s hs'
    obtain ⟨hsS, hp⟩ := List.mem_filter.1 hs'
    obtain ⟨a, g, q, rfl, -⟩ := G.hGP.2.1 s hsS
    have hp' : g = 1 := by simpa [sqP] using hp
    show a + g = a + 1 ∧ a + q + g = a + q + 1
    omega
  set P := (starts F).mergeSort (fun a b => decide (a ≤ b)) with hP
  have hPperm : P.Perm (starts F) := List.mergeSort_perm _ _
  have hcellsP : (PL.cells P).Perm (F.flatMap sqList) := by
    rw [← cells_starts F hFsq]
    unfold PL.cells
    exact hPperm.flatMap_right _
  have hSQnd : (SQ.flatMap sqList).Nodup :=
    ((G.hGP.1.nodup_iff.1 hnd).sublist (List.sublist_append_left _ _))
  have hFnd : (F.flatMap sqList).Nodup := by
    have hpart := (List.filter_append_perm (fun q => decide (sqP q = 1)) SQ).flatMap_right sqList
    have := hpart.nodup_iff.2 hSQnd
    rw [List.flatMap_append] at this
    exact this.sublist (List.sublist_append_left _ _)
  have hFL : ∀ c ∈ F.flatMap sqList, c ∈ L := by
    intro c hc
    obtain ⟨s, hs', hcs⟩ := List.mem_flatMap.1 hc
    exact G.hGP.1.symm.subset (List.mem_append_left _
      (List.mem_flatMap.2 ⟨s, (List.mem_filter.1 hs').1, hcs⟩))
  have hPsorted : P.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (starts F)
    exact this.imp (fun h => by simpa using h)
  have hP2 : P.Pairwise (fun a b => a + 2 ≤ b) :=
    pairwise_two_of_cells hPsorted (hcellsP.nodup_iff.2 hFnd)
  have hPev : P.length % 2 = 0 := by rw [hPperm.length_eq, length_starts]; omega
  have memP : ∀ y, (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y)) → y ∈ P := by
    rintro y ⟨s, hs', hg, hy⟩
    refine hPperm.symm.subset (mem_starts.2 ⟨s, List.mem_filter.2 ⟨hs', ?_⟩, hy⟩)
    exact decide_eq_true hg
  have hPcell : ∀ a ∈ P, a ∈ L ∧ a + 1 ∈ L := by
    intro a ha
    have h1 : a ∈ PL.cells P := List.mem_flatMap.2 ⟨a, ha, by simp⟩
    have h2 : a + 1 ∈ PL.cells P := List.mem_flatMap.2 ⟨a, ha, by simp⟩
    exact ⟨hFL _ (hcellsP.subset h1), hFL _ (hcellsP.subset h2)⟩
  have hPc : ∀ a ∈ P, (A + 5) / 6 ≤ a ∧ a + 1 ≤ hi := by
    intro a ha
    obtain ⟨h1, h2⟩ := hPcell a ha
    have e1 := ((G.hL a).1 h1).1
    have e2 := ((G.hL _).1 h2).2
    exact ⟨G.hlo a e1, by omega⟩
  have startP : ∀ y, A ≤ y → NbPair L y (y + 1) → y ∈ P := fun y hy hn =>
    memP y (start_in_P G hAB hA1280 hRun hn hy)
  have hD := ER.density_of_runs G hAB hRun
  -- the seed
  obtain ⟨a0, ha01, ha02, ha03⟩ : ∃ a0, Atop + 1 ≤ a0 ∧ A + 44 ≤ a0 ∧ a0 ≤ A + 101 :=
    ⟨max (Atop + 1) (A + 44), le_max_left _ _, le_max_right _ _, max_le (by omega) (by omega)⟩
  obtain ⟨y0, hy01, hy02, hy0⟩ := ER.run_nb G
    (hEtop a0 (by omega) (by omega) (by omega)) (hEtop (a0 + 1) (by omega) (by omega) (by omega))
    (hEtop (a0 + 2) (by omega) (by omega) (by omega)) (by omega)
  set p0 := y0 with hp0
  have hseedNb : ∀ i < 22, NbPair L (p0 + 2 * i) (p0 + 2 * i + 1) := by
    intro i
    induction i with
    | zero => intro _; simpa using hy0
    | succ i ih =>
      intro hi
      have := nb_next hs (ih (by omega)) (memL _ (by omega) (by omega) (by omega))
        (memL _ (by omega) (by omega) (by omega))
      simpa [show p0 + 2 * i + 2 = p0 + 2 * (i + 1) by ring,
        show p0 + 2 * i + 3 = p0 + 2 * (i + 1) + 1 by ring] using this
  have hseed : ∀ i < 22, p0 + 2 * i ∈ P := fun i hi =>
    startP _ (by omega) (hseedNb i hi)
  -- the uppers
  let f : ℕ → ℕ := fun k => if NbPair L (A + 2 + 2 * k) (A + 2 + 2 * k + 1) then A + 2 + 2 * k
    else A + 3 + 2 * k
  have hf1 : ∀ k, A + 2 + 2 * k ≤ f k ∧ f k ≤ A + 3 + 2 * k := by
    intro k; simp only [f]; split_ifs <;> omega
  have hfP : ∀ k, k < 20 → goodK (Atop - A) k = true → f k ∈ P := by
    intro k hk hg
    have hg' : Atop - A < 2 + 2 * k ∨ 4 + 2 * k + A < Atop := by simpa [goodK] using hg
    obtain ⟨y, hy1, hy2, hy⟩ := ER.run_nb G (x := A + 2 + 2 * k)
      (hEtop _ (by omega) (by omega) (by omega)) (hEtop _ (by omega) (by omega) (by omega))
      (hEtop _ (by omega) (by omega) (by omega)) (by omega)
    refine startP _ (by have := hf1 k; omega) ?_
    simp only [f]
    split_ifs with h
    · exact h
    · have : y = A + 3 + 2 * k := by
        rcases Nat.lt_or_ge y (A + 3 + 2 * k) with h' | h'
        · have : y = A + 2 + 2 * k := by omega
          subst this; exact absurd hy h
        · omega
      subst this; simpa using hy
  -- choice of m
  obtain ⟨m, hm7, hm1, hm2, hm3⟩ : ∃ m, 7 ≤ m ∧ m ≤ 8 ∧ A ≤ 84 * 2 ^ m ∧ 768 * m + 4600 ≤ A := by
    by_cases h : A ≤ 10752
    · exact ⟨7, le_rfl, by norm_num, by norm_num; omega, by omega⟩
    · exact ⟨8, by norm_num, le_rfl, by norm_num; omega, by omega⟩
  set K := ((List.range 20).filter (goodK (Atop - A))).reverse.take (5 + m) with hK
  have hcnt := goodK_count (Atop - A) (by omega)
  have hKlen : K.length = 5 + m := by
    rw [hK, List.length_take, List.length_reverse]; omega
  have hKmem : ∀ k ∈ K, k < 20 ∧ goodK (Atop - A) k = true := by
    intro k hk
    have := List.mem_reverse.1 (List.mem_of_mem_take hk)
    rw [List.mem_filter, List.mem_range] at this
    exact this
  have hKpw : K.Pairwise (· > ·) := by
    have h1 : ((List.range 20).filter (goodK (Atop - A))).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have h2 : ((List.range 20).filter (goodK (Atop - A))).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]; exact h1
    exact h2.sublist (List.take_sublist _ _)
  set U := K.map f with hU
  -- a long nodup sublist of P (for the count)
  choose yw hyw using fun j : ℕ => (fun hj : j < 26 =>
    hD (A - 127 * j) (by omega) (by omega))
  let yw' : ℕ → ℕ := fun j => if h : j < 26 then yw j h else 0
  have hyw' : ∀ j, j < 26 → (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = yw' j ∨ s.2.2.1 = yw' j)) ∧
      yw' j ≤ A - 127 * j ∧ A - 127 * j < yw' j + 127 := fun j hj => by
    simp only [yw', dif_pos hj]; exact hyw j hj
  have hcntP : 66 ≤ P.length := by
    let W : List ℕ := (List.range 26).map yw'
    let S0 : List ℕ := (List.range 22).map (fun i => p0 + 2 * i)
    let U0 : List ℕ := ((List.range 20).filter (goodK (Atop - A))).map f
    have hWmem : ∀ y ∈ W, y ∈ P ∧ y ≤ A := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      obtain ⟨h1, h2, h3⟩ := hyw' j (List.mem_range.1 hj)
      exact ⟨memP _ h1, by omega⟩
    have hWpw : W.Pairwise (· > ·) := by
      rw [List.pairwise_map]
      refine (List.pairwise_lt_range (n := 26)).imp_of_mem ?_
      intro j j' hj hj' hjj
      obtain ⟨-, a1, a2⟩ := hyw' j (List.mem_range.1 hj)
      obtain ⟨-, b1, b2⟩ := hyw' j' (List.mem_range.1 hj')
      have := List.mem_range.1 hj
      have := List.mem_range.1 hj'
      omega
    have hSpw : S0.Pairwise (· < ·) := by
      rw [List.pairwise_map]; exact List.pairwise_lt_range.imp (fun h => by omega)
    have hUpw : U0.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_range.filter _).imp (fun {k k'} h => by
        have := hf1 k; have := hf1 k'; omega)
    have hX : (W ++ U0 ++ S0).Nodup := by
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hWpw.imp (fun h => Nat.ne_of_gt h),
        hUpw.imp (fun h => Nat.ne_of_lt h), ?_⟩, hSpw.imp (fun h => Nat.ne_of_lt h), ?_⟩
      · intro a ha b hb
        have := (hWmem a ha).2
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
        have := hf1 k; omega
      · intro a ha b hb
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
        rcases List.mem_append.1 ha with ha | ha
        · have := (hWmem a ha).2; omega
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
          have := hf1 k
          have := (List.mem_range.1 (List.mem_filter.1 hk).1)
          omega
    have hsub : W ++ U0 ++ S0 ⊆ P := by
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact (hWmem y hy).1
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
          obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
          exact hfP k (List.mem_range.1 hk1) hk2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        exact hseed i (List.mem_range.1 hi)
    have hlen := (hX.subperm hsub).length_le
    simp only [W, S0, U0, List.length_append, List.length_map,
      List.length_range] at hlen
    omega
  obtain ⟨Lad, R1, h1, h2, h3, h4, h5, h6, h7⟩ :=
    PL.pool_ladder_A9 A m hi P U p0 (17 - m) hm2 hm3 hhi2 hP2 hPev hPc hseed (by omega)
      (by rw [hU, List.length_map, hKlen])
      (by
        intro u hu
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
        obtain ⟨hk1, hk2⟩ := hKmem k hk
        exact hfP k hk1 hk2)
      (by
        rw [hU, List.pairwise_map]
        exact hKpw.imp (fun {k k'} h => by have := hf1 k; have := hf1 k'; omega))
      (by
        intro u hu
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
        have := hf1 k; have := (hKmem k hk).1
        omega)
      (by
        intro u hu i hi
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
        have := hf1 k; have := (hKmem k hk).1
        omega)
      (by
        intro X hX1 hX2
        obtain ⟨y, hy1, hy2, hy3⟩ := hD X hX1 hX2
        exact ⟨y, memP y hy1, hy2, hy3⟩)
      (by omega)
  exact ⟨Lad, R1, h1.trans hcellsP, h2, h3, by omega, by show Lad.length ≤ 33; omega, h5, h6, h7⟩

end W1
end PowerProducts

#print axioms PowerProducts.W1.ladPickU_33
