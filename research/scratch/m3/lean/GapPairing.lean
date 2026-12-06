import PowerProducts.AbsorbAll

/-!
# Gap pairing (M3 scratch, `research/scratch/m3/REPORT.md` §1 Step 1)

A strictly increasing list `L` of even length is cut into neighbour pairs
`(L[0], L[1]), (L[2], L[3]), …`. Pairs with the same gap are joined into additive squares
`(a, a+g, a+q, a+q+g)`; at most one pair per gap is left over. Within one gap the squares have
disjoint, ordered hulls.

(The construction in the proof processes the pairs from the right, so for a gap with an odd
number of pairs the *first* pair of that gap is the leftover; the statement only claims
existence.)
-/

namespace PowerProducts

/-- `a, b` are the two elements of the `i`-th neighbour pair `(L[2i], L[2i+1])` of `L`. -/
def NbPair (L : List ℕ) (a b : ℕ) : Prop := ∃ i, L[2 * i]? = some a ∧ L[2 * i + 1]? = some b

/-- The gap of a square `(a, a+g, a+q, a+q+g)`. -/
def qgap (s : Quad) : ℕ := s.2.1 - s.1

/-- The cells of a leftover pair `(a, g)`. -/
def pcells (p : ℕ × ℕ) : List ℕ := [p.1, p.1 + p.2]

/-- A square of the gap pairing of `L`. -/
def GoodSq (L : List ℕ) (s : Quad) : Prop :=
  ∃ a g q, s = (a, a + g, a + q, a + q + g) ∧ 0 < g ∧ g < q ∧
    NbPair L a (a + g) ∧ NbPair L (a + q) (a + q + g)

theorem NbPair.cons2 {L : List ℕ} {a b : ℕ} (x y : ℕ) (h : NbPair L a b) :
    NbPair (x :: y :: L) a b := by
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨i + 1, ?_, ?_⟩
  · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]; simpa using h1
  · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring]; simpa using h2

theorem GoodSq.cons2 {L : List ℕ} {s : Quad} (x y : ℕ) (h : GoodSq L s) :
    GoodSq (x :: y :: L) s := by
  obtain ⟨a, g, q, hs, h0, hq, h1, h2⟩ := h
  exact ⟨a, g, q, hs, h0, hq, h1.cons2 x y, h2.cons2 x y⟩

theorem GoodSq.normSq {L : List ℕ} {s : Quad} (h : GoodSq L s) : NormSq s := by
  obtain ⟨a, g, q, rfl, -⟩ := h
  simp only [NormSq, IsSq]; omega

theorem GoodSq.qgap_eq {L : List ℕ} {s : Quad} (h : GoodSq L s) :
    ∃ a g q, s = (a, a + g, a + q, a + q + g) ∧ qgap s = g := by
  obtain ⟨a, g, q, rfl, -⟩ := h
  exact ⟨a, g, q, rfl, by simp [qgap]⟩

/-- The invariant of the gap pairing (with the auxiliary clause 6 used in the induction). -/
def GPInv (L : List ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)) : Prop :=
  L.Perm (SQ.flatMap sqList ++ LP.flatMap pcells) ∧
  (∀ s ∈ SQ, GoodSq L s) ∧
  (∀ p ∈ LP, 0 < p.2 ∧ NbPair L p.1 (p.1 + p.2)) ∧
  (LP.map Prod.snd).Nodup ∧
  (∀ g, (SQ.filter (fun s => qgap s = g)).Pairwise (fun s t => s.2.2.2 < t.1)) ∧
  (∀ p ∈ LP, ∀ s ∈ SQ, qgap s = p.2 → p.1 + p.2 < s.1)

theorem gp_aux : ∀ (L : List ℕ), L.Pairwise (· < ·) → L.length % 2 = 0 →
    ∃ SQ LP, GPInv L SQ LP
  | [], _, _ => ⟨[], [], by simp [GPInv]⟩
  | [_], _, h => by simp at h
  | x :: y :: L', hL, hev => by
    obtain ⟨SQ, LP, hperm, hsq, hlp, hnd, hord, hbef⟩ :=
      gp_aux L' (List.Pairwise.of_cons (List.Pairwise.of_cons hL)) (by simp at hev; omega)
    have hxy : x < y := List.rel_of_pairwise_cons hL (by simp)
    have hyL : ∀ z ∈ L', y < z := fun z hz => List.rel_of_pairwise_cons hL.of_cons hz
    have hmemS : ∀ s ∈ SQ, s.1 ∈ L' := fun s hs =>
      hperm.symm.subset (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, by simp [sqList]⟩))
    have hmemP : ∀ p ∈ LP, p.1 ∈ L' := fun p hp =>
      hperm.symm.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp [pcells]⟩))
    have hnb : NbPair (x :: y :: L') x (x + (y - x)) :=
      ⟨0, by simp, by simp; omega⟩
    by_cases hex : ∃ p ∈ LP, p.2 = y - x
    · obtain ⟨p, hp, hpg⟩ := hex
      obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hp
      obtain ⟨b, g⟩ := p
      simp only at hpg
      subst hpg
      have hb : y < b := hyL b (hmemP _ hp)
      have hgn : (y - x) ∉ (s1 ++ s2).map Prod.snd := by
        have h' := hnd
        simp only [List.map_append, List.map_cons] at h'
        have := List.nodup_middle.1 h'
        rw [List.nodup_cons] at this
        simpa using this.1
      refine ⟨(x, y, b, b + (y - x)) :: SQ, s1 ++ s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.perm_iff_count] at hperm ⊢
        intro z
        have h := hperm z
        simp only [List.flatMap_append, List.flatMap_cons, List.count_append, List.count_cons,
          sqList, pcells, List.count_nil, beq_iff_eq] at h ⊢
        split_ifs at h ⊢ <;> omega
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · refine ⟨x, y - x, b - x, by simp only [Prod.mk.injEq, true_and]; omega, by omega,
            by omega,
            hnb, ?_⟩
          have := (hlp _ hp).2
          rw [show x + (b - x) = b by omega]
          exact this.cons2 x y
        · exact (hsq s hs).cons2 x y
      · intro p hp'
        have h1 := hlp p (by simp at hp' ⊢; tauto)
        exact ⟨h1.1, h1.2.cons2 x y⟩
      · refine hnd.sublist ?_
        simp only [List.map_append, List.map_cons]
        exact List.Sublist.append_left (List.sublist_cons_self _ _) _
      · intro g'
        rw [List.filter_cons]
        split_ifs with hg
        · refine List.pairwise_cons.2 ⟨fun t ht => ?_, hord g'⟩
          rw [List.mem_filter] at ht
          have h1 : qgap (x, y, b, b + (y - x)) = y - x := rfl
          simp only [decide_eq_true_eq] at hg ht
          exact hbef (b, y - x) hp t ht.1 (by simp only; omega)
        · exact hord g'
      · intro p hp' s hs hgs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact absurd (List.mem_map.2 ⟨p, hp', (show qgap (x, y, b, b + (y - x)) = y - x from rfl) ▸ hgs.symm⟩) hgn
        · exact hbef p (by simp at hp' ⊢; tauto) s hs hgs
    · push Not at hex
      refine ⟨SQ, (x, y - x) :: LP, ?_, ?_, ?_, ?_, hord, ?_⟩
      · rw [List.perm_iff_count] at hperm ⊢
        intro z
        have h := hperm z
        simp only [List.flatMap_cons, List.count_append, List.count_cons, pcells,
          List.count_nil, beq_iff_eq] at h ⊢
        split_ifs at h ⊢ <;> omega
      · exact fun s hs => (hsq s hs).cons2 x y
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨by simp only; omega, hnb⟩
        · exact ⟨(hlp p hp).1, (hlp p hp).2.cons2 x y⟩
      · refine List.nodup_cons.2 ⟨?_, hnd⟩
        simp only [List.mem_map, not_exists, not_and]
        exact fun p hp h => hex p hp h
      · intro p hp s hs hgs
        rcases List.mem_cons.1 hp with rfl | hp
        · have := hyL _ (hmemS s hs); simp only; omega
        · exact hbef p hp s hs hgs

/-- **Gap pairing.** A strictly increasing list of even length is (up to permutation) the cells of
squares `(a, a+g, a+q, a+q+g)`, `0 < g < q`, plus leftover pairs `(a, g)` (cells `a, a+g`); both
pairs of each square and every leftover pair are neighbour pairs `(L[2i], L[2i+1])`; leftover
gaps are pairwise distinct; squares of one gap have disjoint, ordered hulls. -/
theorem gap_pairing (L : List ℕ) (hL : L.Pairwise (· < ·)) (hev : L.length % 2 = 0) :
    ∃ (SQ : List Quad) (LP : List (ℕ × ℕ)),
      L.Perm (SQ.flatMap sqList ++ LP.flatMap pcells) ∧
      (∀ s ∈ SQ, GoodSq L s ∧ NormSq s) ∧
      (∀ p ∈ LP, 0 < p.2 ∧ NbPair L p.1 (p.1 + p.2)) ∧
      (LP.map Prod.snd).Nodup ∧
      (∀ g, (SQ.filter (fun s => qgap s = g)).Pairwise (fun s t => s.2.2.2 < t.1)) := by
  obtain ⟨SQ, LP, h1, h2, h3, h4, h5, -⟩ := gp_aux L hL hev
  exact ⟨SQ, LP, h1, fun s hs => ⟨h2 s hs, (h2 s hs).normSq⟩, h3, h4, h5⟩

theorem NbPair.sub_le {L : List ℕ} {a b D : ℕ}
    (hD : ∀ i (h : i + 1 < L.length), L[i + 1] - L[i] ≤ D) (h : NbPair L a b) : b - a ≤ D := by
  obtain ⟨i, h1, h2⟩ := h
  obtain ⟨hi2, e2⟩ := List.getElem?_eq_some_iff.1 h2
  obtain ⟨hi1, e1⟩ := List.getElem?_eq_some_iff.1 h1
  have := hD (2 * i) hi2
  rw [e1, e2] at this
  exact this

/-- **Gap pairing with bounded neighbour differences.** If all neighbour differences of `L` are
at most `D`, all gaps are at most `D`, hence there are at most `D` leftover pairs. -/
theorem gap_pairing_bound (L : List ℕ) (hL : L.Pairwise (· < ·)) (hev : L.length % 2 = 0)
    (D : ℕ) (hD : ∀ i (h : i + 1 < L.length), L[i + 1] - L[i] ≤ D) :
    ∃ (SQ : List Quad) (LP : List (ℕ × ℕ)),
      L.Perm (SQ.flatMap sqList ++ LP.flatMap pcells) ∧
      (∀ s ∈ SQ, GoodSq L s ∧ NormSq s) ∧
      (∀ p ∈ LP, 0 < p.2 ∧ NbPair L p.1 (p.1 + p.2)) ∧
      (LP.map Prod.snd).Nodup ∧
      (∀ g, (SQ.filter (fun s => qgap s = g)).Pairwise (fun s t => s.2.2.2 < t.1)) ∧
      (∀ s ∈ SQ, qgap s ≤ D) ∧ (∀ p ∈ LP, p.2 ≤ D) ∧ LP.length ≤ D := by
  obtain ⟨SQ, LP, h1, h2, h3, h4, h5⟩ := gap_pairing L hL hev
  have hP : ∀ p ∈ LP, p.2 ≤ D := fun p hp => by
    have := (h3 p hp).2.sub_le hD
    simpa using this
  refine ⟨SQ, LP, h1, h2, h3, h4, h5, ?_, hP, ?_⟩
  · intro s hs
    obtain ⟨a, g, q, rfl, -, -, hn, -⟩ := (h2 s hs).1
    have := hn.sub_le hD
    simp only [qgap]; omega
  · have hsub : (LP.map Prod.snd).toFinset ⊆ Finset.Icc 1 D := by
      intro g hg
      simp only [List.mem_toFinset, List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      have := (h3 p hp).1
      have := hP p hp
      simp only [Finset.mem_Icc]; omega
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup h4, List.length_map, Nat.card_Icc] at this
    omega

end PowerProducts
