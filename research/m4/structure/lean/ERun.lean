import PowerProducts.ExpPartitionM3
import RunTable

/-!
# (Erun): density of gap-1 pool starts in `(A/2, A]` (W0 helper H3, `notes.md` §8)

For the gap pairing `GSet E L … SQ LP` of `E = expList A N j Del Add` (`A ≤ B`) with `Del`
sparse (any two elements `≥ 128` apart; true for `SWBlock` when `A ≥ 1280`, `del_sparse`):
every window `(X − 127, X]` with `⌊(A+1)/2⌋ + 254 ≤ X ≤ A` contains a start `y` of a pair of a
gap-1 square of `SQ`.  This is the density hypothesis `hD` of `PL.pool_ladder_A9`.

Pieces: (1) `good_mem_expList` (good `x ∈ (A/2, A]`, `x ∉ Del` ⇒ `x ∈ expList`), (2) `del_sparse`,
(3) `run_nb` + `nb_classify` (a 3-run gives a gap-1 neighbour pair, which is in a gap-1 square
unless it is the gap-1 leftover; the leftover lies below every gap-1 square).
-/

namespace PowerProducts
namespace ER
open M3I FLD XP

/-! ## (1) good numbers of `(A/2, A]` are class numbers -/

theorem t4_vals : V4.val (tileOf ((0, 0, 0, 0) : V4)).t4 = 6 ∧
    V4.val (tileOf ((1, 0, 0, 0) : V4)).t4 = 6 ∧ V4.val (tileOf ((0, 1, 0, 0) : V4)).t4 = 6 ∧
    V4.val (tileOf ((2, 0, 0, 0) : V4)).t4 = 10 := by decide +kernel

theorem cellMax_good {x : ℕ} (hx : good x = true) : 2 * x ≤ cellMax x := by
  simp only [good, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hx
  have key : ∀ (v : V4) (s : ℕ), V4.val v = s → 2 * s ≤ V4.val (tileOf v).t4 → x % s = 0 →
      Nat.gcd (x / s) 210 = 1 → 2 * x ≤ cellMax x := by
    intro v s hv ht hm hg
    subst hv
    have hx' : x = V4.val v * (x / V4.val v) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
    obtain ⟨e1, e2⟩ := sv_rough_of_eq (x := x) (v := v) hg hx'
    rw [cellMax, e1, e2]
    have : 2 * x = 2 * V4.val v * (x / V4.val v) := by rw [Nat.mul_assoc, ← hx']
    rw [this]
    exact Nat.mul_le_mul_right _ ht
  obtain ⟨t1, t2, t3, t4⟩ := t4_vals
  rcases hx with ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩
  · exact key (0, 0, 0, 0) 1 (by decide) (by rw [t1] <;> norm_num) hm hg
  · exact key (1, 0, 0, 0) 2 (by decide) (by rw [t2] <;> norm_num) hm hg
  · exact key (0, 1, 0, 0) 3 (by decide) (by rw [t3] <;> norm_num) hm hg
  · exact key (2, 0, 0, 0) 4 (by decide) (by rw [t4] <;> norm_num) hm hg

theorem good_mem_expList {A N j x : ℕ} {Del Add : List ℕ} (hx : good x = true) (h1 : A < 2 * x)
    (h2 : x ≤ A) (hD : x ∉ Del) : x ∈ expList A N j Del Add := by
  have hc := cellMax_good hx
  have hm : x ∈ (smoothList A).flatMap (classRun A) := mem_flatMap_classRun.2 ⟨by omega, h2, by omega⟩
  unfold expList
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.2 ⟨hm, by simpa using hD⟩))

/-- One 3-run of `E = expList` in every 127-window of `(A/2, A]`, if `Del` is sparse. -/
theorem run_in_window {A N j z : ℕ} {Del Add : List ℕ}
    (hDel : ∀ a ∈ Del, ∀ b ∈ Del, a < b → a + 128 ≤ b) (hz : A < 2 * z) (hzA : z + 126 ≤ A) :
    ∃ x, z ≤ x ∧ x + 2 ≤ z + 126 ∧ x ∈ expList A N j Del Add ∧ x + 1 ∈ expList A N j Del Add ∧
      x + 2 ∈ expList A N j Del Add := by
  obtain ⟨t1, t2, h12, h2, r1, r2⟩ := two_runs z
  simp only [run3, Bool.and_eq_true] at r1 r2
  obtain ⟨⟨g0, g1⟩, g2⟩ := r1
  obtain ⟨⟨g0', g1'⟩, g2'⟩ := r2
  by_cases hA : ∃ d ∈ Del, z + t1 ≤ d ∧ d ≤ z + t1 + 2
  · obtain ⟨d, hd, hd1, hd2⟩ := hA
    have hno : ∀ i < 3, z + t2 + i ∉ Del := by
      intro i hi hm
      have := hDel d hd _ hm (by omega)
      omega
    refine ⟨z + t2, by omega, by omega, ?_, ?_, ?_⟩
    · exact good_mem_expList g0' (by omega) (by omega) (by simpa using hno 0 (by norm_num))
    · exact good_mem_expList g1' (by omega) (by omega) (hno 1 (by norm_num))
    · exact good_mem_expList g2' (by omega) (by omega) (hno 2 (by norm_num))
  · push Not at hA
    have hno : ∀ i < 3, z + t1 + i ∉ Del := by
      intro i hi hm
      have := hA _ hm (by omega)
      omega
    refine ⟨z + t1, by omega, by omega, ?_, ?_, ?_⟩
    · exact good_mem_expList g0 (by omega) (by omega) (by simpa using hno 0 (by norm_num))
    · exact good_mem_expList g1 (by omega) (by omega) (hno 1 (by norm_num))
    · exact good_mem_expList g2 (by omega) (by omega) (hno 2 (by norm_num))

/-! ## (3) runs give gap-1 neighbour pairs; classification -/

theorem nb_mem {L : List ℕ} {a b : ℕ} (h : NbPair L a b) : a ∈ L := by
  obtain ⟨i, h1, -⟩ := h
  exact List.mem_of_getElem? h1

/-- No cell is the left end of one neighbour pair and the right end of another. -/
theorem nb_left_right {L : List ℕ} (hL : L.Nodup) {a b c : ℕ} (h1 : NbPair L a b)
    (h2 : NbPair L c a) : False := by
  obtain ⟨i, e1, -⟩ := h1
  obtain ⟨k, -, e2⟩ := h2
  have hi : 2 * i < L.length := (List.getElem?_eq_some_iff.1 e1).1
  have := (List.getElem?_inj hi hL).1 (e1.trans e2.symm)
  omega

variable {E L : List ℕ} {A hi Atop kh B : ℕ} {SQ : List Quad} {LP : List (ℕ × ℕ)}

/-- Three consecutive integers of `E` below `B`: one of the two inner pairs is a neighbour pair. -/
theorem run_nb (G : GSet E L A hi Atop kh B SQ LP) {x : ℕ} (h0 : x ∈ E) (h1 : x + 1 ∈ E)
    (h2 : x + 2 ∈ E) (hB : x + 2 ≤ B) : ∃ y, x ≤ y ∧ y ≤ x + 1 ∧ NbPair L y (y + 1) := by
  have m0 : x ∈ L := (G.hL x).2 ⟨h0, by omega⟩
  have m1 : x + 1 ∈ L := (G.hL _).2 ⟨h1, by omega⟩
  have m2 : x + 2 ∈ L := (G.hL _).2 ⟨h2, by omega⟩
  obtain ⟨j, hj, e0⟩ := List.getElem_of_mem m0
  have hpw := List.pairwise_iff_getElem.1 G.hsort
  -- the next two entries are x + 1, x + 2
  have nxt : ∀ (k : ℕ) (hk : k < L.length) (y : ℕ), L[k] = y → y + 1 ∈ L →
      ∃ hk' : k + 1 < L.length, L[k + 1] = y + 1 := by
    intro k hk y ey hy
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
  obtain ⟨hj1, e1⟩ := nxt j hj x e0 m1
  obtain ⟨hj2, e2⟩ := nxt (j + 1) hj1 (x + 1) e1 (by simpa using m2)
  rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨x, le_rfl, by omega, i, ?_, ?_⟩
    · rw [List.getElem?_eq_some_iff]; exact ⟨by omega, by simp only [← e0]; congr 1; omega⟩
    · rw [List.getElem?_eq_some_iff]; exact ⟨by omega, by simp only [← e1]; congr 1; omega⟩
  · refine ⟨x + 1, by omega, le_rfl, i + 1, ?_, ?_⟩
    · rw [List.getElem?_eq_some_iff]; exact ⟨by omega, by simp only [← e1]; congr 1; omega⟩
    · rw [List.getElem?_eq_some_iff]; exact ⟨by omega, by simp only [← e2]; congr 1; omega⟩

/-- A gap-1 neighbour pair is a pair of a gap-1 square, or the gap-1 leftover. -/
theorem nb_classify (G : GSet E L A hi Atop kh B SQ LP) {y : ℕ} (hy : NbPair L y (y + 1)) :
    (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y)) ∨ (y, 1) ∈ LP := by
  have hnd : L.Nodup := G.hsort.imp (fun h => Nat.ne_of_lt h)
  have hc := (G.nb_consec hy).1
  have hmem := G.hGP.1.subset (nb_mem hy)
  rcases List.mem_append.1 hmem with hm | hm
  · obtain ⟨s, hs, hys⟩ := List.mem_flatMap.1 hm
    obtain ⟨a, g, q, rfl, h0, hq, n1, n2⟩ := G.hGP.2.1 s hs
    have c1 := (G.nb_consec n1).1
    have c2 := (G.nb_consec n2).1
    simp only [sqList, List.mem_cons, List.not_mem_nil, or_false] at hys
    rcases hys with e | e | e | e
    · have := (consec_unique hc c1 (c := y) le_rfl (by omega) (by omega) (by omega)).2
      exact Or.inl ⟨_, hs, by simp only [qgap]; omega, Or.inl (by simp only; omega)⟩
    · rw [← e] at n1; exact (nb_left_right hnd hy n1).elim
    · have := (consec_unique hc c2 (c := y) le_rfl (by omega) (by omega) (by omega)).2
      exact Or.inl ⟨_, hs, by simp only [qgap]; omega, Or.inr (by simp only; omega)⟩
    · rw [← e] at n2; exact (nb_left_right hnd hy n2).elim
  · obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.1 hm
    obtain ⟨h0, np⟩ := G.hGP.2.2.1 p hp
    have cp := (G.nb_consec np).1
    simp only [pcells, List.mem_cons, List.not_mem_nil, or_false] at hyp
    rcases hyp with e | e
    · have := (consec_unique hc cp (c := y) le_rfl (by omega) (by omega) (by omega)).2
      right
      have hp' : p = (y, 1) := Prod.ext e.symm (by omega)
      exact hp' ▸ hp
    · rw [← e] at np; exact (nb_left_right hnd hy np).elim

/-- **(Erun) in gap-pairing form**: if `E` has a 3-run in every 127-window of `(A/2, A]`, then
every `(X − 127, X]` with `⌊(A+1)/2⌋ + 254 ≤ X ≤ A` holds a start of a gap-1 square's pair. -/
theorem density_of_runs (G : GSet E L A hi Atop kh B SQ LP) (hAB : A ≤ B)
    (hR : ∀ z, A < 2 * z → z + 126 ≤ A →
      ∃ x, z ≤ x ∧ x + 2 ≤ z + 126 ∧ x ∈ E ∧ x + 1 ∈ E ∧ x + 2 ∈ E) :
    ∀ X, (A + 1) / 2 + 254 ≤ X → X ≤ A →
      ∃ y, (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y)) ∧ y ≤ X ∧ X < y + 127 := by
  intro X hX1 hX2
  obtain ⟨x, hx1, hx2, e0, e1, e2⟩ := hR (X - 126) (by omega) (by omega)
  obtain ⟨y, hy1, hy2, ny⟩ := run_nb G e0 e1 e2 (by omega)
  obtain ⟨x', hx1', hx2', e0', e1', e2'⟩ := hR (X - 253) (by omega) (by omega)
  obtain ⟨y', hy1', hy2', ny'⟩ := run_nb G e0' e1' e2' (by omega)
  refine ⟨y, ?_, by omega, by omega⟩
  rcases nb_classify G ny with h | hl
  · exact h
  · exfalso
    rcases nb_classify G ny' with ⟨s, hs, hg, hsy⟩ | hl'
    · have := G.hGP.2.2.2.2.2 _ hl s hs (by simpa using hg)
      obtain ⟨a, g, q, rfl, h0, hq, -⟩ := G.hGP.2.1 s hs
      simp only at this hsy
      omega
    · have hnd := G.hGP.2.2.2.1
      have := (List.inj_on_of_nodup_map hnd) hl hl' rfl
      simp only [Prod.mk.injEq] at this
      omega

/-- **(Erun) for the layout's `E = expList A N j Del Add`.** Conclusion = the density hypothesis
`hD` of `PL.pool_ladder_A9` / `PL.pool_ladder_A` for the pool of gap-1 square pair starts. -/
theorem erun {N j : ℕ} {Del Add : List ℕ}
    (G : GSet (expList A N j Del Add) L A hi Atop kh B SQ LP) (hAB : A ≤ B)
    (hDel : ∀ a ∈ Del, ∀ b ∈ Del, a < b → a + 128 ≤ b) :
    ∀ X, (A + 1) / 2 + 254 ≤ X → X ≤ A →
      ∃ y, (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y)) ∧ y ≤ X ∧ X < y + 127 :=
  density_of_runs G hAB (fun _ hz hzA => run_in_window hDel hz hzA)

/-! ## (2) `Del` is sparse -/

theorem tau_t4 : V4.val tauA.t4 = 6 ∧ V4.val tauB.t4 = 10 := by decide +kernel

/-- The deleted cells of the swap gadget are `≥ 128` apart once `A ≥ 1280`. -/
theorem del_sparse {r A : ℕ} {Del Add : List ℕ} {Atop : ℕ} (h : SWBlock r A Del Add Atop)
    (hA : 1280 ≤ A) : ∀ a ∈ Del, ∀ b ∈ Del, a < b → a + 128 ≤ b := by
  obtain ⟨-, h⟩ := h
  rcases h with ⟨rfl, -⟩ | ⟨τ', -, -, -, -, -, -, -, -, hk, -, -, hD⟩
  · simp
  · obtain ⟨t6, t10⟩ := tau_t4
    rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [t6] at hk
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
    · rw [t10] at hk
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

/-- **(Erun) from the layout's swap structure** (`A ≥ 1280`). -/
theorem erun_sw {N j r : ℕ} {Del Add : List ℕ}
    (G : GSet (expList A N j Del Add) L A hi Atop kh B SQ LP) (hAB : A ≤ B)
    (hsw : SWBlock r A Del Add Atop) (hA : 1280 ≤ A) :
    ∀ X, (A + 1) / 2 + 254 ≤ X → X ≤ A →
      ∃ y, (∃ s ∈ SQ, qgap s = 1 ∧ (s.1 = y ∨ s.2.2.1 = y)) ∧ y ≤ X ∧ X < y + 127 :=
  erun G hAB (del_sparse hsw hA)

end ER
end PowerProducts

#print axioms PowerProducts.ER.erun
#print axioms PowerProducts.ER.erun_sw
