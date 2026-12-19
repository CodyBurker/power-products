import BinaryDesign.Spec

/-!
# RunCut (LEAN): every element of a free run lies in a block quad, a loose quad or the raw junk

`designL_runCut n : RunCutSpec n`. Route: (i) one run of step `d ∈ {2, 4}` is covered by its block
quads, its spare domino and its single junk cell (`run_cover`); (ii) `pairUp` turns the cells of
the spare dominoes into loose quads and left-over junk (`pairUp_cover`); (iii) assemble.
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

theorem mem_gExps {x : ℕ} {gs : List SignedGroup} :
    x ∈ gExps gs ↔ ∃ g ∈ gs, x ∈ g.map Prod.fst := by
  simp only [gExps, List.mem_flatMap]

theorem gExps_append (a b : List SignedGroup) : gExps (a ++ b) = gExps a ++ gExps b := by
  simp [gExps, List.flatMap_append]

/-- (i) one run of step 2 or 4: quads, spare domino, single junk cell -/
theorem run_cover (lo hi d : ℕ) (hd : d = 2 ∨ d = 4) (x : ℕ) (h : InRun (lo, hi, d) x) :
    x ∈ gExps (runQuads (lo, hi, d)) ∨ (∃ A ∈ runSpare (lo, hi, d), x = A ∨ x = A + d) ∨
      x ∈ runJunk (lo, hi, d) := by
  unfold InRun at h
  simp only at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [mem_gExps, runQuads, runSpare, runJunk, runRest, runCount, List.mem_map,
    List.mem_range]
  rcases hd with rfl | rfl
  · obtain ⟨i, rfl⟩ : ∃ i, x = lo + 2 * i := ⟨(x - lo) / 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
    subst hk
    have e1 : lo + k - lo = k := by omega
    simp only [e1]
    by_cases hq : i / 4 < (k / 2 + 1) / 4
    · left
      refine ⟨_, ⟨i / 4, hq, rfl⟩, ?_⟩
      simp only [quad, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      omega
    · right
      split_ifs <;> simp <;> omega
  · obtain ⟨i, rfl⟩ : ∃ i, x = lo + 4 * i := ⟨(x - lo) / 4, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
    subst hk
    have e1 : lo + k - lo = k := by omega
    simp only [e1]
    by_cases hq : i / 4 < (k / 4 + 1) / 4
    · left
      refine ⟨_, ⟨i / 4, hq, rfl⟩, ?_⟩
      simp only [quad, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      omega
    · right
      split_ifs <;> simp <;> omega

/-- (ii) the cells of the spare dominoes land in the loose quads or the left-over junk -/
theorem pairUp_cover (d : ℕ) : ∀ l : List ℕ, ∀ A ∈ l, ∀ x, (x = A ∨ x = A + d) →
    x ∈ gExps (pairUp d l).1 ∨ x ∈ (pairUp d l).2
  | A :: B :: l, C, hC, x, hx => by
      simp only [pairUp, gExps, List.flatMap_cons, List.mem_append]
      simp only [List.mem_cons] at hC
      rcases hC with rfl | rfl | hC
      · left; left; simp [loose]; omega
      · left; left; simp [loose]; omega
      · rcases pairUp_cover d l C hC x hx with h | h
        · left; right; exact h
        · right; exact h
  | [A], C, hC, x, hx => by
      simp only [List.mem_singleton] at hC
      subst hC
      right; simp [pairUp]; omega
  | [], C, hC, _, _ => by simp at hC

/-- **RunCut** (LEAN) -/
theorem designL_runCut (n : ℕ) (_hn : 4096 ≤ n) : RunCutSpec n := by
  intro r hr x hx
  obtain ⟨lo, hi, d⟩ := r
  have hd := runs_step n _ hr
  simp only at hd
  rcases run_cover lo hi d hd x hx with h | ⟨A, hA, hxA⟩ | h
  · left
    rw [mem_gExps] at h ⊢
    obtain ⟨g, hg, hxg⟩ := h
    exact ⟨g, List.mem_flatMap.2 ⟨_, hr, hg⟩, hxg⟩
  · have hS : A ∈ spares n d := by
      simp only [spares, List.mem_flatMap, List.mem_filter, beq_iff_eq]
      exact ⟨_, ⟨hr, rfl⟩, hA⟩
    have hP := pairUp_cover d _ A hS x hxA
    rcases hd with rfl | rfl
    · rcases hP with h | h
      · right; left; rw [looses, gExps_append]; exact List.mem_append_left _ h
      · right; right; unfold junkRaw; simp only [List.mem_append]; left; right; exact h
    · rcases hP with h | h
      · right; left; rw [looses, gExps_append]; exact List.mem_append_right _ h
      · right; right; unfold junkRaw; simp only [List.mem_append]; right; exact h
  · right; right
    unfold junkRaw
    simp only [List.mem_append, List.mem_flatMap]
    left; left; right
    exact ⟨_, hr, h⟩

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_runCut
