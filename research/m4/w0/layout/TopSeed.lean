import PowerProducts.M3Interfaces

/-!
# Etop: nest seed and upper pair starts for `PL.pool_ladder_A9` from the E facts

Research file (branch `w0/layout`). For the hypotheses `hseed`, `hcp`, `hUl`, `hUd`, `hUr`, `hUs`
of `pool_ladder_A9` (`research/m4/w0/absorber/lean/PoolLadder.lean`, branch `w0/absorber`):

* seed `p0 = A + 101`: the 44 cells `[A + 101, A + 144]` (22 gap-1 pairs `(p0 + 2i, p0 + 2i + 1)`),
  all above `Atop ≤ A + 100`, hence all in `E`;
* uppers `u_i = A + 42 − 2i` if that pair lies above `Atop`, else `A + 40 − 2i` (one pair lower),
  `i < 5 + m`, `m ≤ 15`: strictly decreasing by `≥ 2`, inside `[A + 2, A + 42]`, both cells in `E`
  (the only hole above `A` is `Atop`), and `u + 1 < p0` (disjoint from the seed).

Only `A + 144 ≤ hi` is needed (any room `R ≥ 144`); room 412 is far more than enough.
Cells used: `(A + 1, A + 43]` (uppers, at most 40 of them) and `[A + 101, A + 144]` (seed).
-/

namespace PowerProducts
namespace W1L

/-- The upper pair starts. -/
def upStart (A Atop i : ℕ) : ℕ := if Atop < A + 42 - 2 * i then A + 42 - 2 * i else A + 40 - 2 * i

/-- **Etop.** Seed and upper lists from "every `x ∈ (A, hi]`, `x ≠ Atop`, is in `E`". -/
theorem top_seed (A hi Atop m : ℕ) (E : List ℕ) (hm : m ≤ 15) (hroom : A + 144 ≤ hi)
    (hAt : Atop ≤ A + 100) (hE : ∀ x, A < x → x ≤ hi → x ≠ Atop → x ∈ E) :
    ∃ (p0 : ℕ) (U : List ℕ),
      A < p0 ∧ p0 + 43 ≤ hi ∧ (∀ i < 22, p0 + 2 * i ∈ E ∧ p0 + 2 * i + 1 ∈ E) ∧
      U.length = 5 + m ∧ U.Pairwise (fun a b => b + 2 ≤ a) ∧ U.Pairwise (· > ·) ∧
      (∀ u ∈ U, A + 2 ≤ u ∧ u ≤ A + 42 ∧ u ∈ E ∧ u + 1 ∈ E ∧ u + 1 < p0) ∧
      (∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2 * i) := by
  refine ⟨A + 101, (List.range (5 + m)).map (upStart A Atop), by omega, by omega, ?_, by simp,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨hE _ (by omega) (by omega) (by omega), hE _ (by omega) (by omega) (by omega)⟩
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    unfold upStart
    split_ifs <;> omega
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    unfold upStart
    split_ifs <;> omega
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_range] at hi
    unfold upStart
    split_ifs with h
    · exact ⟨by omega, by omega, hE _ (by omega) (by omega) (by omega),
        hE _ (by omega) (by omega) (by omega), by omega⟩
    · exact ⟨by omega, by omega, hE _ (by omega) (by omega) (by omega),
        hE _ (by omega) (by omega) (by omega), by omega⟩
  · intro u hu i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hu
    unfold upStart
    split_ifs <;> omega

/-- **Etop from `EFacts`.** -/
theorem top_seed_of_EFacts {A hi Atop kh m : ℕ} {Del E : List ℕ}
    (hEF : M3I.EFacts A hi Del E Atop kh) (hm : m ≤ 15) (hroom : A + 144 ≤ hi) :
    ∃ (p0 : ℕ) (U : List ℕ),
      A < p0 ∧ p0 + 43 ≤ hi ∧ (∀ i < 22, p0 + 2 * i ∈ E ∧ p0 + 2 * i + 1 ∈ E) ∧
      U.length = 5 + m ∧ U.Pairwise (fun a b => b + 2 ≤ a) ∧ U.Pairwise (· > ·) ∧
      (∀ u ∈ U, A + 2 ≤ u ∧ u ≤ A + 42 ∧ u ∈ E ∧ u + 1 ∈ E ∧ u + 1 < p0) ∧
      (∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2 * i) :=
  top_seed A hi Atop m E hm hroom hEF.2.2.1 hEF.2.2.2.2.2.1

end W1L
end PowerProducts

#print axioms PowerProducts.W1L.top_seed_of_EFacts
