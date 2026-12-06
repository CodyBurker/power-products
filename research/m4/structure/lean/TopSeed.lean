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

/-! ## Version 2 (lead's request): seed with neighbours in `E`, uppers avoiding `Atop` and `x`

Upper slots `u = A + 2 + 2k`, `k < 21`. Slot `k` is bad if `Atop ∈ [u − 1, u + 2]` (2 slots) or
`{u, u+1} ∩ {x, x+1} ≠ ∅` (≤ 2 slots): ≥ 17 good slots (finite check on the offsets). -/

/-- Slot `k` is good for `a = Atop − A`, `e = x − A` (`e = 0` if `x ≤ A`). -/
def goodB (a e k : ℕ) : Bool :=
  !(decide (1 + 2 * k ≤ a) && decide (a ≤ 4 + 2 * k)) &&
    !(decide (1 + 2 * k ≤ e) && decide (e ≤ 3 + 2 * k))

theorem goodB_count : ∀ a < 61, ∀ e < 61, 17 ≤ ((List.range 21).filter (goodB a e)).length := by
  decide +kernel

/-- **Etop v2.** Seed `p0 ∈ [A + 102, A + 147]` (44 cells, each with both neighbours in `E`,
disjoint from the pair `(x, x+1)`), and `5 + m ≤ 17` uppers in `[A + 2, A + 42]` with
`Atop ∉ [u − 1, u + 2]` and `{u, u+1} ∩ {x, x+1} = ∅`. -/
theorem top_seed2 (A hi Atop m x : ℕ) (E : List ℕ) (hm : 5 + m ≤ 17) (hroom : A + 191 ≤ hi)
    (hAt1 : A ≤ Atop) (hAt : Atop ≤ A + 100) (hE : ∀ y, A < y → y ≤ hi → y ≠ Atop → y ∈ E) :
    ∃ (p0 : ℕ) (U : List ℕ),
      A + 102 ≤ p0 ∧ p0 + 44 ≤ hi ∧ (∀ i < 22, p0 + 2 * i ∈ E ∧ p0 + 2 * i + 1 ∈ E) ∧
      (∀ c, p0 ≤ c → c ≤ p0 + 43 → c - 1 ∈ E ∧ c ∈ E ∧ c + 1 ∈ E) ∧
      (x + 1 < p0 ∨ p0 + 43 < x) ∧
      U.length = 5 + m ∧ U.Pairwise (fun a b => b + 2 ≤ a) ∧ U.Pairwise (· > ·) ∧
      (∀ u ∈ U, A + 2 ≤ u ∧ u ≤ A + 42 ∧ u ∈ E ∧ u + 1 ∈ E ∧ u + 1 < p0 ∧
        u - 1 ≠ Atop ∧ u + 2 ≠ Atop ∧ u ≠ Atop ∧ u + 1 ≠ Atop ∧ (x + 1 < u ∨ u + 1 < x)) ∧
      (∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2 * i) := by
  -- the seed
  obtain ⟨p0, hp1, hp2, hpx⟩ : ∃ p0, A + 102 ≤ p0 ∧ p0 ≤ A + 147 ∧ (x + 1 < p0 ∨ p0 + 43 < x) := by
    by_cases h : x + 1 < A + 102 ∨ A + 145 < x
    · exact ⟨A + 102, le_refl _, by omega, by omega⟩
    · exact ⟨x + 2, by omega, by omega, by omega⟩
  -- the uppers
  obtain ⟨a, ha, haA⟩ : ∃ a, a < 61 ∧ ((Atop - A ≤ 60 ∧ a = Atop - A) ∨ (60 < Atop - A ∧ a = 60)) := by
    by_cases h : Atop - A ≤ 60
    · exact ⟨Atop - A, by omega, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨60, by omega, Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨e, he, heX⟩ : ∃ e, e < 61 ∧ ((x ≤ A ∧ e = 0) ∨ (A < x ∧ x - A ≤ 60 ∧ e = x - A) ∨
      (A + 60 < x ∧ e = 60)) := by
    by_cases h1 : x ≤ A
    · exact ⟨0, by omega, Or.inl ⟨h1, rfl⟩⟩
    · by_cases h2 : x - A ≤ 60
      · exact ⟨x - A, by omega, Or.inr (Or.inl ⟨by omega, h2, rfl⟩)⟩
      · exact ⟨60, by omega, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
  set K := ((List.range 21).filter (goodB a e)).reverse.take (5 + m) with hK
  have hcnt := goodB_count a ha e he
  have hKlen : K.length = 5 + m := by
    rw [hK, List.length_take, List.length_reverse]; omega
  have hKmem : ∀ k ∈ K, k < 21 ∧ goodB a e k = true := by
    intro k hk
    have := List.mem_reverse.1 (List.mem_of_mem_take hk)
    rw [List.mem_filter, List.mem_range] at this
    exact this
  have hKpw : K.Pairwise (· > ·) := by
    have h1 : ((List.range 21).filter (goodB a e)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    have h2 : ((List.range 21).filter (goodB a e)).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]; exact h1
    exact h2.sublist (List.take_sublist _ _)
  have hgood : ∀ k ∈ K, k < 21 ∧ ¬ (A + 2 + 2 * k ≤ Atop + 1 ∧ Atop ≤ A + 2 + 2 * k + 2) ∧
      (x + 1 < A + 2 + 2 * k ∨ A + 2 + 2 * k + 1 < x) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := hKmem k hk
    have hk2' : (a < 1 + 2 * k ∨ 4 + 2 * k < a) ∧ (e < 1 + 2 * k ∨ 3 + 2 * k < e) := by
      simpa [goodB] using hk2
    obtain ⟨hk3, hk4⟩ := hk2'
    refine ⟨hk1, ?_, ?_⟩
    · rcases haA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases heX with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> omega
  refine ⟨p0, K.map (fun k => A + 2 + 2 * k), hp1, by omega, ?_, ?_, hpx, by simp [hKlen], ?_, ?_,
    ?_, ?_⟩
  · intro i hi
    exact ⟨hE _ (by omega) (by omega) (by omega), hE _ (by omega) (by omega) (by omega)⟩
  · intro c h1 h2
    exact ⟨hE _ (by omega) (by omega) (by omega), hE _ (by omega) (by omega) (by omega),
      hE _ (by omega) (by omega) (by omega)⟩
  · rw [List.pairwise_map]
    exact hKpw.imp (fun h => by omega)
  · rw [List.pairwise_map]
    exact hKpw.imp (fun h => by omega)
  · intro u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    obtain ⟨hk1, hk2, hk3⟩ := hgood k hk
    exact ⟨by omega, by omega, hE _ (by omega) (by omega) (by omega),
      hE _ (by omega) (by omega) (by omega), by omega, by omega, by omega, by omega, by omega, hk3⟩
  · intro u hu i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
    have := (hgood k hk).1
    omega

/-- **Etop v2 from `EFacts`.** -/
theorem top_seed2_of_EFacts {A hi Atop kh m : ℕ} {Del E : List ℕ} (x : ℕ)
    (hEF : M3I.EFacts A hi Del E Atop kh) (hm : 5 + m ≤ 17) (hroom : A + 191 ≤ hi) :
    ∃ (p0 : ℕ) (U : List ℕ),
      A + 102 ≤ p0 ∧ p0 + 44 ≤ hi ∧ (∀ i < 22, p0 + 2 * i ∈ E ∧ p0 + 2 * i + 1 ∈ E) ∧
      (∀ c, p0 ≤ c → c ≤ p0 + 43 → c - 1 ∈ E ∧ c ∈ E ∧ c + 1 ∈ E) ∧
      (x + 1 < p0 ∨ p0 + 43 < x) ∧
      U.length = 5 + m ∧ U.Pairwise (fun a b => b + 2 ≤ a) ∧ U.Pairwise (· > ·) ∧
      (∀ u ∈ U, A + 2 ≤ u ∧ u ≤ A + 42 ∧ u ∈ E ∧ u + 1 ∈ E ∧ u + 1 < p0 ∧
        u - 1 ≠ Atop ∧ u + 2 ≠ Atop ∧ u ≠ Atop ∧ u + 1 ≠ Atop ∧ (x + 1 < u ∨ u + 1 < x)) ∧
      (∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2 * i) :=
  top_seed2 A hi Atop m x E hm hroom hEF.2.1 hEF.2.2.1 hEF.2.2.2.2.2.1

end W1L
end PowerProducts

#print axioms PowerProducts.W1L.top_seed_of_EFacts
#print axioms PowerProducts.W1L.top_seed2_of_EFacts
