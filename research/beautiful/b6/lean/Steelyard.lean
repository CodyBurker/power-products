import Mathlib

/-!
# The steelyard lemma (Agent B6)

`f` tiles whose torques are in arithmetic progression `A − g·i` (`i < f`), `p` of them on the plus
side.  The plus set `P` can be chosen with any index sum `T` between the least one `p(p−1)/2` and
the greatest one `p(p−1)/2 + p(f−p)` (`exists_plus_set`), and then the signed total is

    (2p − f)·A − g·(2T − f(f−1)/2)                                     (`steelyard_total`).

So the signed total takes every value in steps of `2g` over a range of width `2g·p(f−p)`.
For the fold triples in the order `(s, −b, v)`: `g = 6`.
-/

namespace PowerProducts.B6

open Finset

/-- every index sum between the least and the greatest is attained by a `p`-subset of
`range (p + r)` -/
theorem exists_plus_set : ∀ (n p r T : ℕ), p + r = n → p * (p - 1) ≤ 2 * T →
    2 * T ≤ p * (p - 1) + 2 * p * r →
    ∃ P : Finset ℕ, P ⊆ range (p + r) ∧ P.card = p ∧ ∑ i ∈ P, i = T := by
  intro n
  induction n with
  | zero =>
    intro p r T h h1 h2
    have hp : p = 0 := by omega
    have hr : r = 0 := by omega
    subst hp; subst hr
    exact ⟨∅, by simp, by simp, by simp at h2 ⊢; omega⟩
  | succ n ih =>
    intro p r T h h1 h2
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      exact ⟨∅, by simp, by simp, by simp at h2 ⊢; omega⟩
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      refine ⟨range p, by simp, by simp, ?_⟩
      have := Finset.sum_range_id_mul_two p
      simp at h2
      omega
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 h2
    by_cases hc : 2 * T ≤ (p' + 1) * p' + 2 * (p' + 1) * r'
    · obtain ⟨P, hP, hcard, hsum⟩ := ih (p' + 1) r' T (by omega) (by simpa using h1) (by simpa using hc)
      exact ⟨P, hP.trans (range_mono (by omega)), hcard, hsum⟩
    · have hev : Even ((p' + 1) * p') := by
        rw [Nat.mul_comm]; exact Nat.even_mul_succ_self p'
      obtain ⟨k, hk⟩ := hev
      have e1 : (p' + 1) * p' = p' * p' + p' := by ring
      have e2 : 2 * (p' + 1) * r' = 2 * (p' * r') + 2 * r' := by ring
      have e3 : 2 * (p' + 1) * (r' + 1) = 2 * (p' * r') + 2 * p' + 2 * r' + 2 := by ring
      have e4 : p' * (p' - 1) + p' = p' * p' := by
        rcases Nat.eq_zero_or_pos p' with h0 | h0
        · subst h0; simp
        · obtain ⟨q, rfl⟩ : ∃ q, p' = q + 1 := ⟨p' - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
      have e5 : 2 * p' * (r' + 1) = 2 * (p' * r') + 2 * p' := by ring
      have hT : p' + (r' + 1) ≤ T := by
        have : 0 ≤ p' * r' := Nat.zero_le _
        have hpp : p' ≤ p' * p' := Nat.le_mul_self p'
        omega
      obtain ⟨P, hP, hcard, hsum⟩ := ih p' (r' + 1) (T - (p' + (r' + 1))) (by omega)
        (by
          have : 0 ≤ p' * r' := Nat.zero_le _
          omega)
        (by omega)
      have hnot : p' + (r' + 1) ∉ P := fun hm => by
        have := mem_range.1 (hP hm); omega
      refine ⟨insert (p' + (r' + 1)) P, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_range.2 (by omega)
        · exact mem_range.2 (by have := mem_range.1 (hP hx); omega)
      · rw [card_insert_of_notMem hnot, hcard]
      · rw [sum_insert hnot, hsum]; omega

/-- the signed total of an arithmetic progression of torques with plus set `P` -/
theorem steelyard_total (f : ℕ) (A g : ℤ) (P : Finset ℕ) (hP : P ⊆ range f) :
    (∑ i ∈ P, (A - g * i)) - ∑ i ∈ range f \ P, (A - g * i) =
      (2 * (P.card : ℤ) - f) * A - g * (2 * ∑ i ∈ P, (i : ℤ)) + g * ∑ i ∈ range f, (i : ℤ) := by
  have h1 : ∑ i ∈ range f \ P, (A - g * i) = ∑ i ∈ range f, (A - g * i) - ∑ i ∈ P, (A - g * i) := by
    rw [← sum_sdiff hP]; ring
  rw [h1]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  ring

/-- **steelyard lemma**: with `p` plus signs among `f = p + r` torques `A − g·i`, every index sum
`T` in the range gives sides with signed total `(p − r)·A − g·(2T − Σ_{i<f} i)` -/
theorem steelyard (p r T : ℕ) (A g : ℤ) (h1 : p * (p - 1) ≤ 2 * T)
    (h2 : 2 * T ≤ p * (p - 1) + 2 * p * r) :
    ∃ P : Finset ℕ, P ⊆ range (p + r) ∧ P.card = p ∧
      (∑ i ∈ P, (A - g * i)) - ∑ i ∈ range (p + r) \ P, (A - g * i) =
        ((p : ℤ) - r) * A - g * (2 * T) + g * ∑ i ∈ range (p + r), (i : ℤ) := by
  obtain ⟨P, hP, hcard, hsum⟩ := exists_plus_set (p + r) p r T rfl h1 h2
  refine ⟨P, hP, hcard, ?_⟩
  rw [steelyard_total (p + r) A g P hP, hcard]
  have : (∑ i ∈ P, (i : ℤ)) = T := by rw [← hsum, Nat.cast_sum]
  rw [this]; push_cast; ring

end PowerProducts.B6

#print axioms PowerProducts.B6.exists_plus_set
#print axioms PowerProducts.B6.steelyard_total
#print axioms PowerProducts.B6.steelyard
