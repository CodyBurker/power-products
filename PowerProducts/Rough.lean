import Mathlib

/-!
# Counting 7-rough numbers (WP2 of `research/plan_full_lean.md`)

A number is *7-rough* if it is coprime to 210 = 2·3·5·7. `roughCount x` = Φ(x) = #{1 ≤ k ≤ x :
k 7-rough}. Main results:

* `roughCount_add_210` : Φ(x + 210) = Φ(x) + 48 (period 210, 48 = φ(210)).
* `roughCount_bound`   : −53 ≤ 35·Φ(x) − 8x ≤ 53 and 8(x + 1) − 35·Φ(x) ≤ 53, i.e.
  |Φ(t) − 8t/35| ≤ 53/35 for every real t ≥ 0 (Φ(t) = Φ(⌊t⌋)); the constant `E_PHI` of
  `research/scratch/capacity_check.py`.
-/

namespace PowerProducts

/-- Φ(x): the number of 7-rough k with 1 ≤ k ≤ x. -/
def roughCount : ℕ → ℕ
  | 0 => 0
  | x + 1 => roughCount x + if Nat.Coprime (x + 1) 210 then 1 else 0

theorem roughCount_succ (x : ℕ) :
    roughCount (x + 1) = roughCount x + if Nat.Coprime (x + 1) 210 then 1 else 0 := rfl

/-- Φ(x) as a cardinality. -/
theorem roughCount_eq_card (x : ℕ) :
    roughCount x = ((Finset.Icc 1 x).filter (fun k => Nat.Coprime k 210)).card := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [roughCount_succ, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

/-- Coprimality to 210 depends only on the residue mod 210. -/
theorem coprime_210_add (k : ℕ) : Nat.Coprime (k + 210) 210 ↔ Nat.Coprime k 210 := by
  simp [Nat.coprime_add_self_left]

/-- The count over a window of length 210 starting anywhere is 48. -/
theorem roughCount_add_210 (x : ℕ) : roughCount (x + 210) = roughCount x + 48 := by
  induction x with
  | zero => decide +kernel
  | succ x ih =>
    have h1 := roughCount_succ (x + 210)
    have h2 := roughCount_succ x
    have hc : Nat.Coprime (x + 1 + 210) 210 ↔ Nat.Coprime (x + 1) 210 := coprime_210_add (x + 1)
    rw [show x + 1 + 210 = x + 210 + 1 by omega] at hc ⊢
    rw [h1, h2, ih]
    by_cases h : Nat.Coprime (x + 1) 210
    · rw [if_pos (hc.2 h), if_pos h]
    · have h' : ¬ Nat.Coprime (x + 210 + 1) 210 := fun h' => h (hc.1 h')
      rw [if_neg h', if_neg h]

theorem roughCount_mul_add (q r : ℕ) : roughCount (210 * q + r) = 48 * q + roughCount r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 210 * (q + 1) + r = 210 * q + r + 210 by ring, roughCount_add_210, ih]; ring

/-- The 210 residues, checked by the kernel. -/
theorem roughCount_bound_small :
    ∀ r < 210, (8 * r ≤ 35 * roughCount r + 53) ∧ (35 * roughCount r ≤ 8 * r + 53) ∧
      (8 * (r + 1) ≤ 35 * roughCount r + 53) := by
  decide +kernel

/-- **|Φ(t) − 8t/35| ≤ 53/35** in integer form, for every x (and t ∈ [x, x+1)). -/
theorem roughCount_bound (x : ℕ) :
    (8 * x ≤ 35 * roughCount x + 53) ∧ (35 * roughCount x ≤ 8 * x + 53) ∧
      (8 * (x + 1) ≤ 35 * roughCount x + 53) := by
  obtain ⟨h1, h2, h3⟩ := roughCount_bound_small (x % 210) (Nat.mod_lt _ (by norm_num))
  have hx : x = 210 * (x / 210) + x % 210 := (Nat.div_add_mod x 210).symm
  rw [hx, roughCount_mul_add]
  refine ⟨by omega, by omega, by omega⟩

/-- The bound is attained (so 53/35 is exact). -/
theorem roughCount_bound_sharp : ∃ r < 210, 8 * (r + 1) = 35 * roughCount r + 53 ∨
    8 * r = 35 * roughCount r + 53 ∨ 35 * roughCount r = 8 * r + 53 := by
  decide +kernel

end PowerProducts
