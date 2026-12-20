import Mathlib.Tactic

/-!
Agent DS (exp/beauty-ds): the foundational identities of candidate SS ("runs add up") and of
proposal B1 (even orders, no parity switch).  A scratch file, not part of the Lake library:
check with `lake env lean research/beautiful/ds/SSIdentities.lean`.
A tile is a list of (signed exponent) written on consecutive cells; its torque is
`∑ position * signed exponent`.
-/
namespace DS

/-- Slide triple, steps 2 + 2 = 4: the `j`-th left end plus the `j`-th right end is the `j`-th sum. -/
theorem slide (x δ j : ℤ) : (x + 2 * j) + (x + 2 * δ + 2 * j) = (2 * x + 2 * δ) + 4 * j := by ring

/-- Run five, steps 2 + 2 + 2 = 2 + 4: three consecutive blocks of `F` odd numbers against one
block of odd numbers and one block of V.  No element of S, no triple. -/
theorem run_five (x F y v k : ℤ) (h : y + v = 3 * x + 6 * F) :
    (x + 2 * k) + (x + 2 * F + 2 * k) + (x + 4 * F + 2 * k) = (y + 2 * k) + (v + 4 * k) := by
  linarith

/-- Free six, 4 = 2 + 2: one V-domino against two O-dominoes. -/
theorem free_six (w x : ℤ) : (w + 4) + x + (x + 4) = w + (x + 2) + (x + 6) := by ring

/-- B1, the parity lemma: the torque of any stack has the parity of the sum of the positions of
its odd exponents.  (Entries are (position, signed exponent).) -/
theorem torque_parity (l : List (ℤ × ℤ)) :
    (l.map fun p => p.1 * p.2).sum % 2
      = ((l.filter fun p => p.2 % 2 = 1).map Prod.fst).sum % 2 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases Int.emod_two_eq_zero_or_one p.2 with h | h
    · have hp : (p.1 * p.2) % 2 = 0 := by rw [Int.mul_emod, h]; simp
      have hf : ¬ (p.2 % 2 = 1) := by omega
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hf, decide_false,
        Bool.false_eq_true, ite_false]
      omega
    · have hp : (p.1 * p.2) % 2 = p.1 % 2 := by rw [Int.mul_emod, h]; simp
      simp only [List.map_cons, List.sum_cons, List.filter_cons, h, decide_true, ite_true]
      omega

/-- B1 instances: with the odd exponents at an even distance, the torque is even. -/
theorem fold_even (s v : ℤ) (hv : v % 2 = 0) : (0 * s + 1 * v - 2 * (s + v)) % 2 = 0 := by omega

theorem slide_torque (x x' : ℤ) : 0 * x - 1 * (x + x') + 2 * x' = x' - x := by ring

theorem run_five_even (a b c y v : ℤ) (ha : a % 2 = 1) (hc : c % 2 = 1) :
    (-(0 * y) + 1 * a + 2 * b + 3 * c - 4 * v) % 2 = 0 := by omega

theorem free_six_torque (w x : ℤ) :
    0 * x - 1 * (x + 2) + 2 * (w + 4) - 3 * w - 4 * (x + 6) + 5 * (x + 4) = 2 - w := by ring

end DS

#print axioms DS.torque_parity
#print axioms DS.run_five
