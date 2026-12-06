import Mathlib.Tactic.IntervalCases
import Certs.N01793

/-! The range `[1793, 1793]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1793_1793 :
    ∀ n, 1793 ≤ n → n ≤ 1793 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1793

end PowerProducts
