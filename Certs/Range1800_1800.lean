import Mathlib.Tactic.IntervalCases
import Certs.N01800

/-! The range `[1800, 1800]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1800_1800 :
    ∀ n, 1800 ≤ n → n ≤ 1800 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1800

end PowerProducts
