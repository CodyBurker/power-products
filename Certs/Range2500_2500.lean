import Mathlib.Tactic.IntervalCases
import Certs.N02500

/-! The range `[2500, 2500]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2500_2500 :
    ∀ n, 2500 ≤ n → n ≤ 2500 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2500

end PowerProducts
