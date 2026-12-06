import Mathlib.Tactic.IntervalCases
import Certs.N01792

/-! The range `[1792, 1792]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1792_1792 :
    ∀ n, 1792 ≤ n → n ≤ 1792 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1792

end PowerProducts
