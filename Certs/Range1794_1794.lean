import Mathlib.Tactic.IntervalCases
import Certs.N01794

/-! The range `[1794, 1794]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1794_1794 :
    ∀ n, 1794 ≤ n → n ≤ 1794 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1794

end PowerProducts
