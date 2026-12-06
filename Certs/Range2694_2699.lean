import Mathlib.Tactic.IntervalCases
import Certs.N02694
import Certs.N02695
import Certs.N02696
import Certs.N02697
import Certs.N02698
import Certs.N02699

/-! The range `[2694, 2699]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2694_2699 :
    ∀ n, 2694 ≤ n → n ≤ 2699 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2694
  · exact certified_n_2695
  · exact certified_n_2696
  · exact certified_n_2697
  · exact certified_n_2698
  · exact certified_n_2699

end PowerProducts
