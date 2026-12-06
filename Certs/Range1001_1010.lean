import Mathlib.Tactic.IntervalCases
import Certs.N01001
import Certs.N01002
import Certs.N01003
import Certs.N01004
import Certs.N01005
import Certs.N01006
import Certs.N01007
import Certs.N01008
import Certs.N01009
import Certs.N01010

/-! The range `[1001, 1010]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1001_1010 :
    ∀ n, 1001 ≤ n → n ≤ 1010 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1001
  · exact certified_n_1002
  · exact certified_n_1003
  · exact certified_n_1004
  · exact certified_n_1005
  · exact certified_n_1006
  · exact certified_n_1007
  · exact certified_n_1008
  · exact certified_n_1009
  · exact certified_n_1010

end PowerProducts
