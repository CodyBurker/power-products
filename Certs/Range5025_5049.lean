import Mathlib.Tactic.IntervalCases
import Certs.N05025
import Certs.N05026
import Certs.N05027
import Certs.N05028
import Certs.N05029
import Certs.N05030
import Certs.N05031
import Certs.N05032
import Certs.N05033
import Certs.N05034
import Certs.N05035
import Certs.N05036
import Certs.N05037
import Certs.N05038
import Certs.N05039
import Certs.N05040
import Certs.N05041
import Certs.N05042
import Certs.N05043
import Certs.N05044
import Certs.N05045
import Certs.N05046
import Certs.N05047
import Certs.N05048
import Certs.N05049

/-! The range `[5025, 5049]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5025_5049 :
    ∀ n, 5025 ≤ n → n ≤ 5049 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5025
  · exact certified_n_5026
  · exact certified_n_5027
  · exact certified_n_5028
  · exact certified_n_5029
  · exact certified_n_5030
  · exact certified_n_5031
  · exact certified_n_5032
  · exact certified_n_5033
  · exact certified_n_5034
  · exact certified_n_5035
  · exact certified_n_5036
  · exact certified_n_5037
  · exact certified_n_5038
  · exact certified_n_5039
  · exact certified_n_5040
  · exact certified_n_5041
  · exact certified_n_5042
  · exact certified_n_5043
  · exact certified_n_5044
  · exact certified_n_5045
  · exact certified_n_5046
  · exact certified_n_5047
  · exact certified_n_5048
  · exact certified_n_5049

end PowerProducts
