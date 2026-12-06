import Mathlib.Tactic.IntervalCases
import Certs.N03025
import Certs.N03026
import Certs.N03027
import Certs.N03028
import Certs.N03029
import Certs.N03030
import Certs.N03031
import Certs.N03032
import Certs.N03033
import Certs.N03034
import Certs.N03035
import Certs.N03036
import Certs.N03037
import Certs.N03038
import Certs.N03039
import Certs.N03040
import Certs.N03041
import Certs.N03042
import Certs.N03043
import Certs.N03044
import Certs.N03045
import Certs.N03046
import Certs.N03047
import Certs.N03048
import Certs.N03049

/-! The range `[3025, 3049]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3025_3049 :
    ∀ n, 3025 ≤ n → n ≤ 3049 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3025
  · exact certified_n_3026
  · exact certified_n_3027
  · exact certified_n_3028
  · exact certified_n_3029
  · exact certified_n_3030
  · exact certified_n_3031
  · exact certified_n_3032
  · exact certified_n_3033
  · exact certified_n_3034
  · exact certified_n_3035
  · exact certified_n_3036
  · exact certified_n_3037
  · exact certified_n_3038
  · exact certified_n_3039
  · exact certified_n_3040
  · exact certified_n_3041
  · exact certified_n_3042
  · exact certified_n_3043
  · exact certified_n_3044
  · exact certified_n_3045
  · exact certified_n_3046
  · exact certified_n_3047
  · exact certified_n_3048
  · exact certified_n_3049

end PowerProducts
