import Mathlib.Tactic.IntervalCases
import Certs.N03100
import Certs.N03101
import Certs.N03102
import Certs.N03103
import Certs.N03104
import Certs.N03105
import Certs.N03106
import Certs.N03107
import Certs.N03108
import Certs.N03109
import Certs.N03110
import Certs.N03111
import Certs.N03112
import Certs.N03113
import Certs.N03114
import Certs.N03115
import Certs.N03116
import Certs.N03117
import Certs.N03118
import Certs.N03119
import Certs.N03120
import Certs.N03121
import Certs.N03122
import Certs.N03123
import Certs.N03124

/-! The range `[3100, 3124]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3100_3124 :
    ∀ n, 3100 ≤ n → n ≤ 3124 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3100
  · exact certified_n_3101
  · exact certified_n_3102
  · exact certified_n_3103
  · exact certified_n_3104
  · exact certified_n_3105
  · exact certified_n_3106
  · exact certified_n_3107
  · exact certified_n_3108
  · exact certified_n_3109
  · exact certified_n_3110
  · exact certified_n_3111
  · exact certified_n_3112
  · exact certified_n_3113
  · exact certified_n_3114
  · exact certified_n_3115
  · exact certified_n_3116
  · exact certified_n_3117
  · exact certified_n_3118
  · exact certified_n_3119
  · exact certified_n_3120
  · exact certified_n_3121
  · exact certified_n_3122
  · exact certified_n_3123
  · exact certified_n_3124

end PowerProducts
