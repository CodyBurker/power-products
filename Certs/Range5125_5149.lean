import Mathlib.Tactic.IntervalCases
import Certs.N05125
import Certs.N05126
import Certs.N05127
import Certs.N05128
import Certs.N05129
import Certs.N05130
import Certs.N05131
import Certs.N05132
import Certs.N05133
import Certs.N05134
import Certs.N05135
import Certs.N05136
import Certs.N05137
import Certs.N05138
import Certs.N05139
import Certs.N05140
import Certs.N05141
import Certs.N05142
import Certs.N05143
import Certs.N05144
import Certs.N05145
import Certs.N05146
import Certs.N05147
import Certs.N05148
import Certs.N05149

/-! The range `[5125, 5149]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5125_5149 :
    ∀ n, 5125 ≤ n → n ≤ 5149 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5125
  · exact certified_n_5126
  · exact certified_n_5127
  · exact certified_n_5128
  · exact certified_n_5129
  · exact certified_n_5130
  · exact certified_n_5131
  · exact certified_n_5132
  · exact certified_n_5133
  · exact certified_n_5134
  · exact certified_n_5135
  · exact certified_n_5136
  · exact certified_n_5137
  · exact certified_n_5138
  · exact certified_n_5139
  · exact certified_n_5140
  · exact certified_n_5141
  · exact certified_n_5142
  · exact certified_n_5143
  · exact certified_n_5144
  · exact certified_n_5145
  · exact certified_n_5146
  · exact certified_n_5147
  · exact certified_n_5148
  · exact certified_n_5149

end PowerProducts
