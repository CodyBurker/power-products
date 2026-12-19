import Mathlib.Tactic.IntervalCases
import Certs.N05100
import Certs.N05101
import Certs.N05102
import Certs.N05103
import Certs.N05104
import Certs.N05105
import Certs.N05106
import Certs.N05107
import Certs.N05108
import Certs.N05109
import Certs.N05110
import Certs.N05111
import Certs.N05112
import Certs.N05113
import Certs.N05114
import Certs.N05115
import Certs.N05116
import Certs.N05117
import Certs.N05118
import Certs.N05119
import Certs.N05120
import Certs.N05121
import Certs.N05122
import Certs.N05123
import Certs.N05124

/-! The range `[5100, 5124]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5100_5124 :
    ∀ n, 5100 ≤ n → n ≤ 5124 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5100
  · exact certified_n_5101
  · exact certified_n_5102
  · exact certified_n_5103
  · exact certified_n_5104
  · exact certified_n_5105
  · exact certified_n_5106
  · exact certified_n_5107
  · exact certified_n_5108
  · exact certified_n_5109
  · exact certified_n_5110
  · exact certified_n_5111
  · exact certified_n_5112
  · exact certified_n_5113
  · exact certified_n_5114
  · exact certified_n_5115
  · exact certified_n_5116
  · exact certified_n_5117
  · exact certified_n_5118
  · exact certified_n_5119
  · exact certified_n_5120
  · exact certified_n_5121
  · exact certified_n_5122
  · exact certified_n_5123
  · exact certified_n_5124

end PowerProducts
