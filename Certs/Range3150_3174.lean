import Mathlib.Tactic.IntervalCases
import Certs.N03150
import Certs.N03151
import Certs.N03152
import Certs.N03153
import Certs.N03154
import Certs.N03155
import Certs.N03156
import Certs.N03157
import Certs.N03158
import Certs.N03159
import Certs.N03160
import Certs.N03161
import Certs.N03162
import Certs.N03163
import Certs.N03164
import Certs.N03165
import Certs.N03166
import Certs.N03167
import Certs.N03168
import Certs.N03169
import Certs.N03170
import Certs.N03171
import Certs.N03172
import Certs.N03173
import Certs.N03174

/-! The range `[3150, 3174]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3150_3174 :
    ∀ n, 3150 ≤ n → n ≤ 3174 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3150
  · exact certified_n_3151
  · exact certified_n_3152
  · exact certified_n_3153
  · exact certified_n_3154
  · exact certified_n_3155
  · exact certified_n_3156
  · exact certified_n_3157
  · exact certified_n_3158
  · exact certified_n_3159
  · exact certified_n_3160
  · exact certified_n_3161
  · exact certified_n_3162
  · exact certified_n_3163
  · exact certified_n_3164
  · exact certified_n_3165
  · exact certified_n_3166
  · exact certified_n_3167
  · exact certified_n_3168
  · exact certified_n_3169
  · exact certified_n_3170
  · exact certified_n_3171
  · exact certified_n_3172
  · exact certified_n_3173
  · exact certified_n_3174

end PowerProducts
