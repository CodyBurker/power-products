import Mathlib.Tactic.IntervalCases
import Certs.N03200
import Certs.N03201
import Certs.N03202
import Certs.N03203
import Certs.N03204
import Certs.N03205
import Certs.N03206
import Certs.N03207
import Certs.N03208
import Certs.N03209
import Certs.N03210
import Certs.N03211
import Certs.N03212
import Certs.N03213
import Certs.N03214
import Certs.N03215
import Certs.N03216
import Certs.N03217
import Certs.N03218
import Certs.N03219
import Certs.N03220
import Certs.N03221
import Certs.N03222
import Certs.N03223
import Certs.N03224

/-! The range `[3200, 3224]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3200_3224 :
    ∀ n, 3200 ≤ n → n ≤ 3224 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3200
  · exact certified_n_3201
  · exact certified_n_3202
  · exact certified_n_3203
  · exact certified_n_3204
  · exact certified_n_3205
  · exact certified_n_3206
  · exact certified_n_3207
  · exact certified_n_3208
  · exact certified_n_3209
  · exact certified_n_3210
  · exact certified_n_3211
  · exact certified_n_3212
  · exact certified_n_3213
  · exact certified_n_3214
  · exact certified_n_3215
  · exact certified_n_3216
  · exact certified_n_3217
  · exact certified_n_3218
  · exact certified_n_3219
  · exact certified_n_3220
  · exact certified_n_3221
  · exact certified_n_3222
  · exact certified_n_3223
  · exact certified_n_3224

end PowerProducts
