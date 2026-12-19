import Mathlib.Tactic.IntervalCases
import Certs.N03225
import Certs.N03226
import Certs.N03227
import Certs.N03228
import Certs.N03229
import Certs.N03230
import Certs.N03231
import Certs.N03232
import Certs.N03233
import Certs.N03234
import Certs.N03235
import Certs.N03236
import Certs.N03237
import Certs.N03238
import Certs.N03239
import Certs.N03240
import Certs.N03241
import Certs.N03242
import Certs.N03243
import Certs.N03244
import Certs.N03245
import Certs.N03246
import Certs.N03247
import Certs.N03248
import Certs.N03249

/-! The range `[3225, 3249]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3225_3249 :
    ∀ n, 3225 ≤ n → n ≤ 3249 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3225
  · exact certified_n_3226
  · exact certified_n_3227
  · exact certified_n_3228
  · exact certified_n_3229
  · exact certified_n_3230
  · exact certified_n_3231
  · exact certified_n_3232
  · exact certified_n_3233
  · exact certified_n_3234
  · exact certified_n_3235
  · exact certified_n_3236
  · exact certified_n_3237
  · exact certified_n_3238
  · exact certified_n_3239
  · exact certified_n_3240
  · exact certified_n_3241
  · exact certified_n_3242
  · exact certified_n_3243
  · exact certified_n_3244
  · exact certified_n_3245
  · exact certified_n_3246
  · exact certified_n_3247
  · exact certified_n_3248
  · exact certified_n_3249

end PowerProducts
