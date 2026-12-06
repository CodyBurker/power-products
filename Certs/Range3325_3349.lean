import Mathlib.Tactic.IntervalCases
import Certs.N03325
import Certs.N03326
import Certs.N03327
import Certs.N03328
import Certs.N03329
import Certs.N03330
import Certs.N03331
import Certs.N03332
import Certs.N03333
import Certs.N03334
import Certs.N03335
import Certs.N03336
import Certs.N03337
import Certs.N03338
import Certs.N03339
import Certs.N03340
import Certs.N03341
import Certs.N03342
import Certs.N03343
import Certs.N03344
import Certs.N03345
import Certs.N03346
import Certs.N03347
import Certs.N03348
import Certs.N03349

/-! The range `[3325, 3349]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3325_3349 :
    ∀ n, 3325 ≤ n → n ≤ 3349 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3325
  · exact certified_n_3326
  · exact certified_n_3327
  · exact certified_n_3328
  · exact certified_n_3329
  · exact certified_n_3330
  · exact certified_n_3331
  · exact certified_n_3332
  · exact certified_n_3333
  · exact certified_n_3334
  · exact certified_n_3335
  · exact certified_n_3336
  · exact certified_n_3337
  · exact certified_n_3338
  · exact certified_n_3339
  · exact certified_n_3340
  · exact certified_n_3341
  · exact certified_n_3342
  · exact certified_n_3343
  · exact certified_n_3344
  · exact certified_n_3345
  · exact certified_n_3346
  · exact certified_n_3347
  · exact certified_n_3348
  · exact certified_n_3349

end PowerProducts
