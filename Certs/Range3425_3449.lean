import Mathlib.Tactic.IntervalCases
import Certs.N03425
import Certs.N03426
import Certs.N03427
import Certs.N03428
import Certs.N03429
import Certs.N03430
import Certs.N03431
import Certs.N03432
import Certs.N03433
import Certs.N03434
import Certs.N03435
import Certs.N03436
import Certs.N03437
import Certs.N03438
import Certs.N03439
import Certs.N03440
import Certs.N03441
import Certs.N03442
import Certs.N03443
import Certs.N03444
import Certs.N03445
import Certs.N03446
import Certs.N03447
import Certs.N03448
import Certs.N03449

/-! The range `[3425, 3449]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3425_3449 :
    ∀ n, 3425 ≤ n → n ≤ 3449 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3425
  · exact certified_n_3426
  · exact certified_n_3427
  · exact certified_n_3428
  · exact certified_n_3429
  · exact certified_n_3430
  · exact certified_n_3431
  · exact certified_n_3432
  · exact certified_n_3433
  · exact certified_n_3434
  · exact certified_n_3435
  · exact certified_n_3436
  · exact certified_n_3437
  · exact certified_n_3438
  · exact certified_n_3439
  · exact certified_n_3440
  · exact certified_n_3441
  · exact certified_n_3442
  · exact certified_n_3443
  · exact certified_n_3444
  · exact certified_n_3445
  · exact certified_n_3446
  · exact certified_n_3447
  · exact certified_n_3448
  · exact certified_n_3449

end PowerProducts
