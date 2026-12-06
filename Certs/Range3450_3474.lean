import Mathlib.Tactic.IntervalCases
import Certs.N03450
import Certs.N03451
import Certs.N03452
import Certs.N03453
import Certs.N03454
import Certs.N03455
import Certs.N03456
import Certs.N03457
import Certs.N03458
import Certs.N03459
import Certs.N03460
import Certs.N03461
import Certs.N03462
import Certs.N03463
import Certs.N03464
import Certs.N03465
import Certs.N03466
import Certs.N03467
import Certs.N03468
import Certs.N03469
import Certs.N03470
import Certs.N03471
import Certs.N03472
import Certs.N03473
import Certs.N03474

/-! The range `[3450, 3474]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3450_3474 :
    ∀ n, 3450 ≤ n → n ≤ 3474 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3450
  · exact certified_n_3451
  · exact certified_n_3452
  · exact certified_n_3453
  · exact certified_n_3454
  · exact certified_n_3455
  · exact certified_n_3456
  · exact certified_n_3457
  · exact certified_n_3458
  · exact certified_n_3459
  · exact certified_n_3460
  · exact certified_n_3461
  · exact certified_n_3462
  · exact certified_n_3463
  · exact certified_n_3464
  · exact certified_n_3465
  · exact certified_n_3466
  · exact certified_n_3467
  · exact certified_n_3468
  · exact certified_n_3469
  · exact certified_n_3470
  · exact certified_n_3471
  · exact certified_n_3472
  · exact certified_n_3473
  · exact certified_n_3474

end PowerProducts
