import Mathlib.Tactic.IntervalCases
import Certs.N03550
import Certs.N03551
import Certs.N03552
import Certs.N03553
import Certs.N03554
import Certs.N03555
import Certs.N03556
import Certs.N03557
import Certs.N03558
import Certs.N03559
import Certs.N03560
import Certs.N03561
import Certs.N03562
import Certs.N03563
import Certs.N03564
import Certs.N03565
import Certs.N03566
import Certs.N03567
import Certs.N03568
import Certs.N03569
import Certs.N03570
import Certs.N03571
import Certs.N03572
import Certs.N03573
import Certs.N03574

/-! The range `[3550, 3574]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3550_3574 :
    ∀ n, 3550 ≤ n → n ≤ 3574 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3550
  · exact certified_n_3551
  · exact certified_n_3552
  · exact certified_n_3553
  · exact certified_n_3554
  · exact certified_n_3555
  · exact certified_n_3556
  · exact certified_n_3557
  · exact certified_n_3558
  · exact certified_n_3559
  · exact certified_n_3560
  · exact certified_n_3561
  · exact certified_n_3562
  · exact certified_n_3563
  · exact certified_n_3564
  · exact certified_n_3565
  · exact certified_n_3566
  · exact certified_n_3567
  · exact certified_n_3568
  · exact certified_n_3569
  · exact certified_n_3570
  · exact certified_n_3571
  · exact certified_n_3572
  · exact certified_n_3573
  · exact certified_n_3574

end PowerProducts
