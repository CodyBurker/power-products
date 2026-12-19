import Mathlib.Tactic.IntervalCases
import Certs.N03525
import Certs.N03526
import Certs.N03527
import Certs.N03528
import Certs.N03529
import Certs.N03530
import Certs.N03531
import Certs.N03532
import Certs.N03533
import Certs.N03534
import Certs.N03535
import Certs.N03536
import Certs.N03537
import Certs.N03538
import Certs.N03539
import Certs.N03540
import Certs.N03541
import Certs.N03542
import Certs.N03543
import Certs.N03544
import Certs.N03545
import Certs.N03546
import Certs.N03547
import Certs.N03548
import Certs.N03549

/-! The range `[3525, 3549]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3525_3549 :
    ∀ n, 3525 ≤ n → n ≤ 3549 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3525
  · exact certified_n_3526
  · exact certified_n_3527
  · exact certified_n_3528
  · exact certified_n_3529
  · exact certified_n_3530
  · exact certified_n_3531
  · exact certified_n_3532
  · exact certified_n_3533
  · exact certified_n_3534
  · exact certified_n_3535
  · exact certified_n_3536
  · exact certified_n_3537
  · exact certified_n_3538
  · exact certified_n_3539
  · exact certified_n_3540
  · exact certified_n_3541
  · exact certified_n_3542
  · exact certified_n_3543
  · exact certified_n_3544
  · exact certified_n_3545
  · exact certified_n_3546
  · exact certified_n_3547
  · exact certified_n_3548
  · exact certified_n_3549

end PowerProducts
