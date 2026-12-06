import Mathlib.Tactic.IntervalCases
import Certs.N03700
import Certs.N03701
import Certs.N03702
import Certs.N03703
import Certs.N03704
import Certs.N03705
import Certs.N03706
import Certs.N03707
import Certs.N03708
import Certs.N03709
import Certs.N03710
import Certs.N03711
import Certs.N03712
import Certs.N03713
import Certs.N03714
import Certs.N03715
import Certs.N03716
import Certs.N03717
import Certs.N03718
import Certs.N03719
import Certs.N03720
import Certs.N03721
import Certs.N03722
import Certs.N03723
import Certs.N03724

/-! The range `[3700, 3724]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3700_3724 :
    ∀ n, 3700 ≤ n → n ≤ 3724 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3700
  · exact certified_n_3701
  · exact certified_n_3702
  · exact certified_n_3703
  · exact certified_n_3704
  · exact certified_n_3705
  · exact certified_n_3706
  · exact certified_n_3707
  · exact certified_n_3708
  · exact certified_n_3709
  · exact certified_n_3710
  · exact certified_n_3711
  · exact certified_n_3712
  · exact certified_n_3713
  · exact certified_n_3714
  · exact certified_n_3715
  · exact certified_n_3716
  · exact certified_n_3717
  · exact certified_n_3718
  · exact certified_n_3719
  · exact certified_n_3720
  · exact certified_n_3721
  · exact certified_n_3722
  · exact certified_n_3723
  · exact certified_n_3724

end PowerProducts
