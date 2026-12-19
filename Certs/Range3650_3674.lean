import Mathlib.Tactic.IntervalCases
import Certs.N03650
import Certs.N03651
import Certs.N03652
import Certs.N03653
import Certs.N03654
import Certs.N03655
import Certs.N03656
import Certs.N03657
import Certs.N03658
import Certs.N03659
import Certs.N03660
import Certs.N03661
import Certs.N03662
import Certs.N03663
import Certs.N03664
import Certs.N03665
import Certs.N03666
import Certs.N03667
import Certs.N03668
import Certs.N03669
import Certs.N03670
import Certs.N03671
import Certs.N03672
import Certs.N03673
import Certs.N03674

/-! The range `[3650, 3674]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3650_3674 :
    ∀ n, 3650 ≤ n → n ≤ 3674 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3650
  · exact certified_n_3651
  · exact certified_n_3652
  · exact certified_n_3653
  · exact certified_n_3654
  · exact certified_n_3655
  · exact certified_n_3656
  · exact certified_n_3657
  · exact certified_n_3658
  · exact certified_n_3659
  · exact certified_n_3660
  · exact certified_n_3661
  · exact certified_n_3662
  · exact certified_n_3663
  · exact certified_n_3664
  · exact certified_n_3665
  · exact certified_n_3666
  · exact certified_n_3667
  · exact certified_n_3668
  · exact certified_n_3669
  · exact certified_n_3670
  · exact certified_n_3671
  · exact certified_n_3672
  · exact certified_n_3673
  · exact certified_n_3674

end PowerProducts
