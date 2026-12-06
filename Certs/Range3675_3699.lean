import Mathlib.Tactic.IntervalCases
import Certs.N03675
import Certs.N03676
import Certs.N03677
import Certs.N03678
import Certs.N03679
import Certs.N03680
import Certs.N03681
import Certs.N03682
import Certs.N03683
import Certs.N03684
import Certs.N03685
import Certs.N03686
import Certs.N03687
import Certs.N03688
import Certs.N03689
import Certs.N03690
import Certs.N03691
import Certs.N03692
import Certs.N03693
import Certs.N03694
import Certs.N03695
import Certs.N03696
import Certs.N03697
import Certs.N03698
import Certs.N03699

/-! The range `[3675, 3699]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3675_3699 :
    ∀ n, 3675 ≤ n → n ≤ 3699 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3675
  · exact certified_n_3676
  · exact certified_n_3677
  · exact certified_n_3678
  · exact certified_n_3679
  · exact certified_n_3680
  · exact certified_n_3681
  · exact certified_n_3682
  · exact certified_n_3683
  · exact certified_n_3684
  · exact certified_n_3685
  · exact certified_n_3686
  · exact certified_n_3687
  · exact certified_n_3688
  · exact certified_n_3689
  · exact certified_n_3690
  · exact certified_n_3691
  · exact certified_n_3692
  · exact certified_n_3693
  · exact certified_n_3694
  · exact certified_n_3695
  · exact certified_n_3696
  · exact certified_n_3697
  · exact certified_n_3698
  · exact certified_n_3699

end PowerProducts
