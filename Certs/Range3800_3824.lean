import Mathlib.Tactic.IntervalCases
import Certs.N03800
import Certs.N03801
import Certs.N03802
import Certs.N03803
import Certs.N03804
import Certs.N03805
import Certs.N03806
import Certs.N03807
import Certs.N03808
import Certs.N03809
import Certs.N03810
import Certs.N03811
import Certs.N03812
import Certs.N03813
import Certs.N03814
import Certs.N03815
import Certs.N03816
import Certs.N03817
import Certs.N03818
import Certs.N03819
import Certs.N03820
import Certs.N03821
import Certs.N03822
import Certs.N03823
import Certs.N03824

/-! The range `[3800, 3824]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3800_3824 :
    ∀ n, 3800 ≤ n → n ≤ 3824 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3800
  · exact certified_n_3801
  · exact certified_n_3802
  · exact certified_n_3803
  · exact certified_n_3804
  · exact certified_n_3805
  · exact certified_n_3806
  · exact certified_n_3807
  · exact certified_n_3808
  · exact certified_n_3809
  · exact certified_n_3810
  · exact certified_n_3811
  · exact certified_n_3812
  · exact certified_n_3813
  · exact certified_n_3814
  · exact certified_n_3815
  · exact certified_n_3816
  · exact certified_n_3817
  · exact certified_n_3818
  · exact certified_n_3819
  · exact certified_n_3820
  · exact certified_n_3821
  · exact certified_n_3822
  · exact certified_n_3823
  · exact certified_n_3824

end PowerProducts
