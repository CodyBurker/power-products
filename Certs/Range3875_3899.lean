import Mathlib.Tactic.IntervalCases
import Certs.N03875
import Certs.N03876
import Certs.N03877
import Certs.N03878
import Certs.N03879
import Certs.N03880
import Certs.N03881
import Certs.N03882
import Certs.N03883
import Certs.N03884
import Certs.N03885
import Certs.N03886
import Certs.N03887
import Certs.N03888
import Certs.N03889
import Certs.N03890
import Certs.N03891
import Certs.N03892
import Certs.N03893
import Certs.N03894
import Certs.N03895
import Certs.N03896
import Certs.N03897
import Certs.N03898
import Certs.N03899

/-! The range `[3875, 3899]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3875_3899 :
    ∀ n, 3875 ≤ n → n ≤ 3899 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3875
  · exact certified_n_3876
  · exact certified_n_3877
  · exact certified_n_3878
  · exact certified_n_3879
  · exact certified_n_3880
  · exact certified_n_3881
  · exact certified_n_3882
  · exact certified_n_3883
  · exact certified_n_3884
  · exact certified_n_3885
  · exact certified_n_3886
  · exact certified_n_3887
  · exact certified_n_3888
  · exact certified_n_3889
  · exact certified_n_3890
  · exact certified_n_3891
  · exact certified_n_3892
  · exact certified_n_3893
  · exact certified_n_3894
  · exact certified_n_3895
  · exact certified_n_3896
  · exact certified_n_3897
  · exact certified_n_3898
  · exact certified_n_3899

end PowerProducts
