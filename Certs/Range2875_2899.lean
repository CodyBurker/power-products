import Mathlib.Tactic.IntervalCases
import Certs.N02875
import Certs.N02876
import Certs.N02877
import Certs.N02878
import Certs.N02879
import Certs.N02880
import Certs.N02881
import Certs.N02882
import Certs.N02883
import Certs.N02884
import Certs.N02885
import Certs.N02886
import Certs.N02887
import Certs.N02888
import Certs.N02889
import Certs.N02890
import Certs.N02891
import Certs.N02892
import Certs.N02893
import Certs.N02894
import Certs.N02895
import Certs.N02896
import Certs.N02897
import Certs.N02898
import Certs.N02899

/-! The range `[2875, 2899]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2875_2899 :
    ∀ n, 2875 ≤ n → n ≤ 2899 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2875
  · exact certified_n_2876
  · exact certified_n_2877
  · exact certified_n_2878
  · exact certified_n_2879
  · exact certified_n_2880
  · exact certified_n_2881
  · exact certified_n_2882
  · exact certified_n_2883
  · exact certified_n_2884
  · exact certified_n_2885
  · exact certified_n_2886
  · exact certified_n_2887
  · exact certified_n_2888
  · exact certified_n_2889
  · exact certified_n_2890
  · exact certified_n_2891
  · exact certified_n_2892
  · exact certified_n_2893
  · exact certified_n_2894
  · exact certified_n_2895
  · exact certified_n_2896
  · exact certified_n_2897
  · exact certified_n_2898
  · exact certified_n_2899

end PowerProducts
