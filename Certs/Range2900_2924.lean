import Mathlib.Tactic.IntervalCases
import Certs.N02900
import Certs.N02901
import Certs.N02902
import Certs.N02903
import Certs.N02904
import Certs.N02905
import Certs.N02906
import Certs.N02907
import Certs.N02908
import Certs.N02909
import Certs.N02910
import Certs.N02911
import Certs.N02912
import Certs.N02913
import Certs.N02914
import Certs.N02915
import Certs.N02916
import Certs.N02917
import Certs.N02918
import Certs.N02919
import Certs.N02920
import Certs.N02921
import Certs.N02922
import Certs.N02923
import Certs.N02924

/-! The range `[2900, 2924]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2900_2924 :
    ∀ n, 2900 ≤ n → n ≤ 2924 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2900
  · exact certified_n_2901
  · exact certified_n_2902
  · exact certified_n_2903
  · exact certified_n_2904
  · exact certified_n_2905
  · exact certified_n_2906
  · exact certified_n_2907
  · exact certified_n_2908
  · exact certified_n_2909
  · exact certified_n_2910
  · exact certified_n_2911
  · exact certified_n_2912
  · exact certified_n_2913
  · exact certified_n_2914
  · exact certified_n_2915
  · exact certified_n_2916
  · exact certified_n_2917
  · exact certified_n_2918
  · exact certified_n_2919
  · exact certified_n_2920
  · exact certified_n_2921
  · exact certified_n_2922
  · exact certified_n_2923
  · exact certified_n_2924

end PowerProducts
