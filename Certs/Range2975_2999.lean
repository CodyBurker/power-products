import Mathlib.Tactic.IntervalCases
import Certs.N02975
import Certs.N02976
import Certs.N02977
import Certs.N02978
import Certs.N02979
import Certs.N02980
import Certs.N02981
import Certs.N02982
import Certs.N02983
import Certs.N02984
import Certs.N02985
import Certs.N02986
import Certs.N02987
import Certs.N02988
import Certs.N02989
import Certs.N02990
import Certs.N02991
import Certs.N02992
import Certs.N02993
import Certs.N02994
import Certs.N02995
import Certs.N02996
import Certs.N02997
import Certs.N02998
import Certs.N02999

/-! The range `[2975, 2999]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2975_2999 :
    ∀ n, 2975 ≤ n → n ≤ 2999 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2975
  · exact certified_n_2976
  · exact certified_n_2977
  · exact certified_n_2978
  · exact certified_n_2979
  · exact certified_n_2980
  · exact certified_n_2981
  · exact certified_n_2982
  · exact certified_n_2983
  · exact certified_n_2984
  · exact certified_n_2985
  · exact certified_n_2986
  · exact certified_n_2987
  · exact certified_n_2988
  · exact certified_n_2989
  · exact certified_n_2990
  · exact certified_n_2991
  · exact certified_n_2992
  · exact certified_n_2993
  · exact certified_n_2994
  · exact certified_n_2995
  · exact certified_n_2996
  · exact certified_n_2997
  · exact certified_n_2998
  · exact certified_n_2999

end PowerProducts
