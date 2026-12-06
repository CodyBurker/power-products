import Mathlib.Tactic.IntervalCases
import Certs.N02069
import Certs.N02070
import Certs.N02071
import Certs.N02072
import Certs.N02073
import Certs.N02074
import Certs.N02075
import Certs.N02076
import Certs.N02077
import Certs.N02078
import Certs.N02079
import Certs.N02080
import Certs.N02081
import Certs.N02082
import Certs.N02083
import Certs.N02084
import Certs.N02085
import Certs.N02086
import Certs.N02087
import Certs.N02088
import Certs.N02089
import Certs.N02090
import Certs.N02091
import Certs.N02092
import Certs.N02093

/-! The range `[2069, 2093]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2069_2093 :
    ∀ n, 2069 ≤ n → n ≤ 2093 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2069
  · exact certified_n_2070
  · exact certified_n_2071
  · exact certified_n_2072
  · exact certified_n_2073
  · exact certified_n_2074
  · exact certified_n_2075
  · exact certified_n_2076
  · exact certified_n_2077
  · exact certified_n_2078
  · exact certified_n_2079
  · exact certified_n_2080
  · exact certified_n_2081
  · exact certified_n_2082
  · exact certified_n_2083
  · exact certified_n_2084
  · exact certified_n_2085
  · exact certified_n_2086
  · exact certified_n_2087
  · exact certified_n_2088
  · exact certified_n_2089
  · exact certified_n_2090
  · exact certified_n_2091
  · exact certified_n_2092
  · exact certified_n_2093

end PowerProducts
