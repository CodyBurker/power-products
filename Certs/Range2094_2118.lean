import Mathlib.Tactic.IntervalCases
import Certs.N02094
import Certs.N02095
import Certs.N02096
import Certs.N02097
import Certs.N02098
import Certs.N02099
import Certs.N02100
import Certs.N02101
import Certs.N02102
import Certs.N02103
import Certs.N02104
import Certs.N02105
import Certs.N02106
import Certs.N02107
import Certs.N02108
import Certs.N02109
import Certs.N02110
import Certs.N02111
import Certs.N02112
import Certs.N02113
import Certs.N02114
import Certs.N02115
import Certs.N02116
import Certs.N02117
import Certs.N02118

/-! The range `[2094, 2118]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2094_2118 :
    ∀ n, 2094 ≤ n → n ≤ 2118 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2094
  · exact certified_n_2095
  · exact certified_n_2096
  · exact certified_n_2097
  · exact certified_n_2098
  · exact certified_n_2099
  · exact certified_n_2100
  · exact certified_n_2101
  · exact certified_n_2102
  · exact certified_n_2103
  · exact certified_n_2104
  · exact certified_n_2105
  · exact certified_n_2106
  · exact certified_n_2107
  · exact certified_n_2108
  · exact certified_n_2109
  · exact certified_n_2110
  · exact certified_n_2111
  · exact certified_n_2112
  · exact certified_n_2113
  · exact certified_n_2114
  · exact certified_n_2115
  · exact certified_n_2116
  · exact certified_n_2117
  · exact certified_n_2118

end PowerProducts
