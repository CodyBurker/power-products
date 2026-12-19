import Mathlib.Tactic.IntervalCases
import Certs.N02119
import Certs.N02120
import Certs.N02121
import Certs.N02122
import Certs.N02123
import Certs.N02124
import Certs.N02125
import Certs.N02126
import Certs.N02127
import Certs.N02128
import Certs.N02129
import Certs.N02130
import Certs.N02131
import Certs.N02132
import Certs.N02133
import Certs.N02134
import Certs.N02135
import Certs.N02136
import Certs.N02137
import Certs.N02138
import Certs.N02139
import Certs.N02140
import Certs.N02141
import Certs.N02142
import Certs.N02143

/-! The range `[2119, 2143]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2119_2143 :
    ∀ n, 2119 ≤ n → n ≤ 2143 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2119
  · exact certified_n_2120
  · exact certified_n_2121
  · exact certified_n_2122
  · exact certified_n_2123
  · exact certified_n_2124
  · exact certified_n_2125
  · exact certified_n_2126
  · exact certified_n_2127
  · exact certified_n_2128
  · exact certified_n_2129
  · exact certified_n_2130
  · exact certified_n_2131
  · exact certified_n_2132
  · exact certified_n_2133
  · exact certified_n_2134
  · exact certified_n_2135
  · exact certified_n_2136
  · exact certified_n_2137
  · exact certified_n_2138
  · exact certified_n_2139
  · exact certified_n_2140
  · exact certified_n_2141
  · exact certified_n_2142
  · exact certified_n_2143

end PowerProducts
