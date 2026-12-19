import Mathlib.Tactic.IntervalCases
import Certs.N02144
import Certs.N02145
import Certs.N02146
import Certs.N02147
import Certs.N02148
import Certs.N02149
import Certs.N02150
import Certs.N02151
import Certs.N02152
import Certs.N02153
import Certs.N02154
import Certs.N02155
import Certs.N02156
import Certs.N02157
import Certs.N02158
import Certs.N02159
import Certs.N02160
import Certs.N02161
import Certs.N02162
import Certs.N02163
import Certs.N02164
import Certs.N02165
import Certs.N02166
import Certs.N02167
import Certs.N02168

/-! The range `[2144, 2168]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2144_2168 :
    ∀ n, 2144 ≤ n → n ≤ 2168 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2144
  · exact certified_n_2145
  · exact certified_n_2146
  · exact certified_n_2147
  · exact certified_n_2148
  · exact certified_n_2149
  · exact certified_n_2150
  · exact certified_n_2151
  · exact certified_n_2152
  · exact certified_n_2153
  · exact certified_n_2154
  · exact certified_n_2155
  · exact certified_n_2156
  · exact certified_n_2157
  · exact certified_n_2158
  · exact certified_n_2159
  · exact certified_n_2160
  · exact certified_n_2161
  · exact certified_n_2162
  · exact certified_n_2163
  · exact certified_n_2164
  · exact certified_n_2165
  · exact certified_n_2166
  · exact certified_n_2167
  · exact certified_n_2168

end PowerProducts
