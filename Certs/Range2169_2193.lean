import Mathlib.Tactic.IntervalCases
import Certs.N02169
import Certs.N02170
import Certs.N02171
import Certs.N02172
import Certs.N02173
import Certs.N02174
import Certs.N02175
import Certs.N02176
import Certs.N02177
import Certs.N02178
import Certs.N02179
import Certs.N02180
import Certs.N02181
import Certs.N02182
import Certs.N02183
import Certs.N02184
import Certs.N02185
import Certs.N02186
import Certs.N02187
import Certs.N02188
import Certs.N02189
import Certs.N02190
import Certs.N02191
import Certs.N02192
import Certs.N02193

/-! The range `[2169, 2193]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2169_2193 :
    ∀ n, 2169 ≤ n → n ≤ 2193 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2169
  · exact certified_n_2170
  · exact certified_n_2171
  · exact certified_n_2172
  · exact certified_n_2173
  · exact certified_n_2174
  · exact certified_n_2175
  · exact certified_n_2176
  · exact certified_n_2177
  · exact certified_n_2178
  · exact certified_n_2179
  · exact certified_n_2180
  · exact certified_n_2181
  · exact certified_n_2182
  · exact certified_n_2183
  · exact certified_n_2184
  · exact certified_n_2185
  · exact certified_n_2186
  · exact certified_n_2187
  · exact certified_n_2188
  · exact certified_n_2189
  · exact certified_n_2190
  · exact certified_n_2191
  · exact certified_n_2192
  · exact certified_n_2193

end PowerProducts
