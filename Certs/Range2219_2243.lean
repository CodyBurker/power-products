import Mathlib.Tactic.IntervalCases
import Certs.N02219
import Certs.N02220
import Certs.N02221
import Certs.N02222
import Certs.N02223
import Certs.N02224
import Certs.N02225
import Certs.N02226
import Certs.N02227
import Certs.N02228
import Certs.N02229
import Certs.N02230
import Certs.N02231
import Certs.N02232
import Certs.N02233
import Certs.N02234
import Certs.N02235
import Certs.N02236
import Certs.N02237
import Certs.N02238
import Certs.N02239
import Certs.N02240
import Certs.N02241
import Certs.N02242
import Certs.N02243

/-! The range `[2219, 2243]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2219_2243 :
    ∀ n, 2219 ≤ n → n ≤ 2243 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2219
  · exact certified_n_2220
  · exact certified_n_2221
  · exact certified_n_2222
  · exact certified_n_2223
  · exact certified_n_2224
  · exact certified_n_2225
  · exact certified_n_2226
  · exact certified_n_2227
  · exact certified_n_2228
  · exact certified_n_2229
  · exact certified_n_2230
  · exact certified_n_2231
  · exact certified_n_2232
  · exact certified_n_2233
  · exact certified_n_2234
  · exact certified_n_2235
  · exact certified_n_2236
  · exact certified_n_2237
  · exact certified_n_2238
  · exact certified_n_2239
  · exact certified_n_2240
  · exact certified_n_2241
  · exact certified_n_2242
  · exact certified_n_2243

end PowerProducts
