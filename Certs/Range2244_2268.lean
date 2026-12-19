import Mathlib.Tactic.IntervalCases
import Certs.N02244
import Certs.N02245
import Certs.N02246
import Certs.N02247
import Certs.N02248
import Certs.N02249
import Certs.N02250
import Certs.N02251
import Certs.N02252
import Certs.N02253
import Certs.N02254
import Certs.N02255
import Certs.N02256
import Certs.N02257
import Certs.N02258
import Certs.N02259
import Certs.N02260
import Certs.N02261
import Certs.N02262
import Certs.N02263
import Certs.N02264
import Certs.N02265
import Certs.N02266
import Certs.N02267
import Certs.N02268

/-! The range `[2244, 2268]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2244_2268 :
    ∀ n, 2244 ≤ n → n ≤ 2268 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2244
  · exact certified_n_2245
  · exact certified_n_2246
  · exact certified_n_2247
  · exact certified_n_2248
  · exact certified_n_2249
  · exact certified_n_2250
  · exact certified_n_2251
  · exact certified_n_2252
  · exact certified_n_2253
  · exact certified_n_2254
  · exact certified_n_2255
  · exact certified_n_2256
  · exact certified_n_2257
  · exact certified_n_2258
  · exact certified_n_2259
  · exact certified_n_2260
  · exact certified_n_2261
  · exact certified_n_2262
  · exact certified_n_2263
  · exact certified_n_2264
  · exact certified_n_2265
  · exact certified_n_2266
  · exact certified_n_2267
  · exact certified_n_2268

end PowerProducts
