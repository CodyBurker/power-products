import Mathlib.Tactic.IntervalCases
import Certs.N02269
import Certs.N02270
import Certs.N02271
import Certs.N02272
import Certs.N02273
import Certs.N02274
import Certs.N02275
import Certs.N02276
import Certs.N02277
import Certs.N02278
import Certs.N02279
import Certs.N02280
import Certs.N02281
import Certs.N02282
import Certs.N02283
import Certs.N02284
import Certs.N02285
import Certs.N02286
import Certs.N02287
import Certs.N02288
import Certs.N02289
import Certs.N02290
import Certs.N02291
import Certs.N02292
import Certs.N02293

/-! The range `[2269, 2293]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2269_2293 :
    ∀ n, 2269 ≤ n → n ≤ 2293 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2269
  · exact certified_n_2270
  · exact certified_n_2271
  · exact certified_n_2272
  · exact certified_n_2273
  · exact certified_n_2274
  · exact certified_n_2275
  · exact certified_n_2276
  · exact certified_n_2277
  · exact certified_n_2278
  · exact certified_n_2279
  · exact certified_n_2280
  · exact certified_n_2281
  · exact certified_n_2282
  · exact certified_n_2283
  · exact certified_n_2284
  · exact certified_n_2285
  · exact certified_n_2286
  · exact certified_n_2287
  · exact certified_n_2288
  · exact certified_n_2289
  · exact certified_n_2290
  · exact certified_n_2291
  · exact certified_n_2292
  · exact certified_n_2293

end PowerProducts
