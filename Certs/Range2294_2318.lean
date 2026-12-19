import Mathlib.Tactic.IntervalCases
import Certs.N02294
import Certs.N02295
import Certs.N02296
import Certs.N02297
import Certs.N02298
import Certs.N02299
import Certs.N02300
import Certs.N02301
import Certs.N02302
import Certs.N02303
import Certs.N02304
import Certs.N02305
import Certs.N02306
import Certs.N02307
import Certs.N02308
import Certs.N02309
import Certs.N02310
import Certs.N02311
import Certs.N02312
import Certs.N02313
import Certs.N02314
import Certs.N02315
import Certs.N02316
import Certs.N02317
import Certs.N02318

/-! The range `[2294, 2318]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2294_2318 :
    ∀ n, 2294 ≤ n → n ≤ 2318 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2294
  · exact certified_n_2295
  · exact certified_n_2296
  · exact certified_n_2297
  · exact certified_n_2298
  · exact certified_n_2299
  · exact certified_n_2300
  · exact certified_n_2301
  · exact certified_n_2302
  · exact certified_n_2303
  · exact certified_n_2304
  · exact certified_n_2305
  · exact certified_n_2306
  · exact certified_n_2307
  · exact certified_n_2308
  · exact certified_n_2309
  · exact certified_n_2310
  · exact certified_n_2311
  · exact certified_n_2312
  · exact certified_n_2313
  · exact certified_n_2314
  · exact certified_n_2315
  · exact certified_n_2316
  · exact certified_n_2317
  · exact certified_n_2318

end PowerProducts
