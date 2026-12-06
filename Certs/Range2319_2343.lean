import Mathlib.Tactic.IntervalCases
import Certs.N02319
import Certs.N02320
import Certs.N02321
import Certs.N02322
import Certs.N02323
import Certs.N02324
import Certs.N02325
import Certs.N02326
import Certs.N02327
import Certs.N02328
import Certs.N02329
import Certs.N02330
import Certs.N02331
import Certs.N02332
import Certs.N02333
import Certs.N02334
import Certs.N02335
import Certs.N02336
import Certs.N02337
import Certs.N02338
import Certs.N02339
import Certs.N02340
import Certs.N02341
import Certs.N02342
import Certs.N02343

/-! The range `[2319, 2343]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2319_2343 :
    ∀ n, 2319 ≤ n → n ≤ 2343 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2319
  · exact certified_n_2320
  · exact certified_n_2321
  · exact certified_n_2322
  · exact certified_n_2323
  · exact certified_n_2324
  · exact certified_n_2325
  · exact certified_n_2326
  · exact certified_n_2327
  · exact certified_n_2328
  · exact certified_n_2329
  · exact certified_n_2330
  · exact certified_n_2331
  · exact certified_n_2332
  · exact certified_n_2333
  · exact certified_n_2334
  · exact certified_n_2335
  · exact certified_n_2336
  · exact certified_n_2337
  · exact certified_n_2338
  · exact certified_n_2339
  · exact certified_n_2340
  · exact certified_n_2341
  · exact certified_n_2342
  · exact certified_n_2343

end PowerProducts
