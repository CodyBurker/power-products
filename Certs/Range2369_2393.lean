import Mathlib.Tactic.IntervalCases
import Certs.N02369
import Certs.N02370
import Certs.N02371
import Certs.N02372
import Certs.N02373
import Certs.N02374
import Certs.N02375
import Certs.N02376
import Certs.N02377
import Certs.N02378
import Certs.N02379
import Certs.N02380
import Certs.N02381
import Certs.N02382
import Certs.N02383
import Certs.N02384
import Certs.N02385
import Certs.N02386
import Certs.N02387
import Certs.N02388
import Certs.N02389
import Certs.N02390
import Certs.N02391
import Certs.N02392
import Certs.N02393

/-! The range `[2369, 2393]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2369_2393 :
    ∀ n, 2369 ≤ n → n ≤ 2393 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2369
  · exact certified_n_2370
  · exact certified_n_2371
  · exact certified_n_2372
  · exact certified_n_2373
  · exact certified_n_2374
  · exact certified_n_2375
  · exact certified_n_2376
  · exact certified_n_2377
  · exact certified_n_2378
  · exact certified_n_2379
  · exact certified_n_2380
  · exact certified_n_2381
  · exact certified_n_2382
  · exact certified_n_2383
  · exact certified_n_2384
  · exact certified_n_2385
  · exact certified_n_2386
  · exact certified_n_2387
  · exact certified_n_2388
  · exact certified_n_2389
  · exact certified_n_2390
  · exact certified_n_2391
  · exact certified_n_2392
  · exact certified_n_2393

end PowerProducts
