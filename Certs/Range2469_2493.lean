import Mathlib.Tactic.IntervalCases
import Certs.N02469
import Certs.N02470
import Certs.N02471
import Certs.N02472
import Certs.N02473
import Certs.N02474
import Certs.N02475
import Certs.N02476
import Certs.N02477
import Certs.N02478
import Certs.N02479
import Certs.N02480
import Certs.N02481
import Certs.N02482
import Certs.N02483
import Certs.N02484
import Certs.N02485
import Certs.N02486
import Certs.N02487
import Certs.N02488
import Certs.N02489
import Certs.N02490
import Certs.N02491
import Certs.N02492
import Certs.N02493

/-! The range `[2469, 2493]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2469_2493 :
    ∀ n, 2469 ≤ n → n ≤ 2493 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2469
  · exact certified_n_2470
  · exact certified_n_2471
  · exact certified_n_2472
  · exact certified_n_2473
  · exact certified_n_2474
  · exact certified_n_2475
  · exact certified_n_2476
  · exact certified_n_2477
  · exact certified_n_2478
  · exact certified_n_2479
  · exact certified_n_2480
  · exact certified_n_2481
  · exact certified_n_2482
  · exact certified_n_2483
  · exact certified_n_2484
  · exact certified_n_2485
  · exact certified_n_2486
  · exact certified_n_2487
  · exact certified_n_2488
  · exact certified_n_2489
  · exact certified_n_2490
  · exact certified_n_2491
  · exact certified_n_2492
  · exact certified_n_2493

end PowerProducts
