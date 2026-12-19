import Mathlib.Tactic.IntervalCases
import Certs.N02419
import Certs.N02420
import Certs.N02421
import Certs.N02422
import Certs.N02423
import Certs.N02424
import Certs.N02425
import Certs.N02426
import Certs.N02427
import Certs.N02428
import Certs.N02429
import Certs.N02430
import Certs.N02431
import Certs.N02432
import Certs.N02433
import Certs.N02434
import Certs.N02435
import Certs.N02436
import Certs.N02437
import Certs.N02438
import Certs.N02439
import Certs.N02440
import Certs.N02441
import Certs.N02442
import Certs.N02443

/-! The range `[2419, 2443]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2419_2443 :
    ∀ n, 2419 ≤ n → n ≤ 2443 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2419
  · exact certified_n_2420
  · exact certified_n_2421
  · exact certified_n_2422
  · exact certified_n_2423
  · exact certified_n_2424
  · exact certified_n_2425
  · exact certified_n_2426
  · exact certified_n_2427
  · exact certified_n_2428
  · exact certified_n_2429
  · exact certified_n_2430
  · exact certified_n_2431
  · exact certified_n_2432
  · exact certified_n_2433
  · exact certified_n_2434
  · exact certified_n_2435
  · exact certified_n_2436
  · exact certified_n_2437
  · exact certified_n_2438
  · exact certified_n_2439
  · exact certified_n_2440
  · exact certified_n_2441
  · exact certified_n_2442
  · exact certified_n_2443

end PowerProducts
