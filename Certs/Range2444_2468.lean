import Mathlib.Tactic.IntervalCases
import Certs.N02444
import Certs.N02445
import Certs.N02446
import Certs.N02447
import Certs.N02448
import Certs.N02449
import Certs.N02450
import Certs.N02451
import Certs.N02452
import Certs.N02453
import Certs.N02454
import Certs.N02455
import Certs.N02456
import Certs.N02457
import Certs.N02458
import Certs.N02459
import Certs.N02460
import Certs.N02461
import Certs.N02462
import Certs.N02463
import Certs.N02464
import Certs.N02465
import Certs.N02466
import Certs.N02467
import Certs.N02468

/-! The range `[2444, 2468]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2444_2468 :
    ∀ n, 2444 ≤ n → n ≤ 2468 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2444
  · exact certified_n_2445
  · exact certified_n_2446
  · exact certified_n_2447
  · exact certified_n_2448
  · exact certified_n_2449
  · exact certified_n_2450
  · exact certified_n_2451
  · exact certified_n_2452
  · exact certified_n_2453
  · exact certified_n_2454
  · exact certified_n_2455
  · exact certified_n_2456
  · exact certified_n_2457
  · exact certified_n_2458
  · exact certified_n_2459
  · exact certified_n_2460
  · exact certified_n_2461
  · exact certified_n_2462
  · exact certified_n_2463
  · exact certified_n_2464
  · exact certified_n_2465
  · exact certified_n_2466
  · exact certified_n_2467
  · exact certified_n_2468

end PowerProducts
