import Mathlib.Tactic.IntervalCases
import Certs.N02494
import Certs.N02495
import Certs.N02496
import Certs.N02497
import Certs.N02498
import Certs.N02499
import Certs.N02500
import Certs.N02501
import Certs.N02502
import Certs.N02503
import Certs.N02504
import Certs.N02505
import Certs.N02506
import Certs.N02507
import Certs.N02508
import Certs.N02509
import Certs.N02510
import Certs.N02511
import Certs.N02512
import Certs.N02513
import Certs.N02514
import Certs.N02515
import Certs.N02516
import Certs.N02517
import Certs.N02518

/-! The range `[2494, 2518]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2494_2518 :
    ∀ n, 2494 ≤ n → n ≤ 2518 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2494
  · exact certified_n_2495
  · exact certified_n_2496
  · exact certified_n_2497
  · exact certified_n_2498
  · exact certified_n_2499
  · exact certified_n_2500
  · exact certified_n_2501
  · exact certified_n_2502
  · exact certified_n_2503
  · exact certified_n_2504
  · exact certified_n_2505
  · exact certified_n_2506
  · exact certified_n_2507
  · exact certified_n_2508
  · exact certified_n_2509
  · exact certified_n_2510
  · exact certified_n_2511
  · exact certified_n_2512
  · exact certified_n_2513
  · exact certified_n_2514
  · exact certified_n_2515
  · exact certified_n_2516
  · exact certified_n_2517
  · exact certified_n_2518

end PowerProducts
