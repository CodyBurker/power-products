import Mathlib.Tactic.IntervalCases
import Certs.N02519
import Certs.N02520
import Certs.N02521
import Certs.N02522
import Certs.N02523
import Certs.N02524
import Certs.N02525
import Certs.N02526
import Certs.N02527
import Certs.N02528
import Certs.N02529
import Certs.N02530
import Certs.N02531
import Certs.N02532
import Certs.N02533
import Certs.N02534
import Certs.N02535
import Certs.N02536
import Certs.N02537
import Certs.N02538
import Certs.N02539
import Certs.N02540
import Certs.N02541
import Certs.N02542
import Certs.N02543

/-! The range `[2519, 2543]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2519_2543 :
    ∀ n, 2519 ≤ n → n ≤ 2543 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2519
  · exact certified_n_2520
  · exact certified_n_2521
  · exact certified_n_2522
  · exact certified_n_2523
  · exact certified_n_2524
  · exact certified_n_2525
  · exact certified_n_2526
  · exact certified_n_2527
  · exact certified_n_2528
  · exact certified_n_2529
  · exact certified_n_2530
  · exact certified_n_2531
  · exact certified_n_2532
  · exact certified_n_2533
  · exact certified_n_2534
  · exact certified_n_2535
  · exact certified_n_2536
  · exact certified_n_2537
  · exact certified_n_2538
  · exact certified_n_2539
  · exact certified_n_2540
  · exact certified_n_2541
  · exact certified_n_2542
  · exact certified_n_2543

end PowerProducts
