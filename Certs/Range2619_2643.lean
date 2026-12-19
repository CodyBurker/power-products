import Mathlib.Tactic.IntervalCases
import Certs.N02619
import Certs.N02620
import Certs.N02621
import Certs.N02622
import Certs.N02623
import Certs.N02624
import Certs.N02625
import Certs.N02626
import Certs.N02627
import Certs.N02628
import Certs.N02629
import Certs.N02630
import Certs.N02631
import Certs.N02632
import Certs.N02633
import Certs.N02634
import Certs.N02635
import Certs.N02636
import Certs.N02637
import Certs.N02638
import Certs.N02639
import Certs.N02640
import Certs.N02641
import Certs.N02642
import Certs.N02643

/-! The range `[2619, 2643]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2619_2643 :
    ∀ n, 2619 ≤ n → n ≤ 2643 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2619
  · exact certified_n_2620
  · exact certified_n_2621
  · exact certified_n_2622
  · exact certified_n_2623
  · exact certified_n_2624
  · exact certified_n_2625
  · exact certified_n_2626
  · exact certified_n_2627
  · exact certified_n_2628
  · exact certified_n_2629
  · exact certified_n_2630
  · exact certified_n_2631
  · exact certified_n_2632
  · exact certified_n_2633
  · exact certified_n_2634
  · exact certified_n_2635
  · exact certified_n_2636
  · exact certified_n_2637
  · exact certified_n_2638
  · exact certified_n_2639
  · exact certified_n_2640
  · exact certified_n_2641
  · exact certified_n_2642
  · exact certified_n_2643

end PowerProducts
