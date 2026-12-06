import Mathlib.Tactic.IntervalCases
import Certs.N02644
import Certs.N02645
import Certs.N02646
import Certs.N02647
import Certs.N02648
import Certs.N02649
import Certs.N02650
import Certs.N02651
import Certs.N02652
import Certs.N02653
import Certs.N02654
import Certs.N02655
import Certs.N02656
import Certs.N02657
import Certs.N02658
import Certs.N02659
import Certs.N02660
import Certs.N02661
import Certs.N02662
import Certs.N02663
import Certs.N02664
import Certs.N02665
import Certs.N02666
import Certs.N02667
import Certs.N02668

/-! The range `[2644, 2668]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2644_2668 :
    ∀ n, 2644 ≤ n → n ≤ 2668 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2644
  · exact certified_n_2645
  · exact certified_n_2646
  · exact certified_n_2647
  · exact certified_n_2648
  · exact certified_n_2649
  · exact certified_n_2650
  · exact certified_n_2651
  · exact certified_n_2652
  · exact certified_n_2653
  · exact certified_n_2654
  · exact certified_n_2655
  · exact certified_n_2656
  · exact certified_n_2657
  · exact certified_n_2658
  · exact certified_n_2659
  · exact certified_n_2660
  · exact certified_n_2661
  · exact certified_n_2662
  · exact certified_n_2663
  · exact certified_n_2664
  · exact certified_n_2665
  · exact certified_n_2666
  · exact certified_n_2667
  · exact certified_n_2668

end PowerProducts
