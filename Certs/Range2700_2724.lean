import Mathlib.Tactic.IntervalCases
import Certs.N02700
import Certs.N02701
import Certs.N02702
import Certs.N02703
import Certs.N02704
import Certs.N02705
import Certs.N02706
import Certs.N02707
import Certs.N02708
import Certs.N02709
import Certs.N02710
import Certs.N02711
import Certs.N02712
import Certs.N02713
import Certs.N02714
import Certs.N02715
import Certs.N02716
import Certs.N02717
import Certs.N02718
import Certs.N02719
import Certs.N02720
import Certs.N02721
import Certs.N02722
import Certs.N02723
import Certs.N02724

/-! The range `[2700, 2724]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2700_2724 :
    ∀ n, 2700 ≤ n → n ≤ 2724 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2700
  · exact certified_n_2701
  · exact certified_n_2702
  · exact certified_n_2703
  · exact certified_n_2704
  · exact certified_n_2705
  · exact certified_n_2706
  · exact certified_n_2707
  · exact certified_n_2708
  · exact certified_n_2709
  · exact certified_n_2710
  · exact certified_n_2711
  · exact certified_n_2712
  · exact certified_n_2713
  · exact certified_n_2714
  · exact certified_n_2715
  · exact certified_n_2716
  · exact certified_n_2717
  · exact certified_n_2718
  · exact certified_n_2719
  · exact certified_n_2720
  · exact certified_n_2721
  · exact certified_n_2722
  · exact certified_n_2723
  · exact certified_n_2724

end PowerProducts
