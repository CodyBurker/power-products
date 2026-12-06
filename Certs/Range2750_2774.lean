import Mathlib.Tactic.IntervalCases
import Certs.N02750
import Certs.N02751
import Certs.N02752
import Certs.N02753
import Certs.N02754
import Certs.N02755
import Certs.N02756
import Certs.N02757
import Certs.N02758
import Certs.N02759
import Certs.N02760
import Certs.N02761
import Certs.N02762
import Certs.N02763
import Certs.N02764
import Certs.N02765
import Certs.N02766
import Certs.N02767
import Certs.N02768
import Certs.N02769
import Certs.N02770
import Certs.N02771
import Certs.N02772
import Certs.N02773
import Certs.N02774

/-! The range `[2750, 2774]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2750_2774 :
    ∀ n, 2750 ≤ n → n ≤ 2774 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2750
  · exact certified_n_2751
  · exact certified_n_2752
  · exact certified_n_2753
  · exact certified_n_2754
  · exact certified_n_2755
  · exact certified_n_2756
  · exact certified_n_2757
  · exact certified_n_2758
  · exact certified_n_2759
  · exact certified_n_2760
  · exact certified_n_2761
  · exact certified_n_2762
  · exact certified_n_2763
  · exact certified_n_2764
  · exact certified_n_2765
  · exact certified_n_2766
  · exact certified_n_2767
  · exact certified_n_2768
  · exact certified_n_2769
  · exact certified_n_2770
  · exact certified_n_2771
  · exact certified_n_2772
  · exact certified_n_2773
  · exact certified_n_2774

end PowerProducts
