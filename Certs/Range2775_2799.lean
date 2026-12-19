import Mathlib.Tactic.IntervalCases
import Certs.N02775
import Certs.N02776
import Certs.N02777
import Certs.N02778
import Certs.N02779
import Certs.N02780
import Certs.N02781
import Certs.N02782
import Certs.N02783
import Certs.N02784
import Certs.N02785
import Certs.N02786
import Certs.N02787
import Certs.N02788
import Certs.N02789
import Certs.N02790
import Certs.N02791
import Certs.N02792
import Certs.N02793
import Certs.N02794
import Certs.N02795
import Certs.N02796
import Certs.N02797
import Certs.N02798
import Certs.N02799

/-! The range `[2775, 2799]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2775_2799 :
    ∀ n, 2775 ≤ n → n ≤ 2799 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2775
  · exact certified_n_2776
  · exact certified_n_2777
  · exact certified_n_2778
  · exact certified_n_2779
  · exact certified_n_2780
  · exact certified_n_2781
  · exact certified_n_2782
  · exact certified_n_2783
  · exact certified_n_2784
  · exact certified_n_2785
  · exact certified_n_2786
  · exact certified_n_2787
  · exact certified_n_2788
  · exact certified_n_2789
  · exact certified_n_2790
  · exact certified_n_2791
  · exact certified_n_2792
  · exact certified_n_2793
  · exact certified_n_2794
  · exact certified_n_2795
  · exact certified_n_2796
  · exact certified_n_2797
  · exact certified_n_2798
  · exact certified_n_2799

end PowerProducts
