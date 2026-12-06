import Mathlib.Tactic.IntervalCases
import Certs.N02800
import Certs.N02801
import Certs.N02802
import Certs.N02803
import Certs.N02804
import Certs.N02805
import Certs.N02806
import Certs.N02807
import Certs.N02808
import Certs.N02809
import Certs.N02810
import Certs.N02811
import Certs.N02812
import Certs.N02813
import Certs.N02814
import Certs.N02815
import Certs.N02816
import Certs.N02817
import Certs.N02818
import Certs.N02819
import Certs.N02820
import Certs.N02821
import Certs.N02822
import Certs.N02823
import Certs.N02824

/-! The range `[2800, 2824]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2800_2824 :
    ∀ n, 2800 ≤ n → n ≤ 2824 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2800
  · exact certified_n_2801
  · exact certified_n_2802
  · exact certified_n_2803
  · exact certified_n_2804
  · exact certified_n_2805
  · exact certified_n_2806
  · exact certified_n_2807
  · exact certified_n_2808
  · exact certified_n_2809
  · exact certified_n_2810
  · exact certified_n_2811
  · exact certified_n_2812
  · exact certified_n_2813
  · exact certified_n_2814
  · exact certified_n_2815
  · exact certified_n_2816
  · exact certified_n_2817
  · exact certified_n_2818
  · exact certified_n_2819
  · exact certified_n_2820
  · exact certified_n_2821
  · exact certified_n_2822
  · exact certified_n_2823
  · exact certified_n_2824

end PowerProducts
