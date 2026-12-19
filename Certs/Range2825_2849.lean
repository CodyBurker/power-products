import Mathlib.Tactic.IntervalCases
import Certs.N02825
import Certs.N02826
import Certs.N02827
import Certs.N02828
import Certs.N02829
import Certs.N02830
import Certs.N02831
import Certs.N02832
import Certs.N02833
import Certs.N02834
import Certs.N02835
import Certs.N02836
import Certs.N02837
import Certs.N02838
import Certs.N02839
import Certs.N02840
import Certs.N02841
import Certs.N02842
import Certs.N02843
import Certs.N02844
import Certs.N02845
import Certs.N02846
import Certs.N02847
import Certs.N02848
import Certs.N02849

/-! The range `[2825, 2849]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2825_2849 :
    ∀ n, 2825 ≤ n → n ≤ 2849 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2825
  · exact certified_n_2826
  · exact certified_n_2827
  · exact certified_n_2828
  · exact certified_n_2829
  · exact certified_n_2830
  · exact certified_n_2831
  · exact certified_n_2832
  · exact certified_n_2833
  · exact certified_n_2834
  · exact certified_n_2835
  · exact certified_n_2836
  · exact certified_n_2837
  · exact certified_n_2838
  · exact certified_n_2839
  · exact certified_n_2840
  · exact certified_n_2841
  · exact certified_n_2842
  · exact certified_n_2843
  · exact certified_n_2844
  · exact certified_n_2845
  · exact certified_n_2846
  · exact certified_n_2847
  · exact certified_n_2848
  · exact certified_n_2849

end PowerProducts
