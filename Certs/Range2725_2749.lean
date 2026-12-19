import Mathlib.Tactic.IntervalCases
import Certs.N02725
import Certs.N02726
import Certs.N02727
import Certs.N02728
import Certs.N02729
import Certs.N02730
import Certs.N02731
import Certs.N02732
import Certs.N02733
import Certs.N02734
import Certs.N02735
import Certs.N02736
import Certs.N02737
import Certs.N02738
import Certs.N02739
import Certs.N02740
import Certs.N02741
import Certs.N02742
import Certs.N02743
import Certs.N02744
import Certs.N02745
import Certs.N02746
import Certs.N02747
import Certs.N02748
import Certs.N02749

/-! The range `[2725, 2749]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2725_2749 :
    ∀ n, 2725 ≤ n → n ≤ 2749 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2725
  · exact certified_n_2726
  · exact certified_n_2727
  · exact certified_n_2728
  · exact certified_n_2729
  · exact certified_n_2730
  · exact certified_n_2731
  · exact certified_n_2732
  · exact certified_n_2733
  · exact certified_n_2734
  · exact certified_n_2735
  · exact certified_n_2736
  · exact certified_n_2737
  · exact certified_n_2738
  · exact certified_n_2739
  · exact certified_n_2740
  · exact certified_n_2741
  · exact certified_n_2742
  · exact certified_n_2743
  · exact certified_n_2744
  · exact certified_n_2745
  · exact certified_n_2746
  · exact certified_n_2747
  · exact certified_n_2748
  · exact certified_n_2749

end PowerProducts
