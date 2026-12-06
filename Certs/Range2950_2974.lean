import Mathlib.Tactic.IntervalCases
import Certs.N02950
import Certs.N02951
import Certs.N02952
import Certs.N02953
import Certs.N02954
import Certs.N02955
import Certs.N02956
import Certs.N02957
import Certs.N02958
import Certs.N02959
import Certs.N02960
import Certs.N02961
import Certs.N02962
import Certs.N02963
import Certs.N02964
import Certs.N02965
import Certs.N02966
import Certs.N02967
import Certs.N02968
import Certs.N02969
import Certs.N02970
import Certs.N02971
import Certs.N02972
import Certs.N02973
import Certs.N02974

/-! The range `[2950, 2974]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2950_2974 :
    ∀ n, 2950 ≤ n → n ≤ 2974 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2950
  · exact certified_n_2951
  · exact certified_n_2952
  · exact certified_n_2953
  · exact certified_n_2954
  · exact certified_n_2955
  · exact certified_n_2956
  · exact certified_n_2957
  · exact certified_n_2958
  · exact certified_n_2959
  · exact certified_n_2960
  · exact certified_n_2961
  · exact certified_n_2962
  · exact certified_n_2963
  · exact certified_n_2964
  · exact certified_n_2965
  · exact certified_n_2966
  · exact certified_n_2967
  · exact certified_n_2968
  · exact certified_n_2969
  · exact certified_n_2970
  · exact certified_n_2971
  · exact certified_n_2972
  · exact certified_n_2973
  · exact certified_n_2974

end PowerProducts
