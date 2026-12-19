import Mathlib.Tactic.IntervalCases
import Certs.N02925
import Certs.N02926
import Certs.N02927
import Certs.N02928
import Certs.N02929
import Certs.N02930
import Certs.N02931
import Certs.N02932
import Certs.N02933
import Certs.N02934
import Certs.N02935
import Certs.N02936
import Certs.N02937
import Certs.N02938
import Certs.N02939
import Certs.N02940
import Certs.N02941
import Certs.N02942
import Certs.N02943
import Certs.N02944
import Certs.N02945
import Certs.N02946
import Certs.N02947
import Certs.N02948
import Certs.N02949

/-! The range `[2925, 2949]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2925_2949 :
    ∀ n, 2925 ≤ n → n ≤ 2949 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2925
  · exact certified_n_2926
  · exact certified_n_2927
  · exact certified_n_2928
  · exact certified_n_2929
  · exact certified_n_2930
  · exact certified_n_2931
  · exact certified_n_2932
  · exact certified_n_2933
  · exact certified_n_2934
  · exact certified_n_2935
  · exact certified_n_2936
  · exact certified_n_2937
  · exact certified_n_2938
  · exact certified_n_2939
  · exact certified_n_2940
  · exact certified_n_2941
  · exact certified_n_2942
  · exact certified_n_2943
  · exact certified_n_2944
  · exact certified_n_2945
  · exact certified_n_2946
  · exact certified_n_2947
  · exact certified_n_2948
  · exact certified_n_2949

end PowerProducts
