import Mathlib.Tactic.IntervalCases
import Certs.N03050
import Certs.N03051
import Certs.N03052
import Certs.N03053
import Certs.N03054
import Certs.N03055
import Certs.N03056
import Certs.N03057
import Certs.N03058
import Certs.N03059
import Certs.N03060
import Certs.N03061
import Certs.N03062
import Certs.N03063
import Certs.N03064
import Certs.N03065
import Certs.N03066
import Certs.N03067
import Certs.N03068
import Certs.N03069
import Certs.N03070
import Certs.N03071
import Certs.N03072
import Certs.N03073
import Certs.N03074

/-! The range `[3050, 3074]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3050_3074 :
    ∀ n, 3050 ≤ n → n ≤ 3074 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3050
  · exact certified_n_3051
  · exact certified_n_3052
  · exact certified_n_3053
  · exact certified_n_3054
  · exact certified_n_3055
  · exact certified_n_3056
  · exact certified_n_3057
  · exact certified_n_3058
  · exact certified_n_3059
  · exact certified_n_3060
  · exact certified_n_3061
  · exact certified_n_3062
  · exact certified_n_3063
  · exact certified_n_3064
  · exact certified_n_3065
  · exact certified_n_3066
  · exact certified_n_3067
  · exact certified_n_3068
  · exact certified_n_3069
  · exact certified_n_3070
  · exact certified_n_3071
  · exact certified_n_3072
  · exact certified_n_3073
  · exact certified_n_3074

end PowerProducts
