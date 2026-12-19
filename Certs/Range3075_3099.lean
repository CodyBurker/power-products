import Mathlib.Tactic.IntervalCases
import Certs.N03075
import Certs.N03076
import Certs.N03077
import Certs.N03078
import Certs.N03079
import Certs.N03080
import Certs.N03081
import Certs.N03082
import Certs.N03083
import Certs.N03084
import Certs.N03085
import Certs.N03086
import Certs.N03087
import Certs.N03088
import Certs.N03089
import Certs.N03090
import Certs.N03091
import Certs.N03092
import Certs.N03093
import Certs.N03094
import Certs.N03095
import Certs.N03096
import Certs.N03097
import Certs.N03098
import Certs.N03099

/-! The range `[3075, 3099]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3075_3099 :
    ∀ n, 3075 ≤ n → n ≤ 3099 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3075
  · exact certified_n_3076
  · exact certified_n_3077
  · exact certified_n_3078
  · exact certified_n_3079
  · exact certified_n_3080
  · exact certified_n_3081
  · exact certified_n_3082
  · exact certified_n_3083
  · exact certified_n_3084
  · exact certified_n_3085
  · exact certified_n_3086
  · exact certified_n_3087
  · exact certified_n_3088
  · exact certified_n_3089
  · exact certified_n_3090
  · exact certified_n_3091
  · exact certified_n_3092
  · exact certified_n_3093
  · exact certified_n_3094
  · exact certified_n_3095
  · exact certified_n_3096
  · exact certified_n_3097
  · exact certified_n_3098
  · exact certified_n_3099

end PowerProducts
