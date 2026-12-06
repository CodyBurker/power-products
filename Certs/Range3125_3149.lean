import Mathlib.Tactic.IntervalCases
import Certs.N03125
import Certs.N03126
import Certs.N03127
import Certs.N03128
import Certs.N03129
import Certs.N03130
import Certs.N03131
import Certs.N03132
import Certs.N03133
import Certs.N03134
import Certs.N03135
import Certs.N03136
import Certs.N03137
import Certs.N03138
import Certs.N03139
import Certs.N03140
import Certs.N03141
import Certs.N03142
import Certs.N03143
import Certs.N03144
import Certs.N03145
import Certs.N03146
import Certs.N03147
import Certs.N03148
import Certs.N03149

/-! The range `[3125, 3149]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3125_3149 :
    ∀ n, 3125 ≤ n → n ≤ 3149 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3125
  · exact certified_n_3126
  · exact certified_n_3127
  · exact certified_n_3128
  · exact certified_n_3129
  · exact certified_n_3130
  · exact certified_n_3131
  · exact certified_n_3132
  · exact certified_n_3133
  · exact certified_n_3134
  · exact certified_n_3135
  · exact certified_n_3136
  · exact certified_n_3137
  · exact certified_n_3138
  · exact certified_n_3139
  · exact certified_n_3140
  · exact certified_n_3141
  · exact certified_n_3142
  · exact certified_n_3143
  · exact certified_n_3144
  · exact certified_n_3145
  · exact certified_n_3146
  · exact certified_n_3147
  · exact certified_n_3148
  · exact certified_n_3149

end PowerProducts
