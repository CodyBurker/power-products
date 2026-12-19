import Mathlib.Tactic.IntervalCases
import Certs.N03175
import Certs.N03176
import Certs.N03177
import Certs.N03178
import Certs.N03179
import Certs.N03180
import Certs.N03181
import Certs.N03182
import Certs.N03183
import Certs.N03184
import Certs.N03185
import Certs.N03186
import Certs.N03187
import Certs.N03188
import Certs.N03189
import Certs.N03190
import Certs.N03191
import Certs.N03192
import Certs.N03193
import Certs.N03194
import Certs.N03195
import Certs.N03196
import Certs.N03197
import Certs.N03198
import Certs.N03199

/-! The range `[3175, 3199]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3175_3199 :
    ∀ n, 3175 ≤ n → n ≤ 3199 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3175
  · exact certified_n_3176
  · exact certified_n_3177
  · exact certified_n_3178
  · exact certified_n_3179
  · exact certified_n_3180
  · exact certified_n_3181
  · exact certified_n_3182
  · exact certified_n_3183
  · exact certified_n_3184
  · exact certified_n_3185
  · exact certified_n_3186
  · exact certified_n_3187
  · exact certified_n_3188
  · exact certified_n_3189
  · exact certified_n_3190
  · exact certified_n_3191
  · exact certified_n_3192
  · exact certified_n_3193
  · exact certified_n_3194
  · exact certified_n_3195
  · exact certified_n_3196
  · exact certified_n_3197
  · exact certified_n_3198
  · exact certified_n_3199

end PowerProducts
