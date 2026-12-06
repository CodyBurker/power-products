import Mathlib.Tactic.IntervalCases
import Certs.N05150
import Certs.N05151
import Certs.N05152
import Certs.N05153
import Certs.N05154
import Certs.N05155
import Certs.N05156
import Certs.N05157
import Certs.N05158
import Certs.N05159
import Certs.N05160
import Certs.N05161
import Certs.N05162
import Certs.N05163
import Certs.N05164
import Certs.N05165
import Certs.N05166
import Certs.N05167
import Certs.N05168
import Certs.N05169
import Certs.N05170
import Certs.N05171
import Certs.N05172
import Certs.N05173
import Certs.N05174

/-! The range `[5150, 5174]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5150_5174 :
    ∀ n, 5150 ≤ n → n ≤ 5174 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5150
  · exact certified_n_5151
  · exact certified_n_5152
  · exact certified_n_5153
  · exact certified_n_5154
  · exact certified_n_5155
  · exact certified_n_5156
  · exact certified_n_5157
  · exact certified_n_5158
  · exact certified_n_5159
  · exact certified_n_5160
  · exact certified_n_5161
  · exact certified_n_5162
  · exact certified_n_5163
  · exact certified_n_5164
  · exact certified_n_5165
  · exact certified_n_5166
  · exact certified_n_5167
  · exact certified_n_5168
  · exact certified_n_5169
  · exact certified_n_5170
  · exact certified_n_5171
  · exact certified_n_5172
  · exact certified_n_5173
  · exact certified_n_5174

end PowerProducts
