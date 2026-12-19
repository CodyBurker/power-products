import Mathlib.Tactic.IntervalCases
import Certs.N05175
import Certs.N05176
import Certs.N05177
import Certs.N05178
import Certs.N05179
import Certs.N05180
import Certs.N05181
import Certs.N05182
import Certs.N05183
import Certs.N05184
import Certs.N05185
import Certs.N05186
import Certs.N05187
import Certs.N05188
import Certs.N05189
import Certs.N05190
import Certs.N05191
import Certs.N05192
import Certs.N05193
import Certs.N05194
import Certs.N05195
import Certs.N05196
import Certs.N05197
import Certs.N05198
import Certs.N05199

/-! The range `[5175, 5199]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5175_5199 :
    ∀ n, 5175 ≤ n → n ≤ 5199 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5175
  · exact certified_n_5176
  · exact certified_n_5177
  · exact certified_n_5178
  · exact certified_n_5179
  · exact certified_n_5180
  · exact certified_n_5181
  · exact certified_n_5182
  · exact certified_n_5183
  · exact certified_n_5184
  · exact certified_n_5185
  · exact certified_n_5186
  · exact certified_n_5187
  · exact certified_n_5188
  · exact certified_n_5189
  · exact certified_n_5190
  · exact certified_n_5191
  · exact certified_n_5192
  · exact certified_n_5193
  · exact certified_n_5194
  · exact certified_n_5195
  · exact certified_n_5196
  · exact certified_n_5197
  · exact certified_n_5198
  · exact certified_n_5199

end PowerProducts
