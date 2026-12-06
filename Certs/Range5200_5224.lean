import Mathlib.Tactic.IntervalCases
import Certs.N05200
import Certs.N05201
import Certs.N05202
import Certs.N05203
import Certs.N05204
import Certs.N05205
import Certs.N05206
import Certs.N05207
import Certs.N05208
import Certs.N05209
import Certs.N05210
import Certs.N05211
import Certs.N05212
import Certs.N05213
import Certs.N05214
import Certs.N05215
import Certs.N05216
import Certs.N05217
import Certs.N05218
import Certs.N05219
import Certs.N05220
import Certs.N05221
import Certs.N05222
import Certs.N05223
import Certs.N05224

/-! The range `[5200, 5224]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5200_5224 :
    ∀ n, 5200 ≤ n → n ≤ 5224 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5200
  · exact certified_n_5201
  · exact certified_n_5202
  · exact certified_n_5203
  · exact certified_n_5204
  · exact certified_n_5205
  · exact certified_n_5206
  · exact certified_n_5207
  · exact certified_n_5208
  · exact certified_n_5209
  · exact certified_n_5210
  · exact certified_n_5211
  · exact certified_n_5212
  · exact certified_n_5213
  · exact certified_n_5214
  · exact certified_n_5215
  · exact certified_n_5216
  · exact certified_n_5217
  · exact certified_n_5218
  · exact certified_n_5219
  · exact certified_n_5220
  · exact certified_n_5221
  · exact certified_n_5222
  · exact certified_n_5223
  · exact certified_n_5224

end PowerProducts
