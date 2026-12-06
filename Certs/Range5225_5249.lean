import Mathlib.Tactic.IntervalCases
import Certs.N05225
import Certs.N05226
import Certs.N05227
import Certs.N05228
import Certs.N05229
import Certs.N05230
import Certs.N05231
import Certs.N05232
import Certs.N05233
import Certs.N05234
import Certs.N05235
import Certs.N05236
import Certs.N05237
import Certs.N05238
import Certs.N05239
import Certs.N05240
import Certs.N05241
import Certs.N05242
import Certs.N05243
import Certs.N05244
import Certs.N05245
import Certs.N05246
import Certs.N05247
import Certs.N05248
import Certs.N05249

/-! The range `[5225, 5249]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5225_5249 :
    ∀ n, 5225 ≤ n → n ≤ 5249 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5225
  · exact certified_n_5226
  · exact certified_n_5227
  · exact certified_n_5228
  · exact certified_n_5229
  · exact certified_n_5230
  · exact certified_n_5231
  · exact certified_n_5232
  · exact certified_n_5233
  · exact certified_n_5234
  · exact certified_n_5235
  · exact certified_n_5236
  · exact certified_n_5237
  · exact certified_n_5238
  · exact certified_n_5239
  · exact certified_n_5240
  · exact certified_n_5241
  · exact certified_n_5242
  · exact certified_n_5243
  · exact certified_n_5244
  · exact certified_n_5245
  · exact certified_n_5246
  · exact certified_n_5247
  · exact certified_n_5248
  · exact certified_n_5249

end PowerProducts
