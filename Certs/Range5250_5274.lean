import Mathlib.Tactic.IntervalCases
import Certs.N05250
import Certs.N05251
import Certs.N05252
import Certs.N05253
import Certs.N05254
import Certs.N05255
import Certs.N05256
import Certs.N05257
import Certs.N05258
import Certs.N05259
import Certs.N05260
import Certs.N05261
import Certs.N05262
import Certs.N05263
import Certs.N05264
import Certs.N05265
import Certs.N05266
import Certs.N05267
import Certs.N05268
import Certs.N05269
import Certs.N05270
import Certs.N05271
import Certs.N05272
import Certs.N05273
import Certs.N05274

/-! The range `[5250, 5274]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5250_5274 :
    ∀ n, 5250 ≤ n → n ≤ 5274 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5250
  · exact certified_n_5251
  · exact certified_n_5252
  · exact certified_n_5253
  · exact certified_n_5254
  · exact certified_n_5255
  · exact certified_n_5256
  · exact certified_n_5257
  · exact certified_n_5258
  · exact certified_n_5259
  · exact certified_n_5260
  · exact certified_n_5261
  · exact certified_n_5262
  · exact certified_n_5263
  · exact certified_n_5264
  · exact certified_n_5265
  · exact certified_n_5266
  · exact certified_n_5267
  · exact certified_n_5268
  · exact certified_n_5269
  · exact certified_n_5270
  · exact certified_n_5271
  · exact certified_n_5272
  · exact certified_n_5273
  · exact certified_n_5274

end PowerProducts
