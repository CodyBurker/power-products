import Mathlib.Tactic.IntervalCases
import Certs.N05300
import Certs.N05301
import Certs.N05302
import Certs.N05303
import Certs.N05304
import Certs.N05305
import Certs.N05306
import Certs.N05307
import Certs.N05308
import Certs.N05309
import Certs.N05310
import Certs.N05311
import Certs.N05312
import Certs.N05313
import Certs.N05314
import Certs.N05315
import Certs.N05316
import Certs.N05317
import Certs.N05318
import Certs.N05319
import Certs.N05320
import Certs.N05321
import Certs.N05322
import Certs.N05323
import Certs.N05324

/-! The range `[5300, 5324]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5300_5324 :
    ∀ n, 5300 ≤ n → n ≤ 5324 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5300
  · exact certified_n_5301
  · exact certified_n_5302
  · exact certified_n_5303
  · exact certified_n_5304
  · exact certified_n_5305
  · exact certified_n_5306
  · exact certified_n_5307
  · exact certified_n_5308
  · exact certified_n_5309
  · exact certified_n_5310
  · exact certified_n_5311
  · exact certified_n_5312
  · exact certified_n_5313
  · exact certified_n_5314
  · exact certified_n_5315
  · exact certified_n_5316
  · exact certified_n_5317
  · exact certified_n_5318
  · exact certified_n_5319
  · exact certified_n_5320
  · exact certified_n_5321
  · exact certified_n_5322
  · exact certified_n_5323
  · exact certified_n_5324

end PowerProducts
