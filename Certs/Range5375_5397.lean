import Mathlib.Tactic.IntervalCases
import Certs.N05375
import Certs.N05376
import Certs.N05377
import Certs.N05378
import Certs.N05379
import Certs.N05380
import Certs.N05381
import Certs.N05382
import Certs.N05383
import Certs.N05384
import Certs.N05385
import Certs.N05386
import Certs.N05387
import Certs.N05388
import Certs.N05389
import Certs.N05390
import Certs.N05391
import Certs.N05392
import Certs.N05393
import Certs.N05394
import Certs.N05395
import Certs.N05396
import Certs.N05397

/-! The range `[5375, 5397]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5375_5397 :
    ∀ n, 5375 ≤ n → n ≤ 5397 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5375
  · exact certified_n_5376
  · exact certified_n_5377
  · exact certified_n_5378
  · exact certified_n_5379
  · exact certified_n_5380
  · exact certified_n_5381
  · exact certified_n_5382
  · exact certified_n_5383
  · exact certified_n_5384
  · exact certified_n_5385
  · exact certified_n_5386
  · exact certified_n_5387
  · exact certified_n_5388
  · exact certified_n_5389
  · exact certified_n_5390
  · exact certified_n_5391
  · exact certified_n_5392
  · exact certified_n_5393
  · exact certified_n_5394
  · exact certified_n_5395
  · exact certified_n_5396
  · exact certified_n_5397

end PowerProducts
