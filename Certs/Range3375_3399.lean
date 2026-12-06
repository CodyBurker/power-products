import Mathlib.Tactic.IntervalCases
import Certs.N03375
import Certs.N03376
import Certs.N03377
import Certs.N03378
import Certs.N03379
import Certs.N03380
import Certs.N03381
import Certs.N03382
import Certs.N03383
import Certs.N03384
import Certs.N03385
import Certs.N03386
import Certs.N03387
import Certs.N03388
import Certs.N03389
import Certs.N03390
import Certs.N03391
import Certs.N03392
import Certs.N03393
import Certs.N03394
import Certs.N03395
import Certs.N03396
import Certs.N03397
import Certs.N03398
import Certs.N03399

/-! The range `[3375, 3399]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3375_3399 :
    ∀ n, 3375 ≤ n → n ≤ 3399 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3375
  · exact certified_n_3376
  · exact certified_n_3377
  · exact certified_n_3378
  · exact certified_n_3379
  · exact certified_n_3380
  · exact certified_n_3381
  · exact certified_n_3382
  · exact certified_n_3383
  · exact certified_n_3384
  · exact certified_n_3385
  · exact certified_n_3386
  · exact certified_n_3387
  · exact certified_n_3388
  · exact certified_n_3389
  · exact certified_n_3390
  · exact certified_n_3391
  · exact certified_n_3392
  · exact certified_n_3393
  · exact certified_n_3394
  · exact certified_n_3395
  · exact certified_n_3396
  · exact certified_n_3397
  · exact certified_n_3398
  · exact certified_n_3399

end PowerProducts
