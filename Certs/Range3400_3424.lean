import Mathlib.Tactic.IntervalCases
import Certs.N03400
import Certs.N03401
import Certs.N03402
import Certs.N03403
import Certs.N03404
import Certs.N03405
import Certs.N03406
import Certs.N03407
import Certs.N03408
import Certs.N03409
import Certs.N03410
import Certs.N03411
import Certs.N03412
import Certs.N03413
import Certs.N03414
import Certs.N03415
import Certs.N03416
import Certs.N03417
import Certs.N03418
import Certs.N03419
import Certs.N03420
import Certs.N03421
import Certs.N03422
import Certs.N03423
import Certs.N03424

/-! The range `[3400, 3424]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3400_3424 :
    ∀ n, 3400 ≤ n → n ≤ 3424 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3400
  · exact certified_n_3401
  · exact certified_n_3402
  · exact certified_n_3403
  · exact certified_n_3404
  · exact certified_n_3405
  · exact certified_n_3406
  · exact certified_n_3407
  · exact certified_n_3408
  · exact certified_n_3409
  · exact certified_n_3410
  · exact certified_n_3411
  · exact certified_n_3412
  · exact certified_n_3413
  · exact certified_n_3414
  · exact certified_n_3415
  · exact certified_n_3416
  · exact certified_n_3417
  · exact certified_n_3418
  · exact certified_n_3419
  · exact certified_n_3420
  · exact certified_n_3421
  · exact certified_n_3422
  · exact certified_n_3423
  · exact certified_n_3424

end PowerProducts
