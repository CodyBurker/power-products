import Mathlib.Tactic.IntervalCases
import Certs.N03500
import Certs.N03501
import Certs.N03502
import Certs.N03503
import Certs.N03504
import Certs.N03505
import Certs.N03506
import Certs.N03507
import Certs.N03508
import Certs.N03509
import Certs.N03510
import Certs.N03511
import Certs.N03512
import Certs.N03513
import Certs.N03514
import Certs.N03515
import Certs.N03516
import Certs.N03517
import Certs.N03518
import Certs.N03519
import Certs.N03520
import Certs.N03521
import Certs.N03522
import Certs.N03523
import Certs.N03524

/-! The range `[3500, 3524]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3500_3524 :
    ∀ n, 3500 ≤ n → n ≤ 3524 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3500
  · exact certified_n_3501
  · exact certified_n_3502
  · exact certified_n_3503
  · exact certified_n_3504
  · exact certified_n_3505
  · exact certified_n_3506
  · exact certified_n_3507
  · exact certified_n_3508
  · exact certified_n_3509
  · exact certified_n_3510
  · exact certified_n_3511
  · exact certified_n_3512
  · exact certified_n_3513
  · exact certified_n_3514
  · exact certified_n_3515
  · exact certified_n_3516
  · exact certified_n_3517
  · exact certified_n_3518
  · exact certified_n_3519
  · exact certified_n_3520
  · exact certified_n_3521
  · exact certified_n_3522
  · exact certified_n_3523
  · exact certified_n_3524

end PowerProducts
