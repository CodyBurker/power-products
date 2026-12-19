import Mathlib.Tactic.IntervalCases
import Certs.N03475
import Certs.N03476
import Certs.N03477
import Certs.N03478
import Certs.N03479
import Certs.N03480
import Certs.N03481
import Certs.N03482
import Certs.N03483
import Certs.N03484
import Certs.N03485
import Certs.N03486
import Certs.N03487
import Certs.N03488
import Certs.N03489
import Certs.N03490
import Certs.N03491
import Certs.N03492
import Certs.N03493
import Certs.N03494
import Certs.N03495
import Certs.N03496
import Certs.N03497
import Certs.N03498
import Certs.N03499

/-! The range `[3475, 3499]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3475_3499 :
    ∀ n, 3475 ≤ n → n ≤ 3499 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3475
  · exact certified_n_3476
  · exact certified_n_3477
  · exact certified_n_3478
  · exact certified_n_3479
  · exact certified_n_3480
  · exact certified_n_3481
  · exact certified_n_3482
  · exact certified_n_3483
  · exact certified_n_3484
  · exact certified_n_3485
  · exact certified_n_3486
  · exact certified_n_3487
  · exact certified_n_3488
  · exact certified_n_3489
  · exact certified_n_3490
  · exact certified_n_3491
  · exact certified_n_3492
  · exact certified_n_3493
  · exact certified_n_3494
  · exact certified_n_3495
  · exact certified_n_3496
  · exact certified_n_3497
  · exact certified_n_3498
  · exact certified_n_3499

end PowerProducts
