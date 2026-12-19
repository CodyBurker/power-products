import Mathlib.Tactic.IntervalCases
import Certs.N03575
import Certs.N03576
import Certs.N03577
import Certs.N03578
import Certs.N03579
import Certs.N03580
import Certs.N03581
import Certs.N03582
import Certs.N03583
import Certs.N03584
import Certs.N03585
import Certs.N03586
import Certs.N03587
import Certs.N03588
import Certs.N03589
import Certs.N03590
import Certs.N03591
import Certs.N03592
import Certs.N03593
import Certs.N03594
import Certs.N03595
import Certs.N03596
import Certs.N03597
import Certs.N03598
import Certs.N03599

/-! The range `[3575, 3599]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3575_3599 :
    ∀ n, 3575 ≤ n → n ≤ 3599 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3575
  · exact certified_n_3576
  · exact certified_n_3577
  · exact certified_n_3578
  · exact certified_n_3579
  · exact certified_n_3580
  · exact certified_n_3581
  · exact certified_n_3582
  · exact certified_n_3583
  · exact certified_n_3584
  · exact certified_n_3585
  · exact certified_n_3586
  · exact certified_n_3587
  · exact certified_n_3588
  · exact certified_n_3589
  · exact certified_n_3590
  · exact certified_n_3591
  · exact certified_n_3592
  · exact certified_n_3593
  · exact certified_n_3594
  · exact certified_n_3595
  · exact certified_n_3596
  · exact certified_n_3597
  · exact certified_n_3598
  · exact certified_n_3599

end PowerProducts
