import Mathlib.Tactic.IntervalCases
import Certs.N03625
import Certs.N03626
import Certs.N03627
import Certs.N03628
import Certs.N03629
import Certs.N03630
import Certs.N03631
import Certs.N03632
import Certs.N03633
import Certs.N03634
import Certs.N03635
import Certs.N03636
import Certs.N03637
import Certs.N03638
import Certs.N03639
import Certs.N03640
import Certs.N03641
import Certs.N03642
import Certs.N03643
import Certs.N03644
import Certs.N03645
import Certs.N03646
import Certs.N03647
import Certs.N03648
import Certs.N03649

/-! The range `[3625, 3649]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3625_3649 :
    ∀ n, 3625 ≤ n → n ≤ 3649 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3625
  · exact certified_n_3626
  · exact certified_n_3627
  · exact certified_n_3628
  · exact certified_n_3629
  · exact certified_n_3630
  · exact certified_n_3631
  · exact certified_n_3632
  · exact certified_n_3633
  · exact certified_n_3634
  · exact certified_n_3635
  · exact certified_n_3636
  · exact certified_n_3637
  · exact certified_n_3638
  · exact certified_n_3639
  · exact certified_n_3640
  · exact certified_n_3641
  · exact certified_n_3642
  · exact certified_n_3643
  · exact certified_n_3644
  · exact certified_n_3645
  · exact certified_n_3646
  · exact certified_n_3647
  · exact certified_n_3648
  · exact certified_n_3649

end PowerProducts
