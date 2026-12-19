import Mathlib.Tactic.IntervalCases
import Certs.N04625
import Certs.N04626
import Certs.N04627
import Certs.N04628
import Certs.N04629
import Certs.N04630
import Certs.N04631
import Certs.N04632
import Certs.N04633
import Certs.N04634
import Certs.N04635
import Certs.N04636
import Certs.N04637
import Certs.N04638
import Certs.N04639
import Certs.N04640
import Certs.N04641
import Certs.N04642
import Certs.N04643
import Certs.N04644
import Certs.N04645
import Certs.N04646
import Certs.N04647
import Certs.N04648
import Certs.N04649

/-! The range `[4625, 4649]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4625_4649 :
    ∀ n, 4625 ≤ n → n ≤ 4649 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4625
  · exact certified_n_4626
  · exact certified_n_4627
  · exact certified_n_4628
  · exact certified_n_4629
  · exact certified_n_4630
  · exact certified_n_4631
  · exact certified_n_4632
  · exact certified_n_4633
  · exact certified_n_4634
  · exact certified_n_4635
  · exact certified_n_4636
  · exact certified_n_4637
  · exact certified_n_4638
  · exact certified_n_4639
  · exact certified_n_4640
  · exact certified_n_4641
  · exact certified_n_4642
  · exact certified_n_4643
  · exact certified_n_4644
  · exact certified_n_4645
  · exact certified_n_4646
  · exact certified_n_4647
  · exact certified_n_4648
  · exact certified_n_4649

end PowerProducts
