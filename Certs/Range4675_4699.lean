import Mathlib.Tactic.IntervalCases
import Certs.N04675
import Certs.N04676
import Certs.N04677
import Certs.N04678
import Certs.N04679
import Certs.N04680
import Certs.N04681
import Certs.N04682
import Certs.N04683
import Certs.N04684
import Certs.N04685
import Certs.N04686
import Certs.N04687
import Certs.N04688
import Certs.N04689
import Certs.N04690
import Certs.N04691
import Certs.N04692
import Certs.N04693
import Certs.N04694
import Certs.N04695
import Certs.N04696
import Certs.N04697
import Certs.N04698
import Certs.N04699

/-! The range `[4675, 4699]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4675_4699 :
    ∀ n, 4675 ≤ n → n ≤ 4699 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4675
  · exact certified_n_4676
  · exact certified_n_4677
  · exact certified_n_4678
  · exact certified_n_4679
  · exact certified_n_4680
  · exact certified_n_4681
  · exact certified_n_4682
  · exact certified_n_4683
  · exact certified_n_4684
  · exact certified_n_4685
  · exact certified_n_4686
  · exact certified_n_4687
  · exact certified_n_4688
  · exact certified_n_4689
  · exact certified_n_4690
  · exact certified_n_4691
  · exact certified_n_4692
  · exact certified_n_4693
  · exact certified_n_4694
  · exact certified_n_4695
  · exact certified_n_4696
  · exact certified_n_4697
  · exact certified_n_4698
  · exact certified_n_4699

end PowerProducts
