import Mathlib.Tactic.IntervalCases
import Certs.N04750
import Certs.N04751
import Certs.N04752
import Certs.N04753
import Certs.N04754
import Certs.N04755
import Certs.N04756
import Certs.N04757
import Certs.N04758
import Certs.N04759
import Certs.N04760
import Certs.N04761
import Certs.N04762
import Certs.N04763
import Certs.N04764
import Certs.N04765
import Certs.N04766
import Certs.N04767
import Certs.N04768
import Certs.N04769
import Certs.N04770
import Certs.N04771
import Certs.N04772
import Certs.N04773
import Certs.N04774

/-! The range `[4750, 4774]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4750_4774 :
    ∀ n, 4750 ≤ n → n ≤ 4774 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4750
  · exact certified_n_4751
  · exact certified_n_4752
  · exact certified_n_4753
  · exact certified_n_4754
  · exact certified_n_4755
  · exact certified_n_4756
  · exact certified_n_4757
  · exact certified_n_4758
  · exact certified_n_4759
  · exact certified_n_4760
  · exact certified_n_4761
  · exact certified_n_4762
  · exact certified_n_4763
  · exact certified_n_4764
  · exact certified_n_4765
  · exact certified_n_4766
  · exact certified_n_4767
  · exact certified_n_4768
  · exact certified_n_4769
  · exact certified_n_4770
  · exact certified_n_4771
  · exact certified_n_4772
  · exact certified_n_4773
  · exact certified_n_4774

end PowerProducts
