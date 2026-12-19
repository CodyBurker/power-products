import Mathlib.Tactic.IntervalCases
import Certs.N04725
import Certs.N04726
import Certs.N04727
import Certs.N04728
import Certs.N04729
import Certs.N04730
import Certs.N04731
import Certs.N04732
import Certs.N04733
import Certs.N04734
import Certs.N04735
import Certs.N04736
import Certs.N04737
import Certs.N04738
import Certs.N04739
import Certs.N04740
import Certs.N04741
import Certs.N04742
import Certs.N04743
import Certs.N04744
import Certs.N04745
import Certs.N04746
import Certs.N04747
import Certs.N04748
import Certs.N04749

/-! The range `[4725, 4749]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4725_4749 :
    ∀ n, 4725 ≤ n → n ≤ 4749 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4725
  · exact certified_n_4726
  · exact certified_n_4727
  · exact certified_n_4728
  · exact certified_n_4729
  · exact certified_n_4730
  · exact certified_n_4731
  · exact certified_n_4732
  · exact certified_n_4733
  · exact certified_n_4734
  · exact certified_n_4735
  · exact certified_n_4736
  · exact certified_n_4737
  · exact certified_n_4738
  · exact certified_n_4739
  · exact certified_n_4740
  · exact certified_n_4741
  · exact certified_n_4742
  · exact certified_n_4743
  · exact certified_n_4744
  · exact certified_n_4745
  · exact certified_n_4746
  · exact certified_n_4747
  · exact certified_n_4748
  · exact certified_n_4749

end PowerProducts
