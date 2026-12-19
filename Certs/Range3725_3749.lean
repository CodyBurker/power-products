import Mathlib.Tactic.IntervalCases
import Certs.N03725
import Certs.N03726
import Certs.N03727
import Certs.N03728
import Certs.N03729
import Certs.N03730
import Certs.N03731
import Certs.N03732
import Certs.N03733
import Certs.N03734
import Certs.N03735
import Certs.N03736
import Certs.N03737
import Certs.N03738
import Certs.N03739
import Certs.N03740
import Certs.N03741
import Certs.N03742
import Certs.N03743
import Certs.N03744
import Certs.N03745
import Certs.N03746
import Certs.N03747
import Certs.N03748
import Certs.N03749

/-! The range `[3725, 3749]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3725_3749 :
    ∀ n, 3725 ≤ n → n ≤ 3749 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3725
  · exact certified_n_3726
  · exact certified_n_3727
  · exact certified_n_3728
  · exact certified_n_3729
  · exact certified_n_3730
  · exact certified_n_3731
  · exact certified_n_3732
  · exact certified_n_3733
  · exact certified_n_3734
  · exact certified_n_3735
  · exact certified_n_3736
  · exact certified_n_3737
  · exact certified_n_3738
  · exact certified_n_3739
  · exact certified_n_3740
  · exact certified_n_3741
  · exact certified_n_3742
  · exact certified_n_3743
  · exact certified_n_3744
  · exact certified_n_3745
  · exact certified_n_3746
  · exact certified_n_3747
  · exact certified_n_3748
  · exact certified_n_3749

end PowerProducts
