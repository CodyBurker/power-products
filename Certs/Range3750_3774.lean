import Mathlib.Tactic.IntervalCases
import Certs.N03750
import Certs.N03751
import Certs.N03752
import Certs.N03753
import Certs.N03754
import Certs.N03755
import Certs.N03756
import Certs.N03757
import Certs.N03758
import Certs.N03759
import Certs.N03760
import Certs.N03761
import Certs.N03762
import Certs.N03763
import Certs.N03764
import Certs.N03765
import Certs.N03766
import Certs.N03767
import Certs.N03768
import Certs.N03769
import Certs.N03770
import Certs.N03771
import Certs.N03772
import Certs.N03773
import Certs.N03774

/-! The range `[3750, 3774]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3750_3774 :
    ∀ n, 3750 ≤ n → n ≤ 3774 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3750
  · exact certified_n_3751
  · exact certified_n_3752
  · exact certified_n_3753
  · exact certified_n_3754
  · exact certified_n_3755
  · exact certified_n_3756
  · exact certified_n_3757
  · exact certified_n_3758
  · exact certified_n_3759
  · exact certified_n_3760
  · exact certified_n_3761
  · exact certified_n_3762
  · exact certified_n_3763
  · exact certified_n_3764
  · exact certified_n_3765
  · exact certified_n_3766
  · exact certified_n_3767
  · exact certified_n_3768
  · exact certified_n_3769
  · exact certified_n_3770
  · exact certified_n_3771
  · exact certified_n_3772
  · exact certified_n_3773
  · exact certified_n_3774

end PowerProducts
