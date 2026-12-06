import Mathlib.Tactic.IntervalCases
import Certs.N03850
import Certs.N03851
import Certs.N03852
import Certs.N03853
import Certs.N03854
import Certs.N03855
import Certs.N03856
import Certs.N03857
import Certs.N03858
import Certs.N03859
import Certs.N03860
import Certs.N03861
import Certs.N03862
import Certs.N03863
import Certs.N03864
import Certs.N03865
import Certs.N03866
import Certs.N03867
import Certs.N03868
import Certs.N03869
import Certs.N03870
import Certs.N03871
import Certs.N03872
import Certs.N03873
import Certs.N03874

/-! The range `[3850, 3874]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3850_3874 :
    ∀ n, 3850 ≤ n → n ≤ 3874 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3850
  · exact certified_n_3851
  · exact certified_n_3852
  · exact certified_n_3853
  · exact certified_n_3854
  · exact certified_n_3855
  · exact certified_n_3856
  · exact certified_n_3857
  · exact certified_n_3858
  · exact certified_n_3859
  · exact certified_n_3860
  · exact certified_n_3861
  · exact certified_n_3862
  · exact certified_n_3863
  · exact certified_n_3864
  · exact certified_n_3865
  · exact certified_n_3866
  · exact certified_n_3867
  · exact certified_n_3868
  · exact certified_n_3869
  · exact certified_n_3870
  · exact certified_n_3871
  · exact certified_n_3872
  · exact certified_n_3873
  · exact certified_n_3874

end PowerProducts
