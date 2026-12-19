import Mathlib.Tactic.IntervalCases
import Certs.N04875
import Certs.N04876
import Certs.N04877
import Certs.N04878
import Certs.N04879
import Certs.N04880
import Certs.N04881
import Certs.N04882
import Certs.N04883
import Certs.N04884
import Certs.N04885
import Certs.N04886
import Certs.N04887
import Certs.N04888
import Certs.N04889
import Certs.N04890
import Certs.N04891
import Certs.N04892
import Certs.N04893
import Certs.N04894
import Certs.N04895
import Certs.N04896
import Certs.N04897
import Certs.N04898
import Certs.N04899

/-! The range `[4875, 4899]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4875_4899 :
    ∀ n, 4875 ≤ n → n ≤ 4899 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4875
  · exact certified_n_4876
  · exact certified_n_4877
  · exact certified_n_4878
  · exact certified_n_4879
  · exact certified_n_4880
  · exact certified_n_4881
  · exact certified_n_4882
  · exact certified_n_4883
  · exact certified_n_4884
  · exact certified_n_4885
  · exact certified_n_4886
  · exact certified_n_4887
  · exact certified_n_4888
  · exact certified_n_4889
  · exact certified_n_4890
  · exact certified_n_4891
  · exact certified_n_4892
  · exact certified_n_4893
  · exact certified_n_4894
  · exact certified_n_4895
  · exact certified_n_4896
  · exact certified_n_4897
  · exact certified_n_4898
  · exact certified_n_4899

end PowerProducts
