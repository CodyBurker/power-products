import Mathlib.Tactic.IntervalCases
import Certs.N04950
import Certs.N04951
import Certs.N04952
import Certs.N04953
import Certs.N04954
import Certs.N04955
import Certs.N04956
import Certs.N04957
import Certs.N04958
import Certs.N04959
import Certs.N04960
import Certs.N04961
import Certs.N04962
import Certs.N04963
import Certs.N04964
import Certs.N04965
import Certs.N04966
import Certs.N04967
import Certs.N04968
import Certs.N04969
import Certs.N04970
import Certs.N04971
import Certs.N04972
import Certs.N04973
import Certs.N04974

/-! The range `[4950, 4974]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4950_4974 :
    ∀ n, 4950 ≤ n → n ≤ 4974 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4950
  · exact certified_n_4951
  · exact certified_n_4952
  · exact certified_n_4953
  · exact certified_n_4954
  · exact certified_n_4955
  · exact certified_n_4956
  · exact certified_n_4957
  · exact certified_n_4958
  · exact certified_n_4959
  · exact certified_n_4960
  · exact certified_n_4961
  · exact certified_n_4962
  · exact certified_n_4963
  · exact certified_n_4964
  · exact certified_n_4965
  · exact certified_n_4966
  · exact certified_n_4967
  · exact certified_n_4968
  · exact certified_n_4969
  · exact certified_n_4970
  · exact certified_n_4971
  · exact certified_n_4972
  · exact certified_n_4973
  · exact certified_n_4974

end PowerProducts
