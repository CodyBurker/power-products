import Mathlib.Tactic.IntervalCases
import Certs.N04925
import Certs.N04926
import Certs.N04927
import Certs.N04928
import Certs.N04929
import Certs.N04930
import Certs.N04931
import Certs.N04932
import Certs.N04933
import Certs.N04934
import Certs.N04935
import Certs.N04936
import Certs.N04937
import Certs.N04938
import Certs.N04939
import Certs.N04940
import Certs.N04941
import Certs.N04942
import Certs.N04943
import Certs.N04944
import Certs.N04945
import Certs.N04946
import Certs.N04947
import Certs.N04948
import Certs.N04949

/-! The range `[4925, 4949]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4925_4949 :
    ∀ n, 4925 ≤ n → n ≤ 4949 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4925
  · exact certified_n_4926
  · exact certified_n_4927
  · exact certified_n_4928
  · exact certified_n_4929
  · exact certified_n_4930
  · exact certified_n_4931
  · exact certified_n_4932
  · exact certified_n_4933
  · exact certified_n_4934
  · exact certified_n_4935
  · exact certified_n_4936
  · exact certified_n_4937
  · exact certified_n_4938
  · exact certified_n_4939
  · exact certified_n_4940
  · exact certified_n_4941
  · exact certified_n_4942
  · exact certified_n_4943
  · exact certified_n_4944
  · exact certified_n_4945
  · exact certified_n_4946
  · exact certified_n_4947
  · exact certified_n_4948
  · exact certified_n_4949

end PowerProducts
