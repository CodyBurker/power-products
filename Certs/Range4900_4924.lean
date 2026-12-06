import Mathlib.Tactic.IntervalCases
import Certs.N04900
import Certs.N04901
import Certs.N04902
import Certs.N04903
import Certs.N04904
import Certs.N04905
import Certs.N04906
import Certs.N04907
import Certs.N04908
import Certs.N04909
import Certs.N04910
import Certs.N04911
import Certs.N04912
import Certs.N04913
import Certs.N04914
import Certs.N04915
import Certs.N04916
import Certs.N04917
import Certs.N04918
import Certs.N04919
import Certs.N04920
import Certs.N04921
import Certs.N04922
import Certs.N04923
import Certs.N04924

/-! The range `[4900, 4924]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4900_4924 :
    ∀ n, 4900 ≤ n → n ≤ 4924 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4900
  · exact certified_n_4901
  · exact certified_n_4902
  · exact certified_n_4903
  · exact certified_n_4904
  · exact certified_n_4905
  · exact certified_n_4906
  · exact certified_n_4907
  · exact certified_n_4908
  · exact certified_n_4909
  · exact certified_n_4910
  · exact certified_n_4911
  · exact certified_n_4912
  · exact certified_n_4913
  · exact certified_n_4914
  · exact certified_n_4915
  · exact certified_n_4916
  · exact certified_n_4917
  · exact certified_n_4918
  · exact certified_n_4919
  · exact certified_n_4920
  · exact certified_n_4921
  · exact certified_n_4922
  · exact certified_n_4923
  · exact certified_n_4924

end PowerProducts
