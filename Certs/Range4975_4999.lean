import Mathlib.Tactic.IntervalCases
import Certs.N04975
import Certs.N04976
import Certs.N04977
import Certs.N04978
import Certs.N04979
import Certs.N04980
import Certs.N04981
import Certs.N04982
import Certs.N04983
import Certs.N04984
import Certs.N04985
import Certs.N04986
import Certs.N04987
import Certs.N04988
import Certs.N04989
import Certs.N04990
import Certs.N04991
import Certs.N04992
import Certs.N04993
import Certs.N04994
import Certs.N04995
import Certs.N04996
import Certs.N04997
import Certs.N04998
import Certs.N04999

/-! The range `[4975, 4999]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4975_4999 :
    ∀ n, 4975 ≤ n → n ≤ 4999 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4975
  · exact certified_n_4976
  · exact certified_n_4977
  · exact certified_n_4978
  · exact certified_n_4979
  · exact certified_n_4980
  · exact certified_n_4981
  · exact certified_n_4982
  · exact certified_n_4983
  · exact certified_n_4984
  · exact certified_n_4985
  · exact certified_n_4986
  · exact certified_n_4987
  · exact certified_n_4988
  · exact certified_n_4989
  · exact certified_n_4990
  · exact certified_n_4991
  · exact certified_n_4992
  · exact certified_n_4993
  · exact certified_n_4994
  · exact certified_n_4995
  · exact certified_n_4996
  · exact certified_n_4997
  · exact certified_n_4998
  · exact certified_n_4999

end PowerProducts
