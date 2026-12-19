import Mathlib.Tactic.IntervalCases
import Certs.N04025
import Certs.N04026
import Certs.N04027
import Certs.N04028
import Certs.N04029
import Certs.N04030
import Certs.N04031
import Certs.N04032
import Certs.N04033
import Certs.N04034
import Certs.N04035
import Certs.N04036
import Certs.N04037
import Certs.N04038
import Certs.N04039
import Certs.N04040
import Certs.N04041
import Certs.N04042
import Certs.N04043
import Certs.N04044
import Certs.N04045
import Certs.N04046
import Certs.N04047
import Certs.N04048
import Certs.N04049

/-! The range `[4025, 4049]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4025_4049 :
    ∀ n, 4025 ≤ n → n ≤ 4049 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4025
  · exact certified_n_4026
  · exact certified_n_4027
  · exact certified_n_4028
  · exact certified_n_4029
  · exact certified_n_4030
  · exact certified_n_4031
  · exact certified_n_4032
  · exact certified_n_4033
  · exact certified_n_4034
  · exact certified_n_4035
  · exact certified_n_4036
  · exact certified_n_4037
  · exact certified_n_4038
  · exact certified_n_4039
  · exact certified_n_4040
  · exact certified_n_4041
  · exact certified_n_4042
  · exact certified_n_4043
  · exact certified_n_4044
  · exact certified_n_4045
  · exact certified_n_4046
  · exact certified_n_4047
  · exact certified_n_4048
  · exact certified_n_4049

end PowerProducts
