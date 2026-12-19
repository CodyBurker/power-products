import Mathlib.Tactic.IntervalCases
import Certs.N04100
import Certs.N04101
import Certs.N04102
import Certs.N04103
import Certs.N04104
import Certs.N04105
import Certs.N04106
import Certs.N04107
import Certs.N04108
import Certs.N04109
import Certs.N04110
import Certs.N04111
import Certs.N04112
import Certs.N04113
import Certs.N04114
import Certs.N04115
import Certs.N04116
import Certs.N04117
import Certs.N04118
import Certs.N04119
import Certs.N04120
import Certs.N04121
import Certs.N04122
import Certs.N04123
import Certs.N04124

/-! The range `[4100, 4124]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4100_4124 :
    ∀ n, 4100 ≤ n → n ≤ 4124 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4100
  · exact certified_n_4101
  · exact certified_n_4102
  · exact certified_n_4103
  · exact certified_n_4104
  · exact certified_n_4105
  · exact certified_n_4106
  · exact certified_n_4107
  · exact certified_n_4108
  · exact certified_n_4109
  · exact certified_n_4110
  · exact certified_n_4111
  · exact certified_n_4112
  · exact certified_n_4113
  · exact certified_n_4114
  · exact certified_n_4115
  · exact certified_n_4116
  · exact certified_n_4117
  · exact certified_n_4118
  · exact certified_n_4119
  · exact certified_n_4120
  · exact certified_n_4121
  · exact certified_n_4122
  · exact certified_n_4123
  · exact certified_n_4124

end PowerProducts
