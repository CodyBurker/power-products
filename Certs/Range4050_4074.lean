import Mathlib.Tactic.IntervalCases
import Certs.N04050
import Certs.N04051
import Certs.N04052
import Certs.N04053
import Certs.N04054
import Certs.N04055
import Certs.N04056
import Certs.N04057
import Certs.N04058
import Certs.N04059
import Certs.N04060
import Certs.N04061
import Certs.N04062
import Certs.N04063
import Certs.N04064
import Certs.N04065
import Certs.N04066
import Certs.N04067
import Certs.N04068
import Certs.N04069
import Certs.N04070
import Certs.N04071
import Certs.N04072
import Certs.N04073
import Certs.N04074

/-! The range `[4050, 4074]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4050_4074 :
    ∀ n, 4050 ≤ n → n ≤ 4074 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4050
  · exact certified_n_4051
  · exact certified_n_4052
  · exact certified_n_4053
  · exact certified_n_4054
  · exact certified_n_4055
  · exact certified_n_4056
  · exact certified_n_4057
  · exact certified_n_4058
  · exact certified_n_4059
  · exact certified_n_4060
  · exact certified_n_4061
  · exact certified_n_4062
  · exact certified_n_4063
  · exact certified_n_4064
  · exact certified_n_4065
  · exact certified_n_4066
  · exact certified_n_4067
  · exact certified_n_4068
  · exact certified_n_4069
  · exact certified_n_4070
  · exact certified_n_4071
  · exact certified_n_4072
  · exact certified_n_4073
  · exact certified_n_4074

end PowerProducts
