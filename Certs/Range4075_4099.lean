import Mathlib.Tactic.IntervalCases
import Certs.N04075
import Certs.N04076
import Certs.N04077
import Certs.N04078
import Certs.N04079
import Certs.N04080
import Certs.N04081
import Certs.N04082
import Certs.N04083
import Certs.N04084
import Certs.N04085
import Certs.N04086
import Certs.N04087
import Certs.N04088
import Certs.N04089
import Certs.N04090
import Certs.N04091
import Certs.N04092
import Certs.N04093
import Certs.N04094
import Certs.N04095
import Certs.N04096
import Certs.N04097
import Certs.N04098
import Certs.N04099

/-! The range `[4075, 4099]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4075_4099 :
    ∀ n, 4075 ≤ n → n ≤ 4099 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4075
  · exact certified_n_4076
  · exact certified_n_4077
  · exact certified_n_4078
  · exact certified_n_4079
  · exact certified_n_4080
  · exact certified_n_4081
  · exact certified_n_4082
  · exact certified_n_4083
  · exact certified_n_4084
  · exact certified_n_4085
  · exact certified_n_4086
  · exact certified_n_4087
  · exact certified_n_4088
  · exact certified_n_4089
  · exact certified_n_4090
  · exact certified_n_4091
  · exact certified_n_4092
  · exact certified_n_4093
  · exact certified_n_4094
  · exact certified_n_4095
  · exact certified_n_4096
  · exact certified_n_4097
  · exact certified_n_4098
  · exact certified_n_4099

end PowerProducts
