import Mathlib.Tactic.IntervalCases
import Certs.N04000
import Certs.N04001
import Certs.N04002
import Certs.N04003
import Certs.N04004
import Certs.N04005
import Certs.N04006
import Certs.N04007
import Certs.N04008
import Certs.N04009
import Certs.N04010
import Certs.N04011
import Certs.N04012
import Certs.N04013
import Certs.N04014
import Certs.N04015
import Certs.N04016
import Certs.N04017
import Certs.N04018
import Certs.N04019
import Certs.N04020
import Certs.N04021
import Certs.N04022
import Certs.N04023
import Certs.N04024

/-! The range `[4000, 4024]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4000_4024 :
    ∀ n, 4000 ≤ n → n ≤ 4024 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4000
  · exact certified_n_4001
  · exact certified_n_4002
  · exact certified_n_4003
  · exact certified_n_4004
  · exact certified_n_4005
  · exact certified_n_4006
  · exact certified_n_4007
  · exact certified_n_4008
  · exact certified_n_4009
  · exact certified_n_4010
  · exact certified_n_4011
  · exact certified_n_4012
  · exact certified_n_4013
  · exact certified_n_4014
  · exact certified_n_4015
  · exact certified_n_4016
  · exact certified_n_4017
  · exact certified_n_4018
  · exact certified_n_4019
  · exact certified_n_4020
  · exact certified_n_4021
  · exact certified_n_4022
  · exact certified_n_4023
  · exact certified_n_4024

end PowerProducts
