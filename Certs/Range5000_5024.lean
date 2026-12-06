import Mathlib.Tactic.IntervalCases
import Certs.N05000
import Certs.N05001
import Certs.N05002
import Certs.N05003
import Certs.N05004
import Certs.N05005
import Certs.N05006
import Certs.N05007
import Certs.N05008
import Certs.N05009
import Certs.N05010
import Certs.N05011
import Certs.N05012
import Certs.N05013
import Certs.N05014
import Certs.N05015
import Certs.N05016
import Certs.N05017
import Certs.N05018
import Certs.N05019
import Certs.N05020
import Certs.N05021
import Certs.N05022
import Certs.N05023
import Certs.N05024

/-! The range `[5000, 5024]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5000_5024 :
    ∀ n, 5000 ≤ n → n ≤ 5024 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5000
  · exact certified_n_5001
  · exact certified_n_5002
  · exact certified_n_5003
  · exact certified_n_5004
  · exact certified_n_5005
  · exact certified_n_5006
  · exact certified_n_5007
  · exact certified_n_5008
  · exact certified_n_5009
  · exact certified_n_5010
  · exact certified_n_5011
  · exact certified_n_5012
  · exact certified_n_5013
  · exact certified_n_5014
  · exact certified_n_5015
  · exact certified_n_5016
  · exact certified_n_5017
  · exact certified_n_5018
  · exact certified_n_5019
  · exact certified_n_5020
  · exact certified_n_5021
  · exact certified_n_5022
  · exact certified_n_5023
  · exact certified_n_5024

end PowerProducts
