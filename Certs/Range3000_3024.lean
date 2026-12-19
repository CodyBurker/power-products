import Mathlib.Tactic.IntervalCases
import Certs.N03000
import Certs.N03001
import Certs.N03002
import Certs.N03003
import Certs.N03004
import Certs.N03005
import Certs.N03006
import Certs.N03007
import Certs.N03008
import Certs.N03009
import Certs.N03010
import Certs.N03011
import Certs.N03012
import Certs.N03013
import Certs.N03014
import Certs.N03015
import Certs.N03016
import Certs.N03017
import Certs.N03018
import Certs.N03019
import Certs.N03020
import Certs.N03021
import Certs.N03022
import Certs.N03023
import Certs.N03024

/-! The range `[3000, 3024]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3000_3024 :
    ∀ n, 3000 ≤ n → n ≤ 3024 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3000
  · exact certified_n_3001
  · exact certified_n_3002
  · exact certified_n_3003
  · exact certified_n_3004
  · exact certified_n_3005
  · exact certified_n_3006
  · exact certified_n_3007
  · exact certified_n_3008
  · exact certified_n_3009
  · exact certified_n_3010
  · exact certified_n_3011
  · exact certified_n_3012
  · exact certified_n_3013
  · exact certified_n_3014
  · exact certified_n_3015
  · exact certified_n_3016
  · exact certified_n_3017
  · exact certified_n_3018
  · exact certified_n_3019
  · exact certified_n_3020
  · exact certified_n_3021
  · exact certified_n_3022
  · exact certified_n_3023
  · exact certified_n_3024

end PowerProducts
