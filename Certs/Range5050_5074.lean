import Mathlib.Tactic.IntervalCases
import Certs.N05050
import Certs.N05051
import Certs.N05052
import Certs.N05053
import Certs.N05054
import Certs.N05055
import Certs.N05056
import Certs.N05057
import Certs.N05058
import Certs.N05059
import Certs.N05060
import Certs.N05061
import Certs.N05062
import Certs.N05063
import Certs.N05064
import Certs.N05065
import Certs.N05066
import Certs.N05067
import Certs.N05068
import Certs.N05069
import Certs.N05070
import Certs.N05071
import Certs.N05072
import Certs.N05073
import Certs.N05074

/-! The range `[5050, 5074]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5050_5074 :
    ∀ n, 5050 ≤ n → n ≤ 5074 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5050
  · exact certified_n_5051
  · exact certified_n_5052
  · exact certified_n_5053
  · exact certified_n_5054
  · exact certified_n_5055
  · exact certified_n_5056
  · exact certified_n_5057
  · exact certified_n_5058
  · exact certified_n_5059
  · exact certified_n_5060
  · exact certified_n_5061
  · exact certified_n_5062
  · exact certified_n_5063
  · exact certified_n_5064
  · exact certified_n_5065
  · exact certified_n_5066
  · exact certified_n_5067
  · exact certified_n_5068
  · exact certified_n_5069
  · exact certified_n_5070
  · exact certified_n_5071
  · exact certified_n_5072
  · exact certified_n_5073
  · exact certified_n_5074

end PowerProducts
