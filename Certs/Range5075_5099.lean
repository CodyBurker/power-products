import Mathlib.Tactic.IntervalCases
import Certs.N05075
import Certs.N05076
import Certs.N05077
import Certs.N05078
import Certs.N05079
import Certs.N05080
import Certs.N05081
import Certs.N05082
import Certs.N05083
import Certs.N05084
import Certs.N05085
import Certs.N05086
import Certs.N05087
import Certs.N05088
import Certs.N05089
import Certs.N05090
import Certs.N05091
import Certs.N05092
import Certs.N05093
import Certs.N05094
import Certs.N05095
import Certs.N05096
import Certs.N05097
import Certs.N05098
import Certs.N05099

/-! The range `[5075, 5099]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5075_5099 :
    ∀ n, 5075 ≤ n → n ≤ 5099 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5075
  · exact certified_n_5076
  · exact certified_n_5077
  · exact certified_n_5078
  · exact certified_n_5079
  · exact certified_n_5080
  · exact certified_n_5081
  · exact certified_n_5082
  · exact certified_n_5083
  · exact certified_n_5084
  · exact certified_n_5085
  · exact certified_n_5086
  · exact certified_n_5087
  · exact certified_n_5088
  · exact certified_n_5089
  · exact certified_n_5090
  · exact certified_n_5091
  · exact certified_n_5092
  · exact certified_n_5093
  · exact certified_n_5094
  · exact certified_n_5095
  · exact certified_n_5096
  · exact certified_n_5097
  · exact certified_n_5098
  · exact certified_n_5099

end PowerProducts
