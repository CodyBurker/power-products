import Mathlib.Tactic.IntervalCases
import Certs.N04150
import Certs.N04151
import Certs.N04152
import Certs.N04153
import Certs.N04154
import Certs.N04155
import Certs.N04156
import Certs.N04157
import Certs.N04158
import Certs.N04159
import Certs.N04160
import Certs.N04161
import Certs.N04162
import Certs.N04163
import Certs.N04164
import Certs.N04165
import Certs.N04166
import Certs.N04167
import Certs.N04168
import Certs.N04169
import Certs.N04170
import Certs.N04171
import Certs.N04172
import Certs.N04173
import Certs.N04174

/-! The range `[4150, 4174]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4150_4174 :
    ∀ n, 4150 ≤ n → n ≤ 4174 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4150
  · exact certified_n_4151
  · exact certified_n_4152
  · exact certified_n_4153
  · exact certified_n_4154
  · exact certified_n_4155
  · exact certified_n_4156
  · exact certified_n_4157
  · exact certified_n_4158
  · exact certified_n_4159
  · exact certified_n_4160
  · exact certified_n_4161
  · exact certified_n_4162
  · exact certified_n_4163
  · exact certified_n_4164
  · exact certified_n_4165
  · exact certified_n_4166
  · exact certified_n_4167
  · exact certified_n_4168
  · exact certified_n_4169
  · exact certified_n_4170
  · exact certified_n_4171
  · exact certified_n_4172
  · exact certified_n_4173
  · exact certified_n_4174

end PowerProducts
