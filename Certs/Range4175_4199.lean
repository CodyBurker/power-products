import Mathlib.Tactic.IntervalCases
import Certs.N04175
import Certs.N04176
import Certs.N04177
import Certs.N04178
import Certs.N04179
import Certs.N04180
import Certs.N04181
import Certs.N04182
import Certs.N04183
import Certs.N04184
import Certs.N04185
import Certs.N04186
import Certs.N04187
import Certs.N04188
import Certs.N04189
import Certs.N04190
import Certs.N04191
import Certs.N04192
import Certs.N04193
import Certs.N04194
import Certs.N04195
import Certs.N04196
import Certs.N04197
import Certs.N04198
import Certs.N04199

/-! The range `[4175, 4199]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4175_4199 :
    ∀ n, 4175 ≤ n → n ≤ 4199 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4175
  · exact certified_n_4176
  · exact certified_n_4177
  · exact certified_n_4178
  · exact certified_n_4179
  · exact certified_n_4180
  · exact certified_n_4181
  · exact certified_n_4182
  · exact certified_n_4183
  · exact certified_n_4184
  · exact certified_n_4185
  · exact certified_n_4186
  · exact certified_n_4187
  · exact certified_n_4188
  · exact certified_n_4189
  · exact certified_n_4190
  · exact certified_n_4191
  · exact certified_n_4192
  · exact certified_n_4193
  · exact certified_n_4194
  · exact certified_n_4195
  · exact certified_n_4196
  · exact certified_n_4197
  · exact certified_n_4198
  · exact certified_n_4199

end PowerProducts
