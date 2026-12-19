import Mathlib.Tactic.IntervalCases
import Certs.N04225
import Certs.N04226
import Certs.N04227
import Certs.N04228
import Certs.N04229
import Certs.N04230
import Certs.N04231
import Certs.N04232
import Certs.N04233
import Certs.N04234
import Certs.N04235
import Certs.N04236
import Certs.N04237
import Certs.N04238
import Certs.N04239
import Certs.N04240
import Certs.N04241
import Certs.N04242
import Certs.N04243
import Certs.N04244
import Certs.N04245
import Certs.N04246
import Certs.N04247
import Certs.N04248
import Certs.N04249

/-! The range `[4225, 4249]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4225_4249 :
    ∀ n, 4225 ≤ n → n ≤ 4249 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4225
  · exact certified_n_4226
  · exact certified_n_4227
  · exact certified_n_4228
  · exact certified_n_4229
  · exact certified_n_4230
  · exact certified_n_4231
  · exact certified_n_4232
  · exact certified_n_4233
  · exact certified_n_4234
  · exact certified_n_4235
  · exact certified_n_4236
  · exact certified_n_4237
  · exact certified_n_4238
  · exact certified_n_4239
  · exact certified_n_4240
  · exact certified_n_4241
  · exact certified_n_4242
  · exact certified_n_4243
  · exact certified_n_4244
  · exact certified_n_4245
  · exact certified_n_4246
  · exact certified_n_4247
  · exact certified_n_4248
  · exact certified_n_4249

end PowerProducts
