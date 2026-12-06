import Mathlib.Tactic.IntervalCases
import Certs.N04200
import Certs.N04201
import Certs.N04202
import Certs.N04203
import Certs.N04204
import Certs.N04205
import Certs.N04206
import Certs.N04207
import Certs.N04208
import Certs.N04209
import Certs.N04210
import Certs.N04211
import Certs.N04212
import Certs.N04213
import Certs.N04214
import Certs.N04215
import Certs.N04216
import Certs.N04217
import Certs.N04218
import Certs.N04219
import Certs.N04220
import Certs.N04221
import Certs.N04222
import Certs.N04223
import Certs.N04224

/-! The range `[4200, 4224]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4200_4224 :
    ∀ n, 4200 ≤ n → n ≤ 4224 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4200
  · exact certified_n_4201
  · exact certified_n_4202
  · exact certified_n_4203
  · exact certified_n_4204
  · exact certified_n_4205
  · exact certified_n_4206
  · exact certified_n_4207
  · exact certified_n_4208
  · exact certified_n_4209
  · exact certified_n_4210
  · exact certified_n_4211
  · exact certified_n_4212
  · exact certified_n_4213
  · exact certified_n_4214
  · exact certified_n_4215
  · exact certified_n_4216
  · exact certified_n_4217
  · exact certified_n_4218
  · exact certified_n_4219
  · exact certified_n_4220
  · exact certified_n_4221
  · exact certified_n_4222
  · exact certified_n_4223
  · exact certified_n_4224

end PowerProducts
