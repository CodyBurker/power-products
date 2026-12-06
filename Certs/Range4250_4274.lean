import Mathlib.Tactic.IntervalCases
import Certs.N04250
import Certs.N04251
import Certs.N04252
import Certs.N04253
import Certs.N04254
import Certs.N04255
import Certs.N04256
import Certs.N04257
import Certs.N04258
import Certs.N04259
import Certs.N04260
import Certs.N04261
import Certs.N04262
import Certs.N04263
import Certs.N04264
import Certs.N04265
import Certs.N04266
import Certs.N04267
import Certs.N04268
import Certs.N04269
import Certs.N04270
import Certs.N04271
import Certs.N04272
import Certs.N04273
import Certs.N04274

/-! The range `[4250, 4274]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4250_4274 :
    ∀ n, 4250 ≤ n → n ≤ 4274 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4250
  · exact certified_n_4251
  · exact certified_n_4252
  · exact certified_n_4253
  · exact certified_n_4254
  · exact certified_n_4255
  · exact certified_n_4256
  · exact certified_n_4257
  · exact certified_n_4258
  · exact certified_n_4259
  · exact certified_n_4260
  · exact certified_n_4261
  · exact certified_n_4262
  · exact certified_n_4263
  · exact certified_n_4264
  · exact certified_n_4265
  · exact certified_n_4266
  · exact certified_n_4267
  · exact certified_n_4268
  · exact certified_n_4269
  · exact certified_n_4270
  · exact certified_n_4271
  · exact certified_n_4272
  · exact certified_n_4273
  · exact certified_n_4274

end PowerProducts
