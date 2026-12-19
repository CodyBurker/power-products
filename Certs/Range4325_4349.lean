import Mathlib.Tactic.IntervalCases
import Certs.N04325
import Certs.N04326
import Certs.N04327
import Certs.N04328
import Certs.N04329
import Certs.N04330
import Certs.N04331
import Certs.N04332
import Certs.N04333
import Certs.N04334
import Certs.N04335
import Certs.N04336
import Certs.N04337
import Certs.N04338
import Certs.N04339
import Certs.N04340
import Certs.N04341
import Certs.N04342
import Certs.N04343
import Certs.N04344
import Certs.N04345
import Certs.N04346
import Certs.N04347
import Certs.N04348
import Certs.N04349

/-! The range `[4325, 4349]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4325_4349 :
    ∀ n, 4325 ≤ n → n ≤ 4349 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4325
  · exact certified_n_4326
  · exact certified_n_4327
  · exact certified_n_4328
  · exact certified_n_4329
  · exact certified_n_4330
  · exact certified_n_4331
  · exact certified_n_4332
  · exact certified_n_4333
  · exact certified_n_4334
  · exact certified_n_4335
  · exact certified_n_4336
  · exact certified_n_4337
  · exact certified_n_4338
  · exact certified_n_4339
  · exact certified_n_4340
  · exact certified_n_4341
  · exact certified_n_4342
  · exact certified_n_4343
  · exact certified_n_4344
  · exact certified_n_4345
  · exact certified_n_4346
  · exact certified_n_4347
  · exact certified_n_4348
  · exact certified_n_4349

end PowerProducts
