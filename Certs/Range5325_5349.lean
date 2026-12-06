import Mathlib.Tactic.IntervalCases
import Certs.N05325
import Certs.N05326
import Certs.N05327
import Certs.N05328
import Certs.N05329
import Certs.N05330
import Certs.N05331
import Certs.N05332
import Certs.N05333
import Certs.N05334
import Certs.N05335
import Certs.N05336
import Certs.N05337
import Certs.N05338
import Certs.N05339
import Certs.N05340
import Certs.N05341
import Certs.N05342
import Certs.N05343
import Certs.N05344
import Certs.N05345
import Certs.N05346
import Certs.N05347
import Certs.N05348
import Certs.N05349

/-! The range `[5325, 5349]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5325_5349 :
    ∀ n, 5325 ≤ n → n ≤ 5349 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5325
  · exact certified_n_5326
  · exact certified_n_5327
  · exact certified_n_5328
  · exact certified_n_5329
  · exact certified_n_5330
  · exact certified_n_5331
  · exact certified_n_5332
  · exact certified_n_5333
  · exact certified_n_5334
  · exact certified_n_5335
  · exact certified_n_5336
  · exact certified_n_5337
  · exact certified_n_5338
  · exact certified_n_5339
  · exact certified_n_5340
  · exact certified_n_5341
  · exact certified_n_5342
  · exact certified_n_5343
  · exact certified_n_5344
  · exact certified_n_5345
  · exact certified_n_5346
  · exact certified_n_5347
  · exact certified_n_5348
  · exact certified_n_5349

end PowerProducts
