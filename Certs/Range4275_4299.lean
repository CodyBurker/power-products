import Mathlib.Tactic.IntervalCases
import Certs.N04275
import Certs.N04276
import Certs.N04277
import Certs.N04278
import Certs.N04279
import Certs.N04280
import Certs.N04281
import Certs.N04282
import Certs.N04283
import Certs.N04284
import Certs.N04285
import Certs.N04286
import Certs.N04287
import Certs.N04288
import Certs.N04289
import Certs.N04290
import Certs.N04291
import Certs.N04292
import Certs.N04293
import Certs.N04294
import Certs.N04295
import Certs.N04296
import Certs.N04297
import Certs.N04298
import Certs.N04299

/-! The range `[4275, 4299]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4275_4299 :
    ∀ n, 4275 ≤ n → n ≤ 4299 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4275
  · exact certified_n_4276
  · exact certified_n_4277
  · exact certified_n_4278
  · exact certified_n_4279
  · exact certified_n_4280
  · exact certified_n_4281
  · exact certified_n_4282
  · exact certified_n_4283
  · exact certified_n_4284
  · exact certified_n_4285
  · exact certified_n_4286
  · exact certified_n_4287
  · exact certified_n_4288
  · exact certified_n_4289
  · exact certified_n_4290
  · exact certified_n_4291
  · exact certified_n_4292
  · exact certified_n_4293
  · exact certified_n_4294
  · exact certified_n_4295
  · exact certified_n_4296
  · exact certified_n_4297
  · exact certified_n_4298
  · exact certified_n_4299

end PowerProducts
