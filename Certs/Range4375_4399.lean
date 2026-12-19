import Mathlib.Tactic.IntervalCases
import Certs.N04375
import Certs.N04376
import Certs.N04377
import Certs.N04378
import Certs.N04379
import Certs.N04380
import Certs.N04381
import Certs.N04382
import Certs.N04383
import Certs.N04384
import Certs.N04385
import Certs.N04386
import Certs.N04387
import Certs.N04388
import Certs.N04389
import Certs.N04390
import Certs.N04391
import Certs.N04392
import Certs.N04393
import Certs.N04394
import Certs.N04395
import Certs.N04396
import Certs.N04397
import Certs.N04398
import Certs.N04399

/-! The range `[4375, 4399]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4375_4399 :
    ∀ n, 4375 ≤ n → n ≤ 4399 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4375
  · exact certified_n_4376
  · exact certified_n_4377
  · exact certified_n_4378
  · exact certified_n_4379
  · exact certified_n_4380
  · exact certified_n_4381
  · exact certified_n_4382
  · exact certified_n_4383
  · exact certified_n_4384
  · exact certified_n_4385
  · exact certified_n_4386
  · exact certified_n_4387
  · exact certified_n_4388
  · exact certified_n_4389
  · exact certified_n_4390
  · exact certified_n_4391
  · exact certified_n_4392
  · exact certified_n_4393
  · exact certified_n_4394
  · exact certified_n_4395
  · exact certified_n_4396
  · exact certified_n_4397
  · exact certified_n_4398
  · exact certified_n_4399

end PowerProducts
