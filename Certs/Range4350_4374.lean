import Mathlib.Tactic.IntervalCases
import Certs.N04350
import Certs.N04351
import Certs.N04352
import Certs.N04353
import Certs.N04354
import Certs.N04355
import Certs.N04356
import Certs.N04357
import Certs.N04358
import Certs.N04359
import Certs.N04360
import Certs.N04361
import Certs.N04362
import Certs.N04363
import Certs.N04364
import Certs.N04365
import Certs.N04366
import Certs.N04367
import Certs.N04368
import Certs.N04369
import Certs.N04370
import Certs.N04371
import Certs.N04372
import Certs.N04373
import Certs.N04374

/-! The range `[4350, 4374]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4350_4374 :
    ∀ n, 4350 ≤ n → n ≤ 4374 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4350
  · exact certified_n_4351
  · exact certified_n_4352
  · exact certified_n_4353
  · exact certified_n_4354
  · exact certified_n_4355
  · exact certified_n_4356
  · exact certified_n_4357
  · exact certified_n_4358
  · exact certified_n_4359
  · exact certified_n_4360
  · exact certified_n_4361
  · exact certified_n_4362
  · exact certified_n_4363
  · exact certified_n_4364
  · exact certified_n_4365
  · exact certified_n_4366
  · exact certified_n_4367
  · exact certified_n_4368
  · exact certified_n_4369
  · exact certified_n_4370
  · exact certified_n_4371
  · exact certified_n_4372
  · exact certified_n_4373
  · exact certified_n_4374

end PowerProducts
