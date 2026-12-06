import Mathlib.Tactic.IntervalCases
import Certs.N04425
import Certs.N04426
import Certs.N04427
import Certs.N04428
import Certs.N04429
import Certs.N04430
import Certs.N04431
import Certs.N04432
import Certs.N04433
import Certs.N04434
import Certs.N04435
import Certs.N04436
import Certs.N04437
import Certs.N04438
import Certs.N04439
import Certs.N04440
import Certs.N04441
import Certs.N04442
import Certs.N04443
import Certs.N04444
import Certs.N04445
import Certs.N04446
import Certs.N04447
import Certs.N04448
import Certs.N04449

/-! The range `[4425, 4449]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4425_4449 :
    ∀ n, 4425 ≤ n → n ≤ 4449 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4425
  · exact certified_n_4426
  · exact certified_n_4427
  · exact certified_n_4428
  · exact certified_n_4429
  · exact certified_n_4430
  · exact certified_n_4431
  · exact certified_n_4432
  · exact certified_n_4433
  · exact certified_n_4434
  · exact certified_n_4435
  · exact certified_n_4436
  · exact certified_n_4437
  · exact certified_n_4438
  · exact certified_n_4439
  · exact certified_n_4440
  · exact certified_n_4441
  · exact certified_n_4442
  · exact certified_n_4443
  · exact certified_n_4444
  · exact certified_n_4445
  · exact certified_n_4446
  · exact certified_n_4447
  · exact certified_n_4448
  · exact certified_n_4449

end PowerProducts
