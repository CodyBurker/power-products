import Mathlib.Tactic.IntervalCases
import Certs.N04475
import Certs.N04476
import Certs.N04477
import Certs.N04478
import Certs.N04479
import Certs.N04480
import Certs.N04481
import Certs.N04482
import Certs.N04483
import Certs.N04484
import Certs.N04485
import Certs.N04486
import Certs.N04487
import Certs.N04488
import Certs.N04489
import Certs.N04490
import Certs.N04491
import Certs.N04492
import Certs.N04493
import Certs.N04494
import Certs.N04495
import Certs.N04496
import Certs.N04497
import Certs.N04498
import Certs.N04499

/-! The range `[4475, 4499]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4475_4499 :
    ∀ n, 4475 ≤ n → n ≤ 4499 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4475
  · exact certified_n_4476
  · exact certified_n_4477
  · exact certified_n_4478
  · exact certified_n_4479
  · exact certified_n_4480
  · exact certified_n_4481
  · exact certified_n_4482
  · exact certified_n_4483
  · exact certified_n_4484
  · exact certified_n_4485
  · exact certified_n_4486
  · exact certified_n_4487
  · exact certified_n_4488
  · exact certified_n_4489
  · exact certified_n_4490
  · exact certified_n_4491
  · exact certified_n_4492
  · exact certified_n_4493
  · exact certified_n_4494
  · exact certified_n_4495
  · exact certified_n_4496
  · exact certified_n_4497
  · exact certified_n_4498
  · exact certified_n_4499

end PowerProducts
