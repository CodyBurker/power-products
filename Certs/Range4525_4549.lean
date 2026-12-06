import Mathlib.Tactic.IntervalCases
import Certs.N04525
import Certs.N04526
import Certs.N04527
import Certs.N04528
import Certs.N04529
import Certs.N04530
import Certs.N04531
import Certs.N04532
import Certs.N04533
import Certs.N04534
import Certs.N04535
import Certs.N04536
import Certs.N04537
import Certs.N04538
import Certs.N04539
import Certs.N04540
import Certs.N04541
import Certs.N04542
import Certs.N04543
import Certs.N04544
import Certs.N04545
import Certs.N04546
import Certs.N04547
import Certs.N04548
import Certs.N04549

/-! The range `[4525, 4549]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4525_4549 :
    ∀ n, 4525 ≤ n → n ≤ 4549 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4525
  · exact certified_n_4526
  · exact certified_n_4527
  · exact certified_n_4528
  · exact certified_n_4529
  · exact certified_n_4530
  · exact certified_n_4531
  · exact certified_n_4532
  · exact certified_n_4533
  · exact certified_n_4534
  · exact certified_n_4535
  · exact certified_n_4536
  · exact certified_n_4537
  · exact certified_n_4538
  · exact certified_n_4539
  · exact certified_n_4540
  · exact certified_n_4541
  · exact certified_n_4542
  · exact certified_n_4543
  · exact certified_n_4544
  · exact certified_n_4545
  · exact certified_n_4546
  · exact certified_n_4547
  · exact certified_n_4548
  · exact certified_n_4549

end PowerProducts
