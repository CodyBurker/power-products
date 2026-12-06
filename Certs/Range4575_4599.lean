import Mathlib.Tactic.IntervalCases
import Certs.N04575
import Certs.N04576
import Certs.N04577
import Certs.N04578
import Certs.N04579
import Certs.N04580
import Certs.N04581
import Certs.N04582
import Certs.N04583
import Certs.N04584
import Certs.N04585
import Certs.N04586
import Certs.N04587
import Certs.N04588
import Certs.N04589
import Certs.N04590
import Certs.N04591
import Certs.N04592
import Certs.N04593
import Certs.N04594
import Certs.N04595
import Certs.N04596
import Certs.N04597
import Certs.N04598
import Certs.N04599

/-! The range `[4575, 4599]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4575_4599 :
    ∀ n, 4575 ≤ n → n ≤ 4599 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4575
  · exact certified_n_4576
  · exact certified_n_4577
  · exact certified_n_4578
  · exact certified_n_4579
  · exact certified_n_4580
  · exact certified_n_4581
  · exact certified_n_4582
  · exact certified_n_4583
  · exact certified_n_4584
  · exact certified_n_4585
  · exact certified_n_4586
  · exact certified_n_4587
  · exact certified_n_4588
  · exact certified_n_4589
  · exact certified_n_4590
  · exact certified_n_4591
  · exact certified_n_4592
  · exact certified_n_4593
  · exact certified_n_4594
  · exact certified_n_4595
  · exact certified_n_4596
  · exact certified_n_4597
  · exact certified_n_4598
  · exact certified_n_4599

end PowerProducts
