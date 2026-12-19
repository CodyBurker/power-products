import Mathlib.Tactic.IntervalCases
import Certs.N04600
import Certs.N04601
import Certs.N04602
import Certs.N04603
import Certs.N04604
import Certs.N04605
import Certs.N04606
import Certs.N04607
import Certs.N04608
import Certs.N04609
import Certs.N04610
import Certs.N04611
import Certs.N04612
import Certs.N04613
import Certs.N04614
import Certs.N04615
import Certs.N04616
import Certs.N04617
import Certs.N04618
import Certs.N04619
import Certs.N04620
import Certs.N04621
import Certs.N04622
import Certs.N04623
import Certs.N04624

/-! The range `[4600, 4624]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4600_4624 :
    ∀ n, 4600 ≤ n → n ≤ 4624 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4600
  · exact certified_n_4601
  · exact certified_n_4602
  · exact certified_n_4603
  · exact certified_n_4604
  · exact certified_n_4605
  · exact certified_n_4606
  · exact certified_n_4607
  · exact certified_n_4608
  · exact certified_n_4609
  · exact certified_n_4610
  · exact certified_n_4611
  · exact certified_n_4612
  · exact certified_n_4613
  · exact certified_n_4614
  · exact certified_n_4615
  · exact certified_n_4616
  · exact certified_n_4617
  · exact certified_n_4618
  · exact certified_n_4619
  · exact certified_n_4620
  · exact certified_n_4621
  · exact certified_n_4622
  · exact certified_n_4623
  · exact certified_n_4624

end PowerProducts
