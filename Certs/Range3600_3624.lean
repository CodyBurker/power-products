import Mathlib.Tactic.IntervalCases
import Certs.N03600
import Certs.N03601
import Certs.N03602
import Certs.N03603
import Certs.N03604
import Certs.N03605
import Certs.N03606
import Certs.N03607
import Certs.N03608
import Certs.N03609
import Certs.N03610
import Certs.N03611
import Certs.N03612
import Certs.N03613
import Certs.N03614
import Certs.N03615
import Certs.N03616
import Certs.N03617
import Certs.N03618
import Certs.N03619
import Certs.N03620
import Certs.N03621
import Certs.N03622
import Certs.N03623
import Certs.N03624

/-! The range `[3600, 3624]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3600_3624 :
    ∀ n, 3600 ≤ n → n ≤ 3624 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3600
  · exact certified_n_3601
  · exact certified_n_3602
  · exact certified_n_3603
  · exact certified_n_3604
  · exact certified_n_3605
  · exact certified_n_3606
  · exact certified_n_3607
  · exact certified_n_3608
  · exact certified_n_3609
  · exact certified_n_3610
  · exact certified_n_3611
  · exact certified_n_3612
  · exact certified_n_3613
  · exact certified_n_3614
  · exact certified_n_3615
  · exact certified_n_3616
  · exact certified_n_3617
  · exact certified_n_3618
  · exact certified_n_3619
  · exact certified_n_3620
  · exact certified_n_3621
  · exact certified_n_3622
  · exact certified_n_3623
  · exact certified_n_3624

end PowerProducts
