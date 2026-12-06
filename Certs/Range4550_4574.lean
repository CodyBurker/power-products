import Mathlib.Tactic.IntervalCases
import Certs.N04550
import Certs.N04551
import Certs.N04552
import Certs.N04553
import Certs.N04554
import Certs.N04555
import Certs.N04556
import Certs.N04557
import Certs.N04558
import Certs.N04559
import Certs.N04560
import Certs.N04561
import Certs.N04562
import Certs.N04563
import Certs.N04564
import Certs.N04565
import Certs.N04566
import Certs.N04567
import Certs.N04568
import Certs.N04569
import Certs.N04570
import Certs.N04571
import Certs.N04572
import Certs.N04573
import Certs.N04574

/-! The range `[4550, 4574]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4550_4574 :
    ∀ n, 4550 ≤ n → n ≤ 4574 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4550
  · exact certified_n_4551
  · exact certified_n_4552
  · exact certified_n_4553
  · exact certified_n_4554
  · exact certified_n_4555
  · exact certified_n_4556
  · exact certified_n_4557
  · exact certified_n_4558
  · exact certified_n_4559
  · exact certified_n_4560
  · exact certified_n_4561
  · exact certified_n_4562
  · exact certified_n_4563
  · exact certified_n_4564
  · exact certified_n_4565
  · exact certified_n_4566
  · exact certified_n_4567
  · exact certified_n_4568
  · exact certified_n_4569
  · exact certified_n_4570
  · exact certified_n_4571
  · exact certified_n_4572
  · exact certified_n_4573
  · exact certified_n_4574

end PowerProducts
