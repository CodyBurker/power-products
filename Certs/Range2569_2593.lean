import Mathlib.Tactic.IntervalCases
import Certs.N02569
import Certs.N02570
import Certs.N02571
import Certs.N02572
import Certs.N02573
import Certs.N02574
import Certs.N02575
import Certs.N02576
import Certs.N02577
import Certs.N02578
import Certs.N02579
import Certs.N02580
import Certs.N02581
import Certs.N02582
import Certs.N02583
import Certs.N02584
import Certs.N02585
import Certs.N02586
import Certs.N02587
import Certs.N02588
import Certs.N02589
import Certs.N02590
import Certs.N02591
import Certs.N02592
import Certs.N02593

/-! The range `[2569, 2593]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2569_2593 :
    ∀ n, 2569 ≤ n → n ≤ 2593 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2569
  · exact certified_n_2570
  · exact certified_n_2571
  · exact certified_n_2572
  · exact certified_n_2573
  · exact certified_n_2574
  · exact certified_n_2575
  · exact certified_n_2576
  · exact certified_n_2577
  · exact certified_n_2578
  · exact certified_n_2579
  · exact certified_n_2580
  · exact certified_n_2581
  · exact certified_n_2582
  · exact certified_n_2583
  · exact certified_n_2584
  · exact certified_n_2585
  · exact certified_n_2586
  · exact certified_n_2587
  · exact certified_n_2588
  · exact certified_n_2589
  · exact certified_n_2590
  · exact certified_n_2591
  · exact certified_n_2592
  · exact certified_n_2593

end PowerProducts
