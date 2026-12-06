import Mathlib.Tactic.IntervalCases
import Certs.N02669
import Certs.N02670
import Certs.N02671
import Certs.N02672
import Certs.N02673
import Certs.N02674
import Certs.N02675
import Certs.N02676
import Certs.N02677
import Certs.N02678
import Certs.N02679
import Certs.N02680
import Certs.N02681
import Certs.N02682
import Certs.N02683
import Certs.N02684
import Certs.N02685
import Certs.N02686
import Certs.N02687
import Certs.N02688
import Certs.N02689
import Certs.N02690
import Certs.N02691
import Certs.N02692
import Certs.N02693

/-! The range `[2669, 2693]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2669_2693 :
    ∀ n, 2669 ≤ n → n ≤ 2693 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2669
  · exact certified_n_2670
  · exact certified_n_2671
  · exact certified_n_2672
  · exact certified_n_2673
  · exact certified_n_2674
  · exact certified_n_2675
  · exact certified_n_2676
  · exact certified_n_2677
  · exact certified_n_2678
  · exact certified_n_2679
  · exact certified_n_2680
  · exact certified_n_2681
  · exact certified_n_2682
  · exact certified_n_2683
  · exact certified_n_2684
  · exact certified_n_2685
  · exact certified_n_2686
  · exact certified_n_2687
  · exact certified_n_2688
  · exact certified_n_2689
  · exact certified_n_2690
  · exact certified_n_2691
  · exact certified_n_2692
  · exact certified_n_2693

end PowerProducts
