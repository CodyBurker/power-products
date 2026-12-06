import Mathlib.Tactic.IntervalCases
import Certs.N02594
import Certs.N02595
import Certs.N02596
import Certs.N02597
import Certs.N02598
import Certs.N02599
import Certs.N02600
import Certs.N02601
import Certs.N02602
import Certs.N02603
import Certs.N02604
import Certs.N02605
import Certs.N02606
import Certs.N02607
import Certs.N02608
import Certs.N02609
import Certs.N02610
import Certs.N02611
import Certs.N02612
import Certs.N02613
import Certs.N02614
import Certs.N02615
import Certs.N02616
import Certs.N02617
import Certs.N02618

/-! The range `[2594, 2618]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2594_2618 :
    ∀ n, 2594 ≤ n → n ≤ 2618 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2594
  · exact certified_n_2595
  · exact certified_n_2596
  · exact certified_n_2597
  · exact certified_n_2598
  · exact certified_n_2599
  · exact certified_n_2600
  · exact certified_n_2601
  · exact certified_n_2602
  · exact certified_n_2603
  · exact certified_n_2604
  · exact certified_n_2605
  · exact certified_n_2606
  · exact certified_n_2607
  · exact certified_n_2608
  · exact certified_n_2609
  · exact certified_n_2610
  · exact certified_n_2611
  · exact certified_n_2612
  · exact certified_n_2613
  · exact certified_n_2614
  · exact certified_n_2615
  · exact certified_n_2616
  · exact certified_n_2617
  · exact certified_n_2618

end PowerProducts
