import Mathlib.Tactic.IntervalCases
import Certs.N02544
import Certs.N02545
import Certs.N02546
import Certs.N02547
import Certs.N02548
import Certs.N02549
import Certs.N02550
import Certs.N02551
import Certs.N02552
import Certs.N02553
import Certs.N02554
import Certs.N02555
import Certs.N02556
import Certs.N02557
import Certs.N02558
import Certs.N02559
import Certs.N02560
import Certs.N02561
import Certs.N02562
import Certs.N02563
import Certs.N02564
import Certs.N02565
import Certs.N02566
import Certs.N02567
import Certs.N02568

/-! The range `[2544, 2568]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2544_2568 :
    ∀ n, 2544 ≤ n → n ≤ 2568 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2544
  · exact certified_n_2545
  · exact certified_n_2546
  · exact certified_n_2547
  · exact certified_n_2548
  · exact certified_n_2549
  · exact certified_n_2550
  · exact certified_n_2551
  · exact certified_n_2552
  · exact certified_n_2553
  · exact certified_n_2554
  · exact certified_n_2555
  · exact certified_n_2556
  · exact certified_n_2557
  · exact certified_n_2558
  · exact certified_n_2559
  · exact certified_n_2560
  · exact certified_n_2561
  · exact certified_n_2562
  · exact certified_n_2563
  · exact certified_n_2564
  · exact certified_n_2565
  · exact certified_n_2566
  · exact certified_n_2567
  · exact certified_n_2568

end PowerProducts
