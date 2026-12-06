import Mathlib.Tactic.IntervalCases
import Certs.N04650
import Certs.N04651
import Certs.N04652
import Certs.N04653
import Certs.N04654
import Certs.N04655
import Certs.N04656
import Certs.N04657
import Certs.N04658
import Certs.N04659
import Certs.N04660
import Certs.N04661
import Certs.N04662
import Certs.N04663
import Certs.N04664
import Certs.N04665
import Certs.N04666
import Certs.N04667
import Certs.N04668
import Certs.N04669
import Certs.N04670
import Certs.N04671
import Certs.N04672
import Certs.N04673
import Certs.N04674

/-! The range `[4650, 4674]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4650_4674 :
    ∀ n, 4650 ≤ n → n ≤ 4674 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4650
  · exact certified_n_4651
  · exact certified_n_4652
  · exact certified_n_4653
  · exact certified_n_4654
  · exact certified_n_4655
  · exact certified_n_4656
  · exact certified_n_4657
  · exact certified_n_4658
  · exact certified_n_4659
  · exact certified_n_4660
  · exact certified_n_4661
  · exact certified_n_4662
  · exact certified_n_4663
  · exact certified_n_4664
  · exact certified_n_4665
  · exact certified_n_4666
  · exact certified_n_4667
  · exact certified_n_4668
  · exact certified_n_4669
  · exact certified_n_4670
  · exact certified_n_4671
  · exact certified_n_4672
  · exact certified_n_4673
  · exact certified_n_4674

end PowerProducts
