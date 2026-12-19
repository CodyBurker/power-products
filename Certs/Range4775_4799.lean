import Mathlib.Tactic.IntervalCases
import Certs.N04775
import Certs.N04776
import Certs.N04777
import Certs.N04778
import Certs.N04779
import Certs.N04780
import Certs.N04781
import Certs.N04782
import Certs.N04783
import Certs.N04784
import Certs.N04785
import Certs.N04786
import Certs.N04787
import Certs.N04788
import Certs.N04789
import Certs.N04790
import Certs.N04791
import Certs.N04792
import Certs.N04793
import Certs.N04794
import Certs.N04795
import Certs.N04796
import Certs.N04797
import Certs.N04798
import Certs.N04799

/-! The range `[4775, 4799]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4775_4799 :
    ∀ n, 4775 ≤ n → n ≤ 4799 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4775
  · exact certified_n_4776
  · exact certified_n_4777
  · exact certified_n_4778
  · exact certified_n_4779
  · exact certified_n_4780
  · exact certified_n_4781
  · exact certified_n_4782
  · exact certified_n_4783
  · exact certified_n_4784
  · exact certified_n_4785
  · exact certified_n_4786
  · exact certified_n_4787
  · exact certified_n_4788
  · exact certified_n_4789
  · exact certified_n_4790
  · exact certified_n_4791
  · exact certified_n_4792
  · exact certified_n_4793
  · exact certified_n_4794
  · exact certified_n_4795
  · exact certified_n_4796
  · exact certified_n_4797
  · exact certified_n_4798
  · exact certified_n_4799

end PowerProducts
