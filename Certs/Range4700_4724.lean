import Mathlib.Tactic.IntervalCases
import Certs.N04700
import Certs.N04701
import Certs.N04702
import Certs.N04703
import Certs.N04704
import Certs.N04705
import Certs.N04706
import Certs.N04707
import Certs.N04708
import Certs.N04709
import Certs.N04710
import Certs.N04711
import Certs.N04712
import Certs.N04713
import Certs.N04714
import Certs.N04715
import Certs.N04716
import Certs.N04717
import Certs.N04718
import Certs.N04719
import Certs.N04720
import Certs.N04721
import Certs.N04722
import Certs.N04723
import Certs.N04724

/-! The range `[4700, 4724]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4700_4724 :
    ∀ n, 4700 ≤ n → n ≤ 4724 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4700
  · exact certified_n_4701
  · exact certified_n_4702
  · exact certified_n_4703
  · exact certified_n_4704
  · exact certified_n_4705
  · exact certified_n_4706
  · exact certified_n_4707
  · exact certified_n_4708
  · exact certified_n_4709
  · exact certified_n_4710
  · exact certified_n_4711
  · exact certified_n_4712
  · exact certified_n_4713
  · exact certified_n_4714
  · exact certified_n_4715
  · exact certified_n_4716
  · exact certified_n_4717
  · exact certified_n_4718
  · exact certified_n_4719
  · exact certified_n_4720
  · exact certified_n_4721
  · exact certified_n_4722
  · exact certified_n_4723
  · exact certified_n_4724

end PowerProducts
