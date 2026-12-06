import Mathlib.Tactic.IntervalCases
import Certs.N03825
import Certs.N03826
import Certs.N03827
import Certs.N03828
import Certs.N03829
import Certs.N03830
import Certs.N03831
import Certs.N03832
import Certs.N03833
import Certs.N03834
import Certs.N03835
import Certs.N03836
import Certs.N03837
import Certs.N03838
import Certs.N03839
import Certs.N03840
import Certs.N03841
import Certs.N03842
import Certs.N03843
import Certs.N03844
import Certs.N03845
import Certs.N03846
import Certs.N03847
import Certs.N03848
import Certs.N03849

/-! The range `[3825, 3849]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3825_3849 :
    ∀ n, 3825 ≤ n → n ≤ 3849 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3825
  · exact certified_n_3826
  · exact certified_n_3827
  · exact certified_n_3828
  · exact certified_n_3829
  · exact certified_n_3830
  · exact certified_n_3831
  · exact certified_n_3832
  · exact certified_n_3833
  · exact certified_n_3834
  · exact certified_n_3835
  · exact certified_n_3836
  · exact certified_n_3837
  · exact certified_n_3838
  · exact certified_n_3839
  · exact certified_n_3840
  · exact certified_n_3841
  · exact certified_n_3842
  · exact certified_n_3843
  · exact certified_n_3844
  · exact certified_n_3845
  · exact certified_n_3846
  · exact certified_n_3847
  · exact certified_n_3848
  · exact certified_n_3849

end PowerProducts
