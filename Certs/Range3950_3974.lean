import Mathlib.Tactic.IntervalCases
import Certs.N03950
import Certs.N03951
import Certs.N03952
import Certs.N03953
import Certs.N03954
import Certs.N03955
import Certs.N03956
import Certs.N03957
import Certs.N03958
import Certs.N03959
import Certs.N03960
import Certs.N03961
import Certs.N03962
import Certs.N03963
import Certs.N03964
import Certs.N03965
import Certs.N03966
import Certs.N03967
import Certs.N03968
import Certs.N03969
import Certs.N03970
import Certs.N03971
import Certs.N03972
import Certs.N03973
import Certs.N03974

/-! The range `[3950, 3974]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3950_3974 :
    ∀ n, 3950 ≤ n → n ≤ 3974 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3950
  · exact certified_n_3951
  · exact certified_n_3952
  · exact certified_n_3953
  · exact certified_n_3954
  · exact certified_n_3955
  · exact certified_n_3956
  · exact certified_n_3957
  · exact certified_n_3958
  · exact certified_n_3959
  · exact certified_n_3960
  · exact certified_n_3961
  · exact certified_n_3962
  · exact certified_n_3963
  · exact certified_n_3964
  · exact certified_n_3965
  · exact certified_n_3966
  · exact certified_n_3967
  · exact certified_n_3968
  · exact certified_n_3969
  · exact certified_n_3970
  · exact certified_n_3971
  · exact certified_n_3972
  · exact certified_n_3973
  · exact certified_n_3974

end PowerProducts
