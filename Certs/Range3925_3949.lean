import Mathlib.Tactic.IntervalCases
import Certs.N03925
import Certs.N03926
import Certs.N03927
import Certs.N03928
import Certs.N03929
import Certs.N03930
import Certs.N03931
import Certs.N03932
import Certs.N03933
import Certs.N03934
import Certs.N03935
import Certs.N03936
import Certs.N03937
import Certs.N03938
import Certs.N03939
import Certs.N03940
import Certs.N03941
import Certs.N03942
import Certs.N03943
import Certs.N03944
import Certs.N03945
import Certs.N03946
import Certs.N03947
import Certs.N03948
import Certs.N03949

/-! The range `[3925, 3949]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3925_3949 :
    ∀ n, 3925 ≤ n → n ≤ 3949 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3925
  · exact certified_n_3926
  · exact certified_n_3927
  · exact certified_n_3928
  · exact certified_n_3929
  · exact certified_n_3930
  · exact certified_n_3931
  · exact certified_n_3932
  · exact certified_n_3933
  · exact certified_n_3934
  · exact certified_n_3935
  · exact certified_n_3936
  · exact certified_n_3937
  · exact certified_n_3938
  · exact certified_n_3939
  · exact certified_n_3940
  · exact certified_n_3941
  · exact certified_n_3942
  · exact certified_n_3943
  · exact certified_n_3944
  · exact certified_n_3945
  · exact certified_n_3946
  · exact certified_n_3947
  · exact certified_n_3948
  · exact certified_n_3949

end PowerProducts
