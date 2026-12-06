import Mathlib.Tactic.IntervalCases
import Certs.N03975
import Certs.N03976
import Certs.N03977
import Certs.N03978
import Certs.N03979
import Certs.N03980
import Certs.N03981
import Certs.N03982
import Certs.N03983
import Certs.N03984
import Certs.N03985
import Certs.N03986
import Certs.N03987
import Certs.N03988
import Certs.N03989
import Certs.N03990
import Certs.N03991
import Certs.N03992
import Certs.N03993
import Certs.N03994
import Certs.N03995
import Certs.N03996
import Certs.N03997
import Certs.N03998
import Certs.N03999

/-! The range `[3975, 3999]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3975_3999 :
    ∀ n, 3975 ≤ n → n ≤ 3999 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3975
  · exact certified_n_3976
  · exact certified_n_3977
  · exact certified_n_3978
  · exact certified_n_3979
  · exact certified_n_3980
  · exact certified_n_3981
  · exact certified_n_3982
  · exact certified_n_3983
  · exact certified_n_3984
  · exact certified_n_3985
  · exact certified_n_3986
  · exact certified_n_3987
  · exact certified_n_3988
  · exact certified_n_3989
  · exact certified_n_3990
  · exact certified_n_3991
  · exact certified_n_3992
  · exact certified_n_3993
  · exact certified_n_3994
  · exact certified_n_3995
  · exact certified_n_3996
  · exact certified_n_3997
  · exact certified_n_3998
  · exact certified_n_3999

end PowerProducts
