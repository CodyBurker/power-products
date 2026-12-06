import Mathlib.Tactic.IntervalCases
import Certs.N03900
import Certs.N03901
import Certs.N03902
import Certs.N03903
import Certs.N03904
import Certs.N03905
import Certs.N03906
import Certs.N03907
import Certs.N03908
import Certs.N03909
import Certs.N03910
import Certs.N03911
import Certs.N03912
import Certs.N03913
import Certs.N03914
import Certs.N03915
import Certs.N03916
import Certs.N03917
import Certs.N03918
import Certs.N03919
import Certs.N03920
import Certs.N03921
import Certs.N03922
import Certs.N03923
import Certs.N03924

/-! The range `[3900, 3924]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3900_3924 :
    ∀ n, 3900 ≤ n → n ≤ 3924 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3900
  · exact certified_n_3901
  · exact certified_n_3902
  · exact certified_n_3903
  · exact certified_n_3904
  · exact certified_n_3905
  · exact certified_n_3906
  · exact certified_n_3907
  · exact certified_n_3908
  · exact certified_n_3909
  · exact certified_n_3910
  · exact certified_n_3911
  · exact certified_n_3912
  · exact certified_n_3913
  · exact certified_n_3914
  · exact certified_n_3915
  · exact certified_n_3916
  · exact certified_n_3917
  · exact certified_n_3918
  · exact certified_n_3919
  · exact certified_n_3920
  · exact certified_n_3921
  · exact certified_n_3922
  · exact certified_n_3923
  · exact certified_n_3924

end PowerProducts
