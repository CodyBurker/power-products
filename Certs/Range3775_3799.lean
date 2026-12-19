import Mathlib.Tactic.IntervalCases
import Certs.N03775
import Certs.N03776
import Certs.N03777
import Certs.N03778
import Certs.N03779
import Certs.N03780
import Certs.N03781
import Certs.N03782
import Certs.N03783
import Certs.N03784
import Certs.N03785
import Certs.N03786
import Certs.N03787
import Certs.N03788
import Certs.N03789
import Certs.N03790
import Certs.N03791
import Certs.N03792
import Certs.N03793
import Certs.N03794
import Certs.N03795
import Certs.N03796
import Certs.N03797
import Certs.N03798
import Certs.N03799

/-! The range `[3775, 3799]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3775_3799 :
    ∀ n, 3775 ≤ n → n ≤ 3799 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3775
  · exact certified_n_3776
  · exact certified_n_3777
  · exact certified_n_3778
  · exact certified_n_3779
  · exact certified_n_3780
  · exact certified_n_3781
  · exact certified_n_3782
  · exact certified_n_3783
  · exact certified_n_3784
  · exact certified_n_3785
  · exact certified_n_3786
  · exact certified_n_3787
  · exact certified_n_3788
  · exact certified_n_3789
  · exact certified_n_3790
  · exact certified_n_3791
  · exact certified_n_3792
  · exact certified_n_3793
  · exact certified_n_3794
  · exact certified_n_3795
  · exact certified_n_3796
  · exact certified_n_3797
  · exact certified_n_3798
  · exact certified_n_3799

end PowerProducts
