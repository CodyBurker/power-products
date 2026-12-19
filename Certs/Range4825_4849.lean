import Mathlib.Tactic.IntervalCases
import Certs.N04825
import Certs.N04826
import Certs.N04827
import Certs.N04828
import Certs.N04829
import Certs.N04830
import Certs.N04831
import Certs.N04832
import Certs.N04833
import Certs.N04834
import Certs.N04835
import Certs.N04836
import Certs.N04837
import Certs.N04838
import Certs.N04839
import Certs.N04840
import Certs.N04841
import Certs.N04842
import Certs.N04843
import Certs.N04844
import Certs.N04845
import Certs.N04846
import Certs.N04847
import Certs.N04848
import Certs.N04849

/-! The range `[4825, 4849]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4825_4849 :
    ∀ n, 4825 ≤ n → n ≤ 4849 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4825
  · exact certified_n_4826
  · exact certified_n_4827
  · exact certified_n_4828
  · exact certified_n_4829
  · exact certified_n_4830
  · exact certified_n_4831
  · exact certified_n_4832
  · exact certified_n_4833
  · exact certified_n_4834
  · exact certified_n_4835
  · exact certified_n_4836
  · exact certified_n_4837
  · exact certified_n_4838
  · exact certified_n_4839
  · exact certified_n_4840
  · exact certified_n_4841
  · exact certified_n_4842
  · exact certified_n_4843
  · exact certified_n_4844
  · exact certified_n_4845
  · exact certified_n_4846
  · exact certified_n_4847
  · exact certified_n_4848
  · exact certified_n_4849

end PowerProducts
