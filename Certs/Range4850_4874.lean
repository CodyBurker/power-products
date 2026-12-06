import Mathlib.Tactic.IntervalCases
import Certs.N04850
import Certs.N04851
import Certs.N04852
import Certs.N04853
import Certs.N04854
import Certs.N04855
import Certs.N04856
import Certs.N04857
import Certs.N04858
import Certs.N04859
import Certs.N04860
import Certs.N04861
import Certs.N04862
import Certs.N04863
import Certs.N04864
import Certs.N04865
import Certs.N04866
import Certs.N04867
import Certs.N04868
import Certs.N04869
import Certs.N04870
import Certs.N04871
import Certs.N04872
import Certs.N04873
import Certs.N04874

/-! The range `[4850, 4874]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4850_4874 :
    ∀ n, 4850 ≤ n → n ≤ 4874 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4850
  · exact certified_n_4851
  · exact certified_n_4852
  · exact certified_n_4853
  · exact certified_n_4854
  · exact certified_n_4855
  · exact certified_n_4856
  · exact certified_n_4857
  · exact certified_n_4858
  · exact certified_n_4859
  · exact certified_n_4860
  · exact certified_n_4861
  · exact certified_n_4862
  · exact certified_n_4863
  · exact certified_n_4864
  · exact certified_n_4865
  · exact certified_n_4866
  · exact certified_n_4867
  · exact certified_n_4868
  · exact certified_n_4869
  · exact certified_n_4870
  · exact certified_n_4871
  · exact certified_n_4872
  · exact certified_n_4873
  · exact certified_n_4874

end PowerProducts
