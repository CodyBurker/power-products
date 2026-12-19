import Mathlib.Tactic.IntervalCases
import Certs.N04800
import Certs.N04801
import Certs.N04802
import Certs.N04803
import Certs.N04804
import Certs.N04805
import Certs.N04806
import Certs.N04807
import Certs.N04808
import Certs.N04809
import Certs.N04810
import Certs.N04811
import Certs.N04812
import Certs.N04813
import Certs.N04814
import Certs.N04815
import Certs.N04816
import Certs.N04817
import Certs.N04818
import Certs.N04819
import Certs.N04820
import Certs.N04821
import Certs.N04822
import Certs.N04823
import Certs.N04824

/-! The range `[4800, 4824]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4800_4824 :
    ∀ n, 4800 ≤ n → n ≤ 4824 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4800
  · exact certified_n_4801
  · exact certified_n_4802
  · exact certified_n_4803
  · exact certified_n_4804
  · exact certified_n_4805
  · exact certified_n_4806
  · exact certified_n_4807
  · exact certified_n_4808
  · exact certified_n_4809
  · exact certified_n_4810
  · exact certified_n_4811
  · exact certified_n_4812
  · exact certified_n_4813
  · exact certified_n_4814
  · exact certified_n_4815
  · exact certified_n_4816
  · exact certified_n_4817
  · exact certified_n_4818
  · exact certified_n_4819
  · exact certified_n_4820
  · exact certified_n_4821
  · exact certified_n_4822
  · exact certified_n_4823
  · exact certified_n_4824

end PowerProducts
