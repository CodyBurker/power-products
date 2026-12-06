import Mathlib.Tactic.IntervalCases
import Certs.N01894
import Certs.N01895
import Certs.N01896
import Certs.N01897
import Certs.N01898
import Certs.N01899
import Certs.N01900
import Certs.N01901
import Certs.N01902
import Certs.N01903
import Certs.N01904
import Certs.N01905
import Certs.N01906
import Certs.N01907
import Certs.N01908
import Certs.N01909
import Certs.N01910
import Certs.N01911
import Certs.N01912
import Certs.N01913
import Certs.N01914
import Certs.N01915
import Certs.N01916
import Certs.N01917
import Certs.N01918

/-! The range `[1894, 1918]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1894_1918 :
    ∀ n, 1894 ≤ n → n ≤ 1918 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1894
  · exact certified_n_1895
  · exact certified_n_1896
  · exact certified_n_1897
  · exact certified_n_1898
  · exact certified_n_1899
  · exact certified_n_1900
  · exact certified_n_1901
  · exact certified_n_1902
  · exact certified_n_1903
  · exact certified_n_1904
  · exact certified_n_1905
  · exact certified_n_1906
  · exact certified_n_1907
  · exact certified_n_1908
  · exact certified_n_1909
  · exact certified_n_1910
  · exact certified_n_1911
  · exact certified_n_1912
  · exact certified_n_1913
  · exact certified_n_1914
  · exact certified_n_1915
  · exact certified_n_1916
  · exact certified_n_1917
  · exact certified_n_1918

end PowerProducts
