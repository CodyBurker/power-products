import Mathlib.Tactic.IntervalCases
import Certs.N01944
import Certs.N01945
import Certs.N01946
import Certs.N01947
import Certs.N01948
import Certs.N01949
import Certs.N01950
import Certs.N01951
import Certs.N01952
import Certs.N01953
import Certs.N01954
import Certs.N01955
import Certs.N01956
import Certs.N01957
import Certs.N01958
import Certs.N01959
import Certs.N01960
import Certs.N01961
import Certs.N01962
import Certs.N01963
import Certs.N01964
import Certs.N01965
import Certs.N01966
import Certs.N01967
import Certs.N01968

/-! The range `[1944, 1968]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1944_1968 :
    ∀ n, 1944 ≤ n → n ≤ 1968 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1944
  · exact certified_n_1945
  · exact certified_n_1946
  · exact certified_n_1947
  · exact certified_n_1948
  · exact certified_n_1949
  · exact certified_n_1950
  · exact certified_n_1951
  · exact certified_n_1952
  · exact certified_n_1953
  · exact certified_n_1954
  · exact certified_n_1955
  · exact certified_n_1956
  · exact certified_n_1957
  · exact certified_n_1958
  · exact certified_n_1959
  · exact certified_n_1960
  · exact certified_n_1961
  · exact certified_n_1962
  · exact certified_n_1963
  · exact certified_n_1964
  · exact certified_n_1965
  · exact certified_n_1966
  · exact certified_n_1967
  · exact certified_n_1968

end PowerProducts
