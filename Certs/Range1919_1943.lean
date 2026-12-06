import Mathlib.Tactic.IntervalCases
import Certs.N01919
import Certs.N01920
import Certs.N01921
import Certs.N01922
import Certs.N01923
import Certs.N01924
import Certs.N01925
import Certs.N01926
import Certs.N01927
import Certs.N01928
import Certs.N01929
import Certs.N01930
import Certs.N01931
import Certs.N01932
import Certs.N01933
import Certs.N01934
import Certs.N01935
import Certs.N01936
import Certs.N01937
import Certs.N01938
import Certs.N01939
import Certs.N01940
import Certs.N01941
import Certs.N01942
import Certs.N01943

/-! The range `[1919, 1943]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1919_1943 :
    ∀ n, 1919 ≤ n → n ≤ 1943 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1919
  · exact certified_n_1920
  · exact certified_n_1921
  · exact certified_n_1922
  · exact certified_n_1923
  · exact certified_n_1924
  · exact certified_n_1925
  · exact certified_n_1926
  · exact certified_n_1927
  · exact certified_n_1928
  · exact certified_n_1929
  · exact certified_n_1930
  · exact certified_n_1931
  · exact certified_n_1932
  · exact certified_n_1933
  · exact certified_n_1934
  · exact certified_n_1935
  · exact certified_n_1936
  · exact certified_n_1937
  · exact certified_n_1938
  · exact certified_n_1939
  · exact certified_n_1940
  · exact certified_n_1941
  · exact certified_n_1942
  · exact certified_n_1943

end PowerProducts
