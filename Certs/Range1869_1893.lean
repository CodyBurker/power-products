import Mathlib.Tactic.IntervalCases
import Certs.N01869
import Certs.N01870
import Certs.N01871
import Certs.N01872
import Certs.N01873
import Certs.N01874
import Certs.N01875
import Certs.N01876
import Certs.N01877
import Certs.N01878
import Certs.N01879
import Certs.N01880
import Certs.N01881
import Certs.N01882
import Certs.N01883
import Certs.N01884
import Certs.N01885
import Certs.N01886
import Certs.N01887
import Certs.N01888
import Certs.N01889
import Certs.N01890
import Certs.N01891
import Certs.N01892
import Certs.N01893

/-! The range `[1869, 1893]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1869_1893 :
    ∀ n, 1869 ≤ n → n ≤ 1893 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1869
  · exact certified_n_1870
  · exact certified_n_1871
  · exact certified_n_1872
  · exact certified_n_1873
  · exact certified_n_1874
  · exact certified_n_1875
  · exact certified_n_1876
  · exact certified_n_1877
  · exact certified_n_1878
  · exact certified_n_1879
  · exact certified_n_1880
  · exact certified_n_1881
  · exact certified_n_1882
  · exact certified_n_1883
  · exact certified_n_1884
  · exact certified_n_1885
  · exact certified_n_1886
  · exact certified_n_1887
  · exact certified_n_1888
  · exact certified_n_1889
  · exact certified_n_1890
  · exact certified_n_1891
  · exact certified_n_1892
  · exact certified_n_1893

end PowerProducts
