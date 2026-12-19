import Mathlib.Tactic.IntervalCases
import Certs.N01844
import Certs.N01845
import Certs.N01846
import Certs.N01847
import Certs.N01848
import Certs.N01849
import Certs.N01850
import Certs.N01851
import Certs.N01852
import Certs.N01853
import Certs.N01854
import Certs.N01855
import Certs.N01856
import Certs.N01857
import Certs.N01858
import Certs.N01859
import Certs.N01860
import Certs.N01861
import Certs.N01862
import Certs.N01863
import Certs.N01864
import Certs.N01865
import Certs.N01866
import Certs.N01867
import Certs.N01868

/-! The range `[1844, 1868]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1844_1868 :
    ∀ n, 1844 ≤ n → n ≤ 1868 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1844
  · exact certified_n_1845
  · exact certified_n_1846
  · exact certified_n_1847
  · exact certified_n_1848
  · exact certified_n_1849
  · exact certified_n_1850
  · exact certified_n_1851
  · exact certified_n_1852
  · exact certified_n_1853
  · exact certified_n_1854
  · exact certified_n_1855
  · exact certified_n_1856
  · exact certified_n_1857
  · exact certified_n_1858
  · exact certified_n_1859
  · exact certified_n_1860
  · exact certified_n_1861
  · exact certified_n_1862
  · exact certified_n_1863
  · exact certified_n_1864
  · exact certified_n_1865
  · exact certified_n_1866
  · exact certified_n_1867
  · exact certified_n_1868

end PowerProducts
