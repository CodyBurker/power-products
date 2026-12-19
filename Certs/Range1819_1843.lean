import Mathlib.Tactic.IntervalCases
import Certs.N01819
import Certs.N01820
import Certs.N01821
import Certs.N01822
import Certs.N01823
import Certs.N01824
import Certs.N01825
import Certs.N01826
import Certs.N01827
import Certs.N01828
import Certs.N01829
import Certs.N01830
import Certs.N01831
import Certs.N01832
import Certs.N01833
import Certs.N01834
import Certs.N01835
import Certs.N01836
import Certs.N01837
import Certs.N01838
import Certs.N01839
import Certs.N01840
import Certs.N01841
import Certs.N01842
import Certs.N01843

/-! The range `[1819, 1843]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1819_1843 :
    ∀ n, 1819 ≤ n → n ≤ 1843 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1819
  · exact certified_n_1820
  · exact certified_n_1821
  · exact certified_n_1822
  · exact certified_n_1823
  · exact certified_n_1824
  · exact certified_n_1825
  · exact certified_n_1826
  · exact certified_n_1827
  · exact certified_n_1828
  · exact certified_n_1829
  · exact certified_n_1830
  · exact certified_n_1831
  · exact certified_n_1832
  · exact certified_n_1833
  · exact certified_n_1834
  · exact certified_n_1835
  · exact certified_n_1836
  · exact certified_n_1837
  · exact certified_n_1838
  · exact certified_n_1839
  · exact certified_n_1840
  · exact certified_n_1841
  · exact certified_n_1842
  · exact certified_n_1843

end PowerProducts
