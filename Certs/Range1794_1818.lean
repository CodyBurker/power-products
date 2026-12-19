import Mathlib.Tactic.IntervalCases
import Certs.N01794
import Certs.N01795
import Certs.N01796
import Certs.N01797
import Certs.N01798
import Certs.N01799
import Certs.N01800
import Certs.N01801
import Certs.N01802
import Certs.N01803
import Certs.N01804
import Certs.N01805
import Certs.N01806
import Certs.N01807
import Certs.N01808
import Certs.N01809
import Certs.N01810
import Certs.N01811
import Certs.N01812
import Certs.N01813
import Certs.N01814
import Certs.N01815
import Certs.N01816
import Certs.N01817
import Certs.N01818

/-! The range `[1794, 1818]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1794_1818 :
    ∀ n, 1794 ≤ n → n ≤ 1818 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1794
  · exact certified_n_1795
  · exact certified_n_1796
  · exact certified_n_1797
  · exact certified_n_1798
  · exact certified_n_1799
  · exact certified_n_1800
  · exact certified_n_1801
  · exact certified_n_1802
  · exact certified_n_1803
  · exact certified_n_1804
  · exact certified_n_1805
  · exact certified_n_1806
  · exact certified_n_1807
  · exact certified_n_1808
  · exact certified_n_1809
  · exact certified_n_1810
  · exact certified_n_1811
  · exact certified_n_1812
  · exact certified_n_1813
  · exact certified_n_1814
  · exact certified_n_1815
  · exact certified_n_1816
  · exact certified_n_1817
  · exact certified_n_1818

end PowerProducts
