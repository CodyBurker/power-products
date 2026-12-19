import Mathlib.Tactic.IntervalCases
import Certs.N02044
import Certs.N02045
import Certs.N02046
import Certs.N02047
import Certs.N02048
import Certs.N02049
import Certs.N02050
import Certs.N02051
import Certs.N02052
import Certs.N02053
import Certs.N02054
import Certs.N02055
import Certs.N02056
import Certs.N02057
import Certs.N02058
import Certs.N02059
import Certs.N02060
import Certs.N02061
import Certs.N02062
import Certs.N02063
import Certs.N02064
import Certs.N02065
import Certs.N02066
import Certs.N02067
import Certs.N02068

/-! The range `[2044, 2068]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2044_2068 :
    ∀ n, 2044 ≤ n → n ≤ 2068 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2044
  · exact certified_n_2045
  · exact certified_n_2046
  · exact certified_n_2047
  · exact certified_n_2048
  · exact certified_n_2049
  · exact certified_n_2050
  · exact certified_n_2051
  · exact certified_n_2052
  · exact certified_n_2053
  · exact certified_n_2054
  · exact certified_n_2055
  · exact certified_n_2056
  · exact certified_n_2057
  · exact certified_n_2058
  · exact certified_n_2059
  · exact certified_n_2060
  · exact certified_n_2061
  · exact certified_n_2062
  · exact certified_n_2063
  · exact certified_n_2064
  · exact certified_n_2065
  · exact certified_n_2066
  · exact certified_n_2067
  · exact certified_n_2068

end PowerProducts
