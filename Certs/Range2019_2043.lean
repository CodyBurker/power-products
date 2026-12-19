import Mathlib.Tactic.IntervalCases
import Certs.N02019
import Certs.N02020
import Certs.N02021
import Certs.N02022
import Certs.N02023
import Certs.N02024
import Certs.N02025
import Certs.N02026
import Certs.N02027
import Certs.N02028
import Certs.N02029
import Certs.N02030
import Certs.N02031
import Certs.N02032
import Certs.N02033
import Certs.N02034
import Certs.N02035
import Certs.N02036
import Certs.N02037
import Certs.N02038
import Certs.N02039
import Certs.N02040
import Certs.N02041
import Certs.N02042
import Certs.N02043

/-! The range `[2019, 2043]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2019_2043 :
    ∀ n, 2019 ≤ n → n ≤ 2043 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2019
  · exact certified_n_2020
  · exact certified_n_2021
  · exact certified_n_2022
  · exact certified_n_2023
  · exact certified_n_2024
  · exact certified_n_2025
  · exact certified_n_2026
  · exact certified_n_2027
  · exact certified_n_2028
  · exact certified_n_2029
  · exact certified_n_2030
  · exact certified_n_2031
  · exact certified_n_2032
  · exact certified_n_2033
  · exact certified_n_2034
  · exact certified_n_2035
  · exact certified_n_2036
  · exact certified_n_2037
  · exact certified_n_2038
  · exact certified_n_2039
  · exact certified_n_2040
  · exact certified_n_2041
  · exact certified_n_2042
  · exact certified_n_2043

end PowerProducts
