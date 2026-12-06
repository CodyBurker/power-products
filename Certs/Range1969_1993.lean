import Mathlib.Tactic.IntervalCases
import Certs.N01969
import Certs.N01970
import Certs.N01971
import Certs.N01972
import Certs.N01973
import Certs.N01974
import Certs.N01975
import Certs.N01976
import Certs.N01977
import Certs.N01978
import Certs.N01979
import Certs.N01980
import Certs.N01981
import Certs.N01982
import Certs.N01983
import Certs.N01984
import Certs.N01985
import Certs.N01986
import Certs.N01987
import Certs.N01988
import Certs.N01989
import Certs.N01990
import Certs.N01991
import Certs.N01992
import Certs.N01993

/-! The range `[1969, 1993]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1969_1993 :
    ∀ n, 1969 ≤ n → n ≤ 1993 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1969
  · exact certified_n_1970
  · exact certified_n_1971
  · exact certified_n_1972
  · exact certified_n_1973
  · exact certified_n_1974
  · exact certified_n_1975
  · exact certified_n_1976
  · exact certified_n_1977
  · exact certified_n_1978
  · exact certified_n_1979
  · exact certified_n_1980
  · exact certified_n_1981
  · exact certified_n_1982
  · exact certified_n_1983
  · exact certified_n_1984
  · exact certified_n_1985
  · exact certified_n_1986
  · exact certified_n_1987
  · exact certified_n_1988
  · exact certified_n_1989
  · exact certified_n_1990
  · exact certified_n_1991
  · exact certified_n_1992
  · exact certified_n_1993

end PowerProducts
