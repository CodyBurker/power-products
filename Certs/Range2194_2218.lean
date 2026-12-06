import Mathlib.Tactic.IntervalCases
import Certs.N02194
import Certs.N02195
import Certs.N02196
import Certs.N02197
import Certs.N02198
import Certs.N02199
import Certs.N02200
import Certs.N02201
import Certs.N02202
import Certs.N02203
import Certs.N02204
import Certs.N02205
import Certs.N02206
import Certs.N02207
import Certs.N02208
import Certs.N02209
import Certs.N02210
import Certs.N02211
import Certs.N02212
import Certs.N02213
import Certs.N02214
import Certs.N02215
import Certs.N02216
import Certs.N02217
import Certs.N02218

/-! The range `[2194, 2218]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2194_2218 :
    ∀ n, 2194 ≤ n → n ≤ 2218 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2194
  · exact certified_n_2195
  · exact certified_n_2196
  · exact certified_n_2197
  · exact certified_n_2198
  · exact certified_n_2199
  · exact certified_n_2200
  · exact certified_n_2201
  · exact certified_n_2202
  · exact certified_n_2203
  · exact certified_n_2204
  · exact certified_n_2205
  · exact certified_n_2206
  · exact certified_n_2207
  · exact certified_n_2208
  · exact certified_n_2209
  · exact certified_n_2210
  · exact certified_n_2211
  · exact certified_n_2212
  · exact certified_n_2213
  · exact certified_n_2214
  · exact certified_n_2215
  · exact certified_n_2216
  · exact certified_n_2217
  · exact certified_n_2218

end PowerProducts
