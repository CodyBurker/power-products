import Mathlib.Tactic.IntervalCases
import Certs.N05275
import Certs.N05276
import Certs.N05277
import Certs.N05278
import Certs.N05279
import Certs.N05280
import Certs.N05281
import Certs.N05282
import Certs.N05283
import Certs.N05284
import Certs.N05285
import Certs.N05286
import Certs.N05287
import Certs.N05288
import Certs.N05289
import Certs.N05290
import Certs.N05291
import Certs.N05292
import Certs.N05293
import Certs.N05294
import Certs.N05295
import Certs.N05296
import Certs.N05297
import Certs.N05298
import Certs.N05299

/-! The range `[5275, 5299]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5275_5299 :
    ∀ n, 5275 ≤ n → n ≤ 5299 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5275
  · exact certified_n_5276
  · exact certified_n_5277
  · exact certified_n_5278
  · exact certified_n_5279
  · exact certified_n_5280
  · exact certified_n_5281
  · exact certified_n_5282
  · exact certified_n_5283
  · exact certified_n_5284
  · exact certified_n_5285
  · exact certified_n_5286
  · exact certified_n_5287
  · exact certified_n_5288
  · exact certified_n_5289
  · exact certified_n_5290
  · exact certified_n_5291
  · exact certified_n_5292
  · exact certified_n_5293
  · exact certified_n_5294
  · exact certified_n_5295
  · exact certified_n_5296
  · exact certified_n_5297
  · exact certified_n_5298
  · exact certified_n_5299

end PowerProducts
