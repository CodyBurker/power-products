import Mathlib.Tactic.IntervalCases
import Certs.N03275
import Certs.N03276
import Certs.N03277
import Certs.N03278
import Certs.N03279
import Certs.N03280
import Certs.N03281
import Certs.N03282
import Certs.N03283
import Certs.N03284
import Certs.N03285
import Certs.N03286
import Certs.N03287
import Certs.N03288
import Certs.N03289
import Certs.N03290
import Certs.N03291
import Certs.N03292
import Certs.N03293
import Certs.N03294
import Certs.N03295
import Certs.N03296
import Certs.N03297
import Certs.N03298
import Certs.N03299

/-! The range `[3275, 3299]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3275_3299 :
    ∀ n, 3275 ≤ n → n ≤ 3299 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3275
  · exact certified_n_3276
  · exact certified_n_3277
  · exact certified_n_3278
  · exact certified_n_3279
  · exact certified_n_3280
  · exact certified_n_3281
  · exact certified_n_3282
  · exact certified_n_3283
  · exact certified_n_3284
  · exact certified_n_3285
  · exact certified_n_3286
  · exact certified_n_3287
  · exact certified_n_3288
  · exact certified_n_3289
  · exact certified_n_3290
  · exact certified_n_3291
  · exact certified_n_3292
  · exact certified_n_3293
  · exact certified_n_3294
  · exact certified_n_3295
  · exact certified_n_3296
  · exact certified_n_3297
  · exact certified_n_3298
  · exact certified_n_3299

end PowerProducts
