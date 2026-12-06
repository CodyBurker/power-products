import Mathlib.Tactic.IntervalCases
import Certs.N03250
import Certs.N03251
import Certs.N03252
import Certs.N03253
import Certs.N03254
import Certs.N03255
import Certs.N03256
import Certs.N03257
import Certs.N03258
import Certs.N03259
import Certs.N03260
import Certs.N03261
import Certs.N03262
import Certs.N03263
import Certs.N03264
import Certs.N03265
import Certs.N03266
import Certs.N03267
import Certs.N03268
import Certs.N03269
import Certs.N03270
import Certs.N03271
import Certs.N03272
import Certs.N03273
import Certs.N03274

/-! The range `[3250, 3274]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3250_3274 :
    ∀ n, 3250 ≤ n → n ≤ 3274 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3250
  · exact certified_n_3251
  · exact certified_n_3252
  · exact certified_n_3253
  · exact certified_n_3254
  · exact certified_n_3255
  · exact certified_n_3256
  · exact certified_n_3257
  · exact certified_n_3258
  · exact certified_n_3259
  · exact certified_n_3260
  · exact certified_n_3261
  · exact certified_n_3262
  · exact certified_n_3263
  · exact certified_n_3264
  · exact certified_n_3265
  · exact certified_n_3266
  · exact certified_n_3267
  · exact certified_n_3268
  · exact certified_n_3269
  · exact certified_n_3270
  · exact certified_n_3271
  · exact certified_n_3272
  · exact certified_n_3273
  · exact certified_n_3274

end PowerProducts
