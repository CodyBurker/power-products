import Mathlib.Tactic.IntervalCases
import Certs.N03300
import Certs.N03301
import Certs.N03302
import Certs.N03303
import Certs.N03304
import Certs.N03305
import Certs.N03306
import Certs.N03307
import Certs.N03308
import Certs.N03309
import Certs.N03310
import Certs.N03311
import Certs.N03312
import Certs.N03313
import Certs.N03314
import Certs.N03315
import Certs.N03316
import Certs.N03317
import Certs.N03318
import Certs.N03319
import Certs.N03320
import Certs.N03321
import Certs.N03322
import Certs.N03323
import Certs.N03324

/-! The range `[3300, 3324]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3300_3324 :
    ∀ n, 3300 ≤ n → n ≤ 3324 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3300
  · exact certified_n_3301
  · exact certified_n_3302
  · exact certified_n_3303
  · exact certified_n_3304
  · exact certified_n_3305
  · exact certified_n_3306
  · exact certified_n_3307
  · exact certified_n_3308
  · exact certified_n_3309
  · exact certified_n_3310
  · exact certified_n_3311
  · exact certified_n_3312
  · exact certified_n_3313
  · exact certified_n_3314
  · exact certified_n_3315
  · exact certified_n_3316
  · exact certified_n_3317
  · exact certified_n_3318
  · exact certified_n_3319
  · exact certified_n_3320
  · exact certified_n_3321
  · exact certified_n_3322
  · exact certified_n_3323
  · exact certified_n_3324

end PowerProducts
