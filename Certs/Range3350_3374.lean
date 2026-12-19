import Mathlib.Tactic.IntervalCases
import Certs.N03350
import Certs.N03351
import Certs.N03352
import Certs.N03353
import Certs.N03354
import Certs.N03355
import Certs.N03356
import Certs.N03357
import Certs.N03358
import Certs.N03359
import Certs.N03360
import Certs.N03361
import Certs.N03362
import Certs.N03363
import Certs.N03364
import Certs.N03365
import Certs.N03366
import Certs.N03367
import Certs.N03368
import Certs.N03369
import Certs.N03370
import Certs.N03371
import Certs.N03372
import Certs.N03373
import Certs.N03374

/-! The range `[3350, 3374]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_3350_3374 :
    ∀ n, 3350 ≤ n → n ≤ 3374 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_3350
  · exact certified_n_3351
  · exact certified_n_3352
  · exact certified_n_3353
  · exact certified_n_3354
  · exact certified_n_3355
  · exact certified_n_3356
  · exact certified_n_3357
  · exact certified_n_3358
  · exact certified_n_3359
  · exact certified_n_3360
  · exact certified_n_3361
  · exact certified_n_3362
  · exact certified_n_3363
  · exact certified_n_3364
  · exact certified_n_3365
  · exact certified_n_3366
  · exact certified_n_3367
  · exact certified_n_3368
  · exact certified_n_3369
  · exact certified_n_3370
  · exact certified_n_3371
  · exact certified_n_3372
  · exact certified_n_3373
  · exact certified_n_3374

end PowerProducts
