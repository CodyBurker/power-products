import Mathlib.Tactic.IntervalCases
import Certs.N04400
import Certs.N04401
import Certs.N04402
import Certs.N04403
import Certs.N04404
import Certs.N04405
import Certs.N04406
import Certs.N04407
import Certs.N04408
import Certs.N04409
import Certs.N04410
import Certs.N04411
import Certs.N04412
import Certs.N04413
import Certs.N04414
import Certs.N04415
import Certs.N04416
import Certs.N04417
import Certs.N04418
import Certs.N04419
import Certs.N04420
import Certs.N04421
import Certs.N04422
import Certs.N04423
import Certs.N04424

/-! The range `[4400, 4424]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4400_4424 :
    ∀ n, 4400 ≤ n → n ≤ 4424 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4400
  · exact certified_n_4401
  · exact certified_n_4402
  · exact certified_n_4403
  · exact certified_n_4404
  · exact certified_n_4405
  · exact certified_n_4406
  · exact certified_n_4407
  · exact certified_n_4408
  · exact certified_n_4409
  · exact certified_n_4410
  · exact certified_n_4411
  · exact certified_n_4412
  · exact certified_n_4413
  · exact certified_n_4414
  · exact certified_n_4415
  · exact certified_n_4416
  · exact certified_n_4417
  · exact certified_n_4418
  · exact certified_n_4419
  · exact certified_n_4420
  · exact certified_n_4421
  · exact certified_n_4422
  · exact certified_n_4423
  · exact certified_n_4424

end PowerProducts
