import Mathlib.Tactic.IntervalCases
import Certs.N04450
import Certs.N04451
import Certs.N04452
import Certs.N04453
import Certs.N04454
import Certs.N04455
import Certs.N04456
import Certs.N04457
import Certs.N04458
import Certs.N04459
import Certs.N04460
import Certs.N04461
import Certs.N04462
import Certs.N04463
import Certs.N04464
import Certs.N04465
import Certs.N04466
import Certs.N04467
import Certs.N04468
import Certs.N04469
import Certs.N04470
import Certs.N04471
import Certs.N04472
import Certs.N04473
import Certs.N04474

/-! The range `[4450, 4474]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4450_4474 :
    ∀ n, 4450 ≤ n → n ≤ 4474 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4450
  · exact certified_n_4451
  · exact certified_n_4452
  · exact certified_n_4453
  · exact certified_n_4454
  · exact certified_n_4455
  · exact certified_n_4456
  · exact certified_n_4457
  · exact certified_n_4458
  · exact certified_n_4459
  · exact certified_n_4460
  · exact certified_n_4461
  · exact certified_n_4462
  · exact certified_n_4463
  · exact certified_n_4464
  · exact certified_n_4465
  · exact certified_n_4466
  · exact certified_n_4467
  · exact certified_n_4468
  · exact certified_n_4469
  · exact certified_n_4470
  · exact certified_n_4471
  · exact certified_n_4472
  · exact certified_n_4473
  · exact certified_n_4474

end PowerProducts
