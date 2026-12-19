import Mathlib.Tactic.IntervalCases
import Certs.N04500
import Certs.N04501
import Certs.N04502
import Certs.N04503
import Certs.N04504
import Certs.N04505
import Certs.N04506
import Certs.N04507
import Certs.N04508
import Certs.N04509
import Certs.N04510
import Certs.N04511
import Certs.N04512
import Certs.N04513
import Certs.N04514
import Certs.N04515
import Certs.N04516
import Certs.N04517
import Certs.N04518
import Certs.N04519
import Certs.N04520
import Certs.N04521
import Certs.N04522
import Certs.N04523
import Certs.N04524

/-! The range `[4500, 4524]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4500_4524 :
    ∀ n, 4500 ≤ n → n ≤ 4524 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4500
  · exact certified_n_4501
  · exact certified_n_4502
  · exact certified_n_4503
  · exact certified_n_4504
  · exact certified_n_4505
  · exact certified_n_4506
  · exact certified_n_4507
  · exact certified_n_4508
  · exact certified_n_4509
  · exact certified_n_4510
  · exact certified_n_4511
  · exact certified_n_4512
  · exact certified_n_4513
  · exact certified_n_4514
  · exact certified_n_4515
  · exact certified_n_4516
  · exact certified_n_4517
  · exact certified_n_4518
  · exact certified_n_4519
  · exact certified_n_4520
  · exact certified_n_4521
  · exact certified_n_4522
  · exact certified_n_4523
  · exact certified_n_4524

end PowerProducts
