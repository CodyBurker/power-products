import Mathlib.Tactic.IntervalCases
import Certs.N04300
import Certs.N04301
import Certs.N04302
import Certs.N04303
import Certs.N04304
import Certs.N04305
import Certs.N04306
import Certs.N04307
import Certs.N04308
import Certs.N04309
import Certs.N04310
import Certs.N04311
import Certs.N04312
import Certs.N04313
import Certs.N04314
import Certs.N04315
import Certs.N04316
import Certs.N04317
import Certs.N04318
import Certs.N04319
import Certs.N04320
import Certs.N04321
import Certs.N04322
import Certs.N04323
import Certs.N04324

/-! The range `[4300, 4324]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_4300_4324 :
    ∀ n, 4300 ≤ n → n ≤ 4324 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_4300
  · exact certified_n_4301
  · exact certified_n_4302
  · exact certified_n_4303
  · exact certified_n_4304
  · exact certified_n_4305
  · exact certified_n_4306
  · exact certified_n_4307
  · exact certified_n_4308
  · exact certified_n_4309
  · exact certified_n_4310
  · exact certified_n_4311
  · exact certified_n_4312
  · exact certified_n_4313
  · exact certified_n_4314
  · exact certified_n_4315
  · exact certified_n_4316
  · exact certified_n_4317
  · exact certified_n_4318
  · exact certified_n_4319
  · exact certified_n_4320
  · exact certified_n_4321
  · exact certified_n_4322
  · exact certified_n_4323
  · exact certified_n_4324

end PowerProducts
