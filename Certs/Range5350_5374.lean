import Mathlib.Tactic.IntervalCases
import Certs.N05350
import Certs.N05351
import Certs.N05352
import Certs.N05353
import Certs.N05354
import Certs.N05355
import Certs.N05356
import Certs.N05357
import Certs.N05358
import Certs.N05359
import Certs.N05360
import Certs.N05361
import Certs.N05362
import Certs.N05363
import Certs.N05364
import Certs.N05365
import Certs.N05366
import Certs.N05367
import Certs.N05368
import Certs.N05369
import Certs.N05370
import Certs.N05371
import Certs.N05372
import Certs.N05373
import Certs.N05374

/-! The range `[5350, 5374]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_5350_5374 :
    ∀ n, 5350 ≤ n → n ≤ 5374 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_5350
  · exact certified_n_5351
  · exact certified_n_5352
  · exact certified_n_5353
  · exact certified_n_5354
  · exact certified_n_5355
  · exact certified_n_5356
  · exact certified_n_5357
  · exact certified_n_5358
  · exact certified_n_5359
  · exact certified_n_5360
  · exact certified_n_5361
  · exact certified_n_5362
  · exact certified_n_5363
  · exact certified_n_5364
  · exact certified_n_5365
  · exact certified_n_5366
  · exact certified_n_5367
  · exact certified_n_5368
  · exact certified_n_5369
  · exact certified_n_5370
  · exact certified_n_5371
  · exact certified_n_5372
  · exact certified_n_5373
  · exact certified_n_5374

end PowerProducts
