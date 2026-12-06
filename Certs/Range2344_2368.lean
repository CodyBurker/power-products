import Mathlib.Tactic.IntervalCases
import Certs.N02344
import Certs.N02345
import Certs.N02346
import Certs.N02347
import Certs.N02348
import Certs.N02349
import Certs.N02350
import Certs.N02351
import Certs.N02352
import Certs.N02353
import Certs.N02354
import Certs.N02355
import Certs.N02356
import Certs.N02357
import Certs.N02358
import Certs.N02359
import Certs.N02360
import Certs.N02361
import Certs.N02362
import Certs.N02363
import Certs.N02364
import Certs.N02365
import Certs.N02366
import Certs.N02367
import Certs.N02368

/-! The range `[2344, 2368]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2344_2368 :
    ∀ n, 2344 ≤ n → n ≤ 2368 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2344
  · exact certified_n_2345
  · exact certified_n_2346
  · exact certified_n_2347
  · exact certified_n_2348
  · exact certified_n_2349
  · exact certified_n_2350
  · exact certified_n_2351
  · exact certified_n_2352
  · exact certified_n_2353
  · exact certified_n_2354
  · exact certified_n_2355
  · exact certified_n_2356
  · exact certified_n_2357
  · exact certified_n_2358
  · exact certified_n_2359
  · exact certified_n_2360
  · exact certified_n_2361
  · exact certified_n_2362
  · exact certified_n_2363
  · exact certified_n_2364
  · exact certified_n_2365
  · exact certified_n_2366
  · exact certified_n_2367
  · exact certified_n_2368

end PowerProducts
