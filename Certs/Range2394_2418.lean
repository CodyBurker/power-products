import Mathlib.Tactic.IntervalCases
import Certs.N02394
import Certs.N02395
import Certs.N02396
import Certs.N02397
import Certs.N02398
import Certs.N02399
import Certs.N02400
import Certs.N02401
import Certs.N02402
import Certs.N02403
import Certs.N02404
import Certs.N02405
import Certs.N02406
import Certs.N02407
import Certs.N02408
import Certs.N02409
import Certs.N02410
import Certs.N02411
import Certs.N02412
import Certs.N02413
import Certs.N02414
import Certs.N02415
import Certs.N02416
import Certs.N02417
import Certs.N02418

/-! The range `[2394, 2418]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2394_2418 :
    ∀ n, 2394 ≤ n → n ≤ 2418 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2394
  · exact certified_n_2395
  · exact certified_n_2396
  · exact certified_n_2397
  · exact certified_n_2398
  · exact certified_n_2399
  · exact certified_n_2400
  · exact certified_n_2401
  · exact certified_n_2402
  · exact certified_n_2403
  · exact certified_n_2404
  · exact certified_n_2405
  · exact certified_n_2406
  · exact certified_n_2407
  · exact certified_n_2408
  · exact certified_n_2409
  · exact certified_n_2410
  · exact certified_n_2411
  · exact certified_n_2412
  · exact certified_n_2413
  · exact certified_n_2414
  · exact certified_n_2415
  · exact certified_n_2416
  · exact certified_n_2417
  · exact certified_n_2418

end PowerProducts
