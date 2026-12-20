import Free6.Position
import Free6.Parity
import Free6.Cover
import Slide.Pack
import Slide.Board

/-!
# The free-sixes construction solves every `n ≥ 4096` (agent LF)

`free6_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)`: the free-sixes theorem with all seven
obligations discharged. Three are the slide design's and do not mention the sixes
(`Slide.count_obl`, LA; `Slide.pack_obl`, `Slide.board_obl`, LN); four are proved in `Free6/`
(`position_obl6`, `bank_obl6`, `parity_obl6`, `cover_obl6`). No certificate is used here; the
statement for every `n ≥ 3` is `PowerProducts.power_products_free6` (`PowerProductsFree6.lean`).
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.Slide

/-- **The free-sixes construction** (`Free6/Layout.lean`) gives a solution for every `n ≥ 4096`. -/
theorem free6_solutions : ∀ n, n₀ ≤ n → Nonempty (Solution n) :=
  free6_of_obligations count_obl pack_obl board_obl position_obl6 parity_obl6 cover_obl6 bank_obl6

end PowerProducts.Free6
