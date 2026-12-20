import Coins.Count
import Coins.Position
import Coins.Cover
import Coins.Balance

/-!
# Coins, crumbs, change solves every `n ≥ 4096` (agent LF)

`coins_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)`: the conditional theorem
`coins_of_obligations` (`Coins/Main.lean`) with its five obligations discharged —
`count_obl` (`Coins/Count.lean`, LC's Lemma C3), `position_obl`, `capacity_obl`
(`Coins/Position.lean`, on Agent D's `Coins/Room.lean`), `cover_obl` (`Coins/Cover.lean`),
`balance_obl` (`Coins/Balance.lean`). The construction is Agent K's design B
(`Coins/Layout.lean`); the frame is LN's with Agent C's free column (`FC/`). No certificate is
used here; the statement for every `n ≥ 3` is `PowerProducts.power_products_coins`
(`PowerProductsCoins.lean`).
-/

namespace PowerProducts.Coins

open PowerProducts

/-- **Coins, crumbs, change** (`Coins/Layout.lean`) gives a solution for every `n ≥ 4096`. -/
theorem coins_solutions : ∀ n, n₀ ≤ n → Nonempty (Solution n) :=
  coins_of_obligations count_obl position_obl capacity_obl cover_obl balance_obl

end PowerProducts.Coins
