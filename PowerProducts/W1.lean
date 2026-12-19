import PowerProducts.W1.W1Final

/-!
# W1: every `n ≥ 5398` has a solution

Library copy of the W1 route (branch `m4/structure`, `research/m4/structure/lean/`, commit 4e49d07).
Modules under `PowerProducts/W1/`:

* pinned copies: `LayoutW1` (layout `W1L.layoutW_5398`), `TwinW1` (`M4W.twinCountQ`),
  `RunTable`, `ERun`, `FloatLadder`, `PoolLadder` (H3's pool ladder);
* the W1 chain: `W1Interfaces`, `W1U`, `LadW1` (`ladPickU_33`), `W1Closed`, `W1Final`.

For `5398 ≤ n < 6698` the W1 construction applies; for `n ≥ 6698` it falls back to
`power_products_ge_6698` (`PowerProducts/M4.lean`).
-/

namespace PowerProducts

/-- **Power Products for every n ≥ 5398** (Lean-certified, W1 route plus M4 stage 1). -/
theorem power_products_ge_5398 (n : ℕ) (hn : 5398 ≤ n) : Nonempty (Solution n) :=
  W1.power_products_ge_5398 n hn

end PowerProducts
