import Coins.Count
import Coins.Position
import CoinsN.Balance

/-!
# Coins, crumbs, change, balanced by rule, solves every `n ≥ 4096` (agent LF)

`rule_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)`: the conditional theorem
`solution_of_rule` (`CoinsN/Main.lean`, every `n ≥ 2`) with its hypotheses discharged for
`n ≥ n₀ = 4096`:

* room and capacity: `Coins.count_obl`, `Coins.position_obl`, `Coins.capacity_obl` (LC's Lemma C3,
  Agent D's room — unchanged, shared with `Coins/`);
* the tray: at most ten crumbs (`length_cr_le`) in column 1 (`FC.room_of_le`);
* cover: `cover_n` (`CoinsN/Cover.lean`);
* the scale: `fits` (`CoinsN/Balance.lean`) — the notes are there, the coins pay the change.

The signs are those of K's rule (`CoinsN/Layout.lean`: `LR`); nothing is searched. No certificate
is used here; the statement for every `n ≥ 3` is `PowerProducts.power_products_coins_notes`
(`PowerProductsCoinsNotes.lean`).
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

/-- **Coins, crumbs, change — balanced by rule** — gives a solution for every `n ≥ 4096`. -/
theorem rule_solutions : ∀ n, n₀ ≤ n → Nonempty (Solution n) := by
  intro n hn
  have hn' : 4096 ≤ n := hn
  have hpos := position_obl n hn (count_obl n)
  have hcap := capacity_obl n hn (count_obl n) hpos
  have L := lin_of n (by omega) hpos
  have hσ : (params n).σ % 2 = 1 := (sigma_spec (2 * n)).1
  have hcov := cover_n n hn hpos
  have hroom : Room n (cr (params n)).length (params n).p :=
    room_of_le hn' (length_cr_le _ L hpos hσ) (fun h => by
      obtain ⟨h1, h2, h3, -⟩ := hpos.sq h
      exact ⟨h1, h2, h3⟩)
  obtain ⟨hnotes, hcoins⟩ :=
    fits (params n) (by show 8 ≤ 2 * n; omega) L hσ hpos hcap hcov
  exact solution_of_rule n (by omega)
    ⟨by have := hroom.col1; omega, hroom.podd, hroom.p3, hroom.p8⟩ hcov (fun _ => hpos.T1)
    hnotes hcoins

end PowerProducts.CoinsN
