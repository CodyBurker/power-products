import CoinsN.Main

/-!
# Coins, crumbs, change by rule — small `n` are instances (agent LF)

`solution_of_rule` (`CoinsN/Main.lean`) holds for every `n ≥ 2`, and its five hypotheses (room on
the tray, cover, a triple for the parity switch, the notes are there, the coins pay the change)
are decidable. Here the kernel evaluates them (`decide +kernel`: the kernel checks
`decide p = true` by computation; no `native_decide`, no extra axiom) for K's small examples
`n = 11` and `n = 39` (`CANDIDATE_COINS.md`), for `n = 14, 37` (the cases that fixed the layout:
merged runs; the square inside a lower run) and for `n = 181`, the least `n` from which K's
builder succeeds for every `n` tested. They are the same definitions as for `n ≥ 4096`: nothing
is special-cased.
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

/-- K's first example: `n = 11` (no triple changes side, no coin pays) -/
theorem rule_11 : Nonempty (Solution 11) :=
  solution_of_rule 11 (by norm_num) (by decide +kernel) (by unfold CoverN; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rule_14 : Nonempty (Solution 14) :=
  solution_of_rule 14 (by norm_num) (by decide +kernel) (by unfold CoverN; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rule_37 : Nonempty (Solution 37) :=
  solution_of_rule 37 (by norm_num) (by decide +kernel) (by unfold CoverN; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- K's second example: `n = 39` -/
theorem rule_39 : Nonempty (Solution 39) :=
  solution_of_rule 39 (by norm_num) (by decide +kernel) (by unfold CoverN; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rule_181 : Nonempty (Solution 181) :=
  solution_of_rule 181 (by norm_num) (by decide +kernel) (by unfold CoverN; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PowerProducts.CoinsN
