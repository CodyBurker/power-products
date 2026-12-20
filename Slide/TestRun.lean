import Slide.Test

/-!
# Recorded runs of the test harness (agent LA) — a discovery tool, NOT a proof

`check n = []` means: every hypothesis of `solution_of_inventory_unsorted` evaluates to `true` on
the inventory of `Slide/Layout.lean` at this `n`. Larger sweeps: `Slide/README.md`.
-/

open PowerProducts.Slide

-- the threshold and all eight classes mod 8
#eval (List.range 16).map fun i => check (4096 + i)

-- small n, where the design is not expected to work (the harness does detect failures)
#eval (List.range 6).map fun i => (100 + i, check (100 + i))
