import PowerProducts.ExpPartitionM3
import PowerProducts.LemmaZM3

/-!
# The Power Products conjecture for every n ≥ 8462 (construction M3)

`research/m3_proof.md`. Composition (`M3I.m3_of_specs`, `PowerProducts/M3Interfaces.lean`) of
`layout_m3e` (layout + facts about E), `xSpec` (exponent partition), `twinSpec` (twin supply) and
`lemmaZ_m3` (balance). `Solution` is the specification type of `PowerProducts.lean`.
-/

namespace PowerProducts

/-- **Power Products for every n ≥ 8462** (Lean-certified, construction M3). -/
theorem power_products_ge_8462 (n : ℕ) (hn : 8462 ≤ n) : Nonempty (Solution n) :=
  M3I.m3_of_x M3I.xSpec n hn

end PowerProducts
