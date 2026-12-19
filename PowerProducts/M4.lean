import PowerProducts.M4.Layout
import PowerProducts.M4.XSpec
import PowerProducts.M4.Twin
import PowerProducts.M4.TwQ
import PowerProducts.M4.LemmaZ4

/-!
# M4 stage 1: every `n ≥ 6698` has a solution

`m4_of_specs` (`PowerProducts/M4/Interfaces.lean`) with the five proven nodes: layout (`PowerProducts/M4/Layout.lean`),
exponent partition (`PowerProducts/M4/XSpec.lean`, ladder `PowerProducts/M4/Ladder.lean`), (T1)/(T2) (`PowerProducts/M4/Twin.lean`), the quad
twin count (`PowerProducts/M4/TwQ.lean`) and node Z with quads (`PowerProducts/M4/LemmaZ4.lean`).
-/

namespace PowerProducts

/-- **Power Products for every n ≥ 6698** (Lean-certified, M4 stage 1: construction M3 plus zero-sum quads). -/
theorem power_products_ge_6698 (n : ℕ) (hn : 6698 ≤ n) : Nonempty (Solution n) :=
  M4I.m4_of_specs M4Lay.layoutSpec4 M4X.xSpec4 M4T.twinSpec4 M4Z.twQSpec M4ZQ.lemmaZ_q_m3 n hn

end PowerProducts

#print axioms PowerProducts.power_products_ge_6698
