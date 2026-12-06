import M4.Layout
import M4.XSpec
import M4.Twin
import M4.TwQ
import M4.LemmaZ4

/-!
# M4 stage 1: every `n ≥ 6698` has a solution

`m4_of_specs` (`M4/Interfaces.lean`) with the five proven nodes: layout (`M4/Layout.lean`),
exponent partition (`M4/XSpec.lean`, ladder `M4/Ladder.lean`), (T1)/(T2) (`M4/Twin.lean`), the quad
twin count (`M4/TwQ.lean`) and node Z with quads (`M4/LemmaZ4.lean`).
-/

namespace PowerProducts

theorem power_products_ge_6698 (n : ℕ) (hn : 6698 ≤ n) : Nonempty (Solution n) :=
  M4I.m4_of_specs M4Lay.layoutSpec4 M4X.xSpec4 M4T.twinSpec4 M4Z.twQSpec M4ZQ.lemmaZ_q_m3 n hn

end PowerProducts

#print axioms PowerProducts.power_products_ge_6698
