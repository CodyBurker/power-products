import LayoutW1
import W1Interfaces

/-!
# W1: the layout node closed

Glue between the layout agent's `W1L.layoutW_3198` (pinned copy `LayoutW1.lean`) and
`W1Interfaces.lean`. Compile with `research/m4/structure/lean/mk.sh` (oleans in a scratch dir).
-/

namespace PowerProducts
namespace W1

/-- **I4 closed (room 210).** -/
theorem layoutW_3198 : LayoutW 3198 6180 210 := W1L.layoutW_3198

/-- **W1 with the layout closed**: for `n ≥ 3198`, from the reshape, numerics and balance. -/
theorem w1_3198 (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (c₁ c₂ c₃ : ℕ)
    (hR : ReshapeSpec 6180 tw TB LB) (hN : NumW 6180 c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, 3198 ≤ n → Nonempty (Solution n) :=
  w1_of_parts 3198 6180 c₁ c₂ c₃ tw TB LB layoutW_3198 hR hN hZ

/-- Monotonicity of the room. -/
theorem LayoutW.mono {n₁ A₀ R R' : ℕ} (h : LayoutW n₁ A₀ R) (hR : R' ≤ R) :
    LayoutW n₁ A₀ R' := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, Atop, kh, h1, h2, h3⟩ := h n hn
  exact ⟨r, A, gads, Del, Add, Atop, kh, h1, by omega, h3⟩

end W1
end PowerProducts

#print axioms PowerProducts.W1.layoutW_3198
#print axioms PowerProducts.W1.w1_3198
#print axioms PowerProducts.W1.LayoutW.mono
