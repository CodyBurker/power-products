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

/-- **I4 closed (room 412).** -/
theorem layoutW_5214 : LayoutW 5214 10010 412 := W1L.layoutW_5214

/-- **W1, 412 route, n ≥ 5214**, from the ladder (H3), the twin count, numerics and balance. -/
theorem w1_5214 (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (c₁ c₂ c₃ : ℕ)
    (hP : LadPick 10010 LB) (hT : TwinCount 10010 tw TB) (hN : NumW 10010 c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, 5214 ≤ n → Nonempty (Solution n) :=
  w1_of_partsL 5214 10010 c₁ c₂ c₃ tw TB LB layoutW_5214 hP hT hN hZ

/-- **W1, 412 route, M3's target table, constant bounds**: NumW is discharged; what remains is
`t + l ≤ 721`, the ladder with `|Lad| ≤ l`, the twin count `≤ t` and the balance node. -/
theorem w1_5214_m3table (tw : List Quad → ℕ) (t l : ℕ) (htl : t + l ≤ 721)
    (hP : LadPick 10010 (fun _ => l)) (hT : TwinCount 10010 tw (fun _ => t))
    (hZ : ZSpecW tw 221 105 93) : ∀ n, 5214 ≤ n → Nonempty (Solution n) :=
  w1_5214 tw _ _ 221 105 93 hP hT
    (numW_const 10010 221 105 93 t l (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; omega)) hZ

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
#print axioms PowerProducts.W1.layoutW_5214
#print axioms PowerProducts.W1.w1_5214
#print axioms PowerProducts.W1.w1_5214_m3table
