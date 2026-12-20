import LN.TileFrame

/-!
# A6 (Agent A2) — the new identities of ANTIPODE + FREE COLUMN

A diagonal triple `{x, v ‖ x̄}` with `x + v = x̄` and `x + x̄ = C` (an antipodal pair and its
difference).  Its six orders have the torques `±C`, `C − 3x`, `3x − C`, `2C − 3x`, `3x − 2C`
(`diag_orders`): only `±C` is the same for every triple of the diagonal, so the "notes" of this
construction are `2C` (a triple changes side), and the finer "re-order" `C ↦ 2C − 3x` changes the
total by `C − 3x` (`diag_reorder_change`), an odd number when `C` is even and `x` odd.
The minimal triple `x + (x + 4) = 2(x + 2)` in the order `(x, 2x + 4, x + 4)` has torque `4`
for every `x` (`minimal_note`).
-/

namespace PowerProducts.A6FC

open PowerProducts.TileFrame

/-- All six orders of a diagonal triple, with `x + v = xb`, `x + xb = C`. -/
theorem diag_orders (x xb v C : ℕ) (h : x + v = xb) (hC : x + xb = C) :
    wsum 0 [(xb, false), (v, true), (x, true)] = (C : ℤ) ∧
    wsum 0 [(x, true), (v, true), (xb, false)] = -(C : ℤ) ∧
    wsum 0 [(x, true), (xb, false), (v, true)] = (C : ℤ) - 3 * x ∧
    wsum 0 [(v, true), (xb, false), (x, true)] = 3 * (x : ℤ) - C ∧
    wsum 0 [(xb, false), (x, true), (v, true)] = 2 * (C : ℤ) - 3 * x ∧
    wsum 0 [(v, true), (x, true), (xb, false)] = 3 * (x : ℤ) - 2 * C := by
  simp [wsum, sgn]; omega

/-- The re-order used by the change: from torque `C` to torque `2C − 3x`. -/
theorem diag_reorder_change (x xb v C : ℕ) (h : x + v = xb) (hC : x + xb = C) :
    wsum 0 [(xb, false), (x, true), (v, true)] - wsum 0 [(xb, false), (v, true), (x, true)]
      = (C : ℤ) - 3 * x := by
  simp [wsum, sgn]; omega

/-- ... and the change is odd when `C` is even and `x` is odd (the parity switch is a re-order). -/
theorem diag_reorder_odd (x C : ℕ) (hC : Even C) (hx : Odd x) : Odd ((C : ℤ) - 3 * x) := by
  obtain ⟨c, rfl⟩ := hC
  obtain ⟨k, rfl⟩ := hx
  exact ⟨c - 3 * k - 2, by push_cast; ring⟩

/-- A triple that changes side moves the total by `2C` (a note). -/
theorem diag_note (x xb v C : ℕ) (h : x + v = xb) (hC : x + xb = C) :
    wsum 0 [(xb, false), (v, true), (x, true)] - wsum 0 [(xb, true), (v, false), (x, false)]
      = 2 * (C : ℤ) := by
  simp [wsum, sgn]; omega

/-- Minimal triple `x + (x + 4) = 2(x + 2)`: zero-sum, torque `4` for every `x`. -/
theorem minimal_note (x : ℕ) :
    ssum [(x, true), (2 * x + 4, false), (x + 4, true)] = 0 ∧
    wsum 0 [(x, true), (2 * x + 4, false), (x + 4, true)] = 4 := by
  constructor <;> simp [ssum, wsum, sgn] <;> omega

/-- Five `{2x, x̄ ‖ x, y, ȳ}` and six `{2x, x̄, y ‖ x, ȳ, 2y}` in the builder's orders:
zero-sum whenever `x + x̄ = y + ȳ`. -/
theorem five_six_ssum (x xb y yb : ℕ) (h : x + xb = y + yb) :
    ssum [(2 * x, true), (xb, true), (x, false), (y, false), (yb, false)] = 0 ∧
    ssum [(2 * x, true), (xb, true), (y, true), (x, false), (yb, false), (2 * y, false)] = 0 := by
  constructor <;> simp [ssum, sgn] <;> omega

end PowerProducts.A6FC
