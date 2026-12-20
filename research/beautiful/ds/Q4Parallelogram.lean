import Mathlib.Tactic

/-!
Agent DS (exp/beauty-ds): the one lemma behind candidate Q4, and the "box" variant for the
columns c, 2c, 3c, 4c.  Scratch file, not part of the Lake library.

Four bases with `α * δ = β * γ` (a multiplicative parallelogram) and four exponents
`a, a + lam, a + κ, a + κ + lam` (an additive parallelogram: two dominoes of difference `lam`
at distance `κ`).  Then `α^a δ^d` and `β^b γ^c` differ by the factor `(β/α)^κ (γ/α)^lam`, which
depends on the two shapes only.  The proof is `(α δ)^d = (β γ)^d`.
-/
namespace DS.Q4

theorem parallelogram (α β γ δ a κ lam : ℕ) (h : α * δ = β * γ) :
    α ^ a * δ ^ (a + κ + lam) * α ^ (κ + lam)
      = β ^ (a + lam) * γ ^ (a + κ) * (β ^ κ * γ ^ lam) := by
  have e1 : α ^ a * δ ^ (a + κ + lam) * α ^ (κ + lam) = (α * δ) ^ (a + κ + lam) := by ring
  have e2 : β ^ (a + lam) * γ ^ (a + κ) * (β ^ κ * γ ^ lam) = (β * γ) ^ (a + κ + lam) := by ring
  rw [e1, e2, h]

/-- Integer ratios `β = p α`, `γ = q α`, `δ = p q α`: the factor is `p^κ q^lam`. -/
theorem parallelogram_int (α p q a κ lam : ℕ) :
    α ^ a * (p * q * α) ^ (a + κ + lam)
      = (p * α) ^ (a + lam) * (q * α) ^ (a + κ) * (p ^ κ * q ^ lam) := by ring

/-- The column `c, 2c, 4c, 8c` is the case `p = 2`, `q = 4`. -/
theorem column_A (c a κ lam : ℕ) :
    c ^ a * (8 * c) ^ (a + κ + lam)
      = (2 * c) ^ (a + lam) * (4 * c) ^ (a + κ) * (2 ^ κ * 4 ^ lam) := by
  have := parallelogram_int c 2 4 a κ lam
  norm_num at this; exact this

/-- The box: two columns `c, 2c, 3c, 4c` and `c', 2c', 3c', 4c'` split into the parallelograms
`{c, c', 2c, 2c'}` and `{3c, 3c', 4c, 4c'}`, each with two dominoes of difference `lam` at
distance `κ`, on opposite sides.  The two sides differ by `(3/2)^lam`, whatever `c`, `c'` and
the exponents. -/
theorem box (c c' a a₂ κ lam : ℕ) :
    c ^ a * (2 * c') ^ (a + κ + lam) * ((3 * c') ^ (a₂ + lam) * (4 * c) ^ (a₂ + κ)) * 2 ^ lam
      = c' ^ (a + lam) * (2 * c) ^ (a + κ) * ((3 * c) ^ a₂ * (4 * c') ^ (a₂ + κ + lam)) * 3 ^ lam := by
  have h (t u : ℕ) :
      c ^ a * (t * c') ^ (a + κ + lam) * ((u * c') ^ (a₂ + lam) * (t ^ 2 * c) ^ (a₂ + κ)) * t ^ lam
        = c' ^ (a + lam) * (t * c) ^ (a + κ) * ((u * c) ^ a₂ * (t ^ 2 * c') ^ (a₂ + κ + lam)) * u ^ lam := by
    ring
  have := h 2 3
  norm_num at this; exact this

/-- Example: columns 17 and 19 with the exponents 33..39 and 41..47 are wrong by 9/4. -/
example : 17 ^ 33 * 38 ^ 39 * (57 ^ 43 * 68 ^ 45) * 2 ^ 2 = 19 ^ 35 * 34 ^ 37 * (51 ^ 41 * 76 ^ 47) * 3 ^ 2 := by
  norm_num

end DS.Q4

#print axioms DS.Q4.parallelogram
#print axioms DS.Q4.box
