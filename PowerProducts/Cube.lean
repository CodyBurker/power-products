import PowerProducts.Basic
import Mathlib.Tactic.Ring

/-!
# Cube gadgets

A *cube gadget* pairs a multiplicative 3-cube of bases `b(i,j,l) = C · P_i · Q_j · R_l` with an
additive 3-cube of exponents `e(i,j,l) = e + iα + jβ + lγ`, putting the corners of even weight on
the left and those of odd weight on the right. Every such gadget is balanced
(see `research/cube_gadgets.md`).

Main results:
* `cube_balanced`: the cube identity.
* `cubeLhs`, `cubeRhs`, `prodPow_cubeLhs_eq`: the packaged gadget.
* `prodPow_append_balanced`, `prodPow_flatMap_balanced`: balanced gadgets combine.
-/

namespace PowerProducts

/-- The cube identity: even corners balance odd corners. -/
theorem cube_balanced (C P0 P1 Q0 Q1 R0 R1 e α β γ : ℕ) :
    prodPow [(C*P0*Q0*R0, e), (C*P1*Q1*R0, e+α+β), (C*P1*Q0*R1, e+α+γ), (C*P0*Q1*R1, e+β+γ)] =
    prodPow [(C*P1*Q0*R0, e+α), (C*P0*Q1*R0, e+β), (C*P0*Q0*R1, e+γ),
      (C*P1*Q1*R1, e+α+β+γ)] := by
  simp only [prodPow_cons, prodPow_nil, mul_one, mul_pow, pow_add]
  ring

/-- Left side (even corners) of the cube gadget. -/
def cubeLhs (C P0 P1 Q0 Q1 R0 R1 e α β γ : ℕ) : List (ℕ × ℕ) :=
  [(C*P0*Q0*R0, e), (C*P1*Q1*R0, e+α+β), (C*P1*Q0*R1, e+α+γ), (C*P0*Q1*R1, e+β+γ)]

/-- Right side (odd corners) of the cube gadget. -/
def cubeRhs (C P0 P1 Q0 Q1 R0 R1 e α β γ : ℕ) : List (ℕ × ℕ) :=
  [(C*P1*Q0*R0, e+α), (C*P0*Q1*R0, e+β), (C*P0*Q0*R1, e+γ), (C*P1*Q1*R1, e+α+β+γ)]

theorem prodPow_cubeLhs_eq (C P0 P1 Q0 Q1 R0 R1 e α β γ : ℕ) :
    prodPow (cubeLhs C P0 P1 Q0 Q1 R0 R1 e α β γ) =
    prodPow (cubeRhs C P0 P1 Q0 Q1 R0 R1 e α β γ) :=
  cube_balanced C P0 P1 Q0 Q1 R0 R1 e α β γ

/-! ## Combining balanced gadgets -/

theorem prodPow_append_balanced {l1 r1 l2 r2 : List (ℕ × ℕ)}
    (h1 : prodPow l1 = prodPow r1) (h2 : prodPow l2 = prodPow r2) :
    prodPow (l1 ++ l2) = prodPow (r1 ++ r2) := by
  rw [prodPow_append, prodPow_append, h1, h2]

theorem prodPow_flatMap_balanced (gs : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (h : ∀ g ∈ gs, prodPow g.1 = prodPow g.2) :
    prodPow (gs.flatMap Prod.fst) = prodPow (gs.flatMap Prod.snd) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons]
    exact prodPow_append_balanced (h g List.mem_cons_self)
      (ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-! ## Sanity check -/

/-- `C = 1`, `P = (1, 2)`, `Q = (3, 4)`, `R = (5, 7)`, exponents `1 + i + 2j + 4l`:
`15^1 · 40^4 · 42^6 · 28^7 = 30^2 · 20^3 · 21^5 · 56^8` (both are `2^32 · 3^7 · 5^5 · 7^13`). -/
example :
    prodPow [(15, 1), (40, 4), (42, 6), (28, 7)] = prodPow [(30, 2), (20, 3), (21, 5), (56, 8)] :=
  cube_balanced 1 1 2 3 4 5 7 1 1 2 4

end PowerProducts
