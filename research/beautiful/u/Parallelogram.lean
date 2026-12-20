/-
Agent U — the parallelogram lemma (UNIFY.md §1.1), kernel-checked.

Four (cell, exponent) pairs of one column `g·r^level` at the corners of a parallelogram in the
plane (exponent, level) cancel up to the factor `r^(a*q + b*p)`, the polar form of
(exponent)·(level) on the edge vectors `(a, p)`, `(b, q)`.  Natural-number statements, so the two
sign patterns by level are stated separately; a corner with exponent 0 is a ghost (`c = 0`).

Check:  lake env lean research/beautiful/u/Parallelogram.lean
-/
import Mathlib.Tactic.Ring

namespace PowerProducts.BeautyU

/-- Pattern `+ − − +` by level: corners `(c, j)`, `(c+a+b, j+p+q)` against `(c+a, j+p)`,
`(c+b, j+q)`. -/
theorem parallelogram_defect (g r c a b j p q : ℕ) :
    (g * r ^ j) ^ c * (g * r ^ (j + p + q)) ^ (c + a + b) =
      (g * r ^ (j + p)) ^ (c + a) * (g * r ^ (j + q)) ^ (c + b) * r ^ (a * q + b * p) := by
  ring

/-- Pattern `− + + −` by level (edge vectors `(a, −p)`, `(b, q)`): corners `(c, j+p)`,
`(c+a+b, j+q)` against `(c+a, j)`, `(c+b, j+p+q)`; the defect is `r^(a*q − b*p)`, written without
subtraction. -/
theorem parallelogram_defect' (g r c a b j p q : ℕ) :
    (g * r ^ (j + p)) ^ c * (g * r ^ (j + q)) ^ (c + a + b) * r ^ (b * p) =
      (g * r ^ j) ^ (c + a) * (g * r ^ (j + p + q)) ^ (c + b) * r ^ (a * q) := by
  ring

/-- The projection to the exponent axis: a parallelogram of numbers is a zero-sum tile. -/
theorem parallelogram_zero_sum (c a b : ℕ) : c + (c + a + b) = (c + a) + (c + b) := by
  ring

/-- Ghost corner (`c = 0`): the triple `s + v = b` on levels `j+1, j+2, j+3` (order s, v, b). -/
theorem triple_defect_svb (g r s v j : ℕ) :
    (g * r ^ (j + 3)) ^ (s + v) =
      (g * r ^ (j + 1)) ^ s * (g * r ^ (j + 2)) ^ v * r ^ (2 * s + v) := by
  ring

/-- Ghost corner: the triple in the order (s, b, v) on levels `j, j+1, j+2` (the ghost sits on
the level of `b`); the two sides differ by `r^(v − s)`, written without subtraction. -/
theorem triple_defect_sbv (g r s v j : ℕ) :
    (g * r ^ (j + 1)) ^ (s + v) * r ^ v =
      (g * r ^ j) ^ s * (g * r ^ (j + 2)) ^ v * r ^ s := by
  ring

/-- The adjustable quadruple: an arithmetic progression `x, x+d, x+2d, x+3d` on four consecutive
cells in increasing order, outer against inner, leaves `r^(4d)`. -/
theorem ap_quad_four (g r x d j : ℕ) :
    (g * r ^ j) ^ x * (g * r ^ (j + 3)) ^ (x + 3 * d) =
      (g * r ^ (j + 1)) ^ (x + d) * (g * r ^ (j + 2)) ^ (x + 2 * d) * r ^ (4 * d) := by
  ring

/-- The self-cancelling order of the same quadruple (inner on the outer cells):
levels `j, j+1, j+2, j+3` carry `x+d, x, x+3d, x+2d`. -/
theorem ap_quad_zero (g r x d j : ℕ) :
    (g * r ^ (j + 1)) ^ x * (g * r ^ (j + 2)) ^ (x + 3 * d) =
      (g * r ^ j) ^ (x + d) * (g * r ^ (j + 3)) ^ (x + 2 * d) := by
  ring

/-- A slide triple `(m − δ) + (m + δ) = 2m` with the even element on the middle cell leaves
`r^(2δ)`, whatever the centre `m` is (here `m = x + δ`). -/
theorem slide_defect (g r x δ j : ℕ) :
    (g * r ^ (j + 1)) ^ (2 * (x + δ)) * r ^ (2 * δ) =
      (g * r ^ j) ^ x * (g * r ^ (j + 2)) ^ (x + 2 * δ) := by
  ring

end PowerProducts.BeautyU

#print axioms PowerProducts.BeautyU.parallelogram_defect
#print axioms PowerProducts.BeautyU.parallelogram_defect'
#print axioms PowerProducts.BeautyU.triple_defect_svb
#print axioms PowerProducts.BeautyU.triple_defect_sbv
#print axioms PowerProducts.BeautyU.ap_quad_four
#print axioms PowerProducts.BeautyU.ap_quad_zero
#print axioms PowerProducts.BeautyU.slide_defect
