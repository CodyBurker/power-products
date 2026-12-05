import PowerProducts.Cube

/-!
# Square gadgets and defects

A *square gadget* pairs a multiplicative parallelogram of bases `a, b, c, d` with `a * d = b * c`
(in the construction: `s·k, su·k, sv·k, suv·k` in one 7-rough column `k`) with an additive square
of exponents `e, e + p, e + q, e + p + q`; the corners `a, d` go left, `b, c` right. Unlike a cube
it is not balanced by itself, but its *defect* only involves the corners and `p, q`:

  `prodPow L * (b^p * c^q) = prodPow R * d^(p+q)`         (`square_defect`)

i.e. `L / R = (d/b)^p (d/c)^q` (= `v^p u^q` for the tile `s, su, sv, suv`); the column `k` and
the offset `e` drop out. Defects multiply over a family of gadgets (`prodPow_append_defect`,
`prodPow_flatMap_defect`), so a family is balanced as soon as the product of all left defect
factors equals the product of all right ones (`balanced_of_defect`). This is the "global ℤ⁴
balance" of `research/square_architecture.md`: the defects of single-column gadgets can cancel
across the whole construction, so no pairing into cubes is needed.
-/

namespace PowerProducts

/-- The square identity: a parallelogram of bases against an additive square of exponents. -/
theorem square_defect (a b c d e p q : ℕ) (h : a * d = b * c) :
    prodPow [(a, e), (d, e + p + q)] * (b ^ p * c ^ q) =
    prodPow [(b, e + p), (c, e + q)] * d ^ (p + q) := by
  have hae : a ^ e * d ^ e = b ^ e * c ^ e := by rw [← mul_pow, ← mul_pow, h]
  simp only [prodPow_cons, prodPow_nil, mul_one, pow_add]
  calc a ^ e * (d ^ e * d ^ p * d ^ q) * (b ^ p * c ^ q)
      = (a ^ e * d ^ e) * (d ^ p * d ^ q * b ^ p * c ^ q) := by ring
    _ = (b ^ e * c ^ e) * (d ^ p * d ^ q * b ^ p * c ^ q) := by rw [hae]
    _ = b ^ e * b ^ p * (c ^ e * c ^ q) * (d ^ p * d ^ q) := by ring

/-- Defects of two gadgets multiply. -/
theorem prodPow_append_defect {l1 r1 l2 r2 : List (ℕ × ℕ)} {D1 E1 D2 E2 : ℕ}
    (h1 : prodPow l1 * D1 = prodPow r1 * E1) (h2 : prodPow l2 * D2 = prodPow r2 * E2) :
    prodPow (l1 ++ l2) * (D1 * D2) = prodPow (r1 ++ r2) * (E1 * E2) := by
  rw [prodPow_append, prodPow_append]
  calc prodPow l1 * prodPow l2 * (D1 * D2)
      = (prodPow l1 * D1) * (prodPow l2 * D2) := by ring
    _ = (prodPow r1 * E1) * (prodPow r2 * E2) := by rw [h1, h2]
    _ = prodPow r1 * prodPow r2 * (E1 * E2) := by ring

/-- A family of gadgets, each given as `(lhs, rhs, D, E)` with `prodPow lhs * D = prodPow rhs * E`. -/
theorem prodPow_flatMap_defect (gs : List ((List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)))
    (h : ∀ g ∈ gs, prodPow g.1.1 * g.2.1 = prodPow g.1.2 * g.2.2) :
    prodPow (gs.flatMap (·.1.1)) * (gs.map (·.2.1)).prod =
    prodPow (gs.flatMap (·.1.2)) * (gs.map (·.2.2)).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
    exact prodPow_append_defect (h g List.mem_cons_self)
      (ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- Global balance: equal total defects (and a nonzero total) give a balanced family. -/
theorem balanced_of_defect {l r : List (ℕ × ℕ)} {D : ℕ} (hD : 0 < D)
    (h : prodPow l * D = prodPow r * D) : prodPow l = prodPow r :=
  Nat.eq_of_mul_eq_mul_right hD h

/-- Two squares with the same tile and the same `p, q`, on opposite sides, are a balanced pair
(this is the cube special case, recovered from the defect calculus). -/
example (a b c d e e' p q : ℕ) (h : a * d = b * c) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    prodPow ([(a, e), (d, e + p + q)] ++ [(b, e' + p), (c, e' + q)]) =
    prodPow ([(b, e + p), (c, e + q)] ++ [(a, e'), (d, e' + p + q)]) := by
  have h1 := square_defect a b c d e p q h
  have h2 := square_defect a b c d e' p q h
  have hpos : 0 < b ^ p * c ^ q * d ^ (p + q) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hc)) (Nat.pow_pos hd)
  apply balanced_of_defect hpos
  rw [prodPow_append, prodPow_append]
  calc prodPow [(a, e), (d, e + p + q)] * prodPow [(b, e' + p), (c, e' + q)] *
        (b ^ p * c ^ q * d ^ (p + q))
      = (prodPow [(a, e), (d, e + p + q)] * (b ^ p * c ^ q)) *
        prodPow [(b, e' + p), (c, e' + q)] * d ^ (p + q) := by ring
    _ = (prodPow [(b, e + p), (c, e + q)] * d ^ (p + q)) *
        prodPow [(b, e' + p), (c, e' + q)] * d ^ (p + q) := by rw [h1]
    _ = prodPow [(b, e + p), (c, e + q)] *
        (prodPow [(a, e'), (d, e' + p + q)] * (b ^ p * c ^ q)) * d ^ (p + q) := by
          rw [h2]; ring
    _ = prodPow [(b, e + p), (c, e + q)] * prodPow [(a, e'), (d, e' + p + q)] *
        (b ^ p * c ^ q * d ^ (p + q)) := by ring

end PowerProducts
