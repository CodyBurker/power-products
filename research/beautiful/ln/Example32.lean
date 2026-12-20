import LN.TileFrame

/-!
# Sanity instance of the tile frame: `n = 16` (N = 32)

Bases (odd part ≤ 8): column 1 = 1, 2, 4, 8, 16, 32; column 3 = 3, 6, 12, 24; column 5 = 5, 10,
20; column 7 = 7, 14, 28. Exponents: 9, 11, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31.
The loose exponent `z = 18` sits on the cell 1; column 1 (levels 1..5) is one five, column 3 one
quad, columns 5 and 7 one triple each. D = −113 + 66 + 4 + 43 = 0.
(Compile: first `lake env lean research/beautiful/ln/TileFrame.lean -o .lake/build/lib/lean/LN/TileFrame.olean`.)
-/

namespace PowerProducts.TileFrame

def tiling32 : Tiling 16 where
  tiles :=
    [ ⟨1, 1, [(9, true), (19, true), (21, true), (22, false), (27, false)]⟩,
      ⟨3, 0, [(29, false), (23, true), (25, false), (31, true)]⟩,
      ⟨5, 0, [(11, true), (26, false), (15, true)]⟩,
      ⟨7, 0, [(13, false), (17, false), (30, true)]⟩ ]
  pieces := [Piece.loose 18]
  perm := isPermOfRange_iff.mp (by decide)
  zero_sum := by decide
  pieces_valid := by simp [Piece.loose_valid]
  balance := by decide

theorem solution_16 : Nonempty (Solution 16) := solution_of_tiling 16 tiling32

/-- The lhs/rhs actually produced. -/
example : tiling32.toSolution.lhs =
    [(2, 9), (4, 19), (8, 21), (6, 23), (24, 31), (5, 11), (20, 15), (28, 30), (1, 18)] := by
  decide

end PowerProducts.TileFrame

#print axioms PowerProducts.TileFrame.solution_16
