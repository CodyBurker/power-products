import LN.Columns

/-!
# The `n = 16` instance through the column form `solution_of_columns`

Same tiling as `Example32.lean`, stated column by column: column 1 starts at level 1 (the cell 1
carries the loose exponent 18), the other columns at level 0.
-/

namespace PowerProducts.TileFrame

def blocks32 : ℕ → List (List (ℕ × Bool))
  | 1 => [[(9, true), (19, true), (21, true), (22, false), (27, false)]]
  | 3 => [[(29, false), (23, true), (25, false), (31, true)]]
  | 5 => [[(11, true), (26, false), (15, true)]]
  | 7 => [[(13, false), (17, false), (30, true)]]
  | _ => []

def start32 (k : ℕ) : ℕ := if k = 1 then 1 else 0

example : oddCols 32 = [1, 3, 5, 7] := by decide

example : Nonempty (Solution 16) :=
  solution_of_columns 16 start32 blocks32 [Piece.loose 18]
    (by decide) (by decide) (by decide) (by simp [Piece.loose_valid]) (by decide)

end PowerProducts.TileFrame
