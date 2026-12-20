import LN.Assemble

/-!
# Sanity instance of `solution_of_columns_balanced`: `n = 32` (N = 64)

Columns 1 (start level 1, the cell 1 carries `z = 34`), 3, 5, 7, 9, 11, 13, 15 with heights
6 (from level 1), 5, 4, 4, 3, 3, 3, 3. Canonical blocks: a six in column 1, a five in column 3,
the AP quads `x = 49` and `x = 57` in columns 5 and 7, four triples `{s, s' ‖ s + s'}`.
The balance (signs/orders with `Σ D = 0`) is *not* given: `balance_blocks` produces it from the
greedy order of `F` (`|D| = 172, 81, 55, 32, 12, 4`, bound `10K = 20`) and the two quads.
-/

namespace PowerProducts.TileFrame

def blocks64 : ℕ → List (List (ℕ × Bool))
  | 1 => [[(41, true), (43, false), (45, true), (47, false), (42, false), (46, true)]]
  | 3 => [[(27, true), (33, true), (37, false), (39, true), (62, false)]]
  | 5 => [[(49, true), (51, false), (53, false), (55, true)]]
  | 7 => [[(57, true), (59, false), (61, false), (63, true)]]
  | 9 => [[(17, true), (21, true), (38, false)]]
  | 11 => [[(19, true), (50, false), (31, true)]]
  | 13 => [[(25, true), (54, false), (29, true)]]
  | 15 => [[(23, true), (35, true), (58, false)]]
  | _ => []

def start64 (k : ℕ) : ℕ := if k = 1 then 1 else 0

/-- the fixed tiles, largest `|D|` first -/
def F64 : List (List (ℕ × Bool)) :=
  [ [(27, true), (33, true), (37, false), (39, true), (62, false)],
    [(23, true), (35, true), (58, false)],
    [(17, true), (21, true), (38, false)],
    [(41, true), (43, false), (45, true), (47, false), (42, false), (46, true)],
    [(19, true), (50, false), (31, true)],
    [(25, true), (54, false), (29, true)] ]

def Q64 : List (List (ℕ × Bool)) :=
  [ [(49, true), (51, false), (53, false), (55, true)],
    [(57, true), (59, false), (61, false), (63, true)] ]

example : (F64.map (wsum 0)) = [-172, -81, -55, -32, 12, 4] := by decide

theorem solution_32 : Nonempty (Solution 32) :=
  solution_of_columns_balanced 32 start64 blocks64 [Piece.loose 34]
    (by decide) (by decide) (by decide) (by simp [Piece.loose_valid]) (by simp)
    F64 Q64 [49, 57] (by decide) (by decide)
    (List.Forall₂.cons ⟨rfl, by decide⟩ (List.Forall₂.cons ⟨rfl, by decide⟩ List.Forall₂.nil))
    (by decide) (by decide) (by decide)

end PowerProducts.TileFrame

#print axioms PowerProducts.TileFrame.solution_32
