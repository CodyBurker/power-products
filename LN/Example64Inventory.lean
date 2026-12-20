import LN.Inventory
import LN.Example64Balanced

/-!
# `solution_of_inventory` at `n = 32` (N = 64)

The same tiles as `Example64Balanced.lean`, now given as an inventory only: one six, one five,
four triples, two AP quads, and the usable heights (column 1 from level 1: 6; column 3: 5;
columns 5, 7: 4; columns 9–15: 3). The theorem assigns them to the columns.
-/

namespace PowerProducts.TileFrame

def T3inv : List Block :=
  [ [(17, true), (21, true), (38, false)], [(19, true), (50, false), (31, true)],
    [(25, true), (54, false), (29, true)], [(23, true), (35, true), (58, false)] ]
def T5inv : List Block := [[(27, true), (33, true), (37, false), (39, true), (62, false)]]
def T6inv : List Block := [[(41, true), (43, false), (45, true), (47, false), (42, false), (46, true)]]
def Qinv : List Block :=
  [ [(49, true), (51, false), (53, false), (55, true)],
    [(57, true), (59, false), (61, false), (63, true)] ]

def use64 (k : ℕ) : ℕ := height 64 k - (if k = 1 then 1 else 0)

theorem solution_32_inventory : Nonempty (Solution 32) :=
  solution_of_inventory 32 start64 use64 T3inv T5inv T6inv Qinv [Piece.loose 34]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [Piece.loose_valid]) (by simp)
    F64 Qinv [49, 57] (by decide) (by decide)
    (List.Forall₂.cons ⟨rfl, by decide⟩ (List.Forall₂.cons ⟨rfl, by decide⟩ List.Forall₂.nil))
    (by decide) (by decide) (by decide)

end PowerProducts.TileFrame

#print axioms PowerProducts.TileFrame.solution_32_inventory
