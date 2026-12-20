import ExampleCoins.Basic
import Coins.Layout

/-!
# Coins: the whole pipeline for one `n`, as computable functions (agent EX)

The objects of the general proof (`Coins.solution_of_specs` → `FC.solution_of_crumbs_unsorted` →
`FC.solution_of_crumbs` → `FC.solution_of_free_column` → `FC.solution_of_inventory_offset` →
`FC.solution_of_columns_balanced_offset` → `TileFrame.solution_of_columns_choice`), with the
witnesses of `FC.balance_blocks_offset` computed by `ExampleCoins.Basic`:

* columns: `FC.start n r p`, `FC.use n r p` with `r = #cr` (the crumbs sit below column 1);
* pieces: `FC.pieces n p σ cr` (the crumbs on `1, 2, 4, …`; the square `(p²)^σ` when `d = −1`);
* scale: `Fs = sortByD Fl`, offset `E = torque cr`, bank `(params n).bank`;
* placement: `TileFrame.assign (use) (oddCols 2n) T3 T5 T6 Q`.
-/

namespace PowerProducts.ExampleCoins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

def startC (n : ℕ) : ℕ → ℕ := FC.start n (params n).cr.length (params n).p
def useC (n : ℕ) : ℕ → ℕ := FC.use n (params n).cr.length (params n).p
def piecesC (n : ℕ) : List Piece := FC.pieces n (params n).p (params n).σ (params n).cr
def offsetC (n : ℕ) : ℤ := (torque (params n).cr : ℤ)
def tableC (n : ℕ) : List (Block × Block) :=
  chosen (offsetC n) (sortByD (params n).Fl) (params n).Qa (params n).bank
def tilesC (n : ℕ) : List Tile :=
  let P := params n
  exTiles n (startC n) (useC n) P.T3 P.T5 P.T6 P.Q (tableC n)

/-- the exact pipeline gives a tiling (all four fields, as `Bool`) -/
def okC (n : ℕ) : Bool :=
  permB n (tilesC n) (piecesC n) && zeroB (tilesC n) && balB (tilesC n) (piecesC n)

end PowerProducts.ExampleCoins
