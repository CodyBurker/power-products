import LN.Greedy

/-!
# Worked examples (Coins): the balance and the assembly as computable functions (agent EX)

Copy of `Example/Basic.lean` (branch `exp/example-lean`) with the OFFSET of `FC/Frame.lean`
(`balance_blocks_offset`): the greedy starts at the crumbs' torque `E` (`TileFrame.greedy … E`)
and the bank pays `−(E + Σ D)`.


The general proof (`TileFrame.solution_of_inventory_unsorted` → `solution_of_inventory` →
`solution_of_columns_balanced` → `balance_blocks` → `solution_of_columns_choice` →
`solution_of_columns` → `solution_of_tiling`) is partly an *existence* argument: the greedy
signs (`TileFrame.greedy`), the flips (`TileFrame.orient`), the bank's coins (`TileFrame.bank`,
`TileFrame.bank_two`) and the orders of the AP quads (`TileFrame.apOrders_D`) are obtained by
`obtain ⟨…⟩ := …`. For a worked example this file writes the **same rules as functions**, each
mirroring the witnesses chosen in the corresponding proof:

| function | mirrors |
|---|---|
| `greedySigns r ds` | `TileFrame.greedy`: if the running sum `r ≥ 0` the next `|D|` gets sign `−1` (sum `r − d`), else `+1` (sum `r + d`); started at the offset `r = E` (`FC.balance_blocks_offset`) |
| `orientB s b` | `TileFrame.orient`: keep `b` if `s·|D b| = D b`, else `flipB b` |
| `bankTwo t` | the table of witnesses of `TileFrame.bank_two` (`t = 2r`, `r = −10 … 10`) |
| `bankCoins K t` | `TileFrame.bank` (induction from `K = 2`: `10` if `t > 10(K−1)`, `−10` if `t < −10(K−1)`, else `0`) |
| `apOrderFor x z` | `TileFrame.apOrders_D`: the order of `apOrders x` with `D = z` (`q0, q6, q8, q10` or a flip) |
| `chosen E Fs Qa bank` | `FC.balance_blocks_offset` (greedy on `Fs` from `E`, then the bank pays `−(E + Σ D)`) |
| `finalBlocks` | `solution_of_columns_choice`: column `k` carries `(assign … k).map φ`, `φ` = canonical ↦ chosen |
| `exTiles` | `solution_of_columns` (`colTiles`) |

Nothing here is a theorem about the general construction; the example files prove, by kernel
evaluation, that for their `n` the output of these functions is a `Tiling n`
(`LN/TileFrame.lean`), so the displayed pairs are a `Solution n` of the original specification.

`sortByD_eq_of_zipIdx`: `TileFrame.sortByD` (a merge sort, which the kernel cannot evaluate:
well-founded recursion) equals an explicitly given list, from a sorted permutation of the indexed
list (stability makes it unique).
-/

namespace PowerProducts.ExampleCoins

open PowerProducts PowerProducts.TileFrame

/-! ## The greedy and the bank, as functions -/

/-- greedy signs, as in `TileFrame.greedy` -/
def greedySigns : ℤ → List ℤ → List ℤ
  | _, [] => []
  | r, d :: l => if 0 ≤ r then (-1) :: greedySigns (r - d) l else 1 :: greedySigns (r + d) l

/-- a block turned so that its `D` is `s · |D|`, as in `TileFrame.orient` -/
def orientB (s : ℤ) (b : Block) : Block := if s * |wsum 0 b| = wsum 0 b then b else flipB b

/-- the witnesses of `TileFrame.bank_two` for `t = 2r`, `−10 ≤ r ≤ 10` -/
def bankTwo (t : ℤ) : ℤ × ℤ :=
  match t / 2 with
  | -10 => (-10, -10) | -9 => (-8, -10) | -8 => (-6, -10) | -7 => (-6, -8) | -6 => (-6, -6)
  | -5 => (0, -10) | -4 => (0, -8) | -3 => (0, -6) | -2 => (6, -10) | -1 => (6, -8)
  | 0 => (0, 0) | 1 => (-6, 8) | 2 => (-6, 10) | 3 => (0, 6) | 4 => (0, 8) | 5 => (0, 10)
  | 6 => (6, 6) | 7 => (6, 8) | 8 => (6, 10) | 9 => (8, 10) | _ => (10, 10)

/-- the coins of `TileFrame.bank`: `K` coins with sum `t` (for even `t`, `|t| ≤ 10K`, `K ≥ 2`) -/
def bankCoins : ℕ → ℤ → List ℤ
  | K + 3, t =>
      if 10 * ((K + 2 : ℕ) : ℤ) < t then 10 :: bankCoins (K + 2) (t - 10)
      else if t < -10 * ((K + 2 : ℕ) : ℤ) then -10 :: bankCoins (K + 2) (t + 10)
      else 0 :: bankCoins (K + 2) t
  | _, t => [(bankTwo t).1, (bankTwo t).2]

/-- the order of the AP quad `{x, x+6 ‖ x+2, x+4}` with `D = z` (`apOrders x`, as in
`TileFrame.apOrders_D`) -/
def apOrderFor (x : ℕ) (z : ℤ) : Block :=
  let q0 := [(x + 2, false), (x, true), (x + 6, true), (x + 4, false)]
  let q6 := [(x + 4, false), (x, true), (x + 6, true), (x + 2, false)]
  let q8 := [(x, true), (x + 2, false), (x + 4, false), (x + 6, true)]
  let q10 := [(x, true), (x + 4, false), (x + 2, false), (x + 6, true)]
  if z = 6 then q6 else if z = 8 then q8 else if z = 10 then q10
  else if z = -6 then flipB q6 else if z = -8 then flipB q8 else if z = -10 then flipB q10
  else q0

/-- the signs of the greedy on the blocks `Fs` (in this order), started at the offset `E` -/
def signs (E : ℤ) (Fs : List Block) : List ℤ := greedySigns E (Fs.map fun b => |wsum 0 b|)

/-- the blocks `Fs`, turned by the greedy -/
def turned (E : ℤ) (Fs : List Block) : List Block := List.zipWith orientB (signs E Fs) Fs

/-- the running sums of the greedy (the offset, then after each block) -/
def running (E : ℤ) (Fs : List Block) : List ℤ := ((turned E Fs).map (wsum 0)).scanl (· + ·) E

/-- what the bank has to pay: `−(E + Σ D)` of the turned blocks -/
def residual (E : ℤ) (Fs : List Block) : ℤ := -(E + ((turned E Fs).map (wsum 0)).sum)

/-- the coins -/
def coins (E : ℤ) (Fs : List Block) (bank : List ℕ) : List ℤ :=
  bankCoins bank.length (residual E Fs)

/-- the bank's quads in their chosen orders -/
def bankQuads (E : ℤ) (Fs : List Block) (bank : List ℕ) : List Block :=
  List.zipWith apOrderFor bank (coins E Fs bank)

/-- canonical block ↦ chosen block (`balance_blocks_offset`: flips of `Fs`, orders of the bank
quads `Qa`) -/
def chosen (E : ℤ) (Fs Qa : List Block) (bank : List ℕ) : List (Block × Block) :=
  Fs.zip (turned E Fs) ++ Qa.zip (bankQuads E Fs bank)

/-- the same with given signs `sg` (for `Fs`) and coins `cs` (for the bank): used only by
VARIANT examples whose signs are not the greedy's -/
def chosenWith (sg cs : List ℤ) (Fs Qa : List Block) (bank : List ℕ) : List (Block × Block) :=
  Fs.zip (List.zipWith orientB sg Fs) ++ Qa.zip (List.zipWith apOrderFor bank cs)

theorem chosen_eq_chosenWith (E : ℤ) (Fs Qa : List Block) (bank : List ℕ) :
    chosen E Fs Qa bank = chosenWith (signs E Fs) (coins E Fs bank) Fs Qa bank := rfl

/-- the chosen version of a canonical block -/
def lookupB (tbl : List (Block × Block)) (b : Block) : Block :=
  match tbl.find? (fun p => p.1 == b) with
  | some p => p.2
  | none => b

/-- the blocks of column `k`: head tile by `use k mod 4`, then quads (`TileFrame.assign`), each in
its chosen version -/
def finalBlocks (n : ℕ) (use : ℕ → ℕ) (T3 T5 T6 Q : List Block) (tbl : List (Block × Block))
    (k : ℕ) : List Block :=
  (assign use (oddCols (2 * n)) T3 T5 T6 Q k).map (lookupB tbl)

/-- the placed tiles -/
def exTiles (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block) (tbl : List (Block × Block)) :
    List Tile :=
  colTiles (2 * n) start (finalBlocks n use T3 T5 T6 Q tbl)

/-! ## Boolean checks of the four fields of a tiling -/

/-- `isPerm` of all cells and exponents against `1..2n` -/
def permB (n : ℕ) (tiles : List Tile) (pieces : List Piece) : Bool :=
  (allCells tiles pieces ++ allExps tiles pieces).isPerm (List.range' 1 (2 * n))

def zeroB (tiles : List Tile) : Bool := tiles.all fun t => t.sum == 0

def balB (tiles : List Tile) (pieces : List Piece) : Bool :=
  (tiles.map Tile.D).sum + (pieces.map Piece.excess).sum == 0

/-- a tiling from Boolean checks (the pieces' validity is passed as a proof) -/
def mkTiling (n : ℕ) (tiles : List Tile) (pieces : List Piece)
    (hp : permB n tiles pieces = true) (hz : zeroB tiles = true)
    (hv : ∀ p ∈ pieces, p.Valid) (hb : balB tiles pieces = true) : Tiling n where
  tiles := tiles
  pieces := pieces
  perm := List.isPerm_iff.1 hp
  zero_sum := by
    intro t ht
    have := List.all_eq_true.1 hz t ht
    simpa using this
  pieces_valid := hv
  balance := by simpa [balB] using hb

/-! ## `sortByD` without evaluating the merge sort -/

/-- the comparison of `sortByD` -/
def leD (a b : Block) : Bool := decide (|wsum 0 b| ≤ |wsum 0 a|)

theorem leD_trans (a b c : Block) : leD a b → leD b c → leD a c := by
  simp only [leD, decide_eq_true_eq]; intro h1 h2; linarith

theorem leD_total (a b : Block) : (leD a b || leD b a) = true := by
  simp only [leD, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

/-- **`sortByD` from a certificate.** If `Z` is a permutation of `l.zipIdx` sorted by
`zipIdxLE leD` (|D| decreasing, ties by position), then `sortByD l = Z.map (·.1)`. -/
theorem sortByD_eq_of_zipIdx (l : List Block) (Z : List (Block × ℕ))
    (hp : Z.Perm l.zipIdx) (hs : Z.Pairwise fun a b => List.zipIdxLE leD a b = true) :
    sortByD l = Z.map (·.1) := by
  have e : sortByD l = l.mergeSort leD := rfl
  rw [e, ← List.mergeSort_zipIdx]
  congr 1
  refine List.Perm.eq_of_pairwise (le := fun a b => List.zipIdxLE leD a b = true) ?_ ?_ hs ?_
  · intro a b ha hb hab hba
    rw [List.mem_mergeSort] at ha
    have hb' := hp.subset hb
    obtain ⟨-, ha2, ha3⟩ := List.mem_zipIdx ha
    obtain ⟨-, hb2, hb3⟩ := List.mem_zipIdx hb'
    have hi : a.2 = b.2 := by
      unfold List.zipIdxLE at hab hba
      split_ifs at hab hba <;> simp_all <;> omega
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at hi ha3 hb3
    subst hi
    simp [ha3, hb3]
  · exact List.pairwise_mergeSort (List.zipIdxLE_trans leD_trans) (List.zipIdxLE_total leD_total) _
  · exact (List.mergeSort_perm _ _).trans hp.symm

/-- **A descending sort from a certificate** (for the crumbs `Coins.Params.cr`): if `L` is a
permutation of `l` and is non-increasing, then the merge sort of `l` by `≥` is `L`. -/
theorem sortDesc_eq (l L : List ℕ) (hp : L.Perm l) (hs : L.Pairwise fun a b => b ≤ a) :
    l.mergeSort (fun a b => decide (b ≤ a)) = L := by
  refine List.Perm.eq_of_pairwise (le := fun a b => b ≤ a) ?_ ?_ hs ?_
  · intro a b _ _ h1 h2; omega
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
    simpa using this
  · exact (List.mergeSort_perm _ _).trans hp.symm

end PowerProducts.ExampleCoins
