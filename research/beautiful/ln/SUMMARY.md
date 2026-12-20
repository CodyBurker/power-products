# Agent LN (Lean frame) — SUMMARY

Branch `exp/beauty-ln`. All files below are **LEAN**: kernel-checked with `lake env lean`
(Lean 4.36.0, Mathlib v4.36.0), no sorry/admit/native_decide/axiom/implemented_by/extern,
`#print axioms` = `[propext, Classical.choice, Quot.sound]` for every theorem listed.
Self-contained: they import only `PowerProducts.Basic` (master) and `Mathlib.Tactic`; nothing from
`BinaryDesign/` is imported (the `Item2` idea and Agent G's `bank`/`greedy` are copied with
attribution). Check everything with `bash research/beautiful/ln/build.sh` from the worktree root
(~40 s; it compiles the modules as `LN.TileFrame`, `LN.Columns`, `LN.Balance`, `LN.Assemble`).

## Statements

`TileFrame.lean` — the frame theorem.
```lean
structure Tile where col : ℕ; lev : ℕ; ents : List (ℕ × Bool)   -- entry j = (col·2^(lev+j), e), true = lhs
structure Piece where lhs rhs : List (ℕ × ℕ); dl dr : ℕ          -- Valid: prodPow lhs·2^dl = prodPow rhs·2^dr
structure Tiling (n : ℕ) where
  tiles : List Tile
  pieces : List Piece
  perm : (allCells tiles pieces ++ allExps tiles pieces).Perm (List.range' 1 (2 * n))
  zero_sum : ∀ t ∈ tiles, t.sum = 0
  pieces_valid : ∀ p ∈ pieces, p.Valid
  balance : (tiles.map Tile.D).sum + (pieces.map Piece.excess).sum = 0
def Tiling.toSolution {n} (T : Tiling n) : Solution n
theorem solution_of_tiling (n : ℕ) (T : Tiling n) : Nonempty (Solution n)
```
`Tile.D t = wsum 0 t.ents = Σ_j j·(±e_j)` (offset in the tile); `wsum_shift`: placement adds
`lev · sum`. Special classes are pieces: `Piece.loose z` (`1^z`; also `1^(2^t)` for n ≡ 6 mod 8),
`Piece.square p e` (`(p²)^e = p^(2e)`), both valid with excess 0. For n ≡ 2 (mod 8) the number 1
is just an exponent inside a tile (nothing special: `perm` only counts numbers).

`Columns.lean` — geometry.
```lean
def isBase (N x) : Bool := decide (x % 4 = 0 ∨ (x % 4 = 2 ∧ 2 * x ≤ N) ∨ (x % 2 = 1 ∧ 4 * x ≤ N))
theorem mem_frameExps : x ∈ frameExps N ↔ 1 ≤ x ∧ x ≤ N ∧ ((x % 2 = 1 ∧ N < 4 * x) ∨ (x % 4 = 2 ∧ N < 2 * x))
theorem columns_perm (N) : ((oddCols N).flatMap (column N)).Perm (frameBases N)   -- column N k = k·2^i, i < height N k
theorem stack_cells : (stack k i bs).flatMap Tile.cells = (List.range (blocksLen bs)).map fun j => k * 2 ^ (i + j)
theorem solution_of_columns (n) (start : ℕ → ℕ) (blocks : ℕ → List (List (ℕ × Bool))) (pieces : List Piece)
  (hfit : ∀ k ∈ oddCols (2*n), start k + blocksLen (blocks k) ≤ height (2*n) k)
  (hnum : (pieces.flatMap Piece.cells ++ ((oddCols (2*n)).flatMap blocks).flatMap (List.map Prod.fst)
           ++ pieces.flatMap Piece.exps).Perm (uncovered (2*n) start blocks ++ frameExps (2*n)))
  (hzero : ∀ k ∈ oddCols (2*n), ∀ b ∈ blocks k, ssum b = 0) (hvalid : ∀ p ∈ pieces, p.Valid)
  (hbal : (((oddCols (2*n)).flatMap blocks).map (wsum 0)).sum + (pieces.map Piece.excess).sum = 0) :
  Nonempty (Solution n)
```
`uncovered` = the cells of each column below `start k` and above the stacked blocks (e.g. `[1]`
when column 1 starts at level 1; `[1, 2^t]` for n ≡ 6 mod 8; `[p]` for the square's cell).

`Balance.lean` — layers L and C.
```lean
theorem balance_blocks (bs : List (List (ℕ × Bool))) (xs : List ℕ) (hK : 2 ≤ xs.length)
  (hg : ∀ i (h : i < bs.length), |wsum 0 bs[i]| ≤ 10 * xs.length + ((bs.drop (i+1)).map fun b => |wsum 0 b|).sum)
  (hpar : Even (bs.map (wsum 0)).sum) :
  ∃ bs' qs, List.Forall₂ FlipOf bs bs' ∧ List.Forall₂ (fun x q => q ∈ apOrders x) xs qs ∧
    (bs'.map (wsum 0)).sum + (qs.map (wsum 0)).sum = 0
theorem packing (L) (hL : 3 ≤ L) : headLen L ≤ L ∧ (L - headLen L) % 4 = 0      -- head 0,5,6,3
theorem blocksLen_head_quads ... : blocksLen (h :: qs) = L
```
(`FlipOf b b'`: `b' = b` or both sides exchanged; `apOrders x`: the 8 orders of `{x, x+6 ‖ x+2, x+4}`,
D ∈ {0, ±6, ±8, ±10}; `bank`, `greedy` are Agent G's, copied.)

`Assemble.lean` — the target shape for TILING v3.
```lean
theorem solution_of_columns_balanced (n) (start) (blocks) (pieces) (hfit) (hnum) (hne : ∀ k ∈ oddCols (2*n), ∀ b ∈ blocks k, b ≠ [])
  (hvalid) (hexc : (pieces.map Piece.excess).sum = 0)
  (F Q : List (List (ℕ × Bool))) (xs : List ℕ) (hsplit : (F ++ Q).Perm ((oddCols (2*n)).flatMap blocks))
  (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Q) (hK : 2 ≤ xs.length)
  (hg : <greedy order of F for the bound 10·xs.length>) (hpar : Even (F.map (wsum 0)).sum) : Nonempty (Solution n)
```
(and `solution_of_columns_choice`: balance proved for any re-ordered/re-signed versions `Rel b b'`.)
Here no `Σ D = 0` is assumed: it is produced by `balance_blocks`.

Sanity instances (all hypotheses by `decide`, 2–5 s): `Example32.lean` (`Tiling 16`, a five,
a quad, two triples, `1^18`), `Example32Columns.lean` (same via `solution_of_columns`),
`Example64Balanced.lean` (`solution_32` via `solution_of_columns_balanced`: a six, a five, two AP
quads x = 49, 57, four triples, `1^34`; the signs/orders are found by the theorem, not given).

## Remaining obligations for an end-to-end TILING v3 (estimates)

1. **Define the layout as functions of n** (`start`, `blocks k`, `pieces`, `F`, `Q`, `xs`) from the
   families §4 and the closure §5. Medium, but §5 (closure of the free set) is only TESTED with a
   proof sketch; it must become PAPER first (or be replaced by a uniform rule). **Blocking.**
2. **`hnum`** (exponents exactly once): interval/chain bookkeeping for ~12 runs of O and V.
   High (the bulk). Reuse the exact-cover engine `BinaryDesign/Cover.lean` (exp/binary-final:
   pieces with predicates ⇒ Perm), or prove each family is a run and runs tile the chains.
3. **Assignment of blocks to columns + `hfit`**: needs the counting lemma C3 (number of columns per
   height class mod 4) as exact formulas or as an inventory lemma "a multiset of heads fitting the
   height classes can be assigned". Medium–high (Nat.log sums). Suggestion: next LN step =
   `solution_of_inventory` (blocks as one list; columns receive heads by height class + quads).
4. **`hsplit`, `hQ`, `hg`, `hpar`**: sort F by |D| (`List.mergeSort` + perm), bounds
   |D| ≤ 3N, 4c ≤ 10K, 4c² ≥ 3N, parity switch by one A-triple order. Medium.
5. `hne`, `hvalid`, `hexc`: trivial (lemmas present).
6. Glue with the certified small cases (n < threshold) from master. Low.

## Design decisions
- One `perm` hypothesis over all numbers (cells ++ exponents) instead of separate base/exponent
  hypotheses: the special classes (square uses the exponent p² as a base; n ≡ 2 uses the base 1 as
  an exponent) need no special theorem. The column form recovers the base/exponent split
  (`uncovered ++ frameExps`).
- Linear base predicate (no odd-part function): `decide`-friendly and directly the chains O, V.
- Signs are `Bool` sides; mirroring = `flipB` (exchange sides), which negates D.
- Tiles are lists; D uses offsets, so it is placement-independent (`wsum_shift`).
