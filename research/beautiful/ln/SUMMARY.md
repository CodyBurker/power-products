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

## Round 2: inventory form and counting (LEAN)

`Inventory.lean`:
```lean
theorem solution_of_inventory (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block) (pieces : List Piece)
  (huse : ∀ k ∈ oddCols (2*n), 3 ≤ use k ∧ start k + use k ≤ height (2*n) k)
  (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6) (l4 : ∀ b ∈ Q, b.length = 4)
  (c3 : T3.length = classCount use (oddCols (2*n)) 3) (c5 : T5.length = classCount use (oddCols (2*n)) 1)
  (c6 : T6.length = classCount use (oddCols (2*n)) 2)
  (hcount : (frameBases (2*n)).length + (pieces.flatMap Piece.cells).length + (pieces.flatMap Piece.exps).length
            = 2 * (uncoveredU (2*n) start use).length + (frameExps (2*n)).length)
  (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++ pieces.flatMap Piece.exps).Perm
          (uncoveredU (2*n) start use ++ frameExps (2*n)))
  (hvalid : ∀ p ∈ pieces, p.Valid) (hexc : (pieces.map Piece.excess).sum = 0)
  (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
  (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
  (hg : <F in greedy order for the bound 10·xs.length>) (hpar : Even (F.map (wsum 0)).sum) :
  Nonempty (Solution n)
```
- `use k` = usable height of column k (TILING3: `height` except column 1: `t` or `t − 1`, column p: `L_p − 1`),
  `classCount use ks r` = number of columns with `use ≡ r (mod 4)`; `uncoveredU` = cells outside the used levels.
- The assignment is internal (`assign`, `assign_spec`): head tile by `use k mod 4`, then quads.
- **The number of quads is not assumed**: it follows from `hcount` (a board count, independent of the
  tiles) and the length of `hnum`. `hcount` is arithmetic by `card_bases_mod4`: e.g. classes 0, 3 mod 4
  with pieces `[loose z]` and `uncovered = [1]` read `n + 2 = 2 + n`.
- Instance: `Example64Inventory.lean` (n = 32, everything by `decide`).

`Counting.lean`:
```lean
theorem card_frameExps (N) : (frameExps N).length = ((N+1)/2 - (N/4+1)/2) + ((N+2)/4 - (N/2+2)/4)
theorem card_bases_mod4 (n) : (n%4=0 ∨ n%4=3 → #bases(2n) = n) ∧ (n%4=1 → #bases(2n) + 1 = n) ∧ (n%4=2 → #bases(2n) = n + 1)
theorem height_eq_iff (1 ≤ k) (k ≤ N) : height N k = L + 1 ↔ k * 2^L ≤ N ∧ N < k * 2^(L+1)
theorem card_height (N L) (2 ≤ L) : #{k ∈ oddCols N | height N k = L+1} = (N/2^L + 1)/2 - (N/2^(L+1) + 1)/2
theorem card_height_approx (N L) (2 ≤ L) : N/2^(L+2) ≤ #{…} ≤ N/2^(L+2) + 1
theorem classCount_eq_sum (N r) : classCount (height N) (oddCols N) r = ∑ h ∈ range (N+2), if h%4 = r then #{height = h} else 0
```
Note: TILING3 §1 says "#bases − #exponents = 0, −1, +1, 0"; the correct reading (proved) is
**#bases − n** = 0, −1, +1, 0 (so #bases − #exponents = 0, −2, +2, 0).

**Not done: Lemma C3** (|m − N/12|, |F − N/60|, |H − N/120| ≤ ½log₂N + 3). Remaining step: sum
`card_height_approx` over the heights of a class via `classCount_eq_sum`, and bound
Σ_{L ≡ c} ⌊N/2^(L+2)⌋ against the geometric series (floor errors < 1 per term, ≤ ½log₂N + 1 terms;
tail ≤ 1), plus the column-1/column-p adjustments (≤ 1 each). Estimated medium (rational
arithmetic over a Finset sum; no new ideas).

## Round 3: closure (CL's slide design) and the dependency map

`DEPENDENCY_MAP.md`: maps every hypothesis of `solution_of_inventory` to the paper statement that
discharges it, gives its class (established / reusable lemma / layout-specific / uncertain /
formalization) and an effort estimate, and proposes the missing reusable lemmas. **Interface:** no
structural change is needed. The hole pair, window quad, z = N − 1, the 1-triple, the square
piece and 1^(2^t) all fit as they are. One convenience was added (below).

`Closure.lean` (LEAN):
```lean
def pairBlock (d x y : ℕ) : Block := [(x,true),(x+d,false),(y,false),(y+d,true)]   -- {x, y+d ‖ x+d, y}
def apBlock (x : ℕ) : Block := pairBlock 2 x (x+4)        -- {x, x+6 ‖ x+2, x+4}; apBlock_isAPQuad
theorem pairUp_spec (d) (l) (Even l.length) : quads of length 4, sum 0, exps ~ pairsFlat d l   -- CL Lemma 1
theorem orun_perm (a k) : orun a k = (apStarts a k).flatMap ap4 ++ pairsFlat 2 (leftover a k)
theorem closure_pairs (A L2 P4 : List ℕ) (f) (Even L2.length) (f ≤ |P4| + 2|A|) (Even (|P4| + f)) :
  ∃ Fp Q xs, Fp.length = f ∧ (∀ q ∈ Q, q.length = 4 ∧ ssum q = 0) ∧ xs.length + (f - |P4|)/2 = |A| ∧
    (pairsFlat 4 Fp ++ Q.flatMap (map fst) ++ xs.flatMap ap4).Perm (A.flatMap ap4 ++ pairsFlat 2 L2 ++ pairsFlat 4 P4)
theorem closure_runs (Os Vs : List (ℕ × ℕ)) (H : List ℕ) (f) (ho : Even (#O-dominoes))
  (hf : f ≤ #V-dominoes + |H| + 2·#AP quads) (hpar : Even (#V-dominoes + |H| + f)) :
  ∃ Fp Q xs, … (pairsFlat 4 Fp ++ Q.flatMap (map fst) ++ xs.flatMap ap4).Perm
    (Os.flatMap orun ++ Vs.flatMap vrun ++ pairsFlat 4 H)                                     -- CL Theorem 3 (a)
theorem orun_window, orun_window'      -- run surgery for the two window quads (Theorem 3 (b))
theorem windowQuad_ssum, windowQuad'_ssum, typeLaw, quad_odd_even
```
The remaining AP quads `xs` are the bank (`apBlocks_spec`: `Forall₂ IsAPQuad xs (xs.map apBlock)`).

`Greedy.lean` (LEAN): `greedy_of_sorted` and `solution_of_inventory_unsorted`. Here F can be in any
order; the theorem sorts it by |D|. `hg` is replaced by `hM : ∀ b ∈ F, |D b| ≤ M` and
`hsmall : M ≤ 10K + Σ_{b ∈ F, |D b| ≤ 10K} |D b|` (TILING3 §7: M = 3N; the C-triples are small).

Not done in round 3: CL's Theorem 5 (intervals of Z∖4Z) and Lemma C3. The C3 plan is in
`DEPENDENCY_MAP.md`: a floor-sum recursion G(N) = ⌊N/64⌋ + G(⌊N/16⌋) and a sandwich from
`card_height_approx`.

## Remaining obligations for an end-to-end TILING v3 (estimates)

1. **Define the layout as functions of n** (`start`, `blocks k`, `pieces`, `F`, `Q`, `xs`) from the
   families §4 and the closure §5. Medium, but §5 (closure of the free set) is only TESTED with a
   proof sketch; it must become PAPER first (or be replaced by a uniform rule). **Blocking.**
2. **`hnum`** (exponents exactly once): interval/chain bookkeeping for ~12 runs of O and V.
   High (the bulk). Reuse the exact-cover engine `BinaryDesign/Cover.lean` (exp/binary-final:
   pieces with predicates ⇒ Perm), or prove each family is a run and runs tile the chains.
3. **Assignment of blocks to columns + `hfit`**: DONE by `solution_of_inventory`. What remains is
   the class counts in TILING3's parameters (exact: `card_height`, `classCount_eq_sum`; Lemma C3
   bounds: not yet).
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

## Round 4 (2026-12-20): chains, families, board, D bounds — all LEAN

All files are in the top-level Lake library `LN/` (branch `exp/slide-lean`); `lake build LN` passes;
`research/beautiful/ln/build.sh` prints axioms (only propext, Classical.choice, Quot.sound) and
greps for forbidden words.

| claim | Lean name | file | status |
|---|---|---|---|
| exponents = O-chain ⊔ V-chain, closed forms σ, nO, v₀, nV, τ | `frameExps_perm_chains`, `sigma_spec`, `vzero_spec`, `tau_spec`, `oChain_top`, `vChain_top` (needs `6 ≤ N`; at N = 4 the V-chain is empty) | `LN/Chains.lean` | LEAN |
| run membership in omega form | `mem_run2`, `mem_run4`, `mem_run8`, `nodup_run`, `run_succ_left/right`, `run_mul`, `run_congr_start` | `LN/Chains.lean`, `LN/Families.lean` | LEAN |
| I1/I2/I3 blocks zero-sum, lengths, exact D | `tripleBlock(_')_ssum/_D`, `fiveBlock_ssum/_D`, `six1/six3_ssum/_D`, `sixBlock_ssum` | `LN/Families.lean` | LEAN |
| A-run of triples = 3 runs | `aTriples_exps`: `~ run s0 2 k ++ run vb 4 k ++ run (s0+vb+2(k−1)) 2 k` | `LN/Families.lean` | LEAN |
| A-run of fives = 3 runs + the d-4 pairs | `aFives_exps` (b shifted by 4) | `LN/Families.lean` | LEAN |
| C-run = 3 runs | `cTriples_exps`: `~ run s0 2 k ++ run b0 2 k ++ run (s0+b0) 4 k` | `LN/Families.lean` | LEAN |
| H sixes on windows `[y+8j, y+8j+7]` | `sixes1_exps` (`~ run y 2 (4H) ++ run (y+1) 4 (2H)`), `sixes3_exps` (`run (y+3) 4 (2H)`) | `LN/Families.lean` | LEAN |
| heights | `height_ge_three`, `height_ge_three_of_mem`, `height_one` | `LN/Board.lean` | LEAN |
| uncovered cells | `length_uncoveredU`, `length_uncoveredU_of`, `length_uncoveredU_single` | `LN/Board.lean` | LEAN |
| board count per class | `hcount_iff` (`#bases + P = u + n`), `hcount_of_class`, `hcount_loose03` (P=u=1), `hcount_square1` (P=3,u=2), `hcount_nil2` (P=0,u=1), `hcount_loose2` (P=1,u=2) | `LN/Board.lean` | LEAN |
| parity switch | `triple_parity_switch` (D' − D = 3s; opposite parity for odd s), `tripleBlock_perm` | `LN/DBounds.lean` | LEAN |
| \|D\| ≤ 3N per tile type | `tripleBlock_absD`, `tripleBlock'_absD`, `fiveBlock_absD`, `six1/six3_absD`, `pairBlock_absD` (pair + hole-pair quads), `apBlock_absD`, `windowQuadA/B_absD`, `oneTriple_absD`/`oneTriple_D` (D = N − 3) | `LN/DBounds.lean` | LEAN |
| LA's block orders (Slide/Layout.lean) | `fiveLA` (D = v−s−x−12), `six1LA` (D = −y−11), `six3LA` (D = 2−y), `winLA0` (D = −7), `winLA1` (D = 5): ssum, D, \|D\| ≤ 3N, perms to the Families blocks; `sixes1LA_exps`, `sixes3LA_exps`, `bexps_map_perm`, `bexps_zipWith_perm`, `aPairs_eq_map`, `oneTriple_eq` | `LN/LayoutBlocks.lean` | LEAN |

Notes. LA's `aTriple i` and `cTriple j` are `tripleBlock` by `rfl` (`bA = sA + vA`). The round-3
`windowQuad` order has D = −4w − 7 (≈ 4N): do not use it in F; LA's `windowBlock` orders (D = −7, 5)
or `windowQuadA/B` (D = 5, 3) are fine. Not done: CL Theorem 5 (task 5, optional).

## Round 5 (2026-12-20): the balance layer for LA's inventory — LEAN (`Slide/Balance.lean`)

For an arbitrary `P : Params` (LA's `Slide/Layout.lean`):

| claim | Lean name | status |
|---|---|---|
| `l3 l5 l6 l4` + zero sums | `Params.T3_spec`, `T5_spec`, `T6_spec`, `Qrest_spec`, `Qa_spec`, `Q_spec`, `Fl_ssum`, `switch_spec`, `windowBlock_spec` | LEAN, unconditional |
| `hsplit` | `Params.hsplit_slide` | LEAN |
| `hQ` | `Params.hQ_slide` | LEAN |
| `hpar` | `Params.hpar_slide` (needs σ odd: `params_sigma_odd`) | LEAN |
| `hM` (|D| ≤ 3N for every mirrored block) | `Params.hM_slide`, via `Good`, `Fl_good`, `good_*` per tile | LEAN, given every element ≤ 2n |
| every element ≤ 2n | `Params.hle_of_hnum` (from `hnum` + `start + use ≤ height`), `le_of_mem_uncoveredU`, `start_add_use_le` | LEAN |
| `hsmall` | `Params.hsmall_slide` (from `|κ| ≤ 10K`, `M ≤ 10K + c·|κ|`; `κ = cB0 − cS0`, `cRun_D`) | LEAN, numeric hypotheses |
| κ = 4(c + h + ι) | `Params.kappa_eq` (σ, τ odd, σ ≤ τ, c ≥ 1, a ≥ 1) | LEAN |
| all together | `Params.balance_slide`, `Params.solution_of_slide` (used by LA's `Slide/Main.lean`) | LEAN |
| BankSpec's facts from numbers in c, h, ι, K | `bank_of_numeric` (c ≥ 1, a ≥ 1, K ≥ 2, 4(c+h+ι) ≤ 10K, M ≤ 10K + 4c(c+h+ι)) | LEAN |
| closure part of `hnum` | `Params.closure_slide`: `pairsFlat 4 fivePairs ++ bexps(pairUp 4 (pairs4.drop F) ++ pairUp 2 left2) ++ bexps Qa ~ Os O-runs ++ Vs V-runs ++ pairsFlat 4 holePairs`, given Σ O-dominoes even and `|pairs4| + F` even; generic `closure_explicit`, `closure_runs_rhs`, `even_leftover` (`LN/ClosureExplicit.lean`) | LEAN |
| fives' exponents | `Params.T5_exps` (A-pairs part + `pairsFlat 4 fivePairs`) | LEAN |

For LA (CoverSpec): `closure_slide` + `T5_exps` + `aTriples_exps`/`cTriples_exps`/`sixes1_exps`/`sixes3_exps`
+ `frameExps_perm_chains` + `orun_window(')` are the pieces of `hnum`. `|fivePairs| = F` (for `c5`)
needs `recuts ≤ |apA|` (Position.pairs) and `|pairs4| + F` even.
What remains hypothesis (BankSpec, for LC's positions): `K ≥ 2`, `4(c+h+ι) ≤ 10K`, `6n ≤ 10K + 4c(c+h+ι)`.

## Round 6 (2026-12-20): PackObl, BoardObl, ParityObl — LEAN (check_slide.sh passed at 2b500ba, SLIDE_SKIP=Slide/Position.lean)

| obligation | Lean name | file | notes |
|---|---|---|---|
| PackObl | `pack_obl` (`pack_spec`, `sqp_ge`: p ≥ 63, `eight_sqp_le`: 8p ≤ 2n, `height_ge_of`) | `Slide/Pack.lean` | column 1 height ≥ 13 |
| BoardObl | `board_obl` (`length_uncovered_slide`: u = 1 + [n≡1 mod 4] + [n≡6 mod 8]; `npairs_slide`: P = [n≢2 mod 8] + 2[n≡1 mod 4]) | `Slide/Board.lean` | with `card_bases_mod4`, `hcount_iff` |
| ParityObl | `parity_obl` (`facts_of`, `r1_par` … `w_par`, `quads_par`; arithmetic core `quads_arith`/`quads_final` by n mod 16) | `Slide/Parity.lean` | uses only PositionSpec (PackSpec is re-proved by `pack_spec`); no BoardSpec needed |

**RV's gap G2, paper version (now LEAN as `Facts.hcnt` + `quads_par`).**
(1) Columns partition the bases: Σ_k height_k = #bases, so the tiled cells are Σ_k use_k = #bases − u.
(2) By the packing (`sum_use`), Σ use = 3(m − F) + 5F + 6H + 4Q, so 3m + 2F + 6H ≡ #bases − u (mod 4), with
#bases = n, n − 1, n + 1 for n ≡ {0,3}, 1, 2 (mod 4) and u = 1 + ε + [n ≡ 6 mod 8].
(3) Twice this, mod 8, removes m, F, H from 4·(#pairs) = 4c + 4h + 8ι + 2n + 4F − 2ε − 2m − τ − 1 − 2θ − 12H − 2zv
(y0 cancels between R2 and R3, c ≡ ε), leaving a congruence in n mod 16 only, which holds in all 16 classes.
The parity of m (needed by `w` and `r4`) is the same count mod 2.

Resources: `lake build Slide.Parity` 51 s, 2.1 GB anonymous memory (5.3 GB RSS including mapped Mathlib oleans).
Incident: 4a379d5 did not compile (hFm; a monolithic omega ran out of memory) — repaired in 2b500ba.
For LC: BankSpec's facts with the current M = 6n: K ≥ 2, 4(c+h+ι) ≤ 10K, 6n ≤ 10K + 4c(c+h+ι) (`bank_of_numeric`, needs c ≥ 1, a ≥ 1).

## Round 7 (2026-12-20): the cover's cell side and the two chains — LEAN (lake build + #print axioms standard)

For LA's `cover_obl` (all three files are self-contained and reusable; none edits LA's or LC's files).

| claim | Lean name | file |
|---|---|---|
| per column: col 1 leaves `1` (and `2^tl` if n≡6 mod 8), col `p` leaves `p` (n≡1 mod 4), others nothing | `uncoveredCol_slide` | `Slide/CoverCells.lean` |
| `uncoveredU (2n) (start n) (use n) ~ [1] ++ [2^tl \| n≡6 (8)] ++ [p \| n≡1 (4)]` | `uncovered_perm` (generic: `flatMap_two_perm`) | `Slide/CoverCells.lean` |
| pieces' cells = `[1 \| n≢2 (8)] ++ [p², p \| n≡1 (4)]`; exps = `[2^tl]` / `[]` / `[z]` (n≡6 / n≡2 / else) `++ [e, 2e \| n≡1 (4)]` | `pieces_cells`, `pieces_exps` | `Slide/CoverCells.lean` |
| **CoverSpec reduces to exponents only**: `bexps(T3++T5++T6++Q) ++ zs n ++ sqs n ~ frameExps(2n) ++ ones n` → `CoverSpec n` (n ≥ n₀), with `zs = [z]` unless n≡2,6 (8); `sqs = [p², e, 2e]` if n≡1 (4); `ones = [1]` if n≡2 (8) | `cover_of_exps` (defs `zs`, `sqs`, `ones`) | `Slide/CoverCells.lean` |
| V chain = (list equality) `run 2σ 4 (a−F−1) ++ [vF] ++ run (2σ+4(a−F)) 4 F ++ [2e \| ε] ++ run x0 4 (2H) ++ run wStart 4 wLen ++ [z \| zv] ++ run (cS0+cB0) 4 c ++ [2n−2 \| ι]` | `Params.vchain_eq (B : PosBase P)`, `vchain_params` | `Slide/CoverV.lean` |
| helpers: `x0 = y0 + 1 + 2·t6` (so the sixes' V-part is `run (y0+1)` / `run (y0+3)`), `z = wStart + 4wLen` when zv=1, `2n−2 = 2τ` when ι=1, `cS0 + cB0 = wStart + 4(wLen+zv)`, `vzero(2n) = 2σ`, `4·nV + 2σ = 2τ + 4` | `x0_eq`, `z_of_zv`, `top_of_iota`, `cv_start`, `vchain_dims`; generic `ite_run`, `run_eq_of`, `singleton_run` | `Slide/CoverV.lean` |
| O chain = (list equality) `run σ 2 F ++ [sF] ++ run (σ+2F+2) 2 (a−F−1) ++ [e \| ε] ++ C s′ ++ R1 ++ C b′ ++ R2 ++ run y0 2 (4H) ++ R3 ++ run bLow 2 (a−F) ++ run domStart 2 2 ++ run (domStart+4) 2 F ++ R4 ++ [2n−1 \| θ]` | `Params.ochain_eq`, `ochain_params`; helpers `ochain_dims`, `top_of_theta` | `Slide/CoverO.lean` |

Hypotheses: only `n₀ ≤ n` (instantiated through LC's `base_params`); the chain lemmas use LC's `clean`,
`honest_runs`, `order_O`/`order_V`, `pos_P2`, `lite`, `flags`. The R1 hole / R3–W window surgery was not
done here: LA's `Slide/CoverRuns.lean` (`hole_even/odd`, `window0/1`) already covers it.
