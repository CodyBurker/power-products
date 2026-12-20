# M4a — the smallest faithful, Lean-verified worked example (agent EX)

Branch `exp/example-lean` (based on `exp/slide-lean` 1d9d65b, merged `exp/free6-lean` 2307610).
Status words: **LEAN** = kernel-checked (module built after the last edit, `#print axioms` ⊆
{propext, Classical.choice, Quot.sound}, no `sorry`/`admit`/`native_decide`/`axiom`/
`implemented_by`/`@[extern]`); **TESTED** = evaluated by a compiled `#eval`-style harness on the
exact Lean definitions (discovery tool, not a proof).

## Result in one paragraph

Under the **exact rules** of the verified construction, the smallest n with a valid solution is
**n = 39, for both versions** (slide design `Slide/Layout.lean` and free sixes `Free6/Layout.lean`),
and this minimality is **LEAN** for the deterministic pipeline (layout → inventory → `assign` →
greedy + bank): for every 3 ≤ n ≤ 38 the computed tiling fails (`Example/MinimalSlide.lean`,
`Example/MinimalFree6.lean`), and except at n = 22 (both versions) and n = 32 (free sixes) the
inventory does not even cover `1..2n`, whatever the signs. The n = 39 examples are **LEAN**
end to end: rules → these tiles → this placement → these orders/signs → these pairs → a
`Tiling 39` and a `Solution 39` of the original spec (`Example/Slide39.lean`,
`Example/Free6_39.lean`, theorem `example_main`). With documented parameter variants (h, c/a
split, t6, dropping the switch, the square p) nothing below 39 works (TESTED); the only smaller
instance found is **n = 22, a VARIANT** in which the balance signs are found by search instead of
the greedy (the bank is empty), LEAN in `Example/Slide22_signs.lean`. **n ≤ 20 was not reached**:
for every n ≤ 21 the layout itself collides or the parity cannot be fixed (table below).

## Files

| file | content | status |
|---|---|---|
| `Example/Basic.lean` | the balance and the assembly as functions mirroring the existence proofs: `greedySigns` (`TileFrame.greedy`), `orientB` (`orient`), `bankTwo`/`bankCoins` (`bank_two`/`bank`), `apOrderFor` (`apOrders_D`), `chosen` (`balance_blocks`), `finalBlocks` (`solution_of_columns_choice`), `exTiles` (`colTiles`); `mkTiling` (a `Tiling n` from Boolean checks); `sortByD_eq_of_zipIdx` (the merge sort `sortByD` from a sorted-permutation certificate) | LEAN |
| `Example/Slide39.lean`, `Example/Free6_39.lean` | **the worked examples**, n = 39, exact rules | LEAN |
| `Example/Slide78.lean`, `Slide80.lean`, `Slide81.lean`, `Slide130.lean`, `Free6_54.lean`, `Free6_81.lean` | close-ups (exact rules) for the steps inactive at 39 | LEAN |
| `Example/Slide22_signs.lean` | VARIANT n = 22 (signs by search) | LEAN |
| `Example/MinimalSlide.lean`, `Example/MinimalFree6.lean` | failure at every 3 ≤ n ≤ 38 | LEAN |
| `Example/VLayout.lean` | knob copy of the slide layout for the variant search (equal to `Slide/Layout.lean` with no knob: TESTED for n = 3..500) | definitions |
| `research/beautiful/example/Gen.lean` | generator of the example files (untrusted: every literal it prints is re-checked by a theorem) | tool |
| `research/beautiful/example/Search.lean`, `VSearch.lean`, `search_slide.txt`, `search_free6.txt` | exact-rule sweep 3..500, variant search | TESTED |
| `research/beautiful/example/trace.py` → `TRACE.md` | the animator's trace, parsed from the verified data files | presentation |
| `research/beautiful/example/Axioms.lean`, `axioms_output.txt` | axiom audit (182 theorems) | audit |

`lakefile.toml`: one new entry `[[lean_lib]] name = "Example"` (globs `Example.+`); no other
existing file touched.

## The verified chain (each n; names in namespace `PowerProducts.Example.<File>`)

| theorem | establishes |
|---|---|
| `sqp_eq`, `start_eq`, `use_eq`, `columns_eq`, `exps_eq` | the columns (odd part, start level, usable height) and the exponent chains, from `start`, `use`, `frameExps` |
| `params_eq` | `params n = PN` (σ, τ, m, F, H, p, tl) |
| `layout_nums`, `layout_lists`, `layout_runs` | every layout quantity shown in the trace (S, ε, ι, θ, zv, h, c, a, x0, y0, t6, run starts/lengths, hole, window, AP starts, left-overs, pairs, re-cuts, bank, z, e) |
| `T3_eq`, `T5_eq`, `T6_eq`, `Q_eq`, `Qrest_eq`, `Fl_eq`, `Qa_eq`, `bank_eq`, `pieces_eq` | the displayed tiles are the construction's inventory (`(params n).T3` …, resp. `Free6.T3 (params n)` …) |
| `placement_eq` | `TileFrame.assign` (head tile by usable height mod 4, then quads) puts these canonical blocks on the columns |
| `Fs_eq` | `sortByD Fl` (the order used by `solution_of_inventory_unsorted`) is the displayed order |
| `signs_eq`, `running_eq`, `residual_eq`, `coins_eq`, `bankQuads_eq` | the greedy (largest first, against the running sum) and the bank's coins and quad orders |
| `final_eq` | the blocks on the columns with their chosen orders and signs |
| `tiles_rules` | the placed tiles are `exTiles` applied to the construction's own objects |
| `tiling : Tiling n` (`LN/TileFrame.lean`) | the four fields (each number once, zero sums, pieces valid, Σ D = 0) |
| `lhs_eq`, `rhs_eq`, `toSolution_lhs/rhs` | the tiling's two sides (= `Tiling.toSolution`'s) are the displayed `lhsD`, `rhsD` |
| `solution : Solution n` | `valid` and `eqProd` by `decide` against `PowerProducts.lean` |
| **`example_main`** | all of it in one statement: `∃ T : Tiling n, T.tiles = exTiles n (start n) (use n) (params n).T3 … (chosen (sortByD (params n).Fl) (params n).Qa (params n).bank) ∧ T.pieces = (params n).pieces ∧ T.lhs = lhsD ∧ T.rhs = rhsD ∧ isPermOfRange … = true ∧ prodPow lhsD = prodPow rhsD` |
| `general_route` | the 17 hypotheses of `TileFrame.solution_of_inventory_unsorted` (the theorem through which the general proof makes its solutions) hold for this inventory with `M = max |D|` — a second route to `Nonempty (Solution n)` |

Which lemma the computable balance mirrors: `TileFrame.balance_blocks` (LN/Balance.lean) —
`greedy` with `r = 0`, then `orient`, then `bank` for `−Σ D` with the witnesses of `bank_two`,
then `apOrders_D`; `solution_of_columns_choice` maps each canonical block to its chosen version.

**Remark on M.** The general proof instantiates `solution_of_inventory_unsorted` with `M = 6n`;
its sufficient condition `hsmall` fails at every n ≤ 500 checked (it is a large-n bound). The
construction (tiles, order, greedy) does not involve `M`; with `M = max |D|` all hypotheses hold
at 39, 78, 80, 81, 130 (slide) and 39, 54, 81 (free sixes) (`general_route`, LEAN).

## Search (TESTED; `lake env lean --run research/beautiful/example/Search.lean (slide|free6) LO HI`)

"passes" = the computed tiling of the exact rules (`Example.exTiles`, greedy + bank) passes the
checks of `Tiling n`. Raw lines: `search_slide.txt`, `search_free6.txt` (also: failing hypotheses
of `solution_of_inventory_unsorted`, first failing field of `Position`/`Parity`).

| version | n ∈ [3, 500] passing (392 resp. 394 values) |
|---|---|
| slide | 39, 56, 64, 68, 70–71, 76, 78–81, 83–84, 86–89, 91–96, 100, 102–103, 108, 110–112, 115–116, 118–121, 123–152, 154–156, 158–160, 162–164, 166–208, 210–212, 214–216, 218–220, 222–264, 266–268, 270–272, 274–276, 278–280, 282–284, 286–344, 346–348, 350–352, 354–356, 358–424, 426–428, 430–432, 434–436, 438–500 |
| free6 | 39, 54–55, 59, 64, 68, 70–71, 76, 78–81, 83–84, 86–89, 91–96, 100, 102–103, 108, 110–112, 115–116, 118–121, 123–152, 154–156, 158–160, 162–164, 166–208, 210–212, 214–216, 218–220, 222–264, 266–268, 270–272, 274–276, 278–280, 282–284, 286–344, 346–348, 350–352, 354–356, 358–424, 426–428, 430–432, 434–436, 438–500 |

Failing n ≥ 39: slide 40–55, 57–63; free sixes 40–53, 56–58, 60–63; both: 65–67, 69, 72–75,
77, 82, 85, 90, 97–99, 101, 104–107, 109, 113–114, 117, 122, and n ≡ 1 (mod 4) at 153, 157, 161,
165, 209, 213, 217, 221, 265, …, 425, 429, 433, 437 (the square p² outside R1; last failure 437,
in agreement with `Slide/README.md`). Passing but outside the hypotheses of
`solution_of_inventory_unsorted` (lucky balance): slide 56 (bank K = 1), and with `hsmall` (M =
max|D|) failing but the sorted greedy hypothesis `hg` true: slide 64, 70, 86, 89; free6 55, 70.

### Why n < 39 fails (exact rules; first failing field of `Position` / `Parity`, TESTED; failure itself LEAN in `Minimal*.lean`)

c = C-run length (`c_pos`: c ≥ 1), a = A-run length (`F_lt_a`: a ≥ F + 1, room for the parity-switch
triple), `r2/r3/r4/w` (`room`, `r23` for free6) = a free run of negative or too small length (the
blocks of the two chains collide), `sq` = the square p² not in R1, `par.*` = a free run of odd
length, `pairs`/`blocks` = not enough pairs/AP blocks for fives/sixes, `K` = bank size (needs ≥ 2).
"cover" = LEAN `coverFails` (the canonical inventory does not use each number once);
"balance" = cover OK, balance fails (LEAN `residual_eq`, `bank_length`).

| n | n mod 8 | slide: m F H c a K | slide: failing fields | free6: failing fields | LEAN failure |
|---|---|---|---|---|---|
| 3 | 3 | 0 0 1 0 0 0 | c_pos, F_lt_a, r2, r3, r4, w, K | c_pos, F_lt_a, r23, room, r4, w, pairs, blocks, par.quads, K | cover |
| 4 | 4 | 1 0 0 0 1 0 | c_pos, r3, r4, w, K | c_pos, room, r4, w, K | cover |
| 5 | 5 | 1 0 0 0 1 0 | c_pos, r3, r4, w, sq, par.r1, K | c_pos, room, r4, w, sq, par.r1, par.quads, K | cover |
| 6 | 6 | 1 0 1 0 1 0 | c_pos, r3, r4, w, K | c_pos, room, r4, w, K | cover |
| 7 | 7 | 2 0 0 0 2 1 | c_pos, r3, r4, w, par.quads, K | c_pos, room, r4, w, par.quads, K | cover |
| 8 | 0 | 1 0 0 0 1 0 | c_pos, r3, r4, w, par.quads, K | c_pos, room, r4, w, par.quads, K | cover |
| 9 | 1 | 0 0 1 1 0 0 | F_lt_a, r2, r3, w, K | F_lt_a, r23, room, w, blocks, K | cover |
| 10 | 2 | 2 0 0 0 1 1 | c_pos, r3, r4, K | c_pos, room, r4, K | cover |
| 11 | 3 | 2 0 0 0 2 0 | c_pos, r3, r4, w, K | c_pos, room, r4, w, K | cover |
| 12 | 4 | 1 0 0 2 0 1 | F_lt_a, r2, par.quads, K | F_lt_a, r23, room, par.r23, par.quads, K | cover |
| 13 | 5 | 2 0 0 1 1 0 | r3, w, sq, K | room, w, sq, K | cover |
| 14 | 6 | 3 0 0 0 3 1 | c_pos, r3, r4, w, par.quads, K | c_pos, room, r4, w, par.quads | cover |
| 15 | 7 | 2 0 0 2 0 1 | F_lt_a, r2, par.quads, K | F_lt_a, r23, K | cover |
| 16 | 0 | 3 1 0 0 3 1 | c_pos, r3, r4, w, K | c_pos, room, r4, w, K | cover |
| 17 | 1 | 4 1 0 0 4 2 | c_pos, r3, r4, w, sq, par.r1, par.w | c_pos, room, r4, w, sq, par.r1, par.w, par.quads, K | cover |
| 18 | 2 | 4 1 0 0 3 2 | c_pos, r3, r4, par.quads | c_pos, room, r4, par.quads | cover |
| 19 | 3 | 4 1 0 0 4 1 | c_pos, r3, r4, w, par.quads, K | c_pos, room, r4, w, par.quads | cover |
| 20 | 4 | 3 1 0 2 1 1 | F_lt_a, K | F_lt_a, K | cover |
| 21 | 5 | 4 1 0 1 3 1 | r3, r4, w, sq, par.quads, K | room, r4, w, sq, par.quads, K | cover |
| 22 | 6 | 3 0 0 2 1 0 | K | K | **balance** (greedy leaves 2, bank empty) |
| 23 | 7 | 4 1 0 2 2 0 | r4, pairs, par.quads, K | r4, pairs, par.quads, K | cover |
| 24 | 0 | 5 2 0 0 5 1 | c_pos, r3, r4, w, par.quads, K | c_pos, room, r4, w, par.quads, K | cover |
| 25 | 1 | 6 2 0 0 6 2 | c_pos, r3, r4, w, sq, par.r1, par.w, par.quads | c_pos, room, r4, w, sq, par.r1, par.w, K | cover |
| 26 | 2 | 6 2 0 0 5 2 | c_pos, r3, r4 | c_pos, room, r4 | cover |
| 27 | 3 | 6 2 0 0 6 1 | c_pos, r3, r4, w, K | c_pos, room, r4, w | cover |
| 28 | 4 | 5 2 0 2 3 2 | r4, par.quads | r4, par.quads | cover |
| 29 | 5 | 6 2 0 1 5 1 | r3, r4, w, sq, K | room, r4, w, sq, K | cover |
| 30 | 6 | 5 1 0 2 3 1 | r4, par.quads, K | r4, par.quads, K | cover |
| 31 | 7 | 6 2 0 2 4 0 | r4, K | r4, K | cover |
| 32 | 0 | 5 1 1 2 3 1 | r3, w, K | w, K | slide: cover; **free6: balance** (greedy leaves −4, bank empty; no sign choice balances, TESTED) |
| 33 | 1 | 6 1 1 1 5 2 | r3, r4, w, sq, par.quads | room, r4, w, sq, K | cover |
| 34 | 2 | 6 1 1 0 5 3 | c_pos, r3, r4, w, par.quads | c_pos, r4, w, par.quads | cover |
| 35 | 3 | 6 1 1 2 4 2 | r3, r4, w, par.quads | r4, w, par.quads | cover |
| 36 | 4 | 5 1 1 4 1 2 | F_lt_a, r2, par.quads | F_lt_a, r23 | cover |
| 37 | 5 | 6 1 1 3 3 1 | r3, w, sq, K | w, sq, blocks, K | cover |
| 38 | 6 | 7 2 0 2 5 1 | r4, K | r4, K | cover |
| **39** | 7 | 6 1 1 4 2 2 | — | — | **passes** (LEAN example) |

(K for free6 differs from slide at some n; the `K` column is the slide's. The listed fields are
sufficient conditions of the general proof, not all of them are necessary at a given small n; the
LEAN column is the actual failure.)

### Variants (TESTED, `research/beautiful/example/VSearch.lean`)

Knobs (each keeps the mechanism; `Example/VLayout.lean`): slide (h) forced to 0/1; the C/A split
`c` (hence `a = m − ι − c`) any value 0..m; slide (t) forced to 0/1; the parity-switch triple
dropped when `a = F`; any odd square root `p` with `p² ≤ n`. All combinations, n = 3..45: **no
combination passes below 39** (at 39: 8 combinations, all equal to the exact rules up to
redundant knobs). With the cover alone (balance not asked), only n = 20 (switch dropped, a = F = 1;
Σ D is then odd, so no signs can balance it) and n = 22 (exact layout) work. Hence:

* **n = 22, VARIANT "balance signs by search"** (`Example/Slide22_signs.lean`, LEAN): exact
  layout, tiles, order and packing; the greedy leaves 2 and the bank is empty, so the exact rules
  fail; the mirror signs `[−1, 1, −1, 1, 1, −1]` (exhaustive search over the 2⁶ choices, first
  found) give Σ D = 0. n = 22 has F = H = 0 (no fives, no sixes), so the free-sixes version has
  the same objects there. It is a small illustration of tiles + mirroring, **not** of the full
  mechanism. The free-sixes n = 32 (cover OK) has no balancing signs (TESTED).
* n ≤ 20: not reached with any documented variant.

## Chosen examples and inactive steps

**Main example: n = 39** (both versions; `TRACE.md` parts 1–2). Active at 39: columns with start
level 1 for column 1 (cell 1 carries the loose piece `1^77`), fold (a = 2: one five, one triple),
slide (c = 4, radius 8, D = 16 each), one six, free runs and dominoes, AP quads, left-over quad,
V-domino to the five, the bank (K = 2, coins −6 and 10 in the slide version, 6 and −8 in free
sixes), slide (top) (θ = 1: N − 1 = 77 is the loose exponent). The parity switch is **active in
the slide version** (switch triple in order (b, v, s), D = 88) and inactive in free sixes.

**Inactive at 39**, with verified close-ups (exact rules):

| step | inactive at 39 because | close-up (LEAN) |
|---|---|---|
| slide (h) | h = 0 | n = 80, 81, 130 |
| slide (t) (slide version only) | t6 = 0 | n = 78, 80, 81 |
| window quad | oDom0 = 6 even | n = 80, 130; free6 54 |
| re-cut of an AP quad for the fives | recuts = 0 | n = 78, 80, 130; free6 54 |
| R2 non-empty (slide version) | r2Len = 0 | n = 78, 80, 81, 130 |
| square piece, hole p², hole pair | n ≢ 1 (mod 4) | n = 81 (p = 9, 81^51 = 9^102, hole pair {79, 83}); free6 81 |
| loose exponent = top of W | n ≢ 0, 3, 5 (mod 8) | n = 80 (z = 134) |
| piece `1^(2^t)`, column 1 loses its top cell | n ≢ 6 (mod 8) | n = 78 (1^128); free6 54 (1^64) |
| 1-triple `{1, N−2 ‖ N−1}`, no loose piece | n ≢ 2 (mod 8) | n = 130 |
| parity switch (free-sixes version) | Σ D already even | slide 39 shows it; first free6 n with it active: 68 (TESTED, no file built) |

`TRACE.md` contains the full traces of n = 39 (both versions), n = 80 and n = 81 and the variant 22.

## Replay and audit

    export PATH=$HOME/.elan/bin:$PATH
    lake build Example                                              # all example modules
    lake env lean research/beautiful/example/Axioms.lean            # #print axioms of 182 theorems
    python3 research/beautiful/example/trace.py > research/beautiful/example/TRACE.md

From scratch (Example build outputs deleted; LN, Slide, Free6 already built), 2026-12-20:
`Build completed successfully (6440 jobs)`, 48 s wall (largest module `Slide130`, 24 s).
Axiom audit (`axioms_output.txt`): 173 × `[propext, Classical.choice, Quot.sound]`, 9 × "does not
depend on any axioms" (the `solution` definitions). Placeholder scan of `Example/`: no `sorry`,
`admit`, `native_decide`, `axiom`, `implemented_by`, `@[extern]`.

Regenerate the example files (untrusted generator, re-checked by the build):

    lake env lean --run research/beautiful/example/Gen.lean slide 39 Example/Slide39.lean
    lake env lean --run research/beautiful/example/Gen.lean free6 39 Example/Free6_39.lean
    lake env lean --run research/beautiful/example/Gen.lean slide 22 Example/Slide22_signs.lean signs
    lake env lean --run research/beautiful/example/Gen.lean minimal slide 3 39 Example/MinimalSlide.lean

## Proposed LEAN_MAP.md entry (not edited here: file outside this agent's scope)

| claim | Lean | branch / commit | replay |
|---|---|---|---|
| worked example n = 39, exact rules (slide / free sixes): rules → tiles → placement → signs → pairs → equal products | `PowerProducts.Example.Slide39.example_main`, `…Free6_39.example_main` (+ `solution`, `general_route`) | `exp/example-lean`, see SUMMARY head commit | `lake build Example.Slide39 Example.Free6_39` |
| n = 39 is the smallest n where the exact rules work (both versions) | `PowerProducts.Example.MinimalSlide.N<n>.tilingFails`, `…MinimalFree6.N<n>.tilingFails`, n = 3..38 | same | `lake build Example.MinimalSlide Example.MinimalFree6` |

## Not met / open

* **n ≤ 20**: not reached, neither with the exact rules (proved impossible for this pipeline) nor
  with the documented parameter variants (TESTED). The smallest instance found is the n = 22
  sign variant, which lacks fives and sixes.
* Minimality of 22 among sign variants is TESTED only (knob search + exhaustive signs), not LEAN.
* M4a's "verified construction selected for the explainer" is not yet chosen; both versions are
  verified at 39. `general_route` uses `M = max |D|`, not the general proof's `M = 6n`.
* N's preliminary `EXAMPLE.md` (n = 39) differs from the Lean rules in details: the Lean slide
  version uses the parity switch at 39 (N: "does not show the parity switch") and the six/quads
  land on other columns; N's "first passing n per class mod 8" (80, 81, 130, 83, 68, 93, 78, 39)
  differs from the Lean pipeline's (slide: 56 [K = 1], 81, 130, 83, 68, 93, 70, 39 — class 0 and
  6 pass earlier here). The Lean data is authoritative.
