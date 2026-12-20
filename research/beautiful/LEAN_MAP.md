# LEAN_MAP — every mathematical claim of the beautiful-proof program and its Lean theorem

Owner's rule (MISSION_ADJUSTMENT_4.md): a claim is **established** only when the Lean kernel has
checked it (no sorry/admit/native_decide/axiom; axioms within propext, Classical.choice,
Quot.sound). Paper proofs are *candidate arguments*; computations are *discovery tools*.
Status column: **LEAN** (kernel-checked; where, and how to re-check) · **CANDIDATE** (paper
argument exists, Lean statement not yet proved) · **TESTED** (computation only) · **OPEN**.
Kept by the orchestrator; agents update the rows they own through their SUMMARY files.
Lean development of the new proof: branch `exp/slide-lean` (shared worktree), libraries `LN`
(frame, generic lemmas) and `Slide` (the construction); detailed hypothesis map:
`research/beautiful/ln/DEPENDENCY_MAP.md` on that branch.

Last update: 2026-12-20 ~07:00 UTC.

## 0. The top

| Claim | Lean name | Where | Status |
|---|---|---|---|
| Power Products conjecture, all n ≥ 3 (W1 construction + certificates ≤ 5397) | `PowerProducts.power_products_proven` | master, `PowerProductsFinal.lean` | LEAN (`scripts/check.sh`) |
| Same, via the binary Design L (n ≥ 4096) + certificates ≤ 4099 | `PowerProducts.power_products_binary` | exp/binary-final, `PowerProductsBinary.lean` | LEAN (`scripts/check_binary.sh --full`, 2026-12-20) |
| Same, via the **three-slide design** (baseline of the beautiful-proof program): n ≥ 4096 by the construction, 3 ≤ n ≤ 4095 by the existing certificates | `PowerProducts.power_products_slide` | exp/slide-lean @ **1d9d65b**, `PowerProductsSlide.lean` | **LEAN — M6 reached 2026-12-20 03:37 UTC.** Command: `scripts/check_slide.sh --full` (builds `LN`, `Slide`, `PowerProductsSlide`; placeholder scan; `#print axioms` of all 442 theorems; obligations). Result: `ALL SLIDE CHECKS PASSED (--full); open obligations: 0`, `power_products_slide : PowerProductConjecture is PROVED (unconditional)`, axioms ⊆ {propext, Classical.choice, Quot.sound}, spec checksum identical to master. Run twice by the orchestrator: on the shared build, and **from scratch** in a fresh checkout (`.claude/worktrees/audit-slide`: every `LN/*`, `Slide/*` and `PowerProductsSlide` olean rebuilt; only the unchanged `PowerProducts`/`Certs` outputs reused). Log: scratchpad `audit_slide_clean.log` (copied to `data/audit_slide_clean_1d9d65b.log`) |
| Same, via **free sixes** (first compression candidate; adjustment 5): n ≥ 4096 by the construction without the six block and without slide (t), 3 ≤ n ≤ 4095 by the existing certificates | `PowerProducts.Free6.free6_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)`; `power_products_free6 : PowerProductConjecture` | exp/free6-lean @ **2307610**, `Free6/*.lean`, `PowerProductsFree6.lean` | **LEAN — verified 2026-12-20 04:05 UTC.** Command: `scripts/check_free6.sh --full` (checks that the spec, `LN/`, `Slide/` are untouched; builds `Free6` and `PowerProductsFree6`; placeholder scan; `#print axioms` of all 103 theorems; obligations; dependency scan). Result: `ALL FREE6 CHECKS PASSED (--full)`, `power_products_free6 : PowerProductConjecture is PROVED (unconditional)`, obligations `Slide.count_obl`, `Slide.pack_obl`, `Slide.board_obl` (reused), `Free6.position_obl6`, `Free6.parity_obl6`, `Free6.cover_obl6`, `Free6.bank_obl6`; axioms ⊆ {propext, Classical.choice, Quot.sound}. Run by the orchestrator in the fresh checkout `audit-slide` (Free6 built from scratch on the clean LN/Slide build). Log: `data/audit_free6_clean_2307610.log`. **Caveat (not a gap in correctness):** `Free6/` imports the reusable half of `Slide/`; six names of the six block (`t6`, `y0`, `r2Start`, `r3Start`, `wStart`, `wLen`) still occur in statements of reused lemma bundles and in `Params.z`; `Position6.w` keeps an unneeded `2H`. A standalone library without them is a clean-up task after the M4 decision. The three-slide proof (`power_products_slide`, exp/slide-lean 1d9d65b) stays as the verified baseline. |

## 1. The frame (layers C and L) — all LEAN

Re-check: on exp/slide-lean, `lake build LN` (the Lake library `LN` exists since 85d4bad).

| Claim | Lean name | File | Status |
|---|---|---|---|
| A list of placed zero-sum tiles + valid pieces + one permutation of 1..2n + Σ D = 0 gives a solution | `solution_of_tiling` | LN/TileFrame | LEAN |
| Placing a tile at level ℓ adds ℓ·(sum) to the 2-adic weight; zero-sum tiles are translation invariant | `wsum_shift` | LN/TileFrame | LEAN |
| The pieces 1^z and (p²)^e = p^(2e) are valid with excess 0 | `Piece.loose_valid`, `Piece.square_valid`, `loose_excess`, `square_excess` | LN/TileFrame | LEAN |
| Bases are the disjoint union of the columns k·2^i; exponents are the chains O and V | `columns_perm`, `mem_frameExps` | LN/Columns | LEAN |
| Column form of the frame | `solution_of_columns` | LN/Columns | LEAN |
| AP quad {x, x+6 ‖ x+2, x+4}: orders with D ∈ {0, ±6, ±8, ±10} | `apOrders_spec`, `apOrders_D` | LN/Balance | LEAN |
| Bank: K ≥ 2 AP quads reach every even t, |t| ≤ 10K; greedy signing | `bank`, `greedy`, `orient` | LN/Balance (after g/Bank.lean) | LEAN |
| Balance layer: greedy-ordered zero-sum blocks with even Σ D + K ≥ 2 AP quads ⇒ orders and signs with Σ D = 0 | `balance_blocks` | LN/Balance | LEAN |
| Packing: a height L ≥ 3 is one head tile of size 0, 5, 6, 3 (L mod 4) plus quads | `packing`, `blocksLen_head_quads` | LN/Balance | LEAN |
| Frame with Σ D = 0 derived, column form | `solution_of_columns_balanced` | LN/Assemble | LEAN |
| **Inventory theorem**: tiles as one inventory; heads by usable height mod 4; quad count derived | `solution_of_inventory` | LN/Inventory | LEAN |
| Same with F in any order (sorted internally) under hM, hsmall | `solution_of_inventory_unsorted`, `greedy_of_sorted` | LN/Greedy | LEAN |
| Instances n = 16, n = 32 | `solution_16`, `solution_32`, `solution_32_inventory` | LN/Example* | LEAN (`decide`) |
| Counting on the board | `card_frameExps`, `card_bases_mod4`, `height_eq_iff`, `card_height`, `card_height_approx`, `classCount_eq_sum` | LN/Counting | LEAN |
| The exponent list is a permutation of the two chains as runs: O = `run (sigma N) 2 (nO N)`, V = `run (vzero N) 4 (nV N)`; closed forms for σ, τ, v₀ and the tops | `frameExps_perm_chains`, `sigma_spec`, `vzero_spec`, `tau_spec`, `oChain_top`, `vChain_top`, `mem_run2/4/8`, `nodup_run` | LN/Chains | LEAN (orchestrator re-built 2026-12-20 02:10 UTC) |

## 2. Closure (layer T, generic part)

| Claim (source) | Lean name | File | Status |
|---|---|---|---|
| Pairs of one difference, evenly many, close into zero-sum quads (CL Lemma 1) | `pairUp_spec` | LN/Closure | LEAN |
| An O-run is AP quads plus at most one domino; runs split | `orun_perm`, `run_split`, `run_dominoes` | LN/Closure | LEAN |
| Closure of even unions incl. re-cuts and hole pairs (CL Theorem 3(a)) | `closure_pairs`, `closure_runs` | LN/Closure | LEAN |
| CL Theorem 3(b) (closure with a window quad, general form) | — | — | **FALSE as stated** (RV E1: X = {13,…,23 odd} ∪ {18, 22}, f = 2, exhaustive); the construction only needs re-cuts away from the window; corrected statement to be proved inside CoverSpec |
| Window quads, both forms (CL Theorem 3(b) pieces) | `windowQuad_ssum`, `windowQuad'_ssum`, `orun_window`, `orun_window'` | LN/Closure | LEAN |
| Type law; a quad has evenly many odd elements (CL T2′, T2 necessity) | `typeLaw`, `quad_odd_even` | LN/Closure | LEAN |
| Tiling group Z/4 ⊕ Z/2, "no other additive invariants" (CL Theorem 2) | — | — | CANDIDATE (not needed for the main theorem) |
| Non-multiples of 4 in an interval are a union of quads iff count ≡ 0 (4) and evenly many odd (CL Theorem 5) | — | LN (planned) | CANDIDATE |
| Slide graph / F₂ structural theorem (owner's hypothesis) | — | — | OPEN (CL) |

## 3. Tile identities and unification

| Claim (source) | Lean name | File | Status |
|---|---|---|---|
| Parallelogram lemma: defect 2^(aq+bp); zero sum; triple and AP-quad values (U Lemma P) | `parallelogram_defect`, `parallelogram_defect'`, `parallelogram_zero_sum`, `triple_defect_svb`, `triple_defect_sbv`, `ap_quad_four`, `ap_quad_zero`, `slide_defect` | exp/beauty-u, `research/beautiful/u/Parallelogram.lean` | LEAN (agent's report; to be re-checked and merged into exp/slide-lean) |
| I1, I2, I3 as zero-sum blocks with exact D; families as runs (A-run triples and fives, C-run, sixes in both forms) | `tripleBlock_ssum`, `tripleBlock'_…`, `fiveBlock_ssum`, `sixBlock_ssum`, `aTriples_exps`, `aFives_exps`, `cTriples_exps`, `sixes1_exps`, `sixes3_exps` (+ `_spec`) | LN/Families | LEAN (orchestrator re-built 02:20 UTC) |
| Board facts: heights ≥ 3, column 1, uncovered cells, `hcount` per class of n mod 4 | `height_ge_three`, `height_one`, `length_uncoveredU*`, `hcount_iff`, `hcount_of_class`, `hcount_loose03`, `hcount_square1`, `hcount_nil2`, `hcount_loose2` | LN/Board | LEAN (same) |
| Triple parity switch (D changes by 3s); \|D\| ≤ 3N for every tile type; window quads with D = 5 / 3; the triple {1, N−2 ‖ N−1} has D = N − 3 | `triple_parity_switch`, `tripleBlock_perm`, `tripleBlock_absD`, `fiveBlock_absD`, `six1_absD`, `six3_absD`, `pairBlock_absD`, `apBlock_absD`, `windowQuadA_absD`, `windowQuadB_absD`, `oneTriple_D` | LN/DBounds | LEAN (same) |
| LA's block orders (five, six, window, 1-triple) = LN's blocks up to permutation, with D | `fiveLA_*`, `six1LA_*`, `six3LA_*`, `winLA0_*`, `winLA1_*`, `sixes1LA_exps`, `sixes3LA_exps`, `aPairs_eq_map`, `oneTriple_eq` | LN/LayoutBlocks | LEAN (same) |

## 4. The slide design (construction-specific)

Audit of record: **orchestrator, head 1d9d65b of exp/slide-lean, 2026-12-20 03:37 UTC, from-scratch
rebuild: `scripts/check_slide.sh --full` PASSED, 442 theorems, all seven obligations, standard axioms**
(see §0). `n₀ = 4096`. Exact spec statements: `Slide/Spec.lean`; handoff and claim ↔ theorem table
for the cover proof: `Slide/README.md`. A commit message saying "(LEAN)" is not evidence; only the
audit script passing at that head is.

| Claim (source) | Lean name | Owner / file | Status |
|---|---|---|---|
| The construction as functions of n (CL §4.1; deviations in README) | `Params`, `params n`, namespace `Params` | LA, `Slide/Layout.lean` | definitions (LEAN-compiled; `sqp_spec` LEAN) |
| Lemma C3 (G §2) | `count_class1/2/3/0`, `count_odd`, `count_adjusted`, `log_mul_le` | LC, `Slide/Count.lean` | **LEAN** (orchestrator re-built) |
| CountSpec for `params n` | `count_obl : CountObl` | LA, `Slide/Main.lean` | **LEAN** (LA's audit) |
| PackSpec: usable heights ≥ 3 (column 1; column p: 8p ≤ 2n) | `pack_obl : PackObl` | LN, `Slide/Pack.lean` | **LEAN** (LA's audit) |
| BoardSpec: cell count `hcount` per class | `board_obl : BoardObl` | LN, `Slide/Board.lean` | **LEAN** (LA's audit) |
| Balance hypotheses for LA's inventory, any `Params`: sizes, zero sums, hsplit, hQ, hpar (switch), hM, hsmall from κ = 4(c+h+ι) | `Params.balance_slide`, `Params.solution_of_slide`, `kappa_eq`, `bank_of_numeric`, `closure_slide`, `T5_exps`; `LN/ClosureExplicit.closure_explicit` | LN, `Slide/Balance.lean` | **LEAN** (LA's audit) |
| Six specs ⟹ solution; all n ≥ n₀ from the specs | `solution_of_specs`, `slide_theorem`, `slide_of_obligations` | LA, `Slide/Main.lean` | **LEAN** (conditional) |
| Obligations + certificates 3..4099 ⟹ conjecture | `power_products_of_slide_obligations` | LA, `PowerProductsSlide.lean` | **LEAN** (conditional) |
| PositionSpec: 8 fields (c ≥ 1, F + 1 ≤ a, R2, R3, R4, W, square in R1, pairs) (G P1–P7, RV G1) | `position_obl : PositionObl` | LC, `Slide/Position.lean` (`PosBase`, `clean`, `lite`, `honest_runs`, `order_O`, `order_V`, `pos_P1`…`pos_P7`, `square_mem_R1`, `params_counts`, `log_sub12`) | **LEAN** (orchestrator's audit 7b3fb22; ~20 s build) |
| BankSpec: K ≥ 2, \|κ\| ≤ 10K, M ≤ 10K + c\|κ\| (RV G3) | `bank_obl : BankObl` (`apA_length_ge`, `recuts_le`, `bank_length`, `pairs_enough`, `bank_numeric`) | LC, `Slide/Position.lean` | **LEAN** (same audit) |
| ParitySpec: \|R1\| ≡ ε; R2, R3, R4, W even; pairs ≡ F (count mod 4; RV G2, CL §4.2 step 7) | `parity_obl : ParityObl` | LN, `Slide/Parity.lean` (`facts_of`, `r1_par`…`w_par`, `quads_par`, `sum_use`) | **LEAN** (same audit; repaired at 2b500ba after the first version failed to compile) |
| CoverSpec = `hnum`: every exponent and uncovered cell exactly once | `cover_obl : CoverObl` (`cover_spec`, `cover_core`, `free_exps`, `r1_exps`, `r3w_exps`, `oChain_eq`, `vChain_eq`, `even_Os`, `even_pairs`; LN's `cover_of_exps`, `uncovered_perm`) | LA, `Slide/Cover.lean`, `CoverCore`, `CoverLin`, `CoverRuns`; LN, `Slide/CoverCells.lean` | **LEAN** (audit 1d9d65b); no spec had to change |
| Main theorem | `power_products_slide : PowerProductConjecture` | LA, `PowerProductsSlide.lean` | **LEAN** (audit 1d9d65b, see §0) |

Tested (discovery only): LA's Lean harness — the 17 hypotheses of `solution_of_inventory_unsorted`
and the six specs evaluate true on 922 n in [4096, 100007]; `scripts/slide_specs.py`: no failing
field for n in [438, 4·10⁶].

## 0c. Coins, crumbs, change (adjustment 6) — exp/fc-lean @ 9facc66 — **LEAN, unconditional**

`PowerProducts.power_products_coins : PowerProductConjecture` (`PowerProductsCoins.lean`):
`Coins.coins_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)` + the existing certificates for
3 ≤ n ≤ 4095. Command: `scripts/check_coins.sh --full --closed`. Orchestrator's run
(2026-12-20 06:55 UTC, audit worktree, `Coins/`, `FC/` and `PowerProductsCoins` built there from
scratch): `ALL COINS CHECKS PASSED (--full)`, exit 0; spec checksum OK; existing proof identical
to origin/master, `LN/` identical to exp/slide-lean 1d9d65b; 15 files without placeholders;
183 theorems, all on {propext, Classical.choice, Quot.sound}; the five obligations proved.
Log: `data/audit_coins_9facc66.log`. Standalone: imports only `LN/` and
`FC/{Frame, Crumbs, Shed, Greedy}` (no `Slide/`, no `Free6/`). Sizes: `Coins/` 1924 lines
(incl. Count 369 copied from Slide/Count, Room 167 by D, TestLayout 124), generic FC 1145.

| Claim | Lean name | File | Owner |
|---|---|---|---|
| frame theorem with an offset (pieces with torque E on column 1) | `FC.solution_of_inventory_offset`, `balance_blocks_offset` | `FC/Frame.lean` | C |
| free column: crumbs on the cells of column 1, board count for d = −1, 0, +1, column 1 ≡ 0 (mod 4) from the count alone, inventory + crumbs → `Solution n` | `FC.board_count`, `use_one_mod4`, `pieces_valid`, `solution_of_crumbs` | `FC/Crumbs.lean` | LF |
| "pair up; the odd one out": closure of free runs with no parity hypothesis | `FC.run_shed`, `pairUp_shed`, `closure_shed_runs`, `length_crumbsOf_le` | `FC/Shed.lean` | LF |
| layout: one slide of triples, one run of fives, one run of sixes, coins, crumbs; square (p²)^σ = p^(2σ) for d = −1; 2^t a crumb for d = +1 | `Coins.Params`, `params` | `Coins/Layout.lean` | K (design), LF |
| counts T, F, H (Lemma C3 with j = 2) | `Coins.count_obl` | `Coins/Count.lean` | LC, LF |
| room I1, I2, I3, square window; capacity Δ + 20 ≤ 10K, 45N ≤ T·Δ | `Coins.position_obl`, `capacity_obl` (`KRoom.k_room`, `k_room_sq`, `B.change`, `Q.change`, `B.offset`) | `Coins/Position.lean`, `Coins/Room.lean` | D, LF |
| every exponent exactly once | `Coins.cover_obl` | `Coins/Cover.lean` | LF |
| balance (frame's greedy with the crumbs as offset; parity by the order of the last triple) | `Coins.balance_obl` | `Coins/Balance.lean` | LF |
| n ≥ 4096 | `Coins.coins_solutions` | `Coins/Final.lean` | LF |

Notes: the Lean balance is the greedy of the frame, not K's "notes and change" (paper form).
Identities of the paper form are LEAN as single files on the agents' branches (not part of the
library): K `k6/lean/Foursome.lean`, `Change.lean`, examples n = 11, 14, 37, 39
(`CoinExamples.lean`); C `c6/lean/C6Rigid.lean` (necessity), `C6Fine.lean`, `C6FineFrame.lean`
(fine weight; C2); B `b6/lean/PairedFives.lean`, `PairedSixes.lean`, `Steelyard.lean`;
A `a6/lean/Antipode.lean`, `AntipodeFC.lean`. The worked example of §4a is for the two older
versions and has to be redone for this one (M4a recheck).

## 0d. Coins, crumbs, change — balanced BY RULE (notes and change) — exp/fc-lean @ 87324ff — **LEAN, unconditional**

`PowerProducts.power_products_coins_notes : PowerProductConjecture` (`PowerProductsCoinsNotes.lean`):
`CoinsN.rule_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)` + the existing certificates for
3 ≤ n ≤ 4095. Command: `scripts/check_coinsn.sh --full`. Orchestrator's run (2026-12-20
08:02 UTC, audit worktree, `CoinsN/` and `PowerProductsCoinsNotes` built there from scratch):
`ALL COINSN CHECKS PASSED (--full)`, exit 0; spec checksum OK; existing proof identical to
origin/master, `LN/` identical to exp/slide-lean 1d9d65b, the audited Coins proof identical to
9facc66; 25 files without placeholders; 115 theorems on {propext, Classical.choice, Quot.sound};
**part (f): the dependency closure of `rule_solutions` contains no `*.Greedy` module and no
greedy constant** — every side is given by the rule. Direct check by the orchestrator:
`#check (power_products_coins_notes : PowerProductConjecture)` and `#print axioms` (standard).
Log: `data/audit_coinsn_87324ff.log`. `CoinsN/` 1979 lines on top of `Coins/` (layout of the
families, counts, room, cover), `FC/{Crumbs, Shed}`, `LN/`. §0c stays verified and untouched.

| claim (told in the explainer) | Lean | status |
|---|---|---|
| Foursome: torques in arithmetic progression with sides + − − + cancel in fours | `CoinsN.foursome`, `alt_const` (`Signs.lean`) | LEAN |
| Notes and change: m notes of equal torque Δ, coins, an even remainder ⇒ explicit sides with total 0 (round(R/2Δ) notes change side; the rest ≤ Δ is paid by coins in orders 10, 8, 6) | `CoinsN.notes_and_change`, `afterNotes_le`, `pay_sum` (`Change.lean`) | LEAN |
| Frame with chosen orders; crumbs on column 1 on alternating sides; column 1 may be full | `CoinsN.solution_of_orders`, `storque_bounds`, `Tray` (`Frame.lean`) | LEAN |
| The rule gives a solution whenever five decidable conditions hold (every n ≥ 2): tray, cover, switch ⇒ T ≥ 1, the notes exist, the change ≤ the coins | `CoinsN.solution_of_rule` (`Main.lean`) | LEAN |
| The five conditions hold for every n ≥ 4096 (|R| ≤ Δ + 39N + 14 < (T − 1)Δ) | `CoinsN.cover_n`, `CoinsN.fits`, `CoinsN.rule_solutions` | LEAN |
| n = 11, 14, 37, 39, 181 are instances of the same theorem (the kernel evaluates the five conditions; `decide +kernel`, no `native_decide`) | `CoinsN.rule_11`, `rule_14`, `rule_37`, `rule_39`, `rule_181` (`Small.lean`) | LEAN |
| The rule works for every n ≥ 181 and for 129 values below (49 failures in [3, 180]) | `TestLayout.check` + `scripts/rule_verify.py`: [181, 1200] 1020/1020; 476 samples ≥ 4096 | TESTED (agent's run; not re-run by the orchestrator) |

Notes. (1) The free part of `CoinsN/Layout.lean` is the designer's (adjacent free runs joined,
p² cut out of its run, V-coins per run), not `Coins/Layout.lean`'s; the three families, counts,
room and cover statements are shared. (2) Replacing the certificates on [181, 4095] by kernel
evaluation of the rule is possible in principle (≈ 20 s at n = 1000, ≈ 100 CPU hours in all):
not done, and it would move computation, not complexity. (3) The displayed worked example
(M4a) must still be tied to these definitions: §4a describes the older versions.

## 4a. The worked example (M4a) — exp/example-lean @ 8814d8d

Replay: `lake build Example` and `lake env lean research/beautiful/example/Axioms.lean`.
Orchestrator's run (fresh checkout, Example built from scratch, 2026-12-20 ≈ 04:15 UTC):
`Build completed successfully (6440 jobs)`; 182 theorems: 173 on {propext, Classical.choice,
Quot.sound}, 9 on no axioms; no placeholder in `Example/`. Trace for the animator (generated from
the verified literals): `research/beautiful/example/TRACE.md`; search tables: `…/SUMMARY.md`.

| Claim | Lean name | File | Status |
|---|---|---|---|
| n = 39, exact rules, three-slide: rules → tiles (`(params 39).T3/T5/T6/Q/pieces`) → placement (`assign`) → order (`sortByD`) → greedy signs and coins → the displayed pairs → `Solution 39` of the original spec | `Example.Slide39.example_main` (+ `params_eq`, `layout_*`, `T3_eq`…`pieces_eq`, `placement_eq`, `Fs_eq`, `signs_eq`, `running_eq`, `coins_eq`, `final_eq`, `tiling`, `solution`, `general_route`) | `Example/Slide39.lean` | **LEAN** |
| the same for free sixes | `Example.Free6_39.example_main` | `Example/Free6_39.lean` | **LEAN** |
| n = 39 is the smallest n at which the exact deterministic pipeline works (both versions): for 3 ≤ n ≤ 38 the computed tiling fails (cover fails, except n = 22 and, in free sixes, n = 32, where the bank is empty) | `Example.MinimalSlide.N<n>.tilingFails`, `Example.MinimalFree6.N<n>.tilingFails`, `coverFails`, `residual_eq`, `bank_length` | `Example/MinimalSlide.lean`, `MinimalFree6.lean` | **LEAN** (proved minimum for the stated rules) |
| close-ups of steps inactive at n = 39 (exact rules): n = 78 (1^(2^t), slide (t), re-cut), 80 (slides (h), (t), window quad, re-cut, z = top of W), 81 (square 81^51 = 9^102, hole, hole pair), 130 (1-triple); free sixes: 54 (window, re-cut, 1^64), 81 (square) | `Example.Slide78/80/81/130.example_main`, `Example.Free6_54/81.example_main` | `Example/*.lean` | **LEAN** |
| n = 22 **variant** (exact layout, tiles, order, packing; mirror signs by exhaustive search instead of greedy because the bank is empty; no fives, no sixes) | `Example.Slide22_signs.*` | `Example/Slide22_signs.lean` | **LEAN**, labelled variant; "smallest found", minimality among variants TESTED only |
| n ≤ 20 with the exact rules | — | — | impossible for this pipeline (the minimality theorems); documented parameter variants (forced h, c/a split, forced t, no switch when a = F, other odd p) found nothing below 39 (TESTED) |
| computable versions of the balance witnesses (`greedySigns`, `orientB`, `bankCoins`, `apOrderFor`, `chosen`, `finalBlocks`, `exTiles`), mirroring `TileFrame.greedy`, `orient`, `bank`, `apOrders_D`, `balance_blocks`, `solution_of_columns_choice` | `Example/Basic.lean` | | **LEAN** (definitions + per-example equalities) |

Note: the general theorem's bound M = 6n is not met at small n (`hsmall` with M = 6n fails for
every n ≤ 500); the examples check the frame theorem with M = max |D| (`general_route`). The
construction does not depend on M.

## 4b. The worked example for the rule-balanced coins proof (M4a recheck) — exp/example-coins @ a12a6ee — **LEAN**

`Example/CoinsRule.lean` (generated by `research/beautiful/example/coins_gen.py`; text
`research/beautiful/example/COINS_EXAMPLE.md`), on top of exp/fc-lean 87324ff. Orchestrator's
check (2026-12-20 ≈ 08:15 UTC): `lake env lean` on the file in the audit tree: no errors, 5 s;
no placeholder; `N11.example_main` on {propext, Classical.choice, Quot.sound}, `Small.rule_min`
on propext only, `N11.solution : Solution 11` on no axioms. Everything by `decide +kernel`.

| claim | Lean (namespace `PowerProducts.Example.CoinsRule`) | status |
|---|---|---|
| For 3 ≤ n < 11 the hypotheses of `CoinsN.solution_of_rule` fail (3, 4: the parity switch has no triple; 5, 6, 9, 10: no tray; 7, 8: the notes do not fit) | `Small.rule_min`, `fails_3` … `fails_10` | LEAN — minimality **for this rule**, not a proven minimum over all constructions |
| n = 11: the hypotheses hold; the rule's blocks with sides, the columns and the packed tiles equal the displayed literals; the tiling has the displayed sides; they are a solution | `N11.hyps`, `LR_eq`, `torques_eq`, `columns_eq`, `final_eq`, `lhs_eq`, `rhs_eq`, `N11.example_main`, `N11.solution` | LEAN |
| The displayed equation: 1^14 · 3^7 · 4^15 · 8^21 · 10^22 · 12^11 = 2^17 · 5^9 · 6^18 · 16^19 · 20^13 | `N11.lhsD`, `N11.rhsD` in `example_main` | LEAN |
| Close-ups, each with `rule_instance` and `example_main`: n = 14 (d = +1: 16 is a crumb; parity switch; one note), n = 22 (change paid), n = 37 (d = −1: 49^19 = 7^38), n = 48 (fives and sixes) | `N14.*`, `N22.*`, `N37.*`, `N48.*` | LEAN |
| Each close-up is the smallest n showing its feature | `coins_gen.py` scan | TESTED |

One link is by construction, not by a lemma: the cell map inside LN's
`solution_of_columns_choice` and the example's `lookupB` table are the same function written
twice (the same status as in §4a). **For the explainer:** n = 11 is nearly trivial — two
triples of torque +4 and −4, one coin, one crumb on the cell 1; it shows no fives, sixes,
switch, notes, change or square. It is the smallest instance, not a faithful display of the
mechanisms: those need the close-ups, and n = 48 is the first order showing them together.

## 4c. Documents derived from the verified proof (2026-12-20)

| document | where | derived from | checks |
|---|---|---|---|
| Paper, 22 pages | `paper/power_products.tex`, `.pdf` (from exp/paper-coins 870595d) | §0d, §4b; every statement tagged [Lean] / [paper proof] / [tested]; appendix A: claim ↔ declaration ↔ file | `paper/check_paper.py` (builder from the paper's own statement: literals of n = 11, 14, 22, 37, 48 reproduced; [181, 1200] 1020/1020; samples ≥ 4096) re-run by the orchestrator; independent referee pass against the Lean sources (`review/referee_paper/REPORT.md`, 17 issues, all applied); rebuilt from source by the orchestrator (22 pages, no warnings) |
| Explainer script, 22 scenes, 27:44 | `EXPLAINER_SCRIPT.md`, `MANIM_PLAN.md`, `STORYBOARD.md`, `explainer/` (from exp/explainer-coins 6cf0580) | §0d, §4b; scene notes name declaration, file, branch @ commit | `explainer/make_data.py` (numbers from the Lean literals, assertions on every quoted tile), `explainer/timing.py`; independent check (`review/explainer_check/REVIEW.md`, 10 issues, all applied). Open: a timed human read-through |

## 5. Computational evidence (discovery tools, never acceptance)
See `COMPARISON.md` §4 for the records in the owner's required form.
