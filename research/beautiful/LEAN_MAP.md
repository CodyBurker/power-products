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

Last update: 2026-12-20 ~02:35 UTC.

## 0. The top

| Claim | Lean name | Where | Status |
|---|---|---|---|
| Power Products conjecture, all n ≥ 3 (W1 construction + certificates ≤ 5397) | `PowerProducts.power_products_proven` | master, `PowerProductsFinal.lean` | LEAN (`scripts/check.sh`) |
| Same, via the binary Design L (n ≥ 4096) + certificates ≤ 4099 | `PowerProducts.power_products_binary` | exp/binary-final, `PowerProductsBinary.lean` | LEAN (`scripts/check_binary.sh --full`, 2026-12-20) |
| Same, via the slide design (the beautiful-proof candidate), n ≥ n₀ = 4096 + certificates | `power_products_slide` (planned) | exp/slide-lean, `PowerProductsSlide.lean` | OPEN — milestone M6 |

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

## 4. The slide design (construction-specific) — all open in Lean

| Claim (source) | Planned Lean obligation | Owner | Status |
|---|---|---|---|
| The construction itself as functions of n (CL §4.1) | `Slide/Layout.lean` (executable definitions: `Params`, `params n`, families, free runs, closure, inventory `Fl`/`Qa`, pieces; authoritative) | LA | definitions pushed (9915880); tested by `Slide/Test.lean` |
| Lemma C3: class counts of column heights, with L = log₂N: \|60·cnt₁ − N\| ≤ 60⌊L/4⌋ + 63; \|120·cnt₂ − N\| ≤ 120⌊(L−1)/4⌋ + 127; \|15·cnt₃ − N\| ≤ 15⌊(L+2)/4⌋ + 15; class 0: 30, +31; odd heights: 12, +24; transfer to an adjusted `use`; 630·L ≤ N for N ≥ 8192 (G §2) | `Slide.count_class1`, `count_class2`, `count_class3`, `count_class0`, `count_odd`, `count_coarse`, `classCount_diff`, `count_adjusted`, `log_mul_le` | LC, `Slide/Count.lean` | **LEAN** (orchestrator re-built and checked axioms 2026-12-20 02:10 UTC). Caveat: at N = 8192 the constant terms are large (class 2: up to 487 against N/40 ≈ 205), so position margins at the threshold need the exact forms |
| Positions: blocks in order, runs non-empty, F ≤ a, pairs for the fives, window available (CL §4.4; G PROOF.md §4 P1–P7; RV's extra inequalities) | `Slide/Position.lean`: `params_counts`, `pos_P1`…`pos_P7`, `square_mem_R1` | LC (round 2, running) | CANDIDATE (paper: N ≥ 2000; TESTED) |
| Square: largest odd p² ≤ n lies in R1; hole pair iff n ≡ 1 (mod 8) (SQ Lemma SQ, CL Thm 4.6) | part of Position/ParitySpec | tbd | CANDIDATE (paper: n ≥ 770) |
| Parity: every free run even after the three slides (CL Theorem 4) | `ParitySpec`, `Slide/Parity.lean` | CL | CANDIDATE |
| Coverage: every exponent in exactly one tile or piece (`hnum`) | `CoverSpec` | LA | CANDIDATE — the bulk |
| Packing counts: #triples, #fives, #sixes = column demands; board count | `PackSpec` | tbd | CANDIDATE |
| Balance capacity: |D| bounds, K ≥ 2, greedy hypothesis, parity switch | `Slide/Balance.lean` (hM, hpar, hK, hg, hsmall) | LN (round 5, running) | CANDIDATE |
| Main theorem from the specs; glue with certificates | `slide_theorem`, `power_products_slide` | LA | OPEN |

## 5. Computational evidence (discovery tools, never acceptance)
See `COMPARISON.md` §4 for the records in the owner's required form.
