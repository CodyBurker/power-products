# SUMMARY — Agent N (narrative), branch `exp/beauty-n`

**All deliverables are PRELIMINARY — discovery aids, to be re-derived from the verified Lean
proof** (owner's adjustment 4). Labels: LEAN / CAND (candidate paper argument) / TESTED.

## Files
`COLD.md` (cold start, written before reading any construction) · `FIVE_SENTENCES.md` ·
`ONE_PAGE.md` · `NARRATIVE.md` (discovery path with the five questions per stage; the
minimalist's interrogation; arbitrary-feeling steps with ranked proposals) · `EXAMPLE.md`
(n = 39 complete, n = 83, n = 89) · `STORYBOARD.md` (12 scenes) · `CONCEPTS.md` (25 concepts;
verdict on A–D; scores) · `scripts/` (`build.py` re-implementation + exact check, `example.py`,
`leftover_rule.py`, cold-start scripts) · `data/` (sweep records, example outputs) · `LOG.md`.

## 1. Strongest results

| # | statement | label | where |
|---|---|---|---|
| N1 | Independent re-implementation of the selected construction from the text of CLOSURE.md §4.1 (no search; every obligation asserted; check against the original statement: permutation of 1..2n and prime-by-prime equality, big integers on demand): **every n in [438, 8000] passes**; in [262, 437] 14 failures, all n ≡ 1 (mod 4), all "square in a used block". | TESTED | `scripts/build.py`, `data/sweep_438_4000.txt`, `data/sweep_4001_8000.txt` |
| N2 | The same rules, unchanged, already give a solution at **n = 39** (the smallest such n; all of 3..38 fail), and at n = 68, 71, 76, 78–81, 83, …; n = 83 exhibits every generic ingredient (all three slides on, window quad, re-cut, parity switch), n = 89 the square with a hole pair. So the worked example can be the *actual general mechanism* with all 78 numbers shown. | TESTED | `EXAMPLE.md`, `data/example_n*.txt` |
| N3 | **Proposal P1 (free sixes).** Delete the six block, the window identity I3 and slide (t); after the closure let each six take one V-domino and two consecutive O-dominoes ((w+4) + x + (x+4) = w + (x+2) + (x+6)). The merged run is automatically even once (h) is set (CL Thm 4 step 3). Passes the exact check for **every n in [438, 8000]**; below 438 it fails only where the selected design fails. | TESTED (construction change: replaces nothing until formalised) | `build.py --free6`, `data/sweep_free6_*.txt`, `NARRATIVE.md` III A1 |
| N4 | **P2 (leftover = top of the odd gap).** Before the leftover is removed the only odd free runs are the top runs of the tracks, and their tops are exactly what the mod-8 rule removes (1 odd run in classes 0, 1, 3, 4, 5, 7; none in 6; two in class 2 = the 1-triple). Same as CL's laws L2/L3 (`cl/PARITY.md`), re-derived independently; recommended as the statement of ParitySpec and of the exposition. | TESTED [438, 2000], both variants | `scripts/leftover_rule.py`, `data/leftover_rule_*.txt` |
| N5 | Cold start: from the bare puzzle one reaches columns (with a hint), the forced half-and-half split with its ±1 by n mod 4, the torque picture, tile shapes by height mod 4, the neutral/adjustable AP quad, greedy + coins, and a hand solution for n = 32; one gets stuck exactly at (S2) a uniform layout with even leftovers and (S1) the ±1 — the two places where the program needed its last ideas. | HAND + TESTED | `COLD.md` |
| N6 | The most natural triple layout (one sliding family) is exactly critical: it fails by a rounding error whose sign follows the binary digits of n (cold: 1667 needed vs 1666 at n = 10000 under 3 + 3; agrees with U §1.5). A good dramatic beat, and the honest reason for "fold + slide". | TESTED (`cold6_tile_census.py`) | `COLD.md` Q8, `NARRATIVE.md` Stage 8 |
| N7 | Small-case facts for the film: n = 3 has exactly one solution; n = 4, 5 two each; n = 6: 77 (6 of column type); n = 7: 214 (none of column type); both solutions for n = 5 use 9 as a base. | TESTED (exhaustive) | `scripts/cold3_enumerate_small.py` |

## 2. Obstructions / negative findings
* No uniform fix for n ≡ 2 vs 6 (mod 8) inside the column frame (parity of the number of odd
  exponents; `NARRATIVE.md` A5) — HAND argument, consistent with F's A2.
* Fives cannot be made "free" the way sixes can: a single domino is not zero-sum, so one corner
  of the triple must move (A4).
* The layout itself cannot be made inevitable by exposition (it is one member of U's family;
  U's Theorem N says a macroscopic interval structure is intrinsic). It must be shown.
* A naive CP-SAT model of the column scheme (4n² booleans) is useless beyond n ≈ 8.

## 3. The narrative I believe in
Spine: **free tiles against rigid tiles.** Eight ideas: columns · half-and-half · torque/tile ·
free quad (domino, coin) · rigid triple (fold + slide) · even gaps by sliding one boundary ·
three gadgets for the count · scale and purse. Running example: n = 39.
Scores (my estimates, mission scorecard): selected form 67; with P1 + P2 73 (Tier B+ / A−).

Verdict (details in `CONCEPTS.md` §2):
* (B) essential ideas without extensive casework: **yes**, with two limits (the layout is shown,
  not derived; a dozen inequalities are trusted).
* (C) suitable for a rigorous and satisfying animation: **not yet, close.** Smallest change:
  adopt P1 and state the leftover by P2; and, by the owner's rule, wait for Lean.
* (A), (D): not established; candidate + frame LEAN. Smallest statement in the way: the blocks
  of the layout table partition the two tracks for n ≥ n₀ (CoverSpec + PositionSpec + Lemma C3).

Which beats rest on what: scenes 1–7 and 11 of the storyboard on LEAN theorems
(`solution_of_columns`, `card_bases_mod4`, `solution_of_tiling`, `wsum_shift`, `packing`,
`apOrders_D`, `pairUp_spec`, `closure_runs`, `greedy`, `bank`, `balance_blocks`); scenes 8
(fold + slide layout), 9 (parities of this layout), 10 (where the square lies; class split) and
12 (positions, threshold) on CANDIDATE arguments.

## 4. For the other agents
* LA / LN: `scripts/build.py` is a second executable specification of the layout (≈ 300 lines,
  no dependency on G's or CL's code); `--free6` gives the P1 variant. If P1 is adopted, the
  tracks have 9 + 3 blocks instead of 11 + 4 and ParitySpec loses the (t) lemma.
* CL: P1 contracts the edge (t) of your slide graph; (L1) becomes |R1| + |R23| ≡ ε.
* G (PROOF.md): suggested wording for (h): "of the m rigid tiles, c come from the slide; take
  the c that makes the gap between the slide's two blocks even (odd if it holds the square)".
* H / manuscript: use n = 39 as the worked example; use n = 3, 4, 5, 6 to introduce the four
  classes; drop the names A/C-run, R1–R4, W, ε, ι, θ, h, t from anything a reader sees.

## 5. Open / what I would do next
* Re-derive the positional inequalities for P1 (budget of long dominoes: ≈ N/48 produced,
  N/120 for sixes, N/80 left for N/60 fives, the rest by re-cuts — the same as now).
* Extend the P1 sweep beyond 8000 and have a second agent re-implement it.
* A reduced example in the class n ≡ 2 (mod 8) (first passing n is 130).
