# LOG — Agent N (narrative), branch `exp/beauty-n`

## 2026-12-20, entry 1 — cold start (Phase 1)

Read only: `MISSION_ADJUSTMENT_3.md`, `RULES.md`, `PowerProducts.lean` (the statement). Did NOT open
any construction file. Worked from the bare puzzle:

* exhaustive enumeration n = 3..7 (`scripts/cold3_enumerate_small.py`): 1, 2, 2, 77, 214 solutions;
  column-type (zero signed exponent sum in every column of odd part m > 1): 1, 2, 0, 6, 0.
* forced-exponent count (`scripts/cold1_forced_count.py`): #{x ≤ 2n : odd part > n/2} − n =
  0, 0, +1, −1 for n ≡ 3, 0, 1, 2 (mod 4), n ≤ 40.
* tile census (`scripts/cold6_tile_census.py`): triples → n/6, 5-tiles → n/30, quads → n/12; the
  naive triple layout (A | B → C) needs T ≤ n/6: exactly critical (fails at n = 10000 by one).
* n = 32 solved by hand design + a tiny search for the two special columns, verified exactly
  (`scripts/cold5_n32_by_hand.py`).
* dead end: a naive CP-SAT model of the column scheme (4n² booleans) does not decide n ≥ 9 in 20 s;
  abandoned, hand design is faster.

Result: `COLD.md`. Stuck points S1 (±1 count / square), S2 (uniform layout with even leftovers),
S3 (constants in the balance estimate), S4 (5-tiles need small elements).

## 2026-12-20, entry 2 — Phase 2: reading, re-implementation, proposals

* Read SYNTHESIS_1, CLOSURE.md (primary layout §4.1), TILING3 §1–3, 6, 7, UNIFY.md, ROUND2.md,
  H's STORYBOARD, LN's SUMMARY; later MISSION_ADJUSTMENT_4 (Lean-first), LEAN_MAP, COMPARISON,
  SQUARE.md, CL's PARITY.md.
* `scripts/build.py`: my own implementation from the text (fold, slide, sixes, square, 1-triple,
  leftover, closure with hole pair / window quad / re-cut, packing by height mod 4, parity
  switch + greedy + bank), exact verification. First run: every n in [438, 700] ok. Sweeps:
  [438, 4000] and [4001, 8000]: 0 failures. Failures for n < 438: 109 values in [3, 437]
  (everything below 39; from 123 on only n ≡ 1 mod 4, square in a used block).
* Found: the rules work unchanged at n = 39 (smallest), so the worked example can be the real
  mechanism. Feature table for small n in LOG of the run (n = 83: every generic ingredient).
* Proposal P1 (free sixes): implemented as `--free6`. First version took the O-blocks from the
  bottom of the merged run: 25 spurious failures up to 1500 ("O-block not available": the lower
  part of the run is short) — dead end of that *choice*, not of the idea; taking them from the
  top of the run: [438, 3000] and [3001, 8000] 0 failures. No "odd run" failure ever occurred,
  confirming that slide (t) is not needed once the six block is gone.
* P2 (leftover = top of the odd gap): `leftover_rule.py`, [438, 2000], both variants, 0
  mismatches. Afterwards found the same laws (L2, L3, "the sink takes the odd tops") in CL's
  PARITY.md; credited there.
* Orchestrator's note (Lean-first): all deliverables labelled PRELIMINARY; LEAN names attached
  to stages/scenes; proposals ranked by formal saving.
* Wrote FIVE_SENTENCES, ONE_PAGE, NARRATIVE, EXAMPLE, STORYBOARD, CONCEPTS, SUMMARY.
* Not done: positional inequalities for P1 on paper; example for n ≡ 2 (mod 8).

## 2026-12-20, entry 3 — Round 2: discovery paths of the two verified proofs

* Read the verified versions (`exp/slide-lean` @ 1d9d65b, `exp/free6-lean` @ 2307610): layouts,
  specs, READMEs. `lean/Dump.lean` evaluates both Lean layouts (run read-only against a built
  worktree); `scripts/from_lean.py` completes a dump to a solution and checks it exactly.
* `scripts/make_paths.py`: one source for `PATH_THREE_SLIDE.md` and `PATH_FREE_SIXES.md` (23 moves;
  a field that is a string is shared word for word). Every quoted number is asserted before
  writing.
* Lean evaluation 3..4095 (`data/lean_rules_work_3_4095.txt`): the rules fail for 107 (three-slide)
  / 104 (free sixes) values, all ≤ 437; every spec holds on 438..4095.
* `scripts/path_rules.py`: the rules as the path text states them, compared with Lean dumps:
  80 values of n, 0 differences.
* Dead end avoided: my first completion used another tie rule in the scale (first tile on the
  plus side) and another coin table, so its sides differed from EX's. Replaced by an exact mirror
  of EX's `greedySigns` / `bankTwo` / `bankCoins`.

## 2026-12-20, entry 4 — Round 2: EX's verified example, comparison, packet, tally method

* EX's data arrived (`exp/example-lean` @ 8814d8d). `scripts/ex_data.py` reads the literals of the
  eight example files into `data/ex_verified.json` and compares: my Lean evaluation + completion
  reproduces all eight files exactly (15 comparisons each, `data/ex_vs_dump.txt`). The path files
  now use EX's numbers, mark every mechanism inactive at n = 39 and name the close-up
  (78, 80, 81, 130; free sixes 54, 81), with a table at the end. One MISSING link closed (the
  sides are now Lean functions and theorems of EX): 7 remain in each path.
* `REVIEW_PACKET.md` + `scripts/review_split.py`: the cold-review procedure (not yet run).
* `M4_COMPARISON.md`: diff, tally, recommendation (free sixes, by a modest margin), remaining
  arbitrary steps.
* Strategic adjustment 6: `TALLY_METHOD.md` + `scripts/tally.py`: counting rules, ten rules against
  gaming, indicator audit (9 conditionals ↔ 9 exceptions) and obligation audit (12 hidden items),
  the 42 items by mechanism, ranking. Gadgets + loose exponent 12.5 of 42; rigid tiles 8.17 (all
  choices); balance 6.5; leftover management 6.33; room + small n 5; frame 3.5.
* Experiment (TESTED): the window quad can be replaced by a hole pair at the loose exponent
  (z = N − 3, pair {N − 5, N − 1}) for n ≡ 9, 12, 15 (mod 16): all 162 such n in 438..1300, both
  versions (`scripts/hole_for_window.py`). Not possible by this route for n ≡ 0, 3, 5, 6 (mod 16):
  no single odd exponent leaves the tracks there, and all odd squares have the same offset parity.
  So it splits the exception instead of removing it — recorded as a structural constraint:
  with o ≡ 2 (mod 4) free odd exponents the cut needs an odd number of odd pairs of difference 4.
* Not done: no cold review was run; the proposals of M4_COMPARISON §5 (parity principle for the
  loose exponent as a Lean statement; threshold 438) are not attempted.

## 2026-12-20 — Agent N2 (continues N): coins path, adjustment-6 tally, M4 review

* `PATH_COINS.md`: the discovery path of the verified coins proof (`exp/fc-lean` @ 9facc66), from
  the Lean definitions: 21 moves, CHOICE 17, CONSTANT 3, EXCEPTION 5, HIDDEN 11 (total 36 against
  42), 6 missing links; both audits. Flags: the Lean balance is the baseline's greedy with the crumbs
  as a one-sided offset, not "notes and change"; n = 11 and n = 39 fail the frame's hypotheses for
  the Lean layout (hand evaluation, not run); no kernel-checked example from `Coins.params` yet.
* `ADJ6_TALLY.md`: coins 36 (K's own 28 — difference explained), C ≈ 38, A ≈ 40, C2 ≈ 35,
  B ≈ 43/44, SS 40, B1 40, Q4 ≈ 23 + a 32-row table (strictly ≥ 54); DS's verdict in ten lines.
* `M4_REVIEW_COINS.md`: adopt coins (conditions: `check_coins.sh --full`, an example from the Lean
  definitions); stop broad exploration; the balance is the item to fix (verify notes and change, or
  tell the greedy).
