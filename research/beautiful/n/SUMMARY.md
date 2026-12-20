# SUMMARY — Agent N (narrative), branch `exp/beauty-n`

Current as of 2026-12-20 (round 2 and strategic adjustment 6). Labels: LEAN (kernel-checked) /
TESTED (evaluation) / PAPER / PRELIMINARY (my judgement, not yet reviewed).

## Files

**Round 2 — derived from the verified Lean proofs** (`exp/slide-lean` @ 1d9d65b,
`exp/free6-lean` @ 2307610; worked example `exp/example-lean` @ 8814d8d):
`PATH_THREE_SLIDE.md`, `PATH_FREE_SIXES.md` (the two discovery paths, 23 moves, one source) ·
`M4_COMPARISON.md` (diff, tally, recommendation, remaining arbitrary steps) ·
`REVIEW_PACKET.md` (cold-review procedure; not yet run) ·
`TALLY_METHOD.md` (counting rules, audits, the 42 items of Free Sixes by mechanism, ranking) ·
`lean/Dump.lean` (evaluates both Lean layouts) · `scripts/make_paths.py`, `from_lean.py`,
`ex_data.py`, `path_rules.py`, `review_split.py`, `tally.py`, `hole_for_window.py` · `data/`.

**Round 1 — PRELIMINARY discovery aids** (follow CL's text, not the Lean definitions):
`COLD.md`, `FIVE_SENTENCES.md`, `ONE_PAGE.md`, `NARRATIVE.md`, `EXAMPLE.md` (superseded for
n = 39), `STORYBOARD.md`, `CONCEPTS.md`, `scripts/build.py` and the cold-start scripts.

## 1. Results of round 2

| # | statement | label | where |
|---|---|---|---|
| R1 | The tally. Free sixes: 23 moves, 16 choices, 5 constants, 9 exceptions, 12 hidden, 7 missing links. Three-slide: 23, 18, 7, 10, 12, 7. Moves 2–9 and 11 are word for word the same; the proofs differ in Moves 12, 13, 14, 17, 19. | derived from LEAN definitions; tags PRELIMINARY | `data/path_tally.md`, `M4_COMPARISON.md` |
| R2 | The rules as the path text states them reproduce the Lean inventories tile for tile: 80 values of n (39, 54, 64, …, 130, 438–470, 1000–1015, 4096–4111), both versions, 0 differences. | TESTED | `scripts/path_rules.py`, `data/path_rules_vs_lean.txt` |
| R3 | My independent evaluation of the Lean layouts, completed by the mirrored scale and purse, reproduces all eight kernel-checked example files of EX exactly (tiles, placement, order, running totals, coins, both sides). | TESTED against LEAN data | `scripts/ex_data.py`, `data/ex_vs_dump.txt` |
| R4 | Evaluating the Lean definitions for 3 ≤ n ≤ 4095: the rules fail for 107 values (three-slide) and 104 (free sixes), all ≤ 437; from 123 on only n ≡ 1 (mod 4); every spec of the general proof holds for every n in 438..4095. | TESTED | `data/lean_rules_work_3_4095.txt` |
| R5 | Recommendation: free sixes, by a modest margin (2 choices, 2 constants, 1 exception fewer; same hidden work, same small-n situation). None of the three most arbitrary steps is touched by the choice. | PRELIMINARY | `M4_COMPARISON.md` §4 |
| R6 | Where the complexity sits (Free Sixes, 42 items): count gadgets + loose exponent 12.5 (5 of 9 exceptions; the square alone 5.25); rigid tiles 8.17, all choices; balance 6.5; leftover management 6.33 (3 exceptions); room + small n 5, all hidden; frame 3.5. | derived; shares PRELIMINARY | `TALLY_METHOD.md` §6–8 |
| R7 | Indicator audit: the Lean definitions of Free Sixes contain exactly nine global conditions (ε, ι, n ≡ 6, θ/zv, hole offset parity, win, q parity, re-cut, parity of Σ D) — the nine exceptions; and one free bit (h). Obligation audit: 12 hidden items cover the hypotheses of `solution_of_specs6`. | checked by hand against the Lean sources | `TALLY_METHOD.md` §3 |
| R8 | The window quad can be replaced by a hole pair at the loose exponent (z = N − 3, pair {N − 5, N − 1}) for n ≡ 9, 12, 15 (mod 16): all 162 such n in 438..1300, both versions. Not by this route for n ≡ 0, 3, 5, 6 (mod 16). With o ≡ 2 (mod 4) free odd exponents the cut needs an odd number of odd pairs of difference 4: a re-cut makes two, a hole one. So the exception would be split, not removed. | TESTED; structural constraint PAPER | `scripts/hole_for_window.py`, `data/hole_for_window.txt`, `M4_COMPARISON.md` §5.1 |

## 2. MISSING Lean links (7, the same in both paths)

1. Move 3: "a zero-sum column needs three members, hence this rule for bases" — motivation only.
2. Move 9: a triple has exactly one even member; "N/8 available, N/12 needed".
3. Move 9: one family alone cannot work (tested only).
4. Move 15: the principle "the loose exponent is the top of the odd top gap" — Lean has the
   table by n mod 8.
5. Move 17: a mixed quad is unavoidable when the dominoes of track O are odd in number
   (`typeLaw` exists in Lean, unused).
6. Move 19: the true range of the rules (438 on) — Lean states 4096.
7. Move 22: the number of small n where the rules already work — an evaluation.

## 3. The three steps that still feel most arbitrary (Free Sixes)

1. The window quad and its two forms (see R8).
2. The tables by n mod 8 for the gadgets and the loose exponent — removable from the story by
   one principle (an odd track gives up its top; what is given up goes to the number 1), which
   needs a Lean statement in that form; the square stays.
3. "Large enough": nine inequalities, the threshold 4096 and 4093 foreign certificates, where
   the rules themselves work from 438 on and fail for only 104 smaller n.

## 4. Open

* No cold review has been run. The tags that say "a newcomer cannot derive this" are mine.
* The n mod 16 pattern of the window quad is TESTED on two periods plus the examples, not proved
  by me (Lean's `quads_par` has the sixteen classes).
* Round-1 files have not been re-derived from the Lean proof; manuscript, storyboard and
  explainer work is deferred by the owner (adjustment 6).
* Round-1 results N1–N7 (cold start, re-implementation, P1 = free sixes, P2 = leftover rule,
  small-case facts) are unchanged; see `COLD.md`, `NARRATIVE.md`, `LOG.md` entries 1–2.
