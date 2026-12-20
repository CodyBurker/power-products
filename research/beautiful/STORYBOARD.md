# STORYBOARD — "Coins, crumbs, change" (M5a, agent E, 2026-12-20)

Earlier versions of this file (the orchestrator's sketch after round 1) are in git history.
Derived from the verified proof `power_products_coins_notes` (exp/fc-lean @ 87324ff, LEAN_MAP
§0d) and the verified example and close-ups (exp/example-coins @ a12a6ee, §4b). Narration:
`EXPLAINER_SCRIPT.md` (22 scenes, 27:44 at 150 wpm with pauses); animation: `MANIM_PLAN.md`.

| ID | picture | point |
|---|---|---|
| S01 | tiles 1–6 → 4³ = 2⁶ · 1⁵ | the puzzle; 1 is a free way to discard a number |
| S02 | the n = 11 equation, 22 tiles ticked | a real solution; 66-digit products |
| S03 | primes highlighted, tallies 18 = 18, 22 = 22, 137 = 137 | compare one prime at a time |
| S04 | 1–22 sorted into columns by odd part; 7 flies to 3⁷ | a column balances itself only with ≥ 3 cells; short columns become exponents (a choice) |
| S05 | the two ladders O (+2) and V (+4); d-table | exponents are two ladders; the count is off by at most one |
| S06 | columns turn into levers; meters +4, −4, 0 | the prime 2 is a torque |
| S07 | a tile slides (torque fixed), flips (negated) | three jobs: cut, stack, balance |
| S08 | column 1 becomes a tray; crumb 14 on cell 1 | the free column takes leftovers |
| S09 | n = 14: 16 pops out as a crumb; n = 37: 49¹⁹ = 7³⁸ | give or take one: 2^t crumb, square pair |
| S10 | n = 48 columns with head slots; 1/16 + 1/256 + … = 1/15 | quads plus one head tile; T ≈ 2n/15, F ≈ 2n/60, H ≈ 2n/120 |
| S11 | three strips slide up the ladders stamping x + y = w | one slide makes every triple; all have torque Δ |
| S12 | 49 + 51 + 53 = 67 + 86; 54 − 50 = (65 − 63) + (61 − 59) | fives and sixes by the same slide (shapes chosen) |
| S13 | free runs chopped into coins; crumbs into the tray | coins of four, dominoes, ≤ 10 crumbs |
| S14 | whole n = 48 board coloured by role | everything exactly once |
| S15 | V-ladder bar at n = 4096: 69 of 1024 rungs spare | the tightest large-n margin; proved for n ≥ 4096 |
| S16 | meters A, A−2, A−4, A−6 with + − − + | families cancel by fixed sign patterns; leftover R₀ = 145 |
| S17 | n = 22: two banknotes flip; coins −8 and +6 | notes and change on an even leftover: 34 → 2 → 0 |
| S18 | 145 odd; triple re-ordered to 82 L, 35 R, 47 R; one note; coins −10, +6 | the parity switch, then pay: 145 → 28 → 4 → 0; notes ~ n² beat leftover ~ n |
| S19 | fast replay; the 48-power equation | the whole machine, no search |
| S20 | number line: certificates [3, 4095] + construction [4096, ∞) | every n ≥ 3 |
| S21 | the Lean statement and its axioms | what "verified" means |
| S22 | two panels: inevitable / still a list | honest assessment |

**The single picture that carries the proof** (end of S18 / thumbnail): on the left the columns
as levers with their tiles, a TorqueMeter at 0; on the right the two ladders O and V with the three
strips x, y (on O) and w (on V) frozen mid-slide; at the bottom the tray holding the crumbs, and the
bank of coins beside it. Caption: *odd primes are column sums; the prime 2 is torque; every tile
comes from two ladders; the leftover is paid in notes and change.*

## For the reviewer before sign-off

**UNSUPPORTED (spoken, no Lean declaration behind it)**
1. S04 — "a column needs at least three cells to balance itself" (elementary; PATH Move 3 MISSING).
2. S04 — "this is a choice, not a necessity; sevens could cancel in other ways" (remark only).
3. S09 — "other choices [of square and exponent] are possible" (CHOICE tag; no theorem; softened
   after review from "would also work").
4. S20 — "by computer test, works for every n from 181 to 1200 and on samples far beyond; fails for
   some smaller ones": TESTED (agent's run, not re-run by the orchestrator); reworded after review
   (was "every n from 181 up").
5. S21 — reworded after review: "the proof's statements … are each matched …; a few motivating
   remarks … are just remarks" — consistent with this list.
   Removed by rewording after review: S15 "the one place where n must be large" (now "the tightest
   of the places"; small-n failures are of other kinds, `rule_min`); S13 "never more than ten
   crumbs" (now "for large n", as `length_cr_le` needs `Position`); S21 "word for word" (now
   "stated precisely").

**Weakly supported or weakly motivated (check the wording)**
6. S10 — the geometric-series derivation of 1/15, 1/60, 1/120: narrative; Lean has the two-sided
   bounds `CountSpec` (`Coins/Spec.lean`, `count_obl`), not the series.
7. S12 — shapes and places of fives and sixes: told, not found (cold reviewer's least motivated).
8. S15 — "fits, but not by much" and the 69-of-1024 picture: ILLUSTRATION from the builder at
   n = 4096 (TESTED); the slack ≈ N/127 is a measurement (PATH Move 17 MISSING).
9. S18 — the parity switch: motivated by "even moves only" (LEAN), but why crumbs make R₀ odd and
   that the switch cannot be avoided are not shown (the latter is tested only; not claimed).
10. S17/S18 — the change table (a constant); "notes ~ n², leftover ~ n" is a reading of `Capacity` and
    the remainder bound in `fits`, not a separate lemma.
11. S09 — the square pair is presented as a trick; its window conditions (`Position.sq`) are not
    spoken.

**Provenance and by-construction links**
12. S20 — certificates for 3 ≤ n ≤ 4095 come from an earlier method (record, not theorem).
13. S02–S19 — the displayed tiles equal the rule's by `LR_eq`/`final_eq`; the cell map inside
    `solution_of_columns_choice` and the example's `lookupB` agree by construction, not by a lemma
    (LEAN_MAP §4b).
14. S09, S17 — each close-up is the smallest n with its feature: TESTED; the narration does not
    claim it.
15. S01 — "Erich Friedman, December 2000": from the spec docstring.
16. S14 — "one of the longest parts of the check": line counts from PATH Move 16, not re-counted.
17. S13 — n = 48 free runs are read from the builder log (TESTED), consistent with the LEAN blocks.
