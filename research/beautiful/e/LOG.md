# Agent E — alternative representations: log (newest last)

Branch `exp/beauty-e`, directory `research/beautiful/e/`. Labels as in RULES.md.

## 2026-12-19 ~23:00 UTC — start

Read RULES, MISSION §1–5, §10, STATE, results.md (N1–N3, R1–R8), ideas.md, failed_approaches,
literature.md, RESEARCH_LOG 2026-12-05 (T3, cube gadgets, covering conjecture).
Lesson from history: fully local gadget covers (cubes, parallelograms, GP4/AP4) were tried with
3-smooth / 7-smooth rows and need slack that only appears for large N; the binary design is
*exactly critical* (base density exactly 1/2). My plan: (1) look at real small solutions
outside any scheme; (2) find the *exact* (not scheme-dependent) forced structure; (3) look for a
framework that uses the slack the true problem has.

## 2026-12-19 ~23:10 — exhaustive enumeration n ≤ 7 (`enum_small.py`, `analyze_small.py`)

CP-SAT with enumerate_all_solutions, side symmetry broken, canonicalised afterwards
(base-1 pairs have no side). Distinct solutions with unordered sides:
n = 3: 1, 4: 2, 5: 2, 6: 77, 7: 214. **Hoffman's counts (2, 4, 4, 154, 428) are exactly twice
these** — Hoffman counts ordered sides (lhs/rhs distinguishable), and a pair 1^b is not counted
on two sides. TESTED n ≤ 7 (resolves the open convention note in research/literature.md).
Structure (TESTED, n = 6, 7):
- the numbers that are never bases are exactly {x ≤ N : x has a prime factor p > N/3}
  (n = 6: 5, 7, 10, 11; n = 7: 5, 7, 10, 11, 13, 14);
- solutions of binary type (all bases ≠ 1 with odd part ≤ N/4) are rare: n = 6: 6 of 77,
  n = 7: 0 of 214. Real solutions use 3 heavily (9 is a base in every n = 7 solution).
