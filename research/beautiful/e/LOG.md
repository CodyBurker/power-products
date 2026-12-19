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

## 2026-12-19 ~23:40 — n = 8 enumeration cut; quotient view; frameworks written

- `enum_small.py 8` hit its 850 s limit after 713 solutions (CP-SAT enumeration too slow;
  a dedicated enumerator would be needed for n ≥ 8; not done — low value).
- **Quotient tower (Framework Q, frameworks.md).** Exact: solution ⟺ 2-adic moment D = 0 and the
  binary column imbalances c_k form a multiplicative relation among odd numbers. Design L's two
  exceptions are the smallest relations (3·j = 3j, p² = p·p). Real small solutions
  (`quotient_small.py`): n = 5..7 essentially all use c ∝ (c_3, c_9) = (−2, 1); n = 7 has no
  c = 0 solution at all; n = 8 adds 3·5 = 15 and 5²·9 = 15².
- **Why 2 (Framework R).** One-ratio skeletons: base density (3r − 2)/r³; 1/2 exactly for r = 2,
  7/27 for r = 3 (`ratio_density.py`, exact agreement N = 10⁴, 10⁶).
- **Forced structure (F).** P(x) > N/3 ⇒ exponent in every solution; matches the exhaustive data
  exactly for n = 6, 7 (CONJ for all n ≥ 6). Density of forced exponents → 0: the true problem
  has slack ≈ 1/2; the binary truncation discards it.
- **Walk/area (W), reflections (G), counting (H), literature (C)**: see frameworks.md.
  Literature: Kaplan–Lev–Roditty/Zeng zero-sum partitions (groups, no signs) and Chen–Fu–Wang–Zhou
  (prescribed sums) do not match our hypotheses; Skolem ↔ Schur-triple partitions of [1, 3m]
  (from memory) covers only size-3 groups of an interval.

## 2026-12-20 ~00:05 — design-space map (Framework M)

`level2_capacity.py`: level-2 quads-only capacity 0.5556 (N = 10³..10⁶), groups ≥ 3: 13/18.
Level-1 quads-only 4/15. So "reflection tiles only" needs two global moments; "one moment"
forces criticality and odd tiles. Checked that H1 (class model) was the repo's first idea and the
square architecture its quads version with 7-smooth rows: the level-2 quads design is a variant,
judged not more elegant. Reflection involution x ↦ N+1−x: no symmetric solution for n = 6, 7
(and none among the 713 found for n = 8) — expected (it swaps smooth and rough numbers).

## 2026-12-20 ~00:30 — exact counts by meet-in-the-middle

`count_mitm.py` (bases restricted to {P(x) ≤ N/3}, proven necessary; MITM over signed
bijections): n = 5, 6, 7 → 4, 154, 428 = Hoffman. **n = 8 → 6818, not Hoffman's 11938.**
Cross-check: for 6 base sets the per-set counts agree with CP-SAT enumeration with B fixed
(`crosscheck8.py`). An independent total over all 8-subsets by CP-SAT is running
(`total8_cpsat.py`). Never-bases for n = 8 = {7, 11, 13, 14} = {P(x) > N/3} (F2 holds at n = 8).
SUMMARY.md written (first round).
