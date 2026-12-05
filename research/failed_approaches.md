# Failed approaches

Classification: DISPROVEN (mathematically impossible), INCOMPLETE (proof attempt not finished),
RESOURCE (computational limits), ABANDONED (unproductive).

## Fully self-balanced class gadgets — DISPROVEN by counting (paper argument, not in Lean)

Idea: make every class (coprime-to-6 part m) balance its own 2- and 3-exponents, so gadgets are
independent. Fails: classes with N/8 < m <= N/3 cannot host bases (their members m·{1,2,3,4,6}
give no relation with distinct exponents: the v3 equation forces c_3m = −c_6m), which forces
≈ 0.542 N exponents > N/2. See RESEARCH_LOG.md, 2026-12-05 "Step 3 groundwork".

## Plain CP-SAT pairing models beyond n ≈ 40 — RESOURCE

Both `scripts/search.py` and `scripts/search_h1.py` use n^2 pairing booleans; n = 32 took ~60 s
(direct) and n = 40 ~32 s (H1), growing fast. Use structured models or heuristics for large n.

## Greedy Schur-triple partition of the T3 exponent set — ABANDONED (weak heuristic)

Largest-first greedy fails for 287 of n = 3..300. Not evidence that a partition does not exist.

## T3 with one Schur triple (a + b = c) per base triple — DISPROVEN for large n

Counting: each Schur triple holds at most two exponents above N/2, but T3 leaves ≈ 0.75 n such
exponents for ≈ n/3 triples. CP-SAT confirms infeasibility of the exponent exact cover for
n = 100, 150, 200, 300 (`research/scratch/t3_schur_cpsat.py`). Works for n <= 60 only.

## Fixed exceptional gadget + exact exponent cover (2026-12-05)

Replacing the CP-SAT repair by a fixed translation-invariant gadget (bases ≤ 25, exponents a run
of r consecutive integers) forces the exponent side to be cut EXACTLY into additive cubes plus
the run. Greedy cubes below N − W followed by an exact CP-SAT cover of the top window failed for
n = 2002..2007 (infeasible even after enforcing the mod-4 invariants of additive cubes). Not
proven impossible: the greedy prefix may be the culprit. See RESEARCH_LOG 2026-12-05
"Translation-invariant exceptional gadgets".

## Packings of R_X with losses in a fixed small set (2026-12-05)

`research/scratch/fixed_loss.py 400 1,2,3,4,6,8`: for most X ≤ 147 there is NO parallelogram
packing of the 7-smooth numbers ≤ X whose uncovered cells all lie in {1,2,3,4,6,8} (INFEASIBLE or
UNKNOWN for 49 of the 57 distinct R_X tested; feasible only for X = 1..4, 14, 20, 28, 45). Newly added large smooth numbers cannot be packed until partners exist,
so losses sit near the top of R_X. The greedy infinite tiling (RESEARCH_LOG, "uniform base
side") takes this into account: lost cells lie in (A/ratio, A].
