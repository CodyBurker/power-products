# Agent E — alternative representations: SUMMARY (kept current)

Branch `exp/beauty-e`, directory `research/beautiful/e/`. Details and proofs: `frameworks.md`;
history: `LOG.md`. Labels as in RULES.md.

## Strongest results

1. **Quotient tower (Framework Q), PAPER, exact.** Group bases by odd part (columns of every
   length). A configuration is a solution iff (i) the 2-adic moment D = Σ v₂(a)·w(a) is 0 and
   (ii) the column imbalances c_k = Σ_{odd(a)=k} w(a) form a multiplicative relation among odd
   numbers, Π k^{c_k} = 1. The binary design is the truncation c = 0; Design L's two exceptions
   (3·j = 3j for n ≡ 1 mod 4, p² = p·p) are the smallest nonzero relations. Iterating over the
   primes 2, 3, 5, … gives a tower; the binary design (level 1), the class model H1/T3/W1
   (level 2) and the true problem (no truncation) lie on one axis.
2. **Real solutions are "binary + 3² = 9", TESTED** (exhaustive n ≤ 7, sample n = 8,
   `quotient_small.py`): for n = 5..7 every solution has c ∝ (c₃, c₉) = (−2, 1) or c = 0; n = 7
   has no c = 0 solution; n = 8 adds 3·5 = 15 and 5²·9 = 15².
3. **Why 2 (Framework R), PAPER + TESTED.** For a one-ratio skeleton (columns k·r^i, all
   zero-sum, one global r-adic moment) the possible bases have density (3r − 2)/r³: exactly 1/2
   for r = 2, 7/27 for r = 3. The prime 2 is the only one whose towers can carry the theorem, and
   it does so with zero slack — the source of the binary design's criticality and mod-4 cases.
4. **Design-space map (Framework M), PAPER + TESTED.** Capacities: level 1 zero-sum 1/2
   (critical), level 1 quads-only 4/15, level 2 zero-sum 13/18, level 2 quads-only ≈ 0.5556,
   level 2 self-balanced parallelograms ≤ 0.384 (earlier work). So "only reflection tiles"
   (pairs of chords with a common midpoint, no odd groups) forces two global moments, and "one
   global moment" forces criticality and odd tiles. This is a trade-off, not a theorem about all
   approaches.
5. **Forced structure (Framework F), PAPER.** For p > √N the multiples of p form a column with
   zero signed sum; every x with a prime factor > N/3 is an exponent in every solution; columns
   {p, 2p, 3p} (N/4 < p ≤ N/3) are all-or-none Schur triples. Forced density ~ (5/6)/ln N → 0.
   TESTED (exhaustive n = 5..8): for n = 6, 7, 8 the never-bases are exactly {x : P(x) > N/3}
   (n = 5 also excludes 1). CONJ: for all n ≥ 6.
6. **Walk/area picture (W), PAPER.** Column exponents bottom-to-top as steps of a walk; the
   2-adic contribution of a closed walk is minus its area; reversal and side-flip negate it,
   concatenation adds it (translation invariance). Explainer-ready.
7. **Reflections (G), PAPER.** Quads = two chords with one midpoint (folds); Schur triples =
   chord + dilation of its midpoint; the L = 3 rule is "(m − 2) + (m + 2) = 2m". Reflection-only
   groups have even size: N1 is exactly "odd columns need a dilation".
8. **Counts.** Hoffman's convention identified (labelled sides, base-1 pair once): TESTED n ≤ 7
   (2, 4, 4, 154, 428). For n = 8 our exact count is 6818 (meet-in-the-middle `count_mitm.py`,
   cross-checked base set by base set against CP-SAT), NOT Hoffman's 11938 — see open questions.
   Counting heuristic: log #solutions ≈ n ln n − O(n) (true problem), ≈ ¾ n ln n (binary).
9. **Literature (C).** No published theorem found from which the signed zero-sum partition (Z)
   follows (Kaplan–Lev–Roditty/Zeng: groups, no signs; Chen–Fu–Wang–Zhou: prescribed sums;
   Skolem/O'Keefe from memory: Schur triples of [1, 3m] only).

## Exact obstructions met
- Q as a proof route: nonzero imbalances need equal magnitudes across a relation's columns, so
  "imbalance carriers" must again be groups; no uniform family found that removes N1.
- Fully local / self-balanced tiles: capacity < 1/2 at levels 1–2 (P(x) > N/8 already excludes a
  number from every geometric quadruple: 36% of [1, 1000]).
- Prime-column descent: a solution for M cannot be reused in the column p·[1, M] (its exponents
  must come from the global pool); only affine-invariant gadgets transfer (old cube covers).
- Reflection symmetry x ↦ N + 1 − x: no symmetric solution for n = 6, 7 (sample n = 8).

## Verdict and candidate architecture
None of my frameworks beats the doubling program as a *proof*; their value is explanatory and
unifying. Best candidate I believe in: **binary design narrated through Q + R + W**: "half the
numbers — exactly half, (3·2 − 2)/2³ — sit in towers of height ≥ 3 (R); each tower's exponents
form a closed walk and the areas cancel (W); the few boundary defects are the smallest
multiplicative relations among odd numbers (Q)". Scorecard (my estimate, for the narration
layer on top of Design L/doubling, not a new proof): conceptual simplicity 4/5, motivation 4/5,
uniformity 3/5, visual 5/5, exceptions 3/5, computation-independence (inherits the proof's),
generality 4/5. The level-2 quads design (no odd tiles, no mod-4 cases, 2-D balance) is the one
genuinely non-binary architecture; untested, judged Tier C.

## Open questions / next steps
- n = 8 count: 6818 (ours) vs 11938 (Hoffman). Independent CP-SAT total in progress
  (`total8_cpsat.py`); n = 9 by `count_mitm2.py` (vectorised) vs 173476.
- CONJ F3 (never-bases = {P(x) > N/3}) for n = 9, 10 by `count_mitm2.py`.
- Prototype the level-2 quads design only if the orchestrator wants a non-binary comparison.
