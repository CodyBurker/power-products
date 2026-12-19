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
   (n = 5 also excludes 1); also n = 8, 9, 10. CONJ: for all n ≥ 6.
6. **Walk/area picture (W), PAPER.** Column exponents bottom-to-top as steps of a walk; the
   2-adic contribution of a closed walk is minus its area; reversal and side-flip negate it,
   concatenation adds it (translation invariance). Explainer-ready.
7. **Reflections (G), PAPER.** Quads = two chords with one midpoint (folds); Schur triples =
   chord + dilation of its midpoint; the L = 3 rule is "(m − 2) + (m + 2) = 2m". Reflection-only
   groups have even size: N1 is exactly "odd columns need a dilation".
8. **Exact counts, TESTED n = 3..10.** `count_mitm2.py` (bases restricted by F1, meet in the
   middle; n = 8 also by an independent CP-SAT total) reproduces **exactly** the counts now on
   Friedman's page (Mike Hermsen: 2, 4, 2, 118, 375, 5582, 83995, 1246054) with the convention
   "sides unordered, a pair 1^b may stand on either side". The older numbers 2, 4, 4, 154, 428,
   11938, 173476 quoted in research/literature.md equal 2×(distinct) for n ≤ 7 only; they are no
   longer on the page. Distinct solutions (unordered sides): 1, 2, 2, 77, 214, 3409, 50286,
   820443. Counting heuristic: log #solutions ≈ n ln n − O(n) (true problem), ≈ ¾ n ln n (binary).
9b. **Round 2, layer (T) vs Skolem (frameworks.md K1–K5), PAPER.** Every Schur triple in E has
   one of three types and exactly one element of V; every odd tile spends ≥ 1 element of V
   (#odd tiles ≤ N/8; needed ≈ 0.100 N: 20% slack). Skolem's mod-4 condition is the parity law
   "a tiled set has even sum"; for us Σ E is odd iff n ≡ 1, 2, 4, 7 (mod 8) — the parity law T5,
   independent of the count classes n mod 4 (R1). No Skolem-type theorem is needed: the triples
   are a sparse selection; one AP family has capacity N/16 < 0.082 N, so the types must mix.
   Picture: type-II triples = a rook staircase on the S × V board; type-I = chords of S about c,
   paid by 2c ∈ V.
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
- Update research/literature.md / OPEN_QUESTIONS.md item 5 with the count match (orchestrator).
- CONJ F3 (never-bases = {P(x) > N/3}): checked n = 6..10; n = 11, 12 feasible with count_mitm2
  (minutes).
- Layer (T): an explicit mixed family (type II staircase + type III staircase + interlocking
  chords) with an exact capacity count could be offered to Agent G as a one-identity tiling.
- Prototype the level-2 quads design only if the orchestrator wants a non-binary comparison.
