# E3 log: universal identities and tiling (branch `exp/elegant-identities`)

Labels: CONJ / TESTED (range) / PAPER / LEAN (file, theorem, axioms). One label per claim.
Rules: `RULES.md`. Current best argument: `SCORECARD.md`.

## 2026-12-06 — start

Read research/elegant/ (R1–R8, N1–N3, Binary.lean) and PowerProducts/Design.lean on master
(`solution_of_items`). Plan: (1) classification of universal gadgets (criterion, structure of
the solution space, sign chambers, AP-exponent gadgets) with Lean; (2) tiling questions with
small-n computation and obstructions.

## 2026-12-06 — classification: first results (PAPER), capacity computations (TESTED)

* PAPER (criterion). Pairs (x·g^{a_i}, e_i), sides ε_i = ±1, f_i = ε_i e_i, g = (g_1..g_m)
  free generators, a_i ∈ Z^m. The identity holds for all x, g iff Σ f_i = 0 and Σ f_i a_i = 0.
  The solution space is ker [1; A]; it depends only on the affine class of the points a_i.
* PAPER (sign theorem). A side assignment (P = lhs points, M = rhs points) carries a universal
  identity with all e_i > 0 iff relint conv P ∩ relint conv M ≠ ∅ (Farkas: λ>0 on P, μ>0 on M,
  Σλ = Σμ, Σλa = Σμa). On a line (one generator): iff the side sequence, read in order of the
  positions, has ≥ 2 changes. Hence for k points on a line exactly 2^k − 2k of the 2^k side
  patterns occur (k = 3: 2, k = 4: 8, k = 5: 22), independently of the positions.
  For k = 4 this adds the alternating chamber (+,−,+,−) (e.g. x·(r²x)³ = (rx)³·(r³x), exponents
  (c, 2c+d, c+2d, d)) to the three patterns listed in R6.
* PAPER (decomposition). Circuits of [1; A] = minimal affinely dependent subsets: on a line the
  3-subsets (triple identities), in the plane collinear triples and 4-point Radon partitions.
  By the conformal decomposition theorem (Rockafellar 1969) every universal identity is a
  positive rational combination of sign-compatible circuit identities. Example: the GP–AP gadget
  (t+2d, −(t+3d), −t, t+d) = ((t+3d)/3)·(2,−3,0,1) + (t/3)·(1,0,−3,2). Integer conformal
  decomposition fails (Graver ≠ circuits): (3,−4,−1,2) is not a nonnegative integer combination.
* TESTED (`para_capacity.py`, Ψ ≤ 22): the 3-smooth set Σ(c) = {2^i 3^j ≤ c} can be covered by
  disjoint multiplicative parallelograms (s1 s4 = s2 s3) in exactly 4⌊(Ψ−1)/4⌋ cells for Ψ ≥ 5,
  0 for Ψ ≤ 4.
* TESTED (`capacity_density.py`, exact integration over 3-smooth thresholds ≤ 10^12): base
  capacity density for S = {2,3} with classes k ⊥ 6:
  - parallelogram tiles only: 0.4009 < 1/2 (OBSTRUCTION for defect-free square gadgets on
    3-smooth tiles: they cannot reach base density 1/2; explains why master needs 7-smooth tiles);
  - arbitrary 4-subsets of a class (quads): 0.55565 > 1/2.

## 2026-12-06 — Lean, classification write-up, twin quad design

* LEAN (`Identities.lean`, checked with `lake env lean`, axioms printed at the end of the file):
  `gp_universal_iff` [propext, Classical.choice, Quot.sound]; `chamber_pmmp`, `chamber_pmpm`,
  `chamber_ppmp`, `triple`, `parallelogram`, `twin_octet` [propext];
  `twoGen_design_balanced` [propext, Classical.choice, Quot.sound];
  `solution_of_blocks` [propext, Quot.sound] (reuses `solution_of_items` from Design.lean).
* TESTED (`classify.py`): sign theorem for k ≤ 8 (20 random position sets each); AP gadgets:
  k = 4 unique up to symmetry, k = 6 none, k = 8 1016 solutions / 110 classes.
* PAPER (`classification.md`): Theorems 1–4 written out.
* PAPER/TESTED (`tiling.md`): obstructions T1–T3; twin quad design. Quad capacity table
  (`capacity_quads.py`, N = 10^5): S={2} 0.267, S={2,3} 0.556, S={2,3,5} 0.630.
  Twin design census (`twin_design.py`): bases exactly n up to deficit < 8 for N ≤ 10^6 with
  m* ≈ 0.0347 N; exceptional cells O(Ψ(N)): N = 10^5: class 1 101, Σ|K_s| mod 8 = 171.
* DEAD END: defect-free square gadgets on 3-smooth tiles (capacity 0.401 < 1/2); quad-only
  designs with S = {2}.
* CONJ: the exceptional O(log² N) cells can always be absorbed by class 1 plus exponent swaps
  inside twin octets (2-D balance).

## 2026-12-06 — end-to-end tests of the twin quad design (WRAP-UP)

* TESTED (`twin_full.py`, CP-SAT only for the exceptional block; `data/twin_full_400_3000.log`,
  partial, N = 400..~1070 even): 281 OK, 55 FAIL. Every OK solution is checked: permutation of
  1..N, class sums, v2/v3 balance, and big-integer products for N ≤ 1200. Every FAIL is
  "no feasible T", the count condition C ≤ Ψ', 2C ≥ L + Ψ' with C ≡ n (mod 8). It is a
  bookkeeping failure, not a balance failure.
* TESTED (`twin_absorb.py`, **no solver**, following E5's direction-split absorber;
  `data/twin_absorb_1000_6000_partial.log`, N = 1000..1148 even): 52 OK, 23 FAIL, all "count".
  Single runs are also OK at N = 2000, 5000, 10^4, 3·10^4 and 10^5. Structure:
  - regular part: twin octets, plus double twins, which pair non-parallelogram units with equal
    quad and equal s and have defect 0;
  - exceptional block: class 1 + leftovers + mixed units (two half-octets). Mixed 3-smooth
    bases get greedy sides. The pure powers 2^i and 3^j are flippable single-axis terms.
  - coins: every axis-aligned exponent swap inside a class of an octet unit (4 per unit). The
    split of non-parallelogram quads is chosen so that both pairs share a coordinate.
  - per axis, a signed greedy over coins and terms, as in E5's `absorber`. Parity and mod-4 are
    fixed by re-pairing two class-1 exponents (≤ 400 trials).
* OPEN: the count failures. C must lie in a window of width (Ψ' − L)/2, but moves in steps of 8.
  Fix ideas: single-class quad units (step 4); more class-1 cells absorbed into columns
  ({1,5,7,11}·s); cross-column quads for leftovers (columns s and s/2 have dominoes with the
  same difference 2s).
* PAPER (sketch): asymptotically the coin capacity is about Ψ(N)·N/c per axis, while the
  exceptional defect is about N log N. So E5's precondition should hold for large N. Not yet
  written as a proof.
