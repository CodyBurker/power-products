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
