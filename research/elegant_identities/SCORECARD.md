# E3 scorecard (universal identities / tiling)

Updated 2026-12-06.

## Classification (done)

`classification.md`, `Identities.lean`.
* Criterion (LEAN `gp_universal_iff`, `twoGen_design_balanced`): universal ⇔ Σ f = 0 per class
  and Σ f·a = 0.
* Sign theorem (PAPER, TESTED k ≤ 8): a side pattern carries a universal identity iff the
  relative interiors of the convex hulls of the two sides meet; on a GP iff ≥ 2 side changes;
  2^k − 2k patterns. 4-term GP: four chambers (one missing in R6), LEAN.
* Decomposition (PAPER): every universal identity is a positive rational combination of
  compatible triple (circuit / Radon) identities; integer level = Graver elements.
* AP gadgets (PAPER, TESTED): self-dual, k ≡ 0 mod 4; k = 4 unique, k = 8: 110 classes.

## Best candidate tiling argument: twin quad design (S = {2,3}) — `tiling.md` §2

Bases: twin pairs (6m−1, 6m+1), m ≤ m* ≈ 0.035N, the 4⌊Ψ(c_m)/4⌋ smallest common 3-smooth
indices. Exponents: s·K_s, K_s a top segment of the integers ⊥ 6, cut into octets.
Gadgets: twin octet (universal, LEAN) and double twin (universal, PAPER).

| item | value |
|---|---|
| essential ideas | (1) b = (6m±1)·2^i3^j; (2) quads only, defect cancelled by twins; (3) capacity 0.5556 > 1/2; (4) absorber for O(log² N) cells |
| exceptional cases | class 1, residues |K_s| mod 8, count fix: O(Ψ(N)) cells (≈ 270 at N = 10⁵) |
| constants | m* (from the count), 4, 8, 12 |
| proof status | regular part PAPER; capacity TESTED (needs an effective counting lemma); absorber CONJ |
| pages (estimate) | regular part 3–4; capacity lemma 2; absorber unknown |

Missing ingredient: a 2-D absorber (class 1 as free bases + exponent swaps inside octets).

## Obstructions (PAPER / TESTED)

* T1: binary scheme has no single-class universal tiling (L = 3 columns); two-class pairing fixes
  (D) locally.
* T2: single-scale groups need |P| = |M|; AP gadgets need k ≡ 0 mod 4.
* T3: quad capacity S = {2}: 0.267; parallelogram (square) quads on 3-smooth tiles: 0.401 < 1/2;
  arbitrary quads S = {2,3}: 0.556.

## Dead ends
* Defect-free square gadgets on 3-smooth tiles (capacity 0.401 < 1/2).
* Quad-only designs with S = {2} (capacity 0.267).
