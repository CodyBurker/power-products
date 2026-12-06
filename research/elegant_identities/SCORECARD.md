# E3 scorecard (universal identities / tiling)

Updated 2026-12-06 (wrap-up).

## Classification (done)

Files: `classification.md`, `Identities.lean`.
* Criterion. LEAN: `gp_universal_iff` (iff), `twoGen_design_balanced`. A gadget is universal ⇔
  Σ f = 0 per class and Σ f·a = 0.
* Sign theorem. PAPER; TESTED for k ≤ 8. A side pattern carries a universal identity iff the
  relative interiors of the convex hulls of the two sides meet. On a GP this means ≥ 2 side
  changes, which gives 2^k − 2k patterns. The four 4-term chambers are LEAN.
* Decomposition. PAPER: every universal identity is a positive rational combination of
  compatible triple (circuit / Radon) identities. At the integer level one needs Graver elements.
* AP gadgets. PAPER, TESTED: they are self-dual and need k ≡ 0 mod 4; k = 4 is unique, k = 8
  has 110 classes.
* LEAN: `twin_octet`, and `solution_of_blocks` (via `solution_of_items`).

## Best candidate tiling argument: the twin quad design (S = {2,3})

Details are in `tiling.md` §2–3; scripts are `twin_full.py` and `twin_absorb.py`.
* Bases: the twin pairs (6m−1, 6m+1) with m ≤ m* ≈ 0.035N. In each, the 4⌊Ψ(c_m)/4⌋ smallest
  common 3-smooth indices.
* Exponents: s·K_s, where K_s is a top segment of the integers ⊥ 6, cut into octets.
* Gadgets: twin octets and double twins, all universal.
* Exceptional block: class 1, the leftovers and the mixed units. It is balanced by E5's
  per-axis absorber, using as coins the swaps of exponents inside octets.

| item | value |
|---|---|
| essential ideas | (1) b = (6m±1)·2^i3^j; (2) quads only, defects cancelled by twins; (3) capacity 0.5556 > 1/2; (4) 2-axis absorber made of octet swaps + class 1 |
| exceptional cases | class 1, residues of K_s, count window (C ≡ n mod 8) |
| constants | m* (from the count), 4, 8, 12 |
| proof status | regular part PAPER; capacity TESTED; absorber TESTED (search-free for N = 1000–1148 except the count failures, and at single N up to 10^5); full proof CONJ |
| pages (estimate) | regular part 3–4; capacity 2; absorber 2–3 with E5's Lean lemmas |

**Next step.**
1. Fix the count failures, e.g. with single-class quad units, absorbing more class-1 cells into
   columns, or cross-column leftover quads.
2. Sweep `twin_absorb.py` over a large range.
3. Write the capacity lemma and the coin-capacity estimate (coins about Ψ·N vs defect about
   N log N) as a proof.
4. Lean: certificates through `twoGen_design_balanced` plus E5's `absorber_dirs`.

## Obstructions (PAPER / TESTED)

* T1: the binary scheme has no single-class universal tiling, because of the L = 3 columns.
* T2: single-scale groups need |P| = |M|; AP gadgets need k ≡ 0 mod 4.
* T3: quad capacity is 0.267 for S = {2}. Parallelogram quads on 3-smooth tiles reach 0.401 < 1/2;
  arbitrary quads with S = {2,3} reach 0.556.

## Dead ends

* Defect-free square gadgets on 3-smooth tiles: capacity 0.401 < 1/2.
* Quad-only designs with S = {2}: capacity 0.267.
* Class-1 bases with arbitrary large exponents and 2-D greedy signs give |t| ≈ 2–6N, which is
  more than the axis-1 coins (about N). The fix is the one E5 proposed: pure powers as
  single-axis flippable terms, and the largest exponents on base 1 and on pure powers.
