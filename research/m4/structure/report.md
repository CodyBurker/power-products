# M4 (structure): constructions far below the M3 floor — report

_Branch `m4/structure`, 2026-12-06. Labels: CHECKED (computed, script named), PAPER (argued
here, not in Lean), CONJ. Python is untrusted; every solution counted below was accepted by
`scripts/verify.py` (exact prime-exponent comparison)._

## 1. Headline

* **Design W0 ("natural absorber", `construct_w.py`) solves every n in [610, END] (CHECKED,
  `data/w0_100_10000.log`; END in STATUS.md).** It keeps M3's Lean `layout` (bases, core, E),
  M3's gap squares and exact twins on non-AB pairs, and **deletes the whole designed region**
  (ladder, 50 filler blocks, 108-cell patch). Every AB gadget takes one remaining square; the
  e1/e2/d5/d7 coefficient multisets are the natural ones. Parity of the gap groups is fixed by
  re-pairing 2–3 consecutive pairs (`construct_nt.pair_E`) instead of windows. M3's prototype
  floor was 5970. Below 610 the failures are (a) the Python `layout` finds no parity-swap
  gadget (n in 480–485, 594–609: `StopIteration`), (b) e1 not complete at a small value (too few
  blocks), (c) once (n = 200) the d7 sum is too small. n ≤ 1000 is certified anyway.
* **M3's floors are artefacts, in two different senses.**
  - The *experimental* floor (5970) is the room for the designed region, sized for the worst
    case NEED = hi − ⌈A/6⌉. The actual absorber multisets are complete with a large margin: at
    n = 1000 the e1 sum is 2426, the largest e1 coefficient 490, targets |t_b| ≤ 31 (CHECKED).
  - The *provable* floor (8462) is the twin-supply condition (T) with the worst-case twinless
    bound. The true twinless count is ≈ 1.07·√A (47 at A = 1925, 109 at 9600, 133 at 17106;
    `twinless_stats.py`); the proven bound is ≈ 8–9·√A (Σ K_g(s) = 347, 841, 1140 there).
  - With the **true** twinless count, (T) reads 0.0737·A ≳ 1.07·√A + O(50), i.e. A ≳ 1200,
    **n ≳ 600, which is W0's experimental floor**. Within "M3 tiling + exact twins on non-AB
    pairs + AB absorber", n ≈ 600 is the structural floor; everything between 600 and 8462 is
    proof technique.

## 2. Resources and how they scale (M3 layout; CHECKED, `measure.py` and W0 logs)

| n | A | hi − A | G | #AB | non-AB pairs | X | twin pairs | twinless | twins − nonAB pairs |
|---|---|---|---|---|---|---|---|---|---|
| 610 | 1180 | 40 | 151 | 84 | 19 | 29 | 49 | 24 | 30 |
| 1000 | 1925 | 75 | 249 | 138 | 39 | 33 | 84 | 48 | 45 |
| 2000 | 3882 | 118 | 499 | 280 | 90 | 39 | 200 | 60 | 110 |
| 3000 | 5814 | 186 | 749 | 426 | 143 | 37 | 311 | 90 | 168 |
| 5000 | 9600 | 400 | 1249 | 714 | 253 | 29 | 556 | 108 | 303 |
| 8000 | 15288 | 712 | 1999 | 1142 | 414 | 29 | 915 | 140 | 501 |

Scaling (A ≈ 1.92 n):
* AB supply ≈ Φ(A/6) + Φ(A/10) + Φ(A/18) ≈ 0.0737·A. Non-AB pairs ≈ 0.026·A.
* Twinless squares: true ≈ 1.07√A; proven (M3 Lemma 9) ≈ Σ_g K_g(0.83A) ≈ 8.7√A.
* Top interval hi − A: irregular, ≈ 0.03–0.047·A (75 at n = 1000, 118 at 2000); the only
  provably contiguous exponent region; M3 needs ≈ 584 + 100 cells of it.
* Absorber sums: S_e1 ≫ A (natural), S_e2 ≈ 0.07A, S_d5 ≈ 0.027A, S_d7 ≈ 0.013A. Targets come
  only from X (≤ 47 gadgets).
* X target, worst case (M3 table, signs + only): (310, 221, 105, 93). **(Tg) 93 ≤ Φ(A/18) − 2
  needs A ≳ 7400 (n ≳ 3900): it binds for any provable threshold below 3900.** Fix (PAPER,
  elementary): X gadgets take either sign, chosen greedily with e_i⟨S_{i−1}, w_i⟩ ≤ 0 in the
  (e2, d5, d7) coordinates; then |S|² ≤ Σ|w_i|², so |t_e2|, |t_d5|, |t_d7| ≤ 44 (`x_greedy.py 3d`;
  26 for (d5, d7) alone) and (Tg) needs only A ≳ 3640 (n ≳ 1900). Lean: one list induction.

## 3. Candidate designs, ranked

### A. W0 — M3 bases + natural absorber (experimental floor 610)
Evidence: all n in [610, END] verified; no solver, only a ≤ 3-pair local re-pairing. A proof
needs, beyond the M3 library: (1) (T) with a twinless bound good enough at the target A (§4);
(2) completeness of the natural e1 multiset, or a ladder that needs no contiguous room (B);
e2/d5/d7 completeness is M3's Lemma 11 (≥ 11 ones per direction, from top-interval blocks:
hi − A ≥ 132); (3) a parity-fix lemma for the gap groups (or M3's windows: ≤ 108 top cells);
(4) (Tg) via the greedy X-sign lemma.

### B. "Floating ladder" (PAPER/CONJ; makes (R) small)
An M3 rung square (x, 1, Q) is two gap-1 pairs at distance Q, and completeness only needs
Q_i ≤ 1 + Σ_{j<i} Q_j. So the lower pair of each rung can be a natural gap-1 pair of E below A and
the upper pair any pair of the top interval: 2 top cells per rung square instead of 4 plus filler.
Needed lemma: for every L ≤ 0.85A there is a gap-1 pair of the consecutive pairing in
[Atop − L, Atop − L/2] (gap-1 squares above A/2 have q ≤ 25–40 at every n tested). Room then:
2·nsq (≈ 90) + patch 108 + X/flip blocks 200 ≈ 400 cells, hi − A ≳ 500: **n ≳ 5800 with the M3
tiling** — not below 5000 alone; patch and X blocks dominate. X blocks taken from natural blocks
below A (runs of 4 consecutive E elements) would cut the room to ≈ 200 cells (n ≈ 3500) but need
a counting lemma for runs in E (not attempted).

### C. q-twins on half-AB pairs (PAPER; adds supply to (T))
16% of gadgets are half-AB (u or v ∈ ±{d5, d7}; tiles {12,15,16,20}, {40,50,56,70},
{49,63,84,108}, {98,112,126,144}, {100,120,125,150}, …; 195 of 1249 at n = 5000). Two squares with
equal q and gaps g₁ ≠ g₂ on such a pair (q on the non-basis slot) leave (g₁ − g₂)·b, |g₁ − g₂| ≤ 9,
b ∈ {d5, d7}: an extra absorber coefficient ≤ 9, appendable by Lemma 11. (T) splits into
(T1) #AB + #half ≥ B_tw + nsq + 3 and (T2) #AB ≥ B_q + nsq + 3 (B_q: twinless by q, gaps merged,
≈ 3.2–4.5√s instead of 10√s). At A = 9600, (T1) is 896 vs 926: short by ≈ 30. Close to M3's lever
D2 (quantified by the `m4/research` agent); not pursued.

### D. Cube construction with a lemma instead of CP-SAT (question 4)
A cube is a same-type gadget pair carrying exact twin squares, so the cube construction is the
special case "all gadgets paired, all squares twinned" of the M3/W0 framework, and its CP-SAT
repair (16–20 leftover exponents vs 16–20 small 3-smooth reserve bases) is exactly the AB
absorber: reserve as AB1 gadgets s·{1,2,3,6} (s 3-smooth), leftover as whole squares, then
`Complete.exists_signs` + `parity_fix` + `absorb` (PROVEN) replace CP-SAT. **W0 is that
construction with the M3 layout as base side, solver-free from n = 610.** The open part is not the
repair but the two counting statements (twin supply, absorber completeness). The cube base side
(per-column optimal packings) is denser (capacity → 0.569 N vs 0.524 N), giving a 2–3× longer top
interval, but its gadget types are unbounded in number, which makes X and twinless counting
harder; not pursued.

## 4. What binds a provable threshold

| target | (T) | room (R) | (Tg) | verdict |
|---|---|---|---|---|
| ≤ 5000 (A ≈ 9600) | supply 701 vs ≈ 926 (B_tw 886 + nsq 37 + 3): short ≈ 225; needs bound × 0.75, or C + exact K_g (short ≈ 30) | designed region ≈ 680 vs room ≈ 300: fails; B + natural X blocks would fit | holds (93 ≤ 120) | two new lemmas needed |
| ≤ 1000 (A ≈ 1925) | supply 136 vs B_tw ≈ 395: needs ≈ the true count 47 | 75 cells: nothing fits (patch alone 108) | greedy bound 44 vs S_d7 ≈ 26: fails | out of reach of worst-case counting |

Worst-case twinless counting uses only "distinct q, disjoint hulls, q residues", allowing
≈ √(2s) twinless squares per gap. A regional refinement (dense region above A/2 has small q)
gives no gain at A ~ 10⁴ (K(A/3) + 47 per gap ≈ K(0.83A)). Twinlessness is a parity phenomenon
(odd multiplicity of a shape); it must be removed by construction, not by counting.

## 5. Rejected approaches
* NT, near twins on AB pairs (`construct_nt.py`): AB pairs then carry almost only zero
  coefficients, so e2/d5/d7 get no supply; and (T) is unchanged.
* All-AB tiling (`ab_tiling.py`, to 2·10⁵): greedy density Σ 4/m = 2.108 vs 2.292 (hybrid), ≥ 2.19
  needed for A ≤ N. Inherent: smooth numbers coprime to 14 admit only the ratio-6 tile.
* Near twins on non-AB pairs: residuals δq·u in all four directions; worst case ~ s·|u|.
* Regional twinless bound: §4.

## 6. Recommendation
1. n ≈ 600 is the structural floor of the M3 family; do not expect bookkeeping to push the
   provable M3 threshold far below ~5000: the gap is the worst-case twinless bound (≈ 8× truth).
2. For ≤ 5000: greedy X-sign lemma (cheap), C/D2 supply, exact K_g, floating ladder + a
   natural-blocks lemma. Expected provable threshold ≈ 5000 ± 500.
3. For ≤ 1000 or no per-n certificates: an exponent partition with **twins by construction**
   (periodic chunking of the rough class and the few classes below A/2 into (g, 210) squares and
   their translates by 420; blocks above A/2), so twinless = O(#classes), not O(√A). Not
   prototyped. Meanwhile W0 is a solver-free generator of per-n solutions from n = 610.
