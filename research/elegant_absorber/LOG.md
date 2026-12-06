# E5 log: one-dimensional absorber (branch `exp/elegant-absorber`)

Labels: CONJ, TESTED (range), PAPER, LEAN (file, theorem, axioms).

## 2026-12-06 start

Read RULES.md (common brief), research/elegant/* (binary design), master's M3 files
(Design.lean, WindowsTargets.lean, Ladder.lean, LemmaZM3.lean, M3Specs.lean, m3_proof.md).
Plan: (1) describe M3's absorber exactly; (2) state and prove a 1-D absorber lemma (signed sums
of a complete sequence, greedy for large terms); (3) plug it into 2-adic items and the binary
design; (4) assess.

## 2026-12-06 — 1-D absorber in Lean

LEAN (`research/elegant_absorber/Absorber1D.lean`, standard axioms only: `#print axioms` gives
[propext, Classical.choice, Quot.sound] for all four):
* `complete_reach`: a complete list (each entry ≤ 1 + sum of the older ones) reaches, as a
  signed sum, every t with |t| ≤ Σ and t ≡ Σ (mod 2).
* `absorber`: complete coins C plus terms D with every d ≤ ΣC + 1 reach every t with
  |t| ≤ ΣC + ΣD of the right parity; `absorber_zero` (target 0: only the total parity).
* `solution_of_items2`: flippable 2-adic items (prodPow lhs · 2^dl = prodPow rhs · 2^dr) that
  use 1..2n exactly once and whose defect sizes |dl − dr| split as complete coins + terms
  ≤ ΣC + 1 with even total ⇒ `Nonempty (Solution n)`.
* `binary_absorber`: the same for column groups of the binary design (bases k·2^i, (Z) in each
  group): (D) needs no search, only a coin bank and a parity condition.
* `complete_coins_124`: [4,…,4,2,1] is complete (coin bank: one coin 1, one coin 2, k coins 4).

## 2026-12-06 — coins, parity, E1 test, multi-direction version, E3 fit

* LEAN (Absorber1D.lean, axioms [propext, Classical.choice, Quot.sound] for each):
  `even_sizes_iff` (parity of Σ|defects| = parity of Σ dl + Σ dr, independent of flips; for a
  (Z)-design: Σ v₂(a)·b even, i.e. ∏ a^b is a perfect square); `binary_absorber_124` (coins 1, 2
  and k coins 4, other sizes ≤ 4k + 4, even total ⇒ Solution n); `sq13_coin1` ((1,3)-square
  {x,x+1,x+3,x+4} on 4 consecutive positions has defect size 1), `sq14_coin2`, `sq14_coin7`
  ((1,4)-square {x,x+1,x+4,x+5}: sizes 2 or 7 — a coin 2 that is also a parity switch);
  `absorber_dirs` (several directions in any abelian group: if each item moves along one fixed
  direction, the problem splits into independent 1-D problems).
* CORRECTION (my own earlier claim in sq_defect.py, never relied on in Lean): a 4-block's defect
  is NOT independent of x; only "parallelogram" placements (+ on positions {0,3}, − on {1,2} or
  reverse) are. TESTED (sq_defect.py, p < q < 120): x-independent sizes are exactly
  {2p+q, p+2q, |q−2p|, 2q−p}; min |q − 2p|.
* PAPER (obstruction N4): a zero-sum group of 2m values all in [x, x+δ] on 2m consecutive
  positions with m odd has |defect| ≥ x − O(m²δ): Σ(+positions) − Σ(−positions) = 2Σ₊ − m(2m−1)
  is odd. So 6-groups of comparable values have defect ≈ x ≥ N/4.
* TESTED (family_defects.py, N = 2000, 20000, 300 random instances): E1's double 5-gadgets reach
  defect 0; 4-blocks of nearby dominoes ≤ 32; 6-groups {x,x+4,w+4|x+2,x+6,w}: ≈ x when w ≈ x
  (e.g. 9984 at x = 10001), but ≤ 6 when w ≈ x/2, 2x/3, 3x/2 or 2x.
* TESTED (analyze_e1.py on E1 designs, n = 1000, 2000; smallest |defect| per column over
  placements): L=5: 32/32 and 61/62 reach 0; L=7: 8/8, 14/15; L≥8 mostly 0; L=4: 43/62, 100/125
  reach 0 (max 400 / 806: repair window); **L=6: 0/15, 0/32 reach 0, max 1260 / 2609 (N4)**;
  a few window L=3 columns are non-local (|b−a| up to 1968). Column 1 entries i·e up to ≈ 11N.
  Hence for E1's explicit families the absorber precondition (every other group ≤ 4K₃+4 ≈ N/4)
  holds except for 6-groups (fix: w ≈ 3x/2 or 2x) and the repair window; column 1 must be
  arranged like a long column (base 1 = free cell), not left as single entries.

## 2026-12-06 — write-up

PAPER: `absorber.md` covers M3's absorber anatomy (§1), the lemma with proofs (§2–3), the binary
plug-in with coins, parity and the family bounds (§4), why 1-D forces the binary design plus the
cost/benefit table against M3 (§5), and several directions applied to E3 (§6). SCORECARD.md is
updated. I sent a report to main about the fit with E3's twin quad design.
DEAD END (PAPER): a 1-D absorber inside 7-smooth M3-type designs (X keeps 3/5/7 defects).
