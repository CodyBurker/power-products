# Proof outline for all n (status 2026-12-05, night)

This is the map from the current state to a complete proof of the conjecture. Each item is marked
PROVEN (Lean), PROVEN (paper), COMPUTATIONALLY VERIFIED, or OPEN. Details of the architecture:
`research/square_architecture.md`.

**Summary.** For large n every step of the construction below is an explicit rule. Each lemma
it needs is now a concrete inequality between counts, checked as follows:
* **exactly for every n** in [5·10⁴, 1.2·10⁶]: `e1_scan_robust.py`, `z_check.py`, `capacity_check.py`;
* **on intervals covering every A** in [1.5·10⁶, 10¹²], i.e. every n from about 7.9·10⁵ to
  5·10¹¹: `grid_check.py`;
* **analytically** for every A ≥ 10¹² (`tail_check.py`). All relative error terms are
  explicit and decreasing in A, and the inequalities hold at A₀ = 10¹², with
  (Z) ratios 1.60–1.82 and the E1 margin 0.031A.

Below the thresholds (n ≲ 6.5·10⁴) the class sweep verifies every n by direct computation.
What remains OPEN is listed at the end.

## The construction (proof variant)

`research/scratch/explicit_construct.py` with `PAIRING = 'class'`, `ASSIGN = 'proof'`,
`class_scheme.PROOF = True`:

1. **Bases** (hybrid tiling: T0 tiles {s, 2s, 3s, 6s}, s = 4^a 9^b 5^c 7^d > 1000, plus 49 fixed
   tiles below 1000; every tile has min/max ≥ 1/6). Gadget = (tile τ, 7-rough k), cells s·k for
   s ∈ τ. Take the G = (n − core)/4 gadgets with the smallest max cell; A = the largest of these.
   One parity swap if #odd(E) would be odd.
2. **Core**: fixed balanced set per n mod 4 (`data/tilings/cores.json`).
3. **Exponents** E = everything else: partitioned into additive squares by the **class scheme**
   (`research/scratch/class_scheme.py`).
4. **Assignment + balance**: `clean_balance.assign_proof` + `clean_balance.balance_clean`.
5. Gadget identity (PROVEN, `PowerProducts/Square.lean`) turns a zero total defect into a solution.

Verified end to end, exact prime-exponent check, at n = 30000, 40000, 60000, 70001, 70002, 10⁵,
3·10⁵ (and the older `clean` variant on many more).

## Ranges of n

| range | status | evidence |
|---|---|---|
| 3 ≤ n ≤ 1000 | **PROVEN (Lean)** | `solution_of_le_1000` |
| 1000 < n < 6000 | COMPUTATIONALLY VERIFIED (every n) | greedy pipeline, `data/explicit/sweep_greedy.log` |
| 6000 ≤ n ≤ ~6.5·10⁴ | COMPUTATIONALLY VERIFIED as the class sweep proceeds (every n) | `data/explicit/class_all_{0,1,2}.log` |
| ~6.5·10⁴ ≤ n ≤ 1.2·10⁶ | lemmas checked exactly for every n (scans running) | `data/explicit/{e1_scan_robust,z_scan}.log`, (B) exact |
| ~7.9·10⁵ ≤ n ≤ ~4.8·10¹¹ | lemmas checked on A-intervals A ∈ [1.5·10⁶, 10¹²]: 4477 intervals, 0 failures (rerun with the final constants, 2026-12-05) | `data/explicit/grid_check.log` |
| A ≥ 10¹² | lemmas analytic: explicit bounds, monotone relative errors, checked at A₀ | `tail_check.py`, `data/explicit/tail_check.log` |

(Computational checks are exact: a permutation of 1..2n with equal prime exponent vectors, by
unique factorisation. They are not Lean-verified. The lemma scans are exact integer
computations of the stated inequalities.)

## The lemmas

Write N = 2n, I = (A, N] minus core tops, M = A + 1. Structural facts used throughout:
(i) every element of E below M lies in (A/6, A]; (ii) E below M is the disjoint union of the
classes s·K_s, K_s = {k 7-rough : A/max τ(s) < k ≤ A/s}, up to ≤ 8 cells changed by the parity
swap and the core (these perturb ≤ 16 classes); (iii) the pairing pattern of 7-rough numbers
is periodic with period 210 (48 residues), so all class counts come from period tables
(`singleton_count.py`).

**(B) Capacity.** DONE: exact for every n ≤ 10⁶ via a sieve. The analytic part (from 2·10⁶ on)
is sup |Φ(x) − 8x/35| = 53/35 (exact; earlier text said 1.514, which is slightly too small:
audit `origin/audit/capacity:REPORT.md`). The analytic route alone (margin 0.00145N vs
(53/35)·#tiles) takes over at n = 83769 by that audit; below that the exact sieve covers every
n, so (B) is unaffected. Note A ≤ 0.965N is not global: it fails at 59 values of n in
[1992, 3164] (those n are covered by the Lean / greedy sweeps, not by the class-scheme lemmas). Min |I|/N = 0.0427
on [6000, 10⁵] and 0.046 beyond. Independent check claimed by step 6 (`help/verify-capacity`).

**(E) Exponent partition (class scheme, proof variant).**
1. Classes s ≥ 2: consecutive pairing; an odd class gives its top element as a singleton. All
   pairs are grouped globally by difference, consecutively by position. One leftover pair per
   difference (the top one) is dissolved into 2 singletons. |S| ≤ 3Ψ(A, 7) + 3. Always works.
2. **(E1) Partners.** Singletons are paired by parity: evens, then odds, consecutive, never at
   distance 210, with ≤ 3 elements of I added for the parity counts. Each pair (e, e + D) gets an
   isolated rough partner pair (o, o + D), o ∈ [A/6, M − D). Existence: #candidates
   ≥ 15⌊(M − α − D)/210⌋, and pair i kills ≤ 12i of them. Distance bound, **corrected
   2026-12-05 night**:
   * a T0-min s ∈ (A/5, A] is a size-1 class {s}, hence a singleton (those in (A/6, A/5] are
     singletons too, since K_s = {1}, but the bound does not use them: fewer points only make
     the gaps larger);
   * the parity swap can delete at most one such singleton (the new gadget may contain s as a
     cell; the removed gadget never adds to such a class);
   * with g = the largest same-parity gap among {A/6} ∪ {T0-mins in (A/5, A]} ∪ {A + 12} after
     deleting any one point, D ≤ 2g ≈ 0.26–0.36 A (`singleton_count.t0_gap_bound`).

   The old analytic statement (T0-mins in (A/6, A], D ≤ 0.21A) was wrong in the (A/6, A/5]
   part. With the corrected D the inequality
   15⌊(A − A/6 − D)/210⌋ > 12·((|S| + 198 + 3)/2 + 1) + 24 is checked (D is even, as the
   count 15 per period requires; confirmed by the independent audit `origin/audit/e1`):
   * exactly for every n from the threshold on (`e1_scan_robust.py`; |S| exact for the ideal
     set, + 198 slack for the swap and core; threshold ≈ 7.7·10⁴ being re-measured);
   * on intervals with |S| ≤ 3Ψ(A_hi) + 201 (`grid_check.py`).

   Asymptotically: D ≤ 0.36A, so the left side ≥ 0.033A ≫ 18Ψ(A) = O(log⁴ A).
3. Rough rows: isolation means only differences 210 and 420 occur. T = the top cells of odd rows
   (≤ 48, all within 420 of M: a removed top cell keeps its lower neighbour, which is then not
   isolated) plus ≤ 2 leftover pairs. PROVEN (paper).
4. **(H) Top interval.**
   * If |T| ≥ 8, T is paired at half offset: differences ≥ 2·4 = 8 ≥ 7.
   * If |T| < 8, each T cell y is absorbed alone by a square {y, a, b, a + b − y} with three holes
     in I. This path is never needed in practice but is now implemented and tested.
   * Partner pairs are placed in I with holes ≥ 7 apart. Each hole blocks ≤ 26 starts, there
     are ≤ 70 holes, and |I| ≥ 26·70 + 430 ✓.
   * **Lemma H** (PROVEN, Lean: `PowerProducts/Holes.lean`) then cuts I minus the holes into squares.
     Its hypotheses |I \ H| ≡ 0 mod 4 and #odd even follow from the global invariants, because
     every square has an even number of odd elements.

**(Z) Balance.** Rules (`clean_balance.assign_proof`, all explicit):
* squares are sorted by (max(p, q), p + q);
* parity blocks: 2 each for ≤ 4 types spanning F2⁴;
* PRE = 210 blocks each to the all-basis (AB) types T0 = (e1, e2), (d5, e1), (d7, e1);
* squares with max > X = N/50 go to T0 and (d5, e1) only;
* everything else is dealt by D'Hondt on the remaining capacities;
* orientation: (d7, e1) gives d7 the larger coefficient; T0 gives e2 the larger in 2 of every 3
  squares of each max value; (d5, e1) and non-basis types alternate per (type, max); a single
  basis direction takes the larger.

Lemmas:
* *Completeness.* Let s210(b) be the sum of b's coefficients ≤ 210. If b has a 1, ≥ PRE
  coefficients in {1, 2}, and s210(b) ≥ (its largest coefficient) − 1, then b is complete. All
  coefficients are < N; d7 only gets coefficients ≤ X. So we need s210(b) ≥ N for e1, e2, d5,
  and s210(d7) ≥ X.
* *Residual lemma* (PROVEN, paper: induction |r_j| ≤ D + Σ_{l>j} c_l). The descending signed
  greedy ends with |r| ≤ max(1, max_i (c_i − Σ_{l>i} c_l)). A non-basis direction δ only gets
  coefficients ≤ X, so |r_δ| ≤ max(210, X − s210(δ)).
* *Targets.* Then the basis targets are |t_b| ≤ Σ_δ |coord_b δ|·(ρ_δ + 1) + 8 ≤ s210(b) ≤ S_b.
* *Counting.*
  * W := #squares with max = 210 ≥ #rough squares (210, Δ ≤ 210)
    ≥ (Σ_rows ⌊ℓ_r/2⌋ − 1.5(|S| + 18) − 24)/2 − A/211 − 1. Removing h pairwise
    non-adjacent cells from a row costs ≤ h + ⌈h/2⌉ pairs of difference 210 (a 420-pair can
    cross each hole). The earlier charge of 1 per cell was not a bound: AUDIT_checkers.md item 2.
  * D'Hondt (lower quota on any window of m squares): ≥ cap′_τ(m − K)/Σcap′ − 1.
  * nbig ≤ Σ over (class s, gap g) of #g-pairs with s·g > X or s·(distance to the next g-pair
    in the period pattern) > X. Both pairs of a square are consecutive in the merged list of
    difference d = sg, so the span is ≤ the distance to the next g-pair of the lower pair's own
    class. Plus last pairs, perturbed classes, partner, T and straddle squares
    (`z_check.nbig_bound`).
  * Measured bound/G: 0.18 at n = 10⁵, 0.05 at 10⁶ (the true value is ~0.02); the room is 0.46 G.

All of this is checked:
* exactly for every n ≥ 70030 so far (`z_check.py`, fixed checkers 2026-12-05; last failure
  70029);
* on intervals (`grid_check.py`).

Asymptotically: shares and W are ∝ A with fixed constants, while nbig/G → 0 because
Σ_{s > Y} 1/s → 0 over 7-smooth s.

## What is still OPEN

1. Let the running scans finish, then record the exact thresholds. The class sweep must reach
   the largest threshold (E1 threshold with the final slack: 77170; the class sweep must reach n = 77169).
2. The analytic tail is DONE as a script (`tail_check.py`; its docstring states the method).
   It uses:
   * Ψ(x, 7) ≤ (ln x + ln 210)⁴/(24 ln2 ln3 ln5 ln7);
   * Σ_{s>Y} 1/s ≤ ∫_Y^∞ Ψ(t)/t² dt, in closed form;
   * type shares from w_τ(10¹²) ≤ w_τ(A) ≤ c∞ = Σ_all 1/max τ;
   * same-parity T0-min ratios ≤ 1.1023 (two-step ≤ 1.2003), checked on a base range and
     closed under ×9 and ×4, hence D ≤ 0.401A.
   It should be turned into a written paragraph per inequality.
3. Independent review: DONE twice (`research/scratch/AUDIT_checkers.md`, `AUDIT_tables.md`,
   plus `origin/audit/{e1,capacity,literature}`). Everything they found is fixed, including the
   perturbation accounting, now Lemma P in `proof_draft.md`.
4. Lean formalisation. Done: the gadget identity and defect calculus (`Square.lean`); Lemmas C
   and R (`Complete.lean`); Lemma H (`Holes.lean`). Remaining: Lemma Z* (unimodular basis
   targets; a ring identity plus `Complete.exists_signed_sum`), and the counting lemmas, which
   would need verified period tables and a verified version of the scans.
