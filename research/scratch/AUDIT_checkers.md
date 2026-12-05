# Audit of the (E1) / (Z) checkers against the construction code (2026-12-05)

Scope: `singleton_count.py` (E1), `z_check.py`, `grid_check.py`, `tail_check.py` against
`class_scheme.py` (PROOF), `clean_balance.assign_proof` / `balance_clean` and
`explicit_construct.construct`. Files read at HEAD 0427a42 (the perturbation-slack commit).
Experiments: instrumented `construct(n)` at n = 60000 and 100000, comparing the code's
quantities with the checker's internals. The scripts are in the session scratchpad and are not
committed.

Severity: **BUG** = a checked inequality does not imply the code succeeds; **GAP** = the step
needs an argument (or a changed bound) that is not there; **NIT** = harmless as it stands, but
the stated reason or bound is inexact.

---

1. **BUG — the orientation rule in `assign_proof` is inverted for types with one basis direction.**
   `clean_balance.py:371-374`.
   - What the code does: `small_on_v = False` puts the *smaller* coefficient on u, so when u is
     the basis direction, the larger coefficient goes to the non-basis direction v. Lines
     373-374 make the same inversion when v is the basis direction. (Unswapped, p goes to dv = v;
     `swap = (p > q) == small_on_v`.)
   - What everything else assumes: the comment on line 372, the docstring,
     `proof_outline.md:115` and `proof_draft.md:183` all say "the basis direction takes the
     larger". `z_check.orient_share` (`z_check.py:146-149`) and `tail_check.orient`
     (`tail_check.py:134-137`) credit every 210 of such types to the basis direction.
   - Measured at n = 100000: every max-210 square of a one-basis type sends its 210 to the
     non-basis side. For example, in type (d5, (2,−1,0,0)), all 802 of 802 squares go to v.
     - Actual s210(d5) = 298453, below the checker's claimed lower bound of 337890.
   - If the checker modelled the code as it is (one-basis types give the 210 to the non-basis
     direction), (Z1) fails for d5 at every n tested:
     - n = 6·10⁴: s210 = 55440 against a need of 120000;
     - n = 10⁶: ratio 0.706;
     - n = 1.2·10⁶: ratio 0.71.

     So the checker cannot simply be adjusted to the code.
   - **Fix: change the code, not the checker.** Swap the two booleans: `small_on_v = True` when
     u ∈ B (the smaller goes to v, so u takes the larger), and `small_on_v = False` when v ∈ B.
   - I tested this fix by monkeypatching, without editing the file.
     - `construct` with exact `verify.check` passes at n = 60000 and 100000.
     - s210(d5) at n = 10⁵ rises to 557722.
   - All end-to-end verifications and class-sweep logs made with the current
     `ASSIGN = 'proof'` used the inverted rule. The (Z) scans certify a different rule from the
     one that ran. After the fix, re-run the proof-variant spot checks and whatever part of the
     class sweep relies on `assign_proof`.

2. **GAP — the loss of 210-pairs per removed rough cell can be up to 1.5, not 1.**
   Locations: `z_check.py:183` (`p210 = rows - (S + 3) - 15`), `grid_check.py:117`,
   `tail_check.py:84`, `proof_outline.md:128`, `proof_draft.md:213`.
   - Setup: a row of ℓ cells is an arithmetic progression with step 210. Remove h pairwise
     non-adjacent cells (isolation guarantees non-adjacency, not position parity), then pair
     the remaining cells consecutively.
   - Count: the good (210) pairs number (ℓ − h − c_end)/2 − X, where X ≤ h is the number of
     holes crossed by a 420-pair (those with an odd count of free cells below them).
   - Hence the loss against ⌊ℓ/2⌋ is ≤ h + ⌈h/2⌉ per row, and ≤ 1.5·H + 24 in total.
     - Example: ℓ = 4, remove the 2nd cell. You get one 420-pair and one T cell, so the loss
       is 2 from a single hole.
   - The checkers charge only H + 15.
   - Measured: 0.94 lost pairs per removed cell at n = 10⁵ (an average case). The worst case
     is not excluded by anything in the code.
   - Effect on the margins: with `p210 = rows - (3*(S+3)+1)//2 - 24 - 15`, z_check
     - fails at n = 58000, 60000, 62000, 64000 (e1 binding; margins 0.92–0.98);
     - passes from about 66000, with 70000 at 1.0005.

     The first-n threshold of the exact scan therefore moves from about 59.4k to about 66–70k.
   - Fix (either):
     - (a) Use the 1.5·H + 24 loss in all three checkers and in the proof text, re-run
       `z_scan`, and extend the class sweep to the new threshold.
     - (b) Change the partner rule to prefer o, o + D that each have an even number of free
       cells below them in their row. Then X = 0 and the loss is ≤ H/2 + 24. This roughly
       halves the (E1) candidate density (15 → ≥ 7 per period), so the E1 inequality must be
       re-checked with 7 in place of 15.

3. **GAP — a forced D = 210 pair at the end of a parity list is not covered by the robust (E1) check.**
   Locations: `class_scheme.py:190`, `singleton_count.py:257-262`.
   - The pairing takes `k = next(..., 0)`. If the last two remaining same-parity singletons
     are exactly 210 apart, the default k = 0 pairs them at D = 210, and the proof variant then
     returns "no isolated partner".
   - `e1_check` detects this on the ideal set (it returns ok = False). However,
     `e1_check_robust` discards `ok` and `Dmax` and returns only the D-bound margin. The
     perturbed set, which is what actually runs, can differ in its top singletons: the swap
     cells, the bypassed elements (A, M) and the ext elements at M….
   - The robust, grid and tail checks never rule this out. On the ideal set it did not occur
     for 9190 distinct A with n ∈ [6·10⁴, 4·10⁵].
   - Fix (code): if the final pair of a parity list would have D = 210, re-pair the last four
     of that parity as (y₁, y₃), (y₂, y₄). Alternatively, add two more elements of I of that
     parity, using the same mechanism as the parity fix. Then state the rule in Lemma D.
     - At the minimum, `e1_check_robust` should also return `ok` from the ideal check, and the
       proof needs an argument for the perturbed set.

4. **BUG (minor; the bound has a large margin) — the last-pair index in `grid_check.nbig_interval` is off by one.**
   Location: `grid_check.py:64`.
   - `top_pair_index(pp, g, i0hi, i1lo)` can return i = i1lo − 1. A pair starting there needs
     ρ_{i1lo} in the class, which fails when i1(A) = i1lo (that index is then the class's top
     singleton). The real last g-pair is then lower, and `A_hi − s·ρ(it) ≤ X` can wrongly
     exclude a big last-pair square.
   - In comparison, `z_check.py` correctly uses `hi = i0 + 2⌊size/2⌋`.
   - Fix: use `top_pair_index(pp, g, i0hi, i1lo - 1)`, or treat a missing pair as
     `last += 1` as already done.
   - (Same caveat in both files: the bypassed elements (A, M) allow b ≤ A + 8, so use
     `A + 8 − s·ρ(it) > X`.)

5. **NIT — the upper endpoint in `t0_gap_bound` is A + 3, but M can now be up to about A + 9.**
   Location: `singleton_count.py:244`.
   - Since 1f9d077 (`class_scheme.py:92`, 8 free places), M ≤ A + 9 or so. The ext elements
     sit at M, M + 1, M + 2 (up to about A + 11), and bypassed singletons lie in (A, M).
   - The last gap is therefore underestimated by about 8, so D is underestimated by ≤ 16.
     This is negligible numerically but is not a bound as written.
   - Fix: use `A_hi + 12`, or derive the endpoint from the M rule. The analytic statement
     "+3" in `tail_check.py` and Lemma D should change to match.

6. **NIT — a false justification in the "corrected" Lemma D, though the bound itself is conservative.**
   Location: `proof_outline.md:79`.
   - "For s ∈ (A/6, A/5] the class is {s, 5s}" is false: 5 is not 7-rough, and 5s is a
     different class. A T0-min s ∈ (A/6, A/5] has K_s = {1}, so it is also a singleton.
     - Checked: 10/10 at A = 114528 and 9/9 at A = 190740 are singletons.
   - Restricting to (A/5, A] only discards points and makes g larger, so the check remains
     valid. Here it also gives the same g (34300 and 53436 both ways).
   - Fix: delete the {s, 5s} sentence, or use (A/6, A].

7. **NIT — the big-square D'Hondt estimate `back` uses the checker's room ratios instead of the true ones.**
   Locations: `z_check.py:188`, `grid_check.py:121`.
   - The 2-type D'Hondt upper bound is back_k ≤ room_k·nbig/Σroom + 1, with the true rooms.
     The checker uses (lo_k − pref_k)/R instead. Since room_k = lo_k − pref_k + δ_k with
     0 ≤ δ_k ≤ about 6, the estimate can be low by ≤ nbig·6/R ≤ 6 slots. That inflates `capd`
     and the share c by about 2 squares.
   - Fix: back_k = ⌈nbig·(lo_k − pref_k + 6)/R⌉ + 1.

8. **NIT — (Zb) blocks and the I size.**
   Locations: `z_check.py:167`, `grid_check.py:102`.
   - The actual Lemma-H interval starts at lo ≤ A + 1 + 8 + 3 + 1, not at A + 1. So #blocks is
     overestimated by ≤ 3.
   - The margin is huge (about 2300 against 638 at n = 10⁵), but subtract 12 from |I|.

9. **NIT — parity spanning is assumed, not checked.**
   Locations: `clean_balance.py:305-321`, `balance_clean` lines 184-211.
   - The parity step needs the gadget types' parity vectors u + v (mod 2) to span F₂⁴. The
     three AB types only span the even-weight subspace. The checker does not check this, and
     the code does not raise if it fails: `balance_clean` would return "parity not fixable".
   - Measured rank 4 at n = 10⁵. The type set only grows with A.
   - Fix: add a one-time assertion of rank 4 from the smallest A used, and cite it in the
     proof.

10. **NIT — two missing sentences in Lemma C's hypotheses.**
    Location: `clean_balance.py:323`.
    - (a) `balance_clean` swaps ≤ 4 (1, 2)-blocks after assignment. These keep the count of
      {1, 2} coefficients, but can move a direction's 1s. The lemma needs "each basis
      direction keeps a 1"; measured counts of 1s are 319–539, so this is trivially true, but
      it should be stated.
    - (b) `take = min(PRE, cap//2 − filled[k], …)` can give PRE − 1 when a parity type is also
      AB and cap//2 = PRE + 1. The checker's `lo//2 ≥ PRE` does not exclude this; use
      `lo//2 ≥ PRE + 2`.

## Checked and found sound

- The residual lemma (R): the induction is correct, and so is the ρ choice (210 vs X) given
  that non-basis coefficients are ≤ X.
- The completeness lemma (C) as stated.
- Exact hitting of complete multisets by the descending signed greedy (|r_j| ≤ 1 + suffix).
- Basis targets: t_b = −coord_b(Σ_{δ∉B} t_δ δ), so |t_b| ≤ Σ|coord_b δ|(|r_δ| + 1), with the
  right parity. The "parity inconsistency" branch cannot fire.
- The D'Hondt window bound: λ-threshold argument, giving ≥ cap′(m − K)/Σcap′ − 1. Removing
  full types does not change the pops, because exactly Σcap′ squares are dealt.
  - The +1 upper quota for the 2-type big-square routing.
  - The evaluation at only nbig ∈ {0, nb} is legitimate, because Σ shares is linear-fractional
    in nbig.
- The max-210 squares form one contiguous window of the dealt sequence. W ≥ #rough
  210-squares with lo-gap < 210.
- Lemma N (next g-pair span):
  - b ≤ the next g-pair of a's own class in the merged list of difference d. This holds even
    across different (s, g) with equal s·g, and when the top pair is dissolved.
  - The NXT tables preserve index parity (48 is even), and the per-period counts × (#periods
    + 1) are upper bounds.
- The E1 candidate density ≥ 15 per 210 for even D, and the kill count ≤ 12 per earlier pair
  plus 6 per perturbed rough cell.
- |S| ≤ 3Ψ + 3 on the ideal set (leftover differences are distinct 7-smooth d < A).
- Lemma D apart from items 3 and 5:
  - at most one T0-min deleted by the swap;
  - bypassed elements cannot enter a T0-min class, since that would need 11s ≤ A + 8;
  - D ≤ 2g with g the two-step gap.
- Core tiles lie in 4 distinct types, so the per-type cap slack of −3 suffices.
- The checkers' A equals `construct`'s A (A = 190740 at n = 10⁵ in both).
- The nbig bound has large room: bound 3334 against an actual 431, with routed room 11390, at
  n = 10⁵.
- Grid interval endpoints (n_lo, n_hi, I_lo, X_lo/X_hi, the S and W directions) and the
  structure of the tail error terms: no direction errors found apart from the items above.
