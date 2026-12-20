# Agent U ("unifying structure") — LOG

Branch `exp/beauty-u`, directory `research/beautiful/u/`. Labels as in RULES.md. Newest last.

## 2026-12-20, entry 1 — start

Read RULES, MISSION §1–5, MISSION_ADJUSTMENT_2 (my task: §5, half of §6, §7), SYNTHESIS_1,
DISCOVERIES, OBSTRUCTIONS, g/TILING3.md, c/BALANCE.md, b/EXACT.md, e/SUMMARY.md, f/ROUND2.md.

Working hypotheses to test (each: theorem with proof, or exact reason of failure):
1. *One identity.* Every tile of the program is a parallelogram in the plane
   (exponent, level): generating polynomial x^c y^j (1 − x^a y^p)(1 − x^b y^q); the triple is the
   parallelogram with one corner on the axis "exponent 0"; the 2-adic defect D is the polar form
   a·q + b·p of the quadratic form (exponent)·(level). Would unify I1, I2, I3, the quad values
   {0, ±3d, ±4d, ±5d}, the three orders of a triple, mirror = sign change.
2. *Top coordinates.* Every y ≤ N is x/2^i with x ∈ (N/2, N] unique: the board is the interval
   (N/2, N] with a column of height v2(x) + 1 under x (ruler function). Height class mod 4 = the
   lowest non-zero hexadecimal digit of x. Would make the counts N/15, N/30, N/60, N/120 and Φ
   (shift of the window of one infinite ruler) immediate.
3. *Constants.* 2/3 of the base columns have odd height, so S is cut into thirds.
4. *Locality.* Can the tiling be a translation-covariant pattern on the ruler? Suspected
   obstruction: local odd tiles cost two elements of S each.
5. *Generality.* Moment view predicts which dilates d·{1..2n} are solvable; test by CP-SAT.

## 2026-12-20, entry 2 — results

* Hypothesis 1 holds: parallelogram lemma, D = aq + bp (polar form). `verify_u.py` §1–3; LEAN
  `Parallelogram.lean` (seven `ring` identities, axioms: propext). The six is
  −x^y(1−x)(1−x²)(1−x³), i.e. dominoes 4 − 2 − 2; triple = ghost corner.
* Hypothesis 2 holds: top coordinates; c_h = ⌊N/2^(h+1)⌋ + b_(h−1); |E| = n + d₀ − d₁;
  hexadecimal digit; counts with error ≤ ¼log₂N + 2 (TESTED 0.241·log₂N worst).
* Hypothesis 3 holds and more: gap-free runs are folds or slides (Proposition R); G's A-run is
  a self-folded interval (v_i = 2 s_(a−1−i)), the C-run a slide with centres R1; thirds forced
  by "S without gaps" + 2/3; one-parameter family; single slide at the end point (critical).
* Hypothesis 4: obstruction proved (Lemma N, Theorem N): ≥ N/48 long odd tiles.
* Hypothesis 5: `variants.py` (general model) n = 3..16; `predict.py` on G's builder: balanced
  exactly for n ≡ 2 (mod 8), 122/122, others 0/859; `frame_bal.py`: balanced column designs for
  n = 8, 14, 16, 18, 19, 22; n = 10, 11 infeasible; larger n time out (bare model too slow).
* Dead ends / not pursued: (a) a global involution — none (reflections are per family);
  (b) the general CP-SAT model for balanced solutions beyond n = 10 (45 s limit: unknown);
  (c) "fives as bridges" for closure — the freed slot changes run parities in a way that is
  not automatic; left as an untested remark for G/CL; (d) the single-slide design as a
  replacement of G's two runs — zero slack in S (3m − 2|S| ∈ [−14, 13] for N < 20000), so it
  needs a correcting fold of O(log N) triples in about half the cases; analysed on paper only.
* Written: UNIFY.md (statements, failures, proof in best coordinates, verdict 65/100 Tier B),
  SUMMARY.md.

## 2026-12-20, entry 3 — reconciliation with G's v3.1 and CL

* G replaced the layout (v3.1, 64b3bf3: A-run flush at N − 1, residue table mod 8 instead of a
  search). My §1.5 table had been written for v3.0. Checked that the statements survive: the
  A-run is still a fold and the C-run a slide (Proposition R), labels S₁ and S₃; only the
  left ends and the parameters change (fold centre 7N/12 → 2N/3, slide radius N/12 → N/6).
  UNIFY §1.5 now has both columns; new check `verify_u.py` §11 (formulas rebuilt from TILING3
  §4, n in [726, 6000]; a, c compared with G's v3.1 builder on 325 values of n: equal).
  Mistake caught on the way: the first comparison imported the old v3.0 builder (path order)
  and showed 296 mismatches; with the v3.1 file: 0.
* CL (cl/CLOSURE.md): tiling group ℤ/4 ⊕ ℤ/2, fold/translate lemmas, a design rule making every
  free run even. Not verified by me. It is the natural complement of Lemma P / Proposition R
  (same objects: one-step slides), and it is the item that decides the score (closure as a
  theorem ⇒ ≈ 72–75).
* Nothing else changed: verdict 65/100, Tier B; the three layers are natural; the missing
  idea for Tier A is a closure *theorem*, not a new identity.
