# E1 log: uniform zero-sum partition theorem for the binary design

Branch `exp/elegant-proof`, directory `research/elegant/`. Rules: `RULES.md`.
Labels: CONJ, TESTED (range), PAPER, LEAN (file, theorem, axioms).

## 2026-12-06 — start (agent E1)

Read README, results.md (R1–R8, N1–N3), ideas.md, proof_draft.md, Binary.lean.
Plan: (1) re-derive the residual structure; (2) search for a uniform construction with no repair
window; (3) literature (Langford/Skolem-type triple partitions, prescribed-sum partitions);
(4) paper proof, then Lean for the key lemmas.

## 2026-12-06 — uniform construction without search (TESTED)

Key reformulation (PAPER, trivial): only the *multiset of group sizes* matters, not which
column gets which group; column 1 is free in (Z), so it is a **garbage bin** of capacity exactly
L1 = ⌊log₂N⌋+1 (−1 for n ≡ 2 mod 4). Any construction that satisfies every column k ≥ 3 exactly
automatically leaves exactly L1 elements, which go to column 1. Long columns (L ≥ 6) are
decomposed by L mod 4: 0 → quads, 1 → five + quads, 2 → 6-group + quads, 3 → triple + quads.

Families (`uniform.py`), no search at all:
- T1 {3a | a, 2a}, odd a ∈ (N/4, N/3]. *Homogeneous*: a > N/4 ⇔ 2a > N/2 ⇔ 3a > 3N/4, a ≤ N/3 ⇔ 3a ≤ N,
  so T1 has no boundary junk at all; it uses S∩(N/4,N/3], V∩(N/2,2N/3], odd multiples of 3 in (3N/4,N].
- T2 {s_i + s_{i+h} | s_i, s_{i+h}}, S2 = odd (N/3, N/2] = s_0 < s_1 < …, h even: sums are
  *consecutive* elements of V (step 4) starting near 3N/4. Count chosen exactly (#triples needed − |T1|).
- F {y, y+4 | x, x+2, 2(y−x)+2}, y = Y − 6j (y ≡ 1 mod 6, so (y, y+4) tiles the odd non-multiples of 3
  near N, complementing T1), x = X − 4j (consecutive odds near 5N/8), v consecutive V's just below
  the T2 sums. Count exactly the number of fives needed.
- Everything else: dominoes (x, x+2) or (x, x+4); two dominoes of equal difference d make a quad
  {a, b+d | a+d, b}; two D2 + one D4 make a 6-group {a+2, b+2, c | a, b, c+4}.
- Junk (≤ 1 single per run, ≤ 1 unpaired domino per difference, surplus quads) → column 1.
- n ≡ 1 mod 4: extra base y = 3j (as before) with column j = {e+6 | e+2, e+4} and three cells of
  column 3 = {e+18 | e+8, e+10}, exponent of y = e (both carry −e).

TESTED: all column sums (Z) hold, exact permutation, for every n in [70, 1600] and 150 random
n in [1600, 40000]; no search, no repair window. Failures only for small n (10..69: 25 values).
Natural junk ≤ 11 (needs ≤ L1). (D) not yet balanced (next step).

## 2026-12-06 — (D) through the E5 absorber (TESTED)

E5 (`exp/elegant-absorber`, `Absorber1D.lean`, LEAN) proves: if the 2-adic defect sizes of the
flippable items, sorted ascending, form a *complete* sequence (each ≤ 1 + sum of the smaller) and
the total parity is right, whole-item flips reach any target (`absorber`, `binary_absorber`).
Adopted in `absorb.py` (items = whole columns and the single cells of column 1):
- coin 1: (1,3)-square {x, x+1, x+3, x+4}, coin 2: (1,4)-square {x+7, x+8, x+11, x+12}, x ≡ 2 mod 4,
  placed at the bottom of V ∩ (2N/3, N] (E5 `sq13_coin1`, `sq14_coin2`);
- coin 4: quads are made from dominoes i and i+2 of a run ((a,a+2),(a+8,a+10) or V analogue),
  which have a placement of defect 4; fives have a placement of defect 0
  (x, y, v, y+4, x+2 on offsets 0..4);
- parity switch: one T1 column {3a | a, 2a} has placements of defect a and 4a.
Design changes: T2 gap h = m − t2 (sums as high as possible, more room for the five run);
L ≡ 1 (mod 4), L ≥ 9 columns now take triple + 6-group + quads (fewer fives).
TESTED: exact permutation, all column sums, **D = 0**, complete defect sequence, for every
n in [401, 1500] (and most n ≥ 116); failures only for n ≤ 400 (coin window / room at small N).

## 2026-12-06 — wrap-up (session ending)

TESTED: every n in [401, 5098] succeeds (D = 0, complete), log `data/uniform_2013_up.log`
(2013..5098) plus the 401..1500 sweep above. Natural junk ≤ 11 for n in [401, 3000].
PAPER: group identities (T1: 3a = a + 2a; T2: sum; F: 2y+4 = 2x+2+2(y−x)+2; quads; 6-groups);
defects: T1 placement (2a,3a,a) → a, (a,2a,3a) → 4a; T2 (s, s+s', s') → s'−s; F (x,y,v,y+4,x+2) → 0;
quad from dominoes (a,a+d),(a+4d,a+5d) placed (a+d, a, a+5d, a+4d) → 2d.
Obstruction (PAPER): a single local design is impossible: locally every odd column needs two
S-elements, S has N/8 elements, odd columns number N/12 + O(1).
CONJ: natural junk ≤ 11 for all n ≥ 401 (would give n₀ = 401).
Next: inequality proof + junk bound (see SCORECARD.md "Open step").
