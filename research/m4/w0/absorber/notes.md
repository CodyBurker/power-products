# W0 helper H3: absorber completeness / floating ladder (branch `w0/absorber`)

_Started 2026-12-06. Labels: PROVEN (Lean, file named; here: scratch, compiles, not in the library),
PAPER, CHECKED (script named), CONJ, OPEN._
Deliverable form fixed by the lead (`research/m4/structure/w0_proof.md` I3, `ReshapeSpec` in
`lean/W1Interfaces.lean`): ladder squares `Lad` with p = 1 (`q.2.1 = q.1 + 1`), |Lad| ≥ 33,
`∃ C ~ 1 :: Lad.map sqQ, Complete C`, Σ Q ≥ 310 and ≥ every q of Rest − 1, |Lad| ≤ LB A.

## 0. What W0 needs (task item 1)

Per direction b ∈ {e1, e2, d5, d7}, with C_b the coefficient multiset and t_b the target
(`basisCoord(−R_X)`): `Complete C_b`, |t_b| ≤ ΣC_b, t_b ≡ ΣC_b (mod 2) (`Complete.exists_signs`,
`basis_absorbs`). In W0: C_e1 = max side q of every AB square (min side for ≤ K1 swapped
blocks); C_b (b ≠ e1) = min side p of the squares of family b. ZSpec (`lemmaZ_m3`, PROVEN)
packages this: e1 from the ladder (rung-0 block's 1 + Lad, then every Rest q ≤ ΣQ + 1 appended by
`complete_append_of_le`), e2/d5/d7 from ≥ 11 rung ones per family (|Lad| ≥ 33, p = 1), sums and
targets via the (221, 105, 93) table, parity by the flip blocks.

## 1. The natural multiset is NOT provably complete from the layout facts (PAPER)

The facts available (Lemmas 1–3, gap pairing: gaps ≤ 10, distinct-q/disjoint-hull per gap,
leftover lowest) allow an E that is a union of blocks covering every rough number plus two gap-10
pairs at distance ≈ 0.8A with nothing of gap 10 in between. Then the AB e1 multiset is
{2, …, 2 (≈ 0.147A of mass), q ≈ 0.8A}: incomplete for every A. So natural completeness needs
either the explicit E (class runs) *and* control of the pairing phase, or a ladder. Real data are
far from this (max Rest q ≤ ~2200 at n ≤ 8462, e.g. 650 at n = 3830; W0 e1 sums ≫ max), but
no worst-case statement was found; low priority per the lead. → floating ladder.

## 2. Floating ladder FL: one stage (PROVEN, `lean/FloatLadder.lean`, `FL.fl_stage`)

Data: a predicate Pr of *lower* gap-1 pair starts y, dense below c:
  (D) ∀ X, Xlo ≤ X ≤ c → ∃ y, Pr y ∧ y ≤ X ∧ X < y + δ;
*upper* pair starts U = u_1 > u_2 > … > u_R in [c + 2, ucur]; a complete list acc (the
coefficients so far, sum S ≥ δ).
Rule: T = min(S + 2 − δ, Tcap); X = min(u − T, y_prev − 2) (y_prev := c + 2 at the start);
y = a lower start in (X − δ, X]; rung (y, y+1, u, u+1), Q = u − y.
Hypotheses: 1 ≤ δ, 2 ≤ Tcap, ucur + δ ≤ S + y_prev (initially: u_1 ≤ c + h with h + δ ≤ S + 2),
**room**: Xlo + R(δ + 1) + Tcap ≤ c + δ + 3 (i.e. Xlo + (R−1)(δ+1) + Tcap ≤ c + 2).
Conclusion: ys (|ys| = R, Pr, ≤ c, decreasing by ≥ 2, so all 2R pairs are disjoint),
`Complete (rungQ U ys ++ acc)` (each Q ≤ 1 + sum of the list after it), and the sum is
≥ flg δ Tcap R S, where flg iterates S ↦ S + min(S + 2 − δ, Tcap) (Q ≥ T always).
Proof idea: if X = u − T then Q < T + δ ≤ S + 2; if X = y_prev − 2 then
Q < u − y_prev + 2 + δ ≤ S + 2 by the invariant ucur + δ ≤ S + y_prev, which is preserved because
S grows by exactly u − y. The window stays ≥ Xlo because y drops by ≤ δ + 1 per rung beyond
c + 2 − Tcap (the room hypothesis).

## 3. FL2: two stages for W1 (PAPER; parameters CHECKED `fl_worst.py`)

Setting (W1 `ReshapeSpec`): gap pairing of L = E ∩ [1, B], B = hi − 108, B − A ≥ 102 (from
A + 210 ≤ hi). P = starts of the gap-1 pairs inside gap-1 squares of SQ.
* Seed: b natural blocks (Q = 2) + ZSpec's leading 1: complete, S0 = 2b + 1.
* Stage 1 (fine, inside the top run (A, B]): δ = 5; lower starts in [A + h2 + 2, c1], uppers =
  the R1 highest starts of P with u + 1 ≤ B, c1 = min upper − 2, h1 = 2R1 + 4.
* Stage 2 (coarse): δ = 127, c = A, Xlo = ⌊(A+1)/2⌋ + 2δ, lower starts in (A/2, A]; uppers = the
  R2 lowest starts ≥ A + 2 (h2 = 2R2 + 4). Needs S ≥ h2 + δ − 2 after stage 1.
* Then pad Lad to 33 with any p = 1 squares of q ≤ ΣQ + 1 (blocks, natural gap-1 squares).
NEED (worst, from `ReshapeSpec`'s hi ≤ 2A + 26): ΣQ + 1 ≥ hi − ⌈A/6⌉ − 1 ≥ every q.

**Density lemmas (worst case, PAPER; residue table CHECKED `res_runs.py`):**
* (D1, stage 1) every window (X − 5, X] with A + 1 ≤ X − 4 and X + 1 ≤ B contains a start of a
  gap-1 neighbour pair: all integers of (A, B] except Atop are in E (`EFacts`), a 3-run of
  consecutive members of L contains a gap-1 neighbour pair whatever the phase (indices i, i+1,
  i+2: one of (i, i+1), (i+1, i+2) starts at an even index), and a window of 5 integers with at
  most one hole has a 3-run in its first three or last three cells (+ X + 1).
* (D2, stage 2) x ∈ (A/2, A], x ∉ Del, smooth part s(x) ∈ {1, 2, 3, 4} ⇒ x ∈ E (cellMax x =
  (m_s/s)·x with m_s/s ∈ {6, 3, 2, 5/2} ≥ 2, and `mem_flatMap_classRun`). s(x) ∈ {1,2,3,4} is a
  condition on x mod 2520. Table: 128 run residues mod 2520; every window of 72 integers contains
  a 3-run, every window of 127 contains 2 disjoint 3-runs (k = 3: 151). Del ∩ (A/2, A] ⊂
  {3k′ (τA), 5k′, 8k′ (τB)}, pairwise > 127 apart, so each 127-window keeps one 3-run, hence a
  gap-1 neighbour pair. It is not the gap-1 leftover (the leftover is the *lowest* gap-1 pair,
  clause 6 of `gp_aux`) as soon as the window (X − 2δ, X − δ] also has one: Xlo = ⌊(A+1)/2⌋ + 2δ.
  Its gap-1 square is in SQ, so the pair is in P.

**Thresholds (worst case, `fl_scan.py`, all A in [2000, 16122] step 7):**

| δ (stage 2) | NEED from hi ≤ 2A + 26 | NEED from L3 (hi ≤ 1.07346A + 342) | max |Lad| before padding |
|---|---|---|---|
| 127 (Del-robust, mod 2520) | A ≥ 6089 (n ≳ 3170) | A ≥ 4059 | 35 / 23 |
| 72 (needs Del zones excluded) | A ≥ 3282 | A ≥ 2239 | 25 / 20 |
| 50 (mod 264600, s ∈ {1,2,3,4,5,7,9}) | A ≥ 2211 | all ≥ 2000 | 22 / 19 |

Typical plan (δ = 127, A = 7362, n = 3830): b = 9 seed blocks, R1 = 5, R2 = 12: 26 ladder
squares before padding to 33; guaranteed S ≥ 13522 + 1 = weak NEED.

**Real data (CHECKED, `fl_check.py`, log `data/fl_check_3100_8462.log`):** the worst-case plan run
on the actual layouts, with the density hypotheses and the residue certificate asserted on the
data: see §5.

## 4. Lean status

* `FL.fl_stage`, `FL.flg_mono`, `FL.le_flg` — PROVEN (scratch `lean/FloatLadder.lean`).
* OPEN: (a) rung → `Quad` (y, y+1, u, u+1) and the perm/cell bookkeeping inside `ReshapeSpec`;
  (b) D1 from `EFacts` + `NbPair`; (c) D2: residue table (`decide` over 2520) + `sv` bridge
  (`sv_rough_smooth_mul`, `mem_flatMap_classRun`); (d) numeric: flg ≥ NEED on the W1 range.

## 6. LadPick / pool form (lead's exact target, 2026-12-06)

**LadPick as stated (only `GSet`) is false in the worst case.** `GSet` gives below Atop only the
gap facts (no rough number skipped, gaps ≤ 10). E = {rough numbers in [⌈A/6⌉, A]} ∪ (sparse
filler in (A, Atop], gaps ≤ 10) ∪ (Atop, hi] satisfies `GSet`; with hi = A + 412, Atop = A + 100,
B = hi − 312 = A + 100 there is no gap-1 neighbour pair at all in E ∩ [1, B] (rough numbers are
odd), so SQ has no gap-1 square and |Lad| ≥ 33 is impossible. Extra hypotheses are needed; both
hold for the real layout (explicit `expList`, `EFacts`, `SWBlock`):
* (Etop) ∀ x, A < x → x ≤ hi → x ≠ Atop → x ∈ E (in `EFacts`);
* (Erun) every window [z, z + 127) ⊂ (A/2, A] holds x, x+1, x+2 ∈ E (PROVEN table part:
  `FLD.two_runs`, two disjoint 3-runs per 127-window among `good` numbers; OPEN bridge:
  good x ∧ A < 2x ∧ x ≤ A ∧ x ∉ Del ⇒ x ∈ expList, and Del ∩ (A/2, A] has ≤ 1 cell per 127-window).

**Design for the pool lemma (PAPER; worst-case arithmetic CHECKED `fl_worst.py`).**
Seed = an exact *nest* on a hole-free stretch of 2m + 4 pair starts p0, p0 + 2, …, p0 + 4m + 6
(44 cells for m = 9): two blocks (Q = 2, 2) and nested rungs Q = 2, 6, …, 4m − 2: with ZSpec's 1
the list is complete with sum S0 = 5 + 2m² (m = 9: 167). Then ONE FL stage (`FL.fl_stage`) with
c = A, δ = 127, Xlo = ⌊(A+1)/2⌋ + 254, R2 = 12 uppers in [A + 2, A + 2R2 + 5], Tcap from
`fl_worst.stage`, reaching ΣQ ≥ hi − 1 − ⌈A/6⌉ with hi ≤ 2A + 26 for every A ∈ [6091, 16122]
(fails below; 12 rungs suffice on the whole range). Then pad Lad to exactly 33 with consecutive
re-matched leftover pairs (any p = 1 square of E has Q ≤ hi − 1 − ⌈A/6⌉ ≤ ΣQ + 1).
**|Lad| = 33 constant (l = 33)**: 11 seed + 12 float + 10 padding.
Where the stretch comes from:
* 412-route with room 412 + 48 = 460 (B ≥ A + 148): (A + 100, B] ⊂ (Atop, B] is hole-free, its
  gap-1 neighbour pairs have starts at spacing exactly 2 (≥ 23 of them); uppers in (A, A + 30]
  need (Etop). Real data: hi − A ≥ 460 for every n ≥ 5450 (n ≤ 8462 checked).
* With room 432 (B ≥ A + 120): seed nest m = 3 (20 cells, S0 = 23) + fine FL stage in the top run
  (δ = 5, R1 = 5) + coarse stage: CHECKED worst case for A ∈ [10010, 16122]; real hi − A ≥ 432
  for n ≥ 5290.
* 412 exactly / 210-route: the top run cannot hold a seed of the needed size in the worst case
  (scan `seed_top`: fails); the seed (S0 ≥ ~150, or ≥ 23 with a fine stage) must come from
  outside P (e.g. explicit blocks/nest in the lead's explicit region, ≤ 44 cells).

## 7. Pool lemma in Lean (PROVEN, `lean/PoolLadder.lean`, 2026-12-06)

`PL.pool_ladder_gen` (abstract seed), `PL.pool_ladder_nest m` (nest seed `2m+4` starts, sum
`2m²+5`), `PL.pool_ladder_A` (m = 11 seed, uppers in [A+2, A+122]) and `PL.pool_ladder_A9`
(m = 9 seed, uppers in [A+2, A+42]), `PL.exists_m`. For every A ≥ 10010 there is m with
`m + 6 ≤ log₂ A`, `A ≤ 244·2^m` (≤ 84·2^m for A9 when 768m + 4600 ≤ A), and the ladder has
|Lad| = 18 + m + npad (16 + m + npad), ΣQ ≥ 310, hi ≤ ΣQ + 1 + ⌈A/6⌉, 1 :: Q complete, Lad ++ R1
re-cutting exactly the cells of P, R1 hulls ordered.  So l = max(33, 12 + log₂ A): 33 for A < 2^21.
At A = 10010: m = 7, 12 FL rungs + 11 seed squares + 10 padding = 33.
Hypotheses still to derive from the layout: (Erun) density of P-starts in (A/2, A] with δ = 127
for X ≥ ⌊(A+1)/2⌋ + 254; (Etop) a hole-free 22/26-start seed stretch above A and 5 + m upper starts
in [A+2, A+42] (A+122) — see §6 for the room discussion.

## 8. (Erun) PROVEN (`lean/ERun.lean`, 2026-12-06)

`ER.erun_sw`: GSet on `E = expList A N j Del Add`, `A ≤ B`, `SWBlock`, `A ≥ 1280` ⇒ every
`(X − 127, X]`, `⌊(A+1)/2⌋ + 254 ≤ X ≤ A`, holds a pair start of a gap-1 square of SQ.  Route:
good x ∈ (A/2, A] has cellMax ≥ 2x > A, so x ∈ class runs (`good_mem_expList`); Del cells are
≥ swapK ≥ 129 apart, so one of the two disjoint 3-runs per window (`FLD.two_runs`) survives;
a 3-run gives a gap-1 NbPair (`run_nb`, index parity); a gap-1 NbPair is a gap-1 square pair or
the gap-1 leftover (`nb_classify`), and the leftover lies below every gap-1 square (GPInv clause
6) while the window 127 lower also holds a gap-1 NbPair (hence the 2δ = 254 margin).

## 5. Log
* 2026-12-06: natural-multiset adversary (§1); FL stage lemma proven; FL2 worst-case thresholds;
  real-data sweep started.
