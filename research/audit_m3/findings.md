# Audit of research/m3_proof.md (independent sub-agent, 2026-12-06)

Status: IN PROGRESS (findings appended as made). Scripts in this directory are the auditor's own
(`indep.py`, `indep_finite.py`, `e2e.py`, `gapscan.py`); they do not import the author's code
except `e2e.py`, which calls the constructor under test and verifies its output independently.

Severity: **FATAL** (proof wrong, no easy fix) / **REPAIR** (a statement or plan item must change
before formalisation) / **MINOR** (wording, stale numbers, no effect on the result).

## Findings

### R1 (REPAIR) Node L0 as specified does not supply what Lemmas 1–3 consume
`layout` (and the scratch `layout_m3`, research/scratch/m3/lean/LayoutLow.lean) is an existential
whose conclusion exposes Del and Add only through membership properties
(`∀ x ∈ Del, 0 < x ∧ A < 10x ∧ x ≤ A+100 ∧ A < cellMax x ∧ ¬coreCell`, `∀ x ∈ Add, cellMax x = A …`).
From these alone Del may be any ≤ 4 numbers of (A/10, A+100] with cellMax > A: several numbers of
(A, hi] could be missing and several rough numbers of (A/6, A] could be missing, so Lemma 2
(a)/(b) and hence Lemma 3, 3′ (gaps ≤ 10 except one ≤ 20 around k′) are **not derivable** from L0.
Lemma 3 also needs **A ∈ Add** in the swap case (see R2), which the conclusion does not state.
§6.2 row L0 says "conclusion of layout without 103A ≤ …", row E says "from layout conjuncts,
swap_facts" — but `swap_facts` is about `gadNums τ (swapK τ A)`, and nothing in the conclusion
links Del to it. Open point 1 of §7 notices half of this.
*Repair:* L0's conclusion must add, e.g.
`(Del = [] ∧ Add = []) ∨ (∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
Add = gadNums (tileOf (sv A)) (rough A))` (both are definitional in the proof of `layout`), and
define `Atop := if Del = [] then A else V4.val τ'.t4 * swapK τ' A`. A ∈ Add then follows from
`mem_gadget_top`. Cheap (the proof already has these terms), but must be in the statement handed
to the formaliser of group {L0} before group {E} starts.

### R2 (MINOR, proof gap) Lemma 3, case e_{i+1} > A
"the largest rough ≤ A is ≥ A − 9, and the integers of (A, hi] are all present except A′, so the
gap is ≤ 10" is false as written when A′ = A + 1 (then A+1 is missing and the next element is
A+2: gap up to 11). True because in the swap case A ∈ Add ⊂ E (A is the top cell of the
swapped-out gadget), so the gap is then A+2 − A = 2. Add this sentence (needs R1).

### R3 (REPAIR, plan) Lemma 6(c) (hull disjointness) is not "partly existing"
`exists_diff_squares` / `exists_key_pairs` (Pairing.lean) pair equal-key pairs in an unspecified
order and export no order/hull information. Lemma 9 needs `T.Pairwise (s.1 + s.2 + g < t.1)`
(hypothesis of `hull_packing` / `twinless_sum_bound`), which holds only for the explicit rule
"sort the gap-g pairs by left end and join consecutive ones". So P must define the joining rule
explicitly and prove (a)–(e) for it; `exists_diff_squares` can at most be reused for (a).
Size estimate 150 lines is plausible but the row should say "new" for (c).

### R4 (REPAIR, wrong statement, affects §5 decision) "exact layout" values are not exact
§4.2 "(R) is close: exact room margin at A₀ is 26 (exact layout), and (R) alone fails up to
A = 16055 with exact layout values", §5 (D2 decision) and §7.5 rely on `threshold_final.py`
option `exact`, which uses `hi_lo = 8·Σ_{49 FIXED tops} Φ(A/v) − 16`, i.e. **ignores the 63 T0 tops
≤ 60000**. The true exact value is hi ∈ [8·gadgetCount(A) − 16, 8·gadgetCount(A) − 8] (all tops).
Independent recomputation (`indep.py at 16122`): gadgetCount(16122) = 2117, hi ≥ 16920 (script's
"exact" hi_lo: 16744); exact room margin at A₀ = **202** (not 26); with true exact layout (R) fails
last at **A = 12761** (`indep.py scanR 6000 16200`), not 16055.
Consequences: the proof's threshold is unaffected (the grid uses all 112 tops and the −16 lemma),
but the §5 argument "D2 can lower A₀ to at most ≈ 16056" is wrong: (R) has ≈ 200 of slack at A₀
with an exact-layout certificate, so D2 (more twin supply) could lower the threshold further
(until (R) binds near A ≈ 12 800, n ≈ 6 700 — consistent with the REPORT's D2 estimate ≈ 12 700).
Fix the labels; re-decide D2 with correct numbers if a lower n₀ matters.

### R5 (REPAIR, plan) Exact K_g on [16122, 16817] needs a lemma that is not in §6.2
(T) with the lag bound of Lemma 9(c) as an integer quadratic (what lemma K proves) fails on
[16122, 16569] (margin −17 at A₀; `indep.py scanT lag` → largest failure 16569); the closed form
(d) holds only from 16818. The 4-interval T grid uses the *exact greedy* K_g(s), which needs the
separate fact "if k distinct admissible q ≥ g+1 have Σ(q+g+1) ≤ s then Σ_{i<k}(a_i+g+1) ≤ s
(a_i = i-th admissible value)" plus kernel evaluation of these prefix sums (k up to ≈ 170 for
g ≤ 5, values up to ≈ 14 000). Row G-T ("decide, 40 lines") does not mention this lemma; row K
proves only the quadratic. Either add the rank lemma (it is a variant of
`sum_range_le_sum_of_windows`; the TwinlessLag scratch file has "rank/sum" pieces) or accept
A₀ = 16570 / n₀ = 8690 with lemma K alone (independently computed).

### R6 (MINOR) n₀ from L3 at A₀ − 1 is not exact
L3 as stated (`gcount_upper`, now proven in scratch) ignores the 4t core cells ≤ 20, so with all
s ≤ 16121 it bounds gcount(r, 16121) only by gadgetCount(16121) = 2116, not 2116 − t. That gives
n₀ = 1 + 13 + 4·2116 = **8478**, not 8462. Exact route: `gcount_add_coreT` + `gadgetCount_eq_gcF`
(both already in LayoutLow.lean scratch). Independently confirmed: A(8461) = 16098, A(8462) = 16122,
and n₀ = 8462 is right with the exact count.

### R7 (MINOR) Monotonicity of D, nsq in NEED is used but not stated
§4 evaluates D̄, n̄sq at NEED_hi ≥ NEED (actual). Lemma 5(c) bounds D(NEED) in the regime of the
actual NEED; when NEED and NEED_hi lie in different regimes one needs D(NEED) ≤ c_{k+1} ≤ bound
of the higher regime (true: the actual D is non-decreasing in NEED), and the closed regime-1 bound
is *not* monotone across regime boundaries (e.g. at NEED = 71 289 539 it is ≈ 6·10⁵ vs c₂ = 23 884).
State and prove "NEED ≤ NEED′ ⇒ D(NEED) ≤ D̄(NEED′) ∧ nsq(NEED) ≤ n̄sq(NEED′)" in group N.
Also §3.4's justification "NEED ≤ hi_hi(b) − ⌈a/6⌉ … the script uses NEED_hi(b)" is muddled:
the script's NEED_hi(b) = hi_hi(b) − ⌈b/6⌉ is smaller than the stated bound; it is valid because
A ↦ hi_hi(A) − ⌈A/6⌉ is non-decreasing (slope 1.07 − 1/6 > 0 with floor/ceil steps ≥ 0). Say so.

### R8 (MINOR) Numerical slips in §4.3 (no effect above 400 000)
"0.07175A ≥ 9.21√A + 26: true for A ≥ 17 000" is false at 17 000 (LHS − RHS = −7.1); it holds
from A ≈ 17 195. Also the slope 0.073651 − 0.9068/476 = 0.071746 was rounded *up* to 0.07175.
Only used for A > 400 000, where the margin is ≈ 22 800: harmless, but the Lean `nlinarith`
goals must use correctly rounded constants.

### R9 (MINOR) Small inconsistencies
* "45 table entries" for double windows: there are 35 even couples (g₁ ≤ 10 < … g₂ ≤ 20) + 10 odd
  windows = 45 entries in total (`indep_finite.py` recomputes all 35 minimal lengths: 8..24).
* (F) for AB1 needs 11 + rung 0 + flip + (x*) = 14, not 13 (irrelevant: Φ₆ − 2 ≈ 600).
* §2.5 "Reserve … 47 + 3 filler blocks": if |X| < 47 the unused reserved blocks must be put back
  into the rest, otherwise the identity "#twin pairs ≥ #non-AB pairs ⇔ #AB ≥ nsq + 3 + T" is off
  by 47 − |X|. (v2 does put them back.)
* `power_products_ge` is `n ≥ 2⁵⁶ + 42000` (doc: 2⁵⁶ + 10⁶); "Regime 3 covers every A < 2⁵⁶"
  understates what is needed (A up to ≈ 1.93·(2⁵⁶ + 42000) for n below M1's threshold); regime 3
  (NEED ≤ 3.2·10³⁰) does cover it.
* The v2 prototype differs from the document in X: it adds a pair of *some* odd-weight type only
  if X has no odd-weight gadget, and uses that gadget for the parity flip; the document (and Lean
  `parity_fix`) always extracts a star pair. Fine, but the e2e test therefore exercises a slightly
  different X rule.

### R10 (REPAIR, statement) Node K's window hypothesis is false as written (coordinator input (1), CONFIRMED)
§2.5 asks for "every window [t, t + L) holds at most ⌊(d·L + e)/210⌋ admissible values". Checked
independently (auditor's own scan over all t < 210, L < 630): for g = 6..10 this fails for every
choice of start. The smallest constant that works is
* windows starting at m = g + 1 only: E = e + 210 − d = 682, 1254, 876, 594, 204 (g = 6..10), 0 for g ≤ 5;
* windows starting anywhere: E = 1191, 3273, 2309, 1647, 555 (much worse).
With windows anchored at g + 1 and constant E = e + 210 − d the hypothesis is equivalent to the
per-element statement of Lemma 9(a) (d(a_i − g − 1) ≥ 210(i − 1) − e), which is correct; the
values |R_g|, d_g, e_g, β_g of the table are reproduced by `indep.py table`.
*Repair:* state node K with the per-element lag (or anchored windows with E), as TwinlessLag.lean does.

### R5 addendum (coordinator input (2), CONFIRMED)
At A₀ (span 13536) exact greedy vs lag-quadratic K_g: g = 6: 145 vs 148, 7: 73 vs 79, 8: 57 vs 62,
9: 32 vs 35 (g ≤ 5 and 10 equal: 161, 159, 157, 155, 153, 19). Lag bound alone: (T) fails on
[16000, 16569], i.e. A₀ = 16570, n₀ = 8690 (auditor's own scan and n₀ count). The §2.5 sentence
"with the lag bound (c): A ≥ 16122" is wrong; A₀ = 16122 needs the exact greedy bound on
[16122, 16817] (node G-T must use it; TwinlessLag.lean's `exact_twinless_bound` /
`twinless_D_exact` cover the missing rank lemma of R5).
Coordinator input (3) CONFIRMED: for g ≤ 5, d = 210 and e = 0, so "q_i ≥ g + i" is exactly the
lag bound; it improves on Twinless.lean as is (q_i ≥ g + 1 for i ≤ 210), not on the lag bound.
Lemma 8 (node C) is correct as stated (a shape of odd total multiplicity is odd in some part).
