# M3 prototype: report (2026-12-06)

Written by the supervising agent from the sub-agent's final report (the sub-agent could not write
this file itself). Spot-checked by the supervisor: sweep log tallies, `threshold_scan.log`, and
fresh runs at n = 5198, 8909, 12345, 33333 (all OK with `verify.check`).

Labels: **CHECKED** = computed, range stated; **SAMPLE** = computed on the listed n only;
**CONJ** = not checked; **PAPER** = argued here, not formalised.

## Summary

- **The construction works** (CHECKED with `verify.check`): every n in [5198, 14000] step 1
  (`sweep_4000_14000.log`: 9403 OK, 598 FAIL, last failure 5197); every n = 4997 + 1999k up to
  198901 (`sweep_coarse_1000_200000.log`: 98 OK, failures only at n = 1000 and 2999). Every failure
  is the same one: the designed region does not fit in the top interval.
- **Provable threshold:** A ≥ 16920, i.e. n ≥ 8909, with the refined twinless bound and three
  sharper layout facts that are CHECKED numerically but not in Lean (§3). Binding condition: twin
  supply (T). Margins there: room +157, targets +113, ones +15.
  With the crude bound √(2·span) per gap: A ≥ 30990. With only the current Lean layout facts:
  A ≥ 27834 (room (R) binds).
- **Twinless squares** (no equal-shape twin) measure ≈ 1.0–1.2·√N, 9–12× below the provable bound.
  A residue argument mod 210 improves the bound by ≈ 27 %. A design change D2 (half-AB pairs,
  CONJ, not implemented) would reach A ≈ 12700 (n ≈ 6700) provably.
- **Correction to the brief:** "gaps ≤ 10" is false. When the swapped-in gadget has tile (1,2,3,6),
  its rough cell k ≈ A/6 is missing from E, giving one gap in 11..20 (seen: 13 at n = 5530..5533).
  Handled by a larger patch region (104 instead of 72) and windows up to g = 20.

## Files

- `m3_layout.py`: verbatim copy of M2's base selection (Lean `layout`).
- `construct_m3.py n [n2 step]`: the construction, checked with `verify.check`, per-n statistics.
  `XWORST=1` reserves filler for the worst case |X| = 48 (n = 6000, 7000, 8909, 10000 pass, SAMPLE).
- `windows.py`: patch windows for leftover pairs.
- `bounds_m3.py`, `threshold_scan.py`: worst-case conditions as functions of A; step-1 scans.
- `twinless_stats.py`, `layout_facts.py`, `sweep.py`, and the logs.

## 1. The construction (exact rules)

**Facts about E** (PAPER; CHECKED with `layout_facts.py`, n = 4000..40000 step 7):

- **(E1)** E ⊂ [A/6, hi], hi = N − j (cellMax x ≤ 6x for every non-base cell; equality only in the
  swap case, where k_swap = A/6 is an Add cell).
- **(E2)** Every integer in (Atop, hi] is in E. Every rough number in (A/6, Atop] is in E, except
  the rough cell k of a swapped-in (1,2,3,6) gadget.
- Hence consecutive differences of E are ≤ 10, except at most one difference in 11..20.

**D. Designed region R0 = (B, hi], |R0| ≡ 0 mod 4**, at the top of the top interval, nested:
`[lower blocks of the nest rungs | core | upper blocks of the nest rungs]`.

- **Rung (Q, j):** 2j consecutive integers, then Q − 2j filler integers cut into blocks, then 2j
  consecutive integers: j squares (x, 1, Q).
- **Core**, in order: rung 0 (one block, coefficient 1 to e1); contiguous rungs (2,1), (4,2),
  (12,6), (84, j4); extra filler so that there are ≥ |X| + 3 filler blocks; the patch region
  (72 integers, or 104 if E has a difference > 10).
- **Nest rung i** wraps everything inside it, Q_i = (inner length) + 2j_i; j_i is the largest value
  with Q_i ≤ S + 1 (S the running sum); the last rung uses the smallest j_i reaching S ≥ NEED,
  NEED = hi − ⌈A/6⌉ (at least every coefficient).
- j4 (even, 2..42) is chosen to minimise |R0|.
- Result: a complete e1 ladder with sum ≥ NEED; |R0| ≈ 216 + 2.8√N (350–500 for n ≤ 2·10⁴).

**Step 1 (gap pairing).** E' = E ∩ [1, B], sorted: pair consecutive elements; group pairs by gap
g; join consecutive equal-gap pairs into squares (a, g, a' − a); a group of odd size leaves its
last pair.

**Step 2 (leftover pairs).** At most one per gap value; the numbers of odd-gap and of even-gap
leftovers are both even.

- Odd g: a window of length 2g with partner pair (0, g); the other pairs are joined into squares
  (i, 1, g) for odd i.
- Even g: a single window is impossible by parity, so even-gap leftovers are sorted and coupled;
  each couple g1 < g2 gets a double window from a table (partners (0, g1) and (1, 1 + g2), lengths
  8–24, the rest blocks and (1,3)-squares; found by exhaustive search, decidable).
- Each leftover (a, a + g) with partner (t, t + g) becomes the square (a, g, t − a). Unused patch
  integers become blocks.

**Balance.**

- X: one gadget per non-AB type with odd count, plus two parity gadgets (as in M2); each gets a
  filler block.
- Non-AB pairs: equal-shape twin squares with opposite orientation.
- **All AB gadgets are absorbers:** ladder squares give Q to e1 and 1 to the other direction;
  every other square gives max(p, q) to e1 and min(p, q) to the other direction (min ≤ 10, or ≤ 20
  for the one patch square of the gap > 10); each family gets ≥ 11 ladder squares, so e2, d5, d7
  each have ≥ 11 ones.
- Completeness by the extension lemma (PAPER): if B is complete with sum S and every x in D
  satisfies x ≤ S + 1, then B ∪ D is complete.
- Parity: ≤ 3 filler-block flips plus the flip of one X gadget, as in M2. Signs: descending greedy.

**Changes from the brief:** (a) every AB gadget absorbs (no AB-pair cancellation, no per-family W
sizing); (b) all large coefficients go to e1, so only e1 needs a long ladder; (c) the ladder is
nested (room ≈ 2.8√N) instead of doubling plus a (1, |I|/2) bulk; (d) leftovers are patched with
fixed windows (no Lemma H, no hole spacing); (e) one gap up to 20 can occur.

## 2. Worst-case conditions

Inputs: Φ(x) ≥ (8x − 53)/35; family counts ≥ Φ(A/v) − 2 for v = 6, 10, 18 (as in Lean).

- **(T) Twin supply:** B_tw(A) + nsq + 3 ≤ AB_lo(A) = Σ_{v=6,10,18} (Φ(A/v) − 2), with
  B_tw = Σ_g K_g(span) + 46, span = Atop − ⌈A/6⌉ + 1, nsq ≈ 30 + N/Q_last (49 at A = 16920).
  Measured margin ≥ 458 on [5198, 14000]; provable margin 0 at A = 16920.
- **(R) Room:** |R0|(NEED, |X| ≤ 48, patch 104) ≤ hi − Atop (≈ 504 at A = 16920). This is what
  fails in practice below n = 5198.
- **(Tg) Targets:** T_b ≤ S_b with T = (e1 324, e2 231, d5 117, d7 99) from the table of the 45
  non-AB types; S_e2 ≥ Φ(A/6) − 2, S_d5 ≥ Φ(A/10) − 2, S_d7 ≥ Φ(A/18) − 2, S_e1 ≥ NEED. Holds from
  A ≈ 8000 (d7 binds). Measured |t_b| ≤ 41.
- **(O) Ones:** nsq − 1 ≥ 33; holds from A ≈ 9000.
- **(G) Gaps and windows:** follow from (E1), (E2) and the finite table.

**Layout facts** (CHECKED, n = 4000..40000 step 7): hi − A ≥ 0.0473·A for n ≥ 10⁴ (minimum 0.0389
at n = 5085); hi ≤ 1.053·A; Atop − A ≤ 98; A/n ∈ [1.8994, 1.924]. Current Lean `layout` gives only
hi − A ≥ 0.03·A, hi ≤ 2A + 32, Atop ≤ A + 100, n ≤ A + 16.

## 3. Provable threshold (step-1 scans, A up to 150000; spot checks to 3·10⁶)

| layout facts | twinless bound | largest failing A | binding |
|---|---|---|---|
| sharp (hi − A ≥ 0.045A, hi ≤ 1.06A, Atop ≤ A + 100) | refined | **16919** | (T); (R) +157, (Tg) +113, (O) +15 |
| sharp | crude | 30989 | (T) |
| current Lean only | refined | 27833 | (R) |
| current Lean only | crude | 32171 | (T) |

In n: with A ≥ 1.899n, **n ≥ 8909** (needs a new Lean counting lemma); with only n ≤ A + 16:
n ≥ 16936 (sharp) or 27850 (current Lean).

## 4. Twinless squares

Measured (SAMPLE): 100 at n = 5200, 121 at 10⁴, 181 at 2·10⁴, 262 at 5·10⁴, 326 at 10⁵, 478 at
2·10⁵ (≈ 1.0–1.2·√N). Gaps 3 and 1 dominate; gaps ≥ 7 contribute ≤ 10 together. Σq of one gap's
twinless squares is only 0.01–0.3 of the span: they are few because small q values repeat, not
because of the sum constraint. Provable bound is 9–12× the measured count (1249 vs 121 at n = 10⁴).

**Crude bound** (PAPER): for a fixed gap, the squares in L = (A/6, Atop] have disjoint hulls
[a, a + q + g], and twinless ones have distinct q ≥ g + 1; hence Σ(2g + 1 + i) ≤ span and
K_g ≈ √(2·span). The extra +46: 10 squares straddling Atop (one per gap), 1 around the missing swap
cell, 1 for the shape (1,2), 8 patch squares, 26 window squares. In total B_tw ≈ 12.9√A.

**Refinement mod 210** (PAPER; uses only (E2)): a pair (x, x + g) of consecutive E elements has no
rough number strictly inside, so x mod 210 lies in R_g, |R_g| = 210, 162, 114, 81, 48, 30, 12, 8,
4, 2 for g = 1..10. So q mod 210 lies in D_g = R_g − R_g, |D_g| = 210, 210, 210, 210, 210, 191, 47,
29, 9, 3. This gives K_g ≈ √(2·span·|D_g|/210): gaps 7–10 are cut by 2–8×, the total by ≈ 27 %;
threshold A ≈ 31000 → 16900.

**Other ideas checked:** second-level grouping of q values is identical to the current rule (no
gain); windowing is worse; parity of even elements is not clean (t0 tiles with even k put even
elements down to A/6). A sharper bound needs the class structure (Ψ counts). CONJ: with cheap
facts only, an adversarial E can realise ≈ √(2·span) per gap for g ≤ 6.

**D2 (CONJ, estimate):** the 5 half-AB tiles (12,15,16,20), (40,50,56,70), (49,63,84,108),
(98,112,126,144), (100,120,125,150) give ≈ 0.02A gadgets with one ±d5 or ±d7 direction. Two such
gadgets with same-gap squares cancel the g-part; q and q' become free-signed d5/d7 coefficients
(q ≤ ≈ 0.02A; larger ones, ≤ ≈ 40 per gap, still go to AB). Supply rises from 0.074A to 0.094A:
(T) holds from A ≈ 11000, then (R) binds at A ≈ 12712 (n ≈ 6700). Needs a variant of the
pair-cancellation lemma.

## 5. Limits below the threshold

- Provable side: (T) is a race between ≈ 9.6√A + nsq (refined bound) and 0.0737A, crossing at
  ≈ 1.7·10⁴. This comes from the cheap bound, not from E: the measured count needs ≈ 10 % of the
  supply.
- Constructive side: (R). The top interval (0.04–0.05A) must hold X filler (≤ 192 integers), the
  patch region (72 or 104) and the ladder (≈ 2.8√N). Fails below n ≈ 5200: a real floor for designs
  taking long coefficients and X blocks from the top interval.
- So ≈ 10⁴ is not a hard floor for the provable version (D2 plus sharper layout facts ≈ 7000), but
  ≈ 5000 is a floor for this family. With the current Lean layout facts, room binds at A ≈ 27800:
  sharpening those facts is the cheapest improvement.

## 6. Proposed Lean statements (interface stays `layout` + `solution_of_QGs`)

1. **`layout_sharp`** (new conjuncts of `layout`): `45*A ≤ 1000*(N−j−A)`, `N−j ≤ 1.06A`,
   `1899*n ≤ 1000*A + c` (counting lemmas like `gcount_linear`).
2. **`expList_facts`:** A ≤ 6x for x ∈ E; (Atop, N−j] ⊂ E; every rough x in (A/6, Atop] not in Del
   is in E.
3. **`gap_pairing`:** for a sorted list with consecutive differences ≤ 10 (one ≤ 20), the rule
   yields squares with ≤ 1 leftover pair per gap value and disjoint hulls per gap.
4. **`windows_ok`:** the odd-window rule plus the double-window table is correct (`decide`).
5. **`twinless_bound`:** squares of gap g with distinct q, q mod 210 ∈ D_g, disjoint hulls inside
   an interval of length s number at most K_g(s); closed form e.g. K_g ≤ √(2s·|D_g|/210) + |D_g|.
6. **`ladder_nested`:** the nested rungs are disjoint squares in (B, hi]; their e1 coefficients are
   `Complete` with sum ≥ NEED.
7. **`complete_extend`:** `Complete B → (∀ x ∈ D, x ≤ B.sum + 1) → Complete (merge B D)`.
8. **`exp_partition_m3`** (replaces `exp_partition`): ∃ Qlad Qfill Qrest forming a permutation of
   expList, all `NormSq`; Qfill ≥ 51 blocks; Qrest = flatP QP ++ QL with equal shapes in QP and
   `QL.length ≤ Btw A`; min side ≤ 20, both sides ≤ N; hypothesis: room
   `ladderLen + 204 + 104 ≤ N − j − Atop`.
9. **`lemmaZ_m3`** (replaces `lemmaZ`, same conclusion): hypotheses
   `QL.length + Qlad.length + 3 ≤ c(AB1) + c(AB2) + c(AB3)`; family counts ≥ C1 + 2; ≥ 11 ladder
   squares per family (C1 = 21 to cover the gap-20 case cleanly); target table `T_b ≤ c(F_b)`;
   `|X| ≤ Qfill.length − 3`; no K/210-block hypotheses; reuses `cancel_pairs`, `absorb`,
   `basis_absorbs` and the parity flips.

The final threshold step becomes a closed-form inequality in A with no Ψ.

Caveat in the prototype: the ≥ 11 ones per non-e1 direction cover coefficients ≤ 12; the one
possible patch coefficient in 11..20 is handled in practice; for the proof set C1 = 21 (≈ 30 extra
ladder squares).
