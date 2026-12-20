# Review of Agent B, `b/EXACT.md` (origin/exp/beauty-b) — Agent R, 2026-12-20

Scripts: `r/checks/exact_dp.py`, `r/checks/delta.py`, `r/checks/delta2.py`, `r/checks/corr.py`.

## Verdicts

| claim | verdict |
|---|---|
| Theorem E (exact packing by clock settings) | **CONFIRMED** (proof re-derived; independent brute force, 513 height multisets, 0 differences) |
| "the number of odd tiles runs in steps of 2" (where exactness lives) | **CONFIRMED** (see re-derivation) |
| Corollary W (window) | **CONFIRMED** (proof re-derived) |
| Theorem R (exact reserve under doubling), as a PAPER statement | **CONFIRMED with interface GAPs** (G1–G3 below); constants crude, paper threshold large |
| Theorem R's fit with Agent D's recursion | **GAP G2, G3** (boards of class n ≡ 6 mod 8 and of the terminal step not in the interface) |

## 1. Theorem E — re-derivation

One column of height L with a threes, b fours, c fives; w = a + c, z = c − a. Then
L = 4(a + b + c) + (c − a), so z ≡ L (mod 4) and b = h − w with h = (L − z)/4. The fillings with
setting z are exactly the w with w ≡ z (mod 2), |z| ≤ w ≤ h. The largest admissible w is h if
h ≡ z (mod 2), else h − 1; h − z = (L − 5z)/4, so the parity test is L ≡ 5z (mod 8). The range is
non-empty iff |z| ≤ w_max, which (by the same parity remark) is equivalent to −L/3 ≤ z ≤ L/5.
Summing: Σ h_i = (ΣL − Z)/4 = W + r (because ΣL = 4(p + q + r) + (q − p)), so
Σ w_max,i = W + r − m with m = #{L_i ≢ 5 z_i (mod 8)}. Every w_i moves in steps of 2 inside its
range, Σ|z_i| ≡ Σ z_i = Z ≡ W (mod 2) (W − Z = 2p), so W is attainable iff Σ|z_i| ≤ W ≤ W + r − m.
This is exactly (ii)–(iv) given (i). Nothing is hidden; no lattice-polygon theorem is used.

TESTED independently (`exact_dp.py`, my own code; no DP shared with B): brute-force set of all
(p, r, q) obtainable by per-column enumeration of (a, b, c), against Theorem E evaluated by direct
enumeration of all charge vectors: all multisets of 1–3 heights in 3..13 (364 multisets) and 150
random multisets of 4–5 heights in 3..20, every (p, r, q) with 3p + 4r + 5q = ΣL: **0 mismatches**.

Corollary W: u switches move Σz by 4u, Σ|z| by ≤ 4u, m by ≤ u; with r = (ΣL − Z)/4 − W the
condition (iv) becomes W ≤ (ΣL − Z*)/4 − m* − 2u, i.e. the stated upper bound. Correct (uses
distinct switchable columns, guaranteed by u ≤ U).

## 2. Theorem R — what holds and what is missing

Re-derived: copying the setting to the two children 2k ± 1 is legal whenever the child has the
parent's height; every odd k' at N' has exactly one parent ((k' ± 1)/2), so the copy is a
bijection between (parent, ±) and the columns of N' (plus lost/orphan columns, counted as Δ
entries). Per Δ entry the cost is bounded (`corr.py`, all heights 3..80, all realizable z, all child
patterns (h+1,h), (h,h−1), (h+1,h−1)): best replacement drifts Σz by ≤ 4, raises Σ|z| by ≤ 2 and
the four-count by ≤ 2 — within B's accounting. The induction x' ≥ 2x − (aℓ + b) ⇒ margins stay
≥ aℓ + a + b is a correct one-liner (ℓ(2N+2) = ℓ(N) + 1 for even N).

Δ claims (`delta.py`, every even N in [16, 20000), both transitions, my own column bookkeeping):
- "#entries ≤ 3·popcount(N) + 4": **CONFIRMED** (max excess 0).
- "the total height changes by at most 2": **FALSE as stated on the true boards H(N)**: it is 4 for
  N ≡ 2 (mod 8) (4996 cases, first N = 18). It is true (values 2, 2, 2, 2, −1, 0, 1, 2 by class,
  `delta2.py`) **only with B's convention of a virtual cell on column 1 at N ≡ 2 (mod 8)** (§4.2).
  Harmless for the theorem (any O(1) is absorbed in b), but the sentence must name the convention.

**G1 (constants; not an error).** With K_p = 2, K_q = 4 (D's γ table, which I re-derived from
`rows_out.txt`: δ ∈ [−2, 1] × [−4, 2], confirmed) the paper requirement is margins
≥ aℓ + a + b = 24ℓ + 24 + 4·4 + 40 ≈ 24ℓ + 80 at the base. B's own size estimate σ± ≈ N/1100
(TESTED, not proved) then gives N₀ ≈ 2^20 for the paper statement (σ ≈ 950 ≥ 24·21 + 80 = 584;
at 2^19: 476 < 560). The tested threshold 2^14 (K = 12) is computation, not proof. So Theorem R is
a valid PAPER lemma *with a base window of order 2^20*, and the margins at the base must be
computed for the actual base inventories (not the canonical point).

**G2 (interface, class n ≡ 6 mod 8).** §4.1 says "n ≡ 2: nothing untiled; the board is H(N)".
Agent D2's table (RULES_T §6, rows 3 → 2, `rows_out.txt` free = ['1']) puts the number 1 as a
*loose* exponent on a column-1 cell for n ≡ 6 (mod 8) (forced by parity, F's A2). The board for
those generations is H(N) with column 1 of height t − 1 (the loose 1 at the top or bottom so the
rest stays contiguous). Repair: add this board to §4 (an O(1) change, inside b).

**G3 (interface, terminal step).** §4.3 assumes the terminal gadget is "a 4-element tile on 3
cells". Agent D2's TERMINAL.md has special pieces of 2, 3 or 4 cells (39/22/3 of 64 cases) with
gadget counts (0,1), (0,0), (1,0) and one free exponent, and F requires 3–5 cells at small N.
Repair: state §4.3 for |P| ∈ {2, …, 5}, column p shortened by |P|, L_p − |P| ∈ {0} ∪ [3, ∞)
(TERMINAL §4: true for every admissible p once N ≥ 256 when |P| = 2; F's scan for |P| = 3).

**Small point.** The theorem's "for both transitions and every class" also needs the
n ≡ 1 → children step to read the virtual-cell board consistently; B's `sim_exact.py` does this.
The terminal generation is not a recursion step (fine: B treats it as an O(1) perturbation).

## 3. "Charge copy" vs what the recursion really does

D's counts: bulk doubles exactly, gadget contributes γ(T) — matches B's step (3) with
K = (2, 4). Reserves, ladder rungs, runways and site blocks are quads before and after re-cutting,
so they do not change (p, q). Nothing in Theorem R uses layouts, so the re-cuts are invisible to
it. **Consistent.** What Theorem R does *not* provide: a base state; it is a conditional
propagation lemma.
