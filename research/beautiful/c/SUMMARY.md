# Agent C — summary (automatic power-of-two balance; task O3). Details: BALANCE.md, LOG.md

## Strongest results
1. **Balance layer closed (PAPER, TESTED `balance.py`; BALANCE.md).** In the three-layer frame
   (Σ_T D(T) = 0 is the whole 2-adic condition): if the tiling contains one AP quad
   {x, x+3d | x+d, x+2d} of each step d = 2, 4, …, 2^J with 2^J ≥ 3N/40 + 1 (two per scale when
   the parity switch is used; one suffices otherwise), and one triple,
   then mirror choices give Σ D = 0. Ingredients: (a) adjustable quad D ∈ {0, ±3d, ±4d, ±5d}
   independent of x (sign pattern + − − + has zero 0th and 1st moments); (b) ladder reach
   10(2^J − 1), one quad per scale (J ≥ 2); (c) greedy balance-scale lemma |S| ≤ max weight;
   (d) every tile of size 3, 4, 5 with entries in (N/4, N] has an order with |D| < 3N/4;
   (e) parity: Σ D mod 2 = #(odd exponents on odd levels), switched by one triple
   (orders v − s odd, 2s + v even). The ladder window [3N/40 + 1, N/4 − 4/3] always contains a
   power of 2 (N > 34) and uses ≈ 4 log₂ N odd exponents.
2. **Memoryless balance.** Layer (L) needs no inductive invariant: it is re-solved from scratch
   at each N. The recursion only has to supply a ladder; the ladder replicates under doubling
   (rung d → two quads of step 2d with D doubled, δ = 0; bottom rung re-cut from 8 consecutive
   odd children; chain ends avoided; the +2 step changes nothing) (PAPER).
3. **One map Φ(m) = {2m ∓ 2^{v₂(m)}}** for numbers, exponents and cells (PAPER, TESTED
   N ≤ 3000, `phi.py`): cell (k, i) → (2k ± 1, i) at the same height; defects exactly one lost
   and one orphan cell per block of 1s of N.
4. **Twin lemma (PAPER, TESTED `shadow.py`)**: D(H₊) + D(mirror H₋) = 2δ, δ depending only on
   the parity pattern ("shadow") of the tile; table of self-cancelling shadows (m ≤ 6).
5. **NEG C4 (PAPER count)**: not every tile can be self-cancelling (demand 33N/240 > N/8 for
   exponents ≡ 2 mod 4). Even tiles (D even) are feasible (25N/240) and hereditary.

## Obstructions
C4 (above); triples are never balanced and their even order is large (|D| = 2s + v > N), so the
parity choice is unavoidable but costs one tile; twin structure is destroyed by re-tiling, so
local-cancellation schemes need bookkeeping that the greedy avoids; packing (types of the
children of column 1) is the real difficulty of a doubling step (twin_double.py, 128 → 256).

## Proposed architecture (scorecard §3, my estimate)
Layer (L) = balance scale + binary ruler of AP quads + one parity triple. Conceptual simplicity
high (one greedy + one identity), motivation high (each step forced), uniform, very visual
(scale with weights 1, 2, 4, …), exceptional cases: one (parity), computation: none.
For layer (L) alone: Tier A. Formalisation: not started (est. 300–500 Lean lines).

## For the other agents
G/D/X: reserve one AP quad per step 2, …, 2^J (2^J ≈ N/10, ~4 log N odd exponents, avoid chain
ends) and keep ≥ 1 triple; then forget about D entirely. The 3N/4 bound needs no family data.

## Next
Lean: adjustable quad, ladder covering, greedy lemma, M < 3N/4 (all elementary). Sharper M.
Branch exp/beauty-c.
