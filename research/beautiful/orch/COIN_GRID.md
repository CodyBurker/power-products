# COIN_GRID — orchestrator's lead (2026-12-20 ≈ 04:50 UTC). CAND; identities TESTED numerically only.

**Not for agents A, B, C, D, DS before the synthesis round.** Agent K works on it.

## The idea: tiles come in fours, made from whole coins

Cut both exponent ladders into coins **from the bottom**: O-coin C_k = {σ+8k, σ+8k+2, σ+8k+4,
σ+8k+6}; V-coin W_u = 2·C_u (C_u ⊂ S). Because V = 2S starts at 2σ, the two grids agree, with no
case on σ:

* **4 triples from 3 coins** (sum type): C_k + C_l = W_{(k+l)/2}, k + l even:
  (σ+8k+2i) + (σ+8l+2i) = 2σ+8(k+l)+4i. "2 + 2 = 4."
  (Difference type, reversed matching: a_i + v_{3−i} = b_{3−i} needs b = a + v + 6, i.e.
  2σ + 6 ≡ 0 mod 8: only for σ ≡ 1 mod 4.)
* **4 fives from 5 coins**: C_a + C_b + C_c = C_d + W_u with k_a + k_b + k_c = k_d + 2u:
  "2 + 2 + 2 = 2 + 4." No constraint on σ.
* **4 sixes from 6 coins**: two V-coins = four V-dominoes w + 8i, each with an O-coin
  (free six; no position constraint).
* Everything untouched stays a coin = a quad with an order of D = 0.

Consequences, if all odd tiles are made this way:
1. **Leftover management disappears**: whatever is not used is a set of whole coins. No runs,
   run parities, dominoes, re-cuts, window quad, bits h / t.
2. **Balance is local**: in a foursome every exponent is linear in i ∈ {0,1,2,3}, so with one
   common order D_i is linear in i, and the signs **+ − − +** (turn tiles 1, 2 over) give
   D_0 − D_1 − D_2 + D_3 = 0 exactly (for the sum triples D_i is even constant). No greedy
   mirroring, no bank, no parity switch, no capacity inequality for the balance.
   (Checked numerically for triples, all 120 orders of the fives, sixes.)
3. Index bookkeeping happens on coin indices: e.g. A-coins k = t, B-coins l = L + t, V-coins
   u = L/2 + t (t < T/4, L even ≥ T/4): three intervals. Room: L/2 + T/4 ≤ |S|/4, so T ≤ N/12
   is the critical case; with fives/sixes not made of triples (T ≈ N/15) there is room N/80.

## What it does not yet do (the real questions)

* **Counts mod 4.** Needed: T ≡ F ≡ H ≡ 0 (mod 4). Since 3T + 5F + 6H ≡ |tiled exponents| (mod 4),
  T − F − 2H ≡ 0 (mod 4) holds when the tiled exponents are whole coins, and two head trades on
  columns reach the rest: 6 → 3 + 3 on a column with L ≡ 2 (changes (T, F, H) by (+2, 0, −1);
  N/120 such columns) and 4 + 4 → 3 + 5 on a column with L ≡ 0, L ≥ 8 (changes by (+1, +1, 0)).
  At most 3 of each. Is this a natural "dial" or a new exception? Threshold it imposes?
* **Ragged tops**: |O| mod 4 odd numbers at the top of O and |S| mod 4 at the top of V are not
  in coins (≤ 3 + 3 numbers, depending on n mod 16), plus the class pieces (square p², its
  exponents e and 2e — three holes in the grid; the 1-triple; 1^z). This is where the exceptions
  of the present proof would reappear. Can the tops be cut from the top instead, with one
  "seam" tile? Can the pieces be chosen on the grid (e.g. at the ragged top)? Agent C's question.
* A-/B-/V-intervals must avoid each other and the pieces: a handful of inequalities, hopefully
  3–4 instead of the present list.

## Why it might be the wanted perspective
"Runs of the three ladders add" (steps 2, 2, 4) explains every tile; "do it four at a time"
explains both the leftovers (coins stay coins) and the balance (+ − − + kills linear functions:
Prouhet's 0, 3 | 1, 2). One principle, two conservation laws.
