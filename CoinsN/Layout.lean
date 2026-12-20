import Coins.Layout
import CoinsN.Frame

/-!
# Coins, crumbs, change — the layout with the balance by rule (definitions; agent LF)

Agent K's design B exactly as in `research/beautiful/k6/scripts/coins_fc.py` (default mode) and
`k6/CANDIDATE_COINS.md` §2. The three families and the parameters are those of
`Coins/Layout.lean` (`Coins.Params`: `T, F, H, a₀, b₀, Δ, E, om, de`, `tri`, `triOdd`, `five`,
`six`). New here, items 4–7 of §2:

* **Free runs** as K's builder finds them: the three gaps of `O` (`Os3`), with `p²` cut out of
  the run that contains it when `d = −1` (`cut`), the two gaps of `V`; adjacent runs are joined
  and empty ones dropped (`merge`).
* **Coins.** Every free run is cut into coins from the bottom: `bank` (O-coins
  `{x, x+2, x+4, x+6}`), `vbank` (V-coins `{v, v+4, v+8, v+12}`).
* **Crumbs.** The rest of a run (at most three members): two are a domino (`oleft`, `vleft`),
  a third is a crumb (`FC.tops`); the dominoes of one ladder pair up into quads, an odd one out
  gives two crumbs; for `d = +1` the cell `2^t` is a crumb. `cr` = the crumbs, the largest
  first: `cr[j]` goes on the cell `2^j` of column 1, on the left for even `j`, on the right for
  odd `j`.
* **Signs.** Triples `+ − + − …`, fives `+ − − + …`, sixes `+ − …`, domino quads `+ − …`
  (O first), coins in the order of torque 0.
* **Change.** `R0` = the total torque. If it is odd (`sw`), the last triple is taken in the
  order `(w, x, y)`, on the side that lowers `|R0|` (`swSide`). The other `m` triples are the
  notes: with `R1` the total after the switch, `round(|R1|/2Δ)` triples of the heavier side
  change side (`Change.notesR`), and what is left is paid by the first O-coins in the orders
  10, 8, 6 (`Change.changeR`).

`LR` is the complete list of blocks with their sides; `T3c ++ T5 ++ T6 ++ Qc` are the same
blocks in canonical orders (for the exponents). Nothing is searched and nothing is sorted
except the crumbs. This file contains definitions only.
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

/-! ## Runs -/

/-- take the member `q` out of the run `r = (bottom, length)` of step 2 -/
def cut (q : ℕ) (r : ℕ × ℕ) : List (ℕ × ℕ) :=
  if r.1 ≤ q ∧ q < r.1 + 2 * r.2 ∧ (q - r.1) % 2 = 0 then
    [(r.1, (q - r.1) / 2), (q + 2, r.2 - (q - r.1) / 2 - 1)]
  else [r]

/-- join adjacent runs of step `d` -/
def join (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | r :: Rs =>
    match join d Rs with
    | [] => [r]
    | s :: Ss => if r.1 + d * r.2 = s.1 then (r.1, r.2 + s.2) :: Ss else r :: s :: Ss

/-- drop the empty runs and join the adjacent ones -/
def merge (d : ℕ) (Rs : List (ℕ × ℕ)) : List (ℕ × ℕ) := join d (Rs.filter fun r => r.2 ≠ 0)

/-- bottoms of the V-coins of a V-run with `k` dominoes -/
def vstarts (a k : ℕ) : List ℕ := (List.range (k / 2)).map fun j => a + 16 * j

/-- the left-over domino of a V-run with an odd number `k` of dominoes -/
def vleftover (a k : ℕ) : List ℕ := if k % 2 = 1 then [a + 8 * (k - 1)] else []

/-- the members of a V-coin -/
def v4 (v : ℕ) : List ℕ := [v, v + 4, v + 8, v + 12]

/-- two dominoes `{x, x+d}`, `{y, y+d}` as a quad of torque `x + 2d − y` (a coin for
`y = x + 2d`) -/
def dqB (d x y : ℕ) : Block := [(x + d, false), (x, true), (y + d, true), (y, false)]

/-! ## The free part -/

/-- the gaps of `O` before the square is taken out -/
def Os3 (P : Params) : List (ℕ × ℕ) :=
  [(P.a0 + 2 * P.T, P.Δ / 2 - P.T), (P.E + 6 * P.F, P.Δ / 2 - 4 * P.H),
    (P.de + 2 * P.F, (P.N + 1 - (P.de + 2 * P.F)) / 2)]

/-- the free runs of `O` -/
def Os (P : Params) : List (ℕ × ℕ) :=
  merge 2 (if P.dn = 1 then (Os3 P).flatMap (cut (P.p ^ 2)) else Os3 P)

/-- the free runs of `V` -/
def Vs (P : Params) : List (ℕ × ℕ) := merge 4 P.Vs

/-- the O-coins: bottoms of `{x, x+2, x+4, x+6}` -/
def bank (P : Params) : List ℕ := apO (Os P)

/-- the V-coins: bottoms of `{v, v+4, v+8, v+12}` -/
def vbank (P : Params) : List ℕ := (Vs P).flatMap fun r => vstarts r.1 (r.2 / 2)

/-- the left-over O-dominoes (at most one for each run) -/
def oleft (P : Params) : List ℕ := left2 (Os P)

/-- the left-over V-dominoes -/
def vleft (P : Params) : List ℕ := (Vs P).flatMap fun r => vleftover r.1 (r.2 / 2)

/-- the crumbs as they arise: the tops of the odd runs, the odd dominoes, `2^t` -/
def crRaw (P : Params) : List ℕ :=
  tops (Os P) (Vs P) ++ pairsFlat 2 (oddOut (oleft P)) ++ pairsFlat 4 (oddOut (vleft P)) ++
    (if P.up = 1 then [2 ^ Nat.log 2 P.N] else [])

/-- the crumbs in the order of their cells `1, 2, 4, …`: the largest first -/
def cr (P : Params) : List ℕ := (crRaw P).mergeSort (fun a b => decide (b ≤ a))

/-! ## The canonical blocks (exponents) -/

/-- the quads: domino quads of `O`, of `V`, V-coins, O-coins -/
def Qc (P : Params) : List Block :=
  pairUp 2 (oleft P) ++ pairUp 4 (vleft P) ++ ((vbank P).map fun v => pairBlock 4 v (v + 8)) ++
    (bank P).map apBlock

/-! ## The blocks with their sides -/

/-- the fives: `+ − − + …` -/
def fivesR (P : Params) : List Block :=
  (List.range P.F).map fun i => turn (decide (i % 4 = 0 ∨ i % 4 = 3)) (P.five i)

/-- the sixes: `+ − …` -/
def sixesR (P : Params) : List Block :=
  (List.range P.H).map fun i => turn (decide (i % 2 = 0)) (P.six i)

/-- the domino quads in the order of torque `x + 2d − y`: O first, then V -/
def dqs (P : Params) : List Block :=
  ((pairs (oleft P)).map fun q => dqB 2 q.1 q.2) ++ (pairs (vleft P)).map fun q => dqB 4 q.1 q.2

/-- the domino quads: `+ − …` -/
def dquadsR (P : Params) : List Block := alt true (dqs P)

/-- the V-coins in the order of torque 0 -/
def vcoinsR (P : Params) : List Block := (vbank P).map fun v => dqB 4 v (v + 8)

/-- the torque of everything that is fixed: fives, sixes, domino quads, crumbs -/
def rest (P : Params) : ℤ :=
  ((fivesR P).map (wsum 0)).sum + ((sixesR P).map (wsum 0)).sum + ((dquadsR P).map (wsum 0)).sum +
    storque (cr P)

/-- the total torque with the triples `+ − + − …` and the coins in the order of torque 0 -/
def R0 (P : Params) : ℤ := (P.Δ : ℤ) * ((P.T % 2 : ℕ) : ℤ) + rest P

/-- the parity switch: `R0` is odd -/
def sw (P : Params) : Bool := decide (R0 P % 2 ≠ 0)

/-- the side of the switched triple: the one that lowers `|R0|` -/
def swSide (P : Params) : Bool := decide (R0 P ≤ 0)

/-- the number of notes: all triples, or all but the last -/
def m (P : Params) : ℕ := if sw P = true then P.T - 1 else P.T

/-- the torque of everything but the notes and the O-coins -/
def C (P : Params) : ℤ :=
  rest P + (if sw P = true then sg (swSide P) * wsum 0 (P.triOdd (P.T - 1)) else 0)

/-- the total torque after the switch -/
def R1 (P : Params) : ℤ := (P.Δ : ℤ) * ((m P % 2 : ℕ) : ℤ) + C P

/-- the triples: the notes, then (if the parity asks for it) the last one in the order
`(w, x, y)` -/
def triplesR (P : Params) : List Block :=
  notesR P.Δ (m P) (R1 P) P.tri ++
    (if sw P = true then [turn (swSide P) (P.triOdd (P.T - 1))] else [])

/-- the O-coins: the first ones pay the change -/
def coinsR (P : Params) : List Block := changeR P.Δ (R1 P) (bank P)

/-- **all blocks with their sides**, in the order of `triples ++ T5 ++ T6 ++ Qc` -/
def LR (P : Params) : List Block :=
  triplesR P ++ fivesR P ++ sixesR P ++ (dquadsR P ++ vcoinsR P ++ coinsR P)

end PowerProducts.CoinsN
