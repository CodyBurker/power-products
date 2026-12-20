import Coins.Layout
import FC.Greedy

/-!
# Coins — the obligations (agent LF)

The layout of `Coins/Layout.lean` gives a solution for `n ≥ n₀ = 4096` if the following named
statements hold (`Coins/Main.lean`: `solution_of_specs`, `coins_of_obligations`). `P = params n`.

| Prop | content | supplied by |
|---|---|---|
| `CountSpec n` | Lemma C3 for the demand `T, F, H` (the shape of `count_adjusted` with `j = 2`) | `Coins/Count.lean` (LC's lemma) |
| `Position P` | room: I1 (the fives' `w` below the top of V), I2 (the `d` below the top of O, below `p²` when `d = −1`), I3 (`8H ≤ Δ`), `T ≥ 1`, the square window | Agent D's `KRoom.lean` (`k_room`, `k_room_sq`) |
| `Capacity P` | the scale's capacity: `Δ + 20 ≤ 10K` (small change, `K` = number of coins), `45N ≤ T·Δ` (the crumbs' offset) | Agent D's `B.change`, `Q.change`, `B.offset` |
| `CoverSpec P` | `hexps`: the blocks' exponents, the crumbs and (d = −1) `p², σ, 2σ` are exactly the frame's exponents (and `2^t` when d = +1) | `Coins/Cover.lean` |
| `BalanceSpec P` | the hypotheses of the scale: `hF` (zero sums), `hM` (`|D| ≤ 6N`), `hsmall`, `hE`, `hpar` | `Coins/Balance.lean` |

Not obligations (proved in `Coins/Main.lean` from the definitions): the shapes `l3 l5 l6 l4`, the
demand `c3 c5 c6` (`T, F, H` are the class counts by definition), `hsplit`, `hQ`, `hK`, at most
ten crumbs, `FC.Room`.
-/

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-- below `n₀` the existing certificates are used -/
def n₀ : ℕ := 4096

/-- **Counts** (Lemma C3 in the shape of `count_adjusted` with `j = 2`): the numbers of columns
`m ≥ 3` of usable height `3, 1, 2 (mod 4)` are `N/15, N/60, N/120` up to `O(log N)`. -/
def CountSpec (n : ℕ) : Prop :=
  (15 * (params n).T ≤ 2 * n + 15 * ((Nat.log 2 (2 * n) + 2) / 4) + 30 ∧
    2 * n ≤ 15 * (params n).T + 15 * ((Nat.log 2 (2 * n) + 2) / 4) + 45) ∧
  (60 * (params n).F ≤ 2 * n + 60 * (Nat.log 2 (2 * n) / 4) + 120 ∧
    2 * n ≤ 60 * (params n).F + 60 * (Nat.log 2 (2 * n) / 4) + 183) ∧
  (120 * (params n).H ≤ 2 * n + 120 * ((Nat.log 2 (2 * n) + 5 - 6) / 4) + 240 ∧
    2 * n ≤ 120 * (params n).H + 120 * ((Nat.log 2 (2 * n) + 5 - 6) / 4) + 367)

/-- **Room.** The three families fit on the two ladders. -/
structure Position (P : Params) : Prop where
  /-- I1: the fives' `w` end at or below the top `2τ` of V -/
  I1 : P.om + 4 * P.F ≤ 2 * P.τ + 4
  /-- I2: the `d` end below the top of O (below `p²` when `d = −1`) -/
  I2 : P.de + 2 * P.F ≤ P.top
  /-- I3: the sixes' O-dominoes fit in the gap of `Δ/2` members below the `d` -/
  I3 : 8 * P.H ≤ P.Δ
  /-- there is a triple (for the parity switch) -/
  T1 : 1 ≤ P.T
  /-- the square window (`d = −1`): `p` is an odd column `≥ 3` of height `≥ 4`, `p² < N` -/
  sq : P.dn = 1 → P.p % 2 = 1 ∧ 3 ≤ P.p ∧ 4 * P.p ≤ P.n ∧ P.p ^ 2 < P.N

/-- **Capacity of the scale.** `K = #bank` coins; the triples all have torque `Δ`. -/
structure Capacity (P : Params) : Prop where
  /-- small change: a triple's torque is within the bank's reach -/
  change : P.Δ + 20 ≤ 10 * P.bank.length
  /-- the triples outweigh ten crumbs on the levels `0..9` -/
  offset : 45 * P.N ≤ P.T * P.Δ

/-- **Cover** (`hexps` of `FC.solution_of_crumbs`): every exponent is used exactly once. -/
def CoverSpec (P : Params) : Prop :=
  ((P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++ P.cr ++
      (if FC.dn P.n = 1 then [P.p ^ 2, P.σ, 2 * P.σ] else [])).Perm
    ((if FC.up P.n = 1 then [2 ^ Nat.log 2 (2 * P.n)] else []) ++ frameExps (2 * P.n))

/-- **Balance**: the hypotheses of the scale in `FC.solution_of_crumbs_unsorted`
(`F = Fl`, bank `Qa`, `K = #bank`, `M = 6N`). -/
structure BalanceSpec (P : Params) : Prop where
  hF : ∀ b ∈ P.Fl, ssum b = 0
  hM : ∀ b ∈ P.Fl, |wsum 0 b| ≤ P.M
  hsmall : P.M ≤ 10 * (P.bank.length : ℤ) +
    ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).sum
  hE : (torque P.cr : ℤ) ≤ 10 * (P.bank.length : ℤ) + (P.Fl.map fun b => |wsum 0 b|).sum
  hpar : Even ((P.Fl.map (wsum 0)).sum + (torque P.cr : ℤ))

/-! ## The obligations -/

/-- Lemma C3 for the usable heights, every `n` -/
def CountObl : Prop := ∀ n, CountSpec n

/-- room, from the counts -/
def PositionObl : Prop := ∀ n, n₀ ≤ n → CountSpec n → Position (params n)

/-- capacity, from the counts and room -/
def CapacityObl : Prop := ∀ n, n₀ ≤ n → CountSpec n → Position (params n) → Capacity (params n)

/-- cover, from room -/
def CoverObl : Prop := ∀ n, n₀ ≤ n → Position (params n) → CoverSpec (params n)

/-- balance, from room, capacity and cover (cover gives: every exponent is `≤ N`) -/
def BalanceObl : Prop := ∀ n, n₀ ≤ n → Position (params n) → Capacity (params n) →
  CoverSpec (params n) → BalanceSpec (params n)

end PowerProducts.Coins
