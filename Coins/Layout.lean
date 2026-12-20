import FC.Crumbs
import FC.Shed
import LN.Chains
import LN.Families

/-!
# Coins — the layout of "coins, crumbs, change" (Agent K's design B; Lean: agent LF)

Definitions only (all executable). The construction is §2 of
`research/beautiful/k6/CANDIDATE_COINS.md` (branch `exp/adj6-k-coins`); `scripts/coins_fc.py`
there (default mode `--pair`) is its specification. `N = 2n`; the exponents are the two ladders
`O` (odd numbers in `(N/4, N]`, bottom `σ`) and `V` (doubles of the odd numbers in `(N/4, N/2]`,
bottom `2σ`, top `2τ`).

* **Count.** `d = +1` (`up`): `2^t` is a crumb. `d = −1` (`dn`): the square `(p²)^σ = p^(2σ)`,
  `p² =` the largest odd square below `N` (`root`); it takes `σ`, `2σ`, `p²` and the cell `p`.
* **Demand.** `T`, `F`, `H` = the numbers of columns `m ≥ 3` with usable height `3`, `1`, `2`
  (mod 4) (`FC.use3`, `FC.cols3`).
* **Three families** (`a₀`, `b₀ = 2a₀` = the least free members of `O`, `V`;
  `Δ = 2T` rounded up to a multiple of 4):
  * triples `xᵢ + yᵢ = wᵢ`: `xᵢ = a₀ + 2i`, `yᵢ = xᵢ + Δ`, `wᵢ = b₀ + Δ + 4i` (`i < T`);
  * fives `aᵢ + bᵢ + cᵢ = dᵢ + wᵢ`: three runs of length `F` from `E = a₀ + Δ + 2T` (directly
    above the `y`), the `w` from `om = b₀ + Δ + 4T` (directly above the triples' `w`), the `d`
    from `de = E + 6F + Δ`;
  * sixes: the V-domino `{b₀ + 8j, +4}` against the O-dominoes `{X − 4j, +2}`,
    `{X − 4H − 4j, +2}`, `X = de − 4` (`j < H`).
* **Free runs.** `O`: the gap between the `x` and the `y` (`T mod 2` members), the gap between the
  `c` and the sixes (`Δ/2 − 4H` members), the top (cut in two by `p²` when `d = −1`).
  `V`: between the sixes and the `w` (`(Δ − 8H)/4` members), the top.
* **Coins, crumbs.** Every free run is cut from the bottom into dominoes and a top (`FC/Shed`):
  the O-dominoes of one run pair up into coins (`apO`, the bank), the remaining ones (`left2`,
  at most one per run) and all V-dominoes (`dom4`) pair up into quads, the odd ones out and the
  tops are crumbs (`FC.crumbsOf Os Vs 0`). The crumbs go to column 1, the largest on the cell 1.
* **Parity.** If the total torque is odd, the last triple is taken in the order `(w, x, y)`
  (`switch`). The signs are found by the greedy scale of the frame theorem
  (`FC.solution_of_crumbs_unsorted`), with the crumbs' torque as an offset.

Differences from `coins_fc.py` (none changes a rule of §2): the V-dominoes are paired along the
whole ladder (K: inside a run first; the same quads unless the lower V-run has an odd number of
dominoes); blocks are taken in the frame's orders (`pairBlock`), so a V-coin has torque 16, not 0;
adjacent free runs are not merged (only matters when a family is empty); the signs come from the
greedy scale, not from notes and change.
-/

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-- the largest odd `p` with `p² < N` -/
def root (N : ℕ) : ℕ := if Nat.sqrt (N - 1) % 2 = 1 then Nat.sqrt (N - 1) else Nat.sqrt (N - 1) - 1

/-- the five `a + b + c = d + w` in the order `a+, d−, b+, w−, c+` -/
def fiveB (a b c d w : ℕ) : Block := [(a, true), (d, false), (b, true), (w, false), (c, true)]

/-- the six: the V-domino `{w, w+4}` against the O-dominoes `{x, x+2}`, `{y, y+2}` -/
def sixB (w x y : ℕ) : Block :=
  [(w, false), (w + 4, true), (x + 2, false), (x, true), (y + 2, false), (y, true)]

/-- the parameters of the layout -/
structure Params where
  n : ℕ
  /-- the least member of `O` -/
  σ : ℕ
  /-- half the largest member of `V` -/
  τ : ℕ
  /-- the root of the square -/
  p : ℕ
  /-- the numbers of triples, fives, sixes -/
  T : ℕ
  F : ℕ
  H : ℕ

/-- the parameters for `n` -/
def params (n : ℕ) : Params :=
  let p := root (2 * n)
  { n := n, σ := sigma (2 * n), τ := tau (2 * n), p := p,
    T := classCount (use3 n p) (cols3 (2 * n)) 3,
    F := classCount (use3 n p) (cols3 (2 * n)) 1,
    H := classCount (use3 n p) (cols3 (2 * n)) 2 }

namespace Params

variable (P : Params)

def N : ℕ := 2 * P.n
def dn : ℕ := FC.dn P.n
def up : ℕ := FC.up P.n

/-- the least free member of `O` (`σ` belongs to the square when `d = −1`) -/
def a0 : ℕ := P.σ + 2 * P.dn
/-- the least free member of `V` -/
def b0 : ℕ := 2 * P.a0
/-- the torque of a triple: `2T` rounded up to a multiple of 4 -/
def Δ : ℕ := 4 * ((P.T + 1) / 2)
/-- the bottom of the fives' `a` -/
def E : ℕ := P.a0 + P.Δ + 2 * P.T
/-- the bottom of the fives' `w` -/
def om : ℕ := P.b0 + P.Δ + 4 * P.T
/-- the bottom of the fives' `d` -/
def de : ℕ := P.E + 6 * P.F + P.Δ
/-- one step above the last member of the lower top run of `O` -/
def top : ℕ := if P.dn = 1 then P.p ^ 2 else P.N + 1

def x (i : ℕ) : ℕ := P.a0 + 2 * i
def y (i : ℕ) : ℕ := P.a0 + P.Δ + 2 * i

/-- the triple `xᵢ + yᵢ = wᵢ` in the order `x+, w−, y+` (torque `Δ`) -/
def tri (i : ℕ) : Block := tripleBlock (P.x i) (P.y i)
/-- the same triple in the order `w−, x+, y+` (torque `x + 2y`, odd) -/
def triOdd (i : ℕ) : Block := tripleBlock' (P.y i) (P.x i)

def five (i : ℕ) : Block :=
  fiveB (P.E + 2 * i) (P.E + 2 * P.F + 2 * i) (P.E + 4 * P.F + 2 * i) (P.de + 2 * i) (P.om + 4 * i)

def six (j : ℕ) : Block := sixB (P.b0 + 8 * j) (P.de - 4 - 4 * j) (P.de - 4 - 4 * P.H - 4 * j)

def triples : List Block := (List.range P.T).map P.tri
def T5 : List Block := (List.range P.F).map P.five
def T6 : List Block := (List.range P.H).map P.six

/-- the free runs of `O`, as (bottom, number of members) -/
def Os : List (ℕ × ℕ) :=
  [(P.a0 + 2 * P.T, P.Δ / 2 - P.T), (P.E + 6 * P.F, P.Δ / 2 - 4 * P.H),
    (P.de + 2 * P.F, (P.top - (P.de + 2 * P.F)) / 2)] ++
  (if P.dn = 1 then [(P.p ^ 2 + 2, (P.N + 1 - (P.p ^ 2 + 2)) / 2)] else [])

/-- the free runs of `V` -/
def Vs : List (ℕ × ℕ) :=
  [(P.b0 + 8 * P.H, (P.Δ - 8 * P.H) / 4), (P.om + 4 * P.F, (2 * P.τ + 4 - (P.om + 4 * P.F)) / 4)]

/-- the coins (bank): bottoms of the AP quads `{x, x+2, x+4, x+6}` -/
def bank : List ℕ := apO P.Os
def Qa : List Block := P.bank.map apBlock

/-- the domino quads: the V-dominoes in pairs, the leftover O-dominoes in pairs -/
def dquads : List Block := pairUp 4 (dom4 P.Vs) ++ pairUp 2 (left2 P.Os)

/-- the quads of the frame -/
def Q : List Block := P.dquads ++ P.Qa

/-- the crumbs as they arise: tops of runs, odd dominoes, `2^t` -/
def crRaw : List ℕ :=
  crumbsOf P.Os P.Vs 0 ++ (if P.up = 1 then [2 ^ Nat.log 2 P.N] else [])

/-- the crumbs in the order of their cells `1, 2, 4, …`: the largest first -/
def cr : List ℕ := P.crRaw.mergeSort (fun a b => decide (b ≤ a))

/-- everything on the scale except the triples -/
def core : List Block := P.T5 ++ P.T6 ++ P.dquads

/-- the parity switch: the total torque with all triples in the order `x, w, y` is odd -/
def switch : Bool :=
  decide ((((P.triples ++ P.core).map (wsum 0)).sum + (torque P.cr : ℤ)) % 2 ≠ 0)

/-- the `i`-th triple; the last one in the order `(w, x, y)` when `sw` -/
def triS (sw : Bool) (i : ℕ) : Block := if sw = true ∧ i + 1 = P.T then P.triOdd i else P.tri i

/-- the triples; the last one in the order `(w, x, y)` when the parity asks for it -/
def T3 : List Block := (List.range P.T).map (P.triS P.switch)

/-- the blocks on the scale -/
def Fl : List Block := P.T3 ++ P.core

/-- the bound for the torques on the scale -/
def M : ℤ := 6 * P.N

end Params

end PowerProducts.Coins
