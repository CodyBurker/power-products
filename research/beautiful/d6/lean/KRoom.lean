import Mathlib

/-!
# D6: the room inequalities of K's COINS + CRUMBS + CHANGE (Agent D, adjustment 6, round 2b)

K's construction (`k6/CANDIDATE_COINS.md` §2, `k6/scripts/coins_fc.py`): one slide of triples
`x = a₀ + 2i, y = x + Δ, w = x + y` (`i < T`), three runs of fives directly above the `y`'s with
their `w`'s above the triples' `w`'s and the `d`-run starting at `de = a₀ + 2Δ + 2T + 6F`, the sixes'
V-dominoes `b₀ + 8j` (`b₀ = 2a₀`) and their O-dominoes in the gap of `Δ/2` members below `de`.
The blocking statement (§8) asks for

* (I1) `2a₀ + Δ + 4T + 4F − 4 ≤ 2τ` (the fives' `w`'s below the top of V; TIGHT, slack ≈ N/30);
* (I2) `a₀ + 2Δ + 2T + 8F − 2 < p²` (`d = −1`), else `≤ N − 1` (the `d`'s below the top of O);
* (I3) `8H ≤ Δ` (the sixes fit);
* `Δ ≤ 10K` (small change; here the stronger `Δ + 20 ≤ 10K`, enough for `Δ/10 + 2` coins),
  for any `K` at least the number of coins of the top O-run;
* the offset bound for the crumbs (`≤ 10` crumbs on levels `≤ 9`, so `|torque| ≤ 45N`):
  `45N ≤ T·Δ ≤ Σ|D|`.

Everything is stated for an **arbitrary** parameter record `KParams` with the counts as hypotheses
(`KBase`): the chain ends, a linearised `log₂`, and Lemma C3 in the shape of
`Slide.count_adjusted` with `j = 2` (columns 1 and `p` differ from their heights), i.e.
`|15T − N|, |60F − N|, |120H − N| ≤ O(log N)`. No `sorry`; nothing of the verified development
is imported or changed.
-/

set_option linter.dupNamespace false

namespace PowerProducts.D6.K

/-- the numbers K's layout depends on (`K` = coins available for the change) -/
structure KParams where
  n : ℕ
  σ : ℕ
  τ : ℕ
  T : ℕ
  F : ℕ
  H : ℕ
  p : ℕ
  tl : ℕ
  K : ℕ

namespace KParams
variable (P : KParams)
/-- `d = −1`: the square `(p²)^σ = p^(2σ)` -/
def pl : ℕ := if P.n % 4 = 1 then 1 else 0
/-- the least free member of O -/
def a₀ : ℕ := P.σ + 2 * P.pl
/-- `2T` rounded up to a multiple of 4 -/
def Δ : ℕ := 2 * P.T + 2 * (P.T % 2)
end KParams

/-- chain ends, `log₂ N ≤ 10 + N/1024`, Lemma C3 (`count_adjusted`, `j = 2`) for `T, F, H` -/
structure KBase (P : KParams) : Prop where
  n1024 : 1024 ≤ P.n
  sig : P.σ = 2 * ((2 * P.n / 4 + 1) / 2) + 1
  tau : P.τ + 1 = 2 * ((2 * P.n / 2 + 1) / 2)
  tlN : 1024 * P.tl ≤ 2 * P.n + 10240
  T1 : 15 * P.T ≤ 2 * P.n + 15 * ((P.tl + 2) / 4) + 30
  T2 : 2 * P.n ≤ 15 * P.T + 15 * ((P.tl + 2) / 4) + 45
  F1 : 60 * P.F ≤ 2 * P.n + 60 * (P.tl / 4) + 120
  F2 : 2 * P.n ≤ 60 * P.F + 60 * (P.tl / 4) + 183
  H1 : 120 * P.H ≤ 2 * P.n + 120 * ((P.tl + 5 - 6) / 4) + 240
  H2 : 2 * P.n ≤ 120 * P.H + 120 * ((P.tl + 5 - 6) / 4) + 367

namespace B
variable {P : KParams} (B : KBase P)
include B

/-- linear forms of the facts -/
theorem lin : 1024 ≤ P.n ∧ 1024 * P.tl ≤ 2 * P.n + 10240 ∧
    15 * P.T ≤ 2 * P.n + 4 * P.tl + 38 ∧ 2 * P.n ≤ 15 * P.T + 4 * P.tl + 53 ∧
    60 * P.F ≤ 2 * P.n + 15 * P.tl + 120 ∧ 2 * P.n ≤ 60 * P.F + 15 * P.tl + 183 ∧
    120 * P.H ≤ 2 * P.n + 30 * P.tl + 240 ∧ 2 * P.n ≤ 120 * P.H + 30 * P.tl + 367 := by
  obtain ⟨b1, -, -, b4, t1, t2, f1, f2, h1, h2⟩ := B
  refine ⟨b1, b4, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- the chain ends as linear facts, and `Δ`, `a₀` -/
theorem ends : 2 * P.n < 4 * P.σ ∧ 4 * P.σ ≤ 2 * P.n + 8 ∧ P.τ ≤ P.n ∧ P.n ≤ P.τ + 1 ∧
    P.pl ≤ 1 ∧ P.a₀ = P.σ + 2 * P.pl ∧ 2 * P.T ≤ P.Δ ∧ P.Δ ≤ 2 * P.T + 2 ∧
    (P.pl = 1 → 4 * P.σ = 2 * P.n + 2 ∧ P.τ = P.n) := by
  have hs := B.sig; have ht := B.tau; have hn := B.n1024
  have hp : P.pl = if P.n % 4 = 1 then 1 else 0 := rfl
  have hd : P.Δ = 2 * P.T + 2 * (P.T % 2) := rfl
  have ha : P.a₀ = P.σ + 2 * P.pl := rfl
  split_ifs at hp with h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ha, ?_, ?_, ?_⟩ <;> omega

set_option hygiene false in
local macro "k_base" : tactic => `(tactic| (obtain ⟨_e1, _e2, _e3, _e4, _e5, _e6, _e7, _e8, -⟩ := ends B; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := lin B))

/-- (I1) the fives' `w`'s end below the top of V -/
theorem I1 : 2 * P.a₀ + P.Δ + 4 * P.T + 4 * P.F ≤ 2 * P.τ + 4 := by
  k_base; linarith

/-- (I2), `d ≠ −1`: the `d`'s end below `N` -/
theorem I2 : P.a₀ + 2 * P.Δ + 2 * P.T + 8 * P.F ≤ 2 * P.n + 1 := by
  k_base; linarith

/-- (I3) the sixes fit: `8H ≤ Δ` -/
theorem I3 : 8 * P.H ≤ P.Δ := by
  k_base; linarith

/-- small change, `d ≠ −1`: if the top O-run `[de + 2F, N − 1]` holds at most `4K + 3` members,
then `Δ + 20 ≤ 10K` -/
theorem change (hK : 2 * P.n + 1 ≤ P.a₀ + 2 * P.Δ + 2 * P.T + 8 * P.F + 8 * P.K + 6) :
    P.Δ + 20 ≤ 10 * P.K := by
  k_base; linarith

/-- the offset: `45 N ≤ T·Δ` (ten crumbs on levels `≤ 9`) for `n ≥ 3072` -/
theorem offset (h : 3072 ≤ P.n) : 45 * (2 * P.n) ≤ P.T * P.Δ := by
  obtain ⟨-, -, -, -, -, -, e7, -, -⟩ := ends B
  obtain ⟨-, b2, b3, b4, -, -, -, -⟩ := lin B
  have hT : 400 ≤ P.T := by linarith
  have h1 : P.T * 800 ≤ P.T * P.Δ := Nat.mul_le_mul_left _ (by linarith)
  linarith

end B

/-- the square (`n ≡ 1 mod 4`): `p` odd with `p² < N < (p+2)²`, `32p ≤ n` -/
structure KSq (P : KParams) : Prop extends KBase P where
  hpl : P.pl = 1
  pp1 : P.p * P.p < 2 * P.n
  pp2 : 2 * P.n < P.p * P.p + 4 * P.p + 4
  p32 : 32 * P.p ≤ P.n

namespace Q
variable {P : KParams} (B : KSq P)
include B

/-- (I2), `d = −1`: the `d`'s end below the square, `a₀ + 2Δ + 2T + 8F − 2 < p²` -/
theorem I2 : P.a₀ + 2 * P.Δ + 2 * P.T + 8 * P.F ≤ P.p * P.p + 1 := by
  obtain ⟨_e1, _e2, _e3, _e4, _e5, _e6, _e7, _e8, -⟩ := K.B.ends B.toKBase
  obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := K.B.lin B.toKBase
  have := B.pp2; have := B.p32
  generalize P.p * P.p = q at *
  linarith

/-- small change, `d = −1` (`n ≥ 1536`): the top O-run below the square is `[de + 2F, p² − 2]` -/
theorem change (h : 1536 ≤ P.n)
    (hK : P.p * P.p ≤ P.a₀ + 2 * P.Δ + 2 * P.T + 8 * P.F + 8 * P.K + 6) :
    P.Δ + 20 ≤ 10 * P.K := by
  obtain ⟨_e1, _e2, _e3, _e4, _e5, _e6, _e7, _e8, -⟩ := K.B.ends B.toKBase
  obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := K.B.lin B.toKBase
  have := B.pp2; have := B.p32
  generalize P.p * P.p = q at *
  linarith

/-- the square's base is an exponent of O: `N/4 < p²`, and column `p` has `≥ 4` cells -/
theorem sq_ok : 2 * P.n < 4 * (P.p * P.p) ∧ 8 * P.p ≤ 2 * P.n := by
  have := B.pp2; have := B.p32; have := B.n1024
  constructor
  · generalize P.p * P.p = q at *; linarith
  · linarith

end Q

/-- **K's room, `d ≠ −1`** (n ≥ 1024): I1, I2, I3. -/
theorem k_room {P : KParams} (B : KBase P) :
    2 * P.a₀ + P.Δ + 4 * P.T + 4 * P.F ≤ 2 * P.τ + 4 ∧
    P.a₀ + 2 * P.Δ + 2 * P.T + 8 * P.F ≤ 2 * P.n + 1 ∧ 8 * P.H ≤ P.Δ :=
  ⟨K.B.I1 B, K.B.I2 B, K.B.I3 B⟩

/-- **K's room, `d = −1`** (n ≥ 1024): I1, I2 below `p²`, I3, the square's base. -/
theorem k_room_sq {P : KParams} (B : KSq P) :
    2 * P.a₀ + P.Δ + 4 * P.T + 4 * P.F ≤ 2 * P.τ + 4 ∧
    P.a₀ + 2 * P.Δ + 2 * P.T + 8 * P.F ≤ P.p * P.p + 1 ∧ 8 * P.H ≤ P.Δ ∧
    2 * P.n < 4 * (P.p * P.p) :=
  ⟨K.B.I1 B.toKBase, Q.I2 B, K.B.I3 B.toKBase, (Q.sq_ok B).1⟩

end PowerProducts.D6.K

#print axioms PowerProducts.D6.K.k_room
#print axioms PowerProducts.D6.K.k_room_sq
#print axioms PowerProducts.D6.K.B.change
#print axioms PowerProducts.D6.K.Q.change
#print axioms PowerProducts.D6.K.B.offset
