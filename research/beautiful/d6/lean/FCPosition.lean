import Mathlib

/-!
# D6: the position fields of the FREE COLUMN layout (Agent D, adjustment 6, round 2)

Agent C's free-column rules (`c6/scripts/build_fc.py`) place, on the O chain,
`A-run s [σ, σ+2a−2] | slide s' | R1 | slide b' [τ+2, τ+2c] | R23 | fold b from bLow = 3σ+2a−2 |
fives' b+4 up to 3σ+4a | R4 [3σ+4a+2, N−1]`, with `c = |S| − m − 2·pl`, `a = m − c`
(`pl = [n ≡ 1 mod 4]`, the plain square `(p²)^n = p^(2n)`), and `m, F, H` counted over the columns
`k ≥ 3` (column `p` one cell short when `pl = 1`).  `d6/scripts/fc_fields.py` checks that the
fields below decide the builder's success exactly up to the bank (0 mismatches, `n = 3..8000`).

Everything here is stated for an **arbitrary** parameter record `FCParams` and a hypothesis
structure `FCBase` holding the chain ends, a linearised `log₂`, and the count bounds in the form of
Lemma C3 (`Slide.count_adjusted` with `j = 2`: columns 1 and `p` differ from their heights).
No `sorry`; nothing of the verified development is imported or changed.
-/

namespace PowerProducts.D6.FC

/-- the numbers the free-column layout depends on -/
structure FCParams where
  n : ℕ
  σ : ℕ
  τ : ℕ
  m : ℕ
  F : ℕ
  H : ℕ
  p : ℕ
  tl : ℕ

namespace FCParams
variable (P : FCParams)
/-- `|S|`, the odd numbers in `[σ, τ]` -/
def S : ℕ := (P.τ - P.σ) / 2 + 1
/-- the plain square exists (`d = −1`) -/
def pl : ℕ := if P.n % 4 = 1 then 1 else 0
/-- the slide run -/
def c : ℕ := P.S - (P.m + 2 * P.pl)
/-- the A-run (folds and fives) -/
def a : ℕ := P.m - P.c
end FCParams

/-- the facts used: chain ends, `log₂ N ≤ 10 + N/1024`, Lemma C3 with `j = 2` -/
structure FCBase (P : FCParams) : Prop where
  n512 : 512 ≤ P.n
  sig : P.σ = 2 * ((2 * P.n / 4 + 1) / 2) + 1
  tau : P.τ + 1 = 2 * ((2 * P.n / 2 + 1) / 2)
  tlN : 1024 * P.tl ≤ 2 * P.n + 10240
  F1 : 60 * P.F ≤ 2 * P.n + 60 * (P.tl / 4) + 120
  F2 : 2 * P.n ≤ 60 * P.F + 60 * (P.tl / 4) + 183
  H1 : 120 * P.H + 120 ≤ 2 * P.n + 120 * ((P.tl + 3) / 4) + 240
  H2 : 2 * P.n + 120 ≤ 120 * P.H + 120 * ((P.tl + 3) / 4) + 367
  m1 : 12 * P.m ≤ 2 * P.n + 12 * (P.tl / 4 + (P.tl + 2) / 4) + 24
  m2 : 2 * P.n ≤ 12 * P.m + 12 * (P.tl / 4 + (P.tl + 2) / 4) + 48

namespace B
variable {P : FCParams} (B : FCBase P)
include B

/-- the counts, linear in `tl` -/
theorem lin : 512 ≤ P.n ∧ 1024 * P.tl ≤ 2 * P.n + 10240 ∧
    60 * P.F ≤ 2 * P.n + 15 * P.tl + 120 ∧ 2 * P.n ≤ 60 * P.F + 15 * P.tl + 183 ∧
    120 * P.H ≤ 2 * P.n + 30 * P.tl + 210 ∧ 2 * P.n ≤ 120 * P.H + 30 * P.tl + 337 ∧
    12 * P.m ≤ 2 * P.n + 6 * P.tl + 30 ∧ 2 * P.n ≤ 12 * P.m + 6 * P.tl + 54 := by
  obtain ⟨b1, -, -, b4, b5, b6, b7, b8, b9, b10⟩ := B
  refine ⟨b1, b4, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- the chain ends and `|S|` as linear facts (`−3 ≤ n − 4|S| ≤ 2`) -/
theorem ends : 2 * P.n < 4 * P.σ ∧ 4 * P.σ ≤ 2 * P.n + 8 ∧ P.τ ≤ P.n ∧ P.n ≤ P.τ + 1 ∧
    P.σ % 2 = 1 ∧ P.τ % 2 = 1 ∧ P.σ + 2 ≤ P.τ ∧ 2 * P.S + P.σ = P.τ + 2 ∧ P.pl ≤ 1 ∧
    (P.pl = 1 → P.n % 4 = 1) ∧ (P.pl = 1 → 4 * P.S = P.n + 3) ∧
    4 * P.S ≤ P.n + 3 ∧ P.n ≤ 4 * P.S + 2 := by
  have hs := B.sig; have ht := B.tau; have hn := B.n512
  have hS : P.S = (P.τ - P.σ) / 2 + 1 := rfl
  have hp : P.pl = if P.n % 4 = 1 then 1 else 0 := rfl
  split_ifs at hp with h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `c + m + 2·pl = |S|` and `a + c = m` (no truncation) -/
theorem honest : P.c + P.m + 2 * P.pl = P.S ∧ P.a + P.c = P.m := by
  obtain ⟨e1, e2, e3, e4, -, -, -, -, e9, -, -, e12, e13⟩ := ends B
  obtain ⟨b1, b2, -, -, -, -, b7, b8⟩ := lin B
  have k1 : P.m + 2 * P.pl ≤ P.S := by linarith
  have hc : P.c = P.S - (P.m + 2 * P.pl) := rfl
  have hc' : P.c + P.m + 2 * P.pl = P.S := by clear * - k1 hc; omega
  have k2 : P.c ≤ P.m := by linarith
  have ha : P.a = P.m - P.c := rfl
  clear * - hc' k2 ha
  omega

set_option hygiene false in
local macro "fc_base" : tactic => `(tactic| (obtain ⟨_e1, _e2, _e3, _e4, -, -, -, _e8, _e9, -, -, _e12, _e13⟩ := ends B; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := lin B; obtain ⟨_h1, _h2⟩ := honest B))

/-- `c ≥ 1`: the slide run is not empty -/
theorem c_pos : 1 ≤ P.c := by fc_base; linarith

/-- `a ≥ F + 1`: a fold triple besides the fives (for the parity switch) -/
theorem a_F : P.F + 1 ≤ P.a := by fc_base; linarith

/-- R23 ≥ 0: the slide's top b' = τ + 2c lies below the fold's lowest b = 3σ + 2a − 2 -/
theorem r23 : P.τ + 2 * P.c + 4 ≤ 3 * P.σ + 2 * P.a := by fc_base; linarith

/-- R4 ≥ 0: the fives' top b + 4 = 3σ + 4a is an exponent (< N) -/
theorem r4 : 3 * P.σ + 4 * P.a + 1 ≤ 2 * P.n := by fc_base; linarith

/-- the sixes' V-dominoes in W (|W| = c + pl) -/
theorem w6 : 2 * P.H ≤ P.c + P.pl := by fc_base; linarith

/-- the sixes' O-blocks in R23 when there is no square: |R23| ≥ 4H -/
theorem six : P.τ + 2 * P.c + 4 + 8 * P.H ≤ 3 * P.σ + 2 * P.a := by fc_base; linarith

end B

/-- the extra facts for the plain square (`n ≡ 1 mod 4`): `p² ≤ 3n/2 < (p+2)²`, `32p ≤ n`, `n ≡ 1 (mod 4)` -/
structure FCSq (P : FCParams) : Prop extends FCBase P where
  n2688 : 2688 ≤ P.n
  hpl : P.pl = 1
  tl12 : 8192 * P.tl ≤ 2 * P.n + 98304
  pp1 : 2 * (P.p * P.p) ≤ 3 * P.n
  pp2 : 3 * P.n < 2 * (P.p * P.p) + 8 * P.p + 8
  p32 : 32 * P.p ≤ P.n

namespace Q
variable {P : FCParams} (B : FCSq P)
include B

/-- the square's base lies above the slide's b': τ + 2c + 2 ≤ p² -/
theorem sq_lo : P.τ + 2 * P.c + 2 ≤ P.p * P.p := by
  obtain ⟨_e1, _e2, _e3, _e4, -, -, -, _e8, _e9, -, -, _e12, _e13⟩ := FC.B.ends B.toFCBase
  obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := FC.B.lin B.toFCBase
  obtain ⟨_h1, _h2⟩ := FC.B.honest B.toFCBase
  have := B.pp2; have := B.p32; have := B.n2688
  generalize P.p * P.p = q at *
  linarith

/-- the sixes' O-blocks fit between the square and the fold: p² + 8H + 4 ≤ 3σ + 2a -/
theorem sq_hi : P.p * P.p + 8 * P.H + 4 ≤ 3 * P.σ + 2 * P.a := by
  obtain ⟨_e1, _e2, _e3, _e4, -, -, -, _e8, _e9, -, -, _e12, _e13⟩ := FC.B.ends B.toFCBase
  obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := FC.B.lin B.toFCBase
  obtain ⟨_h1, _h2⟩ := FC.B.honest B.toFCBase
  have := B.pp1; have := B.tl12; have := B.n2688; have := B.hpl
  generalize P.p * P.p = q at *
  linarith

/-- the square's base is an exponent: N < 4p² -/
theorem sq_big : 2 * P.n < 4 * (P.p * P.p) := by
  have := B.pp2; have := B.p32; have := B.n2688
  generalize P.p * P.p = q at *
  linarith

end Q

/-- **The position fields of the free-column layout.**  Linear fields for every parameter record
satisfying `FCBase` (`n ≥ 512`); the square's three fields under `FCSq` (`n ≥ 2688`). -/
theorem fc_position {P : FCParams} (B : FCBase P) :
    P.c + P.m + 2 * P.pl = P.S ∧ P.a + P.c = P.m ∧ 1 ≤ P.c ∧ P.F + 1 ≤ P.a ∧
    P.τ + 2 * P.c + 4 ≤ 3 * P.σ + 2 * P.a ∧ 3 * P.σ + 4 * P.a + 1 ≤ 2 * P.n ∧
    2 * P.H ≤ P.c + P.pl ∧ P.τ + 2 * P.c + 4 + 8 * P.H ≤ 3 * P.σ + 2 * P.a :=
  ⟨(FC.B.honest B).1, (FC.B.honest B).2, FC.B.c_pos B, FC.B.a_F B, FC.B.r23 B, FC.B.r4 B,
    FC.B.w6 B, FC.B.six B⟩

theorem fc_square {P : FCParams} (B : FCSq P) :
    P.τ + 2 * P.c + 2 ≤ P.p * P.p ∧ P.p * P.p + 8 * P.H + 4 ≤ 3 * P.σ + 2 * P.a ∧
    2 * P.n < 4 * (P.p * P.p) :=
  ⟨Q.sq_lo B, Q.sq_hi B, Q.sq_big B⟩

end PowerProducts.D6.FC

#print axioms PowerProducts.D6.FC.fc_position
#print axioms PowerProducts.D6.FC.fc_square
