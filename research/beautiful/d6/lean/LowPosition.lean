import Free6.Position

/-!
# D6: the linear position fields of Free Sixes hold from n = 664 on (Agent D, adjustment 6)

The Lean proof of `Free6.position_obl6` works for `n ≥ 4096` (`Slide.PosBase`). Its count input,
`Slide.params_counts` (Lemma C3), holds for **every** `n`. This file shows that the six linear
fields of `Position6` (`c_pos`, `F_lt_a`, `r23`, `room`, `r4`, `w`) follow from the same count
bounds already for `n ≥ 664`: the threshold 4096 comes from the linearisation
`tl ≤ 12 + N/8192` of `log₂ N`, not from the construction. Here `tl ≤ 10 + N/1024` is used.

Nothing of the verified development is changed; LC's lemmas are re-proved for a weaker base
`WBase` (no `p` facts, `664 ≤ n`).
-/

namespace PowerProducts.D6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

/-- `log₂ N ≤ 10 + N/1024` -/
theorem log_sub10 (N : ℕ) : 1024 * (Nat.log 2 N - 10) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have key : ∀ L, 1024 * (L - 10) ≤ 2 ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ]
      rcases Nat.lt_or_ge L 11 with h | h
      · rcases Nat.lt_or_ge L 10 with h' | h'
        · rw [show L + 1 - 10 = 0 by omega]; simp
        · have : L = 10 := by omega
          subst this; norm_num
      · have : 2 ^ 11 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
        omega
  exact (key _).trans (Nat.pow_log_le_self 2 hN.ne')

/-- the facts used below: chain ends, `log₂`, Lemma C3 (as in `Slide.PosBase`, without `p`) -/
structure WBase (P : Params) : Prop where
  n664 : 664 ≤ P.n
  sig : P.σ = 2 * ((2 * P.n / 4 + 1) / 2) + 1
  tau : P.τ + 1 = 2 * ((2 * P.n / 2 + 1) / 2)
  tlN : 1024 * P.tl ≤ 2 * P.n + 10240
  F1 : 60 * P.F ≤ 2 * P.n + 60 * (P.tl / 4) + 120
  F2 : 2 * P.n ≤ 60 * P.F + 60 * (P.tl / 4) + 183
  H1 : 120 * P.H + 120 ≤ 2 * P.n + 120 * ((P.tl + 3) / 4) + 240
  H2 : 2 * P.n + 120 ≤ 120 * P.H + 120 * ((P.tl + 3) / 4) + 367
  m1 : 12 * P.m ≤ 2 * P.n + 12 * (P.tl / 4 + (P.tl + 2) / 4) + 24
  m2 : 2 * P.n ≤ 12 * P.m + 12 * (P.tl / 4 + (P.tl + 2) / 4) + 48

theorem wbase_params (n : ℕ) (hn : 664 ≤ n) : WBase (params n) := by
  have hc := params_counts n
  have hl2 := log_sub10 (2 * n)
  have e1 : (Nat.log 2 (2 * n) + 5 - 6) / 4 + 1 = (Nat.log 2 (2 * n) + 3) / 4 := by
    have : 10 ≤ Nat.log 2 (2 * n) :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
    omega
  have htl : (params n).tl = Nat.log 2 (2 * n) := rfl
  have hpn : (params n).n = n := rfl
  have hτ : (params n).τ = 2 * ((2 * n / 2 + 1) / 2) - 1 := rfl
  constructor <;> simp only [htl, hpn] <;> first | rfl | omega

namespace W
variable {P : Params} (B : WBase P)
include B

theorem lite : 2 * P.n < 4 * P.σ ∧ 4 * P.σ ≤ 2 * P.n + 8 ∧ P.τ ≤ P.n ∧ P.n ≤ P.τ + 1 ∧
    P.ε ≤ 1 ∧ P.ι ≤ 1 ∧ P.θ ≤ 1 ∧ P.zv ≤ 1 ∧ P.h ≤ 1 := by
  have hs := B.sig; have ht := B.tau; have hn := B.n664
  have hh : P.h = (P.S + P.m + P.ι) % 2 := rfl
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩
  · unfold Params.ε; split_ifs <;> omega
  · unfold Params.ι; split_ifs <;> omega
  · unfold Params.θ; split_ifs <;> omega
  · unfold Params.zv; split_ifs <;> omega

theorem par : P.σ % 2 = 1 ∧ P.τ % 2 = 1 := by
  have hs := B.sig; have ht := B.tau; have hn := B.n664
  omega

/-- the counts, linear in `tl`, and `tl ≤ 10 + N/1024` -/
theorem lin : 664 ≤ P.n ∧ 1024 * P.tl ≤ 2 * P.n + 10240 ∧
    60 * P.F ≤ 2 * P.n + 15 * P.tl + 120 ∧ 2 * P.n ≤ 60 * P.F + 15 * P.tl + 183 ∧
    120 * P.H ≤ 2 * P.n + 30 * P.tl + 210 ∧ 2 * P.n ≤ 120 * P.H + 30 * P.tl + 337 ∧
    12 * P.m ≤ 2 * P.n + 6 * P.tl + 30 ∧ 2 * P.n ≤ 12 * P.m + 6 * P.tl + 54 := by
  obtain ⟨b1, -, -, b4, b5, b6, b7, b8, b9, b10⟩ := B
  refine ⟨b1, b4, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option hygiene false in
local macro "w_base" : tactic => `(tactic| (obtain ⟨_l1, _l2, _l3, _l4, _l5, _l6, _l7, _l8, _l10⟩ := lite B; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := lin B))

theorem honest_S : P.σ + 2 ≤ P.τ ∧ 2 * P.S + P.σ = P.τ + 2 := by
  have : P.S = (P.τ - P.σ) / 2 + 1 := rfl
  have := par B; have := lite B; have := B.n664
  omega

theorem honest_c : P.c + P.m + P.ε + P.h + P.ι = P.S := by
  have key : P.m + P.ε + P.h + P.ι ≤ P.S := by
    have := (honest_S B).2
    w_base; linarith
  have : P.c = P.S - (P.m + P.ε + P.h + P.ι) := rfl
  omega

theorem honest_a : P.a + P.ι + P.c = P.m := by
  have key : P.ι + P.c ≤ P.m := by
    have := (honest_S B).2; have := honest_c B
    w_base; linarith
  have : P.a = P.m - P.ι - P.c := rfl
  omega

/-- the linear equations of the layout used below -/
theorem clean : 2 * P.S + P.σ = P.τ + 2 ∧ P.c + P.m + P.ε + P.h + P.ι = P.S ∧
    P.a + P.ι + P.c = P.m ∧ P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε ∧
    P.bLow + 2 = 3 * P.σ + 2 * P.a ∧ P.cB0 = P.τ + 2 + 2 * P.h ∧
    P.r4Start = 3 * P.σ + 4 * P.a + 2 := by
  have h1 := honest_S B; have h2 := honest_c B; have h3 := honest_a B
  have hσ2 := (lite B).1; have hn := B.n664
  have : P.bLow = 3 * P.σ + 2 * P.a - 2 := rfl
  exact ⟨h1.2, h2, h3, rfl, by omega, rfl, rfl⟩

set_option hygiene false in
local macro "w_cbase" : tactic => `(tactic| (obtain ⟨_c1, _c2, _c3, _c4, _c5, _c6, _c7⟩ := clean B; w_base))

theorem c_pos : 1 ≤ P.c := by w_cbase; linarith

theorem F_lt_a : P.F + 1 ≤ P.a := by w_cbase; linarith

theorem r23 : Free6.r23Start P + 1 ≤ P.x0 := by
  have e : Free6.r23Start P = P.cB0 + 2 * P.c := rfl
  w_cbase; linarith

theorem room : P.x0 + 7 ≤ P.bLow := by w_cbase; linarith

theorem r4 : P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ := by
  have : P.r4Start + 2 * P.θ ≤ 2 * P.n + 1 := by w_cbase; linarith
  omega

theorem w : 2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι := by w_cbase; linarith

end W

/-- **The six linear fields of `Position6` hold for every `n ≥ 664`** (Lean proves them, with
the square, pairs and blocks fields, only for `n ≥ 4096` in `Free6.position_obl6`). -/
theorem linear_fields (n : ℕ) (hn : 664 ≤ n) :
    let P := params n
    1 ≤ P.c ∧ P.F + 1 ≤ P.a ∧ Free6.r23Start P + 1 ≤ P.x0 ∧ P.x0 + 7 ≤ P.bLow ∧
      P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ ∧ 2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι := by
  have B := wbase_params n hn
  exact ⟨W.c_pos B, W.F_lt_a B, W.r23 B, W.room B, W.r4 B, W.w B⟩

/-! ## The whole of `Position6` and `BankSpec6` from a lower threshold `n₁`

The square field needs the root `p` (`31 ≤ p`, `n < p² + 4p + 4`); the pairs, blocks and bank
fields need the honest lengths of R23 and R4. -/

/-- the lower threshold tried for the full position and bank layers -/
def n₁ : ℕ := 2048

structure XBase (P : Params) : Prop extends WBase P where
  nx : n₁ ≤ P.n
  podd : P.p % 2 = 1
  p31 : 31 ≤ P.p
  p31n : 31 * P.p ≤ P.n
  pp1 : P.p * P.p ≤ P.n
  pp2 : P.n < P.p * P.p + 4 * P.p + 4
  tl12 : 8192 * P.tl ≤ 2 * P.n + 98304

theorem xbase_params (n : ℕ) (hn : n₁ ≤ n) : XBase (params n) := by
  unfold n₁ at hn
  obtain ⟨h1, h2, h3⟩ := sqp_spec n (by omega)
  have h3' : n < sqp n * sqp n + 4 * sqp n + 4 := by nlinarith
  have h31 : 31 ≤ sqp n := by
    by_contra hc
    have : sqp n + 2 ≤ 31 := by omega
    have : (sqp n + 2) * (sqp n + 2) ≤ 31 * 31 := Nat.mul_le_mul this this
    omega
  have h31n : 31 * sqp n ≤ n := (Nat.mul_le_mul_right _ h31).trans h2
  have hl := log_sub12 (2 * n)
  exact ⟨wbase_params n (by omega), show 2048 ≤ n by omega, h1, h31, h31n, h2, h3',
    show 8192 * Nat.log 2 (2 * n) ≤ 2 * n + 98304 by omega⟩

namespace X
variable {P : Params} (B : XBase P)
include B

set_option hygiene false in
local macro "x_all" : tactic => `(tactic| (obtain ⟨_c1, _c2, _c3, _c4, _c5, _c6, _c7⟩ := W.clean B.toWBase; obtain ⟨_l1, _l2, _l3, _l4, _l5, _l6, _l7, _l8, _l10⟩ := W.lite B.toWBase; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8⟩ := W.lin B.toWBase; have _n1 := B.nx; unfold n₁ at _n1))

/-- the square lies in R1: `r1Start ≤ p²` -/
theorem sq : P.r1Start ≤ P.sq := by
  have e1 : P.r1Start = P.cS0 + 2 * P.c := rfl
  have e2 : P.cS0 = P.σ + 2 * P.a + 2 * P.ε := rfl
  have e3 : P.sq = P.p * P.p := rfl
  have h1 := B.p31n; have h2 := B.pp2; have h3 := B.nx; unfold n₁ at h3
  obtain ⟨-, -, c3, -⟩ := W.clean B.toWBase
  obtain ⟨-, l2, -, -, l5, -⟩ := W.lite B.toWBase
  obtain ⟨-, b2, -, -, -, -, b7, -⟩ := W.lin B.toWBase
  rw [e1, e2, e3]
  linarith only [h1, h2, h3, c3, l2, l5, b2, b7]

/-- the honest lengths of R23 and R4, and `κ = 4(c + h + ι)` -/
theorem honest : Free6.r23Start P + 2 * Free6.r23Len P = P.bLow ∧
    P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 ∧
    P.cB0 = P.cS0 + 4 * (P.c + P.h + P.ι) := by
  have h1 := W.r23 B.toWBase; have h2 := W.room B.toWBase
  have h4 := W.r4 B.toWBase
  have hp := W.par B.toWBase
  have hθ := (W.lite B.toWBase).2.2.2.2.2.2.1
  have hn := B.nx; unfold n₁ at hn
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := W.clean B.toWBase
  have d1 : Free6.r23Start P = P.cB0 + 2 * P.c := rfl
  have d2 : Free6.r23Len P = (P.bLow - Free6.r23Start P) / 2 := rfl
  have d3 : P.r4Len = (2 * P.n + 1 - 2 * P.θ - P.r4Start) / 2 := rfl
  have d4 : P.cS0 = P.σ + 2 * P.a + 2 * P.ε := rfl
  refine ⟨?_, ?_, ?_⟩
  · clear h4 hθ c7 d3 d4 c1 c2 hn; omega
  · clear h1 h2 d1 d2 d4 c6 c4; omega
  · clear h1 h2 h4 hθ d1 d2 d3 hn; omega

/-- the AP blocks of R23 and R4 suffice for the re-cuts, the sixes and a bank of reach `≥ κ` -/
theorem core : 4 * (P.c + P.h + P.ι) + 20 + 5 * (P.F + P.H) + 10 * P.H ≤
    10 * (Free6.r23Len P / 2 / 2 + P.r4Len / 2 / 2) := by
  have e1 : 4 * (Free6.r23Len P / 2 / 2) + 3 ≥ Free6.r23Len P := by omega
  have e3 : 4 * (P.r4Len / 2 / 2) + 3 ≥ P.r4Len := by omega
  obtain ⟨h1, h3, -⟩ := honest B
  have d1 : Free6.r23Start P = P.cB0 + 2 * P.c := rfl
  have t12 := B.tl12
  x_all; linarith

theorem pairs : P.F + P.H ≤ (Free6.pairs4 P).length + 2 * (Free6.apA P).length := by
  have ha := Free6.apA_length_ge (P := P); have hk := core B; omega

theorem blocks : Free6.recuts P + P.H ≤ (Free6.apA P).length := by
  have ha := Free6.apA_length_ge (P := P); have hk := core B
  have hr := Free6.recuts_le (P := P); omega

theorem bank : 2 ≤ (Free6.bank P).length ∧ 4 * (P.c + P.h + P.ι) ≤ 10 * (Free6.bank P).length ∧
    6 * P.n ≤ 10 * (Free6.bank P).length + P.c * (4 * (P.c + P.h + P.ι)) := by
  have ha := Free6.apA_length_ge (P := P); have hk := core B
  have hr := Free6.recuts_le (P := P); have hb := Free6.bank_length (P := P)
  have hc24 : 24 ≤ P.c ∧ P.n ≤ 16 * P.c := by x_all; constructor <;> linarith
  have hc : 6 * P.n ≤ P.c * (4 * P.c) := by
    calc 6 * P.n ≤ 96 * P.c := by omega
      _ ≤ P.c * (4 * P.c) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have : P.c * (4 * P.c) ≤ P.c * (4 * (P.c + P.h + P.ι)) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem position6 : Free6.Position6 P :=
  ⟨W.c_pos B.toWBase, W.F_lt_a B.toWBase, W.r23 B.toWBase, W.room B.toWBase, W.r4 B.toWBase,
    W.w B.toWBase, fun _ => sq B, pairs B, blocks B⟩

end X

/-- **`Position6` holds for every `n ≥ n₁ = 2048`** (vs `n ≥ 4096` in `Free6.position_obl6`). -/
theorem position6_low (n : ℕ) (hn : n₁ ≤ n) : Free6.PositionSpec6 n :=
  X.position6 (xbase_params n hn)

/-- **`BankSpec6` holds for every `n ≥ n₁ = 2048`.** -/
theorem bankspec6_low (n : ℕ) (hn : n₁ ≤ n) : Free6.BankSpec6 n := by
  have B := xbase_params n hn
  obtain ⟨h1, h2, h3⟩ := X.bank B
  have hκ : (params n).κ = ((4 * ((params n).c + (params n).h + (params n).ι) : ℕ) : ℤ) := by
    have := (X.honest B).2.2
    unfold Params.κ; rw [this]; push_cast; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [hκ, abs_of_nonneg (by positivity)]; exact_mod_cast h2
  · rw [hκ, abs_of_nonneg (by positivity), Params.M]; exact_mod_cast h3

end PowerProducts.D6

#print axioms PowerProducts.D6.linear_fields
#print axioms PowerProducts.D6.position6_low
#print axioms PowerProducts.D6.bankspec6_low
