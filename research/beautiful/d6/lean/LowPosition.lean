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

end PowerProducts.D6

#print axioms PowerProducts.D6.linear_fields
