import Slide.CoverRuns

/-!
# The linear facts behind `CoverSpec` (agent LA, stage 3)

`Params.Base P`: what the cover needs about the parameters besides `Position P` and `Parity P`
(`σ`, `τ` are the chain ends of the board `1..2n`, `n ≥ 4096`, `p²` is odd and `≤ n`);
`params_base` proves it for `params n`.

`Params.Lin P`: every truncated subtraction and division of `Slide/Layout.lean` written as an
honest linear equation between the quantities of the layout (which stay atoms: no definition is
unfolded when the facts are used). `Params.lin_of : Base P → Position P → Lin P`.

`Params.hole_facts`: the square lies in R1 (`p² = r1Start + 2·holeOff`, `holeOff < |R1|`); the
upper end follows from `p² ≤ n` (it is not a field of `Position`).
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-! ## The chain parameters of the board `1..2n` -/

theorem sigma_add_nO (n : ℕ) : sigma (2 * n) + 2 * nO (2 * n) = 2 * n + 1 := by
  unfold sigma nO; omega

theorem vzero_eq (n : ℕ) : vzero (2 * n) = 2 * sigma (2 * n) := by
  unfold vzero sigma; omega

theorem sigma_add_nV (n : ℕ) (hn : 1 ≤ n) :
    2 * sigma (2 * n) + 4 * nV (2 * n) = 2 * tau (2 * n) + 4 := by
  unfold sigma nV tau; omega

namespace Params

variable (P : Params)

/-- what `Cover` needs about the parameters besides `Position` and `Parity` -/
structure Base : Prop where
  hσ : P.σ = sigma (2 * P.n)
  hτ : P.τ = tau (2 * P.n)
  hn : 4096 ≤ P.n
  hsq : P.sq % 2 = 1 ∧ P.sq ≤ P.n

/-- the layout as honest linear equations (all quantities are atoms) -/
structure Lin : Prop where
  hO : P.σ + 2 * nO (2 * P.n) = 2 * P.n + 1
  hV : 2 * P.σ + 4 * nV (2 * P.n) = 2 * P.τ + 4
  hn : 4096 ≤ P.n
  hσ3 : 3 ≤ P.σ
  hτn : P.τ + P.ι ≤ P.n
  hnτ : P.n ≤ P.τ + 1
  hε : P.ε ≤ 1
  hι : P.ι ≤ 1
  hθ : P.θ ≤ 1
  hzv : P.zv ≤ 1
  ht6 : P.t6 ≤ 1
  hh : P.h ≤ 1
  hF : P.F + 1 ≤ P.a
  hc : P.c + (P.m + P.ε + P.h + P.ι) = P.S
  ha : P.a + P.ι + P.c = P.m
  hS : P.σ + 2 * P.S = P.τ + 2
  hy0 : P.y0 + 1 + 2 * P.t6 = P.x0
  hb : P.bLow + 2 = 3 * P.σ + 2 * P.a
  hr2 : P.r2Start + 2 * P.r2Len = P.y0
  hr3 : P.r3Start + 2 * P.r3Len = P.bLow
  hr3' : 4 ≤ P.r3Len
  hr4 : P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1
  hw : P.wLen + 2 * P.H + P.zv = P.c + P.h + P.ι
  hw' : 2 ≤ P.wLen
  dx0 : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε
  dcS0 : P.cS0 = P.σ + 2 * P.a + 2 * P.ε
  dcB0 : P.cB0 = P.τ + 2 + 2 * P.h
  dsF : P.sF = P.σ + 2 * P.F
  dvF : P.vF + 4 * P.F + 4 = 2 * P.σ + 4 * P.a
  dr1S : P.r1Start = P.cS0 + 2 * P.c
  dr1L : P.r1Len = P.c + 2 * P.h + 2 * P.ι
  dr2S : P.r2Start = P.cB0 + 2 * P.c
  dr3S : P.r3Start = P.y0 + 8 * P.H
  ddom : P.domStart + 2 * P.F = P.bLow + 2 * P.a
  dr4S : P.r4Start = 3 * P.σ + 4 * P.a + 2
  dwS : P.wStart = P.x0 + 8 * P.H
  de : P.e = P.σ + 2 * P.a

theorem lin_of (B : P.Base) (hpos : Position P) : P.Lin := by
  obtain ⟨hσ, hτ, hn, -, -⟩ := B
  have hst : P.σ % 2 = 1 ∧ P.τ % 2 = 1 ∧ P.σ ≤ P.τ ∧ 3 ≤ P.σ ∧ P.τ ≤ P.n ∧ P.n ≤ P.τ + 1 ∧
      (P.n % 2 = 0 → P.τ + 1 = P.n) := by
    rw [hσ, hτ]; unfold sigma tau; omega
  obtain ⟨hσ1, hτ1, hστ, hσ3, hτn, hnτ, hτe⟩ := hst
  have hO : P.σ + 2 * nO (2 * P.n) = 2 * P.n + 1 := by rw [hσ]; exact sigma_add_nO _
  have hV : 2 * P.σ + 4 * nV (2 * P.n) = 2 * P.τ + 4 := by
    rw [hσ, hτ]; exact sigma_add_nV _ (by omega)
  have hε : P.ε ≤ 1 := by unfold ε; split_ifs <;> omega
  have hι : P.ι ≤ 1 := by unfold ι; split_ifs <;> omega
  have hιn : P.ι = 1 → P.n % 2 = 0 := by
    intro h; unfold ι at h; split_ifs at h; omega
  have hθ : P.θ ≤ 1 := by unfold θ; split_ifs <;> omega
  have hzv : P.zv ≤ 1 := by unfold zv; split_ifs <;> omega
  have ht6 : P.t6 ≤ 1 := by unfold t6; split_ifs <;> omega
  have hh : P.h ≤ 1 := by unfold h; omega
  have hF := hpos.F_lt_a
  have hc : P.c + (P.m + P.ε + P.h + P.ι) = P.S := by
    have := hpos.c_pos; unfold c at this ⊢; omega
  have ha : P.a + P.ι + P.c = P.m := by
    have := hpos.F_lt_a; unfold a at this ⊢; omega
  have hS : P.σ + 2 * P.S = P.τ + 2 := by unfold S; omega
  have dx0 : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε := rfl
  have dcS0 : P.cS0 = P.σ + 2 * P.a + 2 * P.ε := rfl
  have dcB0 : P.cB0 = P.τ + 2 + 2 * P.h := rfl
  have dsF : P.sF = P.σ + 2 * P.F := rfl
  have dvF0 : P.vF = 2 * P.σ + 4 * (P.a - P.F - 1) := rfl
  have dr1S : P.r1Start = P.cS0 + 2 * P.c := rfl
  have dr1L : P.r1Len = P.c + 2 * P.h + 2 * P.ι := rfl
  have dr2S : P.r2Start = P.cB0 + 2 * P.c := rfl
  have dr3S : P.r3Start = P.y0 + 8 * P.H := rfl
  have ddom0 : P.domStart = P.bLow + 2 * (P.a - P.F) := rfl
  have dr4S : P.r4Start = 3 * P.σ + 4 * P.a + 2 := rfl
  have dwS : P.wStart = P.x0 + 8 * P.H := rfl
  have de : P.e = P.σ + 2 * P.a := rfl
  have hy0 : P.y0 + 1 + 2 * P.t6 = P.x0 := by unfold y0; omega
  have hb : P.bLow + 2 = 3 * P.σ + 2 * P.a := by unfold bLow; omega
  have hr2 : P.r2Start + 2 * P.r2Len = P.y0 := by
    have := hpos.r2; unfold r2Len; omega
  have hr3 : P.r3Start + 2 * P.r3Len = P.bLow := by
    have := hpos.r3; unfold r3Len; omega
  have hr3' : 4 ≤ P.r3Len := by have := hpos.r3; omega
  have hr4 : P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 := by
    have := hpos.r4; unfold r4Len; omega
  have hw : P.wLen + 2 * P.H + P.zv = P.c + P.h + P.ι := by
    have := hpos.w; unfold wLen; omega
  have hw' : 2 ≤ P.wLen := by have := hpos.w; omega
  exact
    { hO := hO, hV := hV, hn := hn, hσ3 := hσ3, hτn := by omega, hnτ := hnτ, hε := hε, hι := hι,
      hθ := hθ, hzv := hzv, ht6 := ht6, hh := hh, hF := hF, hc := hc, ha := ha, hS := hS,
      hy0 := hy0, hb := hb, hr2 := hr2, hr3 := hr3, hr3' := hr3', hr4 := hr4, hw := hw,
      hw' := hw', dx0 := dx0, dcS0 := dcS0, dcB0 := dcB0, dsF := dsF, dvF := by omega,
      dr1S := dr1S, dr1L := dr1L, dr2S := dr2S, dr3S := dr3S, ddom := by omega, dr4S := dr4S,
      dwS := dwS, de := de }

/-- the square lies in R1: its offset is honest and smaller than `|R1|` -/
theorem hole_facts (B : P.Base) (L : P.Lin) (hpos : Position P) (hε : P.ε = 1) :
    P.sq = P.r1Start + 2 * P.holeOff ∧ P.holeOff < P.r1Len := by
  obtain ⟨hσ, hτ, hn, hsq1, hsq2⟩ := B
  have h1 := hpos.sq hε
  have hst : P.σ % 2 = 1 ∧ P.τ % 2 = 1 := by
    rw [hσ, hτ]; unfold sigma tau; omega
  have hd : P.holeOff = (P.sq - P.r1Start) / 2 := rfl
  cases L
  omega

end Params

/-- the base facts hold for the parameters of the board `1..2n`, `n ≥ n₀` -/
theorem params_base (n : ℕ) (hn : n₀ ≤ n) : (params n).Base := by
  unfold n₀ at hn
  obtain ⟨hp, h2, -⟩ := sqp_spec n (by omega)
  refine ⟨rfl, rfl, hn, ?_, h2⟩
  show (sqp n * sqp n) % 2 = 1
  rw [Nat.mul_mod, hp]

end PowerProducts.Slide
