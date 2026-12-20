import Free6.Main
import Slide.Position

/-!
# Position inequalities of the free-sixes variant (agent LF)

For any `P` with LC's `PosBase P` (`Slide/Position.lean`; `base_params n hn` proves it for
`params n`, `n ≥ 4096`). Reused from LC: `Params.lite`, `Params.par`, `Params.lin`, `Params.clean`
(the entries about `y0`, `t6`, `r2Start`, `r3Start`, `wStart` are dropped), `Params.pos_P1`
(`c ≥ 96`), `Params.pos_P2` (`F + 1 ≤ a`), `Params.pos_r4`, `Params.pos_P6`,
`Params.square_mem_R1`. LC's lemmas about the six block (`pos_P4`, `pos_P5`, `honest_runs`,
`order_O`, `order_V`, `pairs_enough`, `bank_numeric`) are not used.

New here (FREE6.md §3):

* `pos_r23`: `r23Start + 401 ≤ x0` (room below the window; the offset `q` is honest);
* `pos_room`: `x0 + 607 ≤ bLow` (room for the window in R23);
* `honest6`: `r23Start + 2·|R23| = bLow`, `|W| + zv = c + h + ι`, `r23Start + 2q + 1 = x0`;
  `honest_r4`, `kappa6`;
* `apA_length_ge`: the AP blocks of R23 (after the window) and R4;
* `pairs_enough`, `blocks_enough`: `F + H` pairs of difference 4 and `H` AP blocks;
* `bank_numeric`: `K ≥ 2`, `4(c + h + ι) ≤ 10K`, `6n ≤ 10K + 4c(c + h + ι)`;
* `position_obl6 : PositionObl6`, `bank_obl6 : BankObl6`.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

section
variable {P : Params} (B : PosBase P)
include B

set_option hygiene false in
/-- LC's linear facts as hypotheses (without the entries about the six block) -/
local macro "lf_base" : tactic => `(tactic| (obtain ⟨_l1, _l2, _l3, _l4, _l5, _l6, _l7, _l8, -, _l10⟩ := Params.lite B; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8, _b9⟩ := Params.lin B; obtain ⟨_c1, _c2, _c3, _c4, _c5, -, _c7, _c8, _c9, _c10, -, -, _c13, -, _c15, _c16⟩ := Params.clean B))

/-- room below the window: R23 starts at least 401 below `x0` (`q ≥ 200`) -/
theorem pos_r23 : r23Start P + 401 ≤ P.x0 := by
  have e : r23Start P = P.cB0 + 2 * P.c := rfl
  lf_base; linarith

/-- room for the window in R23: `x0 + 607 ≤ bLow` -/
theorem pos_room : P.x0 + 607 ≤ P.bLow := by
  lf_base; linarith

/-- the honest lengths of R23 and W, and the offset `q` of `x0 − 1` in R23 -/
theorem honest6 : r23Start P + 2 * r23Len P = P.bLow ∧ wLen P + P.zv = P.c + P.h + P.ι ∧
    r23Start P + 2 * q P + 1 = P.x0 := by
  have h1 := pos_r23 B; have h2 := pos_room B; have h3 := Params.pos_P6 B
  have hp := Params.par B
  obtain ⟨-, -, -, e4, e5, -, -, e8, -⟩ := Params.clean B
  have hz := (Params.lite B).2.2.2.2.2.2.2.1
  have d1 : r23Start P = P.cB0 + 2 * P.c := rfl
  have d2 : r23Len P = (P.bLow - r23Start P) / 2 := rfl
  have d3 : wLen P = P.c + P.h + P.ι - P.zv := rfl
  have d4 : q P = (P.x0 - 1 - r23Start P) / 2 := rfl
  omega

/-- R4 is honest: `r4Start + 2·|R4| + 2θ = N + 1` -/
theorem honest_r4 : P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 := by
  have r4 := Params.pos_r4 B
  have hp := Params.par B
  have d1 : P.r4Start = 3 * P.σ + 4 * P.a + 2 := rfl
  have d2 : P.r4Len = (2 * P.n + 1 - 2 * P.θ - P.r4Start) / 2 := rfl
  omega

/-- the common size of the C-triples: `cB0 − cS0 = 4(c + h + ι)` -/
theorem kappa6 : P.cB0 = P.cS0 + 4 * (P.c + P.h + P.ι) := by
  obtain ⟨c1, c2, c3, -, -, -, c7, c8, -⟩ := Params.clean B
  omega

omit B in
/-- the AP blocks of R23 (after the window quad) and of R4 -/
theorem apA_length_ge : r23Len P / 2 / 2 + P.r4Len / 2 / 2 ≤ (apA P).length + 2 := by
  unfold apA Os
  simp only [List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Params.length_apStarts]
  unfold r23Pieces
  split_ifs <;> simp only [List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.append_nil, Params.length_apStarts] <;> omega

omit B in
/-- `recuts ≤ (F + H)/2` -/
theorem recuts_le : 2 * recuts P ≤ P.F + P.H := by
  unfold recuts; omega

omit B in
/-- `|bank| = |apA| − recuts − H` -/
theorem bank_length : (bank P).length = (apA P).length - (recuts P + P.H) := by
  simp [bank]

/-- the linear core of the bank: `4(c + h + ι) + 20 + 5(F + H) + 10H ≤ 10·(blocks of R23, R4)` -/
theorem bank_core : 4 * (P.c + P.h + P.ι) + 60 + 5 * (P.F + P.H) + 10 * P.H ≤
    10 * (r23Len P / 2 / 2 + P.r4Len / 2 / 2) := by
  have e1 : 4 * (r23Len P / 2 / 2) + 3 ≥ r23Len P := by omega
  have e3 : 4 * (P.r4Len / 2 / 2) + 3 ≥ P.r4Len := by omega
  obtain ⟨h1, -, -⟩ := honest6 B
  have h3 := honest_r4 B
  have d1 : r23Start P = P.cB0 + 2 * P.c := rfl
  lf_base; linarith

/-- **pairs**: enough pairs of difference 4 for the fives and the sixes -/
theorem pairs_enough : P.F + P.H ≤ (pairs4 P).length + 2 * (apA P).length := by
  have ha := apA_length_ge (P := P)
  have hk := bank_core B
  omega

/-- **blocks**: `H` AP blocks for the sixes besides the re-cut ones -/
theorem blocks_enough : recuts P + P.H ≤ (apA P).length := by
  have ha := apA_length_ge (P := P)
  have hk := bank_core B
  have hr := recuts_le (P := P)
  omega

/-- **The bank** (numeric): `K ≥ 2`, `4(c + h + ι) ≤ 10K`, `6n ≤ 10K + 4c(c + h + ι)`
(`K = |bank|`) -/
theorem bank_numeric :
    2 ≤ (bank P).length ∧ 4 * (P.c + P.h + P.ι) ≤ 10 * (bank P).length ∧
    6 * P.n ≤ 10 * (bank P).length + P.c * (4 * (P.c + P.h + P.ι)) := by
  have ha := apA_length_ge (P := P)
  have hk := bank_core B
  have hr := recuts_le (P := P)
  have hb := bank_length (P := P)
  have p1 := Params.pos_P1 B
  have hK : 4 * (P.c + P.h + P.ι) + 20 ≤ 10 * (bank P).length := by omega
  refine ⟨by omega, by omega, ?_⟩
  have : 6 * P.n ≤ P.c * (4 * (P.c + P.h + P.ι)) := by
    calc 6 * P.n ≤ 96 * P.c := by omega
      _ ≤ P.c * (4 * P.c) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ P.c * (4 * (P.c + P.h + P.ι)) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Position6** from LC's base facts -/
theorem position6 : Position6 P := by
  have hc := Params.pos_P1 B
  refine ⟨by omega, Params.pos_P2 B, by have := pos_r23 B; omega, by have := pos_room B; omega,
    by have := Params.pos_r4 B; omega,
    by have := Params.pos_P6 B; have := (Params.lite B).2.2.2.2.2.2.2.1; omega,
    fun hε => (Params.square_mem_R1 B hε).1.le, pairs_enough B, blocks_enough B⟩

end

/-! ## The obligations of `Free6/Spec.lean` -/

/-- **PositionObl6** -/
theorem position_obl6 : PositionObl6 := fun n hn _ => position6 (base_params n hn)

/-- **BankObl6** -/
theorem bank_obl6 : BankObl6 := by
  intro n hn _ _ _
  have B := base_params n hn
  obtain ⟨h1, h2, h3⟩ := bank_numeric B
  have hκ : (params n).κ = ((4 * ((params n).c + (params n).h + (params n).ι) : ℕ) : ℤ) := by
    have := kappa6 B
    unfold Params.κ; rw [this]; push_cast; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [hκ, abs_of_nonneg (by positivity)]; exact_mod_cast h2
  · rw [hκ, abs_of_nonneg (by positivity), Params.M]; exact_mod_cast h3

end PowerProducts.Free6
