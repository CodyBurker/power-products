import Free6.Main
import Slide.Parity

/-!
# `ParityObl6`: every free run is even, and the pairs have the parity of `F + H` (agent LF)

For any `P` with LN's `Params.Facts P` (`Slide/Parity.lean`: closed forms of `σ`, `τ`, the flags,
and the **count** `3(m − F) + 5F + 6H + 4Q = #bases − u`; `Params.facts_of n hn` proves it for
`params n`; the field `ht6` is not used) and `Position6 P`:

* `r1_par`: `|R1| = c + 2h + 2ι ≡ ε` (slide (h));
* `r23_len`: `|R23| + 3c + ε + 2h + 2ι + 1 = σ` — no count but `c` — hence `r23_par`: `|R23|` even
  (`σ` odd, `c ≡ ε`); there is no slide (t);
* `r4_par`, `w_par`: need the parity of `m`, which the count fixes (as in the slide design);
* `quads_par`: the total number of pairs `T` satisfies
  `4T + 2ε + 2m + τ + 1 + 2θ + 2zv = 4c + 4h + 8ι + 2n + 4F + 4H` (`step6`), and the count mod 4
  turns this into a function of `n mod 16`, which is even (LN's `quads_final`, reused verbatim).

`parity_obl6 : ParityObl6`.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

/-- the congruence modulo 8 behind `quads_par` (the analogue of LN's `qa_k`: `+ 4H` on the right
instead of `+ 12H` on the left) -/
theorem qa_k6 (m F H Q fb c h ι ε τ θ zv d6 T n : ℕ)
    (e1 : 4 * T + 2 * ε + 2 * m + τ + 1 + 2 * θ + 2 * zv =
      4 * c + 4 * h + 8 * ι + 2 * n + 4 * F + 4 * H)
    (hc : 3 * m + 2 * F + 6 * H + 4 * Q + 1 + ε + d6 = fb) (hc2 : c = 2 * (c / 2) + ε) :
    (4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6) % 8 = (4 * h + 2 * n + 2 * fb) % 8 := by
  have w : 4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6 + 8 * (m + H + Q) =
      4 * h + 2 * n + 2 * fb + 8 * (ι + c / 2) := by
    generalize c / 2 = c2 at hc2
    subst hc2
    omega
  rw [← Nat.add_mul_mod_self_left (4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6) 8 (m + H + Q),
    ← Nat.add_mul_mod_self_left (4 * h + 2 * n + 2 * fb) 8 (ι + c / 2), w]

variable (P : Params)

/-- the honest equations of `S`, `c`, `a` -/
theorem S_eqs (F : P.Facts) (hpos : Position6 P) :
    P.c + (P.m + P.ε + P.h + P.ι) = P.S ∧ P.a + P.ι + P.c = P.m ∧ P.σ + 2 * P.S = P.τ + 2 ∧
      P.h = (P.S + P.m + P.ι) % 2 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := F.hσ; have := F.hτ; have := F.hn
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold Params.c at *; omega
  · unfold Params.a at *; omega
  · unfold Params.S; omega

theorem r1_par (F : P.Facts) (hpos : Position6 P) : P.r1Len % 2 = P.ε := by
  have := hpos.c_pos
  have := F.hε; have := F.hι
  unfold Params.r1Len Params.c Params.h Params.S at *
  omega

/-- **`|R23| = σ − 1 − 3c − ε − 2h − 2ι`**: it contains no count but `c` -/
theorem r23_len (F : P.Facts) (hpos : Position6 P) :
    r23Len P + 3 * P.c + P.ε + 2 * P.h + 2 * P.ι + 1 = P.σ := by
  obtain ⟨s1, s2, s3, -⟩ := S_eqs P F hpos
  have h1 := hpos.r23; have h2 := hpos.room
  have hσ := F.hσ
  have d1 : r23Len P = (P.bLow - r23Start P) / 2 := rfl
  have d2 : r23Start P = P.cB0 + 2 * P.c := rfl
  have d3 : P.cB0 = P.τ + 2 + 2 * P.h := rfl
  have d4 : P.bLow = 3 * P.σ + 2 * P.a - 2 := rfl
  omega

/-- `|R23|` is even: `σ` is odd and `c ≡ ε` (slide (h)) -/
theorem r23_par (F : P.Facts) (hpos : Position6 P) : r23Len P % 2 = 0 := by
  have h1 := r23_len P F hpos
  have h2 := r1_par P F hpos
  have hσ := F.hσ
  have d : P.r1Len = P.c + 2 * P.h + 2 * P.ι := rfl
  omega

theorem r4_par (F : P.Facts) (hpos : Position6 P) : P.r4Len % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.r4
  have := F.hε; have := F.hι; have := F.hθ; have := F.hσ; have := F.hτ; have := F.hFm
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨
      (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> simp_all
  unfold Params.r4Len Params.r4Start Params.a Params.c Params.h Params.S at *
  omega

theorem w_par (F : P.Facts) (hpos : Position6 P) : wLen P % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.w
  have := F.hε; have := F.hι; have := F.hzv; have := F.hσ; have := F.hτ; have := F.hFm
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨
      (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> simp_all
  unfold wLen Params.c Params.h Params.S at *
  omega

theorem r4_eq (F : P.Facts) (hpos : Position6 P) :
    2 * P.r4Len + 3 * P.σ + 4 * P.a + 2 = 2 * P.n + 1 - 2 * P.θ := by
  have := hpos.r4; have := F.hσ; have := F.hθ
  unfold Params.r4Len Params.r4Start at *
  omega

theorem hole_le (F : P.Facts) (hpos : Position6 P) (he : P.ε = 1) :
    P.holeOff + 1 ≤ P.r1Len := by
  have := hpos.sq he; have := F.hsq; have := F.hσ; have := F.hτ
  obtain ⟨e1, e2, e3, -⟩ := S_eqs P F hpos
  have := F.hε
  unfold Params.holeOff Params.r1Len at *
  unfold Params.r1Start Params.cS0 at *
  omega

/-- the dominoes and the hole pair of R1: `2·(#dominoes + #hole pairs) + ε = |R1|` -/
theorem r1sum_eq (F : P.Facts) (hpos : Position6 P) :
    2 * ((P.r1Pieces.map Prod.snd).sum + P.holePairs.length) + P.ε = P.r1Len := by
  have hp := r1_par P F hpos
  have hε := F.hε
  rw [Params.r1Pieces_sum, Params.holePairs_length]
  by_cases he : P.ε = 1
  · have := hole_le P F hpos he
    simp only [he, ite_true, true_and]
    split_ifs <;> omega
  · have : P.ε = 0 := by omega
    simp only [this, ite_false, false_and, zero_ne_one]
    omega

/-- four times the number of pairs, in closed form -/
theorem step6 (F : P.Facts) (hpos : Position6 P) :
    4 * (oDom0 P + wLen P / 2 + P.holePairs.length + P.F + P.H) + 2 * P.ε + 2 * P.m + P.τ + 1 +
      2 * P.θ + 2 * P.zv = 4 * P.c + 4 * P.h + 8 * P.ι + 2 * P.n + 4 * P.F + 4 * P.H := by
  have q2 := r23_par P F hpos; have q4 := r4_par P F hpos; have q5 := w_par P F hpos
  have e23 := r23_len P F hpos; have e4 := r4_eq P F hpos; have e1 := r1sum_eq P F hpos
  obtain ⟨s1, s2, s3, -⟩ := S_eqs P F hpos
  have hw : wLen P + P.zv = P.c + P.h + P.ι := by have := hpos.w; unfold wLen; omega
  have hr1 : P.r1Len = P.c + 2 * P.h + 2 * P.ι := rfl
  have ho : oDom0 P = (P.r1Pieces.map Prod.snd).sum + r23Len P / 2 + 1 + P.r4Len / 2 := rfl
  have hθ : P.θ ≤ 1 := by unfold Params.θ; split_ifs <;> omega
  have hr4 := hpos.r4
  generalize (P.r1Pieces.map Prod.snd).sum = R1 at *
  omega

theorem quads_par (F : P.Facts) (hpos : Position6 P) :
    (oDom0 P + wLen P / 2 + P.holePairs.length + P.F + P.H) % 2 = 0 := by
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨
      (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> omega
  obtain ⟨s1, s2, s3, s4⟩ := S_eqs P F hpos
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have hσ' : P.σ % 2 = 1 ∧ 2 * P.n < 4 * P.σ ∧ 4 * P.σ ≤ 2 * P.n + 8 := by
    have := F.hσ; omega
  have hτ' : P.τ % 2 = 1 ∧ P.τ ≤ P.n ∧ P.n < P.τ + 2 := by
    have := F.hτ; have := F.hn; omega
  have hc' := qa_hc P.m P.F P.H Q P.ε _ fb F.hFm h1
  have hc2 := qa_c2 P.c P.h P.ι P.ε (r1_par P F hpos)
  have km := qa_km P.m P.F P.H Q P.ε _ fb hc'
  exact quads_final P.n P.m fb P.ι P.ε P.τ P.σ P.S P.θ P.zv _ P.h _
    (qa_k6 P.m P.F P.H Q fb P.c P.h P.ι P.ε P.τ P.θ P.zv _ _ P.n (step6 P F hpos) hc' hc2)
    s3 s4 km hσ' hτ' h2 h3 h4 F.hε F.hι F.hθ F.hzv h6

/-- **Parity6** from LN's facts and the positions -/
theorem parity6 (F : P.Facts) (hpos : Position6 P) : Parity6 P :=
  ⟨r1_par P F hpos, r23_par P F hpos, r4_par P F hpos, w_par P F hpos, quads_par P F hpos⟩

/-- **`ParityObl6`** -/
theorem parity_obl6 : ParityObl6 := fun n hn _ hpos =>
  parity6 (params n) (Params.facts_of n (by unfold n₀ at hn; exact hn)) hpos

end PowerProducts.Free6
