import Slide.Board

/-!
# `ParityObl`: every free run is even, and the pairs have the parity of `F` (agent LN, round 6)

`Params.Facts P`: the closed forms of `σ`, `τ`, the residue flags, `F ≤ m`, `p²` odd and `≤ n`, and
the **count** (RV's gap G2): the tiled cells `Σ_k use k = 3(m − F) + 5F + 6H + 4Q` equal
`#bases − u` (`sum_use`, `length_uncoveredU_of`, `card_frameBases`), with `u = 1 + ε + [n ≡ 6 mod 8]`
(`length_uncovered_slide`) and `#bases` from `card_bases_mod4`. `facts_of n` proves them for
`params n` (`n ≥ 4096`). Then each field of `Parity P` is linear arithmetic modulo 8 (`omega`),
using the honesty of the truncated subtractions from `Position P`:

* `r1_par`: `|R1| = c + 2h + 2ι ≡ ε`, since `c = S − m − ε − h − ι` and `h ≡ S + m + ι`;
* `r2_par`, `r3_par`: `t6` puts `y0 ≡ bLow (mod 4)`;
* `r4_par`, `w_par`: need the parity of `m`, which the count fixes;
* `quads_par`: `y0` cancels in `|R2| + |R3|`; the total number of pairs is
  `(4c + 4h + 8ι − 2ε − 2m − τ + 2n − 1 − 2θ − 12H − 2zv + 4F)/4 (mod 2)`, and the count mod 4
  (`3m + 2F + 2H ≡ #bases − u`) turns this into a function of `n mod 16`, which is even.

`parity_obl : ParityObl` (`∀ n ≥ n₀, PackSpec n → PositionSpec n → ParitySpec n`; PackSpec is in
fact not needed, `pack_spec` is used instead).
-/
namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-- the arithmetic core of `quads_par`: a congruence modulo 8, by the 16 classes of `n mod 16` -/
theorem quads_final (n m fb ι ε τ σ S θ zv d6 h T : ℕ)
    (k : (4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6) % 8 = (4 * h + 2 * n + 2 * fb) % 8)
    (b3 : σ + 2 * S = τ + 2) (b4 : h = (S + m + ι) % 2) (km : m % 2 = (fb + 1 + ε + d6) % 2)
    (hσ : σ % 2 = 1 ∧ 2 * n < 4 * σ ∧ 4 * σ ≤ 2 * n + 8) (hτ : τ % 2 = 1 ∧ τ ≤ n ∧ n < τ + 2)
    (f1 : (n % 4 = 0 ∨ n % 4 = 3) → fb = n) (f2 : n % 4 = 1 → fb + 1 = n) (f3 : n % 4 = 2 → fb = n + 1)
    (hε : (n % 4 = 1 ∧ ε = 1) ∨ (n % 4 ≠ 1 ∧ ε = 0))
    (hι : (n % 8 = 2 ∧ ι = 1) ∨ (n % 8 ≠ 2 ∧ ι = 0))
    (hθ : ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 7) ∧ θ = 1) ∨
       (¬(n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 7) ∧ θ = 0))
    (hzv : ((n % 8 = 0 ∨ n % 8 = 3 ∨ n % 8 = 5) ∧ zv = 1) ∨
       (¬(n % 8 = 0 ∨ n % 8 = 3 ∨ n % 8 = 5) ∧ zv = 0))
    (h6 : (n % 8 = 6 ∧ d6 = 1) ∨ (n % 8 ≠ 6 ∧ d6 = 0)) :
    T % 2 = 0 := by
  obtain ⟨σ1, σ2, σ3⟩ := hσ
  obtain ⟨τ1, τ2, τ3⟩ := hτ
  have hlt : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have h8 : n % 8 = n % 16 % 8 := by omega
  have h4 : n % 4 = n % 16 % 4 := by omega
  generalize hr : n % 16 = r at hlt h8 h4
  interval_cases r <;> norm_num at h8 h4 <;> simp only [h8, h4] at hε hι hθ hzv h6 f1 f2 f3 <;>
    norm_num at hε hι hθ hzv h6 f1 f2 f3 <;> subst_vars <;> omega



theorem qa_e1 (m F H c h ι ε a τ θ zv T n : ℕ)
    (hA : 4 * T + 2 * ε + 2 * a + τ + 1 + 2 * θ + 12 * H + 2 * zv = 2 * c + 4 * h + 6 * ι + 2 * n + 4 * F)
    (b1 : a + ι + c = m) :
    4 * T + 2 * ε + 2 * m + τ + 1 + 2 * θ + 12 * H + 2 * zv = 4 * c + 4 * h + 8 * ι + 2 * n + 4 * F := by
  omega

theorem qa_k (m F H Q fb c h ι ε τ θ zv d6 T n : ℕ)
    (e1 : 4 * T + 2 * ε + 2 * m + τ + 1 + 2 * θ + 12 * H + 2 * zv = 4 * c + 4 * h + 8 * ι + 2 * n + 4 * F)
    (hc : 3 * m + 2 * F + 6 * H + 4 * Q + 1 + ε + d6 = fb) (hc2 : c = 2 * (c / 2) + ε) :
    (4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6) % 8 = (4 * h + 2 * n + 2 * fb) % 8 := by
  have w : 4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6 + 8 * (m + 3 * H + Q) =
      4 * h + 2 * n + 2 * fb + 8 * (ι + c / 2) := by
    generalize c / 2 = c2 at hc2
    subst hc2
    omega
  rw [← Nat.add_mul_mod_self_left (4 * T + τ + 3 + 2 * θ + 2 * zv + 2 * d6) 8 (m + 3 * H + Q),
    ← Nat.add_mul_mod_self_left (4 * h + 2 * n + 2 * fb) 8 (ι + c / 2), w]

theorem qa_c2 (c h ι ε : ℕ) (b5 : (c + 2 * h + 2 * ι) % 2 = ε) : c = 2 * (c / 2) + ε := by
  omega

theorem qa_hc (m F H Q ε d6 fb : ℕ) (hFm : F ≤ m)
    (hc : 3 * (m - F) + 5 * F + 6 * H + 4 * Q + 1 + ε + d6 = fb) :
    3 * m + 2 * F + 6 * H + 4 * Q + 1 + ε + d6 = fb := by
  omega

theorem qa_km (m F H Q ε d6 fb : ℕ) (hc : 3 * m + 2 * F + 6 * H + 4 * Q + 1 + ε + d6 = fb) :
    m % 2 = (fb + 1 + ε + d6) % 2 := by
  omega

theorem quads_arith (n m F H Q fb c h ι ε a τ σ S θ zv d6 T : ℕ)
    (hA : 4 * T + 2 * ε + 2 * a + τ + 1 + 2 * θ + 12 * H + 2 * zv = 2 * c + 4 * h + 6 * ι + 2 * n + 4 * F)
    (b1 : a + ι + c = m) (b3 : σ + 2 * S = τ + 2)
    (b4 : h = (S + m + ι) % 2) (b5 : (c + 2 * h + 2 * ι) % 2 = ε)
    (hσ : σ % 2 = 1 ∧ 2 * n < 4 * σ ∧ 4 * σ ≤ 2 * n + 8) (hτ : τ % 2 = 1 ∧ τ ≤ n ∧ n < τ + 2)
    (hFm : F ≤ m)
    (hc : 3 * (m - F) + 5 * F + 6 * H + 4 * Q + 1 + ε + d6 = fb)
    (f1 : (n % 4 = 0 ∨ n % 4 = 3) → fb = n) (f2 : n % 4 = 1 → fb + 1 = n) (f3 : n % 4 = 2 → fb = n + 1)
    (hε : (n % 4 = 1 ∧ ε = 1) ∨ (n % 4 ≠ 1 ∧ ε = 0))
    (hι : (n % 8 = 2 ∧ ι = 1) ∨ (n % 8 ≠ 2 ∧ ι = 0))
    (hθ : ((n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 7) ∧ θ = 1) ∨
       (¬(n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 7) ∧ θ = 0))
    (hzv : ((n % 8 = 0 ∨ n % 8 = 3 ∨ n % 8 = 5) ∧ zv = 1) ∨
       (¬(n % 8 = 0 ∨ n % 8 = 3 ∨ n % 8 = 5) ∧ zv = 0))
    (h6 : (n % 8 = 6 ∧ d6 = 1) ∨ (n % 8 ≠ 6 ∧ d6 = 0)) :
    T % 2 = 0 := by
  have hc' := qa_hc m F H Q ε d6 fb hFm hc
  have hc2 := qa_c2 c h ι ε b5
  have km := qa_km m F H Q ε d6 fb hc'
  exact quads_final n m fb ι ε τ σ S θ zv d6 h T
    (qa_k m F H Q fb c h ι ε τ θ zv d6 T n (qa_e1 m F H c h ι ε a τ θ zv T n hA b1) hc' hc2)
    b3 b4 km hσ hτ f1 f2 f3 hε hι hθ hzv h6

namespace Params
variable (P : Params)

structure Facts : Prop where
  hσ : P.σ = 2 * ((2 * P.n / 4 + 1) / 2) + 1
  hτ : P.τ = 2 * ((2 * P.n / 2 + 1) / 2) - 1
  hn : 4096 ≤ P.n
  hε : (P.n % 4 = 1 ∧ P.ε = 1) ∨ (P.n % 4 ≠ 1 ∧ P.ε = 0)
  hι : (P.n % 8 = 2 ∧ P.ι = 1) ∨ (P.n % 8 ≠ 2 ∧ P.ι = 0)
  hθ : ((P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7) ∧ P.θ = 1) ∨
       (¬(P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7) ∧ P.θ = 0)
  hzv : ((P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5) ∧ P.zv = 1) ∨
       (¬(P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5) ∧ P.zv = 0)
  hFm : P.F ≤ P.m
  hsq : P.sq ≤ P.n ∧ P.sq % 2 = 1
  hcnt : ∃ Q fb : ℕ, 3 * (P.m - P.F) + 5 * P.F + 6 * P.H + 4 * Q + 1 + P.ε +
      (if P.n % 8 = 6 then 1 else 0) = fb ∧
      ((P.n % 4 = 0 ∨ P.n % 4 = 3) → fb = P.n) ∧ (P.n % 4 = 1 → fb + 1 = P.n) ∧
      (P.n % 4 = 2 → fb = P.n + 1)
  ht6 : ((2 * P.a + 1 + 3 * P.σ) % 4 = 0 ∧ P.t6 = 0) ∨ ((2 * P.a + 1 + 3 * P.σ) % 4 ≠ 0 ∧ P.t6 = 1)

theorem facts_of (n : ℕ) (hn : 4096 ≤ n) : Facts (params n) where
  hσ := rfl
  hτ := rfl
  hn := hn
  hε := by unfold ε; split_ifs <;> simp_all
  hι := by unfold ι; split_ifs <;> simp_all
  hFm := Nat.le_add_right _ _
  hsq := by
    obtain ⟨hp, h2, -⟩ := sqp_spec n (by omega)
    refine ⟨h2, ?_⟩
    show (sqp n * sqp n) % 2 = 1
    rw [Nat.mul_mod, hp]
  hcnt := by
    have hpack := pack_spec n (by unfold n₀; omega)
    have hU := length_uncovered_slide (n := n) (by unfold n₀; omega)
    have hL := length_uncoveredU_of (2 * n) (start n) (use n) (fun k hk => (hpack k hk).2)
    have hS := sum_use (use n) (oddCols (2 * n)) (fun k hk => (hpack k hk).1)
    have hB := card_frameBases (2 * n)
    obtain ⟨c03, c1, c2⟩ := card_bases_mod4 n
    refine ⟨quadSum (use n) (oddCols (2 * n)), (frameBases (2 * n)).length, ?_, c03, c1, c2⟩
    show 3 * (classCount (use n) (oddCols (2 * n)) 1 + classCount (use n) (oddCols (2 * n)) 3 -
      classCount (use n) (oddCols (2 * n)) 1) + 5 * classCount (use n) (oddCols (2 * n)) 1 +
      6 * classCount (use n) (oddCols (2 * n)) 2 + 4 * quadSum (use n) (oddCols (2 * n)) + 1 +
      (if n % 4 = 1 then 1 else 0) + (if n % 8 = 6 then 1 else 0) = _
    omega
  hθ := by unfold θ; split_ifs <;> simp_all
  hzv := by unfold zv; split_ifs <;> simp_all
  ht6 := by unfold t6; split_ifs <;> simp_all

theorem r1_par (F : P.Facts) (hpos : Position P) : P.r1Len % 2 = P.ε := by
  have := hpos.c_pos
  have := F.hε; have := F.hι
  unfold r1Len c h S at *
  omega

theorem r2_par (F : P.Facts) (hpos : Position P) : P.r2Len % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.r2
  have := F.hε; have := F.hι; have := F.ht6; have := F.hσ; have := F.hτ
  unfold r2Len y0 r2Start x0 cB0 a c h S at *
  omega

theorem r3_par (F : P.Facts) (hpos : Position P) : P.r3Len % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.r3
  have := F.hε; have := F.hι; have := F.ht6; have := F.hσ; have := F.hτ
  unfold r3Len r3Start y0 bLow x0 a c h S at *
  omega

theorem r4_par (F : P.Facts) (hpos : Position P) : P.r4Len % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.r4
  have := F.hε; have := F.hι; have := F.hθ; have := F.hσ; have := F.hτ; have := F.hFm
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨ (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> simp_all
  unfold r4Len r4Start a c h S at *
  omega

theorem w_par (F : P.Facts) (hpos : Position P) : P.wLen % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.w
  have := F.hε; have := F.hι; have := F.hzv; have := F.hσ; have := F.hτ; have := F.hFm
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨ (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> simp_all
  unfold wLen c h S at *
  omega

theorem r1Pieces_sum : (P.r1Pieces.map Prod.snd).sum =
    if P.ε = 1 then P.holeOff / 2 + (P.r1Len - 1 - P.holeOff) / 2 else P.r1Len / 2 := by
  unfold r1Pieces; split_ifs <;> simp

theorem holePairs_length : P.holePairs.length =
    if P.ε = 1 ∧ P.holeOff % 2 = 1 then 1 else 0 := by
  unfold holePairs; split_ifs <;> simp

theorem r23_eq (F : P.Facts) (hpos : Position P) :
    2 * (P.r2Len + P.r3Len) + P.τ + 4 + 2 * P.h + 2 * P.c + 8 * P.H = 3 * P.σ + 2 * P.a := by
  have := hpos.r2; have := hpos.r3
  have := F.hε; have := F.ht6; have := F.hσ; have := F.hτ; have := F.hn
  unfold r2Len r3Len r3Start y0 r2Start x0 bLow cB0 at *
  omega

theorem r4_eq (F : P.Facts) (hpos : Position P) :
    2 * P.r4Len + 3 * P.σ + 4 * P.a + 2 = 2 * P.n + 1 - 2 * P.θ := by
  have := hpos.r4; have := F.hσ; have := F.hθ
  unfold r4Len r4Start at *
  omega

theorem S_eqs (F : P.Facts) (hpos : Position P) :
    P.c + (P.m + P.ε + P.h + P.ι) = P.S ∧ P.a + P.ι + P.c = P.m ∧ P.σ + 2 * P.S = P.τ + 2 ∧
      P.h = (P.S + P.m + P.ι) % 2 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := F.hσ; have := F.hτ; have := F.hn
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold c at *; omega
  · unfold a at *; omega
  · unfold S; omega

theorem hole_le (F : P.Facts) (hpos : Position P) (he : P.ε = 1) : P.holeOff + 1 ≤ P.r1Len := by
  have := hpos.sq he; have := F.hsq; have := F.hσ; have := F.hτ
  obtain ⟨e1, e2, e3, -⟩ := P.S_eqs F hpos
  have := F.hε
  unfold holeOff r1Len at *
  unfold r1Start cS0 at *
  omega

theorem r1sum_eq (F : P.Facts) (hpos : Position P) :
    2 * ((P.r1Pieces.map Prod.snd).sum + P.holePairs.length) + P.ε = P.r1Len := by
  have hp := P.r1_par F hpos
  have hε := F.hε
  rw [r1Pieces_sum, holePairs_length]
  by_cases he : P.ε = 1
  · have := P.hole_le F hpos he
    simp only [he, if_true, true_and]
    split_ifs <;> omega
  · have : P.ε = 0 := by omega
    simp only [this, if_false, false_and, zero_ne_one]
    omega

theorem stepA (F : P.Facts) (hpos : Position P) :
    4 * (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) + 2 * P.ε + 2 * P.a + P.τ + 1 +
      2 * P.θ + 12 * P.H + 2 * P.zv = 2 * P.c + 4 * P.h + 6 * P.ι + 2 * P.n + 4 * P.F := by
  have q2 := P.r2_par F hpos; have q3 := P.r3_par F hpos
  have q4 := P.r4_par F hpos; have q5 := P.w_par F hpos
  have e23 := P.r23_eq F hpos; have e4 := P.r4_eq F hpos; have e1 := P.r1sum_eq F hpos
  have hw : P.wLen + 2 * P.H + P.zv = P.c + P.h + P.ι := by have := hpos.w; unfold wLen; omega
  have hr1 : P.r1Len = P.c + 2 * P.h + 2 * P.ι := rfl
  have ho : P.oDom0 = (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 + P.r3Len / 2 + 1 +
    P.r4Len / 2 := rfl
  have hθ : P.θ ≤ 1 := by unfold θ; split_ifs <;> omega
  generalize (P.r1Pieces.map Prod.snd).sum = R1 at *
  omega

theorem quads_par (F : P.Facts) (hpos : Position P) :
    (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 = 0 := by
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨
      (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> omega
  obtain ⟨s1, s2, s3, s4⟩ := P.S_eqs F hpos
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have hσ' : P.σ % 2 = 1 ∧ 2 * P.n < 4 * P.σ ∧ 4 * P.σ ≤ 2 * P.n + 8 := by
    have := F.hσ; omega
  have hτ' : P.τ % 2 = 1 ∧ P.τ ≤ P.n ∧ P.n < P.τ + 2 := by
    have := F.hτ; have := F.hn; omega
  exact quads_arith P.n P.m P.F P.H Q fb P.c P.h P.ι P.ε P.a P.τ P.σ P.S P.θ P.zv _ _
    (P.stepA F hpos) s2 s3 s4 (P.r1_par F hpos) hσ' hτ' F.hFm h1 h2 h3 h4 F.hε F.hι
    F.hθ F.hzv h6

end Params

theorem parity_spec (n : ℕ) (hn : n₀ ≤ n) (hpos : PositionSpec n) : ParitySpec n := by
  unfold n₀ at hn
  have F := Params.facts_of n hn
  exact ⟨(params n).r1_par F hpos, (params n).r2_par F hpos, (params n).r3_par F hpos,
    (params n).r4_par F hpos, (params n).w_par F hpos, (params n).quads_par F hpos⟩

/-- **`ParityObl`** -/
theorem parity_obl : ParityObl := fun n hn _ hpos => parity_spec n hn hpos

end PowerProducts.Slide
