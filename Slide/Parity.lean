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
  hFm := by show _ ≤ _ + _; omega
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

theorem quads_par (F : P.Facts) (hpos : Position P) :
    (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 = 0 := by
  have := hpos.c_pos; have := hpos.F_lt_a; have := hpos.w; have := hpos.sq
  have := hpos.r2; have := hpos.r3; have := hpos.r4
  have := F.hε; have := F.hι; have := F.hzv; have := F.hσ; have := F.hτ; have := F.hFm
  have := F.ht6; have := F.hθ; have := F.hsq
  obtain ⟨Q, fb, h1, h2, h3, h4⟩ := F.hcnt
  have h6 : (P.n % 8 = 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 1) ∨ (P.n % 8 ≠ 6 ∧ (if P.n % 8 = 6 then 1 else 0) = 0) := by split_ifs <;> simp_all
  have hr1 := P.r1Pieces_sum
  have hhp := P.holePairs_length
  have hr1' : (P.ε = 1 ∧ (P.r1Pieces.map Prod.snd).sum = P.holeOff / 2 + (P.r1Len - 1 - P.holeOff) / 2) ∨
      (P.ε ≠ 1 ∧ (P.r1Pieces.map Prod.snd).sum = P.r1Len / 2) := by
    rw [hr1]; split_ifs <;> simp_all
  have hhp' : ((P.ε = 1 ∧ P.holeOff % 2 = 1) ∧ P.holePairs.length = 1) ∨
      (¬(P.ε = 1 ∧ P.holeOff % 2 = 1) ∧ P.holePairs.length = 0) := by
    rw [hhp]; split_ifs <;> simp_all
  clear hr1 hhp
  unfold oDom0 r2Len r3Len r4Len wLen holeOff r1Len r1Start r2Start r3Start r4Start y0 bLow x0 cB0 cS0 a c h S at *
  omega

end Params

theorem parity_spec (n : ℕ) (hn : n₀ ≤ n) (hpos : PositionSpec n) : ParitySpec n := by
  unfold n₀ at hn
  have F := Params.facts_of n hn
  exact ⟨(params n).r1_par F hpos, (params n).r2_par F hpos, (params n).r3_par F hpos,
    (params n).r4_par F hpos, (params n).w_par F hpos, (params n).quads_par F hpos⟩

/-- **`ParityObl`** -/
theorem parity_obl : ParityObl := fun n hn _ hpos => parity_spec n hn hpos

end PowerProducts.Slide
