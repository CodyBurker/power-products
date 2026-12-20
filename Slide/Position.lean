import Slide.Count
import Slide.Layout

/-!
# Position inequalities of the slide design (agent LC)

For `P := params n` with `4096 ≤ n` (`N = 2n ≥ 8192`): the counts `m`, `F`, `H` as two-sided
linear bounds (§1), the honesty of every truncated subtraction / division of `Slide/Layout.lean`
(§2), G's position inequalities P1–P7 (PROOF.md §4) and the block order on both chains (§3),
the square in R1 (§4), and the closure / bank inequalities (§5). See `Slide/POSITION_LOG.md`.

Every statement about `params n` is closed by `omega` from three fact lemmas:
`defs` (the definitions of `Layout` as equations, `rfl`), `flags` (the `if`s as disjunctions) and
`pfacts` (closed forms of `σ`, `τ`, the counts, `log₂`, `p`).
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-! ## 1. Counts of the adjusted columns -/

/-- `log₂ N ≤ 12 + N/8192` (tight at `N = 2^13, 2^14`). -/
theorem log_sub12 (N : ℕ) : 8192 * (Nat.log 2 N - 12) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have key : ∀ L, 8192 * (L - 12) ≤ 2 ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ]
      rcases Nat.lt_or_ge L 13 with h | h
      · rcases Nat.lt_or_ge L 12 with h' | h'
        · rw [show L + 1 - 12 = 0 by omega]; simp
        · have : L = 12 := by omega
          subst this; norm_num
      · have : 2 ^ 13 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h
        omega
  exact (key _).trans (Nat.pow_log_le_self 2 hN.ne')

theorem use_eq_height (n k : ℕ) (h1 : k ≠ 1) (hp : k ≠ sqp n) :
    use n k = height (2 * n) k := by
  simp [use, start, h1, hp]

/-- `use n` differs from `height (2n)` on at most two columns (`1` and `sqp n`). -/
theorem countP_use_ne (n : ℕ) :
    (oddCols (2 * n)).countP (fun k => use n k ≠ height (2 * n) k) ≤ 2 := by
  have hnd : (oddCols (2 * n)).Nodup := List.Nodup.filter _ List.nodup_range'
  rw [List.countP_eq_length_filter]
  have hsub : ((oddCols (2 * n)).filter (fun k => use n k ≠ height (2 * n) k)).toFinset ⊆
      {1, sqp n} := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hk.2 (use_eq_height n k hc.1 hc.2)
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem classCount_odd (u : ℕ → ℕ) (l : List ℕ) :
    classCount u l 1 + classCount u l 3 = l.countP (fun k => u k % 2 = 1) := by
  induction l with
  | nil => simp [classCount]
  | cons a l ih =>
    unfold classCount at ih ⊢
    simp only [List.countP_cons]
    by_cases h1 : u a % 4 = 1
    · have h2 : u a % 2 = 1 := by omega
      have h3 : ¬ u a % 4 = 3 := by omega
      simp [h1, h2, h3]; omega
    · by_cases h3 : u a % 4 = 3
      · have h2 : u a % 2 = 1 := by omega
        simp [h1, h2, h3]; omega
      · have h2 : ¬ u a % 2 = 1 := by omega
        simp [h1, h2, h3]; omega

/-- the odd count moves by at most `j` when `use` changes on at most `j` columns -/
theorem oddCount_diff (u u' : ℕ → ℕ) (l : List ℕ) (j : ℕ)
    (hj : l.countP (fun k => u k ≠ u' k) ≤ j) :
    classCount u l 1 + classCount u l 3 ≤ classCount u' l 1 + classCount u' l 3 + j ∧
    classCount u' l 1 + classCount u' l 3 ≤ classCount u l 1 + classCount u l 3 + j := by
  rw [classCount_odd, classCount_odd]
  have hj' : l.countP (fun k => u' k ≠ u k) = l.countP (fun k => u k ≠ u' k) :=
    List.countP_congr (fun k _ => by simp only [decide_eq_true_eq]; exact ne_comm)
  have e1 := countP_le_add (fun k => decide (u k % 2 = 1)) (fun k => decide (u' k % 2 = 1))
    (fun k => decide (u k ≠ u' k)) (by
      intro a h1 h2
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq] at h1 h2 ⊢
      intro he; exact h2 (he ▸ h1)) l
  have e2 := countP_le_add (fun k => decide (u' k % 2 = 1)) (fun k => decide (u k % 2 = 1))
    (fun k => decide (u' k ≠ u k)) (by
      intro a h1 h2
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq] at h1 h2 ⊢
      intro he; exact h2 (he ▸ h1)) l
  constructor <;> omega

/-- **Counts of `params n`** (`N = 2n`, `L = ⌊log₂ N⌋`): Lemma C3 for the usable heights
(two changed columns). -/
theorem params_counts (n : ℕ) :
    60 * (params n).F ≤ 2 * n + 60 * (Nat.log 2 (2 * n) / 4) + 120 ∧
    2 * n ≤ 60 * (params n).F + 60 * (Nat.log 2 (2 * n) / 4) + 183 ∧
    120 * (params n).H ≤ 2 * n + 120 * ((Nat.log 2 (2 * n) + 5 - 6) / 4) + 240 ∧
    2 * n ≤ 120 * (params n).H + 120 * ((Nat.log 2 (2 * n) + 5 - 6) / 4) + 367 ∧
    12 * (params n).m ≤ 2 * n + 12 * (Nat.log 2 (2 * n) / 4 + (Nat.log 2 (2 * n) + 2) / 4) + 24 ∧
    2 * n ≤ 12 * (params n).m + 12 * (Nat.log 2 (2 * n) / 4 + (Nat.log 2 (2 * n) + 2) / 4) + 48 := by
  have hj := countP_use_ne n
  have ha := count_adjusted (2 * n) 2 (use n) hj
  have ho := oddCount_diff (use n) (height (2 * n)) (oddCols (2 * n)) 2 hj
  have hodd := count_odd (2 * n)
  show 60 * classCount (use n) (oddCols (2 * n)) 1 ≤ _ ∧ _
  simp only [params]
  omega

/-! ## Fact lemmas

`Base P` collects what the position inequalities use about the parameters, in a form without
truncated subtraction; `base_params` proves it for `params n`, `4096 ≤ n`. The theorems of §2–§5
are stated for an arbitrary `P` with `Base P` (so `omega` never sees `params n` unfolded) and
instantiated for `params n` at the end. -/

structure Base (P : Params) : Prop where
  n4096 : 4096 ≤ P.n
  sig : P.σ = 2 * ((2 * P.n / 4 + 1) / 2) + 1
  tau : P.τ + 1 = 2 * ((2 * P.n / 2 + 1) / 2)
  tl13 : 13 ≤ P.tl
  tlN : 8192 * P.tl ≤ 2 * P.n + 98304
  F1 : 60 * P.F ≤ 2 * P.n + 60 * (P.tl / 4) + 120
  F2 : 2 * P.n ≤ 60 * P.F + 60 * (P.tl / 4) + 183
  H1 : 120 * P.H + 120 ≤ 2 * P.n + 120 * ((P.tl + 3) / 4) + 240
  H2 : 2 * P.n + 120 ≤ 120 * P.H + 120 * ((P.tl + 3) / 4) + 367
  m1 : 12 * P.m ≤ 2 * P.n + 12 * (P.tl / 4 + (P.tl + 2) / 4) + 24
  m2 : 2 * P.n ≤ 12 * P.m + 12 * (P.tl / 4 + (P.tl + 2) / 4) + 48
  podd : P.p % 2 = 1
  p63 : 63 ≤ P.p
  p64 : 64 * P.p ≤ P.n
  pp1 : P.p * P.p ≤ P.n
  pp2 : P.n < P.p * P.p + 4 * P.p + 4
  psq : Nat.sqrt P.n ≤ P.p + 1

theorem base_params (n : ℕ) (hn : 4096 ≤ n) : Base (params n) := by
  have hc := params_counts n
  have hl : 13 ≤ Nat.log 2 (2 * n) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
  have hl2 := log_sub12 (2 * n)
  obtain ⟨h1, h2, h3⟩ := sqp_spec n (by omega)
  have h3' : n < sqp n * sqp n + 4 * sqp n + 4 := by nlinarith
  have h63 : 63 ≤ sqp n := by
    by_contra hc
    have : sqp n + 2 ≤ 63 := by omega
    have : (sqp n + 2) * (sqp n + 2) ≤ 63 * 63 := Nat.mul_le_mul this this
    omega
  have h64 : 64 * sqp n ≤ n := by
    rcases Nat.lt_or_ge (sqp n) 64 with h | h
    · omega
    · have : 64 * sqp n ≤ sqp n * sqp n := Nat.mul_le_mul_right _ h
      omega
  have hsq : Nat.sqrt n ≤ sqp n + 1 := by unfold sqp; split_ifs <;> omega
  have e1 : (Nat.log 2 (2 * n) + 5 - 6) / 4 + 1 = (Nat.log 2 (2 * n) + 3) / 4 := by omega
  have htl : (params n).tl = Nat.log 2 (2 * n) := rfl
  have hpn : (params n).n = n := rfl
  have hτ : (params n).τ = 2 * ((2 * n / 2 + 1) / 2) - 1 := rfl
  have hpp : (params n).p = sqp n := rfl
  constructor <;> simp only [htl, hpn, hpp] <;> first | rfl | omega

/-- the residue flags and slide (t) as disjunctions (for `omega`) -/
theorem flags (P : Params) :
    (P.n % 4 = 1 ∧ P.ε = 1 ∨ P.n % 4 ≠ 1 ∧ P.ε = 0) ∧
    (P.n % 8 = 2 ∧ P.ι = 1 ∨ P.n % 8 ≠ 2 ∧ P.ι = 0) ∧
    ((P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7) ∧ P.θ = 1 ∨
      ¬ (P.n % 8 = 1 ∨ P.n % 8 = 2 ∨ P.n % 8 = 4 ∨ P.n % 8 = 7) ∧ P.θ = 0) ∧
    ((P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5) ∧ P.zv = 1 ∨
      ¬ (P.n % 8 = 0 ∨ P.n % 8 = 3 ∨ P.n % 8 = 5) ∧ P.zv = 0) ∧
    ((2 * P.a + 1 + 3 * P.σ) % 4 = 0 ∧ P.t6 = 0 ∨ (2 * P.a + 1 + 3 * P.σ) % 4 ≠ 0 ∧ P.t6 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Params.ε; split_ifs <;> simp_all
  · unfold Params.ι; split_ifs <;> simp_all
  · unfold Params.θ; split_ifs with h <;> simp_all
  · unfold Params.zv; split_ifs with h <;> simp_all
  · unfold Params.t6; split_ifs <;> simp_all

/-! ## 2. Honesty of the truncated operations, P1–P7, the block order -/

namespace Params
variable {P : Params} (B : Base P)
include B

/-- linear facts on `σ`, `τ` and the flags (no `mod`, no case splits for `omega`) -/
theorem lite : 2 * P.n < 4 * P.σ ∧ 4 * P.σ ≤ 2 * P.n + 8 ∧ P.τ ≤ P.n ∧ P.n ≤ P.τ + 1 ∧
    P.ε ≤ 1 ∧ P.ι ≤ 1 ∧ P.θ ≤ 1 ∧ P.zv ≤ 1 ∧ P.t6 ≤ 1 ∧ P.h ≤ 1 := by
  have hs := B.sig; have ht := B.tau; have hn := B.n4096
  have hh : P.h = (P.S + P.m + P.ι) % 2 := rfl
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · unfold Params.ε; split_ifs <;> omega
  · unfold Params.ι; split_ifs <;> omega
  · unfold Params.θ; split_ifs <;> omega
  · unfold Params.zv; split_ifs <;> omega
  · unfold Params.t6; split_ifs <;> omega

/-- `σ`, `τ` are odd -/
theorem par : P.σ % 2 = 1 ∧ P.τ % 2 = 1 := by
  have hs := B.sig; have ht := B.tau; have hn := B.n4096
  omega

/-- the counts, linear in `tl` (no divisions) -/
theorem lin : 4096 ≤ P.n ∧ 13 ≤ P.tl ∧ 8192 * P.tl ≤ 2 * P.n + 98304 ∧
    60 * P.F ≤ 2 * P.n + 15 * P.tl + 120 ∧ 2 * P.n ≤ 60 * P.F + 15 * P.tl + 183 ∧
    120 * P.H ≤ 2 * P.n + 30 * P.tl + 210 ∧ 2 * P.n ≤ 120 * P.H + 30 * P.tl + 337 ∧
    12 * P.m ≤ 2 * P.n + 6 * P.tl + 30 ∧ 2 * P.n ≤ 12 * P.m + 6 * P.tl + 54 := by
  obtain ⟨b1, -, -, b4, b5, b6, b7, b8, b9, b10, b11, -⟩ := B
  refine ⟨b1, b4, b5, by omega, by omega, by omega, by omega, by omega, by omega⟩

set_option hygiene false in
/-- the linear facts as hypotheses -/
macro "base" : tactic => `(tactic| (obtain ⟨_l1, _l2, _l3, _l4, _l5, _l6, _l7, _l8, _l9, _l10⟩ := lite B; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8, _b9⟩ := lin B))

/-- `S` honest: `σ + 2 ≤ τ`, `2S + σ = τ + 2` -/
theorem honest_S : P.σ + 2 ≤ P.τ ∧ 2 * P.S + P.σ = P.τ + 2 := by
  have : P.S = (P.τ - P.σ) / 2 + 1 := rfl
  have := par B; have := lite B; have := B.n4096
  omega

/-- `c` honest: `S = c + m + ε + h + ι` -/
theorem honest_c : P.c + P.m + P.ε + P.h + P.ι = P.S := by
  have := honest_S B
  have : P.c = P.S - (P.m + P.ε + P.h + P.ι) := rfl
  base; omega

/-- `a` honest: `m = a + ι + c` -/
theorem honest_a : P.a + P.ι + P.c = P.m := by
  have := honest_S B; have := honest_c B
  have : P.a = P.m - P.ι - P.c := rfl
  base; omega

/-- the clean linear equations of the layout (all honest) -/
theorem clean : 2 * P.S + P.σ = P.τ + 2 ∧ P.c + P.m + P.ε + P.h + P.ι = P.S ∧
    P.a + P.ι + P.c = P.m ∧
    P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε ∧ P.bLow + 2 = 3 * P.σ + 2 * P.a ∧
    P.y0 + 1 + 2 * P.t6 = P.x0 ∧ P.cS0 = P.σ + 2 * P.a + 2 * P.ε ∧
    P.cB0 = P.τ + 2 + 2 * P.h ∧ P.r1Start = P.cS0 + 2 * P.c ∧
    P.r1Len = P.c + 2 * P.h + 2 * P.ι ∧ P.r2Start = P.cB0 + 2 * P.c ∧
    P.r3Start = P.y0 + 8 * P.H ∧ P.r4Start = 3 * P.σ + 4 * P.a + 2 ∧
    P.wStart = P.x0 + 8 * P.H ∧ P.sF = P.σ + 2 * P.F ∧ P.e = P.σ + 2 * P.a := by
  have h1 := honest_S B; have h2 := honest_c B; have h3 := honest_a B; have := lite B
  have : P.bLow = 3 * P.σ + 2 * P.a - 2 := rfl
  have : P.y0 = P.x0 - 1 - 2 * P.t6 := rfl
  have : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε := rfl
  refine ⟨h1.2, h2, h3, rfl, by omega, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

set_option hygiene false in
/-- `base` and `clean` as hypotheses -/
macro "cbase" : tactic => `(tactic| (obtain ⟨_c1, _c2, _c3, _c4, _c5, _c6, _c7, _c8, _c9, _c10, _c11, _c12, _c13, _c14, _c15, _c16⟩ := clean B; base))

/-- **P2** `a − F ≥ 1` (the A-triples exist; the parity switch triple `i = F`) -/
theorem pos_P2 : P.F + 1 ≤ P.a := by
  cbase; omega

/-- **P3** `F ≥ 2` (the domino `D`) -/
theorem pos_P3 : 2 ≤ P.F := by
  base; omega

/-- **P1** `c ≥ 2p + 3` and `c ≥ 2⌊√n⌋ + 1` (the square in R1); also `n ≤ 16c` -/
theorem pos_P1 : 2 * P.p + 3 ≤ P.c ∧ 2 * Nat.sqrt P.n + 1 ≤ P.c ∧ P.n ≤ 16 * P.c := by
  have hp := B.p64; have hs := B.psq
  cbase; omega

/-- **P4** `|R2| ≥ 0`: `r2Start ≤ y0` -/
theorem pos_P4 : P.r2Start ≤ P.y0 := by
  cbase; omega

/-- **P5** `|R3| ≥ 4`: `r3Start + 8 ≤ bLow` -/
theorem pos_P5 : P.r3Start + 8 ≤ P.bLow := by
  cbase; omega

/-- R4 is nonempty-or-empty honestly: `r4Start + 2θ ≤ N + 1` -/
theorem pos_r4 : P.r4Start + 2 * P.θ ≤ 2 * P.n + 1 := by
  cbase; omega

/-- **P6** `|W| ≥ 3`: `2H + 3 ≤ c + h + ι` -/
theorem pos_P6 : 2 * P.H + 3 ≤ P.c + P.h + P.ι := by
  cbase; omega

/-- **P7** `|R4| ≥ 2F − |W| + 3`, with `|R4| = (N + 1 − 2θ − r4Start)/2`, `|W| = c + h + ι − 2H`:
`2·(2F + 3 + 2H) + r4Start + 2θ ≤ N + 1 + 2(c + h + ι)` -/
theorem pos_P7 : 2 * (2 * P.F + 3 + 2 * P.H) + P.r4Start + 2 * P.θ ≤
    2 * P.n + 1 + 2 * (P.c + P.h + P.ι) := by
  cbase; omega

end Params

end PowerProducts.Slide
