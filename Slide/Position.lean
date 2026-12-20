import Slide.Count
import Slide.Spec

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
theorem pos_countP_use_ne (n : ℕ) :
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
      simp [h1, h2]; omega
    · by_cases h3 : u a % 4 = 3
      · have h2 : u a % 2 = 1 := by omega
        simp [h2, h3]; omega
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
  have hj := pos_countP_use_ne n
  have ha := count_adjusted (2 * n) 2 (use n) hj
  have ho := oddCount_diff (use n) (height (2 * n)) (oddCols (2 * n)) 2 hj
  have hodd := count_odd (2 * n)
  show 60 * classCount (use n) (oddCols (2 * n)) 1 ≤ _ ∧ _
  simp only [params]
  omega

/-! ## Fact lemmas

`PosBase P` collects what the position inequalities use about the parameters, in a form without
truncated subtraction; `base_params` proves it for `params n`, `4096 ≤ n`. The theorems of §2–§5
are stated for an arbitrary `P` with `PosBase P` (so `omega` never sees `params n` unfolded) and
instantiated for `params n` at the end. -/

structure PosBase (P : Params) : Prop where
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

theorem base_params (n : ℕ) (hn : 4096 ≤ n) : PosBase (params n) := by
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
variable {P : Params} (B : PosBase P)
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
local macro "lc_base" : tactic => `(tactic| (obtain ⟨_l1, _l2, _l3, _l4, _l5, _l6, _l7, _l8, _l9, _l10⟩ := lite B; obtain ⟨_b1, _b2, _b3, _b4, _b5, _b6, _b7, _b8, _b9⟩ := lin B))

/-- `S` honest: `σ + 2 ≤ τ`, `2S + σ = τ + 2` -/
theorem honest_S : P.σ + 2 ≤ P.τ ∧ 2 * P.S + P.σ = P.τ + 2 := by
  have : P.S = (P.τ - P.σ) / 2 + 1 := rfl
  have := par B; have := lite B; have := B.n4096
  omega

/-- `c` honest: `S = c + m + ε + h + ι` -/
theorem honest_c : P.c + P.m + P.ε + P.h + P.ι = P.S := by
  have key : P.m + P.ε + P.h + P.ι ≤ P.S := by
    have := (honest_S B).2
    lc_base; linarith
  have : P.c = P.S - (P.m + P.ε + P.h + P.ι) := rfl
  omega

/-- `a` honest: `m = a + ι + c` -/
theorem honest_a : P.a + P.ι + P.c = P.m := by
  have key : P.ι + P.c ≤ P.m := by
    have := (honest_S B).2; have := honest_c B
    lc_base; linarith
  have : P.a = P.m - P.ι - P.c := rfl
  omega

/-- the clean linear equations of the layout (all honest) -/
theorem clean : 2 * P.S + P.σ = P.τ + 2 ∧ P.c + P.m + P.ε + P.h + P.ι = P.S ∧
    P.a + P.ι + P.c = P.m ∧
    P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε ∧ P.bLow + 2 = 3 * P.σ + 2 * P.a ∧
    P.y0 + 1 + 2 * P.t6 = P.x0 ∧ P.cS0 = P.σ + 2 * P.a + 2 * P.ε ∧
    P.cB0 = P.τ + 2 + 2 * P.h ∧ P.r1Start = P.cS0 + 2 * P.c ∧
    P.r1Len = P.c + 2 * P.h + 2 * P.ι ∧ P.r2Start = P.cB0 + 2 * P.c ∧
    P.r3Start = P.y0 + 8 * P.H ∧ P.r4Start = 3 * P.σ + 4 * P.a + 2 ∧
    P.wStart = P.x0 + 8 * P.H ∧ P.sF = P.σ + 2 * P.F ∧ P.e = P.σ + 2 * P.a := by
  have h1 := honest_S B; have h2 := honest_c B; have h3 := honest_a B
  have hσ := (par B).1; have ht6 := (lite B).2.2.2.2.2.2.2.2.1
  have hσ2 := (lite B).1; have hn := B.n4096
  have : P.bLow = 3 * P.σ + 2 * P.a - 2 := rfl
  have : P.y0 = P.x0 - 1 - 2 * P.t6 := rfl
  have : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε := rfl
  refine ⟨h1.2, h2, h3, rfl, by omega, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

set_option hygiene false in
/-- `base` and `clean` as hypotheses -/
local macro "lc_cbase" : tactic => `(tactic| (obtain ⟨_c1, _c2, _c3, _c4, _c5, _c6, _c7, _c8, _c9, _c10, _c11, _c12, _c13, _c14, _c15, _c16⟩ := clean B; lc_base))

/-! ### P1–P7 (G's PROOF.md §4.2), by `linarith` from the linear facts -/

/-- **P2** `a − F ≥ 1` (the A-triples exist; the parity switch triple `i = F`) -/
theorem pos_P2 : P.F + 1 ≤ P.a := by
  lc_cbase; linarith

/-- **P3** `F ≥ 2` (the domino `D`) -/
theorem pos_P3 : 2 ≤ P.F := by
  lc_base; linarith

/-- **P1** `c ≥ 2p + 3` and `c ≥ 2⌊√n⌋ + 1` (the square in R1); also `n ≤ 16c`, `96 ≤ c` -/
theorem pos_P1 : 2 * P.p + 3 ≤ P.c ∧ 2 * Nat.sqrt P.n + 1 ≤ P.c ∧ P.n ≤ 16 * P.c ∧ 96 ≤ P.c := by
  have hp := B.p64; have hs := B.psq
  lc_cbase
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **P4** `|R2| ≥ 0`: `r2Start ≤ y0` (with margin: `r2Start + 400 ≤ y0`) -/
theorem pos_P4 : P.r2Start + 400 ≤ P.y0 := by
  lc_cbase; linarith

/-- **P5** `|R3| ≥ 4`: `r3Start + 8 ≤ bLow` (with margin `+ 600`) -/
theorem pos_P5 : P.r3Start + 608 ≤ P.bLow := by
  lc_cbase; linarith

/-- R4: `r4Start + 2θ + 400 ≤ N + 1` (so `|R4| ≥ 200`) -/
theorem pos_r4 : P.r4Start + 2 * P.θ + 400 ≤ 2 * P.n + 1 := by
  lc_cbase; linarith

/-- **P6** `|W| ≥ 3`: `2H + 3 ≤ c + h + ι` -/
theorem pos_P6 : 2 * P.H + 3 ≤ P.c + P.h + P.ι := by
  lc_cbase; linarith

/-- **P7** `|R4| ≥ 2F − |W| + 3`, with `|R4| = (N + 1 − 2θ − r4Start)/2`, `|W| = c + h + ι − 2H`:
`2·(2F + 3 + 2H) + r4Start + 2θ ≤ N + 1 + 2(c + h + ι)` -/
theorem pos_P7 : 2 * (2 * P.F + 3 + 2 * P.H) + P.r4Start + 2 * P.θ ≤
    2 * P.n + 1 + 2 * (P.c + P.h + P.ι) := by
  lc_cbase; linarith

/-! ### Honest run lengths and the block order on both chains -/

/-- `r2Start + 2·r2Len = y0`, `r3Start + 2·r3Len = bLow`, `r4Start + 2·r4Len + 2θ = N + 1`,
`wLen + 2H + zv = c + h + ι`, and the lower bounds `200 ≤ r2Len`, `304 ≤ r3Len`, `200 ≤ r4Len` -/
theorem honest_runs : P.r2Start + 2 * P.r2Len = P.y0 ∧ P.r3Start + 2 * P.r3Len = P.bLow ∧
    P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 ∧ P.wLen + 2 * P.H + P.zv = P.c + P.h + P.ι ∧
    200 ≤ P.r2Len ∧ 304 ≤ P.r3Len ∧ 200 ≤ P.r4Len := by
  have p4 := pos_P4 B; have p5 := pos_P5 B; have r4 := pos_r4 B; have p6 := pos_P6 B
  obtain ⟨-, -, -, e4, e5, e6, -, e8, -, -, e11, e12, e13, -, -, -⟩ := clean B
  have hp := par B
  have hz := (lite B).2.2.2.2.2.2.2.1
  have : P.r2Len = (P.y0 - P.r2Start) / 2 := rfl
  have : P.r3Len = (P.bLow - P.r3Start) / 2 := rfl
  have : P.r4Len = (2 * P.n + 1 - 2 * P.θ - P.r4Start) / 2 := rfl
  have : P.wLen = P.c + P.h + P.ι - 2 * P.H - P.zv := rfl
  omega

/-- **Block order, O chain** (G's §3.3 table, rows 1–13): A-run `s` (`a`) · `e` (`ε`) · C-run `s′`
(`c`) · R1 · C-run `b′` (`c`) · R2 · six O-part (`4H`) · R3 · A-run `b` (`a − F`) · domino D (2) ·
fives' `b + 4` (`F`) · R4 · `N − 1` (`θ`). Each start is the previous start plus twice the
previous length; the chain is `σ, σ + 2, …, N − 1`. -/
theorem order_O :
    P.σ + 2 * P.a + 2 * P.ε = P.cS0 ∧ P.cS0 + 2 * P.c = P.r1Start ∧
    P.r1Start + 2 * P.r1Len = P.cB0 ∧ P.cB0 + 2 * P.c = P.r2Start ∧
    P.r2Start + 2 * P.r2Len = P.y0 ∧ P.y0 + 2 * (4 * P.H) = P.r3Start ∧
    P.r3Start + 2 * P.r3Len = P.bLow ∧ P.bLow + 2 * (P.a - P.F) = P.domStart ∧
    P.domStart + 2 * 2 + 2 * P.F = P.r4Start ∧
    P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 ∧ P.σ % 2 = 1 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, -, -, -⟩ := clean B
  obtain ⟨h1, h2, h3, -⟩ := honest_runs B
  have p2 := pos_P2 B
  have : P.domStart = P.bLow + 2 * (P.a - P.F) := rfl
  have hp := par B
  omega

/-- **Block order, V chain** (rows 1–6): A-run `v` (`a`) · `2e` (`ε`) · six V-part (`2H`) ·
W (`wLen + zv`) · C-run `v′` (`c`) · `N − 2 = 2τ` (`ι`); the chain is `2σ, 2σ + 4, …, 2τ`. -/
theorem order_V :
    2 * P.σ + 4 * P.a + 4 * P.ε = P.x0 ∧ P.x0 + 4 * (2 * P.H) = P.wStart ∧
    P.wStart + 4 * (P.wLen + P.zv) + 4 * P.c + 4 * P.ι = 2 * P.τ + 4 := by
  obtain ⟨c1, c2, c3, c4, -, -, -, -, -, -, -, -, -, c14, -, -⟩ := clean B
  obtain ⟨-, -, -, h4, -⟩ := honest_runs B
  omega

/-- the other honest subtractions: `vF`, `domStart`, `y0` -/
theorem honest_misc : P.vF + 4 * P.F + 4 = 2 * P.σ + 4 * P.a ∧
    P.domStart + 2 * P.F = P.bLow + 2 * P.a ∧ P.cB0 = P.cS0 + 4 * (P.c + P.h + P.ι) := by
  obtain ⟨c1, c2, c3, -, -, -, c7, c8, -⟩ := clean B
  have p2 := pos_P2 B
  have : P.vF = 2 * P.σ + 4 * (P.a - P.F - 1) := rfl
  have : P.domStart = P.bLow + 2 * (P.a - P.F) := rfl
  omega

/-! ### The square -/

/-- **The square lies in R1** (`ε = 1`): `r1Start < p² ≤ top of R1`, `p² ≡ r1Start (mod 2)`,
`r1Start + 2·holeOff = p²`; and column `p` has room (`3 ≤ p`, `16p ≤ N`). -/
theorem square_mem_R1 (hε : P.ε = 1) :
    P.r1Start < P.sq ∧ P.sq + 2 ≤ P.r1Start + 2 * P.r1Len ∧ P.r1Start + 2 * P.holeOff = P.sq ∧
    3 ≤ P.p ∧ 16 * P.p ≤ 2 * P.n := by
  have hsq : P.sq = P.p * P.p := rfl
  have hodd : P.sq % 2 = 1 := by
    rw [hsq, Nat.mul_mod, B.podd]
  obtain ⟨c1, c2, c3, -, -, -, c7, c8, c9, c10, -⟩ := clean B
  have p1 := pos_P1 B
  have hp := par B
  have hl := lite B
  have h1 := B.pp1; have h2 := B.pp2; have h3 := B.p63; have h4 := B.p64
  have : P.holeOff = (P.sq - P.r1Start) / 2 := rfl
  rw [← hsq] at h1 h2
  omega

/-! ### AP quads and the bank -/

omit B in
theorem length_apStarts (a k : ℕ) : (apStarts a k).length = k / 2 := by simp [apStarts]

omit B in
/-- the AP quads of R2, R3 (after the window quad) and R4 -/
theorem apA_length_ge :
    P.r2Len / 2 / 2 + (P.r3Len / 2 - 2) / 2 + P.r4Len / 2 / 2 ≤ P.apA.length := by
  unfold Params.apA Params.Os
  simp only [List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, length_apStarts]
  unfold Params.r3Pieces
  split_ifs <;> simp only [List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.append_nil, length_apStarts] <;> omega

omit B in
/-- `recuts ≤ F/2` -/
theorem recuts_le : 2 * P.recuts ≤ P.F := by
  unfold Params.recuts; omega

omit B in
/-- `|bank| = |apA| − recuts` -/
theorem bank_length : P.bank.length = P.apA.length - P.recuts := by
  simp [Params.bank]

/-- **pairs**: enough pairs of difference 4 for the fives -/
theorem pairs_enough : P.F ≤ P.pairs4.length + 2 * P.apA.length := by
  have ha := apA_length_ge (P := P)
  obtain ⟨-, -, -, -, h5, -, h7⟩ := honest_runs B
  have e1 : P.r2Len ≤ 4 * (P.r2Len / 2 / 2) + 3 := by omega
  have e3 : P.r4Len ≤ 4 * (P.r4Len / 2 / 2) + 3 := by omega
  have hF : 2 * P.F + 12 ≤ P.r2Len + P.r4Len := by
    obtain ⟨h1, -, h3, -⟩ := honest_runs B
    lc_cbase; linarith
  omega

/-- **The bank** (numeric): `K ≥ 2`, `4(c + h + ι) ≤ 10K`, `6n ≤ 10K + 4c(c + h + ι)`
(`K = |bank|`) -/
theorem bank_numeric :
    2 ≤ P.bank.length ∧ 4 * (P.c + P.h + P.ι) ≤ 10 * P.bank.length ∧
    6 * P.n ≤ 10 * P.bank.length + P.c * (4 * (P.c + P.h + P.ι)) := by
  have ha := apA_length_ge (P := P)
  have hr := honest_runs B
  have hk := recuts_le (P := P)
  have hb := bank_length (P := P)
  have p1 := pos_P1 B
  have hK : 4 * (P.c + P.h + P.ι) + 20 ≤ 10 * P.bank.length := by
    have key : 4 * (P.c + P.h + P.ι) + 20 + 10 * P.recuts ≤
        10 * (P.r2Len / 2 / 2 + (P.r3Len / 2 - 2) / 2 + P.r4Len / 2 / 2) := by
      have e1 : 4 * (P.r2Len / 2 / 2) + 3 ≥ P.r2Len := by omega
      have e2 : 4 * ((P.r3Len / 2 - 2) / 2) + 11 ≥ P.r3Len := by omega
      have e3 : 4 * (P.r4Len / 2 / 2) + 3 ≥ P.r4Len := by omega
      have hk' : 2 * P.recuts ≤ P.F := hk
      obtain ⟨h1, h2, h3, -⟩ := hr
      lc_cbase; linarith
    omega
  refine ⟨by omega, by omega, ?_⟩
  have : 6 * P.n ≤ P.c * (4 * (P.c + P.h + P.ι)) := by
    have : 6 * P.n ≤ 24 * P.c * 4 := by omega
    calc 6 * P.n ≤ 96 * P.c := by omega
      _ ≤ P.c * (4 * P.c) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ P.c * (4 * (P.c + P.h + P.ι)) := Nat.mul_le_mul_left _ (by omega)
  omega

end Params

/-! ## The obligations of `Slide/Spec.lean` -/

/-- **PositionObl** (LA's `Slide/Spec.lean`) -/
theorem position_obl : PositionObl := by
  intro n hn _
  have B := base_params n hn
  have hc := (Params.pos_P1 B)
  refine ⟨by omega, Params.pos_P2 B, by have := Params.pos_P4 B; omega,
    by have := Params.pos_P5 B; omega, by have := Params.pos_r4 B; omega,
    by have := Params.pos_P6 B; have := (Params.lite B).2.2.2.2.2.2.2.1; omega,
    fun hε => (Params.square_mem_R1 B hε).1.le, Params.pairs_enough B⟩

/-- **BankObl** (LA's `Slide/Spec.lean`) -/
theorem bank_obl : BankObl := by
  intro n hn _ _ _
  have B := base_params n hn
  obtain ⟨h1, h2, h3⟩ := Params.bank_numeric B
  have hκ : (params n).κ = ((4 * ((params n).c + (params n).h + (params n).ι) : ℕ) : ℤ) := by
    have := (Params.honest_misc B).2.2
    unfold Params.κ; rw [this]; push_cast; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [hκ, abs_of_nonneg (by positivity)]; exact_mod_cast h2
  · rw [hκ, abs_of_nonneg (by positivity), Params.M]; exact_mod_cast h3

end PowerProducts.Slide
