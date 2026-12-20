import Coins.Spec

/-!
# Coins — Lemma C3: class counts of column heights (agent LC), and `count_obl`

Everything up to `log_mul_le` is a **verbatim copy of `Slide/Count.lean`** (agent LC), put in
the namespace `PowerProducts.Coins`, so that `Coins/` does not import `Slide/`. The last section
(`useC`, `countP_useC_ne`, `count_spec`, `count_obl`; agent LF) transfers `count_adjusted` with
`j = 2` to the demand `T, F, H` of `Coins/Layout.lean` (columns `m ≥ 3`, column `p` one cell
shorter when `d = −1`).

LC's text:

`N = 2n`; the columns are the odd `k` with `4k ≤ N` (`oddCols N`), column `k` has height
`height N k = ⌊log₂(N/k)⌋ + 1 ≥ 3`. The number of columns whose height is `≡ r (mod 4)` is
`classCount (height N) (oddCols N) r` (LN's notation). We prove, in integer form,

| class          | density | bound (with `L = Nat.log 2 N`)                              |
|----------------|---------|-------------------------------------------------------------|
| `r = 1`        | `N/60`  | `60c ≤ N + 60·(L/4)`,       `N ≤ 60c + 60·(L/4) + 63`        |
| `r = 2`        | `N/120` | `120c ≤ N + 120·((L+5-6)/4)`, `N ≤ 120c + 120·((L+5-6)/4) + 127` |
| `r = 3`        | `N/15`  | `15c ≤ N + 15·((L+2)/4)`,   `N ≤ 15c + 15·((L+2)/4) + 15`    |
| `r = 0`        | `N/30`  | `30c ≤ N + 30·((L+1)/4)`,   `N ≤ 30c + 30·((L+1)/4) + 31`    |
| odd (`1`+`3`)  | `N/12`  | `12c ≤ N + 12·(L/4 + (L+2)/4)`, `N ≤ 12c + 12·(L/4+(L+2)/4) + 24` |

(the `(L+5-s)/4` is the number of heights `s, s+4, …` of the class that are `≤ L + 1`), the same
up to `j` for any `use` that differs from `height N` on at most `j` columns, and
`8192 ≤ N → 630 · Nat.log 2 N ≤ N`.

Method: `classCount = Σ_h [h ≡ r] c_h` (LN's `classCount_eq_sum`), reindexed as
`Σ_{j<K} c_{s+4j}`; `N/2^(h+1) ≤ c_h ≤ N/2^(h+1) + 1` (LN's `card_height_approx`); and the
geometric series `15·Σ_{j<K} ⌊M/16^j⌋ ∈ [16M − 15K − 16⌊M/16^K⌋, 16M]`.
-/

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame

/-- number of columns of height exactly `h` -/
def colsOfHeight (N h : ℕ) : ℕ := ((oddCols N).filter (fun k => height N k = h)).length

theorem height_ge_three {N k : ℕ} (hk : k ∈ oddCols N) : 3 ≤ height N k := by
  rw [mem_oddCols] at hk
  have := (lt_height (i := 2) (k := k) (N := N) (by omega) (by omega)).2 (by norm_num; omega)
  omega

theorem height_le_log (N k : ℕ) : height N k ≤ Nat.log 2 N + 1 := by
  unfold height
  have := Nat.log_mono_right (b := 2) (Nat.div_le_self N k)
  omega

theorem colsOfHeight_eq_zero {N h : ℕ} (hh : h < 3 ∨ Nat.log 2 N + 2 ≤ h) :
    colsOfHeight N h = 0 := by
  unfold colsOfHeight
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  intro k hk he
  have h1 := height_ge_three hk
  have h2 := height_le_log N k
  omega

theorem colsOfHeight_bounds (N h : ℕ) (hh : 3 ≤ h) :
    N / 2 ^ (h + 1) ≤ colsOfHeight N h ∧ colsOfHeight N h ≤ N / 2 ^ (h + 1) + 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 := ⟨h - 1, by omega⟩
  exact card_height_approx N L (by omega)

/-- Reindexing a sum over one residue class mod 4. -/
theorem sum_mod4 (f : ℕ → ℕ) (r : ℕ) (hr : r < 4) : ∀ M : ℕ,
    (∑ h ∈ Finset.range M, if h % 4 = r then f h else 0) =
      ∑ j ∈ Finset.range ((M + 3 - r) / 4), f (r + 4 * j)
  | 0 => by
      rw [show (0 + 3 - r) / 4 = 0 by omega]; simp
  | M + 1 => by
      rw [Finset.sum_range_succ, sum_mod4 f r hr M]
      split_ifs with h
      · rw [show (M + 1 + 3 - r) / 4 = (M + 3 - r) / 4 + 1 by omega, Finset.sum_range_succ,
          show r + 4 * ((M + 3 - r) / 4) = M by omega]
      · rw [show (M + 1 + 3 - r) / 4 = (M + 3 - r) / 4 by omega, add_zero]

/-- Truncating a sum whose terms vanish from `K₀` on. -/
theorem sum_trunc (f : ℕ → ℕ) {K₀ K : ℕ} (hf : ∀ j, K₀ ≤ j → f j = 0) (hK : K₀ ≤ K) :
    ∑ j ∈ Finset.range K, f j = ∑ j ∈ Finset.range K₀, f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [Finset.sum_range_add]
  simp only [hf _ (Nat.le_add_right _ _), Finset.sum_const_zero, add_zero]

/-- The geometric series `Σ_{j<K} ⌊M/16^j⌋`, both sides. -/
theorem geom16 : ∀ (K M : ℕ),
    15 * (∑ j ∈ Finset.range K, M / 16 ^ j) ≤ 16 * M ∧
    16 * M ≤ 15 * (∑ j ∈ Finset.range K, M / 16 ^ j) + 15 * K + 16 * (M / 16 ^ K)
  | 0, M => by simp
  | K + 1, M => by
      have ih := geom16 K (M / 16)
      have e : ∀ j, M / 16 ^ (j + 1) = M / 16 / 16 ^ j := fun j => by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [Finset.sum_range_succ', e K]
      simp only [e, pow_zero, Nat.div_one]
      have := Nat.div_add_mod M 16
      have := Nat.mod_lt M (show 16 > 0 by norm_num)
      omega

/-- Class sums `Σ_{j<K} c_{s+4j}` against the geometric series with `M = N / 2^(s+1)`. -/
theorem classSum_bounds (N s K : ℕ) (hs : 3 ≤ s) :
    (∑ j ∈ Finset.range K, (N / 2 ^ (s + 1)) / 16 ^ j) ≤
      ∑ j ∈ Finset.range K, colsOfHeight N (s + 4 * j) ∧
    ∑ j ∈ Finset.range K, colsOfHeight N (s + 4 * j) ≤
      (∑ j ∈ Finset.range K, (N / 2 ^ (s + 1)) / 16 ^ j) + K := by
  have e : ∀ j, N / 2 ^ (s + 4 * j + 1) = N / 2 ^ (s + 1) / 16 ^ j := fun j => by
    rw [Nat.div_div_eq_div_mul, ← show (2 : ℕ) ^ 4 = 16 by norm_num, ← pow_mul, ← pow_add]
    congr 2; ring
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [← e]; exact (colsOfHeight_bounds N _ (by omega)).1
  · calc ∑ j ∈ Finset.range K, colsOfHeight N (s + 4 * j)
        ≤ ∑ j ∈ Finset.range K, ((N / 2 ^ (s + 1)) / 16 ^ j + 1) := by
          apply Finset.sum_le_sum
          intro j _
          rw [← e]; exact (colsOfHeight_bounds N _ (by omega)).2
      _ = _ := by simp [Finset.sum_add_distrib]

/-- **Class count as a short class sum.** For `r < 4`, with `s` the least height `≥ 3` in the
class (`s = r + 4` for `r < 3`, `s = 3` for `r = 3`), the class count is
`Σ_{j < (L+5-s)/4} c_{s+4j}`, `L = Nat.log 2 N`. -/
theorem classCount_eq_classSum (N r s : ℕ) (hr : r < 4) (hs : s = if r = 3 then 3 else r + 4) :
    classCount (height N) (oddCols N) r =
      ∑ j ∈ Finset.range ((Nat.log 2 N + 5 - s) / 4), colsOfHeight N (s + 4 * j) := by
  have hlog : Nat.log 2 N ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · exact (Nat.log_lt_self 2 h.ne').le
  rw [classCount_eq_sum]
  change (∑ h ∈ Finset.range (N + 2), if h % 4 = r then colsOfHeight N h else 0) = _
  rw [← sum_trunc (fun h => if h % 4 = r then colsOfHeight N h else 0) (K := N + 6)
    (fun h hh => by simp [colsOfHeight_eq_zero (N := N) (h := h) (Or.inr (by omega))])
    (by omega), sum_mod4 (fun h => colsOfHeight N h) r hr]
  have hvan : ∀ j, (Nat.log 2 N + 5 - s) / 4 ≤ j → colsOfHeight N (s + 4 * j) = 0 :=
    fun j hj => colsOfHeight_eq_zero (Or.inr (by split_ifs at hs <;> omega))
  by_cases h3 : r = 3
  · simp only [h3, ↓reduceIte] at hs
    subst hs h3
    refine sum_trunc _ hvan ?_
    omega
  · simp only [h3, ↓reduceIte] at hs
    subst hs
    rw [show (N + 6 + 3 - r) / 4 = (N + 5 - r) / 4 + 1 by omega, Finset.sum_range_succ',
      colsOfHeight_eq_zero (Or.inl (by omega)), add_zero]
    simp only [show ∀ j, r + 4 * (j + 1) = r + 4 + 4 * j from fun j => by ring]
    refine sum_trunc _ hvan ?_
    omega

/-- The core estimate for one class: with `K = (L+5-s)/4` and `M = N / 2^(s+1)`,
`15·Σ ≤ 16M`, `16M ≤ 15·Σ + 15K`, `Σ ≤ c ≤ Σ + K`, and `2^(s+1)·M ≤ N < 2^(s+1)·(M+1)`. -/
theorem class_core (N r s : ℕ) (hr : r < 4) (hs : s = if r = 3 then 3 else r + 4) :
    ∃ S M : ℕ, 15 * S ≤ 16 * M ∧ 16 * M ≤ 15 * S + 15 * ((Nat.log 2 N + 5 - s) / 4) ∧
      S ≤ classCount (height N) (oddCols N) r ∧
      classCount (height N) (oddCols N) r ≤ S + (Nat.log 2 N + 5 - s) / 4 ∧
      2 ^ (s + 1) * M ≤ N ∧ N < 2 ^ (s + 1) * M + 2 ^ (s + 1) := by
  have hs3 : 3 ≤ s := by split_ifs at hs <;> omega
  set K := (Nat.log 2 N + 5 - s) / 4
  have g := geom16 K (N / 2 ^ (s + 1))
  have b := classSum_bounds N s K hs3
  rw [← classCount_eq_classSum N r s hr hs] at b
  have hz : N / 2 ^ (s + 1) / 16 ^ K = 0 := by
    rw [Nat.div_div_eq_div_mul, ← show (2 : ℕ) ^ 4 = 16 by norm_num, ← pow_mul, ← pow_add,
      Nat.div_eq_zero_iff_lt (by positivity)]
    calc N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      _ ≤ 2 ^ (s + 1 + 4 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hz, mul_zero, add_zero] at g
  refine ⟨_, N / 2 ^ (s + 1), g.1, g.2, b.1, b.2, Nat.mul_div_le N _, ?_⟩
  have := Nat.div_add_mod N (2 ^ (s + 1))
  have := Nat.mod_lt N (show 2 ^ (s + 1) > 0 by positivity)
  omega

/-! ## The class counts (`use = height N`) -/

/-- **Class 1 (density `1/60`).** -/
theorem count_class1 (N : ℕ) :
    60 * classCount (height N) (oddCols N) 1 ≤ N + 60 * (Nat.log 2 N / 4) ∧
    N ≤ 60 * classCount (height N) (oddCols N) 1 + 60 * (Nat.log 2 N / 4) + 63 := by
  obtain ⟨S, M, h1, h2, h3, h4, h5, h6⟩ := class_core N 1 5 (by norm_num) (by norm_num)
  norm_num at h5 h6 h2 h4
  constructor <;> omega

/-- **Class 2 (density `1/120`).** -/
theorem count_class2 (N : ℕ) :
    120 * classCount (height N) (oddCols N) 2 ≤ N + 120 * ((Nat.log 2 N + 5 - 6) / 4) ∧
    N ≤ 120 * classCount (height N) (oddCols N) 2 + 120 * ((Nat.log 2 N + 5 - 6) / 4) + 127 := by
  obtain ⟨S, M, h1, h2, h3, h4, h5, h6⟩ := class_core N 2 6 (by norm_num) (by norm_num)
  norm_num at h5 h6
  constructor <;> omega

/-- **Class 3 (density `1/15`).** -/
theorem count_class3 (N : ℕ) :
    15 * classCount (height N) (oddCols N) 3 ≤ N + 15 * ((Nat.log 2 N + 2) / 4) ∧
    N ≤ 15 * classCount (height N) (oddCols N) 3 + 15 * ((Nat.log 2 N + 2) / 4) + 15 := by
  obtain ⟨S, M, h1, h2, h3, h4, h5, h6⟩ := class_core N 3 3 (by norm_num) (by norm_num)
  norm_num at h5 h6 h2 h4
  constructor <;> omega

/-- **Class 0 (density `1/30`).** -/
theorem count_class0 (N : ℕ) :
    30 * classCount (height N) (oddCols N) 0 ≤ N + 30 * ((Nat.log 2 N + 1) / 4) ∧
    N ≤ 30 * classCount (height N) (oddCols N) 0 + 30 * ((Nat.log 2 N + 1) / 4) + 31 := by
  obtain ⟨S, M, h1, h2, h3, h4, h5, h6⟩ := class_core N 0 4 (by norm_num) (by norm_num)
  norm_num at h5 h6 h2 h4
  constructor <;> omega

/-- **Odd heights (classes 1 and 3; density `1/12`).** -/
theorem count_odd (N : ℕ) :
    12 * (classCount (height N) (oddCols N) 1 + classCount (height N) (oddCols N) 3) ≤
      N + 12 * (Nat.log 2 N / 4 + (Nat.log 2 N + 2) / 4) ∧
    N ≤ 12 * (classCount (height N) (oddCols N) 1 + classCount (height N) (oddCols N) 3) +
      12 * (Nat.log 2 N / 4 + (Nat.log 2 N + 2) / 4) + 24 := by
  have a := count_class1 N
  have b := count_class3 N
  constructor <;> omega

/-! ## Changing `use` on a few columns -/

theorem countP_le_add {α : Type*} (p q d : α → Bool)
    (h : ∀ a, p a = true → q a = false → d a = true) :
    ∀ l : List α, l.countP p ≤ l.countP q + l.countP d
  | [] => by simp
  | a :: l => by
      have ih := countP_le_add p q d h l
      have ha := h a
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      cases hp : p a <;> cases hq : q a <;> cases hd : d a <;> simp [hp, hq, hd] at ha ⊢ <;> omega

/-- If `use` and `use'` differ on at most `j` columns of `ks`, their class counts differ by at
most `j`. -/
theorem classCount_le_of_diff (use use' : ℕ → ℕ) (ks : List ℕ) (r j : ℕ)
    (hj : ks.countP (fun k => use k ≠ use' k) ≤ j) :
    classCount use ks r ≤ classCount use' ks r + j := by
  unfold classCount
  refine (countP_le_add (fun k => decide (use k % 4 = r)) (fun k => decide (use' k % 4 = r))
    (fun k => decide (use k ≠ use' k)) ?_ ks).trans (by omega)
  intro a h1 h2
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq] at h1 h2 ⊢
  intro he; exact h2 (he ▸ h1)

theorem classCount_diff (use use' : ℕ → ℕ) (ks : List ℕ) (r j : ℕ)
    (hj : ks.countP (fun k => use k ≠ use' k) ≤ j) :
    classCount use ks r ≤ classCount use' ks r + j ∧
    classCount use' ks r ≤ classCount use ks r + j := by
  refine ⟨classCount_le_of_diff use use' ks r j hj, classCount_le_of_diff use' use ks r j ?_⟩
  have : ks.countP (fun k => use' k ≠ use k) = ks.countP (fun k => use k ≠ use' k) :=
    List.countP_congr (fun k _ => by simp only [decide_eq_true_eq]; exact ne_comm)
  omega

/-- The **adjusted** class counts: `use` differs from `height N` on at most `j` columns. -/
theorem count_adjusted (N j : ℕ) (use : ℕ → ℕ)
    (hj : (oddCols N).countP (fun k => use k ≠ height N k) ≤ j) :
    (60 * classCount use (oddCols N) 1 ≤ N + 60 * (Nat.log 2 N / 4) + 60 * j ∧
     N ≤ 60 * classCount use (oddCols N) 1 + 60 * (Nat.log 2 N / 4) + 60 * j + 63) ∧
    (120 * classCount use (oddCols N) 2 ≤ N + 120 * ((Nat.log 2 N + 5 - 6) / 4) + 120 * j ∧
     N ≤ 120 * classCount use (oddCols N) 2 + 120 * ((Nat.log 2 N + 5 - 6) / 4) + 120 * j
       + 127) ∧
    (15 * classCount use (oddCols N) 3 ≤ N + 15 * ((Nat.log 2 N + 2) / 4) + 15 * j ∧
     N ≤ 15 * classCount use (oddCols N) 3 + 15 * ((Nat.log 2 N + 2) / 4) + 15 * j + 15) ∧
    (30 * classCount use (oddCols N) 0 ≤ N + 30 * ((Nat.log 2 N + 1) / 4) + 30 * j ∧
     N ≤ 30 * classCount use (oddCols N) 0 + 30 * ((Nat.log 2 N + 1) / 4) + 30 * j + 31) := by
  have d := fun r => classCount_diff use (height N) (oddCols N) r j hj
  have d0 := d 0; have d1 := d 1; have d2 := d 2; have d3 := d 3
  have c0 := count_class0 N; have c1 := count_class1 N
  have c2 := count_class2 N; have c3 := count_class3 N
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-! ## Coarse forms `· ≤ N + m·(log₂N + c)` -/

theorem count_coarse (N : ℕ) :
    60 * classCount (height N) (oddCols N) 1 ≤ N + 60 * Nat.log 2 N ∧
    N ≤ 60 * classCount (height N) (oddCols N) 1 + 60 * (Nat.log 2 N + 2) ∧
    120 * classCount (height N) (oddCols N) 2 ≤ N + 120 * Nat.log 2 N ∧
    N ≤ 120 * classCount (height N) (oddCols N) 2 + 120 * (Nat.log 2 N + 2) ∧
    15 * classCount (height N) (oddCols N) 3 ≤ N + 15 * (Nat.log 2 N + 1) ∧
    N ≤ 15 * classCount (height N) (oddCols N) 3 + 15 * (Nat.log 2 N + 1) ∧
    12 * (classCount (height N) (oddCols N) 1 + classCount (height N) (oddCols N) 3) ≤
      N + 12 * (Nat.log 2 N + 1) ∧
    N ≤ 12 * (classCount (height N) (oddCols N) 1 + classCount (height N) (oddCols N) 3) +
      12 * (Nat.log 2 N + 2) := by
  have c1 := count_class1 N; have c2 := count_class2 N
  have c3 := count_class3 N; have co := count_odd N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## `log₂ N` is small against `N` -/

theorem mul_le_two_pow_of_ge13 : ∀ L : ℕ, 13 ≤ L → 630 * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

/-- For `N ≥ 8192 = 2^13`: `630 · log₂N ≤ N`. -/
theorem log_mul_le (N : ℕ) (hN : 8192 ≤ N) : 630 * Nat.log 2 N ≤ N := by
  have hL : 13 ≤ Nat.log 2 N := by
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega)
  exact (mul_le_two_pow_of_ge13 _ hL).trans (Nat.pow_log_le_self 2 (by omega))

/-! ## The demand of `Coins/Layout.lean` (agent LF) -/

open PowerProducts.FC in
/-- the usable heights of the columns `m ≥ 3`, with column 1 put in class 0 -/
def useC (n p k : ℕ) : ℕ := if k = 1 then 4 else FC.use3 n p k

open PowerProducts.FC in
/-- `useC` differs from the height on at most the two columns `1` and `p` -/
theorem countP_useC_ne (n p : ℕ) :
    (oddCols (2 * n)).countP (fun k => useC n p k ≠ height (2 * n) k) ≤ 2 := by
  have hnd : (oddCols (2 * n)).Nodup := List.Nodup.filter _ List.nodup_range'
  have h1 := List.nodup_iff_count_le_one.1 hnd 1
  have h2 := List.nodup_iff_count_le_one.1 hnd p
  have key := countP_le_add (fun k => decide (useC n p k ≠ height (2 * n) k))
    (fun k => k == 1) (fun k => k == p) (by
      intro k hk hk1
      simp only [decide_eq_true_eq, ne_eq, beq_eq_false_iff_ne, beq_iff_eq] at hk hk1 ⊢
      by_contra hkp
      apply hk
      unfold useC FC.use3
      simp [hk1, hkp]) (oddCols (2 * n))
  rw [List.count_eq_countP] at h1 h2
  have e1 : (oddCols (2 * n)).countP (fun k => k == 1) = (oddCols (2 * n)).countP (· == 1) := rfl
  have e2 : (oddCols (2 * n)).countP (fun k => k == p) = (oddCols (2 * n)).countP (· == p) := rfl
  omega

open PowerProducts.FC in
/-- the demand of the columns `m ≥ 3` is the class count of `useC` over all columns -/
theorem classCount_useC (n p : ℕ) (hn : 2 ≤ n) {j : ℕ} (hj : j ≠ 0) :
    classCount (useC n p) (oddCols (2 * n)) j = classCount (FC.use3 n p) (FC.cols3 (2 * n)) j := by
  rw [FC.classCount_oddCols (by omega) (useC n p) (by simp [useC]) hj]
  unfold classCount
  refine List.countP_congr fun k hk => ?_
  have h1 : k ≠ 1 := by have := FC.mem_cols3.1 hk; omega
  simp [useC, h1]

/-- **`CountSpec n`** for `n ≥ 2` (LC's Lemma C3 with `j = 2`). -/
theorem count_spec (n : ℕ) (hn : 2 ≤ n) : CountSpec n := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ :=
    count_adjusted (2 * n) 2 (useC n (root (2 * n))) (countP_useC_ne n (root (2 * n)))
  rw [classCount_useC n _ hn (by norm_num)] at a1 a2 b1 b2 c1 c2
  have hT : (params n).T = classCount (FC.use3 n (root (2 * n))) (FC.cols3 (2 * n)) 3 := rfl
  have hF : (params n).F = classCount (FC.use3 n (root (2 * n))) (FC.cols3 (2 * n)) 1 := rfl
  have hH : (params n).H = classCount (FC.use3 n (root (2 * n))) (FC.cols3 (2 * n)) 2 := rfl
  unfold CountSpec
  rw [hT, hF, hH]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- **`CountObl`**: `CountSpec n` for every `n`. -/
theorem count_obl : CountObl := by
  intro n
  rcases Nat.lt_or_ge n 2 with h | h
  · have hT : (params n).T = 0 := by
      have : FC.cols3 (2 * n) = [] := by unfold FC.cols3; interval_cases n <;> rfl
      show classCount _ (FC.cols3 (2 * n)) 3 = 0
      rw [this]; rfl
    have hF : (params n).F = 0 := by
      have : FC.cols3 (2 * n) = [] := by unfold FC.cols3; interval_cases n <;> rfl
      show classCount _ (FC.cols3 (2 * n)) 1 = 0
      rw [this]; rfl
    have hH : (params n).H = 0 := by
      have : FC.cols3 (2 * n) = [] := by unfold FC.cols3; interval_cases n <;> rfl
      show classCount _ (FC.cols3 (2 * n)) 2 = 0
      rw [this]; rfl
    unfold CountSpec
    rw [hT, hF, hH]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  · exact count_spec n h

end PowerProducts.Coins
