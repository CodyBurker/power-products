import PowerProducts.Basic
import Mathlib.Tactic

/-!
# Binary design: the demand side (research/binary_residues, agent L2)

Vocabulary of `research/binary_final/Obligations.lean` v2 and `PartitionPart.lean`
(branch `exp/binary-final`, 1fa1262); `colKeys`, `colLen` are copied verbatim.

* §1 **Census** (independent of the column rule): for `L ≥ 3`,
  `#{k ∈ colKeys n : colLen n k = L} = (B + 1)/2 − (max A 2 + 1)/2`, `A = 2n / 2^L`,
  `B = 2n / 2^(L−1)` (odd `k ≥ 3` with `A < k ≤ B`); and the tail count `#{k : colLen n k ≥ L}`.
* §2 **Column rules** as functions of the free length, `ruleE1` (E1, `uniform.py`) and `ruleL`
  (Design L, `verify.py`); `demandOf rule n j k`; the `len` field of `PartitionOK`.
* §3 **Demand multiset**: `(colKeys n).flatMap demand ~ replicate c3 3 ++ … ++ replicate c6 6`
  and `c_a = Σ_L census(L) · count a (rule L)`.
-/

namespace PowerProducts.BinaryDemand

open PowerProducts

/-! ## Defs (verbatim from Obligations.lean) -/

/-- odd `k` with `3 ≤ k` and `4k ≤ 2n`, increasing -/
def colKeys (n : ℕ) : List ℕ :=
  (List.range (n / 2 + 1)).filter (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)

/-- number of `i` with `k·2^i ≤ 2n` (for `k ≥ 1`) -/
def colLen (n k : ℕ) : ℕ := Nat.log 2 (2 * n / k) + 1

/-- `colStart n P.frame k` of the interface, as a function of `j = P.j` (definitionally equal) -/
def cStart (n j k : ℕ) : ℕ := if n % 4 = 1 ∧ k = j then 1 else 0

/-! ## §1 Census of column lengths -/

theorem mul_pow_le_iff {n k : ℕ} (hk : 0 < k) (hkn : k ≤ 2 * n) (i : ℕ) :
    k * 2 ^ i ≤ 2 * n ↔ i < colLen n k := by
  unfold colLen
  have hq : 2 * n / k ≠ 0 := by
    have := Nat.div_pos hkn hk
    omega
  rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hq, Nat.le_div_iff_mul_le hk, mul_comm]

theorem mem_colKeys {n k : ℕ} : k ∈ colKeys n ↔ k % 2 = 1 ∧ 3 ≤ k ∧ 4 * k ≤ 2 * n := by
  unfold colKeys
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- `colLen n k = L` iff `2n / 2^L < k ≤ 2n / 2^(L−1)` (for `0 < k ≤ 2n`, `L ≥ 1`). -/
theorem colLen_eq_iff {n k L : ℕ} (hk : 0 < k) (hkn : k ≤ 2 * n) (hL : 1 ≤ L) :
    colLen n k = L ↔ 2 * n / 2 ^ L < k ∧ k ≤ 2 * n / 2 ^ (L - 1) := by
  have h1 := mul_pow_le_iff hk hkn (L - 1)
  have h2 := mul_pow_le_iff hk hkn L
  rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.le_div_iff_mul_le (by positivity)]
  constructor
  · intro h; constructor
    · by_contra hc; have := h2.mp (by omega); omega
    · exact h1.mpr (by omega)
  · rintro ⟨ha, hb⟩
    have := h1.mp hb
    have : ¬ L < colLen n k := fun hc => by have := h2.mpr hc; omega
    omega

/-- `colLen n k ≥ L` iff `k ≤ 2n / 2^(L−1)` -/
theorem le_colLen_iff {n k L : ℕ} (hk : 0 < k) (hkn : k ≤ 2 * n) (hL : 1 ≤ L) :
    L ≤ colLen n k ↔ k ≤ 2 * n / 2 ^ (L - 1) := by
  have h1 := mul_pow_le_iff hk hkn (L - 1)
  rw [Nat.le_div_iff_mul_le (by positivity), h1]; omega

/-- every column has at least three cells -/
theorem three_le_colLen {n k : ℕ} (hk : k ∈ colKeys n) : 3 ≤ colLen n k := by
  rw [mem_colKeys] at hk
  have := (mul_pow_le_iff (n := n) (k := k) (by omega) (by omega) 2).mp (by omega)
  omega

/-- odd numbers in `[c, B]` below `m` -/
theorem countP_odd_Icc (c B : ℕ) : ∀ m : ℕ,
    (List.range m).countP (fun x => decide (x % 2 = 1 ∧ c ≤ x ∧ x ≤ B)) =
      (min m (B + 1)) / 2 - c / 2
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.countP_append, countP_odd_Icc c B m]
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split <;> omega

theorem div_pow_le_half {n L : ℕ} (hL : 3 ≤ L) : 2 * n / 2 ^ (L - 1) ≤ n / 2 := by
  have h4 : 2 ^ 2 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := Nat.div_le_div_left (a := 2 * n) h4 (by norm_num)
  rw [show (2 : ℕ) ^ 2 = 4 from rfl] at h
  omega

/-- **Census.** For `L ≥ 3` the number of columns `k ∈ colKeys n` of length `L` is the number of
odd `k` with `max (2n/2^L) 2 < k ≤ 2n/2^(L−1)`. -/
theorem census (n L : ℕ) (hL : 3 ≤ L) :
    ((colKeys n).filter (fun k => colLen n k = L)).length =
      (2 * n / 2 ^ (L - 1) + 1) / 2 - (max (2 * n / 2 ^ L) 2 + 1) / 2 := by
  have hB := div_pow_le_half (n := n) hL
  rw [← List.countP_eq_length_filter]
  unfold colKeys
  rw [List.countP_filter]
  have key : (List.range (n / 2 + 1)).countP
      (fun k => decide (colLen n k = L) && (k % 2 == 1 && decide (3 ≤ k) && decide (4 * k ≤ 2 * n)))
      = (List.range (n / 2 + 1)).countP
      (fun x => decide (x % 2 = 1 ∧ max (2 * n / 2 ^ L) 2 + 1 ≤ x ∧ x ≤ 2 * n / 2 ^ (L - 1))) := by
    apply List.countP_congr
    intro k _
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hlen, ⟨hodd, h3⟩, h4⟩
      have := (colLen_eq_iff (n := n) (k := k) (by omega) (by omega) (by omega)).mp hlen
      omega
    · rintro ⟨hodd, hlo, hhi⟩
      have h3 : 3 ≤ k := by omega
      have h4 : 4 * k ≤ 2 * n := by omega
      refine ⟨?_, ⟨hodd, h3⟩, h4⟩
      exact (colLen_eq_iff (n := n) (k := k) (by omega) (by omega) (by omega)).mpr
        ⟨by omega, hhi⟩
  rw [key, countP_odd_Icc]
  have : min (n / 2 + 1) (2 * n / 2 ^ (L - 1) + 1) = 2 * n / 2 ^ (L - 1) + 1 := by omega
  rw [this]

/-- **Tail census.** For `L ≥ 3` the number of columns of length `≥ L` is the number of odd
`k` with `3 ≤ k ≤ 2n/2^(L−1)`: exactly `(B + 1)/2 − 1`. -/
theorem census_ge (n L : ℕ) (hL : 3 ≤ L) :
    ((colKeys n).filter (fun k => L ≤ colLen n k)).length = (2 * n / 2 ^ (L - 1) + 1) / 2 - 1 := by
  have hB := div_pow_le_half (n := n) hL
  rw [← List.countP_eq_length_filter]
  unfold colKeys
  rw [List.countP_filter]
  have key : (List.range (n / 2 + 1)).countP
      (fun k => decide (L ≤ colLen n k) && (k % 2 == 1 && decide (3 ≤ k) && decide (4 * k ≤ 2 * n)))
      = (List.range (n / 2 + 1)).countP
      (fun x => decide (x % 2 = 1 ∧ 3 ≤ x ∧ x ≤ 2 * n / 2 ^ (L - 1))) := by
    apply List.countP_congr
    intro k _
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hlen, ⟨hodd, h3⟩, h4⟩
      have := (le_colLen_iff (n := n) (k := k) (by omega) (by omega) (by omega)).mp hlen
      omega
    · rintro ⟨hodd, hlo, hhi⟩
      have h4 : 4 * k ≤ 2 * n := by omega
      refine ⟨?_, ⟨hodd, hlo⟩, h4⟩
      exact (le_colLen_iff (n := n) (k := k) (by omega) (by omega) (by omega)).mpr hhi
  rw [key, countP_odd_Icc]
  have : min (n / 2 + 1) (2 * n / 2 ^ (L - 1) + 1) = 2 * n / 2 ^ (L - 1) + 1 := by omega
  rw [this]

/-- the columns of length exactly 3: odd `k` in `(N/8, N/4]` (for `n ≥ 12`, where `N/8 ≥ 2`) -/
theorem census_three (n : ℕ) (hn : 8 ≤ n) :
    ((colKeys n).filter (fun k => colLen n k = 3)).length = (n / 2 + 1) / 2 - (n / 4 + 1) / 2 := by
  rw [census n 3 (le_refl 3)]
  have h1 : 2 * n / 2 ^ (3 - 1) = n / 2 := by norm_num; omega
  have h2 : 2 * n / 2 ^ 3 = n / 4 := by norm_num; omega
  rw [h1, h2]
  have : max (n / 4) 2 = n / 4 := by omega
  rw [this]

/-! ## §2 Column rules and the `len` field -/

/-- E1's column rule (`uniform.py`): free length `L` ↦ list of group sizes.
`3 ↦ [3]`, `4 ↦ [4]`, `5 ↦ [5]`; `L ≥ 6`: by `L mod 4`:
`0 ↦ quads`, `1 ↦ 3, 6, quads`, `2 ↦ 6, quads`, `3 ↦ 3, quads`. -/
def ruleE1 (L : ℕ) : List ℕ :=
  if L = 5 then [5]
  else if L % 4 = 0 then List.replicate (L / 4) 4
  else if L % 4 = 1 then 3 :: 6 :: List.replicate ((L - 9) / 4) 4
  else if L % 4 = 2 then 6 :: List.replicate ((L - 6) / 4) 4
  else 3 :: List.replicate ((L - 3) / 4) 4

/-- Design L's column rule (`verify.py`): one atom of size `4, 5, 6, 3` for
`L ≡ 0, 1, 2, 3 (mod 4)`, then quads. -/
def ruleL (L : ℕ) : List ℕ :=
  if L % 4 = 0 then List.replicate (L / 4) 4
  else if L % 4 = 1 then 5 :: List.replicate ((L - 5) / 4) 4
  else if L % 4 = 2 then 6 :: List.replicate ((L - 6) / 4) 4
  else 3 :: List.replicate ((L - 3) / 4) 4

theorem ruleE1_sum {L : ℕ} (hL : 3 ≤ L) : (ruleE1 L).sum = L := by
  unfold ruleE1
  split_ifs <;> simp [List.sum_replicate] <;> omega

theorem ruleL_sum {L : ℕ} (hL : 3 ≤ L) : (ruleL L).sum = L := by
  unfold ruleL
  split_ifs <;> simp [List.sum_replicate] <;> omega

theorem ruleE1_mem {L a : ℕ} (h : a ∈ ruleE1 L) : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
  unfold ruleE1 at h
  split_ifs at h <;> simp [List.mem_replicate] at h <;> omega

theorem ruleL_mem {L a : ℕ} (h : a ∈ ruleL L) : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
  unfold ruleL at h
  split_ifs at h <;> simp [List.mem_replicate] at h <;> omega

/-- free length of column `k`: `colLen`, minus the gadget cell on column `j` when `n ≡ 1 mod 4` -/
def freeLen (n j k : ℕ) : ℕ := colLen n k - cStart n j k

/-- the demand of column `k` under a rule -/
def demandOf (rule : ℕ → List ℕ) (n j k : ℕ) : List ℕ := rule (freeLen n j k)

/-- **E1's demand function** (`P.demand := demandE1 n P.j`) -/
def demandE1 (n j k : ℕ) : List ℕ := demandOf ruleE1 n j k

/-- Design L's demand function -/
def demandL (n j k : ℕ) : List ℕ := demandOf ruleL n j k

theorem three_le_freeLen {n j k : ℕ} (hk : k ∈ colKeys n) (hj : n % 4 = 1 → 4 ≤ colLen n j) :
    3 ≤ freeLen n j k ∧ cStart n j k + freeLen n j k = colLen n k := by
  have h3 := three_le_colLen hk
  unfold freeLen cStart
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    have := hj h1; omega
  · omega

/-- **The `len` field (columns `k ≥ 3`)** for any rule with `(rule L).sum = L` for `L ≥ 3`.
Hypothesis: when `n ≡ 1 (mod 4)`, column `j` has at least 4 cells (true for `jOf n`, `pOf n`:
`colLen ≥ 7`). -/
theorem len_of_rule {rule : ℕ → List ℕ} (hr : ∀ L, 3 ≤ L → (rule L).sum = L) {n j : ℕ}
    (hj : n % 4 = 1 → 4 ≤ colLen n j) :
    ∀ k ∈ colKeys n, cStart n j k + (demandOf rule n j k).sum = colLen n k := by
  intro k hk
  obtain ⟨h3, h⟩ := three_le_freeLen hk hj
  unfold demandOf
  rw [hr _ h3, h]

theorem len_demandE1 {n j : ℕ} (hj : n % 4 = 1 → 4 ≤ colLen n j) :
    ∀ k ∈ colKeys n, cStart n j k + (demandE1 n j k).sum = colLen n k :=
  len_of_rule (fun _ => ruleE1_sum) hj

theorem len_demandL {n j : ℕ} (hj : n % 4 = 1 → 4 ≤ colLen n j) :
    ∀ k ∈ colKeys n, cStart n j k + (demandL n j k).sum = colLen n k :=
  len_of_rule (fun _ => ruleL_sum) hj

/-! ## §3 Design L's counts `m, F, H, T` and the demand multiset

Counts over the columns `k ∈ colKeys n` by free length (`freeLen n j k`; for `n ≡ 1 mod 4` the
column `j` has one cell fewer): `T = #{≡ 3 mod 4}`, `F = #{≡ 1 mod 4}`, `H = #{≡ 2 mod 4}`,
`m = #{odd} = T + F`. -/

def cntT (n j : ℕ) : ℕ := ((colKeys n).filter (fun k => freeLen n j k % 4 = 3)).length
def cntF (n j : ℕ) : ℕ := ((colKeys n).filter (fun k => freeLen n j k % 4 = 1)).length
def cntH (n j : ℕ) : ℕ := ((colKeys n).filter (fun k => freeLen n j k % 4 = 2)).length
def cntM (n j : ℕ) : ℕ := ((colKeys n).filter (fun k => freeLen n j k % 2 = 1)).length

/-- number of quads on a column of free length `L` under `ruleL` -/
def quadsL (L : ℕ) : ℕ :=
  if L % 4 = 0 then L / 4 else if L % 4 = 1 then (L - 5) / 4
  else if L % 4 = 2 then (L - 6) / 4 else (L - 3) / 4

/-- total number of quads demanded by Design L -/
def cntQ (n j : ℕ) : ℕ := ((colKeys n).map (fun k => quadsL (freeLen n j k))).sum

theorem countP_le_of_imp3 {α : Type*} (r p₁ p₂ p₃ : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, r x = true → p₁ x = true ∨ p₂ x = true ∨ p₃ x = true) →
    l.countP r ≤ l.countP p₁ + l.countP p₂ + l.countP p₃
  | [], _ => by simp
  | a :: l, h => by
      have ih := countP_le_of_imp3 r p₁ p₂ p₃ l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have ha := h a List.mem_cons_self
      simp only [List.countP_cons]
      by_cases hr : r a = true
      · rcases ha hr with h1 | h1 | h1 <;> simp [hr, h1] <;> omega
      · simp [hr]; omega

theorem countP_add_le {α : Type*} (r p₁ p₂ : α → Bool) : ∀ l : List α,
    (∀ x ∈ l, p₁ x = true → r x = true ∧ p₂ x = false) → (∀ x ∈ l, p₂ x = true → r x = true) →
    l.countP p₁ + l.countP p₂ ≤ l.countP r
  | [], _, _ => by simp
  | a :: l, h1, h2 => by
      have ih := countP_add_le r p₁ p₂ l (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
      have ha1 := h1 a List.mem_cons_self
      have ha2 := h2 a List.mem_cons_self
      simp only [List.countP_cons]
      by_cases hp1 : p₁ a = true
      · obtain ⟨hr, hp2⟩ := ha1 hp1
        simp [hr, hp1, hp2]; omega
      · by_cases hp2 : p₂ a = true
        · simp [ha2 hp2, hp1, hp2]; omega
        · simp [hp1, hp2]; omega

theorem nodup_colKeys (n : ℕ) : (colKeys n).Nodup := List.Nodup.filter _ List.nodup_range

theorem countP_eq_le_one (n j : ℕ) : (colKeys n).countP (fun k => decide (k = j)) ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp (nodup_colKeys n) j
  have e : (colKeys n).countP (fun k => decide (k = j)) = (colKeys n).count j := by
    rw [List.count_eq_countP]; apply List.countP_congr; intro x _
    simp only [decide_eq_true_eq, beq_iff_eq]
  omega

/-- free length versus length: equal off the gadget column, one less on it -/
theorem freeLen_cases (n j k : ℕ) :
    (freeLen n j k = colLen n k) ∨ (n % 4 = 1 ∧ k = j ∧ freeLen n j k = colLen n k - 1) := by
  unfold freeLen cStart
  split_ifs with h
  · exact Or.inr ⟨h.1, h.2, rfl⟩
  · exact Or.inl (by omega)

section bounds

variable {n j : ℕ}

/-- census values used below, as `omega`-friendly facts (`n ≥ 4096`) -/
theorem census_vals (hn : 4096 ≤ n) :
    ((colKeys n).countP (fun k => decide (colLen n k = 3)) = (n / 2 + 1) / 2 - (n / 4 + 1) / 2) ∧
    ((colKeys n).countP (fun k => decide (colLen n k = 5)) = (n / 8 + 1) / 2 - (n / 16 + 1) / 2) ∧
    ((colKeys n).countP (fun k => decide (colLen n k = 6)) = (n / 16 + 1) / 2 - (n / 32 + 1) / 2) ∧
    ((colKeys n).countP (fun k => decide (7 ≤ colLen n k)) = (n / 32 + 1) / 2 - 1) ∧
    ((colKeys n).countP (fun k => decide (9 ≤ colLen n k)) = (n / 128 + 1) / 2 - 1) ∧
    ((colKeys n).countP (fun k => decide (10 ≤ colLen n k)) = (n / 256 + 1) / 2 - 1) := by
  have c3 := census n 3 (by norm_num)
  have c5 := census n 5 (by norm_num)
  have c6 := census n 6 (by norm_num)
  have g7 := census_ge n 7 (by norm_num)
  have g9 := census_ge n 9 (by norm_num)
  have g10 := census_ge n 10 (by norm_num)
  simp only [← List.countP_eq_length_filter] at c3 c5 c6 g7 g9 g10
  norm_num at c3 c5 c6 g7 g9 g10
  have e2 : 2 * n / 4 = n / 2 := by omega
  have e3 : 2 * n / 8 = n / 4 := by omega
  have e4 : 2 * n / 16 = n / 8 := by omega
  have e5 : 2 * n / 32 = n / 16 := by omega
  have e6 : 2 * n / 64 = n / 32 := by omega
  have e8 : 2 * n / 256 = n / 128 := by omega
  have e9 : 2 * n / 512 = n / 256 := by omega
  rw [e2, e3] at c3; rw [e4, e5] at c5; rw [e5, e6] at c6; rw [e6] at g7; rw [e8] at g9
  rw [e9] at g10
  have m3 : max (n / 4) 2 = n / 4 := by omega
  have m5 : max (n / 16) 2 = n / 16 := by omega
  have m6 : max (n / 32) 2 = n / 32 := by omega
  rw [m3] at c3; rw [m5] at c5; rw [m6] at c6
  exact ⟨c3, c5, c6, g7, g9, g10⟩

/-- **`T ≥ N/16 − 2`** -/
theorem cntT_ge (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j) :
    2 * n ≤ 16 * (cntT n j + 2) := by
  obtain ⟨c3, -⟩ := census_vals hn
  have h : (colKeys n).countP (fun k => decide (colLen n k = 3)) ≤
      (colKeys n).countP (fun k => decide (freeLen n j k % 4 = 3)) := by
    apply List.countP_mono_left
    intro k _ hk
    simp only [decide_eq_true_eq] at hk ⊢
    rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
    · omega
    · have := hj h1; omega
  unfold cntT; rw [← List.countP_eq_length_filter]; omega

/-- **`5N/64 − 2 ≤ m ≤ 11N/128 + 4`** -/
theorem cntM_bounds (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j) :
    5 * (2 * n) ≤ 64 * (cntM n j + 2) ∧ 128 * cntM n j ≤ 11 * (2 * n) + 4 * 128 := by
  obtain ⟨c3, c5, -, g7, -⟩ := census_vals hn
  have hlo := countP_add_le (fun k => decide (freeLen n j k % 2 = 1))
    (fun k => decide (colLen n k = 3)) (fun k => decide (colLen n k = 5)) (colKeys n)
    (fun k _ hk => by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hk ⊢
      rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
      · omega
      · have := hj h1; omega)
    (fun k _ hk => by
      simp only [decide_eq_true_eq] at hk ⊢
      rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
      · omega
      · have := hj h1; omega)
  have hhi := countP_le_of_imp3 (fun k => decide (freeLen n j k % 2 = 1))
    (fun k => decide (colLen n k = 3)) (fun k => decide (colLen n k = 5))
    (fun k => decide (7 ≤ colLen n k)) (colKeys n)
    (fun k hk hr => by
      simp only [decide_eq_true_eq] at hr ⊢
      have h3 := three_le_colLen hk
      rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
      · omega
      · have := hj h1; omega)
  unfold cntM; rw [← List.countP_eq_length_filter]
  constructor <;> omega

/-- **`F ≤ 9N/512 + 3`** -/
theorem cntF_le (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j) :
    512 * cntF n j ≤ 9 * (2 * n) + 3 * 512 := by
  obtain ⟨-, c5, -, -, g9, -⟩ := census_vals hn
  have hhi := countP_le_of_imp3 (fun k => decide (freeLen n j k % 4 = 1))
    (fun k => decide (colLen n k = 5)) (fun k => decide (9 ≤ colLen n k))
    (fun _ => false) (colKeys n)
    (fun k hk hr => by
      simp only [decide_eq_true_eq] at hr ⊢
      have h3 := three_le_colLen hk
      rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
      · omega
      · have := hj h1; omega)
  have hz : (colKeys n).countP (fun _ => false) = 0 := by simp
  unfold cntF; rw [← List.countP_eq_length_filter]
  omega

/-- **`H ≤ 9N/1024 + 3`** -/
theorem cntH_le (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j) :
    1024 * cntH n j ≤ 9 * (2 * n) + 3 * 1024 := by
  obtain ⟨-, -, c6, -, -, g10⟩ := census_vals hn
  have h1 := countP_eq_le_one n j
  have hhi := countP_le_of_imp3 (fun k => decide (freeLen n j k % 4 = 2))
    (fun k => decide (colLen n k = 6)) (fun k => decide (10 ≤ colLen n k))
    (fun k => decide (k = j)) (colKeys n)
    (fun k hk hr => by
      simp only [decide_eq_true_eq] at hr ⊢
      have h3 := three_le_colLen hk
      rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
      · omega
      · exact Or.inr (Or.inr rfl))
  unfold cntH; rw [← List.countP_eq_length_filter]
  omega

end bounds

/-- `m = T + F` -/
theorem cntM_eq (n j : ℕ) : cntM n j = cntT n j + cntF n j := by
  unfold cntM cntT cntF
  simp only [← List.countP_eq_length_filter]
  induction colKeys n with
  | nil => simp
  | cons a l ih =>
      simp only [List.countP_cons, ih, decide_eq_true_eq]
      have : freeLen n j a % 4 = 0 ∨ freeLen n j a % 4 = 1 ∨ freeLen n j a % 4 = 2 ∨
          freeLen n j a % 4 = 3 := by omega
      rcases this with h | h | h | h
      · have h2 : freeLen n j a % 2 = 0 := by omega
        simp [h, h2]
      · have h2 : freeLen n j a % 2 = 1 := by omega
        simp [h, h2]; omega
      · have h2 : freeLen n j a % 2 = 0 := by omega
        simp [h, h2]
      · have h2 : freeLen n j a % 2 = 1 := by omega
        simp [h, h2]; omega

theorem count_ruleL (L a : ℕ) : (ruleL L).count a =
    (if a = 3 ∧ L % 4 = 3 then 1 else 0) + (if a = 5 ∧ L % 4 = 1 then 1 else 0) +
    (if a = 6 ∧ L % 4 = 2 then 1 else 0) + (if a = 4 then quadsL L else 0) := by
  have ha : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ (a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6) := by omega
  have h4 : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have e : ruleL L = List.replicate (L / 4) 4 := by simp [ruleL, h]
    have q : quadsL L = L / 4 := by simp [quadsL, h]
    rw [e, q]
    rcases ha with rfl | rfl | rfl | rfl | ⟨h3, h4', h5, h6⟩
    · simp [h, List.count_replicate]
    · simp [h, List.count_replicate]
    · simp [h, List.count_replicate]
    · simp [h, List.count_replicate]
    · simp [h, List.count_replicate, h3, h4', h5, h6, Ne.symm h4']
  · have e : ruleL L = 5 :: List.replicate ((L - 5) / 4) 4 := by simp [ruleL, h]
    have q : quadsL L = (L - 5) / 4 := by simp [quadsL, h]
    rw [e, q]
    rcases ha with rfl | rfl | rfl | rfl | ⟨h3, h4', h5, h6⟩
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate, h3, h4', h5, h6, Ne.symm h4', Ne.symm h5]
  · have e : ruleL L = 6 :: List.replicate ((L - 6) / 4) 4 := by simp [ruleL, h]
    have q : quadsL L = (L - 6) / 4 := by simp [quadsL, h]
    rw [e, q]
    rcases ha with rfl | rfl | rfl | rfl | ⟨h3, h4', h5, h6⟩
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate, h3, h4', h5, h6, Ne.symm h4', Ne.symm h6]
  · have e : ruleL L = 3 :: List.replicate ((L - 3) / 4) 4 := by simp [ruleL, h]
    have q : quadsL L = (L - 3) / 4 := by simp [quadsL, h]
    rw [e, q]
    rcases ha with rfl | rfl | rfl | rfl | ⟨h3, h4', h5, h6⟩
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate]
    · simp [h, List.count_cons, List.count_replicate, h3, h4', h5, h6, Ne.symm h4', Ne.symm h3]

theorem sum_map_ite {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ l : List α,
    (l.map (fun x => if p x then 1 else 0)).sum = l.countP (fun x => decide (p x))
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, List.countP_cons, sum_map_ite p l, decide_eq_true_eq]
      split <;> omega

theorem sum_map_add4 {α : Type*} (f g h i : α → ℕ) : ∀ l : List α,
    (l.map (fun x => f x + g x + h x + i x)).sum =
      (l.map f).sum + (l.map g).sum + (l.map h).sum + (l.map i).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add4 f g h i l]; omega

/-- **The demand multiset of Design L**: `T` triples, `F` fives, `H` sixes and `Q` quads. -/
theorem demandL_perm (n j : ℕ) :
    ((colKeys n).flatMap (demandL n j)).Perm
      (List.replicate (cntT n j) 3 ++ List.replicate (cntF n j) 5 ++
        List.replicate (cntH n j) 6 ++ List.replicate (cntQ n j) 4) := by
  rw [List.perm_iff_count]
  intro a
  rw [List.count_flatMap]
  have e : (List.count a ∘ demandL n j) = fun k =>
      (if a = 3 ∧ freeLen n j k % 4 = 3 then 1 else 0) +
      (if a = 5 ∧ freeLen n j k % 4 = 1 then 1 else 0) +
      (if a = 6 ∧ freeLen n j k % 4 = 2 then 1 else 0) +
      (if a = 4 then quadsL (freeLen n j k) else 0) := by
    funext k; simp only [Function.comp, demandL, demandOf, count_ruleL]
  rw [e, sum_map_add4, sum_map_ite, sum_map_ite, sum_map_ite]
  simp only [List.count_append, List.count_replicate]
  unfold cntT cntF cntH cntQ
  simp only [← List.countP_eq_length_filter]
  by_cases h3 : a = 3
  · subst h3; simp
  by_cases h4 : a = 4
  · subst h4; simp
  by_cases h5 : a = 5
  · subst h5; simp
  by_cases h6 : a = 6
  · subst h6; simp
  simp [h3, h4, h5, h6, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]

theorem sum_flatMap_eq (f : ℕ → List ℕ) (g : ℕ → ℕ) : ∀ l : List ℕ,
    (∀ k ∈ l, (f k).sum = g k) → (l.flatMap f).sum = (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
      rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
        h a List.mem_cons_self, sum_flatMap_eq f g l (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- **Cell identity of Design L**: the demanded atoms fill exactly the free cells of the columns
`k ≥ 3`: `3T + 5F + 6H + 4Q = Σ_k freeLen`. -/
theorem demandL_cells {n j : ℕ} (hj : n % 4 = 1 → 4 ≤ colLen n j) :
    3 * cntT n j + 5 * cntF n j + 6 * cntH n j + 4 * cntQ n j =
      ((colKeys n).map (freeLen n j)).sum := by
  have h := (demandL_perm n j).sum_eq
  have h2 : ((colKeys n).flatMap (demandL n j)).sum = ((colKeys n).map (freeLen n j)).sum :=
    sum_flatMap_eq _ _ _ (fun k hk => by
      unfold demandL demandOf
      exact ruleL_sum (three_le_freeLen hk hj).1)
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at h
  omega

/-- the free cells: `Σ_k freeLen = Σ_k colLen − [n ≡ 1 mod 4]` (the gadget uses one cell of
column `j ∈ colKeys n`) -/
theorem sum_freeLen {n j : ℕ} (hj : n % 4 = 1 → j ∈ colKeys n) :
    ((colKeys n).map (freeLen n j)).sum + (if n % 4 = 1 then 1 else 0) =
      ((colKeys n).map (colLen n)).sum := by
  have key : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, 1 ≤ colLen n k) →
      (l.map (freeLen n j)).sum + (if n % 4 = 1 ∧ j ∈ l then 1 else 0) = (l.map (colLen n)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        intro hnd h1
        have hnd' := List.nodup_cons.mp hnd
        have ih' := ih hnd'.2 (fun k hk => h1 k (List.mem_cons_of_mem _ hk))
        have ha := h1 a List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        rcases freeLen_cases n j a with h | ⟨hn1, rfl, h⟩
        · by_cases hc : n % 4 = 1 ∧ j = a
          · exfalso
            have : freeLen n j a = colLen n a - 1 := by
              unfold freeLen cStart; rw [if_pos ⟨hc.1, hc.2.symm⟩]
            omega
          · have e : (n % 4 = 1 ∧ (j = a ∨ j ∈ l)) ↔ (n % 4 = 1 ∧ j ∈ l) := by
              constructor
              · rintro ⟨h1', h2 | h2⟩
                · exact absurd ⟨h1', h2⟩ hc
                · exact ⟨h1', h2⟩
              · rintro ⟨h1', h2⟩; exact ⟨h1', Or.inr h2⟩
            simp only [e]; omega
        · have hnot : ¬ (n % 4 = 1 ∧ a ∈ l) := fun hc => hnd'.1 hc.2
          rw [if_neg hnot] at ih'
          simp only [hn1, true_or, and_self, if_true]
          omega
  have := key (colKeys n) (nodup_colKeys n) (fun k hk => by have := three_le_colLen hk; omega)
  by_cases h1 : n % 4 = 1
  · simpa [h1, hj h1] using this
  · simpa [h1] using this

/-- **`F ≥ 1`** (C2 of `PROOF.md`): there is a column of free length 5 -/
theorem cntF_pos {n j : ℕ} (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j) : 1 ≤ cntF n j := by
  obtain ⟨-, c5, -⟩ := census_vals hn
  have h : (colKeys n).countP (fun k => decide (colLen n k = 5)) ≤
      (colKeys n).countP (fun k => decide (freeLen n j k % 4 = 1)) := by
    apply List.countP_mono_left
    intro k _ hk
    simp only [decide_eq_true_eq] at hk ⊢
    rcases freeLen_cases n j k with h | ⟨h1, rfl, _⟩
    · omega
    · have := hj h1; omega
  unfold cntF; rw [← List.countP_eq_length_filter]; omega

/-- **The count bounds C1–C5 of Design L** (`exp/binary-design`, `PROOF.md` §2), over `ℤ` in the
exact shape of the hypotheses of `DesignL.ineqs` (`Ineq.lean`), with `N = 2n`, `m = cntM`,
`F = cntF`, `H = cntH`, `T = cntT`, `c = N / 32`, `a = m − c`. (C1's lower bound holds with
`− 2` in place of `− 3`.) -/
theorem designL_counts {n j : ℕ} (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j) :
    (cntM n j : ℤ) = cntT n j + cntF n j ∧
    32 * ((2 * n / 32 : ℕ) : ℤ) ≤ 2 * n ∧ (2 * n : ℤ) < 32 * (((2 * n / 32 : ℕ) : ℤ) + 1) ∧
    5 * (2 * n : ℤ) ≤ 64 * ((cntM n j : ℤ) + 2) ∧
    128 * ((cntM n j : ℤ) - 4) ≤ 11 * (2 * n) ∧
    1 ≤ (cntF n j : ℤ) ∧ 512 * ((cntF n j : ℤ) - 3) ≤ 9 * (2 * n) ∧
    1024 * ((cntH n j : ℤ) - 3) ≤ 9 * (2 * n) ∧
    (2 * n : ℤ) ≤ 16 * ((cntT n j : ℤ) + 2) := by
  have h1 := cntM_eq n j
  have h2 := cntM_bounds hn hj
  have h3 := cntF_le hn hj
  have h4 := cntH_le hn hj
  have h5 := cntT_ge hn hj
  have h6 := cntF_pos hn hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **I1–I6 of Design L** (`PROOF.md` §2), now without count hypotheses: with `c = ⌊N/32⌋`,
`a = m − c` (integers), `F ≤ a`, `16a ≤ N − 32`, `8a + 16c ≤ N − 20`, `8a + 8c + 16H ≤ N − 60`,
`2c + 4F + 2 ≤ 4a`, `8a + 32H ≤ N − 124`. -/
theorem designL_ineqs {n j : ℕ} (hn : 4096 ≤ n) (hj : n % 4 = 1 → 7 ≤ colLen n j)
    (N m F H c a : ℤ) (hN : N = 2 * n) (hm : m = cntM n j) (hF : F = cntF n j)
    (hH : H = cntH n j) (hc : c = ((2 * n / 32 : ℕ) : ℤ)) (ha : a = m - c) :
    F ≤ a ∧ 16 * a ≤ N - 32 ∧ 8 * a + 16 * c ≤ N - 20 ∧ 8 * a + 8 * c + 16 * H ≤ N - 60
      ∧ 2 * c + 4 * F + 2 ≤ 4 * a ∧ 8 * a + 32 * H ≤ N - 124 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := designL_counts hn hj
  subst hN hm hF hH hc ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Cell count of Design L.** Given the number of cells (`Residues.lean`, `total_cells`, which
needs `O1_baseEnum`), the demanded atoms and column 1 account for all cells:
`3T + 5F + 6H + 4Q + L₁ + [n ≡ 1] + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋`. -/
theorem designL_cell_count {n j : ℕ}
    (htot : ((colKeys n).map (colLen n)).sum + colLen n 1 + (n + 1) / 2 = n + 2 * ((n + 2) / 4))
    (hj : n % 4 = 1 → j ∈ colKeys n ∧ 4 ≤ colLen n j) :
    3 * cntT n j + 5 * cntF n j + 6 * cntH n j + 4 * cntQ n j + colLen n 1 +
      (if n % 4 = 1 then 1 else 0) + (n + 1) / 2 = n + 2 * ((n + 2) / 4) := by
  have h1 := demandL_cells (n := n) (j := j) (fun h => (hj h).2)
  have h2 := sum_freeLen (n := n) (j := j) (fun h => (hj h).1)
  omega

theorem pow_ge_512 (x : ℕ) (hx : 13 ≤ x) : 512 * (x + 1) ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih => rw [pow_succ]; omega

/-- **Column 1**: for `N = 2n ≥ 8192` it has `L₁ ≥ 14` cells and `512·L₁ ≤ N`
(`PROOF.md` §5 (T) and (J)). -/
theorem colLen_one {n : ℕ} (hn : 4096 ≤ n) : 14 ≤ colLen n 1 ∧ 512 * colLen n 1 ≤ 2 * n := by
  have h13 : 13 < colLen n 1 :=
    (mul_pow_le_iff (n := n) (k := 1) (by norm_num) (by omega) 13).mp (by norm_num; omega)
  have hL : 1 * 2 ^ (colLen n 1 - 1) ≤ 2 * n :=
    (mul_pow_le_iff (n := n) (k := 1) (by norm_num) (by omega) (colLen n 1 - 1)).mpr (by omega)
  have h := pow_ge_512 (colLen n 1 - 1) (by omega)
  have e : colLen n 1 - 1 + 1 = colLen n 1 := by omega
  rw [e] at h
  exact ⟨by omega, by omega⟩

/-! ## §4 Design L v4: I1–I6, chains, (T) and Lemma 5 with no hypotheses but `4096 ≤ n`

Vocabulary: the parameter definitions of `research/binary_final/DesignL.lean` (branch
`exp/binary-final`), copied verbatim below (`sig`, `tau`, `pD`, `gad`, `leff`, `mD`, `FD`, `HD`,
`cD`, `aD`, `x0`). The statements are those of `research/binary_design/Ineq.lean` (branch
`exp/binary-design` 55970b7: `DesignL.ineqs`, `chains`, `tierT`, `psq`) and `PROOF.md` Lemma 5,
with the count bounds C1–C5 and the bounds on σ, τ, p discharged. Natural-number forms, written
with additions only (no truncated subtraction except inside `aD`, where `cD ≤ mD` is proved). -/

/-- `σ`: least odd `> N/4` (verbatim from `DesignL.lean`) -/
def sig (n : ℕ) : ℕ := 2 * n / 4 + 1 + (2 * n / 4) % 2
/-- `τ`: greatest odd `≤ N/2` -/
def tau (n : ℕ) : ℕ := n - 1 + n % 2
/-- the square-gadget root of Design L v4 (= `Residues.pL`) -/
def pD (n : ℕ) : ℕ :=
  if Nat.sqrt (87 * (2 * n) / 128) % 2 = 1 then Nat.sqrt (87 * (2 * n) / 128)
  else Nat.sqrt (87 * (2 * n) / 128) - 1
/-- `1` iff the square gadget is used (`n ≡ 1 mod 4`) -/
def gad (n : ℕ) : ℕ := if n % 4 = 1 then 1 else 0
/-- effective length of column `k` (column `p` loses cell 0 to the gadget) -/
def leff (n k : ℕ) : ℕ := colLen n k - (if n % 4 = 1 ∧ k = pD n then 1 else 0)
def mD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 2 == 1)).length
def FD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 4 == 1)).length
def HD (n : ℕ) : ℕ := ((colKeys n).filter (fun k => leff n k % 4 == 2)).length
def cD (n : ℕ) : ℕ := 2 * n / 32
def aD (n : ℕ) : ℕ := mD n - cD n
def x0 (n : ℕ) : ℕ := 2 * sig n + 4 * aD n + 4 * gad n

/-- `p = pD n` is odd, `≥ 73`, `81N/128 + 16 ≤ p² ≤ 87N/128` (copy of `Residues.pL_spec'`) -/
theorem pD_spec {n : ℕ} (hn : 4096 ≤ n) :
    pD n % 2 = 1 ∧ 73 ≤ pD n ∧ 81 * (2 * n) + 16 * 128 ≤ 128 * (pD n * pD n) ∧
      128 * (pD n * pD n) ≤ 87 * (2 * n) := by
  set s := Nat.sqrt (87 * (2 * n) / 128) with hs
  have h74 : 74 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have hle : s * s ≤ 87 * (2 * n) / 128 := Nat.sqrt_le _
  have hlt : 87 * (2 * n) / 128 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hb1 : pD n ≤ s := by unfold pD; split <;> omega
  have hb2 : s ≤ pD n + 1 := by unfold pD; split <;> omega
  have hodd : pD n % 2 = 1 := by unfold pD; split <;> omega
  refine ⟨hodd, by omega, ?_, ?_⟩
  · have h1 : (s + 1) * (s + 1) ≤ (pD n + 2) * (pD n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 87 * (2 * n) < 128 * ((pD n + 2) * (pD n + 2)) := by omega
    obtain ⟨c, hc⟩ : ∃ c, pD n = c + 73 := ⟨pD n - 73, by omega⟩
    rw [hc] at h2 ⊢
    nlinarith [sq_nonneg c]
  · have : pD n * pD n ≤ s * s := Nat.mul_le_mul hb1 hb1
    omega

/-- `4p ≤ 64p ≤ N`, `p ∈ colKeys n`, and column `p` has at least 7 cells -/
theorem pD_col {n : ℕ} (hn : 4096 ≤ n) :
    64 * pD n ≤ 2 * n ∧ pD n ∈ colKeys n ∧ 7 ≤ colLen n (pD n) := by
  obtain ⟨hodd, h73, hlo, hhi⟩ := pD_spec hn
  have hb : 73 * pD n ≤ pD n * pD n := Nat.mul_le_mul_right _ h73
  have h64 : 64 * pD n ≤ 2 * n := by omega
  refine ⟨h64, mem_colKeys.mpr ⟨hodd, by omega, by omega⟩, ?_⟩
  have := (mul_pow_le_iff (n := n) (k := pD n) (by omega) (by omega) 6).mp (by omega)
  omega

theorem leff_eq (n k : ℕ) : leff n k = freeLen n (pD n) k := rfl

theorem mD_eq (n : ℕ) : mD n = cntM n (pD n) := by
  unfold mD cntM; congr 1

theorem FD_eq (n : ℕ) : FD n = cntF n (pD n) := by
  unfold FD cntF; congr 1

theorem HD_eq (n : ℕ) : HD n = cntH n (pD n) := by
  unfold HD cntH; congr 1

/-- **C1–C4 for Design L's own `mD`, `FD`, `HD`** (`T = mD − FD` is the witness `cntT`):
`m = T + F`, `5N/64 − 2 ≤ m ≤ 11N/128 + 4`, `1 ≤ F ≤ 9N/512 + 3`, `H ≤ 9N/1024 + 3`,
`T ≥ N/16 − 2`. -/
theorem designL_counts_D {n : ℕ} (hn : 4096 ≤ n) :
    ∃ T : ℕ, mD n = T + FD n ∧ 5 * (2 * n) ≤ 64 * (mD n + 2) ∧
      128 * mD n ≤ 11 * (2 * n) + 4 * 128 ∧ 1 ≤ FD n ∧ 512 * FD n ≤ 9 * (2 * n) + 3 * 512 ∧
      1024 * HD n ≤ 9 * (2 * n) + 3 * 1024 ∧ 2 * n ≤ 16 * (T + 2) := by
  have hj : n % 4 = 1 → 7 ≤ colLen n (pD n) := fun _ => (pD_col hn).2.2
  refine ⟨cntT n (pD n), ?_, ?_, ?_, ?_, ?_, ?_, cntT_ge hn hj⟩
  · rw [mD_eq, FD_eq]; exact cntM_eq n _
  · rw [mD_eq]; exact (cntM_bounds hn hj).1
  · rw [mD_eq]; exact (cntM_bounds hn hj).2
  · rw [FD_eq]; exact cntF_pos hn hj
  · rw [FD_eq]; exact cntF_le hn hj
  · rw [HD_eq]; exact cntH_le hn hj

/-- **I1–I6** (`DesignL.ineqs`) for `a = aD n`, `c = cD n`, `F = FD n`, `H = HD n`, `N = 2n`,
and `c ≤ m` (so `aD` is a true difference). -/
theorem designL_ineqs_D {n : ℕ} (hn : 4096 ≤ n) :
    cD n ≤ mD n ∧ FD n ≤ aD n ∧ 16 * aD n + 32 ≤ 2 * n ∧ 8 * aD n + 16 * cD n + 20 ≤ 2 * n ∧
      8 * aD n + 8 * cD n + 16 * HD n + 60 ≤ 2 * n ∧ 2 * cD n + 4 * FD n + 2 ≤ 4 * aD n ∧
      8 * aD n + 32 * HD n + 124 ≤ 2 * n := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := designL_counts_D hn
  unfold aD cD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- bounds on σ, τ: `N < 4σ ≤ N + 8`, `N − 2 ≤ 2τ ≤ N`; both odd -/
theorem sig_tau_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 * n < 4 * sig n ∧ 4 * sig n ≤ 2 * n + 8 ∧ 2 * tau n ≤ 2 * n ∧ 2 * n ≤ 2 * tau n + 2 ∧
      sig n % 2 = 1 ∧ tau n % 2 = 1 := by
  unfold sig tau
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Chains** (`DesignL.chains`, `PROOF.md` Lemma 2: S3, V5, B3, B6, B9/B10) with `ε = gad n`:
* `σ + 2a + 2ε ≤ τ − 4c + 2`;
* `(2σ + 4a + 4ε + 8H) + 4 ≤ 2τ − 4c`;
* `τ + 2c + 4F + 2 ≤ (2σ + 4a + 4ε) − 1`;
* `(2σ + 4a + 4ε + 8H) + 17 ≤ 3σ + 2a − 4`;
* `3σ + 4a − 2 ≤ N − 1`. -/
theorem designL_chains {n : ℕ} (hn : 4096 ≤ n) :
    sig n + 2 * aD n + 2 * gad n + 4 * cD n ≤ tau n + 2 ∧
    2 * sig n + 4 * aD n + 4 * gad n + 8 * HD n + 4 + 4 * cD n ≤ 2 * tau n ∧
    tau n + 2 * cD n + 4 * FD n + 2 + 1 ≤ 2 * sig n + 4 * aD n + 4 * gad n ∧
    2 * sig n + 4 * aD n + 4 * gad n + 8 * HD n + 17 + 4 ≤ 3 * sig n + 2 * aD n ∧
    3 * sig n + 4 * aD n ≤ 2 * n + 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := designL_ineqs_D hn
  obtain ⟨s1, s2, t1, t2, -, -⟩ := sig_tau_bounds n (by omega)
  have hg : gad n ≤ 1 := by unfold gad; split <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- arithmetic core of (T), verbatim from `Ineq.lean` (`DesignL.tierT`) -/
theorem tierT_core (N c L : ℤ) (hN : 8192 ≤ N) (hc1 : 32 * c ≤ N) (hc2 : N < 32 * (c + 1))
    (hL : 512 * L ≤ N) : (L - 1) * N ≤ 4 * c * (c - 1) := by
  have hc : 255 ≤ c := by omega
  have h1 : 512 * ((L - 1) * N) ≤ N * N := by nlinarith
  have h2 : N * N ≤ (32 * c + 31) * (32 * c + 31) := by nlinarith
  nlinarith

/-- **(T)** (`PROOF.md` §5): `(L₁ − 1)·N ≤ 4c(c − 1)` with `L₁ = colLen n 1`, `c = cD n`. -/
theorem designL_tierT {n : ℕ} (hn : 4096 ≤ n) :
    ((colLen n 1 : ℤ) - 1) * (2 * n : ℤ) ≤ 4 * (cD n : ℤ) * ((cD n : ℤ) - 1) := by
  obtain ⟨-, hL⟩ := colLen_one hn
  apply tierT_core
  · omega
  · unfold cD; omega
  · unfold cD; omega
  · omega

/-- (T) in natural numbers -/
theorem designL_tierT_nat {n : ℕ} (hn : 4096 ≤ n) :
    (colLen n 1 - 1) * (2 * n) ≤ 4 * cD n * (cD n - 1) := by
  have h := designL_tierT hn
  have h14 := (colLen_one hn).1
  have hc : 1 ≤ cD n := by unfold cD; omega
  have e1 : ((colLen n 1 - 1 : ℕ) : ℤ) = (colLen n 1 : ℤ) - 1 := by omega
  have e2 : ((cD n - 1 : ℕ) : ℤ) = (cD n : ℤ) - 1 := by omega
  have : (((colLen n 1 - 1) * (2 * n) : ℕ) : ℤ) ≤ ((4 * cD n * (cD n - 1) : ℕ) : ℤ) := by
    push_cast [e1, e2]; exact h
  exact_mod_cast this

/-- **Lemma 5** (`PROOF.md` §6; `DesignL.psq`): for `N = 2n ≥ 8192` the root `p = pD n` is odd,
`p ≥ 73`, `4p ≤ N`, `81N/128 + 16 ≤ p² ≤ 87N/128`, and `p²` lies strictly inside
`M′ = [τ + 2c + 4F + 2, x₀ − 3]`: `τ + 2c + 4F + 2 < p²` and `p² < x₀ − 3`. -/
theorem designL_psq {n : ℕ} (hn : 4096 ≤ n) :
    pD n % 2 = 1 ∧ 73 ≤ pD n ∧ 4 * pD n ≤ 2 * n ∧
    81 * (2 * n) + 16 * 128 ≤ 128 * (pD n * pD n) ∧ 128 * (pD n * pD n) ≤ 87 * (2 * n) ∧
    tau n + 2 * cD n + 4 * FD n + 2 < pD n * pD n ∧ pD n * pD n + 3 < x0 n := by
  obtain ⟨hodd, h73, hlo, hhi⟩ := pD_spec hn
  obtain ⟨h64, -, -⟩ := pD_col hn
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := designL_counts_D hn
  obtain ⟨s1, s2, t1, t2, -, -⟩ := sig_tau_bounds n (by omega)
  refine ⟨hodd, h73, by omega, hlo, hhi, ?_, ?_⟩
  · unfold cD; omega
  · unfold x0 aD cD; omega

/-! ### The demand multiset in `DesignL.lean`'s vocabulary (for `sizesMatch`) -/

/-- column demand (verbatim from `DesignL.lean`) -/
def demandOfD (L : ℕ) : List ℕ :=
  if L % 4 = 1 then 5 :: List.replicate ((L - 5) / 4) 4
  else if L % 4 = 2 then 6 :: List.replicate ((L - 6) / 4) 4
  else if L % 4 = 3 then 3 :: List.replicate ((L - 3) / 4) 4
  else List.replicate (L / 4) 4

/-- number of 4-groups the columns `k ≥ 3` take (verbatim from `DesignL.lean`, there `qNeed`) -/
def qNeed (n : ℕ) : ℕ :=
  ((colKeys n).map fun k => ((demandOfD (leff n k)).filter (· == 4)).length).sum

theorem demandOfD_eq (L : ℕ) : demandOfD L = ruleL L := by
  unfold demandOfD ruleL
  split_ifs <;> first | rfl | (exfalso; omega)

theorem qNeed_eq (n : ℕ) : qNeed n = cntQ n (pD n) := by
  unfold qNeed cntQ
  congr 1
  apply List.map_congr_left
  intro k _
  rw [demandOfD_eq, leff_eq, ← List.countP_eq_length_filter]
  have h := count_ruleL (freeLen n (pD n) k) 4
  simp only [List.count_eq_countP] at h
  simpa using h

/-- **Demand multiset of Design L** in the order of `atoms`: `F` fives, `H` sixes,
`m − F` triples, `qNeed` quads. With `P.demand k = demandOf (leff n k)` this is the right-hand
side of `PartitionOK.sizesMatch`. No hypotheses. -/
theorem designL_demand_perm (n : ℕ) :
    ((colKeys n).flatMap (fun k => demandOfD (leff n k))).Perm
      (List.replicate (FD n) 5 ++ List.replicate (HD n) 6 ++
        List.replicate (mD n - FD n) 3 ++ List.replicate (qNeed n) 4) := by
  have h := demandL_perm n (pD n)
  have e : (fun k => demandOfD (leff n k)) = demandL n (pD n) := by
    funext k; rw [demandOfD_eq, leff_eq]; rfl
  have hT : mD n - FD n = cntT n (pD n) := by
    rw [mD_eq, FD_eq, cntM_eq]; omega
  rw [e, hT, FD_eq, HD_eq, qNeed_eq]
  refine h.trans ?_
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

/-- the `len` field for the columns `k ≥ 3` with `P.demand k = demandOf (leff n k)`, `P.j = pD n`:
`colStart + Σ demand = colLen` -/
theorem designL_len {n : ℕ} (hn : 4096 ≤ n) :
    ∀ k ∈ colKeys n, (if n % 4 = 1 ∧ k = pD n then 1 else 0) + (demandOfD (leff n k)).sum =
      colLen n k := by
  intro k hk
  have h := len_demandL (n := n) (j := pD n) (fun _ => by have := (pD_col hn).2.2; omega) k hk
  rw [demandOfD_eq, leff_eq]
  exact h

/-- **Cell count in `DesignL.lean`'s vocabulary**: with `htot` = the conclusion of
`Residues.total_cells` (needs `O1_baseEnum`),
`3(m − F) + 5F + 6H + 4·qNeed + L₁ + ε + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋`; so column 1 has
`L₁ = (n + δ − ε) − (3(m−F) + 5F + 6H + 4 qNeed)` cells, `δ = 0, −1, +1, 0`. -/
theorem designL_cell_count_D {n : ℕ} (hn : 4096 ≤ n)
    (htot : ((colKeys n).map (colLen n)).sum + colLen n 1 + (n + 1) / 2 = n + 2 * ((n + 2) / 4)) :
    3 * (mD n - FD n) + 5 * FD n + 6 * HD n + 4 * qNeed n + colLen n 1 + gad n + (n + 1) / 2 =
      n + 2 * ((n + 2) / 4) := by
  obtain ⟨-, hmem, h7⟩ := pD_col hn
  have h := designL_cell_count (n := n) (j := pD n) htot (fun _ => ⟨hmem, by omega⟩)
  have hT : mD n - FD n = cntT n (pD n) := by
    rw [mD_eq, FD_eq, cntM_eq]; omega
  rw [hT, FD_eq, HD_eq, qNeed_eq]
  unfold gad
  exact h

/-- the `ghost` field of `PartitionOK`/`LayoutOK` for `P.j = pD n` (stated for every `n ≥ 4096`,
so in particular when `n % 4 = 1`) -/
theorem designL_ghost {n : ℕ} (hn : 4096 ≤ n) :
    pD n ∈ colKeys n ∧ 2 * n < 4 * (pD n * pD n) ∧ pD n * pD n ≤ 2 * n := by
  obtain ⟨-, -, hlo, hhi⟩ := pD_spec hn
  exact ⟨(pD_col hn).2.1, by omega, by omega⟩

/-! ## §5 Design L v4: the junk bound (J) and the eights count (K)

Run-cutting definitions copied verbatim from `binary_final/DesignL.lean` (`xi`, `x1`, `hole`,
`loose`, `runs`, `runCount`, `runRest`, `runSpare`, `runJunk`, `pairUp`, `spares`, `junkRaw`). -/

abbrev SignedGroup := List (ℕ × Bool)

def loose (A B d : ℕ) : SignedGroup := [(A + d, true), (A, false), (B + d, false), (B, true)]

def xi (n : ℕ) : ℕ := tau n + 2 * cD n + 2
def x1 (n : ℕ) : ℕ := x0 n + 8 * HD n
def hole (n : ℕ) : ℕ := 3 * sig n + 4 * aD n - 2 * FD n - 2

/-- the free runs `(lo, hi, d)`: R1, R2, U, W, M″, M′ (M′ split at `p²` with the gadget) -/
def runs (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(sig n + 2 * aD n + 2 * gad n, tau n - 4 * cD n, 2), (tau n - 2 * cD n + 2, tau n, 2),
   (3 * sig n + 4 * aD n, 2 * n - 1, 2), (x1 n + 8, 2 * tau n - 4 * cD n, 4),
   (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2)] ++
  (if n % 4 = 1 then
    [(xi n + 4 * FD n, pD n * pD n - 2, 2), (pD n * pD n + 2, x0 n - 3, 2)]
  else [(xi n + 4 * FD n, x0 n - 3, 2)])

def runCount (r : ℕ × ℕ × ℕ) : ℕ := (r.2.1 - r.1) / r.2.2 + 1
def runRest (r : ℕ × ℕ × ℕ) : ℕ := r.1 + 4 * r.2.2 * (runCount r / 4)
def runSpare (r : ℕ × ℕ × ℕ) : List ℕ := if 2 ≤ runCount r % 4 then [runRest r] else []
def runJunk (r : ℕ × ℕ × ℕ) : List ℕ :=
  if runCount r % 4 = 1 then [runRest r]
  else if runCount r % 4 = 3 then [runRest r + 2 * r.2.2] else []

def pairUp (d : ℕ) : List ℕ → List SignedGroup × List ℕ
  | A :: B :: l => (loose A B d :: (pairUp d l).1, (pairUp d l).2)
  | [A] => ([], [A, A + d])
  | [] => ([], [])

def spares (n d : ℕ) : List ℕ := ((runs n).filter (fun r => r.2.2 == d)).flatMap runSpare

def junkRaw (n : ℕ) : List ℕ :=
  (if n % 4 = 2 then [1] else []) ++ [hole n] ++ (runs n).flatMap runJunk ++
    (pairUp 2 (spares n 2)).2 ++ (pairUp 4 (spares n 4)).2

theorem pairUp_snd_length (d : ℕ) : ∀ l : List ℕ, ((pairUp d l).2).length ≤ 2
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: l => by simpa [pairUp] using pairUp_snd_length d l

theorem length_flatMap_le_length {α β : Type*} (f : α → List β) (hf : ∀ a, (f a).length ≤ 1) :
    ∀ l : List α, (l.flatMap f).length ≤ l.length
  | [] => by simp
  | a :: l => by
      have := length_flatMap_le_length f hf l
      have := hf a
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem runJunk_length (r : ℕ × ℕ × ℕ) : (runJunk r).length ≤ 1 := by
  unfold runJunk; split_ifs <;> simp

theorem runs_length (n : ℕ) : (runs n).length = 6 + gad n := by
  unfold runs gad; split_ifs <;> simp

/-- **(J), first half**: the junk of Design L has at most 12 elements (for every `n`):
`ζ + 1 (hole) + (6 + ε) singles + 2 + 2 (unpaired dominoes)`, and `ζ + ε ≤ 1`. -/
theorem designL_junk_le (n : ℕ) : (junkRaw n).length ≤ 12 := by
  have h1 := length_flatMap_le_length runJunk runJunk_length (runs n)
  have h2 := runs_length n
  have h3 := pairUp_snd_length 2 (spares n 2)
  have h4 := pairUp_snd_length 4 (spares n 4)
  have h5 : (if n % 4 = 2 then [1] else ([] : List ℕ)).length + gad n ≤ 1 := by
    unfold gad; split_ifs <;> simp <;> omega
  unfold junkRaw
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- **(J)**: for `n ≥ 4096` the junk fits in column 1 with two cells to spare
(`L₁ ≥ 14`, and column 1 offers `L₁ − ζ ≥ 13` cells): `|J| + 2 ≤ colLen n 1`. -/
theorem designL_J {n : ℕ} (hn : 4096 ≤ n) : (junkRaw n).length + 2 ≤ colLen n 1 := by
  have h1 := designL_junk_le n
  have h2 := (colLen_one hn).1
  omega

/-- `K₈`: the number of block quads of odd numbers (step 2, size 8) cut from the free runs -/
def K8 (n : ℕ) : ℕ := (((runs n).filter (fun r => r.2.2 == 2)).map (fun r => runCount r / 4)).sum

/-- the block quads of R2, U and M″ alone -/
theorem K8_ge (n : ℕ) :
    runCount (tau n - 2 * cD n + 2, tau n, 2) / 4 + runCount (3 * sig n + 4 * aD n, 2 * n - 1, 2) / 4
      + runCount (x1 n + 19, 3 * sig n + 2 * aD n - 4, 2) / 4 ≤ K8 n := by
  unfold K8 runs
  by_cases h : n % 4 = 1 <;> simp [h, List.filter] <;> omega

/-- **(K)** (`PROOF.md` §5), with room for the surplus quads: `4c + 2·L₁ ≤ 8·K₈ + 8`.
So after removing up to `L₁/4` surplus quads from the eights, `4c ≤ 8·K₈' + 8` still holds. -/
theorem designL_K {n : ℕ} (hn : 4096 ≤ n) : 4 * cD n + 2 * colLen n 1 ≤ 8 * K8 n + 8 := by
  have hK := K8_ge n
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := designL_counts_D hn
  obtain ⟨s1, s2, t1, t2, -, -⟩ := sig_tau_bounds n (by omega)
  obtain ⟨-, hL⟩ := colLen_one hn
  have hg : gad n ≤ 1 := by unfold gad; split <;> omega
  simp only [runCount] at hK
  unfold x1 x0 at hK
  unfold aD at hK
  unfold cD at hK ⊢
  omega

/-- **(K′)** and the level chain of `PROOF.md` §5 ("Fit to `LayoutOK`", m = 1, levels
`[(K₈′, 8), (K₁₆′, 16), (c′, 4c)]`): if `s` step-2 block quads are dissolved into column 1
(`4·s ≤ L₁`, as column 1 has at most `L₁` cells), the remaining `K₈′ = K₈ − s` eights satisfy
`4c ≤ 8·K₈′ + 8`, `16 ≤ 8 + 8·K₈′` and `8 ≤ 4·1 + 4`. -/
theorem designL_K' {n : ℕ} (hn : 4096 ≤ n) {s : ℕ} (hs : 4 * s ≤ colLen n 1) :
    4 * cD n ≤ 8 * (K8 n - s) + 8 ∧ 16 ≤ 8 + 8 * (K8 n - s) ∧ 8 ≤ 4 * 1 + 4 := by
  have h := designL_K hn
  have hc : 256 ≤ cD n := by unfold cD; omega
  omega

/-- bridge to `DesignL.quads = (runs n).flatMap runQuads`, where
`runQuads r = (List.range (runCount r / 4)).map fun t => quad (r.1 + 4 * r.2.2 * t) r.2.2`:
the block quads of the step-2 runs number `K8 n` (stated for an arbitrary map `f` so that
`quad` need not be copied). -/
theorem K8_eq {α : Type} (f : ℕ × ℕ × ℕ → ℕ → α) (n : ℕ) :
    (((runs n).filter (fun r => r.2.2 == 2)).flatMap
      (fun r => (List.range (runCount r / 4)).map (f r))).length = K8 n := by
  simp [K8, List.length_flatMap]

/-! ### Run cutting conserves elements (a step towards the supply count / junk half of `len`) -/

/-- a run is cut into block quads, at most one spare pair and at most one single -/
theorem run_conservation (r : ℕ × ℕ × ℕ) :
    4 * (runCount r / 4) + 2 * (runSpare r).length + (runJunk r).length = runCount r := by
  unfold runSpare runJunk
  split_ifs <;> simp <;> omega

/-- pairing spare pairs: every spare pair ends in a loose quad or as two junk cells -/
theorem pairUp_conservation (d : ℕ) :
    ∀ l : List ℕ, 4 * (pairUp d l).1.length + (pairUp d l).2.length = 2 * l.length
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: l => by
      have := pairUp_conservation d l
      simp only [pairUp, List.length_cons]; omega

theorem cut_conservation : ∀ rs : List (ℕ × ℕ × ℕ), (∀ r ∈ rs, r.2.2 = 2 ∨ r.2.2 = 4) →
    4 * (rs.map (fun r => runCount r / 4)).sum
      + 2 * ((rs.filter (fun r => r.2.2 == 2)).flatMap runSpare).length
      + 2 * ((rs.filter (fun r => r.2.2 == 4)).flatMap runSpare).length
      + (rs.flatMap runJunk).length = (rs.map runCount).sum
  | [], _ => by simp
  | r :: rs, h => by
      have ih := cut_conservation rs (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hr := run_conservation r
      rcases h r (by simp) with h2 | h4
      · simp [List.filter_cons, h2] at ih ⊢; omega
      · simp [List.filter_cons, h4] at ih ⊢; omega

theorem runs_step (n : ℕ) : ∀ r ∈ runs n, r.2.2 = 2 ∨ r.2.2 = 4 := by
  unfold runs; split_ifs <;> simp

/-- **Run cutting conserves elements**: the elements of the free runs are exactly the cells of
the block quads (`DesignL.quads`), of the loose quads (`DesignL.looses`) and the run part of the
junk. -/
theorem designL_cut (n : ℕ) :
    4 * ((runs n).map (fun r => runCount r / 4)).sum
      + 4 * (pairUp 2 (spares n 2)).1.length + 4 * (pairUp 4 (spares n 4)).1.length
      + ((runs n).flatMap runJunk).length
      + (pairUp 2 (spares n 2)).2.length + (pairUp 4 (spares n 4)).2.length
      = ((runs n).map runCount).sum := by
  have h := cut_conservation (runs n) (runs_step n)
  have h2 := pairUp_conservation 2 (spares n 2)
  have h4 := pairUp_conservation 4 (spares n 4)
  simp only [spares] at h2 h4 ⊢
  omega

/-- the same with `junkRaw`: `4·(|quads| + |looses|) + |junkRaw| = Σ runCount + 1 + ζ`
(the hole, and the element 1 for `n ≡ 2`). -/
theorem designL_cut_junk (n : ℕ) :
    4 * ((runs n).map (fun r => runCount r / 4)).sum
      + 4 * ((pairUp 2 (spares n 2)).1.length + (pairUp 4 (spares n 4)).1.length)
      + (junkRaw n).length
      = ((runs n).map runCount).sum + 1 + (if n % 4 = 2 then 1 else 0) := by
  have h := designL_cut n
  unfold junkRaw
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

#print axioms designL_cut
#print axioms designL_cut_junk
#print axioms designL_K'
#print axioms K8_eq
#print axioms designL_junk_le
#print axioms designL_J
#print axioms designL_K
#print axioms designL_ghost
#print axioms designL_cell_count_D
#print axioms designL_demand_perm
#print axioms designL_len
#print axioms designL_counts_D
#print axioms designL_ineqs_D
#print axioms designL_chains
#print axioms designL_tierT
#print axioms designL_tierT_nat
#print axioms designL_psq
#print axioms designL_cell_count
#print axioms colLen_one
#print axioms cntF_pos
#print axioms designL_counts
#print axioms designL_ineqs
#print axioms demandL_cells
#print axioms sum_freeLen
#print axioms cntT_ge
#print axioms cntM_bounds
#print axioms cntF_le
#print axioms cntH_le
#print axioms cntM_eq
#print axioms demandL_perm
#print axioms census
#print axioms census_ge
#print axioms census_three
#print axioms len_demandE1
#print axioms len_demandL

end PowerProducts.BinaryDemand
