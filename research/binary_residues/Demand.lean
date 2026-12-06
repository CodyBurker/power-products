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

#print axioms census
#print axioms census_ge
#print axioms census_three
#print axioms len_demandE1
#print axioms len_demandL

end PowerProducts.BinaryDemand
