import PowerProducts.Basic
import Mathlib.Tactic

/-!
# Binary design: the residue classes (research/binary_residues, agent L2)

Vocabulary of `research/binary_final/Obligations.lean` (branch `exp/binary-final`); the `Defs`
below are copied verbatim from it (research files cannot import each other).

Contents
* §1 `oddPart`: basic facts.
* §2 `colLen`: `k * 2^i ≤ 2n ↔ i < colLen n k`.
* §3 the exponent test: for `1 ≤ x ≤ 2n`, `4·oddPart x ≤ 2n` fails iff `x` is odd with `n < 2x`
  or `x ≡ 2 (mod 4)` with `n < x`.
* §4 the square gadget `(a²)^e = a^(2e)` for n ≡ 1 (mod 4): the choice `bOf n` and its facts.
* §5 the count: `#{x ∈ [1,2n] : 4·oddPart x ≤ 2n} = n + δ`, δ = 0, −1, +1, 0 for n ≡ 0,1,2,3 mod 4,
  and `baseList`/`expList` have length `n` in every class.
-/

namespace PowerProducts.BinaryResidues

open PowerProducts

/-! ## Defs (verbatim from Obligations.lean) -/

/-- Odd part of a natural number (`oddPart 0 = 0`). -/
def oddPart (x : ℕ) : ℕ :=
  if h : x ≠ 0 ∧ x % 2 = 0 then oddPart (x / 2) else x
decreasing_by omega

/-- odd `k` with `3 ≤ k` and `4k ≤ 2n`, increasing -/
def colKeys (n : ℕ) : List ℕ :=
  (List.range (n / 2 + 1)).filter (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)

/-- number of `i` with `k·2^i ≤ 2n` (for `k ≥ 1`) -/
def colLen (n k : ℕ) : ℕ := Nat.log 2 (2 * n / k) + 1

/-- first used position of column 1: base `1` is an exponent when `n ≡ 2 (mod 4)` -/
def start1 (n : ℕ) : ℕ := if n % 4 = 2 then 1 else 0

/-! ## §1 `oddPart` -/

theorem oddPart_of_odd {x : ℕ} (h : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]; simp [h]

theorem oddPart_zero : oddPart 0 = 0 := by rw [oddPart]; simp

theorem oddPart_even {x : ℕ} (h0 : x ≠ 0) (h : x % 2 = 0) : oddPart x = oddPart (x / 2) := by
  rw [oddPart]; simp [h0, h]

theorem oddPart_two_mul {x : ℕ} (h0 : x ≠ 0) : oddPart (2 * x) = oddPart x := by
  rw [oddPart_even (by omega) (by omega)]; congr 1; omega

theorem oddPart_mul_two_pow {k : ℕ} (hk : k % 2 = 1) (i : ℕ) : oddPart (k * 2 ^ i) = k := by
  induction i with
  | zero => simpa using oddPart_of_odd hk
  | succ i ih =>
      have : k * 2 ^ (i + 1) = 2 * (k * 2 ^ i) := by ring
      rw [this, oddPart_two_mul, ih]
      have : 0 < k * 2 ^ i := Nat.mul_pos (by omega) (by positivity)
      omega

/-- every positive number is its odd part times a power of two -/
theorem exists_oddPart_mul : ∀ x : ℕ, x ≠ 0 → ∃ i, x = oddPart x * 2 ^ i ∧ oddPart x % 2 = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
      intro h0
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · obtain ⟨i, hi, ho⟩ := ih (x / 2) (by omega) (by omega)
        refine ⟨i + 1, ?_, ?_⟩
        · rw [oddPart_even h0 h, pow_succ, ← mul_assoc, ← hi]; omega
        · rw [oddPart_even h0 h]; exact ho
      · exact ⟨0, by simp [oddPart_of_odd h], by rw [oddPart_of_odd h]; exact h⟩

theorem oddPart_le (x : ℕ) : oddPart x ≤ x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp [oddPart_zero]
  · obtain ⟨i, hi, _⟩ := exists_oddPart_mul x (by omega)
    calc oddPart x = oddPart x * 1 := (mul_one _).symm
      _ ≤ oddPart x * 2 ^ i := Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
      _ = x := hi.symm

/-! ## §2 `colLen` -/

theorem mul_pow_le_iff {n k : ℕ} (hk : 0 < k) (hkn : k ≤ 2 * n) (i : ℕ) :
    k * 2 ^ i ≤ 2 * n ↔ i < colLen n k := by
  unfold colLen
  have hq : 2 * n / k ≠ 0 := by
    have := Nat.div_pos hkn hk
    omega
  rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hq, Nat.le_div_iff_mul_le hk, mul_comm]

/-! ## §3 the exponent test -/

/-- `x` is an exponent of the pure binary design: odd with `2x > n`, or `≡ 2 (mod 4)` with `x > n`. -/
def isExp (n x : ℕ) : Bool := (x % 2 == 1 && decide (n < 2 * x)) || (x % 4 == 2 && decide (n < x))

theorem base_iff_not_isExp {n x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * n) :
    4 * oddPart x ≤ 2 * n ↔ isExp n x = false := by
  unfold isExp
  have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have hle : oddPart x ≤ x / 4 := by
      rw [oddPart_even (by omega) (by omega), oddPart_even (by omega) (by omega)]
      have : x / 2 / 2 = x / 4 := by omega
      rw [this]; exact oddPart_le _
    have e1 : x % 2 = 0 := by omega
    simp [h, e1]; omega
  · have e1 : x % 2 = 1 := by omega
    rw [oddPart_of_odd e1]; simp [h, e1]; omega
  · have e1 : x % 2 = 0 := by omega
    rw [oddPart_even (by omega) e1, oddPart_of_odd (by omega)]; simp [h, e1]; omega
  · have e1 : x % 2 = 1 := by omega
    rw [oddPart_of_odd e1]; simp [h, e1]; omega

/-! ## §4 the square gadget for `n ≡ 1 (mod 4)`

The extra base is `a² = (3b)²`, with exponent `e = 3b²`; the base `a = 3b` (cell 0 of its column)
gets `2e` on the other side. `(a²)^e = a^(2e)` is an exact identity (2-adic defect 0).
`{9b² | 3b², 6b²}` is the T1 triple `{3a' | a', 2a'}` at `a' = 3b²`. -/

/-- 2-adic item (verbatim from `Absorber1D.lean` / `BinaryFinal.lean`) -/
structure Item2 where
  lhs : List (ℕ × ℕ)
  rhs : List (ℕ × ℕ)
  dl : ℕ
  dr : ℕ

namespace Item2

def Valid (i : Item2) : Prop := prodPow i.lhs * 2 ^ i.dl = prodPow i.rhs * 2 ^ i.dr

def size (i : Item2) : ℕ := ((i.dl : ℤ) - i.dr).natAbs

end Item2

/-- the gadget identity `(j²)^e = j^(2e)` -/
theorem sq_gadget (j e : ℕ) : prodPow [(j * j, e)] = prodPow [(j, 2 * e)] := by
  simp [← pow_two, ← pow_mul]

/-- the gadget as a 2-adic item: base `j*j` with exponent `e` against base `j` with `2e` -/
def sqItem (j e : ℕ) : Item2 := ⟨[(j * j, e)], [(j, 2 * e)], 0, 0⟩

/-- **The square item is valid** (for all `j`, `e`; no hypotheses). -/
theorem sqItem_valid (j e : ℕ) : (sqItem j e).Valid := by
  simp only [sqItem, Item2.Valid]; rw [sq_gadget]

/-- its defect size is `0`: it never needs to be flipped -/
theorem sqItem_size (j e : ℕ) : (sqItem j e).size = 0 := rfl

/-- the same item written with the column cell `j * 2^0` (the shape of `colSide`) -/
theorem sqItem_valid' (j e : ℕ) :
    (⟨[(j * j, e)], [(j * 2 ^ 0, 2 * e)], 0, 0⟩ : Item2).Valid := by
  simpa [sqItem] using sqItem_valid j e

/-- the largest odd `b` with `9b² ≤ 2n` (computable) -/
def bOf (n : ℕ) : ℕ :=
  if Nat.sqrt (2 * n / 9) % 2 = 1 then Nat.sqrt (2 * n / 9) else Nat.sqrt (2 * n / 9) - 1

/-- the root `j = 3b` of the extra base `j*j` -/
def jOf (n : ℕ) : ℕ := 3 * bOf n

/-- the exponent `e = 3b²` of the extra base -/
def eOf (n : ℕ) : ℕ := 3 * (bOf n * bOf n)

/-- `b = bOf n` is odd, `≥ 29`, and `3N/4 < 9b² ≤ N` (`N = 2n`), for every `n ≥ 4096`. -/
theorem bOf_spec {n : ℕ} (hn : 4096 ≤ n) :
    bOf n % 2 = 1 ∧ 29 ≤ bOf n ∧ 9 * (bOf n * bOf n) ≤ 2 * n ∧
      3 * (2 * n) < 4 * (9 * (bOf n * bOf n)) := by
  set s := Nat.sqrt (2 * n / 9) with hs
  have h30 : 30 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have hle : s * s ≤ 2 * n / 9 := Nat.sqrt_le _
  have hlt : 2 * n / 9 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hb1 : bOf n ≤ s := by unfold bOf; split <;> omega
  have hb2 : s ≤ bOf n + 1 := by unfold bOf; split <;> omega
  have hodd : bOf n % 2 = 1 := by unfold bOf; split <;> omega
  refine ⟨hodd, by omega, ?_, ?_⟩
  · have : bOf n * bOf n ≤ s * s := Nat.mul_le_mul hb1 hb1
    omega
  · have h1 : (s + 1) * (s + 1) ≤ (bOf n + 2) * (bOf n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * n < 9 * ((bOf n + 2) * (bOf n + 2)) := by omega
    obtain ⟨c, hc⟩ : ∃ c, bOf n = c + 29 := ⟨bOf n - 29, by omega⟩
    rw [hc] at h2 ⊢
    nlinarith [sq_nonneg c]

theorem bOf_odd {n : ℕ} (hn : 4096 ≤ n) : Odd (bOf n) := Nat.odd_iff.mpr (bOf_spec hn).1

/-- **Everything the layout needs about the gadget** (`N = 2n`, `b = bOf n`, `j = 3b`, `e = 3b²`),
for every `n ≥ 4096`:
* `j ∈ colKeys n`, `j` odd;
* `j² ≤ N < 4j²`, i.e. the v2 `ghost` field, and `4·oddPart (j²) > N` (`j²` is not a binary base);
* `e` odd, `N/4 < e`, `3e ≤ N` (T1 index range), and `j² = 3e` (so `{j² | e, 2e}` is the T1
  triple at `a' = e`). -/
theorem gadget_spec {n : ℕ} (hn : 4096 ≤ n) :
    jOf n ∈ colKeys n ∧ jOf n % 2 = 1 ∧
    jOf n * jOf n ≤ 2 * n ∧ 2 * n < 4 * (jOf n * jOf n) ∧
    eOf n % 2 = 1 ∧ 2 * n < 4 * eOf n ∧ 3 * eOf n ≤ 2 * n ∧
    jOf n * jOf n = 3 * eOf n ∧ 2 * n < 4 * oddPart (jOf n * jOf n) := by
  obtain ⟨hodd, h29, h9, h6⟩ := bOf_spec hn
  have hsq : bOf n * bOf n % 2 = 1 := by rw [Nat.mul_mod, hodd]
  have haa : jOf n * jOf n = 9 * (bOf n * bOf n) := by unfold jOf; ring
  have hb2 : 29 * bOf n ≤ bOf n * bOf n := Nat.mul_le_mul_right _ h29
  have hao : jOf n % 2 = 1 := by unfold jOf; omega
  refine ⟨?_, hao, by omega, by omega, by unfold eOf; omega, by unfold eOf; omega,
    by unfold eOf; omega, by unfold eOf; omega, ?_⟩
  · unfold colKeys jOf
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · rw [oddPart_of_odd (by rw [Nat.mul_mod, hao])]; omega

/-- the v2 `LayoutOK.ghost` field for `L.j = jOf n` -/
theorem ghost_field {n : ℕ} (hn : 4096 ≤ n) :
    jOf n ∈ colKeys n ∧ 2 * n < 4 * (jOf n * jOf n) ∧ jOf n * jOf n ≤ 2 * n := by
  obtain ⟨h1, _, h2, h3, _⟩ := gadget_spec hn
  exact ⟨h1, h3, h2⟩

/-- the gadget's exponents `e`, `2e` are exponents of the pure design (`e` odd in `(N/4, N/2]`,
`2e ≡ 2 mod 4` in `(N/2, N]`), `j² = 3e` is one too (it becomes the extra base), and the three
are distinct -/
theorem gadget_exps {n : ℕ} (hn : 4096 ≤ n) :
    isExp n (eOf n) = true ∧ isExp n (2 * eOf n) = true ∧ isExp n (jOf n * jOf n) = true ∧
    eOf n ≠ jOf n * jOf n ∧ 2 * eOf n ≠ jOf n * jOf n ∧ eOf n ≠ 2 * eOf n ∧
    1 ≤ eOf n ∧ 2 * eOf n ≤ 2 * n := by
  obtain ⟨_, hao, h1, h2, h3, h4, h5, h6, _⟩ := gadget_spec hn
  have hsq : jOf n * jOf n % 2 = 1 := by rw [Nat.mul_mod, hao]
  refine ⟨?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · unfold isExp; simp [h3]; omega
  · unfold isExp
    have e1 : 2 * eOf n % 2 = 0 := by omega
    have e2 : 2 * eOf n % 4 = 2 := by omega
    simp [e1, e2]; omega
  · unfold isExp; simp [hsq]; omega

/-- column `j = jOf n` has at least 7 cells (`64 j ≤ 2n`), so at least 6 remain after cell 0 is
used by the gadget -/
theorem colLen_jOf {n : ℕ} (hn : 4096 ≤ n) : 7 ≤ colLen n (jOf n) := by
  obtain ⟨hodd, h29, h9, _⟩ := bOf_spec hn
  have hb : 29 * bOf n ≤ bOf n * bOf n := Nat.mul_le_mul_right _ h29
  have hj : jOf n * 2 ^ 6 ≤ 2 * n := by
    unfold jOf; omega
  have := (mul_pow_le_iff (n := n) (k := jOf n) (by unfold jOf; omega)
    (by unfold jOf at hj ⊢; omega) 6).mp hj
  omega

/-! ### A second choice of the root (Design L of `exp/binary-design`, `verify.py`)

`p = isqrt(5N/8)`, minus 1 if even: the largest odd `p` with `p² ≤ 5N/8`. Any odd `j` with
`N/4 < j² ≤ N` works for the gadget; this one is not tied to the T1 family. -/

/-- the largest odd `p` with `p² ≤ 5N/8`, `N = 2n` -/
def pOf (n : ℕ) : ℕ :=
  if Nat.sqrt (5 * (2 * n) / 8) % 2 = 1 then Nat.sqrt (5 * (2 * n) / 8)
  else Nat.sqrt (5 * (2 * n) / 8) - 1

/-- `p = pOf n` is odd, `≥ 69`, with `N/2 < p² ≤ 5N/8` (so `N/4 < p² ≤ N`), for `n ≥ 4096`. -/
theorem pOf_spec {n : ℕ} (hn : 4096 ≤ n) :
    pOf n % 2 = 1 ∧ 69 ≤ pOf n ∧ 8 * (pOf n * pOf n) ≤ 5 * (2 * n) ∧
      2 * n < 2 * (pOf n * pOf n) := by
  set s := Nat.sqrt (5 * (2 * n) / 8) with hs
  have h70 : 70 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have hle : s * s ≤ 5 * (2 * n) / 8 := Nat.sqrt_le _
  have hlt : 5 * (2 * n) / 8 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hb1 : pOf n ≤ s := by unfold pOf; split <;> omega
  have hb2 : s ≤ pOf n + 1 := by unfold pOf; split <;> omega
  have hodd : pOf n % 2 = 1 := by unfold pOf; split <;> omega
  refine ⟨hodd, by omega, ?_, ?_⟩
  · have : pOf n * pOf n ≤ s * s := Nat.mul_le_mul hb1 hb1
    omega
  · have h1 : (s + 1) * (s + 1) ≤ (pOf n + 2) * (pOf n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 5 * (2 * n) < 8 * ((pOf n + 2) * (pOf n + 2)) := by omega
    obtain ⟨c, hc⟩ : ∃ c, pOf n = c + 69 := ⟨pOf n - 69, by omega⟩
    rw [hc] at h2 ⊢
    nlinarith [sq_nonneg c]

/-- the v2 `LayoutOK.ghost` field for `L.j = pOf n`, plus oddness and `p² ` not a binary base -/
theorem ghost_field_pOf {n : ℕ} (hn : 4096 ≤ n) :
    pOf n ∈ colKeys n ∧ 2 * n < 4 * (pOf n * pOf n) ∧ pOf n * pOf n ≤ 2 * n ∧
      2 * n < 4 * oddPart (pOf n * pOf n) := by
  obtain ⟨hodd, h69, h8, h2⟩ := pOf_spec hn
  have hb : 69 * pOf n ≤ pOf n * pOf n := Nat.mul_le_mul_right _ h69
  refine ⟨?_, by omega, by omega, ?_⟩
  · unfold colKeys
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · rw [oddPart_of_odd (by rw [Nat.mul_mod, hodd])]; omega

/-- **General form**: for any odd `j ≥ 3` with `N/4 < j² ≤ N` and `4j ≤ N`, the v2 ghost field
holds and `j²` is an exponent of the pure design (not a binary base). -/
theorem ghost_field_of {n j : ℕ} (hodd : j % 2 = 1) (h3 : 3 ≤ j) (h4 : 4 * j ≤ 2 * n)
    (hlo : 2 * n < 4 * (j * j)) (hhi : j * j ≤ 2 * n) :
    (j ∈ colKeys n ∧ 2 * n < 4 * (j * j) ∧ j * j ≤ 2 * n) ∧
      2 * n < 4 * oddPart (j * j) ∧ isExp n (j * j) = true := by
  have hsq : j * j % 2 = 1 := by rw [Nat.mul_mod, hodd]
  refine ⟨⟨?_, hlo, hhi⟩, ?_, ?_⟩
  · unfold colKeys
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · rw [oddPart_of_odd hsq]; omega
  · unfold isExp; simp [hsq]; omega

/-- the gadget's exponents: any odd `e` with `N/4 < e ≤ N/2` gives exponents `e`, `2e` of the
pure design -/
theorem isExp_pair {n e : ℕ} (hodd : e % 2 = 1) (hlo : 2 * n < 4 * e) (_hhi : e ≤ n) :
    isExp n e = true ∧ isExp n (2 * e) = true := by
  constructor
  · unfold isExp; simp [hodd]; omega
  · unfold isExp
    have e1 : 2 * e % 2 = 0 := by omega
    have e2 : 2 * e % 4 = 2 := by omega
    simp [e1, e2]; omega

/-! ### The root of Design L v4: `p² ∈ [81N/128 + 16, 87N/128]` (inside the free run M′) -/

/-- Design L v4 root: `s = ⌊√(87N/128)⌋`, `p = s` if `s` is odd, else `s − 1` (`N = 2n`) -/
def pL (n : ℕ) : ℕ :=
  if Nat.sqrt (87 * (2 * n) / 128) % 2 = 1 then Nat.sqrt (87 * (2 * n) / 128)
  else Nat.sqrt (87 * (2 * n) / 128) - 1

/-- `p = pL n` is odd, `≥ 73`, and `81N/128 + 16 ≤ p² ≤ 87N/128`, for `n ≥ 4096`. -/
theorem pL_spec' {n : ℕ} (hn : 4096 ≤ n) :
    pL n % 2 = 1 ∧ 73 ≤ pL n ∧ 81 * (2 * n) + 16 * 128 ≤ 128 * (pL n * pL n) ∧
      128 * (pL n * pL n) ≤ 87 * (2 * n) := by
  set s := Nat.sqrt (87 * (2 * n) / 128) with hs
  have h74 : 74 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have hle : s * s ≤ 87 * (2 * n) / 128 := Nat.sqrt_le _
  have hlt : 87 * (2 * n) / 128 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hb1 : pL n ≤ s := by unfold pL; split <;> omega
  have hb2 : s ≤ pL n + 1 := by unfold pL; split <;> omega
  have hodd : pL n % 2 = 1 := by unfold pL; split <;> omega
  refine ⟨hodd, by omega, ?_, ?_⟩
  · have h1 : (s + 1) * (s + 1) ≤ (pL n + 2) * (pL n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 87 * (2 * n) < 128 * ((pL n + 2) * (pL n + 2)) := by omega
    obtain ⟨c, hc⟩ : ∃ c, pL n = c + 73 := ⟨pL n - 73, by omega⟩
    rw [hc] at h2 ⊢
    nlinarith [sq_nonneg c]
  · have : pL n * pL n ≤ s * s := Nat.mul_le_mul hb1 hb1
    omega

/-- **`pL_spec`** in the form asked by the coordinator (`N = 2n`). -/
theorem pL_spec {n : ℕ} (hn : 4096 ≤ n) :
    Odd (pL n) ∧ 81 * (2 * n) + 16 * 128 ≤ 128 * (pL n * pL n) ∧
      128 * (pL n * pL n) ≤ 87 * (2 * n) := by
  obtain ⟨h1, _, h2, h3⟩ := pL_spec' hn
  exact ⟨Nat.odd_iff.mpr h1, h2, h3⟩

/-- the v2 `LayoutOK.ghost` field for `L.j = pL n`; `p²` is odd, an exponent of the pure design
and not a binary base -/
theorem ghost_field_pL {n : ℕ} (hn : 4096 ≤ n) :
    (pL n ∈ colKeys n ∧ 2 * n < 4 * (pL n * pL n) ∧ pL n * pL n ≤ 2 * n) ∧
      2 * n < 4 * oddPart (pL n * pL n) ∧ isExp n (pL n * pL n) = true := by
  obtain ⟨hodd, h73, hlo, hhi⟩ := pL_spec' hn
  have hb : 73 * pL n ≤ pL n * pL n := Nat.mul_le_mul_right _ h73
  exact ghost_field_of hodd (by omega) (by omega) (by omega) (by omega)

/-- column `pL n` has at least 7 cells (`64 p ≤ 2n`) -/
theorem colLen_pL {n : ℕ} (hn : 4096 ≤ n) : 7 ≤ colLen n (pL n) := by
  obtain ⟨hodd, h73, hlo, hhi⟩ := pL_spec' hn
  have hb : 73 * pL n ≤ pL n * pL n := Nat.mul_le_mul_right _ h73
  have hj : pL n * 2 ^ 6 ≤ 2 * n := by omega
  have := (mul_pow_le_iff (n := n) (k := pL n) (by omega) (by omega) 6).mp hj
  omega

/-! ## §5 The number of cells (for Design L's Count, `PROOF.md` §6)

`Σ_{k ∈ colKeys n} colLen n k + colLen n 1 = |B₀| = n + δ(n mod 4)`, given `O1_baseEnum`
(proved by X in `research/binary_cover/Cover.lean`; taken as a hypothesis here because research
files cannot import each other). -/

/-- number of exponents of the pure design among `1..m` -/
theorem countP_isExp (n : ℕ) : ∀ m : ℕ, (List.range' 1 m).countP (isExp n) =
    ((m + 1) / 2 - (n / 2 + 1) / 2) + ((m + 2) / 4 - (n + 2) / 4)
  | 0 => by simp
  | m + 1 => by
      rw [List.range'_concat, List.countP_append, countP_isExp n m]
      simp only [List.countP_cons, List.countP_nil, isExp, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      split <;> omega

/-- **Base count**, uniform form: `|B₀| + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋`
(so `|B₀| = n, n − 1, n + 1, n` for `n ≡ 0, 1, 2, 3 mod 4`). -/
theorem count_B0 (n : ℕ) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n))).length +
      (n + 1) / 2 = n + 2 * ((n + 2) / 4) := by
  rw [← List.countP_eq_length_filter]
  have h1 : (List.range' 1 (2 * n)).countP (fun x => decide (4 * oddPart x ≤ 2 * n)) =
      (List.range' 1 (2 * n)).countP (fun x => !isExp n x) := by
    apply List.countP_congr
    intro x hx
    rw [List.mem_range'_1] at hx
    have := base_iff_not_isExp (n := n) hx.1 (by omega)
    cases h : isExp n x <;> simp [this, h]
  have h2 := List.length_eq_countP_add_countP (isExp n) (l := List.range' 1 (2 * n))
  have h3 := countP_isExp n (2 * n)
  simp only [List.length_range'] at h2
  have h4 : (List.range' 1 (2 * n)).countP (fun a => decide ¬isExp n a = true) =
      (List.range' 1 (2 * n)).countP (fun x => !isExp n x) :=
    List.countP_congr (fun x _ => by simp)
  rw [h1, ← h4]
  omega

/-- `O1_baseEnum`, verbatim from `research/binary_final/Obligations.lean` -/
def O1_baseEnum : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((colKeys n).flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) ++
      (List.range (colLen n 1)).map (fun i => 2 ^ i)).Perm
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)))

theorem length_flatMap_cells (n : ℕ) : ∀ K : List ℕ,
    (K.flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i))).length =
      (K.map (colLen n)).sum
  | [] => by simp
  | a :: K => by
      rw [List.flatMap_cons, List.length_append, length_flatMap_cells n K]
      simp

/-- **Number of cells**: `Σ_{k ≥ 3} L_k + L₁ + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋`, i.e. the columns
have `n, n − 1, n + 1, n` cells for `n ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem total_cells (h1 : O1_baseEnum) {n : ℕ} (hn : 2 ≤ n) :
    ((colKeys n).map (colLen n)).sum + colLen n 1 + (n + 1) / 2 = n + 2 * ((n + 2) / 4) := by
  have h := (h1 n hn).length_eq
  rw [List.length_append, length_flatMap_cells, List.length_map, List.length_range] at h
  have := count_B0 n
  omega

theorem total_cells_mod4 (h1 : O1_baseEnum) {n : ℕ} (hn : 2 ≤ n) :
    (n % 4 = 0 → ((colKeys n).map (colLen n)).sum + colLen n 1 = n) ∧
    (n % 4 = 1 → ((colKeys n).map (colLen n)).sum + colLen n 1 + 1 = n) ∧
    (n % 4 = 2 → ((colKeys n).map (colLen n)).sum + colLen n 1 = n + 1) ∧
    (n % 4 = 3 → ((colKeys n).map (colLen n)).sum + colLen n 1 = n) := by
  have h := total_cells h1 hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h4 <;> omega

#print axioms count_B0
#print axioms total_cells
#print axioms total_cells_mod4
#print axioms pL_spec
#print axioms ghost_field_pL
#print axioms colLen_pL
#print axioms pOf_spec
#print axioms ghost_field_pOf
#print axioms ghost_field_of
#print axioms isExp_pair
#print axioms sqItem_valid
#print axioms bOf_spec
#print axioms gadget_spec
#print axioms ghost_field
#print axioms gadget_exps
#print axioms colLen_jOf
#print axioms mul_pow_le_iff
#print axioms base_iff_not_isExp

#eval (bOf 4096, jOf 4096, eOf 4096, bOf 5398, bOf 100000)

end PowerProducts.BinaryResidues
