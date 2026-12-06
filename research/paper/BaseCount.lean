import Mathlib.Tactic

/-!
# The count of the binary base set (paper, Lemma 1.6)

Scratch formalisation for `research/paper/paper.tex`; not part of the Lake library.

`InB0 N x`: `x = k * 2 ^ i` with `k` odd and `4 * k ≤ N` (the column of `k` has at least three
cells `k, 2k, 4k ≤ N`).

* `not_inB0_iff`: for `1 ≤ x ≤ 2n`, `x` is outside the base set iff `x` is odd with `2x > n`, or
  `x ≡ 2 (mod 4)` with `x > n`.
* `card_B0`: `|B₀(n)| + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋`.
* `card_B0_mod4`: `|B₀(n)| = n, n - 1, n + 1, n` for `n ≡ 0, 1, 2, 3 (mod 4)`.
-/

namespace PowerProducts.Paper

/-- `x` lies in a column with at least three cells. -/
def InB0 (N x : ℕ) : Prop := ∃ k i, k % 2 = 1 ∧ x = k * 2 ^ i ∧ 4 * k ≤ N

theorem not_inB0_iff (n x : ℕ) (hx1 : 1 ≤ x) (hx : x ≤ 2 * n) :
    ¬ InB0 (2 * n) x ↔ (x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) := by
  constructor
  · intro h
    by_contra hc
    apply h
    have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    by_cases hodd : x % 2 = 1
    · exact ⟨x, 0, hodd, by simp, by omega⟩
    · by_cases h2 : x % 4 = 2
      · exact ⟨x / 2, 1, by omega, by omega, by omega⟩
      · have h0 : x % 4 = 0 := by omega
        obtain ⟨i, k, hk, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
        have hk' : k % 2 = 1 := Nat.odd_iff.mp hk
        rcases i with _ | _ | i
        · simp at h0; omega
        · simp at h0; omega
        · refine ⟨k, i + 2, hk', by ring, ?_⟩
          have e : 2 ^ (i + 1 + 1) * k = 4 * (2 ^ i * k) := by ring
          have h2 : k ≤ 2 ^ i * k := Nat.le_mul_of_pos_left k (by positivity)
          rw [e] at hx
          omega
  · rintro h ⟨k, i, hk, rfl, h4k⟩
    rcases i with _ | _ | i
    · simp at h; omega
    · simp at h; omega
    · have : k * 2 ^ (i + 2) = 4 * (k * 2 ^ i) := by ring
      rw [this] at h
      omega

open Finset in
/-- The complement of the base set, as a filter of `[1, 2n]`. -/
theorem card_E0 (n : ℕ) :
    ((Icc 1 (2 * n)).filter
      (fun x => (x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x))).card
      = (n - (n + 2) / 4) + ((n + 1) / 2 - (n + 2) / 4) := by
  have hA : (Icc 1 (2 * n)).filter (fun x => x % 2 = 1 ∧ n < 2 * x)
      = (Ico ((n + 2) / 4) n).image (fun j => 2 * j + 1) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hB : (Icc 1 (2 * n)).filter (fun x => x % 4 = 2 ∧ n < x)
      = (Ico ((n + 2) / 4) ((n + 1) / 2)).image (fun j => 4 * j + 2) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨x / 4, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [filter_or, card_union_of_disjoint, hA, hB, card_image_of_injective, card_image_of_injective]
  · simp
  · intro a b h; simp only at h; omega
  · intro a b h; simp only at h; omega
  · rw [disjoint_filter]
    intro x _ h1 h2
    omega

open Finset in
open Classical in
/-- **Count of the base set** (paper, Lemma 1.6):
`|B₀(n)| + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋`. -/
theorem card_B0 (n : ℕ) :
    ((Icc 1 (2 * n)).filter (fun x => InB0 (2 * n) x)).card + (n + 1) / 2
      = n + 2 * ((n + 2) / 4) := by
  have hsplit := card_filter_add_card_filter_not
    (s := Icc 1 (2 * n)) (fun x => InB0 (2 * n) x)
  have hcongr : (Icc 1 (2 * n)).filter (fun x => ¬ InB0 (2 * n) x)
      = (Icc 1 (2 * n)).filter
        (fun x => (x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x)) := by
    apply filter_congr
    intro x hx
    rw [mem_Icc] at hx
    exact not_inB0_iff n x hx.1 hx.2
  rw [hcongr, card_E0] at hsplit
  simp only [Nat.card_Icc] at hsplit
  omega

open Finset in
open Classical in
/-- `|B₀(n)| = n + ε(n)` with `ε = 0, -1, +1, 0` for `n ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem card_B0_mod4 (n : ℕ) :
    (n % 4 = 0 → ((Icc 1 (2 * n)).filter (fun x => InB0 (2 * n) x)).card = n) ∧
    (n % 4 = 1 → ((Icc 1 (2 * n)).filter (fun x => InB0 (2 * n) x)).card + 1 = n) ∧
    (n % 4 = 2 → ((Icc 1 (2 * n)).filter (fun x => InB0 (2 * n) x)).card = n + 1) ∧
    (n % 4 = 3 → ((Icc 1 (2 * n)).filter (fun x => InB0 (2 * n) x)).card = n) := by
  have h := card_B0 n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hn <;> omega

#print axioms not_inB0_iff
#print axioms card_E0
#print axioms card_B0
#print axioms card_B0_mod4

end PowerProducts.Paper
