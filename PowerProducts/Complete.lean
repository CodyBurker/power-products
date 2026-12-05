import Mathlib

/-!
# Complete multisets (Lemma C of `research/proof_draft.md`)

The balance step of the square construction gives every basis direction a multiset of
coefficients and must choose signs so that the signed sum hits a prescribed target. The tool is
the classical notion of a *complete* sequence: listed so that each element is at most one more
than the sum of the elements after it (in the list below: `c :: l` with `c ≤ l.sum + 1`), every
value `0..sum` is a sub-sum, hence every target `t` with `|t| ≤ sum` and `t ≡ sum (mod 2)` is a
signed sum.

* `Complete l` — the recursive condition.
* `Complete.exists_sublist_sum` — every `m ≤ l.sum` is the sum of a sublist.
* `Complete.exists_signed_sum` — every target `t` with `|t| ≤ l.sum`, `t ≡ l.sum [ZMOD 2]` is
  `s.sum − (l.sum − s.sum)` for a sublist `s` (the elements of `s` get `+`, the rest `−`).
-/

namespace PowerProducts

/-- `c :: l` is complete if `c ≤ l.sum + 1` and `l` is complete (largest element first). -/
def Complete : List ℕ → Prop
  | [] => True
  | c :: l => c ≤ l.sum + 1 ∧ Complete l

theorem Complete.exists_sublist_sum :
    ∀ {l : List ℕ}, Complete l → ∀ m, m ≤ l.sum → ∃ s : List ℕ, s.Sublist l ∧ s.sum = m
  | [], _, m, hm => ⟨[], List.Sublist.slnil, by simp at hm; simp [hm]⟩
  | c :: l, h, m, hm => by
    obtain ⟨hc, hl⟩ := h
    simp only [List.sum_cons] at hm
    by_cases hml : m ≤ l.sum
    · obtain ⟨s, hs, hsum⟩ := Complete.exists_sublist_sum hl m hml
      exact ⟨s, hs.cons c, hsum⟩
    · obtain ⟨s, hs, hsum⟩ := Complete.exists_sublist_sum hl (m - c) (by omega)
      exact ⟨c :: s, hs.cons_cons c, by simp only [List.sum_cons]; omega⟩

theorem Complete.exists_signed_sum {l : List ℕ} (h : Complete l) (t : ℤ)
    (ht : |t| ≤ (l.sum : ℤ)) (hpar : t ≡ (l.sum : ℤ) [ZMOD 2]) :
    ∃ s : List ℕ, s.Sublist l ∧ (s.sum : ℤ) - ((l.sum : ℤ) - s.sum) = t := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (l.sum : ℤ) + t = 2 * k := by
    have hd : (2 : ℤ) ∣ (l.sum : ℤ) - t := Int.ModEq.dvd hpar
    obtain ⟨j, hj⟩ := hd
    exact ⟨l.sum - j, by linarith⟩
  have hk0 : 0 ≤ k := by
    have := neg_abs_le t
    omega
  have hkS : k ≤ (l.sum : ℤ) := by
    have := le_abs_self t
    omega
  obtain ⟨s, hs, hsum⟩ := h.exists_sublist_sum k.toNat (by omega)
  refine ⟨s, hs, ?_⟩
  have : (s.sum : ℤ) = k := by rw [hsum]; omega
  omega

/-- Completeness only depends on each suffix `c :: rest`: `c ≤ rest.sum + 1`. -/
theorem complete_of_suffix :
    ∀ {l : List ℕ}, (∀ c rest, (c :: rest) <:+ l → c ≤ rest.sum + 1) → Complete l
  | [], _ => trivial
  | c :: l, h => ⟨h c l (List.suffix_refl _),
      complete_of_suffix (fun c' r hs => h c' r (hs.trans (List.suffix_cons c l)))⟩

/-- In a list sorted in decreasing order, the elements below the head `c` of a suffix
`c :: rest` all lie in `rest`. -/
theorem filter_eq_of_suffix {l rest : List ℕ} {c : ℕ} (hl : l.Pairwise (· ≥ ·))
    (hs : (c :: rest) <:+ l) (p : ℕ → Bool) (hp : ∀ x, p x = true → x < c) :
    l.filter p = rest.filter p := by
  obtain ⟨pre, rfl⟩ := hs
  have hpre : ∀ a ∈ pre, c ≤ a := by
    intro a ha
    exact (List.pairwise_append.1 hl).2.2 a ha c (by simp)
  have h1 : pre.filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha hpa
    have := hp a hpa
    have := hpre a ha
    omega
  have h2 : p c = false := by
    by_contra hc
    have := hp c (by simpa using hc)
    omega
  simp [List.filter_append, h1, h2]

/-- **Lemma C** (`research/proof_draft.md`, §4). A decreasingly sorted list of coefficients is
complete if it contains a 1, at least `P` coefficients in {1, 2}, and the coefficients
`≤ P` sum to at least (every coefficient) − 1. In the construction P = 210 (the prefilled
blocks), and the last condition is "s210(b) ≥ max − 1". -/
theorem complete_of_blocks (P : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (h1 : 1 ∈ l) (hblocks : P ≤ (l.filter (fun x => x = 1 ∨ x = 2)).length)
    (hsmall : ∀ x ∈ l, x ≤ (l.filter (fun x => x ≤ P)).sum + 1) : Complete l := by
  apply complete_of_suffix
  intro c rest hs
  have hsub : ∀ (p : ℕ → Bool), (rest.filter p).sum ≤ rest.sum := fun p =>
    (List.filter_sublist (l := rest)).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hc : c ∈ l := hs.subset (by simp)
  rcases Nat.lt_or_ge c 2 with hc2 | hc2
  · omega
  rcases Nat.lt_or_ge c 3 with hc3 | hc3
  · -- c = 2: a 1 lies in rest
    have h1r : 1 ∈ rest.filter (fun x => x = 1) := by
      rw [← filter_eq_of_suffix hl hs _ (fun x hx => by simp at hx; omega)]
      simpa using h1
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ h1r
    have := hsub (fun x => x = 1)
    omega
  rcases Nat.lt_or_ge P c with hcP | hcP
  · -- c > P: every coefficient ≤ P lies in rest
    have := hsmall c hc
    rw [filter_eq_of_suffix hl hs _ (fun x hx => by simp at hx; omega)] at this
    have := hsub (fun x => x ≤ P)
    omega
  · -- 3 ≤ c ≤ P: the P coefficients in {1, 2} lie in rest
    rw [filter_eq_of_suffix hl hs _ (fun x hx => by simp at hx; omega)] at hblocks
    have hlen := List.length_le_sum_of_one_le (rest.filter (fun x => x = 1 ∨ x = 2))
      (fun i hi => by simp at hi; omega)
    have := hsub (fun x => x = 1 ∨ x = 2)
    omega

/-! ## Lemma R: the residual of the signed greedy -/

/-- The signed greedy: walk through the coefficients, subtracting `c` while the running value
is positive and adding it otherwise. -/
def signedGreedy : ℤ → List ℕ → ℤ
  | r, [] => r
  | r, c :: l => signedGreedy (if 0 < r then r - c else r + c) l

/-- **Lemma R** (`research/proof_draft.md`, §4). If every suffix `c :: rest` of the coefficient
list has `c − rest.sum ≤ D` (for a descending list: `D ≥ max_i (c_i − Σ_{l>i} c_l)`), and the start
satisfies `|r| ≤ D + l.sum`, then the greedy ends with `|r| ≤ D`. No sorting is needed. -/
theorem signedGreedy_abs_le (D : ℤ) :
    ∀ (l : List ℕ) (r : ℤ), (∀ c rest, (c :: rest) <:+ l → (c : ℤ) - rest.sum ≤ D) →
      |r| ≤ D + l.sum → |signedGreedy r l| ≤ D
  | [], r, _, hr => by simpa [signedGreedy] using hr
  | c :: l, r, hD, hr => by
    have hc := hD c l (List.suffix_refl _)
    have hD' : ∀ c' rest, (c' :: rest) <:+ l → (c' : ℤ) - rest.sum ≤ D :=
      fun c' r' hs => hD c' r' (hs.trans (List.suffix_cons c l))
    apply signedGreedy_abs_le D l _ hD'
    simp only [List.sum_cons, Nat.cast_add] at hr
    have hl0 : (0 : ℤ) ≤ l.sum := by positivity
    split_ifs with hpos
    · rw [abs_of_pos hpos] at hr
      rcases le_or_gt (c : ℤ) r with h | h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonpos (not_lt.1 hpos)] at hr
      rcases le_or_gt (c : ℤ) (-r) with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith

/-! ## Lemma Z*: the four basis directions absorb any defect -/

/-- The basis `e1 = (1,0,0,0)`, `e2 = (0,1,0,0)`, `d5 = (−2,0,1,0)`, `d7 = (0,2,0,−1)` of `ℤ⁴`. -/
def basisVec : Fin 4 → Fin 4 → ℤ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![-2, 0, 1, 0]
  | 3 => ![0, 2, 0, -1]

/-- Coordinates in that basis (it is unimodular): `(a, b, c, d) ↦ (a + 2c, b + 2d, c, −d)`. -/
def basisCoord (w : Fin 4 → ℤ) : Fin 4 → ℤ := ![w 0 + 2 * w 2, w 1 + 2 * w 3, w 2, -w 3]

theorem basis_decomp (w : Fin 4 → ℤ) : ∑ b, basisCoord w b • basisVec b = w := by
  funext i
  fin_cases i <;> simp [Fin.sum_univ_four, basisCoord, basisVec] <;> ring

/-- **Lemma Z*** (`research/proof_draft.md` §4). Let the four basis directions have complete
coefficient lists `C b`, and let `w` be the defect left by all other directions. If the basis
targets `t = basisCoord (−w)` satisfy `|t b| ≤ (C b).sum` and `t b ≡ (C b).sum (mod 2)`, then
signs on the basis coefficients cancel `w` exactly. -/
theorem basis_absorbs (C : Fin 4 → List ℕ) (hC : ∀ b, Complete (C b)) (w : Fin 4 → ℤ)
    (hbound : ∀ b, |basisCoord (-w) b| ≤ ((C b).sum : ℤ))
    (hpar : ∀ b, basisCoord (-w) b ≡ ((C b).sum : ℤ) [ZMOD 2]) :
    ∃ s : Fin 4 → List ℕ, (∀ b, (s b).Sublist (C b)) ∧
      (∑ b, (((s b).sum : ℤ) - ((C b).sum - (s b).sum)) • basisVec b) + w = 0 := by
  choose s hs hsum using fun b => (hC b).exists_signed_sum _ (hbound b) (hpar b)
  refine ⟨s, hs, ?_⟩
  simp only [hsum, basis_decomp]
  simp

end PowerProducts
