import PowerProducts.Cancel

/-!
# Rich coefficient lists and the parity fix (M1, `research/asymptotic_proof.md` §4 steps 3–5)

* `signs_of_rich`: a coefficient list containing ≥ 210 values in {1, 2} (one of them 1) and
  enough values 210 can be signed to any target of the right size and parity (Lemma C).
* `parity_fix`: three block flips on the absorber types and one flip of the odd-weight X gadget
  `{21, 24, 28, 32}` reach every parity pattern.
-/

namespace PowerProducts

theorem sum_le_of_subperm {l₁ l₂ : List ℕ} (h : l₁.Subperm l₂) : l₁.sum ≤ l₂.sum := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← hp.sum_eq]
  exact hs.sum_le_sum (fun _ _ => Nat.zero_le _)

theorem signs_of_rich (l small h : List ℕ) (N : ℕ) (hsub : (small ++ h).Subperm l)
    (h1 : 1 ∈ small) (hs : ∀ x ∈ small, x = 1 ∨ x = 2) (hlen : 210 ≤ small.length)
    (hh : ∀ x ∈ h, x = 210) (hN : ∀ x ∈ l, x ≤ N) (hK : N ≤ 210 * h.length)
    (t : ℤ) (ht : |t| ≤ 210 * h.length) (hpar : t ≡ (l.sum : ℤ) [ZMOD 2]) :
    ∃ s : List Bool, s.length = l.length ∧ sgnSum s l = t := by
  have hhs : h.sum = 210 * h.length := by
    rw [List.eq_replicate_iff.2 ⟨rfl, hh⟩, List.sum_replicate, smul_eq_mul, List.length_replicate,
      mul_comm]
  have hhsub : h.Subperm l := (List.sublist_append_right small h).subperm.trans hsub
  apply exists_signs_of_blocks 210 l (hsub.subset (by simp [h1]))
  · have := (hsub.filter (fun x => x = 1 ∨ x = 2)).length_le
    rw [List.filter_append, List.length_append, List.filter_eq_self.2 (by simpa using hs)] at this
    omega
  · intro x hx
    have h2 := sum_le_of_subperm (hhsub.filter (fun x => x ≤ 210))
    rw [List.filter_eq_self.2 (by intro y hy; simp [hh y hy])] at h2
    have := hN x hx
    omega
  · have := sum_le_of_subperm hhsub
    have h3 : (210 * h.length : ℤ) ≤ (l.sum : ℤ) := by exact_mod_cast hhs ▸ this
    linarith
  · exact hpar

/-- **Parity fix.** The flips: `f1` (block on `(e1, e2)`: changes the parities of directions
0 and 1), `f2` (block on `(d5, e1)`: directions 2 and 0), `f3` (block on `(d7, e1)`: directions
3 and 0), `f4` (block on the X gadget of type `((3,0,0,−1), (2,−1,0,0))`, defect `u + 2v` or
`2u + v`: changes the parities of directions 0, 1, 3). -/
theorem parity_fix (r0 r1 r2 r3 s0 s1 s2 s3 : ℤ) : ∃ f1 f2 f3 f4 : Bool,
    (r0 + (if f4 then 7 else 8)) % 2 =
      (s0 + (if f1 then 1 else 2) + (if f2 then 2 else 1) + (if f3 then 2 else 1)) % 2 ∧
    (r1 + (if f4 then -2 else -1)) % 2 = (s1 + (if f1 then 2 else 1)) % 2 ∧
    r2 % 2 = (s2 + (if f2 then 1 else 2)) % 2 ∧
    (r3 + (if f4 then -1 else -2)) % 2 = (s3 + (if f3 then 1 else 2)) % 2 := by
  rcases Int.emod_two_eq_zero_or_one (r0 - s0) with a | a <;>
  rcases Int.emod_two_eq_zero_or_one (r1 - s1) with b | b <;>
  rcases Int.emod_two_eq_zero_or_one (r2 - s2) with c | c <;>
  rcases Int.emod_two_eq_zero_or_one (r3 - s3) with d | d
  all_goals first
    | exact ⟨false, false, false, false, by simp only [Bool.false_eq_true, ite_false]; omega⟩
    | exact ⟨false, false, false, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨false, false, true, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨false, false, true, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨false, true, false, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨false, true, false, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨false, true, true, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨false, true, true, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, false, false, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, false, false, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, false, true, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, false, true, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, true, false, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, true, false, true, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, true, true, false, by simp only [Bool.false_eq_true, ite_false, ite_true]; omega⟩
    | exact ⟨true, true, true, true, by simp only [ite_true]; omega⟩

end PowerProducts
