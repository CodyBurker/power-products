import CoinsN.Change

/-!
# Coins, crumbs, change by rule — fixed signs cancel (agent LF)

The generic facts behind items 5–7 of K's rule (`CANDIDATE_COINS.md` §2; K's `Foursome.lean`):

* `foursome` — **the foursome principle**: torques in arithmetic progression taken with the sides
  `+ − − + + − − + …` cancel in fours; what is left of `F` of them is `0`, the last torque, one
  step, or both (`F mod 4 = 0, 1, 2, 3`);
* `alt_const` — equal torques with the sides `+ − + − …` cancel in pairs; `H mod 2` are left;
* `notesFit_of_lt` — a remainder below `m·Δ` needs at most `m/2` notes of each side: the notes
  are there (`NotesFit`).
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame

/-- the torque of blocks with given sides -/
theorem sum_turn (s : ℕ → Bool) (f : ℕ → Block) (m : ℕ) :
    (((List.range m).map fun i => turn (s i) (f i)).map (wsum 0)).sum =
      ((List.range m).map fun i => sg (s i) * wsum 0 (f i)).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i _ => wsum_turn _ _)

/-- **The foursome principle.** Torques in arithmetic progression (step `c`) with the sides
`+ − − +` cancel in fours. -/
theorem foursome (c : ℤ) (f : ℕ → ℤ) (hf : ∀ i, f (i + 1) = f i + c) : ∀ F : ℕ,
    ((List.range F).map fun i => sg (decide (i % 4 = 0 ∨ i % 4 = 3)) * f i).sum =
      if F % 4 = 0 then 0 else if F % 4 = 1 then f (F - 1) else if F % 4 = 2 then -c
        else -c - f (F - 1)
  | 0 => by simp
  | F + 1 => by
      have ih := foursome c f hf F
      have hs := hf (F - 1)
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.add_sub_cancel]
      rcases (by omega : F % 4 = 0 ∨ F % 4 = 1 ∨ F % 4 = 2 ∨ F % 4 = 3) with h | h | h | h
      · rw [if_pos h, if_neg (by omega), if_pos (by omega)]
        simp [h, sg]
      · rw [show F - 1 + 1 = F by omega] at hs
        rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [h, sg]
        linarith
      · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        simp [h, sg]
        ring
      · rw [show F - 1 + 1 = F by omega] at hs
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [h, sg]
        linarith

/-- equal torques with the sides `+ − + − …` cancel in pairs -/
theorem alt_const (W : ℤ) (f : ℕ → ℤ) : ∀ H : ℕ, (∀ i < H, f i = W) →
    ((List.range H).map fun i => sg (decide (i % 2 = 0)) * f i).sum = W * ((H % 2 : ℕ) : ℤ)
  | 0, _ => by simp
  | H + 1, hf => by
      have ih := alt_const W f H (fun i hi => hf i (by omega))
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hf H (by omega)]
      rcases Nat.mod_two_eq_zero_or_one H with h | h
      · rw [h, show (H + 1) % 2 = 1 by omega]; simp [h, sg]
      · rw [h, show (H + 1) % 2 = 0 by omega]; simp [h, sg]

/-- **The notes are there**: a remainder below `m·Δ` asks for at most `m/2` notes of its side. -/
theorem notesFit_of_lt (Δ m : ℕ) (R : ℤ) (h : |R| < (m : ℤ) * Δ) : NotesFit Δ m R := by
  unfold NotesFit
  by_cases hk : notesK Δ R = 0
  · exact Or.inl hk
  · right
    have h1 : 2 * Δ * notesK Δ R ≤ R.natAbs + Δ := Nat.mul_div_le _ _
    have h2 : R.natAbs < m * Δ := by
      zify; exact h
    by_contra hc
    have h3 : m + 1 ≤ 2 * notesK Δ R := by split_ifs at hc <;> omega
    have h4 : (m + 1) * Δ ≤ 2 * notesK Δ R * Δ := Nat.mul_le_mul_right _ h3
    have h5 : 2 * Δ * notesK Δ R = 2 * notesK Δ R * Δ := by ring
    have h6 : (m + 1) * Δ = m * Δ + Δ := by ring
    generalize 2 * Δ * notesK Δ R = u at *
    generalize 2 * notesK Δ R * Δ = v at *
    generalize (m + 1) * Δ = w at *
    generalize m * Δ = z at *
    omega

end PowerProducts.CoinsN
