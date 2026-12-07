/-! WIP (NOT CHECKED, not part of DesignL.lean): bank1/bank2/bank4 for designL.
Append before section 6 of DesignL.lean and compile DesignLCheck.lean; last attempt had errors in
`colKeys_filter_le5` (final simp) and possibly `List.take_append`. -/

/-! ## 5e. `bank1`, `bank2`, `bank4` (LEAN): the coins are among the groups -/

theorem demandOf_fours (L : ℕ) (h : 11 ≤ L) : 2 ≤ ((demandOf L).filter (· == 4)).length := by
  unfold demandOf
  split_ifs <;> simp [List.filter_cons, List.filter_replicate] <;> omega

theorem colKeys_filter_le5 (n : ℕ) (hn : 4096 ≤ n) : (colKeys n).filter (· ≤ 5) = [3, 5] := by
  unfold colKeys
  obtain ⟨r, hr⟩ : ∃ r, n / 2 + 1 = 6 + r := ⟨n / 2 + 1 - 6, by omega⟩
  rw [hr, List.range_add, List.filter_append, List.filter_append]
  have h2 : ((List.map (fun x => 6 + x) (List.range r)).filter
      (fun k => k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)).filter (· ≤ 5) = [] := by
    rw [List.filter_filter, List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Bool.decide_and]
    simp
    intros
    omega
  rw [h2, List.append_nil]
  have a12 : 12 ≤ 2 * n := by omega
  have a20 : 20 ≤ 2 * n := by omega
  simp [List.range_succ, List.filter_append, List.filter_cons, a12, a20]

theorem pD_gt5 (n : ℕ) (hn : 4096 ≤ n) : 5 < pD n := by
  obtain ⟨_, h2, _⟩ := designL_ghost n hn
  by_contra h
  have : pD n * pD n ≤ 5 * pD n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem qNeed_ge (n : ℕ) (hn : 4096 ≤ n) : 3 ≤ qNeed n := by
  have h5 := pD_gt5 n hn
  have hsub : ((colKeys n).filter (· ≤ 5)).Sublist (colKeys n) := List.filter_sublist
  rw [colKeys_filter_le5 n hn] at hsub
  have hle := (hsub.map (fun k => ((demandOf (leff n k)).filter (· == 4)).length)).sum_le_sum
    (fun _ _ => Nat.zero_le _)
  have l3 : leff n 3 = colLen n 3 := by unfold leff; rw [if_neg (by omega)]; rfl
  have l5 : leff n 5 = colLen n 5 := by unfold leff; rw [if_neg (by omega)]; rfl
  have c3 : 11 ≤ colLen n 3 := colLen_ge_of n 3 10 (by omega) (by norm_num; omega)
  have c5 : 11 ≤ colLen n 5 := colLen_ge_of n 5 10 (by omega) (by norm_num; omega)
  have f3 := demandOf_fours (leff n 3) (by omega)
  have f5 := demandOf_fours (leff n 5) (by omega)
  unfold qNeed
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hle
  omega

theorem coins_mem (n : ℕ) (hn : 4096 ≤ n) : ∀ g ∈ coins n, g ∈ (designL n).groups := by
  intro g hg
  have hq := qNeed_ge n hn
  show g ∈ atoms n (needSw n) ++ (allq n).take (qNeed n)
  apply List.mem_append_right
  unfold allq
  obtain ⟨r, hr⟩ : ∃ r, qNeed n = (coins n).length + r := ⟨qNeed n - 3, by simp [coins]; omega⟩
  rw [List.append_assoc, hr, List.take_append]
  exact List.mem_append_left _ hg

theorem x1_pos (n : ℕ) : 1 ≤ x1 n := by unfold x1 x0 sig; omega

/-- **bank1, bank2, bank4** for Design L v4 -/
theorem designL_bank (n : ℕ) (hn : 4096 ≤ n) :
    1 ∈ dSizes n (designL n) ∧ 2 ∈ dSizes n (designL n) ∧ 1 ≤ (dSizes n (designL n)).count 4 := by
  have h1 := x1_pos n
  have m1 := coins_mem n hn (loose (x1 n) (x1 n + 3) 1) (by simp [coins])
  have m2 := coins_mem n hn (loose (x1 n + 9) (x1 n + 15) 2) (by simp [coins])
  have m4 := coins_mem n hn (loose (x1 n - 1) (x1 n + 7) 6) (by simp [coins])
  have d1 : (gDefect (loose (x1 n) (x1 n + 3) 1)).natAbs = 1 := by
    rw [loose_defect]; push_cast; ring_nf; rfl
  have d2 : (gDefect (loose (x1 n + 9) (x1 n + 15) 2)).natAbs = 2 := by
    rw [loose_defect]; push_cast; ring_nf; rfl
  have d4 : (gDefect (loose (x1 n - 1) (x1 n + 7) 6)).natAbs = 4 := by
    rw [loose_defect]; push_cast [h1]; ring_nf; rfl
  have k : ∀ g ∈ (designL n).groups, (gDefect g).natAbs ∈ dSizes n (designL n) := fun g hg =>
    List.mem_append_left _ (List.mem_map_of_mem hg)
  refine ⟨d1 ▸ k _ m1, d2 ▸ k _ m2, List.count_pos_iff.2 (d4 ▸ k _ m4)⟩
