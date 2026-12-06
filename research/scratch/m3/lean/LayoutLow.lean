import PowerProducts.Layout

/-!
# Lemma B (`layout`) below 42000, with the sharp size facts for M3 (scratch)

* `layout_m3` (node L0 of `research/m3_proof.md` §6.2): the conclusion of `layout` without
  `103 A ≤ 100 (N − j)`, from `20 < A` and the room `A + 200 < 2n − j` for `A = selA r G`.
-/

namespace PowerProducts

open Classical in
/-- `layout` without `103 A ≤ 100 (N − j)`, from `20 < A` and the room `A + 200 < 2n − j`. -/
theorem layout_m3 (n : ℕ)
    (h20 : 20 < selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4))
    (hroom : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) + 200 <
      2 * n - coreJ (n % 4)) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ),
      let N := 2 * n
      let cl := (coreL r).map (CoreEntry.pair N)
      let cr := (coreR r).map (CoreEntry.pair N)
      let E := ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (N - coreJ r - A)).filter (fun x => x ∉ Del))
      r = n % 4 ∧
      prodPow cl = prodPow cr ∧
      (flattenPairs (cl ++ cr) ++ gads.flatMap (fun g => gadNums g.1 g.2) ++ E).Perm
        (List.range' 1 N) ∧
      (∀ g ∈ gads, (g.1 ∈ fixedTiles ∨ ∃ b, g.1 = t0Tile b) ∧ g.1.Good ∧ 0 < g.2 ∧
        Nat.Coprime g.2 210) ∧
      (coreL r).length + (coreR r).length + 4 * gads.length = n ∧
      E.length = 4 * gads.length ∧
      Del.length ≤ 4 ∧ Add.length ≤ 4 ∧ Del.Nodup ∧ Add.Nodup ∧
      (∀ x ∈ Add, 0 < x ∧ cellMax x = A ∧ ¬ coreCell r x ∧ A ≤ 6 * x ∧ x ≤ A) ∧
      (∀ x ∈ Add, x ∉ Del) ∧
      (∀ x ∈ Del, 0 < x ∧ A < 10 * x ∧ x ≤ A + 100 ∧ A < cellMax x ∧ ¬ coreCell r x) ∧
      (E.countP (fun x => x % 2 = 1)) % 2 = 0 ∧
      gads.length = gcount r A ∧
      (∀ τ, gads.countP (fun g => g.1 = τ) + 1 ≥
        ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card ∧
        gads.countP (fun g => g.1 = τ) ≤
        ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card + 1) ∧
      4 * gads.length ≤ A ∧ A + 200 < N - coreJ r ∧ N ≤ 2 * A + 26 ∧ n ≤ A + 16 := by
  set r := n % 4 with hr
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hcl, hcm, hc13⟩ := core_length hr4
  have hcore := coreSmall_facts r
  set c := (coreL r).length + (coreR r).length with hc
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  set A := selA r G with hAdef
  have hgc : gcount r A = G := gcount_selA r G
  have h4G : 4 * G ≤ A := hgc ▸ baseSet_card_le r A
  have hG1 : 1 ≤ G := by
    by_contra h0
    have hG0 : G = 0 := by omega
    have : selA r 0 = 0 := (Nat.find_eq_zero (gcount_unbounded r 0)).2 (Nat.zero_le _)
    rw [← hG0] at this
    omega
  obtain ⟨hA1, hAtop, hAcore⟩ := selA_top (r := r) hG1
  have hj := coreJ_le r
  have hAN : A + 200 < 2 * n - coreJ r := hroom
  have hNA : 2 * n ≤ 2 * A + 26 := by omega
  have hA20 : 20 < A := h20
  -- parity of the unswapped exponent set
  let E1 := (smoothList A).flatMap (classRun A)
  let E3 := List.range' (A + 1) (2 * n - coreJ r - A)
  let odd : ℕ → Bool := fun x => decide (x % 2 = 1)
  by_cases hpar : (E1.countP odd + E3.countP odd) % 2 = 0
  · -- no swap
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen n r A false [] [] [] (by omega) hA20 hAN (by omega) (by simp)
        List.nodup_nil (by simp) rfl rfl (by simp) rfl
    refine ⟨r, A, ((topList r A).filter (fun t => !false || t != A)).map gadOf ++ [], [], [], ?_⟩
    intro N cl cr E
    have hpi := parity_id A N (coreJ r) [] [] List.nodup_nil (by simp) (by omega) odd
    simp only [List.countP_nil, add_zero] at hpi
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, by simp, ?_, g12, g13,
      by omega, hAN, hNA, by omega⟩
    show (E.countP odd) % 2 = 0
    rw [hpi]; exact hpar
  · -- parity swap
    set Add := gadNums (tileOf (sv A)) (rough A) with hAdd
    set τ' := if Add.countP odd % 2 = 0 then tauB else tauA with hτ'
    have hτ : τ' = tauA ∨ τ' = tauB := by
      rw [hτ']; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨hkc, hk1, hfix, hgood, hDn, hDel'⟩ := swap_facts (r := r) hτ (A := A) (by omega)
    set k' := swapK τ' A
    have hodd : (Add.countP odd + (gadNums τ' k').countP odd) % 2 = 1 := by
      have hk2 := coprime_odd hkc
      rw [hτ']
      split_ifs with h
      · rw [odd_count_tauB hk2]; omega
      · rw [odd_count_tauA hk2]; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen n r A true (gadNums τ' k') Add [(τ', k')] (by omega) hA20 hAN (by omega)
        (fun _ => ⟨hA1, hAtop, hAcore⟩) hDn hDel' (by simp) rfl
        (by
          intro g hg
          rw [List.mem_singleton] at hg
          subst hg
          exact ⟨Or.inl hfix, hgood, by omega, hkc⟩) (by simp [hAdd])
    refine ⟨r, A, ((topList r A).filter (fun t => !true || t != A)).map gadOf ++ [(τ', k')],
      gadNums τ' k', Add, ?_⟩
    intro N cl cr E
    have hpi := parity_id A N (coreJ r) (gadNums τ' k') Add hDn
      (fun y hy => by obtain ⟨a, -, b, c, -⟩ := hDel' y hy; exact ⟨a, b, c⟩) (by omega) odd
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hDel', ?_, g12, g13,
      by omega, hAN, hNA, by omega⟩
    show (E.countP odd) % 2 = 0
    have h2 : E.countP odd + (gadNums τ' k').countP odd =
        E1.countP odd + E3.countP odd + Add.countP odd := hpi
    omega


/-! ## Fast exact counting -/

/-- Φ by inclusion–exclusion over the divisors of 210 (fast in the kernel). -/
def phiIE (x : ℕ) : ℕ :=
  (x + x / 6 + x / 10 + x / 14 + x / 15 + x / 21 + x / 35 + x / 210) -
    (x / 2 + x / 3 + x / 5 + x / 7 + x / 30 + x / 42 + x / 70 + x / 105)

theorem phiIE_small : ∀ r < 210, phiIE r = roughCount r := by
  intro r hr
  rw [← roughCountFast_eq]
  revert r
  decide +kernel

theorem phiIE_le_small : ∀ r < 210, (r / 2 + r / 3 + r / 5 + r / 7 + r / 30 + r / 42 + r / 70 + r / 105) ≤
    (r + r / 6 + r / 10 + r / 14 + r / 15 + r / 21 + r / 35 + r / 210) := by decide +kernel

theorem phiIE_period (q r : ℕ) (hr : r < 210) : phiIE (r + 210 * q) = phiIE r + 48 * q := by
  have hd : ∀ d k : ℕ, 0 < d → d * k = 210 → (r + 210 * q) / d = r / d + k * q := by
    intro d k hd hk; rw [← hk, mul_assoc, Nat.add_mul_div_left _ _ hd]
  have hle := phiIE_le_small r hr
  unfold phiIE
  rw [hd 6 35 (by norm_num) (by norm_num), hd 10 21 (by norm_num) (by norm_num), hd 14 15 (by norm_num) (by norm_num), hd 15 14 (by norm_num) (by norm_num), hd 21 10 (by norm_num) (by norm_num), hd 35 6 (by norm_num) (by norm_num), hd 210 1 (by norm_num) (by norm_num), hd 2 105 (by norm_num) (by norm_num), hd 3 70 (by norm_num) (by norm_num), hd 5 42 (by norm_num) (by norm_num), hd 7 30 (by norm_num) (by norm_num), hd 30 7 (by norm_num) (by norm_num), hd 42 5 (by norm_num) (by norm_num), hd 70 3 (by norm_num) (by norm_num), hd 105 2 (by norm_num) (by norm_num)]
  generalize r / 6 = a6 at *; generalize r / 10 = a10 at *; generalize r / 14 = a14 at *; generalize r / 15 = a15 at *; generalize r / 21 = a21 at *; generalize r / 35 = a35 at *; generalize r / 210 = a210 at *; generalize r / 2 = a2 at *; generalize r / 3 = a3 at *; generalize r / 5 = a5 at *; generalize r / 7 = a7 at *; generalize r / 30 = a30 at *; generalize r / 42 = a42 at *; generalize r / 70 = a70 at *; generalize r / 105 = a105 at *;
  omega

theorem phiIE_eq (x : ℕ) : phiIE x = roughCount x := by
  have hx : x = x % 210 + 210 * (x / 210) := (Nat.mod_add_div x 210).symm
  have hr := Nat.mod_lt x (show 210 > 0 by norm_num)
  rw [hx, phiIE_period _ _ hr, phiIE_small _ hr, add_comm (x % 210), roughCount_mul_add, add_comm]

/-! ## The core tops: `gcount r A + coreT r = gadgetCount A` for `A ≥ 20` -/

theorem coreTops_facts (r : ℕ) :
    ((fixedTiles.take (coreT r)).map (fun τ => V4.val τ.t4)).Nodup ∧
    ((fixedTiles.take (coreT r)).map (fun τ => V4.val τ.t4)).length = coreT r := by
  rcases coreT_cases r with h | h | h <;> rw [h] <;> decide +kernel

theorem gcount_add_coreT (r A : ℕ) (hA : 20 ≤ A) : gcount r A + coreT r = gadgetCount A := by
  classical
  have e : gadgetCount A = ((Finset.Icc 1 A).filter (fun x => topCell x)).card := by
    unfold gadgetCount topCell; convert rfl
  have e2 : gcount r A = (((Finset.Icc 1 A).filter (fun x => topCell x)).filter
      (fun x => ¬ coreCell r x)).card := by
    simp only [gcount, Finset.filter_filter]
  rw [e, e2, ← Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 A).filter _)
    (p := fun x => coreCell r x)]
  set L := (fixedTiles.take (coreT r)).map (fun τ => V4.val τ.t4)
  obtain ⟨hnd, hlen⟩ := coreTops_facts r
  have : (((Finset.Icc 1 A).filter (fun x => topCell x)).filter (fun x => coreCell r x)) =
      L.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, L, List.mem_map]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, htop⟩, hc⟩
      refine ⟨tileOf (sv x), hc.2, ?_⟩
      have e := val_sv_mul_rough (show 0 < x by omega)
      rw [hc.1, mul_one] at e
      rw [htop]; exact e
    · rintro ⟨τ, hτ, rfl⟩
      have hτf := List.mem_of_mem_take hτ
      have hsp := fixedTiles_spec hτf
      obtain ⟨hs, hr⟩ := sv_rough_of_eq (x := V4.val τ.t4) (v := τ.t4) (k := 1)
        (Nat.coprime_one_left _) (by rw [mul_one])
      have ht4 : tileOf τ.t4 = τ := hsp.2 _ (by simp [Tile.cells])
      have h20 := (coreSmall_facts r).2.2.2 τ hτ
      refine ⟨⟨⟨V4.val_pos _, by omega⟩, ?_⟩, ?_, ?_⟩
      · show (tileOf (sv _)).t4 = sv _
        rw [hs, ht4]
      · exact hr
      · rw [hs, ht4]; exact hτ
  rw [this, List.toFinset_card_of_nodup hnd, hlen]
  omega


/-! ## L3: an upper bound for `gcount` from non-base fibres -/

/-- The fibre of `s` above `A`: cells `x ≤ A` with smooth part `s` whose gadget reaches above `A`. -/
theorem fiber_nonbase_card (A : ℕ) (s : V4) :
    roughCount (A / V4.val s) - roughCount (A / V4.val (tileOf s).t4) ≤
      ((Finset.Icc 1 A).filter (fun x => sv x = s ∧ A < cellMax x)).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 A).filter (fun x => sv x = s)) (p := fun x => A < cellMax x)
  rw [Finset.filter_filter, Finset.filter_filter, card_fiber_sv] at hsplit
  have hY : ((Finset.Icc 1 A).filter (fun x => sv x = s ∧ ¬ A < cellMax x)).card ≤
      roughCount (A / V4.val (tileOf s).t4) := by
    rw [← card_fiber_sv]
    apply Finset.card_le_card_of_injOn cellMax
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨h1, -⟩, hs, hA⟩ := hx
      have hx0 : 0 < x := by omega
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨cellMax_pos hx0, by omega⟩, ?_⟩
      rw [← hs]
      exact (sv_rough_of_eq (rough_coprime hx0) rfl).1
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
      have hx0 : 0 < x := by omega
      have hy0 : 0 < y := by omega
      simp only [cellMax, hx.2.1, hy.2.1] at hxy
      have hk : rough x = rough y :=
        Nat.eq_of_mul_eq_mul_left (V4.val_pos _) hxy
      rw [← val_sv_mul_rough hx0, ← val_sv_mul_rough hy0, hx.2.1, hy.2.1, hk]
  omega

/-- **L3.** For a duplicate-free list `S` of exponent vectors (`m_s` the top of the tile of `s`):
`4 gcount r A + Σ_{s ∈ S} (Φ(⌊A/s⌋) − Φ(⌊A/m_s⌋)) ≤ A`. -/
theorem gcount_upper (r A : ℕ) (S : List V4) (hS : S.Nodup) :
    4 * gcount r A + (S.map (fun s => roughCount (A / V4.val s) -
      roughCount (A / V4.val (tileOf s).t4))).sum ≤ A := by
  classical
  let X : V4 → Finset ℕ := fun s => (Finset.Icc 1 A).filter (fun x => sv x = s ∧ A < cellMax x)
  have hsum : (S.map (fun s => roughCount (A / V4.val s) -
      roughCount (A / V4.val (tileOf s).t4))).sum ≤ ∑ s ∈ S.toFinset, (X s).card := by
    rw [List.sum_toFinset _ hS]
    apply List.sum_le_sum
    intro s _
    exact fiber_nonbase_card A s
  have hdisj : Set.PairwiseDisjoint (↑S.toFinset) X := by
    intro s _ t _ hst
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [X, Finset.mem_filter] at hx hx'
    exact hst (hx.2.1.symm.trans hx'.2.1)
  have hU : Disjoint (S.toFinset.biUnion X) (baseSet r A) := by
    rw [Finset.disjoint_left]
    intro x hx hb
    simp only [Finset.mem_biUnion, X, Finset.mem_filter] at hx
    obtain ⟨s, -, -, -, hc⟩ := hx
    simp only [baseSet, Finset.mem_filter] at hb
    omega
  have hsub : S.toFinset.biUnion X ∪ baseSet r A ⊆ Finset.Icc 1 A := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · simp only [Finset.mem_biUnion, X, Finset.mem_filter] at hx
      obtain ⟨s, -, h, -⟩ := hx; exact h
    · simp only [baseSet, Finset.mem_filter] at hx; exact hx.1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hU, Finset.card_biUnion hdisj, card_baseSet] at hc
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  omega

end PowerProducts
