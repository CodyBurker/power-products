import PowerProducts.Layout

/-!
# Lemma B (`layout`) for M3 from n ≥ 8462, with the layout facts of `research/m3_proof.md` §3

Nodes of `research/m3_proof.md` §6.2:
* L0 `layout_m3`: the conclusion of `layout` without `103 A ≤ 100 (N − j)`, from `20 < A` and the
  room `A + 200 < 2n − j` for `A = selA r G` (proof = the proof of `layout`).
* L1 `gcount_add_coreT`: `gcount r A + coreT r = gadgetCount A` for `A ≥ 20` (exact core term).
* L3 `gcount_upper`: `4 gcount r A + Σ_{s∈S} (Φ(A/s) − Φ(A/m_s)) ≤ A` for any duplicate-free `S`;
  F5 `hi_upper`: `100000 hi ≤ 107346 A + 34200000` (the 50-vector list `S_L3`).
* exact count `gadgetCount_eq_gcF`: `gadgetCount A = Σ_{t ∈ topsNat} Φ(⌊A/t⌋)` for `A ≤ 40000`
  (all 99 tops ≤ 40000, enumerated by the kernel over an exponent box; `phiIE` is Φ by
  inclusion–exclusion, `phiIE_eq`).
* G-R `room_all`: `RoomOK A hi` (`D̄(hi − ⌈A/6⌉) + A + 100 ≤ hi`, `D̄` the regime-1 ladder bound)
  for every `A ≥ 16122`: 44 monotone intervals on [16122, 40000] (`roomPts`), `gcount_linear`
  above 40000.
* F7 `A_ge_of_count`: `n ≥ 8462 ⇒ A ≥ 16122` (one exact count, `gcF 16121 = 2116`).
* `layout_low`: one existential for `n ≥ 8462` with all of the above about the same `A`.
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


/-! ## Exact `gadgetCount` on `[0, 40000]` (all tops ≤ 40000, enumerated by the kernel) -/

/-- The exponent box `[0,16) × [0,10) × [0,7) × [0,6)` (contains every `v` with `val v ≤ 40000`). -/
def boxV : List V4 :=
  (List.range 16).flatMap fun a => (List.range 10).flatMap fun b =>
    (List.range 7).flatMap fun c => (List.range 6).map fun d => ((a, b, c, d) : V4)

/-- All tile tops `v` with `val v ≤ 40000`. -/
def topsBox : List V4 := boxV.filter (fun v => decide (V4.val v ≤ 40000) && IsTop v)

/-- Their values (99 numbers, in box order); checked against `topsBox` by the kernel. -/
def topsNat : List ℕ := [175, 189, 2187, 10, 70, 350, 1750, 6, 42, 2058, 14406, 210, 10290, 150, 1050, 7350, 36750, 26250, 18750, 18, 18522, 13230, 9450, 6750, 33750, 810, 23814, 17010, 12150, 4374, 30618, 21870, 39366, 20, 588, 60, 2940, 2100, 252, 108, 756, 540, 972, 392, 1176, 8232, 840, 5880, 29400, 3000, 21000, 15000, 72, 360, 216, 1512, 10584, 7560, 5400, 37800, 27000, 13608, 9720, 17496, 1200, 144, 432, 32, 1568, 96, 672, 32928, 480, 23520, 16800, 12000, 288, 6048, 30240, 21600, 7776, 38880, 576, 1728, 896, 384, 18816, 13440, 9600, 24192, 17280, 31104, 10752, 7680, 38400, 13824, 6144, 30720, 24576]

theorem topsBox_val : topsBox.map V4.val = topsNat := by decide +kernel

theorem topsBox_nodup : topsBox.Nodup := by
  have h : topsNat.Nodup := by decide +kernel
  rw [← topsBox_val] at h
  exact List.Nodup.of_map _ h

theorem topsBox_top : topsBox.all IsTop = true := by
  rw [List.all_eq_true]
  intro v hv
  simp only [topsBox, List.mem_filter, Bool.and_eq_true] at hv
  exact hv.2.2

theorem val_ge_pows (v : V4) : 2 ^ v.1 ≤ V4.val v ∧ 3 ^ v.2.1 ≤ V4.val v ∧
    5 ^ v.2.2.1 ≤ V4.val v ∧ 7 ^ v.2.2.2 ≤ V4.val v := by
  obtain ⟨a, b, c, d⟩ := v
  have h2 : 0 < 2 ^ a := by positivity
  have h3 : 0 < 3 ^ b := by positivity
  have h5 : 0 < 5 ^ c := by positivity
  have h7 : 0 < 7 ^ d := by positivity
  have hp : 0 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by positivity
  simp only [V4.val]
  exact ⟨Nat.le_of_dvd hp ⟨3 ^ b * 5 ^ c * 7 ^ d, by ring⟩,
    Nat.le_of_dvd hp ⟨2 ^ a * 5 ^ c * 7 ^ d, by ring⟩,
    Nat.le_of_dvd hp ⟨2 ^ a * 3 ^ b * 7 ^ d, by ring⟩,
    Nat.le_of_dvd hp ⟨2 ^ a * 3 ^ b * 5 ^ c, by ring⟩⟩

theorem mem_topsBox {v : V4} (hv : V4.val v ≤ 40000) (ht : (tileOf v).t4 = v) : v ∈ topsBox := by
  obtain ⟨g2, g3, g5, g7⟩ := val_ge_pows v
  have b2 : v.1 < 16 := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 16 ≤ v.1 by omega)
    omega
  have b3 : v.2.1 < 10 := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 10 ≤ v.2.1 by omega)
    omega
  have b5 : v.2.2.1 < 7 := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 7 ≤ v.2.2.1 by omega)
    omega
  have b7 : v.2.2.2 < 6 := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 7 by norm_num) (show 6 ≤ v.2.2.2 by omega)
    omega
  obtain ⟨a, b, c, d⟩ := v
  simp only [topsBox, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, IsTop]
  refine ⟨?_, hv, ht⟩
  simp only [boxV, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨a, b2, b, b3, c, b5, d, b7, rfl⟩

/-- The computable count: `Σ_{t ∈ topsNat} Φ(⌊A/t⌋)`. -/
def gcF (A : ℕ) : ℕ := (topsNat.map (fun t => phiIE (A / t))).sum

theorem gcF_eq_list (A : ℕ) :
    gcF A = (topsBox.map (fun v => roughCount (A / V4.val v))).sum := by
  rw [gcF, ← topsBox_val, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp [phiIE_eq]

/-- **Exact count.** `gadgetCount A = gcF A` for `A ≤ 40000`. -/
theorem gadgetCount_eq_gcF {A : ℕ} (hA : A ≤ 40000) : gadgetCount A = gcF A := by
  classical
  rw [gcF_eq_list, ← List.sum_toFinset _ topsBox_nodup]
  apply le_antisymm
  · have hsub : (Finset.Icc 1 A).filter (fun x => (tileOf (sv x)).t4 = sv x) ⊆
        topsBox.toFinset.biUnion (fun v => (Finset.Icc 1 A).filter (fun x => sv x = v)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      have h1 := hx.1.1
      have h2 := hx.1.2
      have ht := hx.2
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨sv x, mem_topsBox ?_ ht, ⟨h1, h2⟩, rfl⟩
      have e := val_sv_mul_rough (show 0 < x by omega)
      have := rough_pos (show 0 < x by omega)
      have : V4.val (sv x) ≤ x := by
        calc V4.val (sv x) ≤ V4.val (sv x) * rough x := Nat.le_mul_of_pos_right _ this
          _ = x := e
      omega
    unfold gadgetCount
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro v _
    exact card_fiber_sv A v
  · apply gadgetCount_ge
    intro v hv
    have := List.all_eq_true.1 topsBox_top v (List.mem_toFinset.1 hv)
    simpa [IsTop] using this

/-! ## Core constants and the identity `hi = 8 gcount + 4 coreT` -/

theorem core_vals :
    ((coreL 0).length + (coreR 0).length = 4 ∧ coreT 0 = 2 ∧ coreJ 0 = 0) ∧
    ((coreL 1).length + (coreR 1).length = 13 ∧ coreT 1 = 4 ∧ coreJ 1 = 10) ∧
    ((coreL 2).length + (coreR 2).length = 6 ∧ coreT 2 = 3 ∧ coreJ 2 = 0) ∧
    ((coreL 3).length + (coreR 3).length = 11 ∧ coreT 3 = 4 ∧ coreJ 3 = 6) := by
  decide +kernel

theorem coreT_le (r : ℕ) : 2 ≤ coreT r ∧ coreT r ≤ 4 := by
  rcases coreT_cases r with h | h | h <;> omega

/-- `hi = N − j = 8 G + 4 t` where `n = c + 4 G`. -/
theorem hi_eq {n r G : ℕ} (hr : r = n % 4) (hc : (coreL r).length + (coreR r).length + 4 * G = n) :
    2 * n - coreJ r = 8 * G + 4 * coreT r := by
  have hr4 : r < 4 := by omega
  obtain ⟨c0, c1, c2, c3⟩ := core_vals
  interval_cases r <;> omega

/-! ## G-R: the room `D̄(hi − ⌈A/6⌉) + A + 100 ≤ hi` for every `A ≥ 16122` -/

/-- The regime-1 ladder length bound `c + 4⌈(NEED − S)/c⌉`, `c = 476`, `S = 12179`
(`research/m3_proof.md`, Lemma 5(c); `476` for `NEED ≤ 12179`). -/
def Dbar (x : ℕ) : ℕ := 476 + 4 * ((x - 12179 + 475) / 476)

theorem Dbar_mono {x y : ℕ} (h : x ≤ y) : Dbar x ≤ Dbar y := by
  unfold Dbar
  have := Nat.div_le_div_right (c := 476) (show x - 12179 + 475 ≤ y - 12179 + 475 by omega)
  omega

/-- The room condition (R) of `research/m3_proof.md` §4.1 with `NEED = hi − ⌈A/6⌉`. -/
def RoomOK (A hi : ℕ) : Prop := Dbar (hi - (A + 5) / 6) + A + 100 ≤ hi

theorem gadgetCount_mono {A B : ℕ} (h : A ≤ B) : gadgetCount A ≤ gadgetCount B := by
  unfold gadgetCount
  apply Finset.card_le_card
  intro x
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rintro ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨h1, le_trans h2 h⟩, h3⟩

/-- One grid interval `[a, b]`: lower count at `a`, upper count at `b` (hi ∈ [8g − 16, 8g − 8]). -/
def ivOK (a b : ℕ) : Bool :=
  decide (a ≤ b) && decide (b ≤ 40000) &&
    decide (Dbar (8 * gcF b - 8 - (a + 5) / 6) + b + 100 + 16 ≤ 8 * gcF a)

def roomChk : List ℕ → Bool
  | [] => true
  | [a] => ivOK a 40000
  | a :: b :: l => ivOK a (b - 1) && roomChk (b :: l)

theorem iv_sound {a b A h : ℕ} (hiv : ivOK a b = true) (haA : a ≤ A) (hAb : A ≤ b)
    (h1 : 8 * gadgetCount A ≤ h + 16) (h2 : h + 8 ≤ 8 * gadgetCount A) : RoomOK A h := by
  simp only [ivOK, Bool.and_eq_true, decide_eq_true_eq] at hiv
  obtain ⟨⟨-, hb⟩, hiv⟩ := hiv
  have ga := gadgetCount_mono haA
  have gb := gadgetCount_mono hAb
  rw [gadgetCount_eq_gcF (by omega)] at ga
  rw [gadgetCount_eq_gcF hb] at gb
  have h6 : (a + 5) / 6 ≤ (A + 5) / 6 := Nat.div_le_div_right (by omega)
  have hD := Dbar_mono (show h - (A + 5) / 6 ≤ 8 * gcF b - 8 - (a + 5) / 6 by omega)
  unfold RoomOK
  omega

theorem roomChk_sound : ∀ (l : List ℕ) (a : ℕ), roomChk (a :: l) = true →
    ∀ A h, a ≤ A → A ≤ 40000 → 8 * gadgetCount A ≤ h + 16 → h + 8 ≤ 8 * gadgetCount A →
      RoomOK A h := by
  intro l
  induction l with
  | nil =>
    intro a hc A h haA hA h1 h2
    exact iv_sound hc haA hA h1 h2
  | cons b l ih =>
    intro a hc A h haA hA h1 h2
    simp only [roomChk, Bool.and_eq_true] at hc
    by_cases hAb : A < b
    · exact iv_sound hc.1 haA (by omega) h1 h2
    · exact ih b hc.2 A h (by omega) hA h1 h2

/-- The 44 interval starts on `[16122, 40000]` (`layoutlow/room_grid.py`). -/
def roomPts : List ℕ := [16122, 16325, 16513, 16713, 16921, 17141, 17405, 17665, 17937, 18213, 18477, 18785, 19109, 19469, 19833, 20201, 20549, 20921, 21333, 21741, 22185, 22621, 23105, 23605, 24129, 24685, 25265, 25845, 26457, 27125, 27781, 28513, 29273, 30069, 30885, 31713, 32609, 33501, 34429, 35389, 36429, 37493, 38589, 39741]

theorem roomPts_ok : roomChk roomPts = true := by decide +kernel

theorem room_grid (r A : ℕ) (h1 : 16122 ≤ A) (h2 : A ≤ 40000) :
    RoomOK A (8 * gcount r A + 4 * coreT r) := by
  have e := gcount_add_coreT r A (by omega)
  have ht := coreT_le r
  exact roomChk_sound _ _ roomPts_ok A _ h1 h2 (by omega) (by omega)

theorem room_lin (r A : ℕ) (hA : 40000 ≤ A) : RoomOK A (8 * gcount r A + 4 * coreT r) := by
  have hlin : 104 * A ≤ 800 * gcount r A + 81200 := by
    have h := gcount_linear r A
    have : ((104 * A : ℕ) : ℚ) ≤ ((800 * gcount r A + 81200 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have ht := coreT_le r
  unfold RoomOK Dbar
  omega

/-- **G-R.** The room holds for every `A ≥ 16122` (grid up to 40000, `gcount_linear` above). -/
theorem room_all (r A : ℕ) (hA : 16122 ≤ A) : RoomOK A (8 * gcount r A + 4 * coreT r) := by
  rcases le_total A 40000 with h | h
  · exact room_grid r A hA h
  · exact room_lin r A h

/-! ## F7: `n ≥ 8462 ⇒ A ≥ 16122` (one exact count at 16121) -/

theorem gcF_16121 : gcF 16121 = 2116 := by decide +kernel

theorem A_ge_of_count {n r A : ℕ} (hr : r = n % 4) (hn : 8462 ≤ n)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) : 16122 ≤ A := by
  by_contra h
  have hm := gcount_mono r (show A ≤ 16121 by omega)
  have e := gcount_add_coreT r 16121 (by norm_num)
  rw [gadgetCount_eq_gcF (by norm_num), gcF_16121] at e
  have hr4 : r < 4 := by omega
  obtain ⟨c0, c1, c2, c3⟩ := core_vals
  interval_cases r <;> omega

/-! ## F5: `hi ≤ 1.07346 A + 342` from L3 with the 50 vectors `S_L3` of `research/m3_proof.md` -/

theorem roughCount_div_le (A m : ℕ) (hm : 0 < m) :
    (roughCount (A / m) : ℚ) ≤ 8 * (A : ℚ) / (35 * m) + 53 / 35 := by
  have h1 := (roughCount_bound (A / m)).2.1
  have h1' : 35 * (roughCount (A / m) : ℚ) ≤ 8 * ((A / m : ℕ) : ℚ) + 53 := by exact_mod_cast h1
  have h2 : ((A / m : ℕ) : ℚ) ≤ (A : ℚ) / m := Nat.cast_div_le
  have : 8 * (A : ℚ) / (35 * m) = 8 / 35 * ((A : ℚ) / m) := by field_simp
  rw [this]; linarith

theorem cast_tsub_ge (a b : ℕ) : (a : ℚ) - b ≤ ((a - b : ℕ) : ℚ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp only [Nat.cast_zero, sub_nonpos]; exact_mod_cast h

theorem sum_lin_L3 (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) (A : ℕ) :
    8 * (A : ℚ) / 35 * (L.map (fun p => (1 : ℚ) / p.1 - 1 / p.2)).sum - 114 / 35 * L.length ≤
      (((L.map (fun p => roughCount (A / p.1) - roughCount (A / p.2))).sum : ℕ) : ℚ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    have a1 := roughCount_div_ge A p.1 hp.1
    have a2 := roughCount_div_le A p.2 hp.2
    have a3 := cast_tsub_ge (roughCount (A / p.1)) (roughCount (A / p.2))
    have e1 : 8 * (A : ℚ) / (35 * p.1) = 8 * (A : ℚ) / 35 * (1 / p.1) := by
      have : (0 : ℚ) < p.1 := by exact_mod_cast hp.1
      field_simp
    have e2 : 8 * (A : ℚ) / (35 * p.2) = 8 * (A : ℚ) / 35 * (1 / p.2) := by
      have : (0 : ℚ) < p.2 := by exact_mod_cast hp.2
      field_simp
    rw [e1] at a1; rw [e2] at a2
    nlinarith

/-- `S_L3`: smooth `s ≤ 400` with `1/s − 1/m_s > 1425/1600000` (`threshold_final.py`). -/
def sL3 : List V4 := [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (2, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
  (3, 0, 0, 0), (0, 2, 0, 0), (2, 1, 0, 0), (1, 0, 0, 1), (0, 1, 1, 0), (4, 0, 0, 0), (0, 1, 0, 1),
  (3, 1, 0, 0), (0, 0, 2, 0), (0, 3, 0, 0), (2, 0, 0, 1), (1, 1, 1, 0), (0, 0, 1, 1), (2, 2, 0, 0),
  (3, 0, 1, 0), (0, 2, 1, 0), (4, 1, 0, 0), (0, 0, 0, 2), (1, 0, 2, 0), (1, 3, 0, 0), (3, 0, 0, 1),
  (0, 2, 0, 1), (6, 0, 0, 0), (0, 1, 2, 0), (4, 0, 1, 0), (0, 4, 0, 0), (2, 1, 0, 1), (1, 0, 0, 2),
  (2, 0, 2, 0), (0, 1, 1, 1), (4, 0, 0, 1), (3, 1, 1, 0), (0, 0, 3, 0), (1, 2, 0, 1), (7, 0, 0, 0),
  (0, 3, 1, 0), (2, 0, 1, 1), (0, 1, 0, 2), (5, 0, 1, 0), (1, 4, 0, 0), (3, 0, 2, 0), (0, 5, 0, 0),
  (0, 0, 1, 2), (1, 0, 3, 0)]

/-- `(s, m_s)` for `s ∈ S_L3`. -/
def sL3vals : List (ℕ × ℕ) := [(1, 6), (2, 6), (3, 6), (4, 10), (5, 10), (7, 18), (8, 10), (9, 18),
  (12, 20), (14, 18), (15, 20), (16, 20), (21, 32), (24, 32), (25, 42), (27, 60), (28, 32), (30, 42),
  (35, 42), (36, 60), (40, 70), (45, 60), (48, 72), (49, 108), (50, 70), (54, 72), (56, 70),
  (63, 108), (64, 72), (75, 96), (80, 96), (81, 175), (84, 108), (98, 144), (100, 150), (105, 175),
  (112, 144), (120, 150), (125, 150), (126, 144), (128, 210), (135, 175), (140, 210), (147, 216),
  (160, 189), (162, 216), (200, 252), (243, 392), (245, 350), (250, 350)]

theorem sL3_facts : sL3.map (fun s => (V4.val s, V4.val (tileOf s).t4)) = sL3vals ∧ sL3.Nodup ∧
    (∀ p ∈ sL3vals, 0 < p.1 ∧ 0 < p.2) := by
  decide +kernel

theorem sL3_sum : (sL3vals.map (fun p => (1 : ℚ) / p.1 - 1 / p.2)).sum = 386133229 / 190512000 := by
  norm_num [sL3vals]

/-- **F5.** `hi = 8 gcount + 4 coreT ≤ 1.07346 A + 342` for every `A`. -/
theorem hi_upper (r A : ℕ) : 100000 * (8 * gcount r A + 4 * coreT r) ≤ 107346 * A + 34200000 := by
  obtain ⟨hv, hnd, hpos⟩ := sL3_facts
  have h := gcount_upper r A sL3 hnd
  have e : (sL3.map (fun s => roughCount (A / V4.val s) - roughCount (A / V4.val (tileOf s).t4))) =
      sL3vals.map (fun p => roughCount (A / p.1) - roughCount (A / p.2)) := by
    rw [← hv, List.map_map]; rfl
  rw [e] at h
  have hlin := sum_lin_L3 sL3vals hpos A
  rw [sL3_sum] at hlin
  have hlen : sL3vals.length = 50 := rfl
  rw [hlen] at hlin
  have ht := coreT_le r
  have h' : (4 * gcount r A : ℚ) + ((sL3vals.map
      (fun p => roughCount (A / p.1) - roughCount (A / p.2))).sum : ℕ) ≤ A := by exact_mod_cast h
  have ht' : (coreT r : ℚ) ≤ 4 := by exact_mod_cast ht.2
  have : (100000 * (8 * gcount r A + 4 * coreT r) : ℚ) ≤ 107346 * A + 34200000 := by
    have hA : (0 : ℚ) ≤ A := by positivity
    linarith
  exact_mod_cast this


/-! ## The assembled layout for `n ≥ 8462` -/

open Classical in
/-- **Lemma B for M3, from `n ≥ 8462`.** The conclusion of `layout` (without `103 A ≤ 100 (N − j)`)
together with the layout facts M3 needs, for the same `A`:
`A ≥ 16122` (F7), the exact identity `hi + 4 t = 8 gadgetCount A` (hi = N − j, t = coreT r),
the room `D̄(hi − ⌈A/6⌉) + A + 100 ≤ hi` (F4, G-R), and `hi ≤ 1.07346 A + 342` (F5). -/
theorem layout_low (n : ℕ) (hn : 8462 ≤ n) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ),
      (16122 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
        RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000) ∧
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
  -- the facts for any `A` whose count matches `n`
  have key : ∀ r A, r = n % 4 → (coreL r).length + (coreR r).length + 4 * gcount r A = n →
      16122 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
        RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000 := by
    intro r A hr hc
    have hA := A_ge_of_count hr hn hc
    have hh := hi_eq hr hc
    have e := gcount_add_coreT r A (by omega)
    refine ⟨hA, by omega, ?_, ?_⟩
    · rw [hh]; exact room_all r A hA
    · rw [hh]; exact hi_upper r A
  set r := n % 4 with hr
  set c := (coreL r).length + (coreR r).length with hcdef
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, hc13⟩ := core_length hr4
  have hcm := (core_length hr4).2.1
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  have hgc : gcount r (selA r G) = G := gcount_selA r G
  obtain ⟨hA0, -, hroom0, -⟩ := key r (selA r G) rfl (by rw [hgc]; exact hnG)
  have hD : 476 ≤ Dbar (2 * n - coreJ r - (selA r G + 5) / 6) := by unfold Dbar; omega
  unfold RoomOK at hroom0
  have e1 : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) =
      selA r G := rfl
  have e2 : coreJ (n % 4) = coreJ r := rfl
  obtain ⟨r', A, gads, Del, Add, h⟩ := layout_m3 n (by rw [e1]; omega) (by rw [e1, e2]; omega)
  refine ⟨r', A, gads, Del, Add, ?_, h⟩
  have h' := h
  dsimp only at h'
  obtain ⟨hr', -, -, -, hlen, -, -, -, -, -, -, -, -, -, hg, -⟩ := h'
  exact key r' A hr' (by rw [← hg]; exact hlen)

end PowerProducts
