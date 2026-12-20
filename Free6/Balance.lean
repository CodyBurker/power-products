import Free6.Layout
import Slide.Balance

/-!
# The balance hypotheses of `solution_of_inventory_unsorted` for the free-sixes inventory (agent LF)

Adapted from LN's `Slide/Balance.lean`; the shape lemmas (`mem_pairUp`, `mem_aTriples`, …), `Good`
and the facts about the C-run (`Params.κ`, `Params.cRun_D`, `Params.kappa_eq`) are reused from
there. For an arbitrary `P : Params`:

* `freeSix_ssum`, `freeSix_D` (`D = 2 − w`), `freeSix_exps`, `good_freeSix`; `sixes_exps`: the
  exponents of `zipWith freeSix ws xs` are the pairs `{w, w + 4}` and the AP blocks at `xs`.
* `T3_spec`, `T5_spec`, `T6_spec`, `Qrest_spec`, `Qa_spec`: lengths 3/5/6/4 and zero sums;
  `hsplit6`, `hQ6`, `hpar6` (parity switch), `hM6` (`|D| ≤ 6n`), `hsmall6`; `balance6`.
* `closure6`: **the closure part of `hnum`**: the `F` pairs of the fives, the `H` pairs and `H` AP
  blocks of the sixes, the non-window quads and the bank's AP quads use exactly the free O-runs,
  the free V-runs and the hole pair (LN's `closure_explicit` with `f = F + H`, then two splits).
* `solution_of_free6`: `solution_of_inventory_unsorted` with every balance and size hypothesis
  discharged; what remains is the board, the counts, `hnum` and three numbers.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

/-! ## The free six -/

theorem freeSix_ssum (w x : ℕ) : ssum (freeSix w x) = 0 := by
  simp [freeSix, ssum, sgn]; ring

theorem freeSix_length (w x : ℕ) : (freeSix w x).length = 6 := rfl

/-- `D = 2 − w`, independent of the AP block -/
theorem freeSix_D (w x : ℕ) : wsum 0 (freeSix w x) = 2 - (w : ℤ) := by
  simp [freeSix, wsum, sgn]; ring

/-- the exponents of a free six: the pair `{w, w + 4}` and the AP block at `x` -/
theorem freeSix_exps (w x : ℕ) : ((freeSix w x).map Prod.fst).Perm ([w, w + 4] ++ ap4 x) := by
  rw [List.perm_iff_count]; intro a
  simp only [freeSix, ap4, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.count_cons, List.count_nil]
  omega

theorem good_freeSix (N w x : ℕ) : Good N (freeSix w x) := by
  intro h
  have h1 := h (w + 4) (by simp [freeSix])
  rw [freeSix_D, abs_le]; constructor <;> omega

theorem mem_zipWith_freeSix : ∀ {ws xs : List ℕ} {b : Block}, b ∈ List.zipWith freeSix ws xs →
    ∃ w x, b = freeSix w x
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | w :: ws, x :: xs, b, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨w, x, rfl⟩
    · exact mem_zipWith_freeSix h

/-- the exponents of the sixes: `H` pairs of difference 4 and `H` AP blocks -/
theorem sixes_exps : ∀ (ws xs : List ℕ), ws.length = xs.length →
    (bexps (List.zipWith freeSix ws xs)).Perm (pairsFlat 4 ws ++ xs.flatMap ap4)
  | [], [], _ => by simp [bexps, pairsFlat]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    have ih := sixes_exps ws xs (by simpa using h)
    have h1 := freeSix_exps w x
    simp only [List.zipWith_cons_cons, bexps_cons, pairsFlat, List.flatMap_cons] at ih ⊢
    rw [List.perm_iff_count] at ih h1 ⊢
    intro a
    have := ih a; have := h1 a
    simp only [List.count_append] at *
    omega

variable (P : Params)

theorem windowBlock_eq :
    windowBlock P = if q P % 2 = 0 then winLA0 (P.x0 - 1) else winLA1 (P.x0 - 3) := rfl

/-! ## Lengths and zero sums (the `l3 l5 l6 l4` and `hF` hypotheses) -/

theorem switch_spec : (switch P).length = 3 ∧ ssum (switch P) = 0 := by
  unfold switch; split_ifs
  · exact ⟨rfl, tripleBlock_ssum _ _⟩
  · exact ⟨rfl, tripleBlock'_ssum _ _⟩

theorem T3rest_spec : ∀ b ∈ P.T3rest, b.length = 3 ∧ ssum b = 0 := by
  intro b hb
  simp only [Params.T3rest, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact aTriples_spec _ _ _ b hb
  · exact cTriples_spec _ _ _ b hb
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact ⟨rfl, tripleBlock_ssum _ _⟩
    · simp at hb

theorem T3_spec : ∀ b ∈ T3 P, b.length = 3 ∧ ssum b = 0 := by
  intro b hb
  simp only [T3, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact switch_spec P
  · exact T3rest_spec P b hb

theorem T5_spec : ∀ b ∈ T5 P, b.length = 5 ∧ ssum b = 0 := fun b hb => aFives_spec _ _ _ b hb

theorem T6_spec : ∀ b ∈ T6 P, b.length = 6 ∧ ssum b = 0 := by
  intro b hb
  obtain ⟨w, x, rfl⟩ := mem_zipWith_freeSix hb
  exact ⟨rfl, freeSix_ssum w x⟩

theorem windowBlock_spec : (windowBlock P).length = 4 ∧ ssum (windowBlock P) = 0 := by
  rw [windowBlock_eq]; split_ifs
  · exact ⟨rfl, winLA0_ssum _⟩
  · exact ⟨rfl, winLA1_ssum _⟩

theorem Qrest_spec : ∀ b ∈ Qrest P, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  simp only [Qrest, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact windowBlock_spec P
    · simp at hb
  · exact pairUp_lenssum 4 _ b hb
  · exact pairUp_lenssum 2 _ b hb

theorem Qa_spec : ∀ b ∈ Qa P, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  simp only [Qa, List.mem_map] at hb
  obtain ⟨x, -, rfl⟩ := hb
  exact ⟨rfl, pairBlock_ssum _ _ _⟩

theorem Q_spec : ∀ b ∈ Q P, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact Qrest_spec P b hb
  · exact Qa_spec P b hb

theorem Fl_ssum : ∀ b ∈ Fl P, ssum b = 0 := by
  intro b hb
  simp only [Fl, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact (T3_spec P b hb).2
  · exact (T5_spec P b hb).2
  · exact (T6_spec P b hb).2
  · exact (Qrest_spec P b hb).2

/-! ## `hsplit`, `hQ` -/

theorem hsplit6 : (Fl P ++ Qa P).Perm (T3 P ++ T5 P ++ T6 P ++ Q P) := by
  simp [Fl, Q, List.append_assoc]

theorem hQ6 : List.Forall₂ IsAPQuad (bank P) (Qa P) := by
  unfold Qa
  induction bank P with
  | nil => exact List.Forall₂.nil
  | cons x l ih => exact List.Forall₂.cons (apBlock_isAPQuad x) ih

/-! ## `hpar`: the parity switch -/

theorem Fl_sum : ((Fl P).map (wsum 0)).sum = wsum 0 (switch P) + ((core P).map (wsum 0)).sum := by
  simp [Fl, T3, core, List.sum_append]

theorem hpar6 (hσ : P.σ % 2 = 1) : Even ((Fl P).map (wsum 0)).sum := by
  rw [Fl_sum, Int.even_iff]
  have hs : P.sF % 2 = 1 := by unfold Params.sF; omega
  unfold switch
  split_ifs with h
  · omega
  · rw [tripleBlock'_D]
    rw [tripleBlock_D] at h
    omega

/-! ## `hM` -/

theorem Fl_good : ∀ b ∈ Fl P, Good (2 * P.n) b := by
  intro b hb
  simp only [Fl, T3, Params.T3rest, T5, Params.fives, T6, sixes, Qrest, List.mem_append,
    List.mem_cons] at hb
  rcases hb with (((rfl | (hb | hb) | hb) | hb) | hb) | (hb | hb) | hb
  · unfold switch; split_ifs
    · exact good_triple _ _ _
    · exact good_triple' _ _ _
  · obtain ⟨s, v, rfl⟩ := mem_aTriples hb; exact good_triple _ _ _
  · obtain ⟨j, rfl⟩ := mem_cTriples hb; exact good_triple _ _ _
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact good_triple _ _ _
    · simp at hb
  · obtain ⟨s, v, x, rfl⟩ := mem_aFives hb; exact good_five _ _ _ _
  · obtain ⟨w, x, rfl⟩ := mem_zipWith_freeSix hb; exact good_freeSix _ _ _
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb
      rw [windowBlock_eq]; split_ifs
      · exact good_win0 _ _
      · exact good_win1 _ _
    · simp at hb
  · obtain ⟨x, y, rfl⟩ := mem_pairUp 4 _ _ hb; exact good_pair _ _ _ _
  · obtain ⟨x, y, rfl⟩ := mem_pairUp 2 _ _ hb; exact good_pair _ _ _ _

/-- `hM` with `M = 6n = 3N`, given that every element of every mirrored block is `≤ 2n` -/
theorem hM6 (hle : ∀ b ∈ Fl P, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n) :
    ∀ b ∈ Fl P, |wsum 0 b| ≤ P.M := by
  intro b hb
  have := Fl_good P b hb (hle b hb)
  unfold Params.M; push_cast at this; linarith

/-! ## `hsmall` -/

theorem cRun_sublist : P.cRun.Sublist (Fl P) := by
  unfold Fl T3 Params.T3rest
  refine List.Sublist.trans ?_ (List.sublist_append_left _ (Qrest P))
  refine List.Sublist.trans ?_ (List.sublist_append_left _ (T6 P))
  refine List.Sublist.trans ?_ (List.sublist_append_left _ (T5 P))
  refine List.Sublist.trans ?_ (List.sublist_cons_self _ _)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.sublist_append_right _ _

/-- `hsmall` with `K = |bank|`: from `|κ| ≤ 10K` and `M ≤ 10K + c·|κ|` -/
theorem hsmall6 (hκ : |P.κ| ≤ 10 * ((bank P).length : ℤ))
    (hcκ : P.M ≤ 10 * ((bank P).length : ℤ) + P.c * |P.κ|) :
    P.M ≤ 10 * ((bank P).length : ℤ) +
      (((Fl P).map fun b => |wsum 0 b|).filter (· ≤ 10 * ((bank P).length : ℤ))).sum := by
  have hsub : ((P.cRun.map fun b => |wsum 0 b|).filter (· ≤ 10 * ((bank P).length : ℤ))).Sublist
      (((Fl P).map fun b => |wsum 0 b|).filter (· ≤ 10 * ((bank P).length : ℤ))) :=
    ((cRun_sublist P).map _).filter _
  have hle := hsub.sum_le_sum (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter ha); exact abs_nonneg _)
  have heq : (P.cRun.map fun b => |wsum 0 b|).filter (· ≤ 10 * ((bank P).length : ℤ)) =
      List.replicate P.c |P.κ| := by
    rw [List.filter_eq_self.2, List.eq_replicate_iff]
    · refine ⟨by simp [Params.length_cRun], fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [P.cRun_D b hb]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [P.cRun_D b hb]; simpa using hκ
  rw [heq, List.sum_replicate, nsmul_eq_mul] at hle
  linarith

/-! ## The closure part of `hnum` -/

/-- the `F + H` pairs of difference 4 are the fives' and the sixes' -/
theorem d4_split : d4 P = fivePairs P ++ sixPairs P := (List.take_append_drop _ _).symm

/-- the AP blocks that are not re-cut are the sixes' and the bank's -/
theorem blocks_split : (apA P).drop (recuts P) = sixBlocks P ++ bank P := by
  unfold sixBlocks bank
  rw [← List.drop_drop, List.take_append_drop]

/-- **The closure of the free runs.** The `F` pairs given to the fives, the `H` pairs and the `H`
AP blocks given to the sixes, the non-window closing quads and the bank's AP quads use exactly the
free O-runs `Os`, the free V-runs `Vs` and the hole pair. Hypotheses: the number of O-dominoes is
even (after the window), `|pairs4| + F + H` even. -/
theorem closure6 (hO : Even ((Os P).map Prod.snd).sum)
    (hpar : Even ((pairs4 P).length + (P.F + P.H))) :
    (pairsFlat 4 (fivePairs P) ++ (pairsFlat 4 (sixPairs P) ++ (sixBlocks P).flatMap ap4) ++
      (pairUp 4 ((pairs4 P).drop (P.F + P.H)) ++ pairUp 2 (left2 P)).flatMap (List.map Prod.fst) ++
      (Qa P).flatMap (List.map Prod.fst)).Perm
    ((Os P).flatMap (fun r => orun r.1 r.2) ++ (Vs P).flatMap (fun r => vrun r.1 r.2) ++
      pairsFlat 4 P.holePairs) := by
  have hL2 : Even (left2 P).length := by
    rw [Nat.even_iff, left2, even_leftover]; exact Nat.even_iff.1 hO
  have h := closure_explicit (apA P) (left2 P) (pairs4 P) (P.F + P.H) hL2 hpar
  have eQ : (Qa P).flatMap (List.map Prod.fst) = (bank P).flatMap ap4 := (apBlocks_spec (bank P)).2.2
  have e1 : pairsFlat 4 (d4 P) = pairsFlat 4 (fivePairs P) ++ pairsFlat 4 (sixPairs P) := by
    rw [d4_split, pairsFlat_append]
  have e2 : ((apA P).drop (recuts P)).flatMap ap4 =
      (sixBlocks P).flatMap ap4 ++ (bank P).flatMap ap4 := by
    rw [blocks_split, List.flatMap_append]
  have h' : (pairsFlat 4 (d4 P) ++
      (pairUp 4 ((pairs4 P).drop (P.F + P.H)) ++ pairUp 2 (left2 P)).flatMap (List.map Prod.fst) ++
      ((apA P).drop (recuts P)).flatMap ap4).Perm
      ((apA P).flatMap ap4 ++ pairsFlat 2 (left2 P) ++ pairsFlat 4 (pairs4 P)) := h
  rw [e1, e2] at h'
  rw [eQ]
  refine List.Perm.trans ?_ (h'.trans (closure_runs_rhs (Os P) (Vs P) P.holePairs))
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append]
  omega

/-- the fives' exponents: the A-pairs part and the pairs `{x, x+4}` of `fivePairs` -/
theorem T5_exps : (bexps (T5 P)).Perm
    (run P.σ 2 (fivePairs P).length ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 (fivePairs P).length ++
      run (P.σ + (2 * P.σ + 4 * (P.a - P.F)) + 2 * ((fivePairs P).length - 1) + 4) 2
        (fivePairs P).length ++ pairsFlat 4 (fivePairs P)) := by
  refine (aFives_exps _ _ _).trans (List.Perm.append_left _ ?_)
  unfold pairsFlat
  exact List.Perm.flatMap_left _ (fun x _ => List.Perm.swap _ _ [])

/-- the sixes' exponents: the pairs `{w, w+4}` of `sixPairs` and the AP blocks of `sixBlocks` -/
theorem T6_exps (h : (sixPairs P).length = (sixBlocks P).length) :
    (bexps (T6 P)).Perm (pairsFlat 4 (sixPairs P) ++ (sixBlocks P).flatMap ap4) :=
  sixes_exps _ _ h

/-! ## Everything together -/

/-- **The balance hypotheses** of `solution_of_inventory_unsorted` for `F := Fl`, `Qa := Qa`,
`xs := bank`, `M := 6n`. -/
theorem balance6 (hσ : P.σ % 2 = 1) (hK : 2 ≤ (bank P).length)
    (hκ : |P.κ| ≤ 10 * ((bank P).length : ℤ))
    (hcκ : P.M ≤ 10 * ((bank P).length : ℤ) + P.c * |P.κ|)
    (hle : ∀ b ∈ Fl P, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n) :
    (Fl P ++ Qa P).Perm (T3 P ++ T5 P ++ T6 P ++ Q P) ∧
    (∀ b ∈ Fl P, ssum b = 0) ∧ List.Forall₂ IsAPQuad (bank P) (Qa P) ∧ 2 ≤ (bank P).length ∧
    (∀ b ∈ Fl P, |wsum 0 b| ≤ P.M) ∧
    P.M ≤ 10 * ((bank P).length : ℤ) +
      (((Fl P).map fun b => |wsum 0 b|).filter (· ≤ 10 * ((bank P).length : ℤ))).sum ∧
    Even ((Fl P).map (wsum 0)).sum :=
  ⟨hsplit6 P, Fl_ssum P, hQ6 P, hK, hM6 P hle, hsmall6 P hκ hcκ, hpar6 P hσ⟩

/-- `hle` follows from `hnum` and `huse` -/
theorem hle_of_hnum {start use : ℕ → ℕ}
    (huse : ∀ k ∈ oddCols (2 * P.n), start k + use k ≤ height (2 * P.n) k)
    (hnum : (P.pieces.flatMap Piece.cells ++
        (T3 P ++ T5 P ++ T6 P ++ Q P).flatMap (List.map Prod.fst) ++
        P.pieces.flatMap Piece.exps).Perm (uncoveredU (2 * P.n) start use ++ frameExps (2 * P.n))) :
    ∀ b ∈ Fl P, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n := by
  intro b hb x hx
  refine le_of_hnum huse hnum (B := (T3 P ++ T5 P ++ T6 P ++ Q P).flatMap
    (List.map Prod.fst)) ?_
  rw [List.mem_flatMap]
  exact ⟨b, (hsplit6 P).subset (List.mem_append_left _ hb), hx⟩

/-- `solution_of_inventory_unsorted` with every balance and size hypothesis discharged for the
free-sixes inventory of `P`: what remains is the board (`huse`, `c3 c5 c6`, `hcount`, `hnum`), the
pieces (`hvalid`, `hexc`) and the numbers (`σ` odd, `K ≥ 2`, `|κ| ≤ 10K`, `6n ≤ 10K + c|κ|`). -/
theorem solution_of_free6 (start use : ℕ → ℕ)
    (huse : ∀ k ∈ oddCols (2 * P.n), 3 ≤ use k ∧ start k + use k ≤ height (2 * P.n) k)
    (c3 : (T3 P).length = classCount use (oddCols (2 * P.n)) 3)
    (c5 : (T5 P).length = classCount use (oddCols (2 * P.n)) 1)
    (c6 : (T6 P).length = classCount use (oddCols (2 * P.n)) 2)
    (hcount : (frameBases (2 * P.n)).length + (P.pieces.flatMap Piece.cells).length +
        (P.pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * P.n) start use).length + (frameExps (2 * P.n)).length)
    (hnum : (P.pieces.flatMap Piece.cells ++
        (T3 P ++ T5 P ++ T6 P ++ Q P).flatMap (List.map Prod.fst) ++
        P.pieces.flatMap Piece.exps).Perm (uncoveredU (2 * P.n) start use ++ frameExps (2 * P.n)))
    (hvalid : ∀ p ∈ P.pieces, p.Valid) (hexc : (P.pieces.map Piece.excess).sum = 0)
    (hσ : P.σ % 2 = 1) (hK : 2 ≤ (bank P).length)
    (hκ : |P.κ| ≤ 10 * ((bank P).length : ℤ))
    (hcκ : P.M ≤ 10 * ((bank P).length : ℤ) + P.c * |P.κ|) :
    Nonempty (Solution P.n) := by
  obtain ⟨hs, hF, hQ, hK', hM, hsm, hpar⟩ :=
    balance6 P hσ hK hκ hcκ (hle_of_hnum P (fun k hk => (huse k hk).2) hnum)
  exact solution_of_inventory_unsorted P.n start use (T3 P) (T5 P) (T6 P) (Q P) P.pieces huse
    (fun b hb => (T3_spec P b hb).1) (fun b hb => (T5_spec P b hb).1)
    (fun b hb => (T6_spec P b hb).1) (fun b hb => (Q_spec P b hb).1) c3 c5 c6 hcount hnum
    hvalid hexc (Fl P) (Qa P) (bank P) hs hF hQ hK' P.M hM hsm hpar

end PowerProducts.Free6
