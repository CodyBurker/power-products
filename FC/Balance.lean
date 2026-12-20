import FC.Layout
import FC.Greedy
import Slide.Balance

/-!
# FC — the balance and size hypotheses for the layout (agent LF)

For an arbitrary `P : FC.Params` (generator-specific: fold, slide, fives, free sixes), adapted from
`Free6/Balance.lean`; the shape lemmas (`Slide.mem_aTriples`, `Slide.mem_pairUp`, …) and
`Slide.Good` (`|D| ≤ 3N` for a block with elements `≤ N`) are reused from LN's
`Slide/Balance.lean` (they are generic).

* `freeSix_ssum`, `freeSix_D`, `freeSix_exps`, `good_freeSix`, `sixes_exps`;
* `T3_spec … Q_spec` (lengths 3/5/6/4, zero sums), `hsplit`, `hQ`;
* `hpar`: `Σ D + torque cr` is even (the switch; needs only `σ` odd);
* `hM` (`|D| ≤ 6n`), `hsmall`, `hE` (from `torque cr ≤ 10K + c·|κ|`);
* `closure` : the fives' pairs, the sixes' pairs and blocks, the closing quads, the bank and the
  crumbs of the closure are exactly the members of the free runs (`closure_shed_runs`; **no
  parity hypothesis**);
* `T5_exps`, `T6_exps`;
* `solution_of_fc`: the frame theorem with every size and balance hypothesis discharged; what
  remains is `Room`, the counts, `hexps` and four numeric facts.
-/

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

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

theorem good_freeSix (N w x : ℕ) : Slide.Good N (freeSix w x) := by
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

namespace Params

variable (P : Params)

/-! ## Lengths and zero sums -/

theorem switch_spec : P.switch.length = 3 ∧ ssum P.switch = 0 := by
  unfold switch; split_ifs
  · exact ⟨rfl, tripleBlock_ssum _ _⟩
  · exact ⟨rfl, tripleBlock'_ssum _ _⟩

theorem T3rest_spec : ∀ b ∈ P.T3rest, b.length = 3 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact aTriples_spec _ _ _ b hb
  · exact cTriples_spec _ _ _ b hb

theorem T3_spec : ∀ b ∈ P.T3, b.length = 3 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hb
  · exact P.switch_spec
  · exact P.T3rest_spec b hb

theorem T5_spec : ∀ b ∈ P.T5, b.length = 5 ∧ ssum b = 0 := fun b hb => aFives_spec _ _ _ b hb

theorem T6_spec : ∀ b ∈ P.T6, b.length = 6 ∧ ssum b = 0 := by
  intro b hb
  obtain ⟨w, x, rfl⟩ := mem_zipWith_freeSix hb
  exact ⟨rfl, freeSix_ssum w x⟩

theorem Qrest_spec : ∀ b ∈ P.Qrest, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact pairUp_zero 4 _ b hb
  · exact pairUp_zero 2 _ b hb

theorem Qa_spec : ∀ b ∈ P.Qa, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
  exact ⟨rfl, pairBlock_ssum _ _ _⟩

theorem Q_spec : ∀ b ∈ P.Q, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact P.Qrest_spec b hb
  · exact P.Qa_spec b hb

theorem Fl_ssum : ∀ b ∈ P.Fl, ssum b = 0 := by
  intro b hb
  simp only [Fl, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact (P.T3_spec b hb).2
  · exact (P.T5_spec b hb).2
  · exact (P.T6_spec b hb).2
  · exact (P.Qrest_spec b hb).2

/-! ## `hsplit`, `hQ` -/

theorem hsplit : (P.Fl ++ P.Qa).Perm (P.T3 ++ P.T5 ++ P.T6 ++ P.Q) := by
  simp [Fl, Q, List.append_assoc]

theorem hQ : List.Forall₂ IsAPQuad P.bank P.Qa := by
  unfold Qa
  induction P.bank with
  | nil => exact List.Forall₂.nil
  | cons x l ih => exact List.Forall₂.cons (apBlock_isAPQuad x) ih

/-! ## `hpar`: the switch absorbs the parity of the crumbs' torque -/

theorem Fl_sum : (P.Fl.map (wsum 0)).sum = wsum 0 P.switch + (P.core.map (wsum 0)).sum := by
  simp [Fl, T3, core, List.sum_append]

theorem hpar (hσ : P.σ % 2 = 1) : Even ((P.Fl.map (wsum 0)).sum + (torque P.cr : ℤ)) := by
  rw [Fl_sum, Int.even_iff]
  have hs : P.sF % 2 = 1 := by unfold sF; omega
  unfold switch
  split_ifs with h
  · omega
  · rw [tripleBlock'_D]
    rw [tripleBlock_D] at h
    omega

/-! ## `hM` -/

theorem Fl_good : ∀ b ∈ P.Fl, Slide.Good (2 * P.n) b := by
  intro b hb
  simp only [Fl, T3, T3rest, T5, fives, T6, Qrest, List.mem_append, List.mem_cons] at hb
  rcases hb with (((rfl | hb | hb) | hb) | hb) | hb | hb
  · unfold switch; split_ifs
    · exact Slide.good_triple _ _ _
    · exact Slide.good_triple' _ _ _
  · obtain ⟨s, v, rfl⟩ := Slide.mem_aTriples hb; exact Slide.good_triple _ _ _
  · obtain ⟨j, rfl⟩ := Slide.mem_cTriples hb; exact Slide.good_triple _ _ _
  · obtain ⟨s, v, x, rfl⟩ := Slide.mem_aFives hb; exact Slide.good_five _ _ _ _
  · obtain ⟨w, x, rfl⟩ := mem_zipWith_freeSix hb; exact good_freeSix _ _ _
  · obtain ⟨x, y, rfl⟩ := Slide.mem_pairUp 4 _ _ hb; exact Slide.good_pair _ _ _ _
  · obtain ⟨x, y, rfl⟩ := Slide.mem_pairUp 2 _ _ hb; exact Slide.good_pair _ _ _ _

/-- `hM` with `M = 6n = 3N`, given that every element of every mirrored block is `≤ 2n` -/
theorem hM (hle : ∀ b ∈ P.Fl, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n) :
    ∀ b ∈ P.Fl, |wsum 0 b| ≤ P.M := by
  intro b hb
  have := P.Fl_good b hb (hle b hb)
  unfold M; push_cast at this; linarith

/-! ## `hsmall` and `hE`: the slide triples -/

theorem cRun_D : ∀ b ∈ P.cRun, wsum 0 b = P.κ := by
  intro b hb
  obtain ⟨j, rfl⟩ := Slide.mem_cTriples hb
  rw [tripleBlock_D, κ]; push_cast; ring

theorem cRun_sublist : P.cRun.Sublist P.Fl := by
  unfold Fl T3 T3rest
  refine List.Sublist.trans ?_ (List.sublist_append_left _ P.Qrest)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ P.T6)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ P.T5)
  refine List.Sublist.trans ?_ (List.sublist_cons_self _ _)
  exact List.sublist_append_right _ _

theorem length_cRun : P.cRun.length = P.c := by simp [cRun, cTriples]

theorem cRun_abs : (P.cRun.map fun b => |wsum 0 b|) = List.replicate P.c |P.κ| := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_cRun], fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  rw [P.cRun_D b hb]

/-- `hsmall` with `K = |bank|`: from `|κ| ≤ 10K` and `M ≤ 10K + c·|κ|` -/
theorem hsmall (hκ : |P.κ| ≤ 10 * (P.bank.length : ℤ))
    (hcκ : P.M ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|) :
    P.M ≤ 10 * (P.bank.length : ℤ) +
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).sum := by
  have hsub : ((P.cRun.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).Sublist
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))) :=
    (P.cRun_sublist.map _).filter _
  have hle := hsub.sum_le_sum (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter ha); exact abs_nonneg _)
  have heq : (P.cRun.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ)) =
      List.replicate P.c |P.κ| := by
    rw [List.filter_eq_self.2, P.cRun_abs]
    intro a ha
    rw [P.cRun_abs] at ha
    rw [List.eq_of_mem_replicate ha]; simpa using hκ
  rw [heq, List.sum_replicate, nsmul_eq_mul] at hle
  linarith

/-- the slide triples alone weigh `c·|κ|` -/
theorem cRun_weight : (P.c : ℤ) * |P.κ| ≤ (P.Fl.map fun b => |wsum 0 b|).sum := by
  have hsub : (P.cRun.map fun b => |wsum 0 b|).Sublist (P.Fl.map fun b => |wsum 0 b|) :=
    P.cRun_sublist.map _
  have hle := hsub.sum_le_sum (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _)
  rw [P.cRun_abs, List.sum_replicate, nsmul_eq_mul] at hle
  exact hle

/-- `hE`: the scale absorbs the crumbs' torque -/
theorem hE (hoff : (torque P.cr : ℤ) ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|) :
    (torque P.cr : ℤ) ≤ 10 * (P.bank.length : ℤ) + (P.Fl.map fun b => |wsum 0 b|).sum := by
  have := P.cRun_weight
  linarith

/-! ## The closure of the free runs -/

/-- the `F + H` pairs of difference 4 are the fives' and the sixes' -/
theorem d4_split (hF : P.F ≤ P.f) : P.D4.take P.f = P.fivePairs ++ P.sixPairs := by
  unfold fivePairs sixPairs
  conv_lhs => rw [← List.take_append_drop P.F (P.D4.take P.f)]
  rw [List.take_take, Nat.min_eq_left hF]

/-- the AP quads that are not re-cut are the sixes' and the bank's -/
theorem blocks_split : (apO P.Os).drop P.rc = P.sixBlocks ++ P.bank := by
  unfold sixBlocks bank
  rw [← List.drop_drop, List.take_append_drop]

/-- **The closure of the free runs** (no parity hypothesis): the fives' pairs, the sixes' pairs
and AP blocks, the closing quads, the bank's quads and the crumbs of the closure are exactly the
members of the free runs. -/
theorem closure :
    (pairsFlat 4 P.fivePairs ++ (pairsFlat 4 P.sixPairs ++ P.sixBlocks.flatMap ap4) ++
      bexps P.Qrest ++ bexps P.Qa ++ crumbsOf P.Os P.Vs P.f).Perm (members P.Os P.Vs) := by
  have h := closure_shed_runs P.Os P.Vs P.f
  have eQ : bexps P.Qa = P.bank.flatMap ap4 := (apBlocks_spec P.bank).2.2
  have e1 : pairsFlat 4 (P.D4.take P.f) = pairsFlat 4 P.fivePairs ++ pairsFlat 4 P.sixPairs := by
    rw [P.d4_split (Nat.le_add_right _ _), pairsFlat_append]
  have e2 : ((apO P.Os).drop P.rc).flatMap ap4 =
      P.sixBlocks.flatMap ap4 ++ P.bank.flatMap ap4 := by
    rw [P.blocks_split, List.flatMap_append]
  have h' : (pairsFlat 4 (P.D4.take P.f) ++ bexps P.Qrest ++
      ((apO P.Os).drop P.rc).flatMap ap4 ++ crumbsOf P.Os P.Vs P.f).Perm (members P.Os P.Vs) := h
  rw [e1, e2] at h'
  rw [eQ]
  refine List.Perm.trans ?_ h'
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append]
  omega

/-- the fives' exponents: the fold part and the pairs `{x, x+4}` of `fivePairs` -/
theorem T5_exps : (bexps P.T5).Perm
    (run P.σ 2 P.fivePairs.length ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.fivePairs.length ++
      run (P.σ + (2 * P.σ + 4 * (P.a - P.F)) + 2 * (P.fivePairs.length - 1) + 4) 2
        P.fivePairs.length ++ pairsFlat 4 P.fivePairs) := by
  refine (aFives_exps _ _ _).trans (List.Perm.append_left _ ?_)
  unfold pairsFlat
  exact List.Perm.flatMap_left _ (fun x _ => List.Perm.swap _ _ [])

/-- the sixes' exponents: the pairs `{w, w+4}` of `sixPairs` and the AP blocks of `sixBlocks` -/
theorem T6_exps (h : P.sixPairs.length = P.sixBlocks.length) :
    (bexps P.T6).Perm (pairsFlat 4 P.sixPairs ++ P.sixBlocks.flatMap ap4) :=
  sixes_exps _ _ h

/-! ## Elements are `≤ 2n` (from `hexps`) -/

/-- every number on the left of `hexps` is `≤ 2n` -/
theorem le_of_hexps {n : ℕ} {A : List ℕ}
    (hexps : A.Perm ((if FC.up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)))
    {x : ℕ} (hx : x ∈ A) : x ≤ 2 * n := by
  rcases List.mem_append.1 (hexps.subset hx) with h | h
  · split_ifs at h
    · rw [List.mem_singleton.1 h]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at *
        rename_i hu; unfold FC.up at hu; simp at hu
      · exact Nat.pow_log_le_self 2 (by omega)
    · simp at h
  · exact (mem_frameExps.1 h).2.1

/-! ## Everything together -/

/-- **The frame theorem for the layout of `P`**, with every size and balance hypothesis
discharged. What remains: room, the three counts, `hexps`, `σ` odd, and the numbers
`K ≥ 2`, `|κ| ≤ 10K`, `6n ≤ 10K + c|κ|`, `torque cr ≤ 10K + c|κ|`. -/
theorem solution_of_fc (hn : 2 ≤ P.n) (hroom : Room P.n P.cr.length P.p)
    (c3 : P.T3.length = classCount (use3 P.n P.p) (cols3 (2 * P.n)) 3)
    (c5 : P.T5.length = classCount (use3 P.n P.p) (cols3 (2 * P.n)) 1)
    (c6 : P.T6.length = classCount (use3 P.n P.p) (cols3 (2 * P.n)) 2)
    (hexps : ((P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++ P.cr ++
        (if FC.dn P.n = 1 then [P.p ^ 2, P.n, 2 * P.n] else [])).Perm
      ((if FC.up P.n = 1 then [2 ^ Nat.log 2 (2 * P.n)] else []) ++ frameExps (2 * P.n)))
    (hσ : P.σ % 2 = 1) (hK : 2 ≤ P.bank.length)
    (hκ : |P.κ| ≤ 10 * (P.bank.length : ℤ))
    (hcκ : P.M ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|)
    (hoff : (torque P.cr : ℤ) ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|) :
    Nonempty (Solution P.n) := by
  have hle : ∀ b ∈ P.Fl, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n := by
    intro b hb x hx
    refine le_of_hexps hexps (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_flatMap]
    exact ⟨b, P.hsplit.subset (List.mem_append_left _ hb), hx⟩
  exact solution_of_crumbs_unsorted P.n hn P.p P.n P.cr hroom P.T3 P.T5 P.T6 P.Q
    (fun b hb => (P.T3_spec b hb).1) (fun b hb => (P.T5_spec b hb).1)
    (fun b hb => (P.T6_spec b hb).1) (fun b hb => (P.Q_spec b hb).1) c3 c5 c6 hexps
    P.Fl P.Qa P.bank P.hsplit P.Fl_ssum P.hQ hK P.M (P.hM hle) (P.hsmall hκ hcκ) (P.hE hoff)
    (P.hpar hσ)

end Params

end PowerProducts.FC
