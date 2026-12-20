import Coins.Main

/-!
# Coins — the scale: `balance_obl : BalanceObl` (agent LF)

For `n ≥ n₀`, with room, capacity and cover, the hypotheses of the scale hold:

* `hF`: every block has signed sum 0 (`fiveB_ssum`: `a + b + c = d + w` holds identically);
* `hM`: every torque is at most `6N` — cover says every exponent is `≤ N` (`le_of_hexps`), and the
  torques are `y − x`, `x + 2y` (triples), `−d + 2b − 3w + 4c` (fives), `w + x + y − 8` (sixes),
  `y − x + 2d` (domino quads);
* `hsmall`, `hE`: the `T − 1` plain triples all have torque `Δ ≤ 10K`, and `T·Δ ≥ 45N` outweighs
  both `6N` and the torque of at most ten crumbs (`FC.torque_le_of_le_ten`);
* `hpar`: the switch — the last triple in the order `(w, x, y)` changes the total by `2x + y`, odd.
-/

set_option linter.deprecated false

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-! ## The blocks -/

theorem fiveB_ssum {a b c d w : ℕ} (h : a + b + c = d + w) : ssum (fiveB a b c d w) = 0 := by
  have h' : (a : ℤ) + b + c = d + w := by exact_mod_cast h
  simp only [fiveB, ssum, sgn]
  simp
  linarith

theorem fiveB_D (a b c d w : ℕ) :
    wsum 0 (fiveB a b c d w) = -(d : ℤ) + 2 * b - 3 * w + 4 * c := by
  simp [fiveB, wsum, sgn]; ring

theorem sixB_ssum (w x y : ℕ) : ssum (sixB w x y) = 0 := by simp [sixB, ssum, sgn]

theorem sixB_D (w x y : ℕ) : wsum 0 (sixB w x y) = (w : ℤ) + x + y - 8 := by
  simp [sixB, wsum, sgn]; ring

theorem pairBlock_D (d x y : ℕ) : wsum 0 (pairBlock d x y) = (y : ℤ) - x + 2 * d := by
  simp [pairBlock, wsum, sgn]; ring

theorem tripleBlock_abs {N s v : ℕ} (hs : s ≤ N) (hv : v ≤ N) :
    |wsum 0 (tripleBlock s v)| ≤ 6 * (N : ℤ) := by
  rw [tripleBlock_D, abs_le]; constructor <;> omega

theorem tripleBlock'_abs {N s v : ℕ} (hs : s ≤ N) (hv : v ≤ N) :
    |wsum 0 (tripleBlock' s v)| ≤ 6 * (N : ℤ) := by
  rw [tripleBlock'_D, abs_le]; constructor <;> omega

theorem fiveB_abs {N b c d w : ℕ} (a : ℕ) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N) (hw : w ≤ N) :
    |wsum 0 (fiveB a b c d w)| ≤ 6 * (N : ℤ) := by
  rw [fiveB_D, abs_le]; constructor <;> omega

theorem sixB_abs {N w x y : ℕ} (hN : 8 ≤ N) (hw : w ≤ N) (hx : x ≤ N) (hy : y ≤ N) :
    |wsum 0 (sixB w x y)| ≤ 6 * (N : ℤ) := by
  rw [sixB_D, abs_le]; constructor <;> omega

theorem pairBlock_abs {N d x y : ℕ} (hN : 8 ≤ N) (hd : d ≤ 4) (hx : x ≤ N) (hy : y ≤ N) :
    |wsum 0 (pairBlock d x y)| ≤ 6 * (N : ℤ) := by
  rw [pairBlock_D, abs_le]; constructor <;> omega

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

namespace Params

variable (P : Params)

/-! ## `hF` -/

theorem five_sum (i : ℕ) :
    P.E + 2 * i + (P.E + 2 * P.F + 2 * i) + (P.E + 4 * P.F + 2 * i) =
      P.de + 2 * i + (P.om + 4 * i) := by
  simp only [de, om, E, b0]; omega

theorem hF : ∀ b ∈ P.Fl, ssum b = 0 := by
  intro b hb
  simp only [Fl, core, List.mem_append] at hb
  rcases hb with hb | (hb | hb) | hb
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    unfold triS; split_ifs
    · exact tripleBlock'_ssum _ _
    · exact tripleBlock_ssum _ _
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact fiveB_ssum (P.five_sum i)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact sixB_ssum _ _ _
  · exact (P.dquads_spec b hb).2

/-! ## `hM` -/

theorem mem_dquads {b : Block} (hb : b ∈ P.dquads) :
    ∃ d x y, d ≤ 4 ∧ b = pairBlock d x y := by
  rcases List.mem_append.1 hb with hb | hb
  · rw [pairUp_eq_pairs] at hb
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨4, q.1, q.2, le_rfl, rfl⟩
  · rw [pairUp_eq_pairs] at hb
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨2, q.1, q.2, by norm_num, rfl⟩

/-- `hM` with `M = 6N`, given that every exponent on the scale is `≤ N` -/
theorem hM (hN : 8 ≤ P.N) (hle : ∀ b ∈ P.Fl, ∀ e ∈ b.map Prod.fst, e ≤ P.N) :
    ∀ b ∈ P.Fl, |wsum 0 b| ≤ P.M := by
  intro b hb
  have hl := hle b hb
  have hM : P.M = 6 * (P.N : ℤ) := rfl
  rw [hM]
  simp only [Fl, core, List.mem_append] at hb
  rcases hb with hb | (hb | hb) | hb
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    unfold triS at hl ⊢
    split_ifs at hl ⊢
    · simp only [triOdd, tripleBlock', List.map, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hl
      exact tripleBlock'_abs hl.2.2 hl.2.1
    · simp only [tri, tripleBlock, List.map, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hl
      exact tripleBlock_abs hl.1 hl.2.2
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    simp only [five, fiveB, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    obtain ⟨-, h2, h3, h4, h5⟩ := hl
    exact fiveB_abs _ h3 h5 h2 h4
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    simp only [six, sixB, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    obtain ⟨h1, -, -, h4, -, h6⟩ := hl
    exact sixB_abs hN h1 h4 h6
  · obtain ⟨d, x, y, hd, rfl⟩ := P.mem_dquads hb
    simp only [pairBlock, List.map, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hl
    obtain ⟨h1, -, h3, -⟩ := hl
    exact pairBlock_abs hN hd h1 h3

/-! ## `hsmall`, `hE`: the plain triples -/

/-- the first `T − 1` triples, in the order `x, w, y` -/
def plain : List Block := (List.range (P.T - 1)).map P.tri

theorem T3_eq (hT : 1 ≤ P.T) : P.T3 = P.plain ++ [P.triS P.switch (P.T - 1)] := by
  unfold T3 plain
  conv_lhs => rw [show P.T = P.T - 1 + 1 by omega, List.range_succ, List.map_append]
  refine congrArg₂ _ (List.map_congr_left fun i hi => ?_) (by simp)
  have := List.mem_range.1 hi
  unfold triS
  rw [if_neg (by omega)]

theorem triples_eq (hT : 1 ≤ P.T) : P.triples = P.plain ++ [P.tri (P.T - 1)] := by
  unfold triples plain
  conv_lhs => rw [show P.T = P.T - 1 + 1 by omega, List.range_succ, List.map_append]
  simp

theorem tri_D (i : ℕ) : wsum 0 (P.tri i) = P.Δ := by
  rw [tri, tripleBlock_D, x, y]; push_cast; ring

theorem plain_sublist (hT : 1 ≤ P.T) : P.plain.Sublist P.Fl := by
  unfold Fl
  rw [P.T3_eq hT]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)

theorem plain_abs : (P.plain.map fun b => |wsum 0 b|) = List.replicate (P.T - 1) (P.Δ : ℤ) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [plain], fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
  rw [P.tri_D i, abs_of_nonneg (by positivity)]

/-- the plain triples alone weigh `(T − 1)·Δ` -/
theorem plain_weight (hT : 1 ≤ P.T) :
    ((P.T - 1 : ℕ) : ℤ) * (P.Δ : ℤ) ≤ (P.Fl.map fun b => |wsum 0 b|).sum := by
  have hsub : (P.plain.map fun b => |wsum 0 b|).Sublist (P.Fl.map fun b => |wsum 0 b|) :=
    (P.plain_sublist hT).map _
  have hle := hsub.sum_le_sum (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _)
  rw [P.plain_abs, List.sum_replicate, nsmul_eq_mul] at hle
  exact hle

/-- … also among the items within the bank's reach -/
theorem plain_small (hT : 1 ≤ P.T) (hΔ : (P.Δ : ℤ) ≤ 10 * (P.bank.length : ℤ)) :
    ((P.T - 1 : ℕ) : ℤ) * (P.Δ : ℤ) ≤
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).sum := by
  have hsub : ((P.plain.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).Sublist
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))) :=
    ((P.plain_sublist hT).map _).filter _
  have hle := hsub.sum_le_sum (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter ha); exact abs_nonneg _)
  have heq : (P.plain.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ)) =
      List.replicate (P.T - 1) (P.Δ : ℤ) := by
    rw [List.filter_eq_self.2, P.plain_abs]
    intro a ha
    rw [P.plain_abs] at ha
    rw [List.eq_of_mem_replicate ha]; simpa using hΔ
  rw [heq, List.sum_replicate, nsmul_eq_mul] at hle
  exact hle

/-- `(T − 1)·Δ + 10K ≥ T·Δ` -/
theorem weight_ge (hT : 1 ≤ P.T) (hcap : Capacity P) :
    ((P.T * P.Δ : ℕ) : ℤ) ≤ 10 * (P.bank.length : ℤ) + ((P.T - 1 : ℕ) : ℤ) * (P.Δ : ℤ) := by
  have h := hcap.change
  have hc : (P.Δ : ℤ) + 20 ≤ 10 * (P.bank.length : ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub hT]; push_cast
  linarith

/-! ## `hpar` -/

theorem hpar (hT : 1 ≤ P.T) (hσ : P.σ % 2 = 1) :
    Even ((P.Fl.map (wsum 0)).sum + (torque P.cr : ℤ)) := by
  have hsw : P.switch = decide ((((P.triples ++ P.core).map (wsum 0)).sum +
      (torque P.cr : ℤ)) % 2 ≠ 0) := rfl
  have hΔ : P.Δ = 4 * ((P.T + 1) / 2) := rfl
  have hx : P.x (P.T - 1) = P.σ + 2 * P.dn + 2 * (P.T - 1) := rfl
  have hy : P.y (P.T - 1) = P.σ + 2 * P.dn + P.Δ + 2 * (P.T - 1) := rfl
  rw [Int.even_iff]
  unfold Fl
  rw [P.T3_eq hT]
  rw [P.triples_eq hT] at hsw
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at hsw ⊢
  unfold triS
  rcases Bool.eq_false_or_eq_true P.switch with h | h
  · rw [h] at hsw
    have h2 := of_decide_eq_true hsw.symm
    rw [if_pos ⟨h, by omega⟩, triOdd, tripleBlock'_D]
    rw [tri, tripleBlock_D] at h2
    omega
  · rw [h] at hsw
    have h2 := of_decide_eq_false hsw.symm
    rw [if_neg (by simp [h])]
    omega

end Params

/-! ## The obligation -/

/-- **`BalanceSpec`** for `n ≥ n₀` with room, capacity and cover. -/
theorem balance_spec (n : ℕ) (hn : n₀ ≤ n) (hpos : Position (params n))
    (hcap : Capacity (params n)) (hcov : CoverSpec (params n)) : BalanceSpec (params n) := by
  have hn' : 4096 ≤ n := hn
  have hσ : (params n).σ % 2 = 1 := (sigma_spec (2 * n)).1
  have hT := hpos.T1
  have hN : (params n).N = 2 * n := rfl
  have hle : ∀ b ∈ (params n).Fl, ∀ e ∈ b.map Prod.fst, e ≤ (params n).N := by
    intro b hb e he
    refine le_of_hexps hcov (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_flatMap]
    exact ⟨b, (params n).hsplit.subset (List.mem_append_left _ hb), he⟩
  have hcr : ∀ e ∈ (params n).cr, e ≤ (params n).N := fun e he =>
    le_of_hexps hcov (List.mem_append_left _ (List.mem_append_right _ he))
  have htor := torque_le_of_le_ten (params n).N (params n).cr (params n).length_cr_le hcr
  have hw := (params n).weight_ge hT hcap
  have hoff : ((45 * (params n).N : ℕ) : ℤ) ≤ (((params n).T * (params n).Δ : ℕ) : ℤ) := by
    exact_mod_cast hcap.offset
  have hΔ : ((params n).Δ : ℤ) ≤ 10 * ((params n).bank.length : ℤ) := by
    have := hcap.change; exact_mod_cast (by omega : (params n).Δ ≤ 10 * (params n).bank.length)
  have hsm := (params n).plain_small hT hΔ
  have hwt := (params n).plain_weight hT
  have hM : (params n).M = 6 * ((params n).N : ℤ) := rfl
  have htor' : (torque (params n).cr : ℤ) ≤ ((45 * (params n).N : ℕ) : ℤ) := by exact_mod_cast htor
  refine ⟨(params n).hF, (params n).hM (by omega) hle, ?_, ?_, (params n).hpar hT hσ⟩
  · rw [hM]; push_cast at hoff hw ⊢; linarith
  · push_cast at hoff hw htor' ⊢; linarith

/-- **`BalanceObl`.** -/
theorem balance_obl : BalanceObl := balance_spec

end PowerProducts.Coins
