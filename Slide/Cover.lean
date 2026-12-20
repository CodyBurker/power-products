import Slide.CoverCore
import Slide.CoverCells

/-!
# `CoverObl` (agent LA, stage 3)

`cover_obl : CoverObl`, i.e. `∀ n ≥ n₀, PositionSpec n → ParitySpec n → CoverSpec n`: the cells
and exponents of the pieces and the exponents of the inventory `T3 ++ T5 ++ T6 ++ Q` are exactly
the uncovered cells and the exponents of the board (`hnum` of the frame theorem).

Assembly:

* `Params.cover_core` (`Slide/CoverCore.lean`): the exponents of the blocks, with `e`, `2e`, `p²`,
  `N − 1`, the top of `W`, `N − 2` as far as the flags `ε`, `θ`, `zv`, `ι` say, are the two chains;
* `frameExps_perm_chains` (LN): the exponents of the board are the two chains;
* `extras_perm`, `sqs_perm`: the 1-triple (`n ≡ 2 mod 8`), the loose exponent `z` and the square's
  `p², e, 2e` are those flagged runs (and the exponent `1`), class by class mod 8;
* `cover_of_exps` (LN, `Slide/CoverCells.lean`): the reduction of `CoverSpec` to exponents.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

namespace Params

variable (P : Params)

theorem oneTriple_exps (hn : 1 ≤ P.n) :
    P.oneTriple.map Prod.fst = [1, 2 * P.n - 1, 2 * P.n - 2] := by
  have e : 1 + (2 * P.n - 2) = 2 * P.n - 1 := by omega
  simp only [oneTriple, tripleBlock, List.map_cons, List.map_nil, e]

end Params

/-- the square's `p², e, 2e` (`n ≡ 1 mod 4`) are the runs flagged by `ε` -/
theorem sqs_perm (n : ℕ) : (sqs n).Perm
    (run (params n).e 2 (params n).ε ++ run (2 * (params n).e) 4 (params n).ε ++
      run (params n).sq 2 (params n).ε) := by
  by_cases h4 : n % 4 = 1
  · have hε : (params n).ε = 1 := by
      show (if n % 4 = 1 then 1 else 0) = 1
      rw [if_pos h4]
    have hsq : sqp n ^ 2 = (params n).sq := by
      show sqp n ^ 2 = sqp n * sqp n
      ring
    unfold sqs
    rw [if_pos h4, hε, hsq, run_one, run_one, run_one]
    exact List.perm_append_comm (l₁ := [(params n).sq])
      (l₂ := [(params n).e, 2 * (params n).e])
  · have hε : (params n).ε = 0 := by
      show (if n % 4 = 1 then 1 else 0) = 0
      rw [if_neg h4]
    unfold sqs
    rw [if_neg h4, hε, run_zero, run_zero, run_zero]
    exact List.Perm.refl _

/-- the 1-triple and the loose exponent are the runs flagged by `θ`, `zv`, `ι`, and the
exponent `1` (`n ≡ 2 mod 8`) -/
theorem extras_perm (n : ℕ) (hn : 1 ≤ n) :
    (bexps (if (params n).ι = 1 then [(params n).oneTriple] else []) ++ zs n).Perm
      (run (2 * (params n).n - 1) 2 (params n).θ ++
        run ((params n).wStart + 4 * (params n).wLen) 4 (params n).zv ++
        run (2 * (params n).n - 2) 4 (params n).ι ++ ones n) := by
  have dθ : (params n).θ = if n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 7 then 1 else 0 := rfl
  have dz : (params n).zv = if n % 8 = 0 ∨ n % 8 = 3 ∨ n % 8 = 5 then 1 else 0 := rfl
  have dι : (params n).ι = if n % 8 = 2 then 1 else 0 := rfl
  have dzz : (params n).z = if (params n).θ = 1 then 2 * (params n).n - 1
      else (params n).wStart + 4 * (params n).wLen := rfl
  by_cases h6 : n % 8 = 6
  · have eθ : (params n).θ = 0 := by rw [dθ]; split_ifs <;> omega
    have ez : (params n).zv = 0 := by rw [dz]; split_ifs <;> omega
    have eι : (params n).ι = 0 := by rw [dι]; split_ifs <;> omega
    have e1 : zs n = [] := by unfold zs; rw [if_pos (Or.inr h6)]
    have e2 : ones n = [] := by unfold ones; rw [if_neg (show ¬ n % 8 = 2 by omega)]
    rw [if_neg (show ¬ (params n).ι = 1 by omega), e1, e2, eθ, ez, eι, run_zero, run_zero,
      run_zero]
    exact List.Perm.refl _
  · by_cases h2 : n % 8 = 2
    · have eθ : (params n).θ = 1 := by rw [dθ]; split_ifs <;> omega
      have ez : (params n).zv = 0 := by rw [dz]; split_ifs <;> omega
      have eι : (params n).ι = 1 := by rw [dι]; split_ifs <;> omega
      have e1 : zs n = [] := by unfold zs; rw [if_pos (Or.inl h2)]
      have e2 : ones n = [1] := by unfold ones; rw [if_pos h2]
      have e3 : bexps [(params n).oneTriple] =
          [1, 2 * (params n).n - 1, 2 * (params n).n - 2] := by
        rw [bexps_cons, (params n).oneTriple_exps hn]; rfl
      rw [if_pos eι, e1, e2, e3, eθ, ez, eι, run_one, run_zero, run_one]
      exact List.perm_append_comm (l₁ := [1])
        (l₂ := [2 * (params n).n - 1, 2 * (params n).n - 2])
    · have e2 : ones n = [] := by unfold ones; rw [if_neg h2]
      have e1 : zs n = [(params n).z] := by
        unfold zs; rw [if_neg (show ¬ (n % 8 = 2 ∨ n % 8 = 6) by omega)]
      have eι : (params n).ι = 0 := by rw [dι]; split_ifs <;> omega
      by_cases ht : n % 8 = 1 ∨ n % 8 = 4 ∨ n % 8 = 7
      · have eθ : (params n).θ = 1 := by rw [dθ]; split_ifs <;> omega
        have ez : (params n).zv = 0 := by rw [dz]; split_ifs <;> omega
        have ezz : (params n).z = 2 * (params n).n - 1 := by rw [dzz, if_pos eθ]
        rw [if_neg (show ¬ (params n).ι = 1 by omega), e1, e2, ezz, eθ, ez, eι, run_one,
          run_zero, run_zero]
        exact List.Perm.refl _
      · have eθ : (params n).θ = 0 := by rw [dθ]; split_ifs <;> omega
        have ez : (params n).zv = 1 := by rw [dz]; split_ifs <;> omega
        have ezz : (params n).z = (params n).wStart + 4 * (params n).wLen := by
          rw [dzz, if_neg (show ¬ (params n).θ = 1 by omega)]
        rw [if_neg (show ¬ (params n).ι = 1 by omega), e1, e2, ezz, eθ, ez, eι, run_zero,
          run_one, run_zero]
        exact List.Perm.refl _

/-- **`CoverSpec n`** for `n ≥ n₀`, from `PositionSpec n` and `ParitySpec n`. -/
theorem cover_spec (n : ℕ) (hn : n₀ ≤ n) (hpos : PositionSpec n) (hpar : ParitySpec n) :
    CoverSpec n := by
  have B := params_base n hn
  have L := (params n).lin_of B hpos
  have hcore := (params n).cover_core B L hpos hpar
  have hch : (frameExps (2 * n)).Perm (run (params n).σ 2 (nO (2 * (params n).n)) ++
      run (2 * (params n).σ) 4 (nV (2 * (params n).n))) := by
    have h := frameExps_perm_chains (2 * n)
    rw [vzero_eq] at h
    exact h
  have hx := extras_perm n (by unfold n₀ at hn; omega)
  have hs := sqs_perm n
  have eB : ((params n).T3 ++ (params n).T5 ++ (params n).T6 ++ (params n).Q).flatMap
      (List.map Prod.fst) = (params n).switch.map Prod.fst ++ bexps (params n).aRest ++
      bexps (params n).cRun ++ bexps (if (params n).ι = 1 then [(params n).oneTriple] else []) ++
      bexps (params n).T5 ++ bexps (params n).T6 ++ bexps (params n).Q := by
    simp only [Params.T3, Params.T3rest, bexps, List.flatMap_append, List.flatMap_cons,
      List.append_assoc]
  apply cover_of_exps hn
  rw [eB]
  refine List.Perm.trans ?_ (hch.append_right _).symm
  rw [List.perm_iff_count]
  intro x
  have c1 := hcore.count_eq x
  have c2 := hx.count_eq x
  have c3 := hs.count_eq x
  simp only [List.count_append] at c1 c2 c3 ⊢
  omega

/-- **`CoverObl`** -/
theorem cover_obl : CoverObl := cover_spec

end PowerProducts.Slide
