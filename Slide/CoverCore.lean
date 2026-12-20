import Slide.CoverLin

/-!
# The exponents of the inventory are the two chains (agent LA, stage 3)

For arbitrary parameters `P` with `Base P`, `Position P`, `Parity P` (`L : Lin P` is derived):

* `oChain_eq`, `vChain_eq`: the O chain `run σ 2 nO` and the V chain `run 2σ 4 nV` are, as lists,
  the blocks of the layout table (`Slide/README.md`) in increasing order. One-element and optional
  blocks are written as runs of length `1`, `ε`, `θ`, `zv`, `ι`.
* `switch_exps`, `aRest_exps`, `cRun_exps`, `T5_exps'`, `T6_exps'`: the exponents of the families
  as runs with the same starts and lengths (the six block is isolated in `T6_exps'`).
* `r1_exps` (the hole), `r3w_exps` (the window quad), `free_exps`: the pairs of the fives, the
  quads and the hole `p²` are exactly the free runs R1, R2, R3, the domino, R4 and W — through LN's
  `closure_slide`, whose two parity hypotheses are `even_Os`, `even_pairs`.
* `core`: all exponents of `switch`, `aRest`, `cRun`, `T5`, `T6`, `Q`, with `e`, `2e`, `p²`
  (`ε = 1`), `N − 1` (`θ = 1`), the top of `W` (`zv = 1`) and `N − 2` (`ι = 1`), are the two
  chains. The proof counts each element: every lemma above is an equation between counts of the
  same runs, and `omega` adds them up.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

namespace Params

variable (P : Params)

/-! ## The chains as the blocks of the layout table -/

theorem oChain_eq (L : P.Lin) : run P.σ 2 (nO (2 * P.n)) =
    run P.σ 2 P.F ++ run P.sF 2 1 ++ run (P.σ + 2 * P.F + 2) 2 (P.a - P.F - 1) ++
    run P.e 2 P.ε ++ run P.cS0 2 P.c ++ run P.r1Start 2 P.r1Len ++ run P.cB0 2 P.c ++
    run P.r2Start 2 P.r2Len ++ run P.y0 2 (4 * P.H) ++ run P.r3Start 2 P.r3Len ++
    run P.bLow 2 (P.a - P.F - 1) ++ run (P.sF + P.vF) 2 1 ++ run P.domStart 2 2 ++
    run (P.domStart + 4) 2 P.F ++ run P.r4Start 2 P.r4Len ++ run (2 * P.n - 1) 2 P.θ := by
  cases L
  symm
  run_fold

theorem vChain_eq (L : P.Lin) : run (2 * P.σ) 4 (nV (2 * P.n)) =
    run (2 * P.σ) 4 (P.a - P.F - 1) ++ run P.vF 4 1 ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.F ++
    run (2 * P.e) 4 P.ε ++ run P.x0 4 (2 * P.H) ++ run P.wStart 4 P.wLen ++
    run (P.wStart + 4 * P.wLen) 4 P.zv ++ run (P.cS0 + P.cB0) 4 P.c ++
    run (2 * P.n - 2) 4 P.ι := by
  cases L
  symm
  run_fold

/-! ## The families -/

theorem switch_exps : (P.switch.map Prod.fst).Perm
    (run P.sF 2 1 ++ run (P.sF + P.vF) 2 1 ++ run P.vF 4 1) := by
  have e : run P.sF 2 1 ++ run (P.sF + P.vF) 2 1 ++ run P.vF 4 1 =
      [P.sF, P.sF + P.vF, P.vF] := by simp [run]
  rw [e]
  unfold switch
  split_ifs
  · exact List.Perm.refl _
  · exact List.perm_append_comm (l₁ := [P.sF + P.vF, P.vF]) (l₂ := [P.sF])

theorem aRest_exps (L : P.Lin) : (bexps P.aRest).Perm
    (run (P.σ + 2 * P.F + 2) 2 (P.a - P.F - 1) ++ run (2 * P.σ) 4 (P.a - P.F - 1) ++
      run P.bLow 2 (P.a - P.F - 1)) := by
  have h := aTriples_exps (P.σ + 2 * P.F + 2) (2 * P.σ) (P.a - P.F - 1)
  have e : run (P.σ + 2 * P.F + 2 + 2 * P.σ + 2 * (P.a - P.F - 1 - 1)) 2 (P.a - P.F - 1) =
      run P.bLow 2 (P.a - P.F - 1) := run_congr_start (by cases L; omega)
  rw [e] at h
  exact h

theorem cRun_exps : (bexps P.cRun).Perm
    (run P.cS0 2 P.c ++ run P.cB0 2 P.c ++ run (P.cS0 + P.cB0) 4 P.c) :=
  cTriples_exps P.cS0 P.cB0 P.c

theorem T5_exps' (L : P.Lin) (hpos : Position P) (hpar : Parity P) : (bexps P.T5).Perm
    (run P.σ 2 P.F ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.F ++ run (P.domStart + 4) 2 P.F ++
      pairsFlat 4 P.fivePairs) := by
  have h := P.T5_exps
  rw [P.length_fivePairs hpos hpar] at h
  have e : run (P.σ + (2 * P.σ + 4 * (P.a - P.F)) + 2 * (P.F - 1) + 4) 2 P.F =
      run (P.domStart + 4) 2 P.F := run_congr_start (by cases L; omega)
  rw [e] at h
  exact h

/-- the six block: O-part `[y0, y0 + 8H)`, V-part `[x0, x0 + 8H)` -/
theorem T6_exps' (L : P.Lin) :
    (bexps P.T6).Perm (run P.y0 2 (4 * P.H) ++ run P.x0 4 (2 * P.H)) := by
  unfold T6 sixes
  split_ifs with h
  · have e : P.y0 + 1 = P.x0 := by cases L; omega
    rw [← e]; exact sixes1_exps _ _
  · have e : P.y0 + 3 = P.x0 := by cases L; omega
    rw [← e]; exact sixes3_exps _ _

/-! ## The closure: the free runs -/

/-- the number of O-dominoes after the window quad is even -/
theorem even_Os (L : P.Lin) : Even (P.Os.map Prod.snd).sum := by
  have e : (P.Os.map Prod.snd).sum = (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 +
      (P.r3Pieces.map Prod.snd).sum + 1 + P.r4Len / 2 := by
    simp only [Os, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have e3 : (P.r3Pieces.map Prod.snd).sum =
      if P.win = 1 then 1 + (P.r3Len / 2 - 2) else P.r3Len / 2 := by
    unfold r3Pieces; split_ifs <;> simp
  have hw : P.win = P.oDom0 % 2 := rfl
  have ho : P.oDom0 = (P.r1Pieces.map Prod.snd).sum + P.r2Len / 2 + P.r3Len / 2 + 1 +
      P.r4Len / 2 := rfl
  have h3 := L.hr3'
  rw [Nat.even_iff, e, e3]
  split_ifs <;> omega

/-- the number of ready-made pairs has the parity of `F` -/
theorem even_pairs (L : P.Lin) (hpar : Parity P) : Even (P.pairs4.length + P.F) := by
  have h4 := P.length_pairs4
  have hq := hpar.quads
  have hw : P.win = P.oDom0 % 2 := rfl
  have hw2 := L.hw'
  rw [Nat.even_iff, h4]
  split_ifs <;> omega

theorem Os_exps : P.Os.flatMap (fun r => orun r.1 r.2) =
    P.r1Pieces.flatMap (fun r => orun r.1 r.2) ++ orun P.r2Start (P.r2Len / 2) ++
      P.r3Pieces.flatMap (fun r => orun r.1 r.2) ++ orun P.domStart 1 ++
      orun P.r4Start (P.r4Len / 2) := by
  simp only [Os, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- R1 is its even pieces, the hole pair and the hole -/
theorem r1_exps (B : P.Base) (L : P.Lin) (hpos : Position P) (hpar : Parity P) :
    (P.r1Pieces.flatMap (fun r => orun r.1 r.2) ++ pairsFlat 4 P.holePairs ++
      run P.sq 2 P.ε).Perm (run P.r1Start 2 P.r1Len) := by
  have hr1 := hpar.r1
  have hε01 := L.hε
  rcases Nat.eq_zero_or_pos P.ε with hε | hε
  · have e1 : P.r1Pieces = [(P.r1Start, P.r1Len / 2)] := by
      unfold r1Pieces; rw [if_neg (show ¬ P.ε = 1 by omega)]
    have e2 : P.holePairs = [] := by
      unfold holePairs; rw [if_neg (show ¬ (P.ε = 1 ∧ P.holeOff % 2 = 1) by omega)]
    have e3 : orun P.r1Start (P.r1Len / 2) = run P.r1Start 2 P.r1Len :=
      orun_eq_run (by omega)
    rw [e1, e2, hε]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pairsFlat, run_zero]
    exact List.Perm.of_eq e3
  · have hε1 : P.ε = 1 := by omega
    obtain ⟨hs, hlt⟩ := P.hole_facts B L hpos hε1
    have e1 : P.r1Pieces = [(P.r1Start, P.holeOff / 2),
        (P.sq + 2 + 2 * (P.holeOff % 2), (P.r1Len - 1 - P.holeOff) / 2)] := by
      unfold r1Pieces; rw [if_pos hε1]
    rcases Nat.mod_two_eq_zero_or_one P.holeOff with ho | ho
    · have e2 : P.holePairs = [] := by
        unfold holePairs; rw [if_neg (show ¬ (P.ε = 1 ∧ P.holeOff % 2 = 1) by omega)]
      rw [e1, e2, hε1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hole_even (by omega) (by omega) (by omega)
    · have e2 : P.holePairs = [P.sq - 2] := by
        unfold holePairs; rw [if_pos ⟨hε1, ho⟩]
      rw [e1, e2, hε1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hole_odd (by omega) (by omega) (by omega) (by omega)

/-- R3 and W are their even pieces and the window quad (the R2/R3 split is not involved) -/
theorem r3w_exps (L : P.Lin) (hpar : Parity P) :
    (P.r3Pieces.flatMap (fun r => orun r.1 r.2) ++ P.wPieces.flatMap (fun r => vrun r.1 r.2) ++
      bexps (if P.win = 1 then [P.windowBlock] else [])).Perm
      (run P.r3Start 2 P.r3Len ++ run P.wStart 4 P.wLen) := by
  have h3 := hpar.r3
  have hw := hpar.w
  by_cases hwin : P.win = 1
  · have e1 : P.r3Pieces =
        [(P.r3Start + 2 * (1 - P.t6), 1), (P.r3Start + 8, P.r3Len / 2 - 2)] := by
      unfold r3Pieces; rw [if_pos hwin]
    have e2 : P.wPieces = [(P.wStart + 8, P.wLen / 2 - 1)] := by
      unfold wPieces; rw [if_pos hwin]
    rw [e1, e2, if_pos hwin]
    have l1 := L.hy0; have l2 := L.ht6; have l3 := L.dr3S; have l4 := L.dwS
    have l5 := L.hr3'; have l6 := L.hw'
    by_cases ht : P.t6 = 0
    · have e3 : P.windowBlock = winLA0 P.r3Start := by unfold windowBlock; rw [if_pos ht]
      rw [e3]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bexps]
      exact window0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have e3 : P.windowBlock = winLA1 P.r3Start := by unfold windowBlock; rw [if_neg ht]
      rw [e3]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bexps]
      exact window1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have e1 : P.r3Pieces = [(P.r3Start, P.r3Len / 2)] := by
      unfold r3Pieces; rw [if_neg hwin]
    have e2 : P.wPieces = [(P.wStart, P.wLen / 2)] := by unfold wPieces; rw [if_neg hwin]
    have e3 : orun P.r3Start (P.r3Len / 2) ++ vrun P.wStart (P.wLen / 2) =
        run P.r3Start 2 P.r3Len ++ run P.wStart 4 P.wLen := by
      rw [orun_eq_run h3, vrun_eq_run hw]
    rw [e1, e2, if_neg hwin]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bexps]
    exact List.Perm.of_eq e3

/-- **The free runs.** The pairs of the fives, all quads and the hole are exactly R1, R2, R3, the
domino, R4 and W. -/
theorem free_exps (B : P.Base) (L : P.Lin) (hpos : Position P) (hpar : Parity P) :
    (pairsFlat 4 P.fivePairs ++ bexps P.Q ++ run P.sq 2 P.ε).Perm
      (run P.r1Start 2 P.r1Len ++ run P.r2Start 2 P.r2Len ++ run P.r3Start 2 P.r3Len ++
        run P.domStart 2 2 ++ run P.r4Start 2 P.r4Len ++ run P.wStart 4 P.wLen) := by
  have hcl := P.closure_slide (P.even_Os L) (P.even_pairs L hpar)
  have h1 := P.r1_exps B L hpos hpar
  have h3 := P.r3w_exps L hpar
  have eQ : bexps P.Q = bexps (if P.win = 1 then [P.windowBlock] else []) ++
      (pairUp 4 (P.pairs4.drop P.F) ++ pairUp 2 P.left2).flatMap (List.map Prod.fst) ++
      P.Qa.flatMap (List.map Prod.fst) := by
    simp only [Q, Qrest, bexps, List.flatMap_append, List.append_assoc]
  have e2 : orun P.r2Start (P.r2Len / 2) = run P.r2Start 2 P.r2Len := orun_eq_run hpar.r2
  have e4 : orun P.r4Start (P.r4Len / 2) = run P.r4Start 2 P.r4Len := orun_eq_run hpar.r4
  have ed : orun P.domStart 1 = run P.domStart 2 2 := rfl
  have eV : P.Vs.flatMap (fun r => vrun r.1 r.2) = P.wPieces.flatMap (fun r => vrun r.1 r.2) :=
    rfl
  rw [P.Os_exps, e2, e4, ed, eV] at hcl
  rw [eQ, List.perm_iff_count]
  intro x
  have c1 := hcl.count_eq x
  have c2 := h1.count_eq x
  have c3 := h3.count_eq x
  simp only [List.count_append] at c1 c2 c3 ⊢
  omega

/-! ## The core -/

/-- **The exponents are the two chains.** -/
theorem cover_core (B : P.Base) (L : P.Lin) (hpos : Position P) (hpar : Parity P) :
    (P.switch.map Prod.fst ++ bexps P.aRest ++ bexps P.cRun ++ bexps P.T5 ++ bexps P.T6 ++
      bexps P.Q ++ run P.e 2 P.ε ++ run (2 * P.e) 4 P.ε ++ run P.sq 2 P.ε ++
      run (2 * P.n - 1) 2 P.θ ++ run (P.wStart + 4 * P.wLen) 4 P.zv ++
      run (2 * P.n - 2) 4 P.ι).Perm
      (run P.σ 2 (nO (2 * P.n)) ++ run (2 * P.σ) 4 (nV (2 * P.n))) := by
  rw [P.oChain_eq L, P.vChain_eq L, List.perm_iff_count]
  intro x
  have c1 := P.switch_exps.count_eq x
  have c2 := (P.aRest_exps L).count_eq x
  have c3 := P.cRun_exps.count_eq x
  have c5 := (P.T5_exps' L hpos hpar).count_eq x
  have c6 := (P.T6_exps' L).count_eq x
  have cf := (P.free_exps B L hpos hpar).count_eq x
  simp only [List.count_append] at c1 c2 c3 c5 c6 cf ⊢
  omega

end Params

end PowerProducts.Slide
