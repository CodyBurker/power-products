import Slide.Main

/-!
# Runs: folding, the hole, the window (agent LA, stage 3)

Pure list lemmas for `Slide/Cover.lean`; nothing here mentions the parameters.

* `run_append_run` and the tactic `run_fold`: consecutive runs fold into one run
  (`run a d m ++ run (a + d·m) d k = run a d (m + k)`); `run_fold` proves
  `run a₁ d k₁ ++ run a₂ d k₂ ++ … = run a₁ d K` with `omega` for the side conditions.
* `orun_eq_run`, `vrun_eq_run`: an even run is a run of dominoes.
* `hole_even`, `hole_odd`: a run of odd length with one element (the hole) removed is two even
  runs, plus — when the hole is at an odd offset — the pair of its two neighbours.
* `window0`, `window1`: the window quad (`winLA0`, `winLA1`) takes the bottom V-domino of `W` and
  two of the four bottom elements of `R3`.

All lemmas take their starts and lengths as free variables with equations as hypotheses, so that
they can be applied to a goal by unification and `omega`.
-/

namespace PowerProducts.TileFrame

theorem run_zero (a d : ℕ) : run a d 0 = [] := rfl

theorem run_one (a d : ℕ) : run a d 1 = [a] := by simp [run]

/-- two consecutive runs are one run -/
theorem run_append_run {a b d m k : ℕ} (h : k = 0 ∨ b = a + d * m) :
    run a d m ++ run b d k = run a d (m + k) := by
  rw [run_split, run_congr_start (a := b) (b := a + d * m) h]

/-- fold a left-nested concatenation of consecutive runs into one run; side conditions and the
final length by `omega` -/
macro "run_fold" : tactic =>
  `(tactic| ((repeat rw [run_append_run]) <;> first | (congr 1; omega) | omega))

theorem orun_eq_run {a L : ℕ} (h : L % 2 = 0) : orun a (L / 2) = run a 2 L := by
  unfold orun; congr 1; omega

theorem vrun_eq_run {a L : ℕ} (h : L % 2 = 0) : vrun a (L / 2) = run a 4 L := by
  unfold vrun; congr 1; omega

/-! ## The hole -/

/-- hole at an even offset: the two sides are even runs -/
theorem hole_even {r i j a2 q L : ℕ} (hq : q = r + 4 * i) (h2 : a2 = q + 2)
    (hL : L = 2 * i + 1 + 2 * j) :
    (orun r i ++ orun a2 j ++ pairsFlat 4 [] ++ run q 2 1).Perm (run r 2 L) := by
  subst hq h2 hL
  have e : run r 2 (2 * i) ++ run (r + 4 * i) 2 1 ++ run (r + 4 * i + 2) 2 (2 * j) =
      run r 2 (2 * i + 1 + 2 * j) := by run_fold
  rw [← e]
  unfold orun pairsFlat
  rw [List.perm_iff_count]; intro x
  simp only [List.flatMap_nil, List.count_append, List.count_nil]
  omega

/-- hole at an odd offset: the two neighbours of the hole are a pair of difference 4 -/
theorem hole_odd {r i j a2 q b L : ℕ} (hq : q = r + 4 * i + 2) (h2 : a2 = q + 4) (hb : b + 2 = q)
    (hL : L = 2 * i + 3 + 2 * j) :
    (orun r i ++ orun a2 j ++ pairsFlat 4 [b] ++ run q 2 1).Perm (run r 2 L) := by
  have hb' : b = r + 4 * i := by omega
  subst hq h2 hL hb'
  have e : run r 2 (2 * i) ++ run (r + 4 * i) 2 1 ++ run (r + 4 * i + 2) 2 1 ++
      run (r + 4 * i + 4) 2 1 ++ run (r + 4 * i + 2 + 4) 2 (2 * j) =
      run r 2 (2 * i + 3 + 2 * j) := by run_fold
  have ep : pairsFlat 4 [r + 4 * i] = run (r + 4 * i) 2 1 ++ run (r + 4 * i + 4) 2 1 := by
    simp [pairsFlat, run]
  rw [← e, ep]
  unfold orun
  rw [List.perm_iff_count]; intro x
  simp only [List.count_append]
  omega

/-! ## The window quad -/

/-- `t6 = 0`: the window quad `{r+1, r+5 ‖ r, r+6}`; `W` starts at `r + 1` -/
theorem window0 {r w a1 a2 a3 k j L M : ℕ} (hw : w = r + 1) (h1 : a1 = r + 2) (h2 : a2 = r + 8)
    (h3 : a3 = w + 8) (hL : L = 4 + 2 * k) (hM : M = 2 + 2 * j) :
    (orun a1 1 ++ orun a2 k ++ vrun a3 j ++ (winLA0 r).map Prod.fst).Perm
      (run r 2 L ++ run w 4 M) := by
  subst hw h1 h2 h3 hL hM
  have eO : run r 2 1 ++ run (r + 2) 2 2 ++ run (r + 6) 2 1 ++ run (r + 8) 2 (2 * k) =
      run r 2 (4 + 2 * k) := by run_fold
  have eV : run (r + 1) 4 2 ++ run (r + 1 + 8) 4 (2 * j) = run (r + 1) 4 (2 + 2 * j) := by
    run_fold
  have eW : (winLA0 r).map Prod.fst = run r 2 1 ++ run (r + 1) 4 2 ++ run (r + 6) 2 1 := by
    simp [winLA0, run, List.range_succ]
  have e1 : orun (r + 2) 1 = run (r + 2) 2 2 := rfl
  rw [← eO, ← eV, eW, e1]
  unfold orun vrun
  rw [List.perm_iff_count]; intro x
  simp only [List.count_append]
  omega

/-- `t6 = 1`: the window quad `{r+3, r+7 ‖ r+4, r+6}`; `W` starts at `r + 3` -/
theorem window1 {r w a1 a2 a3 k j L M : ℕ} (hw : w = r + 3) (h1 : a1 = r) (h2 : a2 = r + 8)
    (h3 : a3 = w + 8) (hL : L = 4 + 2 * k) (hM : M = 2 + 2 * j) :
    (orun a1 1 ++ orun a2 k ++ vrun a3 j ++ (winLA1 r).map Prod.fst).Perm
      (run r 2 L ++ run w 4 M) := by
  have h1' : r = a1 := h1.symm
  subst hw h1' h2 h3 hL hM
  have eO : run r 2 2 ++ run (r + 4) 2 2 ++ run (r + 8) 2 (2 * k) = run r 2 (4 + 2 * k) := by
    run_fold
  have eV : run (r + 3) 4 1 ++ run (r + 7) 4 1 ++ run (r + 3 + 8) 4 (2 * j) =
      run (r + 3) 4 (2 + 2 * j) := by run_fold
  have eW : (winLA1 r).map Prod.fst = run (r + 3) 4 1 ++ run (r + 4) 2 2 ++ run (r + 7) 4 1 := by
    simp [winLA1, run, List.range_succ]
  have e1 : orun r 1 = run r 2 2 := rfl
  rw [← eO, ← eV, eW, e1]
  unfold orun vrun
  rw [List.perm_iff_count]; intro x
  simp only [List.count_append]
  omega

end PowerProducts.TileFrame
