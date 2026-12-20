import Coins.Spec
import LN.LayoutBlocks

/-!
# Coins — the cover: `cover_obl : CoverObl` (agent LF)

For `n ≥ n₀` and `Position (params n)`: the exponents of the blocks, the crumbs and (d = −1)
`p², σ, 2σ` are exactly the frame's exponents (and `2^t` when d = +1).

* generic: `run_append_run` and the tactic `coins_fold` (LA's `run_fold`, `Slide/CoverRuns.lean`),
  `fam_perm` (a family of blocks whose exponents are functions of the index is the concatenation
  of the images), `map_run`, `map_down` (a descending progression is a run), `run_interleave`
  (a run of `2k` members is its dominoes' bottoms and tops), `closure0` (`FC.closure_shed_runs`
  without delivered pairs: domino quads, coins and crumbs are the members of the free runs);
* `Lin`, `lin_of`: every truncated subtraction and division of the layout as a linear equation;
* `oChain`, `vChain`: the two ladders as the segments of the layout;
* `T3_exps`, `T5_exps`, `T6_exps`: the three families as runs;
* `cover_core`, `cover_spec`, `cover_obl`: each lemma is an equation between counts of the same
  runs; `omega` adds them up.
-/

set_option linter.deprecated false

namespace PowerProducts.Coins

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-! ## Generic lemmas -/

/-- two consecutive runs are one run (LA) -/
theorem run_append_run {a b d m k : ℕ} (h : k = 0 ∨ b = a + d * m) :
    run a d m ++ run b d k = run a d (m + k) := by
  rw [run_split, run_congr_start (a := b) (b := a + d * m) h]

/-- fold a left-nested concatenation of consecutive runs into one run; side conditions and the
final length by `omega` (LA's `run_fold`) -/
macro "coins_fold" : tactic =>
  `(tactic| ((repeat rw [run_append_run]) <;> first | omega | (congr 1; omega)))

theorem flatMap_cons_perm {α : Type} (l : List α) (g : α → ℕ) (r : α → List ℕ) :
    (l.flatMap fun i => g i :: r i).Perm (l.map g ++ l.flatMap r) := by
  have e : (l.flatMap fun i => [g i]) = l.map g := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl
  rw [← e]
  exact (flatMap_append_perm l (fun i => [g i]) r).symm

/-- a family whose members list the values of the functions `gs` is the images of `gs` -/
theorem fam_perm {α : Type} (l : List α) : ∀ gs : List (α → ℕ),
    (l.flatMap fun i => gs.map (· i)).Perm (gs.flatMap fun g => l.map g)
  | [] => by simp
  | g :: gs => by
      have h := flatMap_cons_perm l g (fun i => gs.map (· i))
      simp only [List.map_cons, List.flatMap_cons]
      exact h.trans ((fam_perm l gs).append_left _)

theorem map_run {n a d : ℕ} (g : ℕ → ℕ) (h : ∀ i, i < n → g i = a + d * i) :
    (List.range n).map g = run a d n :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

/-- a descending progression is a run -/
theorem map_down (c : ℕ) : ∀ H : ℕ,
    ((List.range H).map fun j => c + 4 * H - 4 - 4 * j).Perm (run c 4 H)
  | 0 => by simp [run]
  | H + 1 => by
      have ih := map_down c H
      have e : ((List.range (H + 1)).map fun j => c + 4 * (H + 1) - 4 - 4 * j) =
          (c + 4 * H) :: (List.range H).map fun j => c + 4 * H - 4 - 4 * j := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ _ (by omega) (List.map_congr_left fun j _ => ?_)
        simp only [Function.comp, Nat.succ_eq_add_one]
        omega
      rw [e, run_succ_right]
      exact (List.Perm.cons _ ih).trans (List.perm_append_singleton _ _).symm

/-- a run of `2k` members: the bottoms and the tops of its dominoes -/
theorem run_interleave (a d k : ℕ) :
    (run a d (2 * k)).Perm (run a (2 * d) k ++ run (a + d) (2 * d) k) := by
  rw [run_dominoes]
  have h := flatMap_cons_perm (domBottoms a d k) (fun x => x) (fun x => [x + d])
  have e1 : (domBottoms a d k).map (fun x => x) = run a (2 * d) k := by
    rw [List.map_id']; rfl
  have e2 : ((domBottoms a d k).flatMap fun x => [x + d]) = run (a + d) (2 * d) k := by
    unfold domBottoms run
    rw [List.flatMap_map]
    induction List.range k with
    | nil => rfl
    | cons i l ih =>
        simp only [List.flatMap_cons, List.map_cons, ih, List.cons_append, List.nil_append]
        congr 1
        ring
  rw [e1, e2] at h
  exact h

/-- **The closure of the free runs** without delivered pairs: the domino quads, the coins and the
crumbs are exactly the members of the free runs. -/
theorem closure0 (Os Vs : List (ℕ × ℕ)) :
    (bexps (pairUp 4 (dom4 Vs) ++ pairUp 2 (left2 Os)) ++ (apO Os).flatMap ap4 ++
      crumbsOf Os Vs 0).Perm (members Os Vs) := by
  have h := closure_shed_runs Os Vs 0
  have e : d4all (apO Os) (dom4 Vs) 0 = dom4 Vs := by simp [d4all, recuts]
  have r : recuts 0 (dom4 Vs).length = 0 := by simp [recuts]
  rw [e, r] at h
  simpa [bexps, pairsFlat] using h

theorem run_zero (a d : ℕ) : run a d 0 = [] := rfl

theorem run_one (a d : ℕ) : run a d 1 = [a] := by simp [run]

theorem run_interleave4 (a k : ℕ) : (run a 4 (2 * k)).Perm (run a 8 k ++ run (a + 4) 8 k) :=
  run_interleave a 4 k

theorem run_interleave2 (a k : ℕ) : (run a 2 (2 * k)).Perm (run a 4 k ++ run (a + 2) 4 k) :=
  run_interleave a 2 k

namespace Params

variable (P : Params)

/-! ## The layout's truncated subtractions and divisions as linear equations -/

structure Lin (P : Params) : Prop where
  dn : P.dn ≤ 1
  a0 : P.a0 = P.σ + 2 * P.dn
  b0 : P.b0 = 2 * P.σ + 4 * P.dn
  E : P.E = P.a0 + P.Δ + 2 * P.T
  om : P.om = P.b0 + P.Δ + 4 * P.T
  de : P.de = P.E + 6 * P.F + P.Δ
  g1 : P.Δ = 2 * P.T + 2 * (P.Δ / 2 - P.T)
  g2 : P.Δ = 8 * P.H + 2 * (P.Δ / 2 - 4 * P.H)
  gv : P.Δ = 8 * P.H + 4 * ((P.Δ - 8 * P.H) / 4)
  l1 : P.top = P.de + 2 * P.F + 2 * ((P.top - (P.de + 2 * P.F)) / 2)
  lv : 2 * P.τ + 4 = P.om + 4 * P.F + 4 * ((2 * P.τ + 4 - (P.om + 4 * P.F)) / 4)
  nO : P.σ + 2 * nO (2 * P.n) = 2 * P.n + 1
  nV : 2 * P.σ + 4 * nV (2 * P.n) = 2 * P.τ + 4
  top0 : P.dn = 0 → P.top = 2 * P.n + 1
  top1 : P.dn = 1 → P.top = P.p ^ 2 ∧
    2 * P.n + 1 = P.p ^ 2 + 2 + 2 * ((P.N + 1 - (P.p ^ 2 + 2)) / 2)

end Params

/-- the linear facts for `params n` with room -/
theorem lin_of (n : ℕ) (hn : 1 ≤ n) (hpos : Position (params n)) : (params n).Lin := by
  have hσ : (params n).σ % 2 = 1 := (sigma_spec (2 * n)).1
  have hτ : (params n).τ % 2 = 1 := (tau_spec (N := 2 * n) (by omega)).1
  have hO : (params n).σ + 2 * nO (2 * (params n).n) = 2 * (params n).n + 1 := by
    show sigma (2 * n) + 2 * nO (2 * n) = 2 * n + 1
    unfold sigma nO; omega
  have hV : 2 * (params n).σ + 4 * nV (2 * (params n).n) = 2 * (params n).τ + 4 := by
    show 2 * sigma (2 * n) + 4 * nV (2 * n) = 2 * tau (2 * n) + 4
    unfold sigma nV tau; omega
  have hdn : (params n).dn ≤ 1 := by
    have := FC.dn_cases n
    show FC.dn n ≤ 1
    omega
  obtain ⟨I1, I2, I3, T1, sq⟩ := hpos
  generalize params n = P at *
  have ha0 : P.a0 = P.σ + 2 * P.dn := rfl
  have hb0 : P.b0 = 2 * P.a0 := rfl
  have hΔ : P.Δ = 4 * ((P.T + 1) / 2) := rfl
  have hE : P.E = P.a0 + P.Δ + 2 * P.T := rfl
  have hom : P.om = P.b0 + P.Δ + 4 * P.T := rfl
  have hde : P.de = P.E + 6 * P.F + P.Δ := rfl
  have hN : P.N = 2 * P.n := rfl
  have htop : P.top = if P.dn = 1 then P.p ^ 2 else P.N + 1 := rfl
  rcases (by omega : P.dn = 0 ∨ P.dn = 1) with hd | hd
  · rw [if_neg (by omega)] at htop
    exact ⟨hdn, ha0, by omega, hE, hom, hde, by omega, by omega, by omega, by omega, by omega,
      hO, hV, fun _ => by omega, fun h => by omega⟩
  · obtain ⟨p1, -, -, p4⟩ := sq hd
    have hp2 : P.p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, p1]
    rw [if_pos hd] at htop
    exact ⟨hdn, ha0, by omega, hE, hom, hde, by omega, by omega, by omega, by omega, by omega,
      hO, hV, fun h => by omega, fun _ => ⟨htop, by omega⟩⟩

namespace Params

variable (P : Params)

/-! ## The two ladders as the segments of the layout -/

theorem oChain (L : P.Lin) : run P.σ 2 (nO (2 * P.n)) =
    run P.σ 2 P.dn ++ run P.a0 2 P.T ++ run (P.a0 + 2 * P.T) 2 (P.Δ / 2 - P.T) ++
    run (P.a0 + P.Δ) 2 P.T ++ run P.E 2 P.F ++ run (P.E + 2 * P.F) 2 P.F ++
    run (P.E + 4 * P.F) 2 P.F ++ run (P.E + 6 * P.F) 2 (P.Δ / 2 - 4 * P.H) ++
    run (P.de - 8 * P.H) 2 (2 * P.H) ++ run (P.de - 4 * P.H) 2 (2 * P.H) ++ run P.de 2 P.F ++
    run (P.de + 2 * P.F) 2 ((P.top - (P.de + 2 * P.F)) / 2) ++ run (P.p ^ 2) 2 P.dn ++
    run (P.p ^ 2 + 2) 2 (if P.dn = 1 then (P.N + 1 - (P.p ^ 2 + 2)) / 2 else 0) := by
  have e8 : P.de - 8 * P.H + 8 * P.H = P.de := by have := L.de; have := L.g2; omega
  have e4 : P.de - 4 * P.H + 4 * P.H = P.de := by omega
  obtain ⟨hdn, a0, -, E, -, de, g1, g2, -, l1, -, hO, -, top0, top1⟩ := L
  generalize P.de - 8 * P.H = c8 at *
  generalize P.de - 4 * P.H = c4 at *
  generalize P.Δ / 2 - P.T = v1 at *
  generalize P.Δ / 2 - 4 * P.H = v2 at *
  generalize (P.top - (P.de + 2 * P.F)) / 2 = v4 at *
  generalize nO (2 * P.n) = no at *
  rcases (by omega : P.dn = 0 ∨ P.dn = 1) with hd | hd
  · have ht := top0 hd
    rw [if_neg (by omega)]
    clear top0 top1
    generalize P.p ^ 2 = q at *
    symm
    coins_fold
  · obtain ⟨ht, hl2⟩ := top1 hd
    rw [if_pos hd]
    clear top0 top1
    generalize (P.N + 1 - (P.p ^ 2 + 2)) / 2 = v6 at *
    generalize P.p ^ 2 = q at *
    symm
    coins_fold

theorem vChain (L : P.Lin) : run (2 * P.σ) 4 (nV (2 * P.n)) =
    run (2 * P.σ) 4 P.dn ++ run P.b0 4 (2 * P.H) ++
    run (P.b0 + 8 * P.H) 4 ((P.Δ - 8 * P.H) / 4) ++ run (P.b0 + P.Δ) 4 P.T ++ run P.om 4 P.F ++
    run (P.om + 4 * P.F) 4 ((2 * P.τ + 4 - (P.om + 4 * P.F)) / 4) := by
  obtain ⟨hdn, -, b0, -, om, -, -, -, gv, -, lv, -, hV, -, -⟩ := L
  generalize (P.Δ - 8 * P.H) / 4 = v3 at *
  generalize (2 * P.τ + 4 - (P.om + 4 * P.F)) / 4 = v5 at *
  generalize nV (2 * P.n) = nv at *
  symm
  coins_fold

/-! ## The three families as runs -/

theorem T3_exps : (bexps P.T3).Perm
    (run P.a0 2 P.T ++ run (P.b0 + P.Δ) 4 P.T ++ run (P.a0 + P.Δ) 2 P.T) := by
  have e : (bexps P.T3).Perm ((List.range P.T).flatMap fun i =>
      [P.x, fun i => P.x i + P.y i, P.y].map (· i)) := by
    unfold bexps T3
    rw [List.flatMap_map]
    refine List.Perm.flatMap_left _ fun i _ => ?_
    unfold triS
    split_ifs
    · show [P.y i + P.x i, P.x i, P.y i].Perm [P.x i, P.x i + P.y i, P.y i]
      rw [Nat.add_comm (P.y i)]
      exact List.Perm.swap _ _ _
    · exact List.Perm.refl _
  refine e.trans ((fam_perm _ _).trans (List.Perm.of_eq ?_))
  have r2 : ((List.range P.T).map fun i => P.x i + P.y i) = run (P.b0 + P.Δ) 4 P.T :=
    map_run _ fun i _ => by simp only [x, y, b0]; omega
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, r2]
  rfl

theorem T5_exps : (bexps P.T5).Perm
    (run P.E 2 P.F ++ run P.de 2 P.F ++ run (P.E + 2 * P.F) 2 P.F ++ run P.om 4 P.F ++
      run (P.E + 4 * P.F) 2 P.F) := by
  have e : bexps P.T5 = (List.range P.F).flatMap fun i =>
      [fun i => P.E + 2 * i, fun i => P.de + 2 * i, fun i => P.E + 2 * P.F + 2 * i,
        fun i => P.om + 4 * i, fun i => P.E + 4 * P.F + 2 * i].map (· i) := by
    unfold bexps T5
    rw [List.flatMap_map]
    rfl
  rw [e]
  refine (fam_perm _ _).trans (List.Perm.of_eq ?_)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

theorem T6_exps (h8 : 8 * P.H ≤ P.de) : (bexps P.T6).Perm
    (run P.b0 4 (2 * P.H) ++ run (P.de - 4 * P.H) 2 (2 * P.H) ++
      run (P.de - 8 * P.H) 2 (2 * P.H)) := by
  have e : bexps P.T6 = (List.range P.H).flatMap fun j =>
      [fun j => P.b0 + 8 * j, fun j => P.b0 + 8 * j + 4, fun j => P.de - 4 - 4 * j + 2,
        fun j => P.de - 4 - 4 * j, fun j => P.de - 4 - 4 * P.H - 4 * j + 2,
        fun j => P.de - 4 - 4 * P.H - 4 * j].map (· j) := by
    unfold bexps T6
    rw [List.flatMap_map]
    rfl
  have m1 : ((List.range P.H).map fun j => P.b0 + 8 * j + 4) = run (P.b0 + 4) 8 P.H :=
    map_run _ fun i _ => by omega
  have m2 : ((List.range P.H).map fun j => P.de - 4 - 4 * j + 2).Perm
      (run (P.de - 4 * P.H + 2) 4 P.H) := by
    refine List.Perm.trans (List.Perm.of_eq ?_) (map_down _ P.H)
    exact List.map_congr_left fun j hj => by have := List.mem_range.1 hj; omega
  have m3 : ((List.range P.H).map fun j => P.de - 4 - 4 * j).Perm (run (P.de - 4 * P.H) 4 P.H) := by
    refine List.Perm.trans (List.Perm.of_eq ?_) (map_down _ P.H)
    exact List.map_congr_left fun j hj => by have := List.mem_range.1 hj; omega
  have m4 : ((List.range P.H).map fun j => P.de - 4 - 4 * P.H - 4 * j + 2).Perm
      (run (P.de - 8 * P.H + 2) 4 P.H) := by
    refine List.Perm.trans (List.Perm.of_eq ?_) (map_down _ P.H)
    exact List.map_congr_left fun j hj => by have := List.mem_range.1 hj; omega
  have m5 : ((List.range P.H).map fun j => P.de - 4 - 4 * P.H - 4 * j).Perm
      (run (P.de - 8 * P.H) 4 P.H) := by
    refine List.Perm.trans (List.Perm.of_eq ?_) (map_down _ P.H)
    exact List.map_congr_left fun j hj => by have := List.mem_range.1 hj; omega
  have m0 : ((List.range P.H).map fun j => P.b0 + 8 * j) = run P.b0 8 P.H := rfl
  have i1 := run_interleave4 P.b0 P.H
  have i2 := run_interleave2 (P.de - 4 * P.H) P.H
  have i3 := run_interleave2 (P.de - 8 * P.H) P.H
  have f := fam_perm (List.range P.H)
    [fun j => P.b0 + 8 * j, fun j => P.b0 + 8 * j + 4, fun j => P.de - 4 - 4 * j + 2,
      fun j => P.de - 4 - 4 * j, fun j => P.de - 4 - 4 * P.H - 4 * j + 2,
      fun j => P.de - 4 - 4 * P.H - 4 * j]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, m0, m1] at f
  rw [e, List.perm_iff_count]
  intro z
  have c0 := f.count_eq z
  have c2 := m2.count_eq z
  have c3 := m3.count_eq z
  have c4 := m4.count_eq z
  have c5 := m5.count_eq z
  have d1 := i1.count_eq z
  have d2 := i2.count_eq z
  have d3 := i3.count_eq z
  simp only [List.count_append] at c0 d1 d2 d3 ⊢
  omega

/-! ## The free runs -/

theorem members_eq (hd : P.dn = 0 ∨ P.dn = 1) : members P.Os P.Vs =
    run (P.a0 + 2 * P.T) 2 (P.Δ / 2 - P.T) ++ run (P.E + 6 * P.F) 2 (P.Δ / 2 - 4 * P.H) ++
    run (P.de + 2 * P.F) 2 ((P.top - (P.de + 2 * P.F)) / 2) ++
    run (P.p ^ 2 + 2) 2 (if P.dn = 1 then (P.N + 1 - (P.p ^ 2 + 2)) / 2 else 0) ++
    run (P.b0 + 8 * P.H) 4 ((P.Δ - 8 * P.H) / 4) ++
    run (P.om + 4 * P.F) 4 ((2 * P.τ + 4 - (P.om + 4 * P.F)) / 4) := by
  unfold members Os Vs
  rcases hd with hd | hd <;> simp [hd, run_zero]

/-! ## The cover -/

/-- **The exponents are the two ladders.** -/
theorem cover_core (L : P.Lin) (h8 : 8 * P.H ≤ P.de) :
    (bexps P.T3 ++ bexps P.T5 ++ bexps P.T6 ++ bexps P.dquads ++ bexps P.Qa ++
      crumbsOf P.Os P.Vs 0 ++ run P.σ 2 P.dn ++ run (2 * P.σ) 4 P.dn ++
      run (P.p ^ 2) 2 P.dn).Perm
    (run P.σ 2 (nO (2 * P.n)) ++ run (2 * P.σ) 4 (nV (2 * P.n))) := by
  have hd : P.dn = 0 ∨ P.dn = 1 := by have := L.dn; omega
  have eQ : bexps P.Qa = (apO P.Os).flatMap ap4 := (apBlocks_spec P.bank).2.2
  have eb : bexps P.dquads = bexps (pairUp 4 (dom4 P.Vs) ++ pairUp 2 (left2 P.Os)) := rfl
  rw [P.oChain L, P.vChain L, eQ, eb, List.perm_iff_count]
  intro z
  have c3 := P.T3_exps.count_eq z
  have c5 := P.T5_exps.count_eq z
  have c6 := (P.T6_exps h8).count_eq z
  have cf := (closure0 P.Os P.Vs).count_eq z
  rw [P.members_eq hd] at cf
  simp only [List.count_append] at c3 c5 c6 cf ⊢
  omega

end Params

/-- **`CoverSpec`** for `n ≥ n₀` with room. -/
theorem cover_spec (n : ℕ) (hn : n₀ ≤ n) (hpos : Position (params n)) : CoverSpec (params n) := by
  have hn1 : 1 ≤ n := by unfold n₀ at hn; omega
  have L := lin_of n hn1 hpos
  have h8 : 8 * (params n).H ≤ (params n).de := by
    have := hpos.I3; have := L.de; omega
  have core := (params n).cover_core L h8
  have hch := frameExps_perm_chains (2 * n)
  have hv : vzero (2 * n) = 2 * (params n).σ := by
    show vzero (2 * n) = 2 * sigma (2 * n)
    unfold vzero sigma; omega
  have es : sigma (2 * n) = (params n).σ := rfl
  have hcr : (params n).cr.Perm (params n).crRaw := List.mergeSort_perm _ _
  have eraw : (params n).crRaw = crumbsOf (params n).Os (params n).Vs 0 ++
      (if FC.up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) := rfl
  have edn : (params n).dn = FC.dn n := rfl
  have en : (params n).n = n := rfl
  have eL : ((params n).T3 ++ (params n).T5 ++ (params n).T6 ++ (params n).Q).flatMap
      (List.map Prod.fst) = bexps (params n).T3 ++ bexps (params n).T5 ++ bexps (params n).T6 ++
        bexps (params n).dquads ++ bexps (params n).Qa := by
    simp [bexps, Params.Q, List.flatMap_append, List.append_assoc]
  unfold CoverSpec
  rw [eL, en, List.perm_iff_count]
  rw [hv, es] at hch
  rw [eraw] at hcr
  rw [edn, en] at core
  intro z
  have c1 := core.count_eq z
  have c2 := hch.count_eq z
  have c3 := hcr.count_eq z
  rcases FC.dn_cases n with hd | hd <;> rcases FC.up_cases n with hu | hu <;>
    simp only [hd, hu, run_one, run_zero, if_true, if_false, zero_ne_one, List.count_append,
      List.count_cons, List.count_nil] at c1 c2 c3 ⊢ <;> omega

/-- **`CoverObl`.** -/
theorem cover_obl : CoverObl := cover_spec

end PowerProducts.Coins
