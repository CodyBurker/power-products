import Free6.Main
import Slide.Cover

/-!
# `CoverObl6` (agent LF; modelled on LA's `Slide/CoverCore.lean`, `Slide/Cover.lean`)

`cover_obl6 : CoverObl6`, i.e. `∀ n ≥ n₀, PositionSpec6 n → ParitySpec6 n → CoverSpec6 n`.

For arbitrary `P` with LA's `Params.Base P` (chain ends of the board, `n ≥ 4096`, `p²` odd and
`≤ n`), `Position6 P` and `Parity6 P`:

* `Lin6 P`, `lin6_of`: every truncated subtraction and division of the layout as an honest
  linear equation (the analogue of LA's `Params.Lin`, without `t6`, `y0`, R2, R3);
* `oChain6`, `vChain6`: the two chains are, as lists, the blocks of the layout table of
  `Free6/Layout.lean` (O: 14 blocks instead of 16; V: 8 instead of 9);
* `switch_exps`, `aRest_exps`, `T5_exps'`: the families as runs (the C-run: LA's
  `Params.cRun_exps`); the sixes are not a family any more: `T6_exps` (`Free6/Balance.lean`)
  says they are `H` pairs of difference 4 and `H` AP blocks, which `closure6` hands out;
* `r1_exps` (the hole), `window_e`, `window_o`, `r23w_exps` (the window quad cuts R23 in the
  middle), `free_exps`: the pairs of the fives, **the sixes**, the quads and the hole `p²` are
  exactly the free runs R1, R23, the domino, R4 and W;
* `cover_core`: all exponents are the two chains (each lemma is an equation between counts of
  the same runs; `omega` adds them up);
* `cover_of_exps'`: LN's reduction of `hnum` to exponents, for an arbitrary list of exponents;
  `extras_perm`, `sqs_perm` (the 1-triple, `z`, the square) are LA's, reused.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

/-! ## The window quad in the middle of a run -/

/-- `q` even: the window quad `{u+1, u+5 ‖ u, u+6}` (`winLA0 u`) at domino `i` of the O-run;
the domino `{u+2, u+4}` is left over; `W` starts at `u + 1` -/
theorem window_e {r u w a1 a2 a3 i k j L M : ℕ} (hu : u = r + 4 * i) (hw : w = u + 1)
    (h1 : a1 = u + 2) (h2 : a2 = u + 8) (h3 : a3 = w + 8) (hL : L = 2 * i + 4 + 2 * k)
    (hM : M = 2 + 2 * j) :
    (orun r i ++ orun a1 1 ++ orun a2 k ++ vrun a3 j ++ (winLA0 u).map Prod.fst).Perm
      (run r 2 L ++ run w 4 M) := by
  have h0 := window0 (r := u) (w := w) (a1 := a1) (a2 := a2) (a3 := a3) (k := k) (j := j)
    (L := 4 + 2 * k) (M := M) hw h1 h2 h3 rfl hM
  have e : run r 2 (2 * i) ++ run u 2 (4 + 2 * k) = run r 2 L := by run_fold
  have e1 : orun r i = run r 2 (2 * i) := rfl
  rw [← e, e1, List.perm_iff_count]
  intro x
  have c := h0.count_eq x
  simp only [List.count_append] at c ⊢
  omega

/-- `q` odd: the window quad `{u+3, u+7 ‖ u+4, u+6}` (`winLA1 u`) takes the domino `i + 1` of the
O-run; `W` starts at `u + 3` -/
theorem window_o {r u w a2 a3 i k j L M : ℕ} (hu : u = r + 4 * i) (hw : w = u + 3)
    (h2 : a2 = u + 8) (h3 : a3 = w + 8) (hL : L = 2 * i + 4 + 2 * k) (hM : M = 2 + 2 * j) :
    (orun r (i + 1) ++ orun a2 k ++ vrun a3 j ++ (winLA1 u).map Prod.fst).Perm
      (run r 2 L ++ run w 4 M) := by
  have h0 := window1 (r := u) (w := w) (a1 := u) (a2 := a2) (a3 := a3) (k := k) (j := j)
    (L := 4 + 2 * k) (M := M) hw rfl h2 h3 rfl hM
  have e : run r 2 (2 * i) ++ run u 2 (4 + 2 * k) = run r 2 L := by run_fold
  have e1 : orun r (i + 1) = run r 2 (2 * i) ++ orun u 1 := by
    unfold orun
    rw [show 2 * (i + 1) = 2 * i + 2 * 1 by ring, run_split, hu]
    congr 2; ring
  rw [← e, e1, List.perm_iff_count]
  intro x
  have c := h0.count_eq x
  simp only [List.count_append] at c ⊢
  omega

/-! ## The linear facts -/

/-- the layout as honest linear equations (all quantities are atoms) -/
structure Lin6 (P : Params) : Prop where
  hO : P.σ + 2 * nO (2 * P.n) = 2 * P.n + 1
  hV : 2 * P.σ + 4 * nV (2 * P.n) = 2 * P.τ + 4
  hn : 4096 ≤ P.n
  hσ3 : 3 ≤ P.σ
  hτn : P.τ + P.ι ≤ P.n
  hnτ : P.n ≤ P.τ + 1
  hε : P.ε ≤ 1
  hι : P.ι ≤ 1
  hθ : P.θ ≤ 1
  hzv : P.zv ≤ 1
  hh : P.h ≤ 1
  hF : P.F + 1 ≤ P.a
  hc : P.c + (P.m + P.ε + P.h + P.ι) = P.S
  ha : P.a + P.ι + P.c = P.m
  hS : P.σ + 2 * P.S = P.τ + 2
  hb : P.bLow + 2 = 3 * P.σ + 2 * P.a
  hr23 : r23Start P + 2 * r23Len P = P.bLow
  hq : r23Start P + 2 * q P + 1 = P.x0
  hroom : q P + 4 ≤ r23Len P
  hr4 : P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1
  hw : wLen P + P.zv = P.c + P.h + P.ι
  hw' : 2 ≤ wLen P
  hz : P.wStart + 4 * P.wLen = P.x0 + 4 * wLen P
  dx0 : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε
  dcS0 : P.cS0 = P.σ + 2 * P.a + 2 * P.ε
  dcB0 : P.cB0 = P.τ + 2 + 2 * P.h
  dsF : P.sF = P.σ + 2 * P.F
  dvF : P.vF + 4 * P.F + 4 = 2 * P.σ + 4 * P.a
  dr1S : P.r1Start = P.cS0 + 2 * P.c
  dr1L : P.r1Len = P.c + 2 * P.h + 2 * P.ι
  dr23S : r23Start P = P.cB0 + 2 * P.c
  ddom : P.domStart + 2 * P.F = P.bLow + 2 * P.a
  dr4S : P.r4Start = 3 * P.σ + 4 * P.a + 2
  de : P.e = P.σ + 2 * P.a

variable (P : Params)

theorem lin6_of (B : P.Base) (hpos : Position6 P) : Lin6 P := by
  obtain ⟨hσ, hτ, hn, -, -⟩ := B
  have hst : P.σ % 2 = 1 ∧ P.τ % 2 = 1 ∧ P.σ ≤ P.τ ∧ 3 ≤ P.σ ∧ P.τ ≤ P.n ∧ P.n ≤ P.τ + 1 ∧
      (P.n % 2 = 0 → P.τ + 1 = P.n) := by
    rw [hσ, hτ]; unfold sigma tau; omega
  obtain ⟨hσ1, hτ1, hστ, hσ3, hτn, hnτ, hτe⟩ := hst
  have hO : P.σ + 2 * nO (2 * P.n) = 2 * P.n + 1 := by rw [hσ]; exact sigma_add_nO _
  have hV : 2 * P.σ + 4 * nV (2 * P.n) = 2 * P.τ + 4 := by
    rw [hσ, hτ]; exact sigma_add_nV _ (by omega)
  have hε : P.ε ≤ 1 := by unfold Params.ε; split_ifs <;> omega
  have hι : P.ι ≤ 1 := by unfold Params.ι; split_ifs <;> omega
  have hιn : P.ι = 1 → P.n % 2 = 0 := by
    intro h; unfold Params.ι at h; split_ifs at h; omega
  have hθ : P.θ ≤ 1 := by unfold Params.θ; split_ifs <;> omega
  have hzv : P.zv ≤ 1 := by unfold Params.zv; split_ifs <;> omega
  have hh : P.h ≤ 1 := by unfold Params.h; omega
  have hF := hpos.F_lt_a
  have hc : P.c + (P.m + P.ε + P.h + P.ι) = P.S := by
    have := hpos.c_pos; unfold Params.c at this ⊢; omega
  have ha : P.a + P.ι + P.c = P.m := by
    have := hpos.F_lt_a; unfold Params.a at this ⊢; omega
  have hS : P.σ + 2 * P.S = P.τ + 2 := by unfold Params.S; omega
  have dx0 : P.x0 = 2 * P.σ + 4 * P.a + 4 * P.ε := rfl
  have dcS0 : P.cS0 = P.σ + 2 * P.a + 2 * P.ε := rfl
  have dcB0 : P.cB0 = P.τ + 2 + 2 * P.h := rfl
  have dsF : P.sF = P.σ + 2 * P.F := rfl
  have dvF0 : P.vF = 2 * P.σ + 4 * (P.a - P.F - 1) := rfl
  have dr1S : P.r1Start = P.cS0 + 2 * P.c := rfl
  have dr1L : P.r1Len = P.c + 2 * P.h + 2 * P.ι := rfl
  have dr23S : r23Start P = P.cB0 + 2 * P.c := rfl
  have ddom0 : P.domStart = P.bLow + 2 * (P.a - P.F) := rfl
  have dr4S : P.r4Start = 3 * P.σ + 4 * P.a + 2 := rfl
  have de : P.e = P.σ + 2 * P.a := rfl
  have hb : P.bLow + 2 = 3 * P.σ + 2 * P.a := by unfold Params.bLow; omega
  have h23 := hpos.r23
  have hrm := hpos.room
  have hr23 : r23Start P + 2 * r23Len P = P.bLow := by unfold r23Len; omega
  have hq : r23Start P + 2 * q P + 1 = P.x0 := by unfold q; omega
  have hr4 : P.r4Start + 2 * P.r4Len + 2 * P.θ = 2 * P.n + 1 := by
    have := hpos.r4; unfold Params.r4Len; omega
  have hpw := hpos.w
  have hw : wLen P + P.zv = P.c + P.h + P.ι := by unfold wLen; omega
  have hz : P.wStart + 4 * P.wLen = P.x0 + 4 * wLen P := by
    unfold Params.wStart Params.wLen wLen; omega
  exact
    { hO := hO, hV := hV, hn := hn, hσ3 := hσ3, hτn := by omega, hnτ := hnτ, hε := hε, hι := hι,
      hθ := hθ, hzv := hzv, hh := hh, hF := hF, hc := hc, ha := ha, hS := hS, hb := hb,
      hr23 := hr23, hq := hq, hroom := by omega, hr4 := hr4, hw := hw, hw' := by omega,
      hz := hz, dx0 := dx0, dcS0 := dcS0, dcB0 := dcB0, dsF := dsF, dvF := by omega,
      dr1S := dr1S, dr1L := dr1L, dr23S := dr23S, ddom := by omega, dr4S := dr4S, de := de }

/-- the square lies in R1: its offset is honest and smaller than `|R1|` -/
theorem hole_facts (B : P.Base) (L : Lin6 P) (hpos : Position6 P) (hε : P.ε = 1) :
    P.sq = P.r1Start + 2 * P.holeOff ∧ P.holeOff < P.r1Len := by
  obtain ⟨hσ, hτ, hn, hsq1, hsq2⟩ := B
  have h1 := hpos.sq hε
  have hst : P.σ % 2 = 1 ∧ P.τ % 2 = 1 := by
    rw [hσ, hτ]; unfold sigma tau; omega
  have hd : P.holeOff = (P.sq - P.r1Start) / 2 := rfl
  cases L
  omega

/-! ## The chains as the blocks of the layout table -/

theorem oChain6 (L : Lin6 P) : run P.σ 2 (nO (2 * P.n)) =
    run P.σ 2 P.F ++ run P.sF 2 1 ++ run (P.σ + 2 * P.F + 2) 2 (P.a - P.F - 1) ++
    run P.e 2 P.ε ++ run P.cS0 2 P.c ++ run P.r1Start 2 P.r1Len ++ run P.cB0 2 P.c ++
    run (r23Start P) 2 (r23Len P) ++
    run P.bLow 2 (P.a - P.F - 1) ++ run (P.sF + P.vF) 2 1 ++ run P.domStart 2 2 ++
    run (P.domStart + 4) 2 P.F ++ run P.r4Start 2 P.r4Len ++ run (2 * P.n - 1) 2 P.θ := by
  cases L
  symm
  run_fold

theorem vChain6 (L : Lin6 P) : run (2 * P.σ) 4 (nV (2 * P.n)) =
    run (2 * P.σ) 4 (P.a - P.F - 1) ++ run P.vF 4 1 ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.F ++
    run (2 * P.e) 4 P.ε ++ run P.x0 4 (wLen P) ++ run (P.x0 + 4 * wLen P) 4 P.zv ++
    run (P.cS0 + P.cB0) 4 P.c ++ run (2 * P.n - 2) 4 P.ι := by
  cases L
  symm
  run_fold

/-! ## The families -/

theorem switch_exps : ((switch P).map Prod.fst).Perm
    (run P.sF 2 1 ++ run (P.sF + P.vF) 2 1 ++ run P.vF 4 1) := by
  have e : run P.sF 2 1 ++ run (P.sF + P.vF) 2 1 ++ run P.vF 4 1 =
      [P.sF, P.sF + P.vF, P.vF] := by simp [run]
  rw [e]
  unfold switch
  split_ifs
  · exact List.Perm.refl _
  · exact List.perm_append_comm (l₁ := [P.sF + P.vF, P.vF]) (l₂ := [P.sF])

theorem aRest_exps (L : Lin6 P) : (bexps P.aRest).Perm
    (run (P.σ + 2 * P.F + 2) 2 (P.a - P.F - 1) ++ run (2 * P.σ) 4 (P.a - P.F - 1) ++
      run P.bLow 2 (P.a - P.F - 1)) := by
  have h := aTriples_exps (P.σ + 2 * P.F + 2) (2 * P.σ) (P.a - P.F - 1)
  have e : run (P.σ + 2 * P.F + 2 + 2 * P.σ + 2 * (P.a - P.F - 1 - 1)) 2 (P.a - P.F - 1) =
      run P.bLow 2 (P.a - P.F - 1) := run_congr_start (by cases L; omega)
  rw [e] at h
  exact h

theorem T5_exps' (L : Lin6 P) (hpos : Position6 P) (hpar : Parity6 P) : (bexps (T5 P)).Perm
    (run P.σ 2 P.F ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.F ++ run (P.domStart + 4) 2 P.F ++
      pairsFlat 4 (fivePairs P)) := by
  have h := T5_exps P
  rw [length_fivePairs P hpos hpar] at h
  have e : run (P.σ + (2 * P.σ + 4 * (P.a - P.F)) + 2 * (P.F - 1) + 4) 2 P.F =
      run (P.domStart + 4) 2 P.F := run_congr_start (by cases L; omega)
  rw [e] at h
  exact h

/-- the sixes: `H` pairs of difference 4 and `H` AP blocks -/
theorem T6_exps' (hpos : Position6 P) (hpar : Parity6 P) :
    (bexps (T6 P)).Perm (pairsFlat 4 (sixPairs P) ++ (sixBlocks P).flatMap ap4) :=
  T6_exps P (by rw [length_sixPairs P hpos hpar, length_sixBlocks P hpos])

/-! ## The closure: the free runs -/

theorem r23Pieces_sum (L : Lin6 P) : ((r23Pieces P).map Prod.snd).sum + win P = r23Len P / 2 := by
  have h1 := L.hroom
  have hw : win P = oDom0 P % 2 := rfl
  unfold r23Pieces
  split_ifs <;> simp <;> omega

/-- the number of O-dominoes after the window quad is even -/
theorem even_Os (L : Lin6 P) : Even ((Os P).map Prod.snd).sum := by
  have e : ((Os P).map Prod.snd).sum = (P.r1Pieces.map Prod.snd).sum +
      ((r23Pieces P).map Prod.snd).sum + 1 + P.r4Len / 2 := by
    simp only [Os, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have e3 := r23Pieces_sum P L
  have hw : win P = oDom0 P % 2 := rfl
  have ho : oDom0 P = (P.r1Pieces.map Prod.snd).sum + r23Len P / 2 + 1 + P.r4Len / 2 := rfl
  rw [Nat.even_iff, e]
  omega

/-- the number of ready-made pairs has the parity of `F + H` -/
theorem even_pairs (hpos : Position6 P) (hpar : Parity6 P) :
    Even ((pairs4 P).length + (P.F + P.H)) :=
  Nat.even_iff.2 (pairs4_parity P hpos hpar)

theorem Os_exps : (Os P).flatMap (fun r => orun r.1 r.2) =
    P.r1Pieces.flatMap (fun r => orun r.1 r.2) ++ (r23Pieces P).flatMap (fun r => orun r.1 r.2) ++
      orun P.domStart 1 ++ orun P.r4Start (P.r4Len / 2) := by
  simp only [Os, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- R1 is its even pieces, the hole pair and the hole -/
theorem r1_exps (B : P.Base) (L : Lin6 P) (hpos : Position6 P) (hpar : Parity6 P) :
    (P.r1Pieces.flatMap (fun r => orun r.1 r.2) ++ pairsFlat 4 P.holePairs ++
      run P.sq 2 P.ε).Perm (run P.r1Start 2 P.r1Len) := by
  have hr1 := hpar.r1
  have hε01 := L.hε
  rcases Nat.eq_zero_or_pos P.ε with hε | hε
  · have e1 : P.r1Pieces = [(P.r1Start, P.r1Len / 2)] := by
      unfold Params.r1Pieces; rw [if_neg (show ¬ P.ε = 1 by omega)]
    have e2 : P.holePairs = [] := by
      unfold Params.holePairs; rw [if_neg (show ¬ (P.ε = 1 ∧ P.holeOff % 2 = 1) by omega)]
    have e3 : orun P.r1Start (P.r1Len / 2) = run P.r1Start 2 P.r1Len :=
      orun_eq_run (by omega)
    rw [e1, e2, hε]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pairsFlat, run_zero]
    exact List.Perm.of_eq e3
  · have hε1 : P.ε = 1 := by omega
    obtain ⟨hs, hlt⟩ := hole_facts P B L hpos hε1
    have e1 : P.r1Pieces = [(P.r1Start, P.holeOff / 2),
        (P.sq + 2 + 2 * (P.holeOff % 2), (P.r1Len - 1 - P.holeOff) / 2)] := by
      unfold Params.r1Pieces; rw [if_pos hε1]
    rcases Nat.mod_two_eq_zero_or_one P.holeOff with ho | ho
    · have e2 : P.holePairs = [] := by
        unfold Params.holePairs; rw [if_neg (show ¬ (P.ε = 1 ∧ P.holeOff % 2 = 1) by omega)]
      rw [e1, e2, hε1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hole_even (by omega) (by omega) (by omega)
    · have e2 : P.holePairs = [P.sq - 2] := by
        unfold Params.holePairs; rw [if_pos ⟨hε1, ho⟩]
      rw [e1, e2, hε1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hole_odd (by omega) (by omega) (by omega) (by omega)

/-- R23 and W are their even pieces and the window quad -/
theorem r23w_exps (L : Lin6 P) (hpar : Parity6 P) :
    ((r23Pieces P).flatMap (fun r => orun r.1 r.2) ++
      (wPieces P).flatMap (fun r => vrun r.1 r.2) ++
      bexps (if win P = 1 then [windowBlock P] else [])).Perm
      (run (r23Start P) 2 (r23Len P) ++ run P.x0 4 (wLen P)) := by
  have h3 := hpar.r23
  have hw := hpar.w
  have l1 := L.hq; have l2 := L.hroom; have l3 := L.hw'
  by_cases hwin : win P = 1
  · have e2 : wPieces P = [(P.x0 + 8, wLen P / 2 - 1)] := by
      unfold wPieces; rw [if_pos hwin]
    by_cases hq : q P % 2 = 0
    · have e1 : r23Pieces P = [(r23Start P, q P / 2), (P.x0 + 1, 1),
          (P.x0 + 7, r23Len P / 2 - q P / 2 - 2)] := by
        unfold r23Pieces; rw [if_pos hwin, if_pos hq]
      have e3 : windowBlock P = winLA0 (P.x0 - 1) := by unfold windowBlock; rw [if_pos hq]
      have key := window_e (r := r23Start P) (u := P.x0 - 1) (w := P.x0) (a1 := P.x0 + 1)
        (a2 := P.x0 + 7) (a3 := P.x0 + 8) (i := q P / 2) (k := r23Len P / 2 - q P / 2 - 2)
        (j := wLen P / 2 - 1) (L := r23Len P) (M := wLen P)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [e1, e2, e3, if_pos hwin, List.perm_iff_count]
      intro x
      have c := key.count_eq x
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bexps,
        List.count_append] at c ⊢
      omega
    · have e1 : r23Pieces P = [(r23Start P, (q P + 1) / 2),
          (P.x0 + 5, r23Len P / 2 - (q P + 1) / 2 - 1)] := by
        unfold r23Pieces; rw [if_pos hwin, if_neg hq]
      have e3 : windowBlock P = winLA1 (P.x0 - 3) := by unfold windowBlock; rw [if_neg hq]
      have key := window_o (r := r23Start P) (u := P.x0 - 3) (w := P.x0)
        (a2 := P.x0 + 5) (a3 := P.x0 + 8) (i := q P / 2) (k := r23Len P / 2 - (q P + 1) / 2 - 1)
        (j := wLen P / 2 - 1) (L := r23Len P) (M := wLen P)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have ei : (q P + 1) / 2 = q P / 2 + 1 := by omega
      rw [e1, e2, e3, if_pos hwin, ei, List.perm_iff_count]
      intro x
      have c := key.count_eq x
      rw [ei] at c
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bexps,
        List.count_append] at c ⊢
      omega
  · have e1 : r23Pieces P = [(r23Start P, r23Len P / 2)] := by
      unfold r23Pieces; rw [if_neg hwin]
    have e2 : wPieces P = [(P.x0, wLen P / 2)] := by unfold wPieces; rw [if_neg hwin]
    have e3 : orun (r23Start P) (r23Len P / 2) ++ vrun P.x0 (wLen P / 2) =
        run (r23Start P) 2 (r23Len P) ++ run P.x0 4 (wLen P) := by
      rw [orun_eq_run h3, vrun_eq_run hw]
    rw [e1, e2, if_neg hwin]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bexps]
    exact List.Perm.of_eq e3

/-- **The free runs.** The pairs of the fives, the sixes, all quads and the hole are exactly R1,
R23, the domino, R4 and W. -/
theorem free_exps (B : P.Base) (L : Lin6 P) (hpos : Position6 P) (hpar : Parity6 P) :
    (pairsFlat 4 (fivePairs P) ++ bexps (T6 P) ++ bexps (Q P) ++ run P.sq 2 P.ε).Perm
      (run P.r1Start 2 P.r1Len ++ run (r23Start P) 2 (r23Len P) ++
        run P.domStart 2 2 ++ run P.r4Start 2 P.r4Len ++ run P.x0 4 (wLen P)) := by
  have hcl := closure6 P (even_Os P L) (even_pairs P hpos hpar)
  have h1 := r1_exps P B L hpos hpar
  have h3 := r23w_exps P L hpar
  have h6 := T6_exps' P hpos hpar
  have eQ : bexps (Q P) = bexps (if win P = 1 then [windowBlock P] else []) ++
      (pairUp 4 ((pairs4 P).drop (P.F + P.H)) ++ pairUp 2 (left2 P)).flatMap (List.map Prod.fst) ++
      (Qa P).flatMap (List.map Prod.fst) := by
    simp only [Q, Qrest, bexps, List.flatMap_append, List.append_assoc]
  have e4 : orun P.r4Start (P.r4Len / 2) = run P.r4Start 2 P.r4Len := orun_eq_run hpar.r4
  have ed : orun P.domStart 1 = run P.domStart 2 2 := rfl
  have eV : (Vs P).flatMap (fun r => vrun r.1 r.2) = (wPieces P).flatMap (fun r => vrun r.1 r.2) :=
    rfl
  rw [Os_exps, e4, ed, eV] at hcl
  rw [eQ, List.perm_iff_count]
  intro x
  have c1 := hcl.count_eq x
  have c2 := h1.count_eq x
  have c3 := h3.count_eq x
  have c6 := h6.count_eq x
  simp only [List.count_append] at c1 c2 c3 c6 ⊢
  omega

/-! ## The core -/

/-- **The exponents are the two chains.** -/
theorem cover_core (B : P.Base) (L : Lin6 P) (hpos : Position6 P) (hpar : Parity6 P) :
    ((switch P).map Prod.fst ++ bexps P.aRest ++ bexps P.cRun ++ bexps (T5 P) ++ bexps (T6 P) ++
      bexps (Q P) ++ run P.e 2 P.ε ++ run (2 * P.e) 4 P.ε ++ run P.sq 2 P.ε ++
      run (2 * P.n - 1) 2 P.θ ++ run (P.x0 + 4 * wLen P) 4 P.zv ++
      run (2 * P.n - 2) 4 P.ι).Perm
      (run P.σ 2 (nO (2 * P.n)) ++ run (2 * P.σ) 4 (nV (2 * P.n))) := by
  rw [oChain6 P L, vChain6 P L, List.perm_iff_count]
  intro x
  have c1 := (switch_exps P).count_eq x
  have c2 := (aRest_exps P L).count_eq x
  have c3 := P.cRun_exps.count_eq x
  have c5 := (T5_exps' P L hpos hpar).count_eq x
  have cf := (free_exps P B L hpos hpar).count_eq x
  simp only [List.count_append] at c1 c2 c3 c5 cf ⊢
  omega

/-! ## From the exponents to `hnum` -/

/-- **`hnum` from the exponents alone** (LN's `cover_of_exps`, for an arbitrary list `E` of
exponents of the inventory) -/
theorem cover_of_exps' {n : ℕ} (hn : n₀ ≤ n) (E : List ℕ)
    (h : (E ++ zs n ++ sqs n).Perm (frameExps (2 * n) ++ ones n)) :
    ((params n).pieces.flatMap Piece.cells ++ E ++ (params n).pieces.flatMap Piece.exps).Perm
      (uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n)) := by
  rw [pieces_cells, pieces_exps]
  refine List.Perm.trans ?_ ((uncovered_perm hn).append_right _).symm
  rw [List.perm_iff_count] at h ⊢
  intro x
  have hx := h x
  unfold zs sqs ones at hx
  by_cases h6 : n % 8 = 6
  · have h2 : ¬ n % 8 = 2 := by omega
    have h4 : ¬ n % 4 = 1 := by omega
    simp [List.count_cons, h6, h4] at hx ⊢
    first | exact hx | omega | (split_ifs at hx ⊢ <;> omega)
  · by_cases h2 : n % 8 = 2
    · have h4 : ¬ n % 4 = 1 := by omega
      simp [List.count_cons, h2, h4] at hx ⊢
      first | exact hx | omega | (split_ifs at hx ⊢ <;> omega)
    · by_cases h4 : n % 4 = 1
      · simp [List.count_cons, h6, h2, h4] at hx ⊢
        first | exact hx | omega | (split_ifs at hx ⊢ <;> omega)
      · simp [List.count_cons, h6, h2, h4] at hx ⊢
        first | exact hx | omega | (split_ifs at hx ⊢ <;> omega)

/-- **`CoverSpec6 n`** for `n ≥ n₀`, from `PositionSpec6 n` and `ParitySpec6 n`. -/
theorem cover_spec6 (n : ℕ) (hn : n₀ ≤ n) (hpos : PositionSpec6 n) (hpar : ParitySpec6 n) :
    CoverSpec6 n := by
  have B := params_base n hn
  have L := lin6_of (params n) B hpos
  have hcore := cover_core (params n) B L hpos hpar
  have hch : (frameExps (2 * n)).Perm (run (params n).σ 2 (nO (2 * (params n).n)) ++
      run (2 * (params n).σ) 4 (nV (2 * (params n).n))) := by
    have h := frameExps_perm_chains (2 * n)
    rw [vzero_eq] at h
    exact h
  have hx := extras_perm n (by unfold n₀ at hn; omega)
  rw [L.hz] at hx
  have hs := sqs_perm n
  have eB : (T3 (params n) ++ T5 (params n) ++ T6 (params n) ++ Q (params n)).flatMap
      (List.map Prod.fst) = (switch (params n)).map Prod.fst ++ bexps (params n).aRest ++
      bexps (params n).cRun ++ bexps (if (params n).ι = 1 then [(params n).oneTriple] else []) ++
      bexps (T5 (params n)) ++ bexps (T6 (params n)) ++ bexps (Q (params n)) := by
    simp only [T3, Params.T3rest, bexps, List.flatMap_append, List.flatMap_cons,
      List.append_assoc]
  apply cover_of_exps' hn
  rw [eB]
  refine List.Perm.trans ?_ (hch.append_right _).symm
  rw [List.perm_iff_count]
  intro x
  have c1 := hcore.count_eq x
  have c2 := hx.count_eq x
  have c3 := hs.count_eq x
  simp only [List.count_append] at c1 c2 c3 ⊢
  omega

/-- **`CoverObl6`** -/
theorem cover_obl6 : CoverObl6 := cover_spec6

end PowerProducts.Free6
