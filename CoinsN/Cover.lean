import Coins.Cover
import CoinsN.Main

/-!
# Coins, crumbs, change by rule — the cover (agent LF)

`cover_n`: for `n ≥ n₀` with room (`Coins.Position`), every exponent is used exactly once by the
canonical blocks of `CoinsN/Layout.lean` (`CoverN`). It is deduced from the audited cover of
`Coins/` (`Coins.cover_spec`), because the two layouts use the same three families and the same
free runs and differ only in how the free runs are cut:

* `merge_members`: joining adjacent runs and dropping empty ones does not change the members;
* `Os_eq`: with room, cutting `p²` out of the gaps of `O` gives the four runs of `Coins.Params.Os`;
* `closureN`: for **any** free runs, the coins (O and V), the domino quads and the crumbs of
  K's rule are exactly the members of the runs (`vrun_perm`: a V-run is V-coins plus at most one
  domino — the step-4 version of LN's `orun_perm`).

Also here, for the balance: `length_cr_le` (at most ten crumbs), `bank_ge` (at least as many
O-coins as in `Coins/`).
-/

set_option linter.deprecated false

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC PowerProducts.Coins

/-! ## Joining runs -/

/-- the members of runs of step `d` -/
def runsOf (d : ℕ) (Rs : List (ℕ × ℕ)) : List ℕ := Rs.flatMap fun r => run r.1 d r.2

theorem join_members (d : ℕ) : ∀ Rs : List (ℕ × ℕ), runsOf d (join d Rs) = runsOf d Rs
  | [] => rfl
  | r :: Rs => by
      have ih := join_members d Rs
      rw [join]
      cases hj : join d Rs with
      | nil =>
          rw [hj] at ih
          simp only [runsOf, List.flatMap_cons, List.flatMap_nil] at ih ⊢
          rw [← ih]
      | cons s Ss =>
          rw [hj] at ih
          simp only [runsOf, List.flatMap_cons] at ih ⊢
          split_ifs with h
          · rw [List.flatMap_cons, ← ih, run_split, h, List.append_assoc]
          · rw [List.flatMap_cons, List.flatMap_cons, ← ih]

theorem filter_members (d : ℕ) : ∀ Rs : List (ℕ × ℕ),
    runsOf d (Rs.filter fun r => r.2 ≠ 0) = runsOf d Rs
  | [] => rfl
  | r :: Rs => by
      have ih := filter_members d Rs
      unfold runsOf at ih ⊢
      by_cases h : r.2 = 0
      · rw [List.filter_cons_of_neg (by simpa using h), ih, List.flatMap_cons, h]
        simp [run]
      · rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, ih, List.flatMap_cons]

/-- joining adjacent runs and dropping empty ones does not change the members -/
theorem merge_members (d : ℕ) (Rs : List (ℕ × ℕ)) : runsOf d (merge d Rs) = runsOf d Rs := by
  rw [merge, join_members, filter_members]

theorem length_join_le (d : ℕ) : ∀ Rs : List (ℕ × ℕ), (join d Rs).length ≤ Rs.length
  | [] => Nat.le_refl _
  | r :: Rs => by
      have ih := length_join_le d Rs
      rw [join]
      cases hj : join d Rs with
      | nil => simp
      | cons s Ss =>
          rw [hj] at ih
          simp only [List.length_cons] at ih ⊢
          split_ifs <;> simp only [List.length_cons] <;> omega

theorem length_merge_le (d : ℕ) (Rs : List (ℕ × ℕ)) : (merge d Rs).length ≤ Rs.length :=
  le_trans (length_join_le d _) (List.length_filter_le _ _)

/-- the number of O-coins of runs -/
def coinsOf (Rs : List (ℕ × ℕ)) : ℕ := (Rs.map fun r => r.2 / 2 / 2).sum

theorem length_apO (Rs : List (ℕ × ℕ)) : (apO Rs).length = coinsOf Rs := by
  simp [apO, coinsOf, List.length_flatMap, apStarts]

theorem coinsOf_join : ∀ Rs : List (ℕ × ℕ), coinsOf Rs ≤ coinsOf (join 2 Rs)
  | [] => Nat.le_refl _
  | r :: Rs => by
      have ih := coinsOf_join Rs
      rw [join]
      cases hj : join 2 Rs with
      | nil =>
          rw [hj] at ih
          simp only [coinsOf, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢
          omega
      | cons s Ss =>
          rw [hj] at ih
          simp only [coinsOf, List.map_cons, List.sum_cons] at ih ⊢
          split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem coinsOf_filter : ∀ Rs : List (ℕ × ℕ),
    coinsOf (Rs.filter fun r => r.2 ≠ 0) = coinsOf Rs
  | [] => rfl
  | r :: Rs => by
      have ih := coinsOf_filter Rs
      unfold coinsOf at ih ⊢
      by_cases h : r.2 = 0
      · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons, h]
        simp
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih,
          List.map_cons, List.sum_cons]

/-- joining runs does not lose coins -/
theorem apO_merge_le (Rs : List (ℕ × ℕ)) : (apO Rs).length ≤ (apO (merge 2 Rs)).length := by
  rw [length_apO, length_apO, merge]
  exact le_trans (le_of_eq (coinsOf_filter Rs).symm) (coinsOf_join _)

/-! ## A V-run is V-coins plus at most one domino -/

theorem run_four4 (b : ℕ) : run b 4 4 = v4 b := by
  simp [run, v4, List.range_succ]

theorem vstarts_succ (a j : ℕ) : vstarts a (2 * (j + 1)) = vstarts a (2 * j) ++ [a + 16 * j] := by
  simp [vstarts, show 2 * (j + 1) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega,
    List.range_succ]

theorem vrun_even (a : ℕ) : ∀ j : ℕ, run a 4 (2 * (2 * j)) = (vstarts a (2 * j)).flatMap v4
  | 0 => by simp [run, vstarts]
  | j + 1 => by
      have ih := vrun_even a j
      rw [show 2 * (2 * (j + 1)) = 2 * (2 * j) + 4 by ring, run_split, ih, run_four4,
        vstarts_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2; ring

/-- **A V-run is V-coins plus at most one domino** (compare LN's `orun_perm`). -/
theorem vrun_perm (a k : ℕ) :
    run a 4 (2 * k) = (vstarts a k).flatMap v4 ++ pairsFlat 4 (vleftover a k) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, vrun_even]
    simp [vleftover, pairsFlat]
  · have h1 : vstarts a (2 * j + 1) = vstarts a (2 * j) := by
      simp [vstarts, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
    rw [h1, ← vrun_even]
    simp only [vleftover, pairsFlat, show (2 * j + 1) % 2 = 1 by omega, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show 2 * (2 * j + 1) = 2 * (2 * j) + 2 by ring, run_split, run_two,
      show a + 4 * (2 * (2 * j)) = a + 8 * (2 * j + 1 - 1) by omega]

/-! ## The closure of the free runs by K's rule -/

/-- **Coins from the bottom, the rest to column 1.** For any free runs `Os` (step 2) and `Vs`
(step 4): the domino quads, the V-coins, the O-coins and the crumbs (tops of the odd runs, the
odd dominoes) are exactly the members of the runs. -/
theorem closureN (Os Vs : List (ℕ × ℕ)) :
    (bexps (pairUp 2 (left2 Os) ++ pairUp 4 (Vs.flatMap fun r => vleftover r.1 (r.2 / 2)) ++
        ((Vs.flatMap fun r => vstarts r.1 (r.2 / 2)).map fun v => pairBlock 4 v (v + 8)) ++
        (apO Os).map apBlock) ++
      (tops Os Vs ++ pairsFlat 2 (oddOut (left2 Os)) ++
        pairsFlat 4 (oddOut (Vs.flatMap fun r => vleftover r.1 (r.2 / 2))))).Perm
    (members Os Vs) := by
  set VL := Vs.flatMap fun r => vleftover r.1 (r.2 / 2) with hVL
  set VB := Vs.flatMap fun r => vstarts r.1 (r.2 / 2) with hVB
  have hruns := runs_shed Os Vs
  have q2 := pairUp_shed 2 (left2 Os)
  have q4 := pairUp_shed 4 VL
  have eA : bexps ((apO Os).map apBlock) = (apO Os).flatMap ap4 := (apBlocks_spec _).2.2
  have eVB : bexps (VB.map fun v => pairBlock 4 v (v + 8)) = VB.flatMap v4 := by
    simp only [bexps, List.flatMap_map]
    refine List.flatMap_congr fun v _ => ?_
    simp [pairBlock_exps, v4]
  have e1 : pairsFlat 4 (dom4 Vs) = Vs.flatMap fun r =>
      (vstarts r.1 (r.2 / 2)).flatMap v4 ++ pairsFlat 4 (vleftover r.1 (r.2 / 2)) := by
    have : pairsFlat 4 (dom4 Vs) =
        Vs.flatMap (fun r => pairsFlat 4 (domBottoms r.1 4 (r.2 / 2))) := by
      simp [dom4, pairsFlat, List.flatMap_assoc]
    rw [this]
    refine List.flatMap_congr fun r _ => ?_
    rw [← run_dominoes, vrun_perm]
  have e2 : VB.flatMap v4 = Vs.flatMap fun r => (vstarts r.1 (r.2 / 2)).flatMap v4 := by
    simp [hVB, List.flatMap_assoc]
  have e3 : pairsFlat 4 VL = Vs.flatMap fun r => pairsFlat 4 (vleftover r.1 (r.2 / 2)) := by
    simp [hVL, pairsFlat, List.flatMap_assoc]
  have p := flatMap_append_perm Vs (fun r => (vstarts r.1 (r.2 / 2)).flatMap v4)
    (fun r => pairsFlat 4 (vleftover r.1 (r.2 / 2)))
  rw [← e2, ← e3, ← e1] at p
  simp only [bexps_append, eA, eVB]
  simp only [bexps] at *
  rw [List.perm_iff_count] at hruns p ⊢
  intro z
  have h1 := hruns z; have h2 := p z
  have h3 := congrArg (List.count z) q2
  have h4 := congrArg (List.count z) q4
  simp only [List.count_append] at h1 h2 h3 h4 ⊢
  omega

/-! ## The free runs of the two layouts -/

variable (P : Params)

/-- with room, cutting `p²` out of the gaps of `O` gives the runs of `Coins.Params.Os` -/
theorem Os_eq (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) :
    (if P.dn = 1 then (Os3 P).flatMap (cut (P.p ^ 2)) else Os3 P) = P.Os := by
  obtain ⟨hdn, a0, -, E, -, de, g1, g2, -, l1, -, -, -, top0, top1⟩ := L
  have hΔ : P.Δ = 4 * ((P.T + 1) / 2) := rfl
  have hN : P.N = 2 * P.n := rfl
  have I2 := hpos.I2
  rcases (by omega : P.dn = 0 ∨ P.dn = 1) with hd | hd
  · have ht := top0 hd
    rw [if_neg (by omega)]
    unfold Os3 Params.Os
    rw [if_neg (by omega), List.append_nil, ht, hN]
  · obtain ⟨ht, -⟩ := top1 hd
    obtain ⟨p1, -, -, p4⟩ := hpos.sq hd
    have hq : P.p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, p1]
    rw [if_pos hd]
    unfold Os3 Params.Os
    rw [if_pos hd, ht]
    rw [ht] at I2 l1
    generalize P.p ^ 2 = q at *
    generalize P.Δ / 2 - P.T = v1 at *
    generalize P.Δ / 2 - 4 * P.H = v2 at *
    have c1 : cut q (P.a0 + 2 * P.T, v1) = [(P.a0 + 2 * P.T, v1)] := by
      simp only [cut]; rw [if_neg (by omega)]
    have c2 : cut q (P.E + 6 * P.F, v2) = [(P.E + 6 * P.F, v2)] := by
      simp only [cut]; rw [if_neg (by omega)]
    have c3 : cut q (P.de + 2 * P.F, (P.N + 1 - (P.de + 2 * P.F)) / 2) =
        [(P.de + 2 * P.F, (q - (P.de + 2 * P.F)) / 2), (q + 2, (P.N + 1 - (q + 2)) / 2)] := by
      simp only [cut]; rw [if_pos (by omega)]
      congr 2
      · congr 1; omega
    simp only [List.flatMap_cons, List.flatMap_nil, c1, c2, c3]
    rfl

/-- with room, the O-runs of the rule are the joined runs of `Coins.Params.Os` -/
theorem Os_merge (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) : Os P = merge 2 P.Os := by
  unfold Os; rw [Os_eq P L hpos hσ]

theorem members_eq (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) :
    members (Os P) (Vs P) = members P.Os P.Vs := by
  have h1 := merge_members 2 P.Os
  have h2 := merge_members 4 P.Vs
  rw [Os_merge P L hpos hσ]
  unfold members
  exact congrArg₂ (fun a b => a ++ b) h1 h2

/-- with room there are three free runs of `O`, four when the square cuts the top one -/
theorem length_Os_le (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) :
    (Os P).length ≤ 3 + P.dn := by
  have h := length_merge_le 2 P.Os
  rw [← Os_merge P L hpos hσ] at h
  have hl : P.Os.length = 3 + (if P.dn = 1 then 1 else 0) := by
    unfold Params.Os; split_ifs <;> rfl
  split_ifs at hl <;> omega

theorem length_Vs_le : (Vs P).length ≤ 2 := length_merge_le 4 P.Vs

/-- with room there are at most ten crumbs -/
theorem length_cr_le (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) : (cr P).length ≤ 10 := by
  have hud := FC.up_dn P.n
  have hu : P.up = FC.up P.n := rfl
  have hd : P.dn = FC.dn P.n := rfl
  have hO := length_Os_le P L hpos hσ
  have hV := length_Vs_le P
  have h1 := length_flatMap_topOf_le 2 (Os P)
  have h2 := length_flatMap_topOf_le 4 (Vs P)
  have h3 := length_oddOut (oleft P)
  have h4 := length_oddOut (vleft P)
  have hlen : (cr P).length = (crRaw P).length := List.length_insertionSort _ _
  rw [hlen]
  simp only [crRaw, tops, List.length_append, length_pairsFlat, h3, h4]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- with room there are at least as many O-coins as in `Coins/` -/
theorem bank_ge (L : P.Lin) (hpos : Position P) (hσ : P.σ % 2 = 1) :
    P.bank.length ≤ (bank P).length := by
  have h := apO_merge_le P.Os
  rw [← Os_merge P L hpos hσ] at h
  exact h

/-! ## The cover -/

/-- **`CoverN`** for `n ≥ n₀` with room, from the cover of `Coins/`. -/
theorem cover_n (n : ℕ) (hn : n₀ ≤ n) (hpos : Position (params n)) : CoverN (params n) := by
  have hn1 : 1 ≤ n := by unfold n₀ at hn; omega
  have L := lin_of n hn1 hpos
  have hσ : (params n).σ % 2 = 1 := (sigma_spec (2 * n)).1
  have old : CoverSpec (params n) := cover_spec n hn hpos
  have c0 := closure0 (params n).Os (params n).Vs
  have cN := closureN (Os (params n)) (Vs (params n))
  rw [members_eq _ L hpos hσ] at cN
  have h3 : (bexps (params n).T3).Perm (bexps (params n).triples) := by
    unfold bexps Params.T3 Params.triples
    rw [List.flatMap_map, List.flatMap_map]
    refine List.Perm.flatMap_left _ fun i _ => ?_
    unfold Params.triS
    split_ifs
    · exact (rel_triOdd (params n) i).2.1
    · exact List.Perm.refl _
  have hcr : (cr (params n)).Perm (crRaw (params n)) := List.perm_insertionSort _ _
  have hcr' : (params n).cr.Perm (params n).crRaw := List.mergeSort_perm _ _
  have eraw' : (params n).crRaw = crumbsOf (params n).Os (params n).Vs 0 ++
      (if (params n).up = 1 then [2 ^ Nat.log 2 (params n).N] else []) := rfl
  have eraw : crRaw (params n) = tops (Os (params n)) (Vs (params n)) ++
      pairsFlat 2 (oddOut (left2 (Os (params n)))) ++
      pairsFlat 4 (oddOut ((Vs (params n)).flatMap fun r => vleftover r.1 (r.2 / 2))) ++
      (if (params n).up = 1 then [2 ^ Nat.log 2 (params n).N] else []) := rfl
  have eQ' : bexps (params n).Q = bexps (pairUp 4 (dom4 (params n).Vs) ++
      pairUp 2 (left2 (params n).Os)) ++ (apO (params n).Os).flatMap ap4 := by
    rw [Params.Q, bexps_append]
    exact congrArg₂ _ rfl (apBlocks_spec (params n).bank).2.2
  have eQ : bexps (Qc (params n)) = bexps (pairUp 2 (left2 (Os (params n))) ++
      pairUp 4 ((Vs (params n)).flatMap fun r => vleftover r.1 (r.2 / 2)) ++
      (((Vs (params n)).flatMap fun r => vstarts r.1 (r.2 / 2)).map fun v => pairBlock 4 v (v + 8)) ++
      (apO (Os (params n))).map apBlock) := rfl
  have eL' : ((params n).T3 ++ (params n).T5 ++ (params n).T6 ++ (params n).Q).flatMap
      (List.map Prod.fst) = bexps (params n).T3 ++ bexps (params n).T5 ++ bexps (params n).T6 ++
        bexps (params n).Q := by
    simp [bexps, List.flatMap_append, List.append_assoc]
  have eL : ((params n).triples ++ (params n).T5 ++ (params n).T6 ++ Qc (params n)).flatMap
      (List.map Prod.fst) = bexps (params n).triples ++ bexps (params n).T5 ++
        bexps (params n).T6 ++ bexps (Qc (params n)) := by
    simp [bexps, List.flatMap_append, List.append_assoc]
  unfold CoverSpec at old
  unfold CoverN
  rw [eL'] at old
  rw [eL]
  rw [eraw'] at hcr'
  rw [eraw] at hcr
  rw [eQ'] at old
  rw [eQ]
  generalize bexps (pairUp 2 (left2 (Os (params n))) ++
      pairUp 4 ((Vs (params n)).flatMap fun r => vleftover r.1 (r.2 / 2)) ++
      (((Vs (params n)).flatMap fun r => vstarts r.1 (r.2 / 2)).map fun v => pairBlock 4 v (v + 8)) ++
      (apO (Os (params n))).map apBlock) = XQ at cN ⊢
  rw [List.perm_iff_count] at old c0 cN h3 hcr hcr' ⊢
  intro z
  have a1 := old z; have a2 := c0 z; have a3 := cN z; have a4 := h3 z
  have a5 := hcr z; have a6 := hcr' z
  simp only [List.count_append] at a1 a2 a3 a4 a5 a6 ⊢
  omega

end PowerProducts.CoinsN
