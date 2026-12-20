import LN.Closure

/-!
# The closure with explicit witnesses (agent LN, round 5)

`closure_pairs` / `closure_runs` (`LN/Closure.lean`) are existential. Here the witnesses are the
ones `Slide/Layout.lean` uses: with `r = (f − |P4|)/2` re-cut AP quads,

* the `f` pairs of difference 4: `P4.take f ++ (A.take r).flatMap (fun x => [x, x + 2])`,
* the quads: `pairUp 4 (P4.drop f) ++ pairUp 2 L2`,
* the bank: `A.drop r`.

`closure_explicit`: their exponents are `A`'s AP quads, the dominoes `L2` and the pairs `P4`.
`closure_runs_rhs`: for `A`, `L2`, `P4` read off O-runs, V-runs and extra pairs `H`, that is
`Os`'s O-runs, `Vs`'s V-runs and `H`'s pairs. `even_leftover`: `|L2| ≡ Σ dominoes (mod 2)`.
-/

namespace PowerProducts.TileFrame

theorem closure_explicit (A L2 P4 : List ℕ) (f : ℕ) (hL2 : Even L2.length)
    (hpar : Even (P4.length + f)) :
    (pairsFlat 4 (P4.take f ++ (A.take ((f - P4.length) / 2)).flatMap fun x => [x, x + 2]) ++
      (pairUp 4 (P4.drop f) ++ pairUp 2 L2).flatMap (List.map Prod.fst) ++
      (A.drop ((f - P4.length) / 2)).flatMap ap4).Perm
    (A.flatMap ap4 ++ pairsFlat 2 L2 ++ pairsFlat 4 P4) := by
  set r := (f - P4.length) / 2
  have hD : Even (P4.drop f).length := by
    rw [List.length_drop]; obtain ⟨t, ht⟩ := hpar; exact ⟨t - f, by omega⟩
  have q4 := (pairUp_spec 4 _ hD).2
  have q2 := (pairUp_spec 2 _ hL2).2
  have rc := recut_perm (A.take r)
  have eA : A.flatMap ap4 = (A.take r).flatMap ap4 ++ (A.drop r).flatMap ap4 := by
    rw [← List.flatMap_append, List.take_append_drop]
  have eP : pairsFlat 4 P4 = pairsFlat 4 (P4.take f) ++ pairsFlat 4 (P4.drop f) := by
    rw [← pairsFlat_append, List.take_append_drop]
  rw [pairsFlat_append, List.flatMap_append, eA, eP]
  rw [List.perm_iff_count] at q4 q2 rc ⊢
  intro a
  have h1 := q4 a; have h2 := q2 a; have h3 := rc a
  simp only [List.count_append] at h1 h2 h3 ⊢
  omega

theorem even_leftover (Os : List (ℕ × ℕ)) :
    (Os.flatMap fun r => leftover r.1 r.2).length % 2 = (Os.map Prod.snd).sum % 2 := by
  induction Os with
  | nil => simp
  | cons r Os ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      unfold leftover at ih ⊢
      split_ifs with h <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem closure_runs_rhs (Os Vs : List (ℕ × ℕ)) (H : List ℕ) :
    ((Os.flatMap fun r => apStarts r.1 r.2).flatMap ap4 ++
      pairsFlat 2 (Os.flatMap fun r => leftover r.1 r.2) ++
      pairsFlat 4 ((Vs.flatMap fun r => domBottoms r.1 4 r.2) ++ H)).Perm
    (Os.flatMap (fun r => orun r.1 r.2) ++ Vs.flatMap (fun r => vrun r.1 r.2) ++ pairsFlat 4 H) := by
  have hO : (Os.flatMap fun r => orun r.1 r.2) =
      Os.flatMap fun r => (apStarts r.1 r.2).flatMap ap4 ++ pairsFlat 2 (leftover r.1 r.2) := by
    congr 1; funext r; exact orun_perm r.1 r.2
  have hV : (Vs.flatMap fun r => vrun r.1 r.2) =
      pairsFlat 4 (Vs.flatMap fun r => domBottoms r.1 4 r.2) := by
    simp only [pairsFlat, List.flatMap_assoc]
    congr 1; funext r; exact run_dominoes r.1 4 r.2
  have e1 : (Os.flatMap fun r => apStarts r.1 r.2).flatMap ap4 =
      Os.flatMap (fun r => (apStarts r.1 r.2).flatMap ap4) := by
    simp [List.flatMap_assoc]
  have e2 : pairsFlat 2 (Os.flatMap fun r => leftover r.1 r.2) =
      Os.flatMap (fun r => pairsFlat 2 (leftover r.1 r.2)) := by
    simp [pairsFlat, List.flatMap_assoc]
  have e3 := flatMap_append_perm Os (fun r => (apStarts r.1 r.2).flatMap ap4)
    (fun r => pairsFlat 2 (leftover r.1 r.2))
  rw [hO, hV, pairsFlat_append, e1, e2]
  rw [List.perm_iff_count] at e3 ⊢
  intro a
  have := e3 a
  simp only [List.count_append] at this ⊢
  omega

end PowerProducts.TileFrame
