import LN.ClosureExplicit

/-!
# FC — the one closure rule: pair up; the odd one out is shed (agent LF)

Agent C's rule (`c6/CANDIDATE_FREE_COLUMN.md` §1):

> **Pair up; the odd one out goes to column 1.**
> Level 1: the members of a free run pair into dominoes from the bottom; an odd run sheds its top.
> Level 2: dominoes of one length pair into quads; an odd number sheds the top domino.

It is one definition, `pairs : List α → List (α × α)` with the remainder `oddOut : List α → List α`
(`pairs_append_oddOut`: a list is its pairs followed by its odd one out; no hypothesis), used at
both levels:

* level 1, `pairs_run`, `oddOut_run`, `run_shed`: a run `a, a + d, …` of `len` members is the
  dominoes with bottoms `domBottoms a d (len/2)` and the top `topOf a d len` (present iff `len` is
  odd); `orun_shed`: for an O-run the dominoes are AP quads plus at most one domino (LN's
  `orun_perm`);
* level 2, `pairUp_eq_pairs`, `pairUp_zero`, `pairUp_shed`: LN's `pairUp d l` is `pairs l` read as
  quads; they are zero-sum quads for **every** list `l`, and together with the two members of the
  odd domino `oddOut l` they are the pairs of `l`.

The closure, without any parity hypothesis (compare LN's `closure_explicit`, which needs
`Even |L2|` and `Even (|P4| + f)`):

* `closure_shed`: AP quads `A`, leftover O-dominoes `L2`, pairs of difference 4 `P4`, and `f`
  pairs of difference 4 to deliver (fives and sixes). With `recuts f |P4| = ⌈(f − |P4|)/2⌉` AP
  quads re-cut, the exponents are: the `f` delivered pairs, zero-sum quads, the remaining AP quads
  (the bank and the sixes' blocks), and at most four crumbs;
* `runs_shed`, `closure_shed_runs`: the same from the free runs `Os` (step 2), `Vs` (step 4)
  given as `(bottom, number of members)`; `crumbsOf`, `length_crumbsOf_le`
  (`≤ #runs + 4` crumbs), `mem_crumbsOf` (every crumb is a member of a run).

Everything here is independent of the generator of the triples, fives and sixes.
-/

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

/-! ## The rule -/

/-- pair up from the bottom -/
def pairs {α : Type} : List α → List (α × α)
  | x :: y :: r => (x, y) :: pairs r
  | _ => []

/-- the odd one out (the top, if the length is odd) -/
def oddOut {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | _ :: _ :: r => oddOut r

/-- **Pair up; the odd one out.** A list is its pairs followed by its odd one out. -/
theorem pairs_append_oddOut {α : Type} : ∀ l : List α,
    (pairs l).flatMap (fun q => [q.1, q.2]) ++ oddOut l = l
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
      have ih := pairs_append_oddOut r
      simp only [pairs, oddOut, List.flatMap_cons, List.cons_append, List.nil_append, ih]

theorem length_pairs {α : Type} : ∀ l : List α, (pairs l).length = l.length / 2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | x :: y :: r => by
      have ih := length_pairs r
      simp only [pairs, List.length_cons, ih]
      omega

theorem length_oddOut {α : Type} : ∀ l : List α, (oddOut l).length = l.length % 2
  | [] => by simp [oddOut]
  | [_] => by simp [oddOut]
  | x :: y :: r => by
      have ih := length_oddOut r
      simp only [oddOut, List.length_cons, ih]
      omega

theorem oddOut_subset {α : Type} : ∀ l : List α, oddOut l ⊆ l
  | [] => by simp [oddOut]
  | [_] => by simp [oddOut]
  | x :: y :: r => by
      intro a ha
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (oddOut_subset r ha))

/-! ## Level 2: dominoes of one length pair into quads -/

/-- LN's `pairUp` is `pairs`, read as quads -/
theorem pairUp_eq_pairs (d : ℕ) : ∀ l : List ℕ,
    pairUp d l = (pairs l).map fun q => pairBlock d q.1 q.2
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
      have ih := pairUp_eq_pairs d r
      simp only [pairUp, pairs, List.map_cons, ih]

theorem length_pairUp (d : ℕ) (l : List ℕ) : (pairUp d l).length = l.length / 2 := by
  rw [pairUp_eq_pairs, List.length_map, length_pairs]

/-- the quads are zero-sum quads, for every list -/
theorem pairUp_zero (d : ℕ) (l : List ℕ) : ∀ q ∈ pairUp d l, q.length = 4 ∧ ssum q = 0 := by
  intro q hq
  rw [pairUp_eq_pairs] at hq
  obtain ⟨xy, -, rfl⟩ := List.mem_map.1 hq
  exact ⟨rfl, pairBlock_ssum d xy.1 xy.2⟩

/-- **Level 2.** The pairs `{x, x + d}`, `x ∈ l`, are the quads `pairUp d l` and the two members
of the odd domino. -/
theorem pairUp_shed (d : ℕ) : ∀ l : List ℕ,
    (pairUp d l).flatMap (List.map Prod.fst) ++ pairsFlat d (oddOut l) = pairsFlat d l
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
      have ih := pairUp_shed d r
      simp only [pairsFlat] at ih
      simp only [pairUp, oddOut, pairsFlat, List.flatMap_cons, pairBlock_exps, List.cons_append,
        List.nil_append, ih]

theorem length_pairsFlat (d : ℕ) (l : List ℕ) : (pairsFlat d l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [pairsFlat, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

theorem mem_pairsFlat_of_subset (d : ℕ) {l m : List ℕ} (h : l ⊆ m) :
    pairsFlat d l ⊆ pairsFlat d m := by
  intro a ha
  simp only [pairsFlat, List.mem_flatMap] at ha ⊢
  obtain ⟨x, hx, hax⟩ := ha
  exact ⟨x, h hx, hax⟩

/-! ## Level 1: the members of a run pair into dominoes -/

/-- the top of a run with an odd number of members -/
def topOf (a d len : ℕ) : List ℕ := if len % 2 = 1 then [a + d * (len - 1)] else []

theorem run_cons (a d len : ℕ) : run a d (len + 1) = a :: run (a + d) d len := by
  simp only [run, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, Nat.add_zero]
  refine congrArg₂ _ rfl (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, Nat.succ_eq_add_one]
  ring

theorem domBottoms_cons (a d k : ℕ) :
    domBottoms a d (k + 1) = a :: domBottoms (a + 2 * d) d k := by
  simp only [domBottoms, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    Nat.add_zero]
  refine congrArg₂ _ rfl (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, Nat.succ_eq_add_one]
  ring

/-- the pairs of a run are its dominoes, from the bottom -/
theorem pairs_run (d : ℕ) : ∀ (len a : ℕ),
    pairs (run a d len) = (domBottoms a d (len / 2)).map fun x => (x, x + d)
  | 0, _ => by simp [run, domBottoms, pairs]
  | 1, _ => by simp [run, domBottoms, pairs]
  | len + 2, a => by
      have ih := pairs_run d len (a + 2 * d)
      rw [run_cons, run_cons, show a + d + d = a + 2 * d by ring,
        show (len + 2) / 2 = len / 2 + 1 by omega, domBottoms_cons]
      simp only [pairs, List.map_cons, ih]

/-- the odd one out of a run is its top -/
theorem oddOut_run (d : ℕ) : ∀ (len a : ℕ), oddOut (run a d len) = topOf a d len
  | 0, _ => by simp [run, oddOut, topOf]
  | 1, a => by simp [run, oddOut, topOf]
  | len + 2, a => by
      have ih := oddOut_run d len (a + 2 * d)
      rw [run_cons, run_cons, show a + d + d = a + 2 * d by ring]
      simp only [oddOut, ih, topOf, show (len + 2) % 2 = len % 2 by omega]
      split_ifs with h
      · have : 1 ≤ len := by omega
        rw [show len + 2 - 1 = (len - 1) + 2 by omega]
        congr 1; ring
      · rfl

/-- **Level 1.** A run is its dominoes from the bottom and, if it is odd, its top. -/
theorem run_shed (a d len : ℕ) :
    run a d len = pairsFlat d (domBottoms a d (len / 2)) ++ topOf a d len := by
  have h := pairs_append_oddOut (run a d len)
  rw [pairs_run, oddOut_run, List.flatMap_map] at h
  exact h.symm

/-- an O-run: AP quads, at most one more domino, at most one top -/
theorem orun_shed (a len : ℕ) : run a 2 len =
    (apStarts a (len / 2)).flatMap ap4 ++ pairsFlat 2 (leftover a (len / 2)) ++ topOf a 2 len := by
  rw [run_shed a 2 len, ← run_dominoes]
  exact congrArg (· ++ topOf a 2 len) (orun_perm a (len / 2))

theorem length_topOf_le (a d len : ℕ) : (topOf a d len).length ≤ 1 := by
  unfold topOf; split_ifs <;> simp

/-! ## The closure -/

/-- the number of AP quads re-cut into two pairs of difference 4: `⌈(f − nP)/2⌉` -/
def recuts (f nP : ℕ) : ℕ := (f - nP + 1) / 2

/-- all pairs of difference 4: the given ones, then the re-cut AP quads -/
def d4all (A P4 : List ℕ) (f : ℕ) : List ℕ :=
  P4 ++ (A.take (recuts f P4.length)).flatMap fun x => [x, x + 2]

/-- the crumbs of level 2: the members of the odd pair of difference 4 and of the odd O-domino -/
def crumbs2 (A L2 P4 : List ℕ) (f : ℕ) : List ℕ :=
  pairsFlat 4 (oddOut ((d4all A P4 f).drop f)) ++ pairsFlat 2 (oddOut L2)

theorem length_d4all (A P4 : List ℕ) (f : ℕ) (hA : recuts f P4.length ≤ A.length) :
    (d4all A P4 f).length = P4.length + 2 * recuts f P4.length := by
  simp [d4all, List.length_flatMap, Nat.min_eq_left hA, Nat.mul_comm]

/-- enough pairs: the first `f` of them are `f` pairs -/
theorem length_take_d4all (A P4 : List ℕ) (f : ℕ) (hf : f ≤ P4.length + 2 * A.length) :
    ((d4all A P4 f).take f).length = f := by
  have hA : recuts f P4.length ≤ A.length := by unfold recuts; omega
  rw [List.length_take, length_d4all A P4 f hA]
  unfold recuts; omega

theorem length_crumbs2_le (A L2 P4 : List ℕ) (f : ℕ) : (crumbs2 A L2 P4 f).length ≤ 4 := by
  simp only [crumbs2, List.length_append, length_pairsFlat, length_oddOut]
  omega

/-- **The closure with shedding** (no parity hypothesis). AP quads `A`, O-dominoes `L2`, pairs of
difference 4 `P4`; `f` pairs of difference 4 are delivered. The exponents are the delivered pairs,
the zero-sum quads `pairUp 4 _ ++ pairUp 2 L2`, the AP quads that are not re-cut, and the
crumbs. -/
theorem closure_shed (A L2 P4 : List ℕ) (f : ℕ) :
    (pairsFlat 4 ((d4all A P4 f).take f) ++
      (pairUp 4 ((d4all A P4 f).drop f) ++ pairUp 2 L2).flatMap (List.map Prod.fst) ++
      (A.drop (recuts f P4.length)).flatMap ap4 ++ crumbs2 A L2 P4 f).Perm
    (A.flatMap ap4 ++ pairsFlat 2 L2 ++ pairsFlat 4 P4) := by
  set r := recuts f P4.length
  have q4 := pairUp_shed 4 ((d4all A P4 f).drop f)
  have q2 := pairUp_shed 2 L2
  have rc := recut_perm (A.take r)
  have eA : A.flatMap ap4 = (A.take r).flatMap ap4 ++ (A.drop r).flatMap ap4 := by
    rw [← List.flatMap_append, List.take_append_drop]
  have eD : pairsFlat 4 (d4all A P4 f) =
      pairsFlat 4 ((d4all A P4 f).take f) ++ pairsFlat 4 ((d4all A P4 f).drop f) := by
    rw [← pairsFlat_append, List.take_append_drop]
  have eD' : pairsFlat 4 (d4all A P4 f) =
      pairsFlat 4 P4 ++ pairsFlat 4 ((A.take r).flatMap fun x => [x, x + 2]) := by
    rw [d4all, pairsFlat_append]
  rw [List.flatMap_append, eA, crumbs2]
  rw [List.perm_iff_count] at rc ⊢
  intro a
  have h1 := congrArg (List.count a) q4
  have h2 := congrArg (List.count a) q2
  have h3 := rc a
  have h4 := congrArg (List.count a) eD
  have h5 := congrArg (List.count a) eD'
  simp only [List.count_append] at h1 h2 h3 h4 h5 ⊢
  omega

/-! ## The closure of free runs -/

/-- AP quads of the O-runs `(bottom, number of members)` -/
def apO (Os : List (ℕ × ℕ)) : List ℕ := Os.flatMap fun r => apStarts r.1 (r.2 / 2)

/-- the leftover O-dominoes (one for each O-run with an odd number of dominoes) -/
def left2 (Os : List (ℕ × ℕ)) : List ℕ := Os.flatMap fun r => leftover r.1 (r.2 / 2)

/-- the V-dominoes of the V-runs `(bottom, number of members)` -/
def dom4 (Vs : List (ℕ × ℕ)) : List ℕ := Vs.flatMap fun r => domBottoms r.1 4 (r.2 / 2)

/-- the crumbs of level 1: the tops of the odd runs -/
def tops (Os Vs : List (ℕ × ℕ)) : List ℕ :=
  Os.flatMap (fun r => topOf r.1 2 r.2) ++ Vs.flatMap (fun r => topOf r.1 4 r.2)

/-- the members of the free runs -/
def members (Os Vs : List (ℕ × ℕ)) : List ℕ :=
  Os.flatMap (fun r => run r.1 2 r.2) ++ Vs.flatMap (fun r => run r.1 4 r.2)

/-- all crumbs: the tops of the odd runs, then the odd pair of difference 4 and the odd
O-domino -/
def crumbsOf (Os Vs : List (ℕ × ℕ)) (f : ℕ) : List ℕ :=
  tops Os Vs ++ crumbs2 (apO Os) (left2 Os) (dom4 Vs) f

theorem length_flatMap_topOf_le (d : ℕ) : ∀ Rs : List (ℕ × ℕ),
    (Rs.flatMap fun r => topOf r.1 d r.2).length ≤ Rs.length
  | [] => by simp
  | r :: Rs => by
      have ih := length_flatMap_topOf_le d Rs
      have := length_topOf_le r.1 d r.2
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- at most one crumb for each run, and four more -/
theorem length_crumbsOf_le (Os Vs : List (ℕ × ℕ)) (f : ℕ) :
    (crumbsOf Os Vs f).length ≤ Os.length + Vs.length + 4 := by
  have h1 := length_flatMap_topOf_le 2 Os
  have h2 := length_flatMap_topOf_le 4 Vs
  have h3 := length_crumbs2_le (apO Os) (left2 Os) (dom4 Vs) f
  simp only [crumbsOf, tops, List.length_append]
  omega

/-- **Level 1 for all runs.** The members of the free runs are AP quads, O-dominoes, V-dominoes
and the tops of the odd runs. -/
theorem runs_shed (Os Vs : List (ℕ × ℕ)) :
    ((apO Os).flatMap ap4 ++ pairsFlat 2 (left2 Os) ++ pairsFlat 4 (dom4 Vs) ++ tops Os Vs).Perm
      (members Os Vs) := by
  have hO : (Os.flatMap fun r => run r.1 2 r.2) = Os.flatMap fun r =>
      ((apStarts r.1 (r.2 / 2)).flatMap ap4 ++ pairsFlat 2 (leftover r.1 (r.2 / 2))) ++
        topOf r.1 2 r.2 := by
    congr 1; funext r; exact orun_shed r.1 r.2
  have hV : (Vs.flatMap fun r => run r.1 4 r.2) = Vs.flatMap fun r =>
      pairsFlat 4 (domBottoms r.1 4 (r.2 / 2)) ++ topOf r.1 4 r.2 := by
    congr 1; funext r; exact run_shed r.1 4 r.2
  have e1 : (apO Os).flatMap ap4 = Os.flatMap (fun r => (apStarts r.1 (r.2 / 2)).flatMap ap4) := by
    simp [apO, List.flatMap_assoc]
  have e2 : pairsFlat 2 (left2 Os) =
      Os.flatMap (fun r => pairsFlat 2 (leftover r.1 (r.2 / 2))) := by
    simp [left2, pairsFlat, List.flatMap_assoc]
  have e3 : pairsFlat 4 (dom4 Vs) =
      Vs.flatMap (fun r => pairsFlat 4 (domBottoms r.1 4 (r.2 / 2))) := by
    simp [dom4, pairsFlat, List.flatMap_assoc]
  have p1 := flatMap_append_perm Os
    (fun r => (apStarts r.1 (r.2 / 2)).flatMap ap4 ++ pairsFlat 2 (leftover r.1 (r.2 / 2)))
    (fun r => topOf r.1 2 r.2)
  have p2 := flatMap_append_perm Os (fun r => (apStarts r.1 (r.2 / 2)).flatMap ap4)
    (fun r => pairsFlat 2 (leftover r.1 (r.2 / 2)))
  have p3 := flatMap_append_perm Vs (fun r => pairsFlat 4 (domBottoms r.1 4 (r.2 / 2)))
    (fun r => topOf r.1 4 r.2)
  rw [members, hO, hV, e1, e2, e3, tops]
  rw [List.perm_iff_count] at p1 p2 p3 ⊢
  intro a
  have h1 := p1 a; have h2 := p2 a; have h3 := p3 a
  simp only [List.count_append] at h1 h2 h3 ⊢
  omega

/-- **The closure of the free runs with shedding.** For any free runs `Os` (step 2) and `Vs`
(step 4) and any number `f` of pairs of difference 4 to deliver, the members of the runs are:
the delivered pairs, zero-sum quads, the AP quads that are not re-cut, and the crumbs. -/
theorem closure_shed_runs (Os Vs : List (ℕ × ℕ)) (f : ℕ) :
    (pairsFlat 4 ((d4all (apO Os) (dom4 Vs) f).take f) ++
      (pairUp 4 ((d4all (apO Os) (dom4 Vs) f).drop f) ++
        pairUp 2 (left2 Os)).flatMap (List.map Prod.fst) ++
      ((apO Os).drop (recuts f (dom4 Vs).length)).flatMap ap4 ++ crumbsOf Os Vs f).Perm
    (members Os Vs) := by
  have h1 := closure_shed (apO Os) (left2 Os) (dom4 Vs) f
  have h2 := runs_shed Os Vs
  rw [crumbsOf]
  rw [List.perm_iff_count] at h1 h2 ⊢
  intro a
  have := h1 a; have := h2 a
  simp only [List.count_append] at *
  omega

/-- every crumb is a member of a free run -/
theorem mem_crumbsOf (Os Vs : List (ℕ × ℕ)) (f : ℕ) : crumbsOf Os Vs f ⊆ members Os Vs := by
  intro a ha
  exact (closure_shed_runs Os Vs f).subset (List.mem_append_right _ ha)

/-- the quads of the closure are zero-sum quads -/
theorem closure_quads_zero (Os Vs : List (ℕ × ℕ)) (f : ℕ) :
    ∀ q ∈ pairUp 4 ((d4all (apO Os) (dom4 Vs) f).drop f) ++ pairUp 2 (left2 Os),
      q.length = 4 ∧ ssum q = 0 := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact pairUp_zero 4 _ q hq
  · exact pairUp_zero 2 _ q hq

end PowerProducts.FC
