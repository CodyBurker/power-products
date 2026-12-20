import LN.Inventory

/-!
# Closure of even runs by quads (agent LN; Agent CL's Lemma 1 and Theorem 3, `cl/CLOSURE.md`)

A *pair block* `pairBlock d x y = {x, y + d ‖ x + d, y}` is the quad made of the two pairs
`{x, x+d}`, `{y, y+d}` of equal difference ("translate" reading of a quad). An *AP quad*
`apBlock x = pairBlock 2 x (x+4) = {x, x+6 ‖ x+2, x+4}` is two consecutive O-dominoes; it is
`IsAPQuad x` (the bank of `Balance.lean`).

* `pairUp_spec` (Lemma 1, constructive direction): an even list of pairs of one difference closes.
* `orun_perm`: an O-run with `k` dominoes is `⌊k/2⌋` AP quads plus, if `k` is odd, one domino.
* `closure_pairs` (Theorem 3 (a), abstract): AP quads `A`, left-over O-dominoes `L2` (even number), pairs
  of difference 4 `P4` (V-dominoes, hole pairs, …), and `f` pairs of difference 4 to deliver (the
  fives' currency): if `f ≤ |P4| + 2|A|` and `|P4| + f` is even, the union is `f` pairs of
  difference 4 plus zero-sum quads, of which `|A| − ⌈(f − |P4|)/2⌉` are AP quads (re-cut: an AP quad
  `{x,…,x+6}` is the two difference-4 pairs `{x, x+4}`, `{x+2, x+6}`).
* `closure_runs` (Theorem 3 (a) for runs): the same from a list of O-runs and V-runs given by
  `(start, number of dominoes)`, with "the number of O-dominoes is even".
* `windowQuad`, `windowQuad'` (Theorem 3 (b)): the two window quads; `run_split` to cut runs.
* `typeLaw`: a quad `a + b = c + d` of odd numbers has an even number of elements `≡ 1 (mod 4)`.
-/

namespace PowerProducts.TileFrame

open PowerProducts

/-! ## Pair blocks and AP quads -/

/-- the quad of the pairs `{x, x+d}` and `{y, y+d}`: `x + (y+d) = (x+d) + y` -/
def pairBlock (d x y : ℕ) : Block := [(x, true), (x + d, false), (y, false), (y + d, true)]

theorem pairBlock_ssum (d x y : ℕ) : ssum (pairBlock d x y) = 0 := by
  simp [pairBlock, ssum, sgn]

theorem pairBlock_exps (d x y : ℕ) : (pairBlock d x y).map Prod.fst = [x, x + d, y, y + d] := rfl

/-- the AP quad `{x, x+6 ‖ x+2, x+4}` = two consecutive O-dominoes -/
def apBlock (x : ℕ) : Block := pairBlock 2 x (x + 4)

theorem apBlock_isAPQuad (x : ℕ) : IsAPQuad x (apBlock x) := by
  refine ⟨rfl, ?_⟩
  simp only [apBlock, pairBlock_exps]
  rw [show x + 4 + 2 = x + 6 by ring]

/-- the four elements of the AP quad at `x` -/
def ap4 (x : ℕ) : List ℕ := [x, x + 2, x + 4, x + 6]

/-- the elements of pairs `{x, x+d}` -/
def pairsFlat (d : ℕ) (l : List ℕ) : List ℕ := l.flatMap fun x => [x, x + d]

/-- pair up consecutive pairs of difference `d` -/
def pairUp (d : ℕ) : List ℕ → List Block
  | x :: y :: r => pairBlock d x y :: pairUp d r
  | _ => []

theorem pairUp_spec (d : ℕ) : ∀ l : List ℕ, Even l.length →
    (∀ q ∈ pairUp d l, q.length = 4 ∧ ssum q = 0) ∧
      ((pairUp d l).flatMap (List.map Prod.fst)).Perm (pairsFlat d l)
  | [], _ => by simp [pairUp, pairsFlat]
  | [x], h => by simp at h
  | x :: y :: r, h => by
      have ih := pairUp_spec d r (by simpa [Nat.even_add_one] using h)
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [pairUp, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨rfl, pairBlock_ssum d x y⟩
        · exact ih.1 q hq
      · simp only [pairUp, List.flatMap_cons, pairBlock_exps, pairsFlat] at ih ⊢
        exact List.Perm.append_left [x, x + d, y, y + d] ih.2

/-! ## Runs -/

/-- the run `a, a+d, …, a+(len−1)d` -/
def run (a d len : ℕ) : List ℕ := (List.range len).map fun i => a + d * i

theorem run_split (a d m k : ℕ) : run a d (m + k) = run a d m ++ run (a + d * m) d k := by
  simp only [run, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]; ring

theorem run_two (a d : ℕ) : run a d 2 = [a, a + d] := by
  simp [run, List.range_succ]

/-- an O-run with `k` dominoes (`2k` elements, step 2) -/
def orun (a k : ℕ) : List ℕ := run a 2 (2 * k)

/-- a V-run with `k` dominoes (`2k` elements, step 4) -/
def vrun (a k : ℕ) : List ℕ := run a 4 (2 * k)

/-- bottoms of the dominoes of a run with `k` dominoes and step `d` -/
def domBottoms (a d k : ℕ) : List ℕ := (List.range k).map fun i => a + 2 * d * i

theorem run_dominoes (a d : ℕ) : ∀ k : ℕ, run a d (2 * k) = pairsFlat d (domBottoms a d k)
  | 0 => by simp [run, pairsFlat, domBottoms]
  | k + 1 => by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, run_split, run_dominoes a d k, run_two]
      simp only [pairsFlat, domBottoms, List.range_succ, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2 <;> ring

/-- AP-quad starts of an O-run with `k` dominoes -/
def apStarts (a k : ℕ) : List ℕ := (List.range (k / 2)).map fun j => a + 8 * j

/-- the left-over domino of an O-run with an odd number of dominoes -/
def leftover (a k : ℕ) : List ℕ := if k % 2 = 1 then [a + 4 * (k - 1)] else []

theorem run_four (b : ℕ) : run b 2 4 = ap4 b := by
  simp [run, ap4, List.range_succ]

theorem apStarts_succ (a j : ℕ) : apStarts a (2 * (j + 1)) = apStarts a (2 * j) ++ [a + 8 * j] := by
  simp [apStarts, show 2 * (j + 1) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega,
    List.range_succ]

theorem orun_even (a : ℕ) : ∀ j : ℕ, orun a (2 * j) = (apStarts a (2 * j)).flatMap ap4
  | 0 => by simp [orun, run, apStarts]
  | j + 1 => by
      have ih := orun_even a j
      unfold orun at ih ⊢
      rw [show 2 * (2 * (j + 1)) = 2 * (2 * j) + 4 by ring, run_split, ih, run_four,
        apStarts_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2; ring

/-- **An O-run is AP quads plus at most one domino.** -/
theorem orun_perm (a k : ℕ) :
    orun a k = (apStarts a k).flatMap ap4 ++ pairsFlat 2 (leftover a k) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, orun_even]
    simp [leftover, pairsFlat]
  · have h1 : apStarts a (2 * j + 1) = apStarts a (2 * j) := by
      simp [apStarts, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega]
    rw [h1, ← orun_even]
    simp only [orun, leftover, pairsFlat, show (2 * j + 1) % 2 = 1 by omega, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show 2 * (2 * j + 1) = 2 * (2 * j) + 2 by ring, run_split, run_two,
      show a + 2 * (2 * (2 * j)) = a + 4 * (2 * j + 1 - 1) by omega]

/-! ## Theorem 3 (a), abstract form -/

theorem pairsFlat_append (d : ℕ) (l m : List ℕ) :
    pairsFlat d (l ++ m) = pairsFlat d l ++ pairsFlat d m := by
  simp [pairsFlat]

theorem recut_perm (A : List ℕ) :
    (pairsFlat 4 (A.flatMap fun x => [x, x + 2])).Perm (A.flatMap ap4) := by
  induction A with
  | nil => simp [pairsFlat]
  | cons x A ih =>
      simp only [pairsFlat, List.flatMap_cons, List.flatMap_append] at ih ⊢
      refine List.Perm.append ?_ ih
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, ap4]
      rw [show x + 2 + 4 = x + 6 by ring]
      exact List.Perm.cons _ (List.Perm.swap (x + 2) (x + 4) [x + 6])

theorem apBlocks_spec (xs : List ℕ) :
    List.Forall₂ IsAPQuad xs (xs.map apBlock) ∧ (∀ q ∈ xs.map apBlock, ssum q = 0) ∧
      ((xs.map apBlock).flatMap (List.map Prod.fst)) = xs.flatMap ap4 := by
  refine ⟨?_, ?_, ?_⟩
  · induction xs with
    | nil => exact List.Forall₂.nil
    | cons x xs ih => exact List.Forall₂.cons (apBlock_isAPQuad x) ih
  · intro q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hq
    exact pairBlock_ssum _ _ _
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.flatMap_cons, ih, apBlock, pairBlock_exps, ap4]

/-- **Closure (CL's Theorem 3 (a), abstract).** AP quads `A`, an even number of left-over
O-dominoes `L2`, pairs of difference 4 `P4`; deliver `f` pairs of difference 4 (`Fp`, by their
lower elements). The rest closes into zero-sum quads `Q` and AP quads `Qa` (starts `xs`). -/
theorem closure_pairs (A L2 P4 : List ℕ) (f : ℕ) (hL2 : Even L2.length)
    (hf : f ≤ P4.length + 2 * A.length) (hpar : Even (P4.length + f)) :
    ∃ (Fp : List ℕ) (Q : List Block) (xs : List ℕ),
      Fp.length = f ∧ (∀ q ∈ Q, q.length = 4 ∧ ssum q = 0) ∧
      xs.length + (f - P4.length) / 2 = A.length ∧
      (pairsFlat 4 Fp ++ Q.flatMap (List.map Prod.fst) ++ xs.flatMap ap4).Perm
        (A.flatMap ap4 ++ pairsFlat 2 L2 ++ pairsFlat 4 P4) := by
  obtain ⟨h2, h2p⟩ := pairUp_spec 2 L2 hL2
  by_cases hle : f ≤ P4.length
  · have hd : Even (P4.drop f).length := by
      rw [List.length_drop]
      obtain ⟨r, hr⟩ := hpar
      exact ⟨r - f, by omega⟩
    obtain ⟨h4, h4p⟩ := pairUp_spec 4 (P4.drop f) hd
    refine ⟨P4.take f, pairUp 4 (P4.drop f) ++ pairUp 2 L2, A, by simp; omega, ?_, by omega, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact h4 q hq
      · exact h2 q hq
    · have ht : P4 = P4.take f ++ P4.drop f := (List.take_append_drop f P4).symm
      rw [List.flatMap_append]
      have e : pairsFlat 4 P4 = pairsFlat 4 (P4.take f) ++ pairsFlat 4 (P4.drop f) := by
        conv_lhs => rw [ht]
        exact pairsFlat_append 4 _ _
      rw [e]
      have h4p' := h4p; have h2p' := h2p
      rw [List.perm_iff_count] at h4p' h2p' ⊢
      intro a
      have := h4p' a; have := h2p' a
      simp only [List.count_append] at *
      omega
  · set r := (f - P4.length) / 2
    have hr : f = P4.length + 2 * r := by
      obtain ⟨t, ht⟩ := hpar; omega
    have hrA : r ≤ A.length := by omega
    refine ⟨P4 ++ (A.take r).flatMap (fun x => [x, x + 2]), pairUp 2 L2, A.drop r, ?_, h2, ?_, ?_⟩
    · simp [List.length_flatMap]; omega
    · simp [List.length_drop]; omega
    · have hA : A.flatMap ap4 = (A.take r).flatMap ap4 ++ (A.drop r).flatMap ap4 := by
        rw [← List.flatMap_append, List.take_append_drop]
      rw [hA, pairsFlat_append]
      have hrc := recut_perm (A.take r)
      rw [List.perm_iff_count] at hrc h2p ⊢
      intro a
      have := hrc a; have := h2p a
      simp only [List.count_append] at *
      omega

theorem flatMap_append_perm {α β : Type} [BEq β] [LawfulBEq β] (l : List α) (f g : α → List β) :
    (l.flatMap f ++ l.flatMap g).Perm (l.flatMap fun a => f a ++ g a) := by
  rw [List.perm_iff_count]
  intro b
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, List.count_append] at ih ⊢
      omega

/-- **Closure of runs (CL's Theorem 3 (a)).** O-runs and V-runs given by `(start, dominoes)`, extra
pairs of difference 4 `H` (hole pairs), `f` pairs of difference 4 to deliver. If the number of
O-dominoes is even, `f ≤ #(V-dominoes) + |H| + 2·#(AP quads)` and `f ≡ #V-dominoes + |H|
(mod 2)`, the union of the runs and of `H` is `f` difference-4 pairs plus zero-sum quads; the AP
quads that remain (`xs`) are the bank. -/
theorem closure_runs (Os Vs : List (ℕ × ℕ)) (H : List ℕ) (f : ℕ)
    (ho : Even (Os.map Prod.snd).sum)
    (hf : f ≤ (Vs.map Prod.snd).sum + H.length + 2 * (Os.flatMap fun r => apStarts r.1 r.2).length)
    (hpar : Even ((Vs.map Prod.snd).sum + H.length + f)) :
    ∃ (Fp : List ℕ) (Q : List Block) (xs : List ℕ),
      Fp.length = f ∧ (∀ q ∈ Q, q.length = 4 ∧ ssum q = 0) ∧
      xs.length + (f - ((Vs.map Prod.snd).sum + H.length)) / 2 =
        (Os.flatMap fun r => apStarts r.1 r.2).length ∧
      (pairsFlat 4 Fp ++ Q.flatMap (List.map Prod.fst) ++ xs.flatMap ap4).Perm
        (Os.flatMap (fun r => orun r.1 r.2) ++ Vs.flatMap (fun r => vrun r.1 r.2) ++ pairsFlat 4 H) := by
  set A := Os.flatMap fun r => apStarts r.1 r.2
  set L2 := Os.flatMap fun r => leftover r.1 r.2
  set P4 := Vs.flatMap (fun r => domBottoms r.1 4 r.2) ++ H
  have hP4 : P4.length = (Vs.map Prod.snd).sum + H.length := by
    simp [P4, domBottoms, List.length_flatMap]
  have hL2 : Even L2.length := by
    have key : ∀ Os : List (ℕ × ℕ), (Os.flatMap fun r => leftover r.1 r.2).length % 2 =
        (Os.map Prod.snd).sum % 2 := by
      intro Os
      induction Os with
      | nil => simp
      | cons r Os ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
          unfold leftover at ih ⊢
          split_ifs with h <;> simp only [List.length_cons, List.length_nil] <;> omega
    rw [Nat.even_iff, key]; exact Nat.even_iff.1 ho
  obtain ⟨Fp, Q, xs, h1, h2, h3, h4⟩ := closure_pairs A L2 P4 f hL2 (by omega) (by rw [hP4]; exact hpar)
  refine ⟨Fp, Q, xs, h1, h2, by rw [← hP4]; exact h3, h4.trans ?_⟩
  have hO : (Os.flatMap fun r => orun r.1 r.2) =
      Os.flatMap fun r => (apStarts r.1 r.2).flatMap ap4 ++ pairsFlat 2 (leftover r.1 r.2) := by
    congr 1; funext r; exact orun_perm r.1 r.2
  have hV : (Vs.flatMap fun r => vrun r.1 r.2) = pairsFlat 4 (Vs.flatMap fun r => domBottoms r.1 4 r.2) := by
    simp only [pairsFlat, List.flatMap_assoc]
    congr 1; funext r; exact run_dominoes r.1 4 r.2
  have e1 : A.flatMap ap4 = Os.flatMap (fun r => (apStarts r.1 r.2).flatMap ap4) := by
    simp [A, List.flatMap_assoc]
  have e2 : pairsFlat 2 L2 = Os.flatMap (fun r => pairsFlat 2 (leftover r.1 r.2)) := by
    simp [L2, pairsFlat, List.flatMap_assoc]
  have e3 : (Os.flatMap (fun r => (apStarts r.1 r.2).flatMap ap4) ++
      Os.flatMap (fun r => pairsFlat 2 (leftover r.1 r.2))).Perm
      (Os.flatMap fun r => (apStarts r.1 r.2).flatMap ap4 ++ pairsFlat 2 (leftover r.1 r.2)) := by
    exact flatMap_append_perm Os _ _
  rw [hO, hV, pairsFlat_append, e1, e2]
  rw [List.perm_iff_count] at e3 ⊢
  intro a
  have := e3 a
  simp only [List.count_append] at this ⊢
  omega

/-! ## Window quads (Theorem 3 (b)) and the type law -/

/-- `{w, w+4 ‖ w+1, w+3}` -/
def windowQuad (w : ℕ) : Block := [(w, true), (w + 4, true), (w + 1, false), (w + 3, false)]

/-- `{w, w+4 ‖ w−1, w+5}` (for `w ≥ 1`) -/
def windowQuad' (w : ℕ) : Block := [(w, true), (w + 4, true), (w - 1, false), (w + 5, false)]

theorem windowQuad_ssum (w : ℕ) : ssum (windowQuad w) = 0 := by
  simp [windowQuad, ssum, sgn]; ring

theorem windowQuad'_ssum (w : ℕ) (hw : 1 ≤ w) : ssum (windowQuad' w) = 0 := by
  simp [windowQuad', ssum, sgn]; push_cast [Nat.cast_sub hw]; ring

/-- **Type law** (CL §2.2): a quad `a + b = c + d` of odd numbers has an even number of
elements `≡ 1 (mod 4)`. -/
theorem typeLaw (a b c d : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (h : a + b = c + d) :
    Even ((if a % 4 = 1 then 1 else 0) + (if b % 4 = 1 then 1 else 0) +
      (if c % 4 = 1 then 1 else 0) + (if d % 4 = 1 then 1 else 0)) := by
  rw [Nat.even_iff]
  split_ifs <;> omega

/-- The two additive invariants of a quad (CL's Theorem 2, necessity): a quad has an even number
of odd elements. -/
theorem quad_odd_even (a b c d : ℕ) (h : a + b = c + d) :
    Even ((if a % 2 = 1 then 1 else 0) + (if b % 2 = 1 then 1 else 0) +
      (if c % 2 = 1 then 1 else 0) + (if d % 2 = 1 then 1 else 0)) := by
  rw [Nat.even_iff]
  split_ifs <;> omega

/-- Window, first form: the O-domino `{w+1, w+3}` at domino index `i` of an O-run is cut out
(it joins the V-domino `{w, w+4}` in `windowQuad w`); the rest is two O-runs. -/
theorem orun_window (a k i w : ℕ) (hi : i < k) (hw : w + 1 = a + 4 * i) :
    orun a k = orun a i ++ [w + 1, w + 3] ++ orun (w + 5) (k - i - 1) := by
  unfold orun
  rw [show 2 * k = 2 * i + (2 + 2 * (k - i - 1)) by omega, run_split, run_split, run_two,
    show a + 2 * (2 * i) = w + 1 by omega, show w + 1 + 2 * 2 = w + 5 by omega,
    show w + 1 + 2 = w + 3 by omega, List.append_assoc]

/-- Window, second form: the O-elements `w−1`, `w+5` (dominoes `i`, `i+1` of an O-run start at
`w−1`, `w+3`) join `{w, w+4}` in `windowQuad' w`; `{w+1, w+3}` becomes a left-over domino. -/
theorem orun_window' (a k i w : ℕ) (hi : i + 1 < k) (hw : w = a + 4 * i + 1) :
    orun a k = orun a i ++ [w - 1, w + 1] ++ [w + 3, w + 5] ++ orun (w + 7) (k - i - 2) := by
  unfold orun
  rw [show 2 * k = 2 * i + (2 + (2 + 2 * (k - i - 2))) by omega, run_split, run_split,
    run_split, run_two, run_two, show a + 2 * (2 * i) = w - 1 by omega,
    show w - 1 + 2 * 2 = w + 3 by omega, show w + 3 + 2 * 2 = w + 7 by omega,
    show w - 1 + 2 = w + 1 by omega, show w + 3 + 2 = w + 5 by omega]
  simp only [List.append_assoc]

end PowerProducts.TileFrame
