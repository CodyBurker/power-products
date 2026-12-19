import Mathlib.Tactic

/-!
# Design L, obligation 5: cutting one run into block quads

A *run* is `lo, lo+d, …` with `len` elements (`run d lo len`); in the interval form
`{lo, lo+d, … ≤ hi}` it has `len = (hi - lo) / d + 1` elements (`mem_run_interval`).
It is cut from the left into `len / 4` block quads `{x, x+3d | x+d, x+2d}` in the order
`(+,−,−,+)` and a remainder of `len % 4` elements.

Main results:
* `cut_cover`: `run d lo len = exps (cutQuads d lo (len / 4)) ++ remainder d lo len`
  (equality of lists, hence an exact partition); `mem_cut` is the membership form;
* `cutQuads_length`, `remainder_length`: `len / 4` quads, `len % 4` remaining elements;
* `cutQuads_ok`: every quad is `ZeroSum` with `(gDefect g).natAbs = 4 * d`;
* `remainder_cases`: the remainder is `[]`, `[a]`, `[a, a+d]` or `[a, a+d, a+2d]`.

The definitions `SignedGroup … gDefect` are verbatim copies of those in
`research/binary_final/Obligations.lean` (branch `exp/binary-final`), repeated so that this
file checks on its own.
-/

namespace DesignL.RunCut

abbrev SignedGroup := List (ℕ × Bool)

def lhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => t.2)).map Prod.fst).sum

def rhsSum (g : SignedGroup) : ℕ := ((g.filter (fun t => !t.2)).map Prod.fst).sum

def ZeroSum (g : SignedGroup) : Prop := lhsSum g = rhsSum g

def defectAt : ℕ → SignedGroup → ℤ
  | _, [] => 0
  | s, (e, b) :: g => (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)) + defectAt (s + 1) g

def gDefect (g : SignedGroup) : ℤ := defectAt 0 g

/-- the run `lo, lo + d, …` with `n` elements -/
def run (d : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | lo, n + 1 => lo :: run d (lo + d) n

/-- the block quad `{x, x+3d | x+d, x+2d}` in increasing order, signs `(+,−,−,+)` -/
def blockQuad (x d : ℕ) : SignedGroup :=
  [(x, true), (x + d, false), (x + 2 * d, false), (x + 3 * d, true)]

/-- `q` consecutive block quads starting at `lo` -/
def cutQuads (d : ℕ) : ℕ → ℕ → List SignedGroup
  | _, 0 => []
  | lo, q + 1 => blockQuad lo d :: cutQuads d (lo + 4 * d) q

/-- the exponents of a list of groups, in order -/
def exps (gs : List SignedGroup) : List ℕ := gs.flatMap (fun g => g.map Prod.fst)

/-- first element after the block quads -/
def remStart (d lo len : ℕ) : ℕ := lo + 4 * d * (len / 4)

/-- what the block quads leave: the last `len % 4` elements of the run -/
def remainder (d lo len : ℕ) : List ℕ := run d (remStart d lo len) (len % 4)

theorem run_length (d : ℕ) : ∀ (n lo : ℕ), (run d lo n).length = n
  | 0, _ => rfl
  | n + 1, lo => by simp [run, run_length d n]

theorem mem_run (d : ℕ) : ∀ (n lo x : ℕ), x ∈ run d lo n ↔ ∃ i, i < n ∧ x = lo + d * i
  | 0, lo, x => by simp [run]
  | n + 1, lo, x => by
      simp only [run, List.mem_cons, mem_run d n]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨i + 1, by omega, by ring⟩
      · rintro ⟨i, hi, rfl⟩
        rcases i with _ | i
        · left; simp
        · right; exact ⟨i, by omega, by ring⟩

/-- interval form of a run: `{lo, lo + d, … ≤ hi}` -/
theorem mem_run_interval (d lo hi x : ℕ) (hd : 0 < d) (hlo : lo ≤ hi) :
    x ∈ run d lo ((hi - lo) / d + 1) ↔ lo ≤ x ∧ x ≤ hi ∧ d ∣ (x - lo) := by
  rw [mem_run]
  constructor
  · rintro ⟨i, hi', rfl⟩
    have h1 : i ≤ (hi - lo) / d := by omega
    have h2 : i * d ≤ hi - lo := (Nat.le_div_iff_mul_le hd).mp h1
    have h3 : d * i = i * d := Nat.mul_comm d i
    refine ⟨by omega, by omega, ?_⟩
    have h4 : lo + d * i - lo = d * i := by omega
    rw [h4]
    exact Dvd.intro i rfl
  · rintro ⟨h1, h2, i, hi'⟩
    refine ⟨i, ?_, by omega⟩
    have h3 : i * d ≤ hi - lo := by
      have : i * d = d * i := Nat.mul_comm i d
      omega
    have h4 : i ≤ (hi - lo) / d := (Nat.le_div_iff_mul_le hd).mpr h3
    omega

theorem run_add (d : ℕ) :
    ∀ (a b lo : ℕ), run d lo (a + b) = run d lo a ++ run d (lo + d * a) b
  | 0, b, lo => by simp [run]
  | a + 1, b, lo => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      have e : lo + d + d * a = lo + d * (a + 1) := by ring
      rw [h]
      show lo :: run d (lo + d) (a + b) = (lo :: run d (lo + d) a) ++ run d (lo + d * (a + 1)) b
      rw [run_add d a b (lo + d), e]
      rfl

theorem blockQuad_ok (x d : ℕ) :
    ZeroSum (blockQuad x d) ∧ (gDefect (blockQuad x d)).natAbs = 4 * d := by
  constructor
  · simp [blockQuad, ZeroSum, lhsSum, rhsSum]; omega
  · simp [blockQuad, gDefect, defectAt]; omega

theorem blockQuad_exps (x d : ℕ) : (blockQuad x d).map Prod.fst = run d x 4 := by
  have h2 : x + 2 * d = x + d + d := by ring
  have h3 : x + 3 * d = x + d + d + d := by ring
  show [x, x + d, x + 2 * d, x + 3 * d] = [x, x + d, x + d + d, x + d + d + d]
  rw [h2, h3]

theorem exps_cutQuads (d : ℕ) : ∀ (q lo : ℕ), exps (cutQuads d lo q) = run d lo (4 * q)
  | 0, lo => by simp [exps, cutQuads, run]
  | q + 1, lo => by
      have h : 4 * (q + 1) = 4 + 4 * q := by ring
      have e : lo + d * 4 = lo + 4 * d := by ring
      rw [h, run_add, e, ← exps_cutQuads d q (lo + 4 * d), ← blockQuad_exps]
      simp [exps, cutQuads]

/-- **(a)** the run is the exponents of its block quads followed by the remainder -/
theorem cut_cover (d lo len : ℕ) :
    run d lo len = exps (cutQuads d lo (len / 4)) ++ remainder d lo len := by
  have h : len = 4 * (len / 4) + len % 4 := (Nat.div_add_mod len 4).symm
  have e : lo + d * (4 * (len / 4)) = lo + 4 * d * (len / 4) := by ring
  conv_lhs => rw [h]
  rw [run_add, e, exps_cutQuads]
  rfl

/-- **(a)**, membership form -/
theorem mem_cut (d lo len x : ℕ) :
    x ∈ run d lo len ↔ x ∈ exps (cutQuads d lo (len / 4)) ∨ x ∈ remainder d lo len := by
  rw [cut_cover, List.mem_append]

/-- **(b)** the number of block quads -/
theorem cutQuads_length (d : ℕ) : ∀ (q lo : ℕ), (cutQuads d lo q).length = q
  | 0, _ => rfl
  | q + 1, lo => by simp [cutQuads, cutQuads_length d q]

/-- **(b)** the remainder has `len % 4` elements -/
theorem remainder_length (d lo len : ℕ) : (remainder d lo len).length = len % 4 :=
  run_length d _ _

theorem mem_cutQuads (d : ℕ) :
    ∀ (q lo : ℕ) (g : SignedGroup), g ∈ cutQuads d lo q → ∃ t, t < q ∧ g = blockQuad (lo + 4 * d * t) d
  | 0, lo, g, h => by simp [cutQuads] at h
  | q + 1, lo, g, h => by
      simp only [cutQuads, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨t, ht, rfl⟩ := mem_cutQuads d q (lo + 4 * d) g h
        refine ⟨t + 1, by omega, ?_⟩
        have e : lo + 4 * d + 4 * d * t = lo + 4 * d * (t + 1) := by ring
        rw [e]

/-- **(c)** every block quad of the cut is zero-sum and has 2-adic size `4d` -/
theorem cutQuads_ok (d q lo : ℕ) (g : SignedGroup) (h : g ∈ cutQuads d lo q) :
    ZeroSum g ∧ (gDefect g).natAbs = 4 * d := by
  obtain ⟨t, -, rfl⟩ := mem_cutQuads d q lo g h
  exact blockQuad_ok _ d

/-- the remainder: nothing, a single, a domino, or a domino and a single -/
theorem remainder_cases (d lo len : ℕ) :
    remainder d lo len = [] ∨ remainder d lo len = [remStart d lo len] ∨
      remainder d lo len = [remStart d lo len, remStart d lo len + d] ∨
      remainder d lo len =
        [remStart d lo len, remStart d lo len + d, remStart d lo len + d + d] := by
  have h : len % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold remainder
  generalize len % 4 = r at h
  interval_cases r <;> simp [run]

/-! ## The form used in `research/binary_final/DesignL.lean`

Verbatim copies of `quad`, `runCount`, `runQuads`, `runRest`, `runSpare`, `runJunk` (there a run
is a triple `(lo, hi, d)`, and `quad` has the opposite side convention). `runPieces_eq` is the
lemma asked for in HANDOFF.md (`runPieces_perm`), as an equality of lists. -/

def quadA (x d : ℕ) : SignedGroup := [(x, false), (x + d, true), (x + 2 * d, true), (x + 3 * d, false)]

def runCount (r : ℕ × ℕ × ℕ) : ℕ := (r.2.1 - r.1) / r.2.2 + 1

def runQuads (r : ℕ × ℕ × ℕ) : List SignedGroup :=
  (List.range (runCount r / 4)).map fun t => quadA (r.1 + 4 * r.2.2 * t) r.2.2

def runRest (r : ℕ × ℕ × ℕ) : ℕ := r.1 + 4 * r.2.2 * (runCount r / 4)

def runSpare (r : ℕ × ℕ × ℕ) : List ℕ := if 2 ≤ runCount r % 4 then [runRest r] else []

def runJunk (r : ℕ × ℕ × ℕ) : List ℕ :=
  if runCount r % 4 = 1 then [runRest r]
  else if runCount r % 4 = 3 then [runRest r + 2 * r.2.2] else []

theorem run_eq_range' (d : ℕ) : ∀ (n lo : ℕ), run d lo n = List.range' lo n d
  | 0, lo => by simp [run]
  | n + 1, lo => by simp [run, List.range'_succ, run_eq_range' d n]

theorem quadA_exps (x d : ℕ) : (quadA x d).map Prod.fst = run d x 4 := by
  have h2 : x + 2 * d = x + d + d := by ring
  have h3 : x + 3 * d = x + d + d + d := by ring
  show [x, x + d, x + 2 * d, x + 3 * d] = [x, x + d, x + d + d, x + d + d + d]
  rw [h2, h3]

theorem rangeQuads_exps (d lo : ℕ) : ∀ q : ℕ,
    ((List.range q).map fun t => quadA (lo + 4 * d * t) d).flatMap (fun g => g.map Prod.fst)
      = run d lo (4 * q)
  | 0 => by simp [run]
  | q + 1 => by
      have h : 4 * (q + 1) = 4 * q + 4 := by ring
      have e : lo + d * (4 * q) = lo + 4 * d * q := by ring
      rw [List.range_succ, List.map_append, List.flatMap_append, rangeQuads_exps d lo q, h,
        run_add, e]
      simp [quadA_exps]

/-- the number of block quads of a run -/
theorem runQuads_length (r : ℕ × ℕ × ℕ) : (runQuads r).length = runCount r / 4 := by
  simp [runQuads]

/-- **(a)** for a run `(lo, hi, d)`: the exponents of the block quads, then the two cells of the
spare domino (if any), then the single (if any), are exactly `lo, lo+d, …` (`runCount` terms). -/
theorem runPieces_eq (r : ℕ × ℕ × ℕ) :
    (runQuads r).flatMap (fun g => g.map Prod.fst) ++
        (runSpare r).flatMap (fun A => [A, A + r.2.2]) ++ runJunk r
      = List.range' r.1 (runCount r) r.2.2 := by
  obtain ⟨lo, hi, d⟩ := r
  simp only [runQuads, runSpare, runJunk, runRest]
  set c := runCount (lo, hi, d) with hc
  have h : c = 4 * (c / 4) + c % 4 := (Nat.div_add_mod c 4).symm
  have e : lo + d * (4 * (c / 4)) = lo + 4 * d * (c / 4) := by ring
  rw [← run_eq_range', rangeQuads_exps]
  conv_rhs => rw [h, run_add, e]
  rw [List.append_assoc]
  congr 1
  have h4 : c % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize c % 4 = t at h4 ⊢
  interval_cases t <;> simp [run]
  omega

/-- membership form of `runPieces_eq`, with the interval description of the run -/
theorem mem_runPieces (r : ℕ × ℕ × ℕ) (hd : 0 < r.2.2) (hlo : r.1 ≤ r.2.1) (x : ℕ) :
    (x ∈ (runQuads r).flatMap (fun g => g.map Prod.fst) ∨
        x ∈ (runSpare r).flatMap (fun A => [A, A + r.2.2]) ∨ x ∈ runJunk r)
      ↔ r.1 ≤ x ∧ x ≤ r.2.1 ∧ r.2.2 ∣ (x - r.1) := by
  rw [← mem_run_interval r.2.2 r.1 r.2.1 x hd hlo, run_eq_range', ← runCount, ← runPieces_eq]
  simp only [List.mem_append, or_assoc]

/-! ## Pairing the spare dominoes (`loose`, `pairUp` copied verbatim from `DesignL.lean`) -/

def loose (A B d : ℕ) : SignedGroup := [(A + d, true), (A, false), (B + d, false), (B, true)]

def pairUp (d : ℕ) : List ℕ → List SignedGroup × List ℕ
  | A :: B :: l => (loose A B d :: (pairUp d l).1, (pairUp d l).2)
  | [A] => ([], [A, A + d])
  | [] => ([], [])

/-- the loose quads and the left-over cells use exactly the cells of the spare dominoes -/
theorem pairUp_perm (d : ℕ) : ∀ l : List ℕ,
    List.Perm (exps (pairUp d l).1 ++ (pairUp d l).2) (l.flatMap fun A => [A, A + d])
  | A :: B :: l => by
      have ih := pairUp_perm d l
      have h1 : List.Perm [A + d, A, B + d, B] [A, A + d, B, B + d] :=
        (List.Perm.swap A (A + d) _).trans (((List.Perm.swap B (B + d) []).cons _).cons _)
      have h2 := h1.append ih
      simp only [pairUp, exps, loose, List.flatMap_cons, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append] at h2 ⊢
      exact h2
  | [A] => by simp [pairUp, exps]
  | [] => by simp [pairUp, exps]

/-- the number of loose quads -/
theorem pairUp_fst_length (d : ℕ) : ∀ l : List ℕ, (pairUp d l).1.length = l.length / 2
  | A :: B :: l => by simp [pairUp, pairUp_fst_length d l]; omega
  | [A] => by simp [pairUp]
  | [] => by simp [pairUp]

/-- at most one domino is left over, and only if the number of spare dominoes is odd -/
theorem pairUp_snd_length (d : ℕ) : ∀ l : List ℕ, (pairUp d l).2.length = 2 * (l.length % 2)
  | A :: B :: l => by simp [pairUp, pairUp_snd_length d l]; omega
  | [A] => by simp [pairUp]
  | [] => by simp [pairUp]

end DesignL.RunCut

#print axioms DesignL.RunCut.pairUp_perm
#print axioms DesignL.RunCut.pairUp_fst_length
#print axioms DesignL.RunCut.pairUp_snd_length

#print axioms DesignL.RunCut.runPieces_eq
#print axioms DesignL.RunCut.mem_runPieces
#print axioms DesignL.RunCut.runQuads_length

#print axioms DesignL.RunCut.mem_run_interval
#print axioms DesignL.RunCut.cut_cover
#print axioms DesignL.RunCut.mem_cut
#print axioms DesignL.RunCut.cutQuads_length
#print axioms DesignL.RunCut.remainder_length
#print axioms DesignL.RunCut.cutQuads_ok
#print axioms DesignL.RunCut.remainder_cases
