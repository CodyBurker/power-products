import LN.Chains

/-!
# The tile families of the slide design as runs (agent LN, round 4, task 2)

Blocks (signed exponent lists, `true` = left side), each with its `ssum = 0` lemma, its length and
its exact `D = wsum 0` (task 4 uses the `D` formulas):

* `tripleBlock s v = {s, v ‖ s+v}` in the order `s+, (s+v)−, v+`:  `D = v − s`;
* `tripleBlock' s v`, the same triple in the order `(s+v)−, v+, s+`:  `D = v + 2s`;
* `fiveBlock s v x = {s, v, x+4 ‖ s+v+4, x}` in the order `s+, (s+v+4)−, v+, (x+4)+, x−`:
  `D = v − s − x + 8`;
* `six1 y` (window `[y, y+7]`, `y ≡ 1 mod 4`): `{y+1, y+6, y+2 ‖ y, y+4, y+5}`, `D = y`;
* `six3 y` (window `[y, y+7]`, `y ≡ 3 mod 4`): `{y+4, y+7, y ‖ y+6, y+2, y+3}`, `D = y`.

Runs (the exponent multiset of a run is a union of `run`s, up to permutation):

* `aTriples s0 vb k`: the A-run, triples `(s0 + 2i, vb + 4(k−1−i) ‖ ·)`, `i < k`;
  `aTriples_exps`: exps `~ run s0 2 k ++ run vb 4 k ++ run (s0 + vb + 2(k−1)) 2 k`.
* `aFives s0 vb xs`: the same pairs as fives with `b` shifted by 4 and the difference-4 pairs
  `{x, x+4}`, `x ∈ xs`; `aFives_exps`.
* `cTriples s0 b0 k`: the C-run, triples `(s0 + 2j, b0 + 2j ‖ s0 + b0 + 4j)`; `cTriples_exps`:
  exps `~ run s0 2 k ++ run b0 2 k ++ run (s0 + b0) 4 k`.
* `sixes1 y H`, `sixes3 y H`: `H` sixes on the windows `[y + 8j, y + 8j + 7]`; exps
  `~ run y 2 (4H) ++ run (y+1) 4 (2H)` (form 1), `~ run y 2 (4H) ++ run (y+3) 4 (2H)` (form 3).
-/

namespace PowerProducts.TileFrame

/-- exponents of a list of blocks -/
def bexps (bs : List Block) : List ℕ := bs.flatMap (List.map Prod.fst)

theorem bexps_append (a b : List Block) : bexps (a ++ b) = bexps a ++ bexps b := by
  simp [bexps]

theorem bexps_cons (b : Block) (bs : List Block) : bexps (b :: bs) = b.map Prod.fst ++ bexps bs := by
  simp [bexps]

/-! ## Generic permutation helpers -/

theorem perm_flatMap_append {α β : Type*} [DecidableEq β] (l : List α) (A B : α → List β) :
    (l.flatMap fun j => A j ++ B j).Perm (l.flatMap A ++ l.flatMap B) := by
  rw [List.perm_iff_count]
  intro x
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.count_append] at ih ⊢; omega

theorem perm_flatMap_three {α β : Type*} [DecidableEq β] (l : List α) (f g h : α → β) :
    (l.flatMap fun j => [f j, g j, h j]).Perm (l.map f ++ l.map g ++ l.map h) := by
  rw [List.perm_iff_count]
  intro x
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.count_append, List.count_cons,
      List.cons_append, List.nil_append] at ih ⊢
    omega

/-- a run of length `m * k` is `k` consecutive runs of length `m` -/
theorem run_mul (a d m : ℕ) : ∀ k, run a d (m * k) = (List.range k).flatMap fun j => run (a + d * m * j) d m
  | 0 => by simp [run]
  | k + 1 => by
    rw [Nat.mul_succ, run_split, run_mul a d m k, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 2
    ring

theorem run_congr_start {a b d len : ℕ} (h : len = 0 ∨ a = b) : run a d len = run b d len := by
  rcases h with rfl | rfl <;> simp [run]

/-! ## Blocks -/

/-- `{s, v ‖ s+v}`, order `s+, (s+v)−, v+` -/
def tripleBlock (s v : ℕ) : Block := [(s, true), (s + v, false), (v, true)]

/-- `{s, v ‖ s+v}`, order `(s+v)−, v+, s+` -/
def tripleBlock' (s v : ℕ) : Block := [(s + v, false), (v, true), (s, true)]

/-- `{s, v, x+4 ‖ s+v+4, x}`, order `s+, (s+v+4)−, v+, (x+4)+, x−` -/
def fiveBlock (s v x : ℕ) : Block := [(s, true), (s + v + 4, false), (v, true), (x + 4, true), (x, false)]

/-- the six on the window `[y, y+7]`, `y ≡ 1 (mod 4)`: order `(y+1)+, y−, (y+4)−, (y+6)+, (y+5)−, (y+2)+` -/
def six1 (y : ℕ) : Block :=
  [(y + 1, true), (y, false), (y + 4, false), (y + 6, true), (y + 5, false), (y + 2, true)]

/-- the six on the window `[y, y+7]`, `y ≡ 3 (mod 4)`: order `(y+6)−, (y+4)+, (y+7)+, (y+2)−, (y+3)−, y+` -/
def six3 (y : ℕ) : Block :=
  [(y + 6, false), (y + 4, true), (y + 7, true), (y + 2, false), (y + 3, false), (y, true)]

theorem tripleBlock_ssum (s v : ℕ) : ssum (tripleBlock s v) = 0 := by
  simp [tripleBlock, ssum, sgn]
theorem tripleBlock'_ssum (s v : ℕ) : ssum (tripleBlock' s v) = 0 := by
  simp [tripleBlock', ssum, sgn]; ring
theorem fiveBlock_ssum (s v x : ℕ) : ssum (fiveBlock s v x) = 0 := by
  simp [fiveBlock, ssum, sgn]; ring
theorem six1_ssum (y : ℕ) : ssum (six1 y) = 0 := by
  simp [six1, ssum, sgn]; ring
theorem six3_ssum (y : ℕ) : ssum (six3 y) = 0 := by
  simp [six3, ssum, sgn]; ring

/-- `sixBlock_ssum`: both forms of the six are zero-sum -/
theorem sixBlock_ssum (y : ℕ) : ssum (six1 y) = 0 ∧ ssum (six3 y) = 0 := ⟨six1_ssum y, six3_ssum y⟩

theorem tripleBlock_length (s v : ℕ) : (tripleBlock s v).length = 3 := rfl
theorem tripleBlock'_length (s v : ℕ) : (tripleBlock' s v).length = 3 := rfl
theorem fiveBlock_length (s v x : ℕ) : (fiveBlock s v x).length = 5 := rfl
theorem six1_length (y : ℕ) : (six1 y).length = 6 := rfl
theorem six3_length (y : ℕ) : (six3 y).length = 6 := rfl

theorem tripleBlock_D (s v : ℕ) : wsum 0 (tripleBlock s v) = (v : ℤ) - s := by
  simp [tripleBlock, wsum, sgn]; ring
theorem tripleBlock'_D (s v : ℕ) : wsum 0 (tripleBlock' s v) = (v : ℤ) + 2 * s := by
  simp [tripleBlock', wsum, sgn]
theorem fiveBlock_D (s v x : ℕ) : wsum 0 (fiveBlock s v x) = (v : ℤ) - s - x + 8 := by
  simp [fiveBlock, wsum, sgn]; ring
theorem six1_D (y : ℕ) : wsum 0 (six1 y) = (y : ℤ) := by
  simp [six1, wsum, sgn]; ring
theorem six3_D (y : ℕ) : wsum 0 (six3 y) = (y : ℤ) := by
  simp [six3, wsum, sgn]; ring

/-! ## The C-run -/

/-- the C-run: triples `(s0 + 2j, b0 + 2j ‖ s0 + b0 + 4j)`, `j < k` -/
def cTriples (s0 b0 k : ℕ) : List Block := (List.range k).map fun j => tripleBlock (s0 + 2 * j) (b0 + 2 * j)

theorem cTriples_exps (s0 b0 k : ℕ) :
    (bexps (cTriples s0 b0 k)).Perm (run s0 2 k ++ run b0 2 k ++ run (s0 + b0) 4 k) := by
  have e : bexps (cTriples s0 b0 k) = (List.range k).flatMap
      fun j => [s0 + 2 * j, s0 + b0 + 4 * j, b0 + 2 * j] := by
    simp only [bexps, cTriples, List.flatMap_map, tripleBlock, List.map_cons, List.map_nil]
    congr 1; funext j; congr 2; ring
  rw [e]
  refine (perm_flatMap_three _ _ _ _).trans ?_
  simp only [run]
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

/-! ## The A-run -/

/-- the pairs `(s, v)` of the A-run: `(s0, vb + 4(k−1)), (s0 + 2, vb + 4(k−2)), …, (s0 + 2(k−1), vb)` -/
def aPairs : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | _, _, 0 => []
  | s0, vb, k + 1 => (s0, vb + 4 * k) :: aPairs (s0 + 2) vb k

theorem length_aPairs : ∀ s0 vb k, (aPairs s0 vb k).length = k
  | _, _, 0 => rfl
  | s0, vb, k + 1 => by simp [aPairs, length_aPairs (s0 + 2) vb k]

/-- the A-run pairs `(s, v)` with `s + v + c` (`c = 0`: triples; `c = 4`: fives) -/
theorem aPairs_exps (c : ℕ) : ∀ s0 vb k, ((aPairs s0 vb k).flatMap fun p => [p.1, p.1 + p.2 + c, p.2]).Perm
    (run s0 2 k ++ run vb 4 k ++ run (s0 + vb + 2 * (k - 1) + c) 2 k)
  | _, _, 0 => by simp [aPairs, run]
  | s0, vb, k + 1 => by
    have ih := aPairs_exps c (s0 + 2) vb k
    have e3 : run (s0 + 2 + vb + 2 * (k - 1) + c) 2 k = run (s0 + vb + 2 * k + c) 2 k :=
      run_congr_start (by omega)
    rw [e3] at ih
    rw [aPairs, List.flatMap_cons, run_succ_left, run_succ_right vb, Nat.add_sub_cancel,
      run_succ_right (s0 + vb + 2 * k + c)]
    rw [List.perm_iff_count] at ih ⊢
    intro x
    have h := ih x
    have e4 : s0 + vb + 2 * k + c + 2 * k = s0 + (vb + 4 * k) + c := by ring
    rw [e4]
    simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append,
      List.nil_append] at h ⊢
    omega

/-- the A-run of triples `(s0 + 2i, vb + 4(k−1−i) ‖ s0 + vb + 4(k−1) − 2i)` -/
def aTriples (s0 vb k : ℕ) : List Block := (aPairs s0 vb k).map fun p => tripleBlock p.1 p.2

theorem aTriples_exps (s0 vb k : ℕ) : (bexps (aTriples s0 vb k)).Perm
    (run s0 2 k ++ run vb 4 k ++ run (s0 + vb + 2 * (k - 1)) 2 k) := by
  have e : bexps (aTriples s0 vb k) = (aPairs s0 vb k).flatMap fun p => [p.1, p.1 + p.2 + 0, p.2] := by
    simp [bexps, aTriples, List.flatMap_map, tripleBlock]
  rw [e]; exact aPairs_exps 0 s0 vb k

theorem length_aTriples (s0 vb k : ℕ) : (aTriples s0 vb k).length = k := by
  simp [aTriples, length_aPairs]

/-- the A-run as fives: the pair `(s, v)` of index `i` with the difference-4 pair `{xs[i], xs[i]+4}` -/
def aFives (s0 vb : ℕ) (xs : List ℕ) : List Block :=
  List.zipWith (fun p x => fiveBlock p.1 p.2 x) (aPairs s0 vb xs.length) xs

theorem perm_zipWith_append {α β γ : Type*} [DecidableEq γ] (f : α → List γ) (g : β → List γ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
    ((List.zipWith (fun a b => f a ++ g b) l1 l2).flatten).Perm (l1.flatMap f ++ l2.flatMap g)
  | [], [], _ => by simp
  | a :: l1, b :: l2, h => by
    have ih := perm_zipWith_append f g l1 l2 (by simpa using h)
    rw [List.perm_iff_count] at ih ⊢
    intro x
    have := ih x
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.flatMap_cons, List.count_append] at this ⊢
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem aFives_exps (s0 vb : ℕ) (xs : List ℕ) : (bexps (aFives s0 vb xs)).Perm
    (run s0 2 xs.length ++ run vb 4 xs.length ++ run (s0 + vb + 2 * (xs.length - 1) + 4) 2 xs.length ++
      xs.flatMap fun x => [x + 4, x]) := by
  have e : bexps (aFives s0 vb xs) = (List.zipWith (fun p x =>
      (fun p : ℕ × ℕ => [p.1, p.1 + p.2 + 4, p.2]) p ++ (fun x : ℕ => [x + 4, x]) x)
      (aPairs s0 vb xs.length) xs).flatten := by
    simp only [bexps, aFives, List.flatMap_def, List.map_zipWith, fiveBlock, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
  rw [e]
  exact (perm_zipWith_append _ _ _ _ (length_aPairs _ _ _)).trans
    ((aPairs_exps 4 s0 vb xs.length).append_right _)

theorem length_aFives (s0 vb : ℕ) (xs : List ℕ) : (aFives s0 vb xs).length = xs.length := by
  simp [aFives, length_aPairs]

/-! ## Runs of sixes -/

def sixes1 (y H : ℕ) : List Block := (List.range H).map fun j => six1 (y + 8 * j)
def sixes3 (y H : ℕ) : List Block := (List.range H).map fun j => six3 (y + 8 * j)

theorem sixes1_exps (y H : ℕ) : (bexps (sixes1 y H)).Perm (run y 2 (4 * H) ++ run (y + 1) 4 (2 * H)) := by
  rw [run_mul, run_mul]
  have e : bexps (sixes1 y H) = (List.range H).flatMap fun j =>
      [y + 8 * j + 1, y + 8 * j, y + 8 * j + 4, y + 8 * j + 6, y + 8 * j + 5, y + 8 * j + 2] := by
    simp [bexps, sixes1, List.flatMap_map, six1]
  rw [e]
  refine List.Perm.trans ?_ (perm_flatMap_append _ _ _)
  apply List.Perm.flatMap_left
  intro j _
  have e2 : run (y + 2 * 4 * j) 2 4 ++ run (y + 1 + 4 * 2 * j) 4 2 =
      [y + 8 * j, y + 8 * j + 2, y + 8 * j + 4, y + 8 * j + 6, y + 8 * j + 1, y + 8 * j + 1 + 4] := by
    simp only [run, List.range_succ, List.range_zero]; simp; omega
  rw [e2, List.perm_iff_count]; intro x
  simp only [List.count_cons, List.count_nil]
  split_ifs <;> simp_all

theorem sixes3_exps (y H : ℕ) : (bexps (sixes3 y H)).Perm (run y 2 (4 * H) ++ run (y + 3) 4 (2 * H)) := by
  rw [run_mul, run_mul]
  have e : bexps (sixes3 y H) = (List.range H).flatMap fun j =>
      [y + 8 * j + 6, y + 8 * j + 4, y + 8 * j + 7, y + 8 * j + 2, y + 8 * j + 3, y + 8 * j] := by
    simp [bexps, sixes3, List.flatMap_map, six3]
  rw [e]
  refine List.Perm.trans ?_ (perm_flatMap_append _ _ _)
  apply List.Perm.flatMap_left
  intro j _
  have e2 : run (y + 2 * 4 * j) 2 4 ++ run (y + 3 + 4 * 2 * j) 4 2 =
      [y + 8 * j, y + 8 * j + 2, y + 8 * j + 4, y + 8 * j + 6, y + 8 * j + 3, y + 8 * j + 3 + 4] := by
    simp only [run, List.range_succ, List.range_zero]; simp; omega
  rw [e2, List.perm_iff_count]; intro x
  simp only [List.count_cons, List.count_nil]
  split_ifs <;> simp_all

theorem length_sixes1 (y H : ℕ) : (sixes1 y H).length = H := by simp [sixes1]
theorem length_sixes3 (y H : ℕ) : (sixes3 y H).length = H := by simp [sixes3]

/-! ## Uniform facts for the inventory hypotheses -/

theorem cTriples_spec (s0 b0 k : ℕ) :
    ∀ b ∈ cTriples s0 b0 k, b.length = 3 ∧ ssum b = 0 := by
  intro b hb; simp only [cTriples, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb; exact ⟨rfl, tripleBlock_ssum _ _⟩

theorem aTriples_spec (s0 vb k : ℕ) :
    ∀ b ∈ aTriples s0 vb k, b.length = 3 ∧ ssum b = 0 := by
  intro b hb; simp only [aTriples, List.mem_map] at hb
  obtain ⟨p, -, rfl⟩ := hb; exact ⟨rfl, tripleBlock_ssum _ _⟩

theorem aFives_spec (s0 vb : ℕ) (xs : List ℕ) :
    ∀ b ∈ aFives s0 vb xs, b.length = 5 ∧ ssum b = 0 := by
  intro b hb; simp only [aFives, List.mem_iff_get, List.get_eq_getElem, List.getElem_zipWith] at hb
  obtain ⟨i, rfl⟩ := hb; exact ⟨rfl, fiveBlock_ssum _ _ _⟩

theorem sixes1_spec (y H : ℕ) : ∀ b ∈ sixes1 y H, b.length = 6 ∧ ssum b = 0 := by
  intro b hb; simp only [sixes1, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb; exact ⟨rfl, six1_ssum _⟩

theorem sixes3_spec (y H : ℕ) : ∀ b ∈ sixes3 y H, b.length = 6 ∧ ssum b = 0 := by
  intro b hb; simp only [sixes3, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb; exact ⟨rfl, six3_ssum _⟩

end PowerProducts.TileFrame
