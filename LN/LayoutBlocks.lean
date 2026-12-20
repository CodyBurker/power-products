import LN.DBounds

/-!
# Bridges to the block orders of `Slide/Layout.lean` (agent LN, round 4)

`Slide/Layout.lean` (LA) writes some tiles in other orders than `LN/Families.lean`. This file states
LA's orders with free parameters (so that `LN` does not import `Slide`), with `ssum = 0`, exact `D`,
`|D| ≤ 3N`, and permutation lemmas to the `Families` blocks (so the run lemmas `sixes1_exps`, … apply
through `bexps_map_perm`).

| LA's definition | here | `D` |
|---|---|---|
| `aTriple i` (`= tripleBlock (sA i) (vA i)` by `rfl`) | `tripleBlock` | `v − s` |
| `aTripleAlt i` | `tripleBlock'` | `v + 2s` |
| `five x i` | `fiveLA x s v` | `v − s − x − 12` |
| `cTriple j` (`= tripleBlock (sC j) (bC j)` by `rfl`) | `tripleBlock` | `b − s` |
| `six k`, `t6 = 0` | `six1LA y` | `−y − 11` |
| `six k`, `t6 = 1` | `six3LA y` | `2 − y` |
| `windowBlock`, `t6 = 0` | `winLA0 r` | `−7` |
| `windowBlock`, `t6 = 1` | `winLA1 r` | `5` |
| `oneTriple` | `tripleBlock 1 (N − 2)` (`oneTriple_eq`) | `N − 3` |

`aPairs_eq_map`: the A-run pairs in closed form `(s0 + 2i, vb + 4(k−1−i))`, `i < k` (LA's `sA`, `vA`
with `s0 = σ`, `vb = 2σ`, `k = a`).
-/

namespace PowerProducts.TileFrame

/-! ## Block-list exponents under pointwise permutation -/

theorem bexps_map_perm {α : Type*} (l : List α) (f g : α → Block)
    (h : ∀ j ∈ l, ((f j).map Prod.fst).Perm ((g j).map Prod.fst)) :
    (bexps (l.map f)).Perm (bexps (l.map g)) := by
  unfold bexps
  rw [List.flatMap_map, List.flatMap_map]
  exact List.Perm.flatMap_left l h

theorem bexps_zipWith_perm {α β : Type*} (f g : α → β → Block)
    (h : ∀ a b, ((f a b).map Prod.fst).Perm ((g a b).map Prod.fst)) :
    ∀ (l1 : List α) (l2 : List β),
    (bexps (List.zipWith f l1 l2)).Perm (bexps (List.zipWith g l1 l2))
  | [], _ => by simp [bexps]
  | _ :: _, [] => by simp [bexps]
  | a :: l1, b :: l2 => by
    simp only [List.zipWith_cons_cons, bexps_cons]
    exact (h a b).append (bexps_zipWith_perm f g h l1 l2)

/-! ## The A-run pairs in closed form -/

theorem aPairs_eq_map : ∀ (s0 vb k : ℕ),
    aPairs s0 vb k = (List.range k).map fun i => (s0 + 2 * i, vb + 4 * (k - 1 - i))
  | _, _, 0 => rfl
  | s0, vb, k + 1 => by
    rw [aPairs, aPairs_eq_map (s0 + 2) vb k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    simp
    intro i _
    constructor <;> omega

/-! ## LA's five -/

/-- `{x+4, s, v ‖ x, s+v+4}` in the order `(x+4)+, x−, s+, (s+v+4)−, v+` (LA's `five`) -/
def fiveLA (x s v : ℕ) : Block := [(x + 4, true), (x, false), (s, true), (s + v + 4, false), (v, true)]

theorem fiveLA_ssum (x s v : ℕ) : ssum (fiveLA x s v) = 0 := by
  simp [fiveLA, ssum, sgn]; ring

theorem fiveLA_D (x s v : ℕ) : wsum 0 (fiveLA x s v) = (v : ℤ) - s - x - 12 := by
  simp [fiveLA, wsum, sgn]; ring

theorem fiveLA_absD {N x s v : ℕ} (h : s + v + 4 ≤ N) (hx : x + 4 ≤ N) :
    |wsum 0 (fiveLA x s v)| ≤ 3 * N := by
  rw [fiveLA_D, abs_le]; constructor <;> omega

theorem fiveLA_perm (x s v : ℕ) : ((fiveLA x s v).map Prod.fst).Perm ((fiveBlock s v x).map Prod.fst) := by
  rw [List.perm_iff_count]; intro a
  simp only [fiveLA, fiveBlock, List.map_cons, List.map_nil, List.count_cons, List.count_nil]; omega

/-! ## LA's sixes -/

/-- LA's six for `y ≡ 1 (mod 4)`: order `(y+2)+, y−, (y+4)−, (y+6)+, (y+1)+, (y+5)−` -/
def six1LA (y : ℕ) : Block :=
  [(y + 2, true), (y, false), (y + 4, false), (y + 6, true), (y + 1, true), (y + 5, false)]

/-- LA's six for `y ≡ 3 (mod 4)`: order `y+, (y+2)−, (y+3)−, (y+4)+, (y+7)+, (y+6)−` -/
def six3LA (y : ℕ) : Block :=
  [(y, true), (y + 2, false), (y + 3, false), (y + 4, true), (y + 7, true), (y + 6, false)]

theorem six1LA_ssum (y : ℕ) : ssum (six1LA y) = 0 := by
  simp [six1LA, ssum, sgn]; ring
theorem six3LA_ssum (y : ℕ) : ssum (six3LA y) = 0 := by
  simp [six3LA, ssum, sgn]; ring
theorem six1LA_D (y : ℕ) : wsum 0 (six1LA y) = -(y : ℤ) - 11 := by
  simp [six1LA, wsum, sgn]; ring
theorem six3LA_D (y : ℕ) : wsum 0 (six3LA y) = 2 - (y : ℤ) := by
  simp [six3LA, wsum, sgn]; ring

theorem six1LA_absD {N y : ℕ} (h : y + 11 ≤ 3 * N) : |wsum 0 (six1LA y)| ≤ 3 * N := by
  rw [six1LA_D, abs_le]; constructor <;> omega
theorem six3LA_absD {N y : ℕ} (h : y ≤ 3 * N) (hN : 1 ≤ N) : |wsum 0 (six3LA y)| ≤ 3 * N := by
  rw [six3LA_D, abs_le]; constructor <;> omega

theorem six1LA_perm (y : ℕ) : ((six1LA y).map Prod.fst).Perm ((six1 y).map Prod.fst) := by
  rw [List.perm_iff_count]; intro a
  simp only [six1LA, six1, List.map_cons, List.map_nil, List.count_cons, List.count_nil]; omega
theorem six3LA_perm (y : ℕ) : ((six3LA y).map Prod.fst).Perm ((six3 y).map Prod.fst) := by
  rw [List.perm_iff_count]; intro a
  simp only [six3LA, six3, List.map_cons, List.map_nil, List.count_cons, List.count_nil]; omega

theorem sixes1LA_exps (y H : ℕ) :
    (bexps ((List.range H).map fun k => six1LA (y + 8 * k))).Perm
      (run y 2 (4 * H) ++ run (y + 1) 4 (2 * H)) :=
  (bexps_map_perm _ _ _ (fun _ _ => six1LA_perm _)).trans (sixes1_exps y H)

theorem sixes3LA_exps (y H : ℕ) :
    (bexps ((List.range H).map fun k => six3LA (y + 8 * k))).Perm
      (run y 2 (4 * H) ++ run (y + 3) 4 (2 * H)) :=
  (bexps_map_perm _ _ _ (fun _ _ => six3LA_perm _)).trans (sixes3_exps y H)

/-! ## LA's window quads -/

/-- `{r+1, r+5 ‖ r, r+6}`, order `r−, (r+1)+, (r+5)+, (r+6)−` -/
def winLA0 (r : ℕ) : Block := [(r, false), (r + 1, true), (r + 5, true), (r + 6, false)]

/-- `{r+3, r+7 ‖ r+4, r+6}`, order `(r+3)+, (r+4)−, (r+6)−, (r+7)+` -/
def winLA1 (r : ℕ) : Block := [(r + 3, true), (r + 4, false), (r + 6, false), (r + 7, true)]

theorem winLA0_ssum (r : ℕ) : ssum (winLA0 r) = 0 := by
  simp [winLA0, ssum, sgn]; ring
theorem winLA1_ssum (r : ℕ) : ssum (winLA1 r) = 0 := by
  simp [winLA1, ssum, sgn]; ring
theorem winLA0_D (r : ℕ) : wsum 0 (winLA0 r) = -7 := by
  simp [winLA0, wsum, sgn]; ring
theorem winLA1_D (r : ℕ) : wsum 0 (winLA1 r) = 5 := by
  simp [winLA1, wsum, sgn]; ring
theorem winLA0_absD {N r : ℕ} (hN : 3 ≤ N) : |wsum 0 (winLA0 r)| ≤ 3 * N := by
  rw [winLA0_D, abs_le]; constructor <;> omega
theorem winLA1_absD {N r : ℕ} (hN : 2 ≤ N) : |wsum 0 (winLA1 r)| ≤ 3 * N := by
  rw [winLA1_D, abs_le]; constructor <;> omega

/-! ## The 1-triple -/

theorem oneTriple_eq {n : ℕ} (hn : 2 ≤ n) :
    ([(1, true), (2 * n - 1, false), (2 * n - 2, true)] : Block) = tripleBlock 1 (2 * n - 2) := by
  unfold tripleBlock
  have e : 1 + (2 * n - 2) = 2 * n - 1 := by omega
  rw [e]

end PowerProducts.TileFrame
