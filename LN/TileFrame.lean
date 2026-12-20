import PowerProducts.Basic
import Mathlib.Tactic

/-!
# The tile frame (agent LN, beautiful-proof program)

A *tiling* of the board `1..2n` (in the sense of `research/beautiful/SYNTHESIS_1.md` §1 and
TILING v3 §1) is

* a list of **placed tiles**: a tile sits in column `k` (an odd part, but nothing here needs
  `k` odd) from level `lev` upwards and carries a list of signed exponents `(e, side)`, bottom to
  top; its `j`-th entry is the pair `(k · 2^(lev + j), e)`, put on the left side of the equation
  if `side = true` and on the right side otherwise;
* a list of **extra pieces**: arbitrary pairs `lhs`/`rhs` with `prodPow lhs · 2^dl =
  prodPow rhs · 2^dr` (a copy of `Item2` of `BinaryDesign/Compose.lean`). The special cells of the
  four residue classes are extra pieces: the loose exponent on the cell `1` (`Piece.loose`), the
  square `(p²)^e = p^(2e)` (`Piece.square`), the pair `1^(2^t)` (again `Piece.loose`).

The four hypotheses (fields of `Tiling n`):
1. `perm`: the cells and exponents of all tiles and pieces are `1..2n`, each once;
2. `zero_sum`: every tile has signed sum `0`;
3. `pieces_valid`: every extra piece is valid;
4. `balance`: `Σ_tiles D + Σ_pieces (dr − dl) = 0`, where `D(tile) = Σ_j j · (±e_j)` uses the
   offset `j` inside the tile, not the level (it does not depend on where the tile sits).

Main result: `Tiling.toSolution : Tiling n → Solution n` and
`solution_of_tiling : Tiling n → Nonempty (Solution n)`.

Self-contained (only the immutable spec and `PowerProducts/Basic.lean`); the `Piece` notion and
`balanced_of_pieces` are copied, with renamings, from `BinaryDesign/Compose.lean`
(`Item2`, `balanced_of_items2`, branch `exp/binary-final`).
-/

namespace PowerProducts.TileFrame

open PowerProducts

/-! ## Signed entries -/

/-- `+e` on the left side (`true`), `−e` on the right side (`false`). -/
def sgn (s : Bool) (e : ℕ) : ℤ := if s then (e : ℤ) else -(e : ℤ)

/-- Signed sum `Σ ±e_j`. -/
def ssum : List (ℕ × Bool) → ℤ
  | [] => 0
  | (e, s) :: es => sgn s e + ssum es

/-- Level-weighted signed sum `Σ_j (i + j) · (±e_j)` (entries at levels `i, i+1, …`). -/
def wsum : ℕ → List (ℕ × Bool) → ℤ
  | _, [] => 0
  | i, (e, s) :: es => (i : ℤ) * sgn s e + wsum (i + 1) es

/-- Moving a block up by `i` levels adds `i ·` (its signed sum). -/
theorem wsum_shift : ∀ (i : ℕ) (es : List (ℕ × Bool)), wsum i es = i * ssum es + wsum 0 es
  | _, [] => by simp [wsum, ssum]
  | i, (e, s) :: es => by
      have h1 := wsum_shift (i + 1) es
      have h2 := wsum_shift 1 es
      simp only [wsum, ssum] at *
      push_cast at *
      rw [h1, h2]; ring

/-! ## Extra pieces (copy of `Item2` from `BinaryDesign/Compose.lean`) -/

/-- A piece: pairs on both sides and 2-adic defects, valid when
`prodPow lhs · 2^dl = prodPow rhs · 2^dr`. -/
structure Piece where
  lhs : List (ℕ × ℕ)
  rhs : List (ℕ × ℕ)
  dl : ℕ := 0
  dr : ℕ := 0

namespace Piece

def Valid (p : Piece) : Prop := prodPow p.lhs * 2 ^ p.dl = prodPow p.rhs * 2 ^ p.dr

/-- How many more factors 2 the left side has than the right side. -/
def excess (p : Piece) : ℤ := (p.dr : ℤ) - p.dl

/-- the numbers used as bases (first components) -/
def cells (p : Piece) : List ℕ := (p.lhs ++ p.rhs).map Prod.fst

/-- the numbers used as exponents (second components) -/
def exps (p : Piece) : List ℕ := (p.lhs ++ p.rhs).map Prod.snd

/-- `1^z` on the left: the loose exponent on the cell `1` (classes `n ≡ 0,1,3,4,5,7 mod 8`, with
`z` an exponent; class `n ≡ 6 mod 8` with `z = 2^t`). -/
def loose (z : ℕ) : Piece := ⟨[(1, z)], [], 0, 0⟩

/-- The square gadget `(p²)^e = p^(2e)` (class `n ≡ 1 mod 4`). -/
def square (p e : ℕ) : Piece := ⟨[(p ^ 2, e)], [(p, 2 * e)], 0, 0⟩

theorem loose_valid (z : ℕ) : (loose z).Valid := by simp [loose, Valid]

theorem square_valid (p e : ℕ) : (square p e).Valid := by
  simp [square, Valid, ← pow_mul, mul_comm]

@[simp] theorem loose_excess (z : ℕ) : (loose z).excess = 0 := by simp [loose, excess]

@[simp] theorem square_excess (p e : ℕ) : (square p e).excess = 0 := by simp [square, excess]

end Piece

/-- Valid pieces with equal total defects on both sides balance
(= `balanced_of_items2` of `BinaryDesign/Compose.lean`). -/
theorem balanced_of_pieces : ∀ (ps : List Piece), (∀ p ∈ ps, p.Valid) →
    prodPow (ps.flatMap Piece.lhs) * 2 ^ (ps.map Piece.dl).sum =
      prodPow (ps.flatMap Piece.rhs) * 2 ^ (ps.map Piece.dr).sum
  | [], _ => rfl
  | p :: ps, hv => by
      have h1 := hv p List.mem_cons_self
      have h2 := balanced_of_pieces ps (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, prodPow_append, pow_add]
      unfold Piece.Valid at h1
      calc prodPow p.lhs * prodPow (ps.flatMap Piece.lhs) *
            (2 ^ p.dl * 2 ^ (ps.map Piece.dl).sum)
          = (prodPow p.lhs * 2 ^ p.dl) *
            (prodPow (ps.flatMap Piece.lhs) * 2 ^ (ps.map Piece.dl).sum) := by ring
        _ = (prodPow p.rhs * 2 ^ p.dr) *
            (prodPow (ps.flatMap Piece.rhs) * 2 ^ (ps.map Piece.dr).sum) := by rw [h1, h2]
        _ = _ := by ring

/-! ## Placed tiles -/

/-- A placed tile: column `col` (odd part `k`), lowest level `lev`, entries `(e, side)` bottom to
top (`side = true`: left side of the equation). Entry `j` is the pair `(k · 2^(lev+j), e)`. -/
structure Tile where
  col : ℕ
  lev : ℕ
  ents : List (ℕ × Bool)

/-- pairs `(k·2^i, e)` of the entries on side `b`, starting at level `i` -/
def sidePairs (b : Bool) (k : ℕ) : ℕ → List (ℕ × Bool) → List (ℕ × ℕ)
  | _, [] => []
  | i, (e, s) :: es =>
      if s = b then (k * 2 ^ i, e) :: sidePairs b k (i + 1) es else sidePairs b k (i + 1) es

/-- all pairs `(k·2^i, e)`, starting at level `i` -/
def allPairs (k : ℕ) : ℕ → List (ℕ × Bool) → List (ℕ × ℕ)
  | _, [] => []
  | i, (e, _) :: es => (k * 2 ^ i, e) :: allPairs k (i + 1) es

/-- exponent sum of side `b` -/
def eS (b : Bool) : List (ℕ × Bool) → ℕ
  | [] => 0
  | (e, s) :: es => (if s = b then e else 0) + eS b es

/-- level-weighted exponent sum of side `b`, starting at level `i` -/
def wS (b : Bool) : ℕ → List (ℕ × Bool) → ℕ
  | _, [] => 0
  | i, (e, s) :: es => (if s = b then i * e else 0) + wS b (i + 1) es

theorem prodPow_sidePairs (b : Bool) (k : ℕ) : ∀ (i : ℕ) (es : List (ℕ × Bool)),
    prodPow (sidePairs b k i es) = k ^ eS b es * 2 ^ wS b i es
  | _, [] => by simp [sidePairs, eS, wS]
  | i, (e, s) :: es => by
      have ih := prodPow_sidePairs b k (i + 1) es
      by_cases h : s = b
      · simp only [sidePairs, eS, wS, h, ite_true, prodPow_cons, ih]
        rw [mul_pow, pow_add, pow_add, ← pow_mul]; ring
      · simp only [sidePairs, eS, wS, h, ite_false, ih, zero_add]

theorem ssum_eq : ∀ es : List (ℕ × Bool), ssum es = (eS true es : ℤ) - eS false es
  | [] => by simp [ssum, eS]
  | (e, s) :: es => by
      have ih := ssum_eq es
      cases s <;> simp [ssum, eS, sgn, ih] <;> ring

theorem wsum_eq : ∀ (i : ℕ) (es : List (ℕ × Bool)),
    wsum i es = (wS true i es : ℤ) - wS false i es
  | _, [] => by simp [wsum, wS]
  | i, (e, s) :: es => by
      have ih := wsum_eq (i + 1) es
      cases s <;> simp [wsum, wS, sgn, ih] <;> ring

theorem sidePairs_perm (k : ℕ) : ∀ (i : ℕ) (es : List (ℕ × Bool)),
    (sidePairs true k i es ++ sidePairs false k i es).Perm (allPairs k i es)
  | _, [] => by simp [sidePairs, allPairs]
  | i, (e, s) :: es => by
      have ih := sidePairs_perm k (i + 1) es
      cases s
      · simp only [sidePairs, allPairs, Bool.false_eq_true, ite_false, ite_true]
        exact List.perm_middle.trans (ih.cons _)
      · simp only [sidePairs, allPairs, ite_true, Bool.true_eq_false, ite_false, List.cons_append]
        exact ih.cons _

namespace Tile

/-- the cells covered: `k·2^lev, k·2^(lev+1), …` -/
def cells (t : Tile) : List ℕ := (List.range t.ents.length).map fun j => t.col * 2 ^ (t.lev + j)

/-- the exponents used -/
def exps (t : Tile) : List ℕ := t.ents.map Prod.fst

/-- signed sum of the exponents -/
def sum (t : Tile) : ℤ := ssum t.ents

/-- the size `D = Σ_j j · (±e_j)` (offset `j` inside the tile; independent of the placement) -/
def D (t : Tile) : ℤ := wsum 0 t.ents

/-- the tile as a piece: defects are the level-weighted exponent sums of the two sides -/
def toPiece (t : Tile) : Piece :=
  ⟨sidePairs true t.col t.lev t.ents, sidePairs false t.col t.lev t.ents,
    wS false t.lev t.ents, wS true t.lev t.ents⟩

theorem toPiece_valid (t : Tile) (h : t.sum = 0) : t.toPiece.Valid := by
  have he : eS true t.ents = eS false t.ents := by
    have := ssum_eq t.ents; unfold sum at h; omega
  simp only [Piece.Valid, toPiece, prodPow_sidePairs, he]
  ring

theorem toPiece_excess (t : Tile) (h : t.sum = 0) : t.toPiece.excess = t.D := by
  have h1 := wsum_eq t.lev t.ents
  have h2 := wsum_shift t.lev t.ents
  unfold sum at h
  simp only [Piece.excess, toPiece, D]
  rw [h, mul_zero, zero_add] at h2
  linarith

theorem allPairs_fst : ∀ (k i : ℕ) (es : List (ℕ × Bool)),
    (allPairs k i es).map Prod.fst = (List.range es.length).map fun j => k * 2 ^ (i + j)
  | _, _, [] => by simp [allPairs]
  | k, i, (e, s) :: es => by
      have ih := allPairs_fst k (i + 1) es
      simp only [allPairs, List.map_cons, List.length_cons, List.range_succ_eq_map,
        List.map_map, ih, add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_eq_add_one]
      ring_nf

theorem allPairs_snd : ∀ (k i : ℕ) (es : List (ℕ × Bool)),
    (allPairs k i es).map Prod.snd = es.map Prod.fst
  | _, _, [] => by simp [allPairs]
  | k, i, (e, s) :: es => by simp [allPairs, allPairs_snd k (i + 1) es]

theorem toPiece_cells (t : Tile) : t.toPiece.cells.Perm t.cells := by
  have := (sidePairs_perm t.col t.lev t.ents).map Prod.fst
  rw [allPairs_fst] at this
  exact this

theorem toPiece_exps (t : Tile) : t.toPiece.exps.Perm t.exps := by
  have := (sidePairs_perm t.col t.lev t.ents).map Prod.snd
  rw [allPairs_snd] at this
  exact this

end Tile

/-! ## Tilings -/

/-- All numbers placed by the tiles and the pieces, as bases ... -/
def allCells (tiles : List Tile) (pieces : List Piece) : List ℕ :=
  tiles.flatMap Tile.cells ++ pieces.flatMap Piece.cells

/-- ... and as exponents. -/
def allExps (tiles : List Tile) (pieces : List Piece) : List ℕ :=
  tiles.flatMap Tile.exps ++ pieces.flatMap Piece.exps

/-- **A tiling of `1..2n`.** -/
structure Tiling (n : ℕ) where
  /-- the placed tiles -/
  tiles : List Tile
  /-- the extra pieces (special cells of the residue classes) -/
  pieces : List Piece
  /-- (i)+(ii) every number of `1..2n` is used exactly once, as a cell or as an exponent -/
  perm : (allCells tiles pieces ++ allExps tiles pieces).Perm (List.range' 1 (2 * n))
  /-- (iii) every tile has signed sum `0` -/
  zero_sum : ∀ t ∈ tiles, t.sum = 0
  /-- every extra piece is valid -/
  pieces_valid : ∀ p ∈ pieces, p.Valid
  /-- (iv) the 2-adic balance -/
  balance : (tiles.map Tile.D).sum + (pieces.map Piece.excess).sum = 0

namespace Tiling

variable {n : ℕ} (T : Tiling n)

/-- all pieces, tiles first -/
def all : List Piece := T.tiles.map Tile.toPiece ++ T.pieces

def lhs : List (ℕ × ℕ) := T.all.flatMap Piece.lhs

def rhs : List (ℕ × ℕ) := T.all.flatMap Piece.rhs

theorem all_valid : ∀ p ∈ T.all, p.Valid := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact t.toPiece_valid (T.zero_sum t ht)
  · exact T.pieces_valid p hp

theorem excess_sum : ∀ (ts : List Tile), (∀ t ∈ ts, t.sum = 0) →
    ((ts.map Tile.toPiece).map Piece.excess).sum = (ts.map Tile.D).sum
  | [], _ => rfl
  | t :: ts, h => by
      simp only [List.map_cons, List.sum_cons]
      rw [t.toPiece_excess (h t List.mem_cons_self),
        excess_sum ts (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem excess_sum_eq (ps : List Piece) :
    (ps.map Piece.excess).sum = ((ps.map Piece.dr).sum : ℤ) - (ps.map Piece.dl).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [Piece.excess, ih]; ring

theorem dl_eq_dr : (T.all.map Piece.dl).sum = (T.all.map Piece.dr).sum := by
  have h := T.balance
  rw [← excess_sum T.tiles T.zero_sum] at h
  have h3 := excess_sum_eq T.all
  simp only [all, List.map_append, List.sum_append] at h3 ⊢
  rw [Nat.cast_add, Nat.cast_add] at h3
  omega

theorem eqProd : prodPow T.lhs = prodPow T.rhs := by
  have h := balanced_of_pieces T.all T.all_valid
  rw [T.dl_eq_dr] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) h

/-- `flattenPairs` lists the first components and the second components (up to order). -/
theorem flattenPairs_perm_split : ∀ ps : List (ℕ × ℕ),
    (flattenPairs ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd)
  | [] => by simp
  | (a, b) :: ps => by
      simp only [flattenPairs_cons, List.map_cons, List.cons_append]
      exact ((flattenPairs_perm_split ps).cons b).trans List.perm_middle.symm |>.cons a

theorem lhs_rhs_perm (ps : List Piece) :
    (ps.flatMap Piece.lhs ++ ps.flatMap Piece.rhs).Perm
      (ps.flatMap fun p => p.lhs ++ p.rhs) := by
  rw [List.perm_iff_count]
  intro a
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.count_append] at ih ⊢
      omega

theorem flatten_perm : (flattenPairs (T.lhs ++ T.rhs)).Perm
    (allCells T.tiles T.pieces ++ allExps T.tiles T.pieces) := by
  refine (flattenPairs_perm_split _).trans ?_
  have hp := lhs_rhs_perm T.all
  refine List.Perm.append ?_ ?_
  · refine (hp.map Prod.fst).trans ?_
    simp only [all, List.flatMap_append, allCells, List.flatMap_map, List.map_append,
      List.map_flatMap]
    exact List.Perm.append (List.Perm.flatMap_left _ (fun t _ => by simpa [Piece.cells] using t.toPiece_cells))
      (List.Perm.of_eq (by congr 1; funext p; simp [Piece.cells]))
  · refine (hp.map Prod.snd).trans ?_
    simp only [all, List.flatMap_append, allExps, List.flatMap_map, List.map_append,
      List.map_flatMap]
    exact List.Perm.append (List.Perm.flatMap_left _ (fun t _ => by simpa [Piece.exps] using t.toPiece_exps))
      (List.Perm.of_eq (by congr 1; funext p; simp [Piece.exps]))

/-- **The frame theorem**: a tiling is a solution. -/
def toSolution : Solution n :=
  Solution.ofPerm n T.lhs T.rhs (T.flatten_perm.trans T.perm) T.eqProd

end Tiling

/-- **The frame theorem** (statement of the specification). -/
theorem solution_of_tiling (n : ℕ) (T : Tiling n) : Nonempty (Solution n) := ⟨T.toSolution⟩

end PowerProducts.TileFrame
