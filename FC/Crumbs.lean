import FC.Frame
import LN.Board
import LN.Closure

/-!
# FC — column 1 as the free column: crumbs, the board count, the offset (agent LF)

Agent C's FREE COLUMN candidate (`research/beautiful/c6/CANDIDATE_FREE_COLUMN.md`, branch
`exp/adj6-c-uniform`): a power of two has no odd prime, so the cells of column 1 need no zero
sum. Every leftover exponent (*crumb*) goes alone on a cell `2^j` of column 1; it contributes
`j·e` factors 2 and nothing else. This file is the part of the candidate that does not depend
on how the triples, fives and sixes are generated:

* `crumbPiece`, `crumbs cr` (the crumbs `cr` on the cells `1, 2, 4, …`, in the order of the list),
  `torque cr = Σ_j j·cr[j]`; `crumbs_valid`, `crumbs_cells`, `crumbs_exps`, `crumbs_excess`,
  `torque_le` (`torque cr ≤ tri r · B` if every crumb is `≤ B`; `tri r = Σ_{j<r} j`);
* the count `d = #cells − #exponents ∈ {−1, 0, +1}` as two flags: `up n = 1` for `d = +1`
  (`n ≡ 2 mod 4`: the top cell `2^t` of column 1 is an exponent), `dn n = 1` for `d = −1`
  (`n ≡ 1 mod 4`: the square `(p²)^e = p^(2e)`, which takes the cell `p`; the exponent `e` is a
  parameter: `n` in Agent C's design, `σ` in Agent K's); `card_frame`;
* the board `start n r p`, `use n r p`, `pieces n p e cr` for an **arbitrary** number `r` of crumbs
  and an arbitrary `p`, under `Room n r p` (the crumbs fit in column 1 with three cells to spare,
  `p` is an odd column `≥ 3` of height `≥ 4`): `pack` (`huse`), `uncovered_perm`, `board_count`
  (`hcount`, for the three values of `d` at once), `pieces_valid`, `pieces_excess`,
  `hnum_of_exps` (the reduction of `hnum` to a statement about exponents only);
* `use_one_mod4`: **the usable height of column 1 is `≡ 0 (mod 4)` by the count alone** — if the
  inventory meets the demand of the columns `m ≥ 3` (`cols3`), then column 1 takes only quads; no
  residue class of `n` is used. `solution_of_free_column`: the offset frame theorem with the
  demand stated for the columns `m ≥ 3` only;
* `solution_of_crumbs`: the frame theorem for this board. What remains (stage 2) is listed in
  `FC/README.md`.

`crumbPiece` and its validity are Agent C's (`c6/lean/C6Gadgets.lean`).
-/

set_option linter.deprecated false

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

/-! ## Crumbs -/

/-- A leftover exponent `e` alone on the cell `2^j` of column 1 (Agent C). -/
def crumbPiece (j e : ℕ) : Piece := ⟨[(2 ^ j, e)], [], 0, j * e⟩

theorem crumbPiece_valid (j e : ℕ) : (crumbPiece j e).Valid := by
  simp [crumbPiece, Piece.Valid, ← pow_mul]

@[simp] theorem crumbPiece_excess (j e : ℕ) : (crumbPiece j e).excess = (j : ℤ) * e := by
  simp [crumbPiece, Piece.excess]

/-- the crumbs `es` on the cells `2^j, 2^(j+1), …` -/
def crumbsFrom : ℕ → List ℕ → List Piece
  | _, [] => []
  | j, e :: es => crumbPiece j e :: crumbsFrom (j + 1) es

/-- the crumbs `cr` on the cells `1, 2, 4, …` of column 1, in the order of the list -/
def crumbs (cr : List ℕ) : List Piece := crumbsFrom 0 cr

/-- `Σ_i (j + i)·es[i]` -/
def torqueFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, e :: es => j * e + torqueFrom (j + 1) es

/-- the offset of the crumbs: `E = Σ_j j·cr[j]` -/
def torque (cr : List ℕ) : ℕ := torqueFrom 0 cr

/-- `tri r = 0 + 1 + … + (r − 1)` -/
def tri : ℕ → ℕ
  | 0 => 0
  | r + 1 => tri r + r

theorem crumbsFrom_valid : ∀ (j : ℕ) (es : List ℕ), ∀ q ∈ crumbsFrom j es, q.Valid
  | _, [] => by simp [crumbsFrom]
  | j, e :: es => by
      intro q hq
      simp only [crumbsFrom, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact crumbPiece_valid j e
      · exact crumbsFrom_valid (j + 1) es q hq

theorem crumbsFrom_cells : ∀ (j : ℕ) (es : List ℕ),
    (crumbsFrom j es).flatMap Piece.cells = (List.range es.length).map fun i => 2 ^ (j + i)
  | _, [] => by simp [crumbsFrom]
  | j, e :: es => by
      have ih := crumbsFrom_cells (j + 1) es
      simp only [crumbsFrom, List.flatMap_cons, ih, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      refine congrArg₂ _ rfl (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show j + 1 + i = j + (i + 1) by omega]

theorem crumbsFrom_exps : ∀ (j : ℕ) (es : List ℕ), (crumbsFrom j es).flatMap Piece.exps = es
  | _, [] => by simp [crumbsFrom]
  | j, e :: es => by
      have ih := crumbsFrom_exps (j + 1) es
      simp only [crumbsFrom, List.flatMap_cons, ih]
      rfl

theorem crumbsFrom_excess : ∀ (j : ℕ) (es : List ℕ),
    ((crumbsFrom j es).map Piece.excess).sum = (torqueFrom j es : ℤ)
  | _, [] => by simp [crumbsFrom, torqueFrom]
  | j, e :: es => by
      have ih := crumbsFrom_excess (j + 1) es
      simp only [crumbsFrom, torqueFrom, List.map_cons, List.sum_cons, ih, crumbPiece_excess]
      push_cast; ring

theorem torqueFrom_le (B : ℕ) : ∀ (j : ℕ) (es : List ℕ), (∀ e ∈ es, e ≤ B) →
    torqueFrom j es ≤ (j * es.length + tri es.length) * B
  | _, [], _ => by simp [torqueFrom]
  | j, e :: es, h => by
      have ih := torqueFrom_le B (j + 1) es (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h1 : j * e ≤ j * B := Nat.mul_le_mul_left _ (h e List.mem_cons_self)
      calc torqueFrom j (e :: es) = j * e + torqueFrom (j + 1) es := rfl
        _ ≤ j * B + ((j + 1) * es.length + tri es.length) * B := Nat.add_le_add h1 ih
        _ = (j * (e :: es).length + tri (e :: es).length) * B := by
            simp only [List.length_cons, tri]; ring

theorem crumbs_valid (cr : List ℕ) : ∀ q ∈ crumbs cr, q.Valid := crumbsFrom_valid 0 cr

/-- the crumbs occupy the cells `1, 2, …, 2^(r−1)` -/
theorem crumbs_cells (cr : List ℕ) :
    (crumbs cr).flatMap Piece.cells = (List.range cr.length).map fun i => 2 ^ i := by
  rw [crumbs, crumbsFrom_cells]
  exact List.map_congr_left fun i _ => by rw [Nat.zero_add]

theorem crumbs_exps (cr : List ℕ) : (crumbs cr).flatMap Piece.exps = cr := crumbsFrom_exps 0 cr

/-- the total excess of the crumbs is their torque `Σ_j j·cr[j]` -/
theorem crumbs_excess (cr : List ℕ) : ((crumbs cr).map Piece.excess).sum = (torque cr : ℤ) :=
  crumbsFrom_excess 0 cr

/-- **Bound on the offset**: `E ≤ (Σ_{j<r} j)·B` when every crumb is `≤ B`. -/
theorem torque_le (B : ℕ) (cr : List ℕ) (h : ∀ e ∈ cr, e ≤ B) : torque cr ≤ tri cr.length * B := by
  have := torqueFrom_le B 0 cr h
  simpa [torque] using this

theorem tri_mono : ∀ {r s : ℕ}, r ≤ s → tri r ≤ tri s
  | r, 0, h => by rw [Nat.le_zero.1 h]
  | r, s + 1, h => by
      rcases Nat.lt_or_ge r (s + 1) with h' | h'
      · exact le_trans (tri_mono (Nat.lt_succ_iff.1 h')) (Nat.le_add_right _ _)
      · rw [le_antisymm h h']

/-- at most ten crumbs, each `≤ B`: `E ≤ 45·B` -/
theorem torque_le_of_le_ten (B : ℕ) (cr : List ℕ) (hr : cr.length ≤ 10) (h : ∀ e ∈ cr, e ≤ B) :
    torque cr ≤ 45 * B :=
  le_trans (torque_le B cr h) (Nat.mul_le_mul_right _ (tri_mono (s := 10) hr))

/-! ## The count `d ∈ {−1, 0, +1}` -/

/-- `d = +1` (one cell too many): `n ≡ 2 (mod 4)` -/
def up (n : ℕ) : ℕ := if n % 4 = 2 then 1 else 0

/-- `d = −1` (one cell too few): `n ≡ 1 (mod 4)` -/
def dn (n : ℕ) : ℕ := if n % 4 = 1 then 1 else 0

theorem up_cases (n : ℕ) : up n = 0 ∨ up n = 1 := by unfold up; split_ifs <;> simp

theorem dn_cases (n : ℕ) : dn n = 0 ∨ dn n = 1 := by unfold dn; split_ifs <;> simp

theorem up_dn (n : ℕ) : up n + dn n ≤ 1 := by unfold up dn; split_ifs <;> omega

/-- **The board has `n + d` cells and `n − d` exponents**, `d = up − dn`. -/
theorem card_frame (n : ℕ) : (frameBases (2 * n)).length + dn n = n + up n ∧
    (frameExps (2 * n)).length + up n = n + dn n := by
  obtain ⟨c03, c1, c2⟩ := card_bases_mod4 n
  have hB := card_frameBases' (2 * n)
  unfold up dn
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have := c03 (Or.inl h); split_ifs <;> omega
  · have := c1 h; split_ifs <;> omega
  · have := c2 h; split_ifs <;> omega
  · have := c03 (Or.inr h); split_ifs <;> omega

/-! ## The board: column 1 starts above the crumbs -/

/-- column 1 starts at level `r` (the `r` crumbs are below); column `p` starts at level 1 when
`d = −1` (the cell `p` belongs to the square) -/
def start (n r p k : ℕ) : ℕ := if k = 1 then r else if dn n = 1 ∧ k = p then 1 else 0

/-- usable height: `height − start`, and column 1 loses its top cell `2^t` when `d = +1` -/
def use (n r p k : ℕ) : ℕ := height (2 * n) k - start n r p k - (if k = 1 then up n else 0)

/-- the square `(p²)^e = p^(2e)` when `d = −1` (`e` = the square's exponent: `n` in Agent C's
design, `σ` in Agent K's) -/
def squarePieces (n p e : ℕ) : List Piece := if dn n = 1 then [Piece.square p e] else []

/-- the pieces: the crumbs on column 1 and, for `d = −1`, the square -/
def pieces (n p e : ℕ) (cr : List ℕ) : List Piece := crumbs cr ++ squarePieces n p e

/-- **Room** for `r` crumbs and the square at `p`: column 1 keeps at least three usable cells; for
`d = −1`, `p` is an odd column `≥ 3` of height `≥ 4`. -/
structure Room (n r p : ℕ) : Prop where
  col1 : r + up n + 3 ≤ height (2 * n) 1
  podd : dn n = 1 → p % 2 = 1
  p3 : dn n = 1 → 3 ≤ p
  p8 : dn n = 1 → 8 * p ≤ 2 * n

/-- for `n ≥ 4096` (`t ≥ 13`), at most ten crumbs and an odd `3 ≤ p ≤ n/4` have room -/
theorem room_of_le {n r p : ℕ} (hn : 4096 ≤ n) (hr : r ≤ 10)
    (hp : dn n = 1 → p % 2 = 1 ∧ 3 ≤ p ∧ 4 * p ≤ n) : Room n r p := by
  have h14 : 13 < height (2 * n) 1 := (lt_height (N := 2 * n) (k := 1) le_rfl (by omega)).2 (by
    norm_num; omega)
  have := up_cases n
  exact ⟨by omega, fun h => (hp h).1, fun h => (hp h).2.1, fun h => by have := (hp h).2.2; omega⟩

theorem start_one (n r p : ℕ) : start n r p 1 = r := by simp [start]

theorem use_one (n r p : ℕ) : use n r p 1 = height (2 * n) 1 - r - up n := by simp [use, start]

/-- **`huse`**: every column has usable height `≥ 3`, inside the column. -/
theorem pack {n r p : ℕ} (h : Room n r p) :
    ∀ k ∈ oddCols (2 * n), 3 ≤ use n r p k ∧ start n r p k + use n r p k ≤ height (2 * n) k := by
  intro k hk
  have hk' := mem_oddCols.1 hk
  have h3 := height_ge_three_of_mem hk
  by_cases h1 : k = 1
  · subst h1
    have := h.col1
    rw [start_one, use_one]; omega
  · by_cases hp : dn n = 1 ∧ k = p
    · obtain ⟨hd, rfl⟩ := hp
      have h4 : 3 < height (2 * n) k :=
        (lt_height (N := 2 * n) (k := k) (by omega) (by omega)).2 (by have := h.p8 hd; norm_num; omega)
      simp only [use, start, h1, hd, and_self, if_true, if_false]
      omega
    · simp only [use, start, h1, hp, if_false]
      omega

/-! ## The uncovered cells -/

theorem nodup_oddCols (N : ℕ) : (oddCols N).Nodup := List.Nodup.filter _ List.nodup_range'

theorem flatMap_ite_not_mem {l : List ℕ} {a : ℕ} (ha : a ∉ l) (x : List ℕ) :
    l.flatMap (fun k => if k = a then x else []) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro k hk
  rw [if_neg]
  rintro rfl
  exact ha hk

theorem flatMap_ite_mem : ∀ {l : List ℕ}, l.Nodup → ∀ {a : ℕ}, a ∈ l → ∀ x : List ℕ,
    l.flatMap (fun k => if k = a then x else []) = x
  | [], _, _, ha, _ => by simp at ha
  | k :: l, hnd, a, ha, x => by
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      by_cases hka : k = a
      · subst hka
        rw [if_pos rfl, flatMap_ite_not_mem hnd.1, List.append_nil]
      · rw [if_neg hka, List.nil_append]
        exact flatMap_ite_mem hnd.2 ((List.mem_cons.1 ha).resolve_left (fun h => hka h.symm)) x

/-- the cells that the blocks do not cover: the crumbs' cells `1, …, 2^(r−1)`, the top cell `2^t`
of column 1 when `d = +1`, the cell `p` when `d = −1` -/
theorem uncovered_perm {n r p : ℕ} (hn : 2 ≤ n) (h : Room n r p) :
    (uncoveredU (2 * n) (start n r p) (use n r p)).Perm
      (((List.range r).map fun i => 2 ^ i) ++
        (if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ (if dn n = 1 then [p] else [])) := by
  have hh : height (2 * n) 1 = Nat.log 2 (2 * n) + 1 := height_one _
  have hc := h.col1
  have h1mem : (1 : ℕ) ∈ oddCols (2 * n) := mem_oddCols.2 ⟨rfl, by omega⟩
  have key : ∀ k ∈ oddCols (2 * n), uncoveredCol (2 * n) k (start n r p k) (use n r p k) =
      (if k = 1 then ((List.range r).map fun i => 2 ^ i) ++
        (if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) else []) ++
      (if k = p then (if dn n = 1 then [p] else []) else []) := by
    intro k hk
    have hk3 := height_ge_three_of_mem hk
    by_cases h1 : k = 1
    · subst h1
      have hp1 : (if 1 = p then (if dn n = 1 then [p] else []) else []) = [] := by
        by_cases hd : dn n = 1
        · have := h.p3 hd
          rw [if_neg (by omega)]
        · simp [hd]
      rw [hp1, List.append_nil, if_pos rfl, uncoveredCol, start_one, use_one]
      congr 1
      · exact List.map_congr_left fun i _ => by rw [Nat.one_mul]
      · rcases up_cases n with hu | hu
        · rw [hu, show height (2 * n) 1 - r - (height (2 * n) 1 - r - 0) = 0 by omega]
          simp
        · rw [hu, show height (2 * n) 1 - r - (height (2 * n) 1 - r - 1) = 1 by omega,
            show r + (height (2 * n) 1 - r - 1) = Nat.log 2 (2 * n) by omega]
          simp
    · rw [if_neg h1, List.nil_append]
      by_cases hp : dn n = 1 ∧ k = p
      · obtain ⟨hd, rfl⟩ := hp
        have e1 : start n r k k = 1 := by simp [start, h1, hd]
        have e2 : use n r k k = height (2 * n) k - 1 := by simp [use, e1, h1]
        rw [uncoveredCol, e1, e2, if_pos rfl, if_pos hd,
          show height (2 * n) k - 1 - (height (2 * n) k - 1) = 0 by omega]
        simp
      · have e1 : start n r p k = 0 := by simp [start, h1, hp]
        have e2 : use n r p k = height (2 * n) k := by simp [use, e1, h1]
        rw [uncoveredCol, e1, e2, show height (2 * n) k - 0 - height (2 * n) k = 0 by omega]
        by_cases hkp : k = p
        · have hd : dn n ≠ 1 := fun hd => hp ⟨hd, hkp⟩
          simp [hkp, hd]
        · simp [hkp]
  unfold uncoveredU
  rw [List.flatMap_congr key]
  refine (flatMap_append_perm _ _ _).symm.trans ?_
  rw [flatMap_ite_mem (nodup_oddCols _) h1mem]
  refine List.Perm.append_left _ ?_
  by_cases hd : dn n = 1
  · have hpmem : p ∈ oddCols (2 * n) := mem_oddCols.2 ⟨h.podd hd, by have := h.p8 hd; omega⟩
    rw [flatMap_ite_mem (nodup_oddCols _) hpmem]
  · simp [hd]

/-- the number of uncovered cells is `r + [d = +1] + [d = −1]` -/
theorem length_uncovered {n r p : ℕ} (hn : 2 ≤ n) (h : Room n r p) :
    (uncoveredU (2 * n) (start n r p) (use n r p)).length = r + up n + dn n := by
  rw [(uncovered_perm hn h).length_eq]
  rcases up_cases n with hu | hu <;> rcases dn_cases n with hd | hd <;> simp [hu, hd]

/-! ## The pieces -/

theorem pieces_valid (n p e : ℕ) (cr : List ℕ) : ∀ q ∈ pieces n p e cr, q.Valid := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact crumbs_valid cr q hq
  · unfold squarePieces at hq
    split_ifs at hq
    · rw [List.mem_singleton.1 hq]; exact Piece.square_valid p e
    · simp at hq

/-- the cells of the pieces: `1, …, 2^(r−1)` and, for `d = −1`, `p²` and `p` -/
theorem pieces_cells (n p e : ℕ) (cr : List ℕ) : (pieces n p e cr).flatMap Piece.cells =
    ((List.range cr.length).map fun i => 2 ^ i) ++ (if dn n = 1 then [p ^ 2, p] else []) := by
  rw [pieces, List.flatMap_append, crumbs_cells]
  congr 1
  unfold squarePieces
  split_ifs <;> rfl

/-- the exponents of the pieces: the crumbs and, for `d = −1`, `e` and `2e` -/
theorem pieces_exps (n p e : ℕ) (cr : List ℕ) : (pieces n p e cr).flatMap Piece.exps =
    cr ++ (if dn n = 1 then [e, 2 * e] else []) := by
  rw [pieces, List.flatMap_append, crumbs_exps]
  congr 1
  unfold squarePieces
  split_ifs <;> rfl

/-- the square has no torque: the offset is the torque of the crumbs -/
theorem pieces_excess (n p e : ℕ) (cr : List ℕ) :
    ((pieces n p e cr).map Piece.excess).sum = (torque cr : ℤ) := by
  rw [pieces, List.map_append, List.sum_append, crumbs_excess]
  unfold squarePieces
  split_ifs <;> simp

/-- **`hcount`** — the board count, for any number of crumbs and the three values of `d`. -/
theorem board_count {n p : ℕ} (e : ℕ) (cr : List ℕ) (hn : 2 ≤ n) (h : Room n cr.length p) :
    (frameBases (2 * n)).length + ((pieces n p e cr).flatMap Piece.cells).length +
        ((pieces n p e cr).flatMap Piece.exps).length =
      2 * (uncoveredU (2 * n) (start n cr.length p) (use n cr.length p)).length +
        (frameExps (2 * n)).length := by
  rw [pieces_cells, pieces_exps, length_uncovered hn h]
  obtain ⟨hB, hE⟩ := card_frame n
  rcases dn_cases n with hd | hd <;> simp [hd] <;> omega

/-- **`hnum` from the exponents.** If the blocks' exponents `E`, the crumbs and (for `d = −1`) the
three numbers `p², e, 2e` are exactly the frame's exponents and (for `d = +1`) `2^t`, then every
number is used once. -/
theorem hnum_of_exps {n p : ℕ} (e : ℕ) (cr : List ℕ) (hn : 2 ≤ n) (h : Room n cr.length p)
    (E : List ℕ) (hE : (E ++ cr ++ (if dn n = 1 then [p ^ 2, e, 2 * e] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n))) :
    ((pieces n p e cr).flatMap Piece.cells ++ E ++ (pieces n p e cr).flatMap Piece.exps).Perm
      (uncoveredU (2 * n) (start n cr.length p) (use n cr.length p) ++ frameExps (2 * n)) := by
  have hu := uncovered_perm hn h
  rw [pieces_cells, pieces_exps]
  rw [List.perm_iff_count] at hE hu ⊢
  intro x
  have h1 := hE x; have h2 := hu x
  rcases dn_cases n with hd | hd <;>
    simp only [hd, List.count_append, if_true, if_false, zero_ne_one, List.count_cons,
      List.count_nil] at h1 h2 ⊢ <;> omega

/-! ## Column 1 comes out by the count alone -/

/-- the columns `m ≥ 3` (odd `k ≥ 3` with `4k ≤ N`) -/
def cols3 (N : ℕ) : List ℕ := (List.range' 2 (N / 4 - 1)).filter (fun k => k % 2 == 1)

theorem mem_cols3 {N k : ℕ} : k ∈ cols3 N ↔ k % 2 = 1 ∧ 3 ≤ k ∧ 4 * k ≤ N := by
  simp only [cols3, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  omega

theorem oddCols_eq (N : ℕ) (hN : 4 ≤ N) : oddCols N = 1 :: cols3 N := by
  obtain ⟨m, hm⟩ : ∃ m, N / 4 = m + 1 := ⟨N / 4 - 1, by omega⟩
  unfold oddCols cols3
  rw [hm, List.range'_succ]
  simp

/-- **The usable height of column 1 is a multiple of 4, by the count alone.** If the inventory
meets the demand of the columns `m ≥ 3` (as many triples, fives, sixes as there are columns
`m ≥ 3` of usable height `≡ 3, 1, 2 mod 4`) and every number is used once, then what is left for
column 1 is a whole number of quads: `use 1 + 4·(quads of the columns m ≥ 3) = 4·|Q|`. -/
theorem use_one_quads (n : ℕ) (hn : 2 ≤ n) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (huse : ∀ k ∈ oddCols (2 * n), 3 ≤ use k ∧ start k + use k ≤ height (2 * n) k)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount use (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount use (cols3 (2 * n)) 2)
    (hcount : (frameBases (2 * n)).length + (pieces.flatMap Piece.cells).length +
        (pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * n) start use).length + (frameExps (2 * n)).length)
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n))) :
    use 1 + 4 * quadSum use (cols3 (2 * n)) = 4 * Q.length := by
  have hsumU : (((oddCols (2 * n)).map fun k =>
      (uncoveredCol (2 * n) k (start k) (use k)).length).sum) +
      ((oddCols (2 * n)).map use).sum = ((oddCols (2 * n)).map (height (2 * n))).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [length_uncoveredCol]
    have := huse k hk
    omega
  have hlenU : (uncoveredU (2 * n) start use).length =
      ((oddCols (2 * n)).map fun k => (uncoveredCol (2 * n) k (start k) (use k)).length).sum := by
    simp [uncoveredU, List.length_flatMap]
  have hB := card_frameBases (2 * n)
  have h3 : ∀ k ∈ cols3 (2 * n), 3 ≤ use k := fun k hk =>
    (huse k (by rw [oddCols_eq _ (by omega)]; exact List.mem_cons_of_mem _ hk)).1
  have hS := sum_use use (cols3 (2 * n)) h3
  have hsp : ((oddCols (2 * n)).map use).sum = use 1 + ((cols3 (2 * n)).map use).sum := by
    rw [oddCols_eq _ (by omega), List.map_cons, List.sum_cons]
  have hI := blocksLen_inventory T3 T5 T6 Q l3 l5 l6 l4
  have hl := hnum.length_eq
  simp only [List.length_append, length_flatMap_fst] at hl
  omega

theorem use_one_mod4 (n : ℕ) (hn : 2 ≤ n) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (huse : ∀ k ∈ oddCols (2 * n), 3 ≤ use k ∧ start k + use k ≤ height (2 * n) k)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount use (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount use (cols3 (2 * n)) 2)
    (hcount : (frameBases (2 * n)).length + (pieces.flatMap Piece.cells).length +
        (pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * n) start use).length + (frameExps (2 * n)).length)
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n))) :
    use 1 % 4 = 0 := by
  have := use_one_quads n hn start use T3 T5 T6 Q pieces huse l3 l5 l6 l4 c3 c5 c6 hcount hnum
  omega

/-- a column of usable height `≡ 0 (mod 4)` asks for no head -/
theorem classCount_oddCols {N : ℕ} (hN : 4 ≤ N) (use : ℕ → ℕ) (h1 : use 1 % 4 = 0) {j : ℕ}
    (hj : j ≠ 0) : classCount use (oddCols N) j = classCount use (cols3 N) j := by
  rw [oddCols_eq N hN, classCount_cons, h1, if_neg (fun h => hj h.symm), Nat.add_zero]

/-- **Frame theorem for a free column.** As `solution_of_inventory_offset` (Agent C), but the
inventory has to meet the demand of the columns `m ≥ 3` only: column 1 then comes out in quads by
the count (`use_one_mod4`). -/
theorem solution_of_free_column (n : ℕ) (hn : 2 ≤ n) (start use : ℕ → ℕ)
    (T3 T5 T6 Q : List Block) (pieces : List Piece)
    (huse : ∀ k ∈ oddCols (2 * n), 3 ≤ use k ∧ start k + use k ≤ height (2 * n) k)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount use (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount use (cols3 (2 * n)) 2)
    (hcount : (frameBases (2 * n)).length + (pieces.flatMap Piece.cells).length +
        (pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * n) start use).length + (frameExps (2 * n)).length)
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n)))
    (hvalid : ∀ q ∈ pieces, q.Valid)
    (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      10 * xs.length + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : |(pieces.map Piece.excess).sum| ≤
      10 * xs.length + (F.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((F.map (wsum 0)).sum + (pieces.map Piece.excess).sum)) :
    Nonempty (Solution n) := by
  have h1 := use_one_mod4 n hn start use T3 T5 T6 Q pieces huse l3 l5 l6 l4 c3 c5 c6 hcount hnum
  have hN : 4 ≤ 2 * n := by omega
  exact solution_of_inventory_offset n start use T3 T5 T6 Q pieces huse l3 l5 l6 l4
    (by rw [classCount_oddCols hN use h1 (by norm_num)]; exact c3)
    (by rw [classCount_oddCols hN use h1 (by norm_num)]; exact c5)
    (by rw [classCount_oddCols hN use h1 (by norm_num)]; exact c6)
    hcount hnum hvalid F Qa xs hsplit hF hQ hK hg hE hpar

/-! ## The frame theorem for the crumbs -/

/-- usable heights of the columns `m ≥ 3`: the height, one less for the column of the square -/
theorem use_cols3 (n r p : ℕ) {k : ℕ} (hk : k ∈ cols3 (2 * n)) :
    use n r p k = height (2 * n) k - (if dn n = 1 ∧ k = p then 1 else 0) := by
  have h1 : k ≠ 1 := by have := mem_cols3.1 hk; omega
  simp [use, start, h1]

/-- usable height of a column `m ≥ 3`: it does not depend on the crumbs -/
def use3 (n p k : ℕ) : ℕ := height (2 * n) k - (if dn n = 1 ∧ k = p then 1 else 0)

/-- the demand of the columns `m ≥ 3` does not depend on the number of crumbs -/
theorem classCount_use (n r p j : ℕ) :
    classCount (use n r p) (cols3 (2 * n)) j = classCount (use3 n p) (cols3 (2 * n)) j := by
  unfold classCount
  refine List.countP_congr fun k hk => ?_
  rw [use_cols3 n r p hk, use3]

/-- **The frame theorem for the free column with crumbs.** `cr` = the crumbs (in the order of
their cells `1, 2, 4, …`), `p` = the root of the square, `e` = its exponent: `(p²)^e = p^(2e)`
(both used only when `d = −1`). Given room,
an inventory that meets the demand of the columns `m ≥ 3`, exponents that are exactly the frame's
(with the corrections for `d = ±1`), and a scale that absorbs the crumbs' torque as an offset,
there is a solution. The pieces' validity, `huse`, `hcount`, the reduction of `hnum`, and the
class of column 1 are discharged here. The demand (`c3`, `c5`, `c6`) is stated with `use3`, which
does not depend on the crumbs. -/
theorem solution_of_crumbs (n : ℕ) (hn : 2 ≤ n) (p e : ℕ) (cr : List ℕ)
    (hroom : Room n cr.length p) (T3 T5 T6 Q : List Block)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount (use3 n p) (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount (use3 n p) (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount (use3 n p) (cols3 (2 * n)) 2)
    (hexps : ((T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++ cr ++
        (if dn n = 1 then [p ^ 2, e, 2 * e] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)))
    (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
    (hg : ∀ i (h : i < F.length), |wsum 0 F[i]| ≤
      10 * xs.length + ((F.drop (i + 1)).map fun b => |wsum 0 b|).sum)
    (hE : (torque cr : ℤ) ≤ 10 * xs.length + (F.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((F.map (wsum 0)).sum + (torque cr : ℤ))) :
    Nonempty (Solution n) := by
  refine solution_of_free_column n hn (start n cr.length p) (use n cr.length p) T3 T5 T6 Q
    (pieces n p e cr) (pack hroom) l3 l5 l6 l4 (by rw [classCount_use]; exact c3)
    (by rw [classCount_use]; exact c5) (by rw [classCount_use]; exact c6)
    (board_count e cr hn hroom) (hnum_of_exps e cr hn hroom _ hexps) (pieces_valid n p e cr) F Qa xs hsplit hF hQ hK hg ?_ ?_
  · rw [pieces_excess, abs_of_nonneg (by positivity)]; exact hE
  · rw [pieces_excess]; exact hpar

end PowerProducts.FC
