import FC.Crumbs
import CoinsN.Change

/-!
# The frame theorem with explicit orders and crumbs on alternating sides (agent LF)

The verified frame (`LN/`, `FC/`) finds the sides of the blocks by a greedy scale. Here the
blocks come with their sides (Agent K's rule, `CoinsN/Change.lean`), so the frame only has to
check a sum:

* `solution_of_inventory_orders`: the inventory form of the frame theorem with **chosen orders**:
  canonical blocks `T3, T5, T6, Q` (they fix the exponents and the assignment to columns) and a
  list `L` of versions of them (`Rel`: the same exponents in any order and with any signs of
  sum 0) with `Σ torque(L) + Σ excess(pieces) = 0`. A column may also be unused (`use k = 0`).
  It is LN's `solution_of_columns_choice` behind LN's `assign`.
* crumbs on **alternating sides**: `scrumbs cr` puts `cr[j]` on the cell `2^j`, on the left for
  even `j` and on the right for odd `j`; total excess `storque cr = Σ (−1)^j · j · cr[j]`;
  `storque_bounds`: `−25B ≤ storque cr ≤ 20B` for at most ten crumbs `≤ B`.
* `Tray n r p`: `r` crumbs fit in column 1 (`r + [d = +1] ≤ |column 1|`; the column may be
  full, compare `FC.Room`, which keeps three cells), and `p` is an odd column `≥ 3` of height
  `≥ 4` when `d = −1`. `uncovered_perm`, `board_count`, `hnum_of_exps` are those of
  `FC/Crumbs.lean` under this weaker hypothesis.
* **`solution_of_orders`**: the frame theorem for the free column with crumbs on alternating
  sides and blocks in chosen orders. The demand is stated for the columns `m ≥ 3`; column 1
  takes quads by the count (`use_one_quads`), possibly none.

`FC/Crumbs.lean` is not modified; `FC.solution_of_crumbs` is not used here.
-/

namespace PowerProducts.CoinsN

open PowerProducts PowerProducts.TileFrame PowerProducts.FC

/-! ## The inventory with chosen orders -/

theorem flatMap_ite_filter {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → List β) :
    ∀ l : List α, l.flatMap (fun k => if p k then [] else f k) = (l.filter fun k => ¬ p k).flatMap f
  | [] => rfl
  | a :: l => by
      have ih := flatMap_ite_filter p f l
      by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem classCount_filter (use : ℕ → ℕ) {j : ℕ} (hj : j ≠ 0) : ∀ ks : List ℕ,
    classCount use (ks.filter fun k => ¬ use k = 0) j = classCount use ks j
  | [] => rfl
  | k :: ks => by
      have ih := classCount_filter use hj ks
      by_cases h : use k = 0
      · rw [List.filter_cons, classCount_cons, ← ih]
        simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Nat.zero_mod]
        rw [if_neg (fun e => hj e.symm), Nat.add_zero]
      · rw [List.filter_cons, classCount_cons, ← ih]
        simp only [h, not_false_eq_true, decide_true, ite_true]
        rw [classCount_cons]

theorem quadSum_filter (use : ℕ → ℕ) : ∀ ks : List ℕ,
    quadSum use (ks.filter fun k => ¬ use k = 0) = quadSum use ks
  | [] => rfl
  | k :: ks => by
      have ih := quadSum_filter use ks
      unfold quadSum at ih ⊢
      by_cases h : use k = 0
      · simp only [List.filter_cons, h, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, List.map_cons, List.sum_cons, ih]
        simp [quadsOf]
      · simp only [List.filter_cons, h, not_false_eq_true, decide_true, ite_true, List.map_cons,
          List.sum_cons, ih]

/-- **The frame theorem, inventory form, with chosen orders.** Canonical blocks `T3, T5, T6, Q`
(their exponents and sizes), versions `L` of them in the same order (`Rel`), the balance as one
equation. A column may be left out (`use k = 0`). -/
theorem solution_of_inventory_orders (n : ℕ) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (huse : ∀ k ∈ oddCols (2 * n), (use k = 0 ∨ 3 ≤ use k) ∧ start k + use k ≤ height (2 * n) k)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount use (oddCols (2 * n)) 3)
    (c5 : T5.length = classCount use (oddCols (2 * n)) 1)
    (c6 : T6.length = classCount use (oddCols (2 * n)) 2)
    (cq : Q.length = quadSum use (oddCols (2 * n)))
    (hnum : (pieces.flatMap Piece.cells ++ (T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++
        pieces.flatMap Piece.exps).Perm (uncoveredU (2 * n) start use ++ frameExps (2 * n)))
    (hvalid : ∀ p ∈ pieces, p.Valid)
    (L : List Block) (hrel : List.Forall₂ Rel (T3 ++ T5 ++ T6 ++ Q) L)
    (hbal : (L.map (wsum 0)).sum + (pieces.map Piece.excess).sum = 0) :
    Nonempty (Solution n) := by
  set ks := oddCols (2 * n) with hks
  set ks' := ks.filter fun k => ¬ use k = 0 with hks'
  have hmem' : ∀ k, k ∈ ks' ↔ k ∈ ks ∧ ¬ use k = 0 := by
    intro k; rw [hks', List.mem_filter]; simp
  obtain ⟨hlen, hperm⟩ := assign_spec use ks' T3 T5 T6 Q
    (List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range'))
    (fun k hk => by
      have h := (hmem' k).1 hk
      rcases (huse k h.1).1 with h0 | h3
      · exact absurd h0 h.2
      · exact h3)
    l3 l5 l6 l4 (by rw [classCount_filter use (by norm_num)]; exact c3)
    (by rw [classCount_filter use (by norm_num)]; exact c5)
    (by rw [classCount_filter use (by norm_num)]; exact c6)
    (by rw [quadSum_filter]; exact cq)
  set blocks : ℕ → List Block := fun k => if use k = 0 then [] else assign use ks' T3 T5 T6 Q k
    with hblocks
  have hflat : ks.flatMap blocks = ks'.flatMap (assign use ks' T3 T5 T6 Q) :=
    flatMap_ite_filter (fun k => use k = 0) _ ks
  have hblen : ∀ k ∈ ks, blocksLen (blocks k) = use k := by
    intro k hk
    by_cases h0 : use k = 0
    · simp [hblocks, h0, blocksLen]
    · simp only [hblocks, h0, ite_false]
      exact hlen k ((hmem' k).2 ⟨hk, h0⟩)
  have hunc : uncovered (2 * n) start blocks = uncoveredU (2 * n) start use := by
    unfold uncovered uncoveredU
    refine List.flatMap_congr ?_
    intro k hk
    rw [hblen k hk]
  refine solution_of_columns_choice n start blocks pieces ?_ ?_ ?_ hvalid (T3 ++ T5 ++ T6 ++ Q) L
    ?_ hrel hbal
  · intro k hk; rw [hblen k hk]; exact (huse k hk).2
  · rw [hunc, ← hks, hflat]
    have hp := hperm.flatMap_right (List.map Prod.fst)
    rw [List.perm_iff_count] at hp hnum ⊢
    intro a
    have h1 := hp a; have h2 := hnum a
    simp only [List.count_append] at h1 h2 ⊢
    omega
  · intro k hk b hb hnil
    have hb' : b ∈ ks.flatMap blocks := List.mem_flatMap.2 ⟨k, hk, hb⟩
    rw [hflat] at hb'
    have := hperm.subset hb'
    subst hnil
    simp only [List.mem_append] at this
    rcases this with ((h | h) | h) | h
    · exact absurd (l3 _ h) (by simp)
    · exact absurd (l5 _ h) (by simp)
    · exact absurd (l6 _ h) (by simp)
    · exact absurd (l4 _ h) (by simp)
  · rw [← hks, hflat]; exact hperm.symm

/-! ## Crumbs on alternating sides -/

/-- the exponent `e` alone on the cell `2^j` of column 1: on the left for even `j`, on the right
for odd `j` -/
def scrumbPiece (j e : ℕ) : Piece :=
  if j % 2 = 0 then ⟨[(2 ^ j, e)], [], 0, j * e⟩ else ⟨[], [(2 ^ j, e)], j * e, 0⟩

theorem scrumbPiece_valid (j e : ℕ) : (scrumbPiece j e).Valid := by
  unfold scrumbPiece; split_ifs <;> simp [Piece.Valid, ← pow_mul]

theorem scrumbPiece_cells (j e : ℕ) : (scrumbPiece j e).cells = (crumbPiece j e).cells := by
  unfold scrumbPiece crumbPiece; split_ifs <;> rfl

theorem scrumbPiece_exps (j e : ℕ) : (scrumbPiece j e).exps = (crumbPiece j e).exps := by
  unfold scrumbPiece crumbPiece; split_ifs <;> rfl

theorem scrumbPiece_excess (j e : ℕ) :
    (scrumbPiece j e).excess = sg (decide (j % 2 = 0)) * ((j : ℤ) * e) := by
  unfold scrumbPiece; split_ifs with h <;> simp [Piece.excess, sg, h]

/-- the crumbs `es` on the cells `2^j, 2^(j+1), …`, sides alternating -/
def scrumbsFrom : ℕ → List ℕ → List Piece
  | _, [] => []
  | j, e :: es => scrumbPiece j e :: scrumbsFrom (j + 1) es

/-- the crumbs `cr` on the cells `1, 2, 4, …` of column 1, on the left, right, left, … -/
def scrumbs (cr : List ℕ) : List Piece := scrumbsFrom 0 cr

/-- `Σ_i (−1)^(j+i) · (j + i) · es[i]` -/
def storqueFrom : ℕ → List ℕ → ℤ
  | _, [] => 0
  | j, e :: es => sg (decide (j % 2 = 0)) * ((j : ℤ) * e) + storqueFrom (j + 1) es

/-- the torque of the crumbs on alternating sides: `Σ_j (−1)^j · j · cr[j]` -/
def storque (cr : List ℕ) : ℤ := storqueFrom 0 cr

theorem scrumbsFrom_valid : ∀ (j : ℕ) (es : List ℕ), ∀ q ∈ scrumbsFrom j es, q.Valid
  | _, [] => by simp [scrumbsFrom]
  | j, e :: es => by
      intro q hq
      simp only [scrumbsFrom, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact scrumbPiece_valid j e
      · exact scrumbsFrom_valid (j + 1) es q hq

theorem scrumbsFrom_cells : ∀ (j : ℕ) (es : List ℕ),
    (scrumbsFrom j es).flatMap Piece.cells = (crumbsFrom j es).flatMap Piece.cells
  | _, [] => rfl
  | j, e :: es => by
      simp only [scrumbsFrom, crumbsFrom, List.flatMap_cons, scrumbsFrom_cells (j + 1) es,
        scrumbPiece_cells]

theorem scrumbsFrom_exps : ∀ (j : ℕ) (es : List ℕ),
    (scrumbsFrom j es).flatMap Piece.exps = (crumbsFrom j es).flatMap Piece.exps
  | _, [] => rfl
  | j, e :: es => by
      simp only [scrumbsFrom, crumbsFrom, List.flatMap_cons, scrumbsFrom_exps (j + 1) es,
        scrumbPiece_exps]

theorem scrumbsFrom_excess : ∀ (j : ℕ) (es : List ℕ),
    ((scrumbsFrom j es).map Piece.excess).sum = storqueFrom j es
  | _, [] => by simp [scrumbsFrom, storqueFrom]
  | j, e :: es => by
      simp only [scrumbsFrom, storqueFrom, List.map_cons, List.sum_cons,
        scrumbsFrom_excess (j + 1) es, scrumbPiece_excess]

/-- the weights of the even and of the odd cells among `j, …, j + len − 1` -/
def evenW : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, len + 1 => (if j % 2 = 0 then j else 0) + evenW (j + 1) len

def oddW : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, len + 1 => (if j % 2 = 0 then 0 else j) + oddW (j + 1) len

theorem storqueFrom_bounds (B : ℕ) : ∀ (j : ℕ) (es : List ℕ), (∀ e ∈ es, e ≤ B) →
    -((oddW j es.length * B : ℕ) : ℤ) ≤ storqueFrom j es ∧
      storqueFrom j es ≤ ((evenW j es.length * B : ℕ) : ℤ)
  | _, [], _ => by simp [storqueFrom, evenW, oddW]
  | j, e :: es, h => by
      obtain ⟨ih1, ih2⟩ := storqueFrom_bounds B (j + 1) es
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have he : j * e ≤ j * B := Nat.mul_le_mul_left _ (h e List.mem_cons_self)
      have e1 : ((j : ℤ) * e) = ((j * e : ℕ) : ℤ) := by push_cast; ring
      simp only [storqueFrom, List.length_cons, evenW, oddW, e1]
      by_cases hj : j % 2 = 0
      · simp only [hj, ite_true, decide_true, sg, one_mul, Nat.zero_add]
        rw [show (j + evenW (j + 1) es.length) * B = j * B + evenW (j + 1) es.length * B by ring]
        generalize j * e = a at he ⊢
        generalize j * B = b at he ⊢
        generalize oddW (j + 1) es.length * B = o at ih1 ⊢
        generalize evenW (j + 1) es.length * B = v at ih2 ⊢
        constructor <;> omega
      · simp only [hj, ite_false, decide_false, sg, Bool.false_eq_true, Nat.zero_add]
        rw [show (j + oddW (j + 1) es.length) * B = j * B + oddW (j + 1) es.length * B by ring]
        generalize j * e = a at he ⊢
        generalize j * B = b at he ⊢
        generalize oddW (j + 1) es.length * B = o at ih1 ⊢
        generalize evenW (j + 1) es.length * B = v at ih2 ⊢
        constructor <;> omega

theorem evenW_mono (j : ℕ) : ∀ {r s : ℕ}, r ≤ s → evenW j r ≤ evenW j s := by
  intro r s h
  induction r generalizing j s with
  | zero => exact Nat.zero_le _
  | succ r ih =>
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp only [evenW]
      exact Nat.add_le_add_left (ih (j + 1) (by omega)) _

theorem oddW_mono (j : ℕ) : ∀ {r s : ℕ}, r ≤ s → oddW j r ≤ oddW j s := by
  intro r s h
  induction r generalizing j s with
  | zero => exact Nat.zero_le _
  | succ r ih =>
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp only [oddW]
      exact Nat.add_le_add_left (ih (j + 1) (by omega)) _

/-- **Bound on the crumbs' torque**: at most ten crumbs, each `≤ B`, on alternating sides:
`−25·B ≤ storque cr ≤ 20·B` (the odd cells weigh `1 + 3 + 5 + 7 + 9`, the even ones
`2 + 4 + 6 + 8`). -/
theorem storque_bounds (B : ℕ) (cr : List ℕ) (hr : cr.length ≤ 10) (h : ∀ e ∈ cr, e ≤ B) :
    -(25 * (B : ℤ)) ≤ storque cr ∧ storque cr ≤ 20 * (B : ℤ) := by
  obtain ⟨h1, h2⟩ := storqueFrom_bounds B 0 cr h
  have ho : oddW 0 cr.length * B ≤ 25 * B :=
    Nat.mul_le_mul_right _ (le_trans (oddW_mono 0 hr) (by decide))
  have he : evenW 0 cr.length * B ≤ 20 * B :=
    Nat.mul_le_mul_right _ (le_trans (evenW_mono 0 hr) (by decide))
  unfold storque
  constructor <;> omega

theorem scrumbs_valid (cr : List ℕ) : ∀ q ∈ scrumbs cr, q.Valid := scrumbsFrom_valid 0 cr

theorem scrumbs_cells (cr : List ℕ) :
    (scrumbs cr).flatMap Piece.cells = (crumbs cr).flatMap Piece.cells := scrumbsFrom_cells 0 cr

theorem scrumbs_exps (cr : List ℕ) :
    (scrumbs cr).flatMap Piece.exps = (crumbs cr).flatMap Piece.exps := scrumbsFrom_exps 0 cr

theorem scrumbs_excess (cr : List ℕ) : ((scrumbs cr).map Piece.excess).sum = storque cr :=
  scrumbsFrom_excess 0 cr

/-! ## The board: column 1 may be full -/

/-- **Room for the tray**: `r` crumbs fit in column 1 (which may then be full); for `d = −1`,
`p` is an odd column `≥ 3` of height `≥ 4`. -/
structure Tray (n r p : ℕ) : Prop where
  col1 : r + up n ≤ height (2 * n) 1
  podd : dn n = 1 → p % 2 = 1
  p3 : dn n = 1 → 3 ≤ p
  p8 : dn n = 1 → 8 * p ≤ 2 * n

instance (n r p : ℕ) : Decidable (Tray n r p) :=
  decidable_of_iff (r + up n ≤ height (2 * n) 1 ∧ (dn n = 1 → p % 2 = 1) ∧ (dn n = 1 → 3 ≤ p) ∧
    (dn n = 1 → 8 * p ≤ 2 * n))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.col1, h.podd, h.p3, h.p8⟩⟩

/-- the pieces: the crumbs on alternating sides and, for `d = −1`, the square -/
def spieces (n p e : ℕ) (cr : List ℕ) : List Piece := scrumbs cr ++ squarePieces n p e

theorem spieces_cells (n p e : ℕ) (cr : List ℕ) :
    (spieces n p e cr).flatMap Piece.cells = (pieces n p e cr).flatMap Piece.cells := by
  rw [spieces, pieces, List.flatMap_append, List.flatMap_append, scrumbs_cells]

theorem spieces_exps (n p e : ℕ) (cr : List ℕ) :
    (spieces n p e cr).flatMap Piece.exps = (pieces n p e cr).flatMap Piece.exps := by
  rw [spieces, pieces, List.flatMap_append, List.flatMap_append, scrumbs_exps]

theorem spieces_valid (n p e : ℕ) (cr : List ℕ) : ∀ q ∈ spieces n p e cr, q.Valid := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact scrumbs_valid cr q hq
  · exact pieces_valid n p e [] q (by simpa [pieces, crumbs, crumbsFrom] using hq)

theorem spieces_excess (n p e : ℕ) (cr : List ℕ) :
    ((spieces n p e cr).map Piece.excess).sum = storque cr := by
  rw [spieces, List.map_append, List.sum_append, scrumbs_excess]
  unfold squarePieces
  split_ifs <;> simp

/-- usable heights: inside the columns; at least 3 for the columns `m ≥ 3` -/
theorem pack {n r p : ℕ} (h : Tray n r p) : ∀ k ∈ oddCols (2 * n),
    (k ≠ 1 → 3 ≤ use n r p k) ∧ start n r p k + use n r p k ≤ height (2 * n) k := by
  intro k hk
  have hk' := mem_oddCols.1 hk
  have h3 := height_ge_three_of_mem hk
  by_cases h1 : k = 1
  · subst h1
    have := h.col1
    rw [start_one, use_one]
    exact ⟨fun h => absurd rfl h, by omega⟩
  · by_cases hp : dn n = 1 ∧ k = p
    · obtain ⟨hd, rfl⟩ := hp
      have h4 : 3 < height (2 * n) k :=
        (lt_height (N := 2 * n) (k := k) (by omega) (by omega)).2 (by have := h.p8 hd; norm_num; omega)
      simp only [use, start, h1, hd, and_self, ite_true, ite_false]
      omega
    · simp only [use, start, h1, hp, ite_false]
      omega

/-- the cells that the blocks do not cover (`FC.uncovered_perm` for a tray) -/
theorem uncovered_perm {n r p : ℕ} (hn : 2 ≤ n) (h : Tray n r p) :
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

theorem length_uncovered {n r p : ℕ} (hn : 2 ≤ n) (h : Tray n r p) :
    (uncoveredU (2 * n) (start n r p) (use n r p)).length = r + up n + dn n := by
  rw [(uncovered_perm hn h).length_eq]
  rcases up_cases n with hu | hu <;> rcases dn_cases n with hd | hd <;> simp [hu, hd]

/-- the board count (`FC.board_count` for a tray) -/
theorem board_count {n p : ℕ} (e : ℕ) (cr : List ℕ) (hn : 2 ≤ n) (h : Tray n cr.length p) :
    (frameBases (2 * n)).length + ((spieces n p e cr).flatMap Piece.cells).length +
        ((spieces n p e cr).flatMap Piece.exps).length =
      2 * (uncoveredU (2 * n) (start n cr.length p) (use n cr.length p)).length +
        (frameExps (2 * n)).length := by
  rw [spieces_cells, spieces_exps, pieces_cells, pieces_exps, length_uncovered hn h]
  obtain ⟨hB, hE⟩ := card_frame n
  rcases dn_cases n with hd | hd <;> simp [hd] <;> omega

/-- `hnum` from the exponents (`FC.hnum_of_exps` for a tray) -/
theorem hnum_of_exps {n p : ℕ} (e : ℕ) (cr : List ℕ) (hn : 2 ≤ n) (h : Tray n cr.length p)
    (E : List ℕ) (hE : (E ++ cr ++ (if dn n = 1 then [p ^ 2, e, 2 * e] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n))) :
    ((spieces n p e cr).flatMap Piece.cells ++ E ++ (spieces n p e cr).flatMap Piece.exps).Perm
      (uncoveredU (2 * n) (start n cr.length p) (use n cr.length p) ++ frameExps (2 * n)) := by
  have hu := uncovered_perm hn h
  rw [spieces_cells, spieces_exps, pieces_cells, pieces_exps]
  rw [List.perm_iff_count] at hE hu ⊢
  intro x
  have h1 := hE x; have h2 := hu x
  rcases dn_cases n with hd | hd <;>
    simp only [hd, List.count_append, ite_true, ite_false, zero_ne_one, List.count_cons,
      List.count_nil] at h1 h2 ⊢ <;> omega

/-! ## Column 1 comes out by the count -/

/-- `FC.use_one_quads` when only the columns `m ≥ 3` are known to have usable height `≥ 3` -/
theorem use_one_quads (n : ℕ) (hn : 2 ≤ n) (start use : ℕ → ℕ) (T3 T5 T6 Q : List Block)
    (pieces : List Piece)
    (hfit : ∀ k ∈ oddCols (2 * n), start k + use k ≤ height (2 * n) k)
    (h3 : ∀ k ∈ cols3 (2 * n), 3 ≤ use k)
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
    have := hfit k hk
    omega
  have hlenU : (uncoveredU (2 * n) start use).length =
      ((oddCols (2 * n)).map fun k => (uncoveredCol (2 * n) k (start k) (use k)).length).sum := by
    simp [uncoveredU, List.length_flatMap]
  have hB := card_frameBases (2 * n)
  have hS := sum_use use (cols3 (2 * n)) h3
  have hsp : ((oddCols (2 * n)).map use).sum = use 1 + ((cols3 (2 * n)).map use).sum := by
    rw [oddCols_eq _ (by omega), List.map_cons, List.sum_cons]
  have hI := blocksLen_inventory T3 T5 T6 Q l3 l5 l6 l4
  have hl := hnum.length_eq
  simp only [List.length_append, length_flatMap_fst] at hl
  omega

/-! ## The frame theorem -/

/-- **The frame theorem for the free column with chosen orders.** `cr` = the crumbs, in the
order of their cells `1, 2, 4, …`, on alternating sides; `p`, `e`: the square `(p²)^e = p^(2e)`
(for `d = −1`). Given a tray, canonical blocks `T3, T5, T6, Q` that meet the demand of the
columns `m ≥ 3`, exponents that are exactly the frame's, and versions `L` of the blocks whose
torques cancel the crumbs' torque, there is a solution. -/
theorem solution_of_orders (n : ℕ) (hn : 2 ≤ n) (p e : ℕ) (cr : List ℕ)
    (htray : Tray n cr.length p) (T3 T5 T6 Q : List Block)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount (use3 n p) (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount (use3 n p) (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount (use3 n p) (cols3 (2 * n)) 2)
    (hexps : ((T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++ cr ++
        (if dn n = 1 then [p ^ 2, e, 2 * e] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)))
    (L : List Block) (hrel : List.Forall₂ Rel (T3 ++ T5 ++ T6 ++ Q) L)
    (hbal : (L.map (wsum 0)).sum + storque cr = 0) :
    Nonempty (Solution n) := by
  set st := start n cr.length p
  set us := use n cr.length p
  have hN : 4 ≤ 2 * n := by omega
  have hpack := pack htray
  have c3' : T3.length = classCount us (cols3 (2 * n)) 3 := by rw [classCount_use]; exact c3
  have c5' : T5.length = classCount us (cols3 (2 * n)) 1 := by rw [classCount_use]; exact c5
  have c6' : T6.length = classCount us (cols3 (2 * n)) 2 := by rw [classCount_use]; exact c6
  have hnum := hnum_of_exps e cr hn htray _ hexps
  have hmem3 : ∀ k ∈ cols3 (2 * n), k ∈ oddCols (2 * n) ∧ k ≠ 1 := by
    intro k hk
    have := mem_cols3.1 hk
    exact ⟨by rw [oddCols_eq _ hN]; exact List.mem_cons_of_mem _ hk, by omega⟩
  have h3 : ∀ k ∈ cols3 (2 * n), 3 ≤ us k := fun k hk =>
    (hpack k (hmem3 k hk).1).1 (hmem3 k hk).2
  have h1q := use_one_quads n hn st us T3 T5 T6 Q (spieces n p e cr) (fun k hk => (hpack k hk).2) h3
    l3 l5 l6 l4 c3' c5' c6' (board_count e cr hn htray) hnum
  have h1 : us 1 % 4 = 0 := by omega
  refine solution_of_inventory_orders n st us T3 T5 T6 Q (spieces n p e cr) ?_ l3 l5 l6 l4
    (by rw [classCount_oddCols hN us h1 (by norm_num)]; exact c3')
    (by rw [classCount_oddCols hN us h1 (by norm_num)]; exact c5')
    (by rw [classCount_oddCols hN us h1 (by norm_num)]; exact c6')
    ?_ hnum (spieces_valid n p e cr) L hrel (by rw [spieces_excess]; exact hbal)
  · intro k hk
    refine ⟨?_, (hpack k hk).2⟩
    by_cases hk1 : k = 1
    · subst hk1; omega
    · exact Or.inr ((hpack k hk).1 hk1)
  · have e1 : quadSum us (oddCols (2 * n)) = quadsOf (us 1) + quadSum us (cols3 (2 * n)) := by
      rw [oddCols_eq _ hN]; simp [quadSum]
    have e2 : quadsOf (us 1) = us 1 / 4 := by
      unfold quadsOf
      rcases headLen_cases (us 1) with ⟨_, hh⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
      · rw [hh, Nat.sub_zero]
      · omega
      · omega
      · omega
    rw [e1, e2]; omega

end PowerProducts.CoinsN
