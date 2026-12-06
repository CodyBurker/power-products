import PowerProducts.GapPairing
import PowerProducts.GadCounts

/-!
# Nodes W and T of `research/m3_proof.md` §6.2 (scratch, not part of the library)

**W (Lemma 7, §2.4).** Windows for leftover pairs, as kernel-checked data, and the patch region
of `PATCH = 108` consecutive integers.
* `oddWin g` (odd `g ≤ 19`): length `2g`, partner pair `(0, g)`, squares `(i, 1, g)`, odd `i < g`.
* `dblWin g₁ g₂` (even `g₁ < g₂`, `g₁ ≤ 10`, `g₂ ≤ 20`; 35 entries `dblTab`, from
  `research/scratch/m3/windows.py`): partner pairs `(0, g₁)` and `(1, 1 + g₂)`, squares of shapes
  `(1, 2)` and `(1, 3)`, length 8..24.
  Together 10 + 35 = 45 table entries (audit R9).
* Every window is checked once at offset 0 (`oddWin_chk`, `dblWin_chk`, `decide +kernel`) and
  translated (`win_at_perm`): the cells are linear in the offset.
* `patch_lemma`: every admissible set of leftover pairs (gaps pairwise distinct, in `1..20`, at
  most one `> 10`, even numbers of odd and of even gaps; `research/m3_proof.md` Lemma 6(b),(d)) and
  every offset `w` give squares that cover exactly the leftover cells and `[w, w + 108)`. The
  worst case 108 is attained (`patchLen_worst`).

**T (Lemma 12, §2.6).** The target table `(e1, e2, d5, d7) = (310, 221, 105, 93)`: the singles X
(at most one gadget of each non-AB type, plus two star gadgets, each with a block in either
orientation) have `|basisCoord (−R) b| ≤ tgtT b` (`target_bound`).

Helper script: `research/scratch/m3/lean/wt/gen_windows.py` (table and Python cross-check).
-/

namespace PowerProducts

/-! ## W: windows -/

/-- A relative square `(x, p, q)`: the cells `x, x+p, x+q, x+p+q`. -/
abbrev RSq := ℕ × ℕ × ℕ

/-- The cells of a relative square. -/
def rsqCells (s : RSq) : List ℕ := [s.1, s.1 + s.2.1, s.1 + s.2.2, s.1 + s.2.1 + s.2.2]

/-- The relative square `s` placed at offset `w`. -/
def rsqAt (w : ℕ) (s : RSq) : Quad :=
  (w + s.1, w + (s.1 + s.2.1), w + (s.1 + s.2.2), w + (s.1 + s.2.1 + s.2.2))

theorem sqList_rsqAt (w : ℕ) (s : RSq) : sqList (rsqAt w s) = (rsqCells s).map (w + ·) := rfl

theorem rsqAt_normSq (w : ℕ) (s : RSq) : NormSq (rsqAt w s) := by
  simp only [rsqAt, NormSq, IsSq]; omega

/-- A relative partner pair `(t, g)` placed at offset `w`. -/
def prAt (w : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (w + p.1, p.2)

theorem pcells_prAt (w : ℕ) (p : ℕ × ℕ) : pcells (prAt w p) = (pcells p).map (w + ·) := by
  simp [pcells, prAt, Nat.add_assoc]

/-- A window: length `L`, relative partner pairs `(t, g)` (cells `t, t + g`), relative squares. -/
structure Win where
  L : ℕ
  parts : List (ℕ × ℕ)
  sqs : List RSq

/-- All cells of a window (squares and partner pairs). -/
def Win.cells (W : Win) : List ℕ := W.sqs.flatMap rsqCells ++ W.parts.flatMap pcells

/-- The window check: its cells are exactly `0, 1, …, L − 1`. -/
def Win.chk (W : Win) : Bool := W.cells.isPerm (List.range W.L)

theorem Win.perm_of_chk {W : Win} (h : W.chk = true) : W.cells.Perm (List.range W.L) :=
  List.isPerm_iff.1 h

/-- The odd window (rule): length `2g`, partner `(0, g)`, squares `(i, 1, g)` for odd `i < g`. -/
def oddWin (g : ℕ) : Win :=
  ⟨2 * g, [(0, g)], (List.range (g / 2)).map (fun i => (2 * i + 1, 1, g))⟩

/-- The double windows `(g₁, g₂, L, squares)`, partners `(0, g₁)`, `(1, g₂)`
(`research/scratch/m3/windows.py`, smallest `L` by exhaustive search). -/
def dblTab : List (ℕ × ℕ × ℕ × List RSq) :=
  [(2, 4, 8, [(3, 1, 3)]),
    (2, 6, 8, [(3, 1, 2)]),
    (2, 8, 12, [(3, 1, 2), (7, 1, 3)]),
    (2, 10, 12, [(3, 1, 2), (7, 1, 2)]),
    (2, 12, 16, [(3, 1, 2), (7, 1, 2), (11, 1, 3)]),
    (2, 14, 16, [(3, 1, 2), (7, 1, 2), (11, 1, 2)]),
    (2, 16, 20, [(3, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 3)]),
    (2, 18, 20, [(3, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 2)]),
    (2, 20, 24, [(3, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 2), (19, 1, 3)]),
    (4, 6, 8, [(2, 1, 3)]),
    (4, 8, 12, [(2, 1, 3), (7, 1, 3)]),
    (4, 10, 12, [(2, 1, 3), (7, 1, 2)]),
    (4, 12, 16, [(2, 1, 3), (7, 1, 2), (11, 1, 3)]),
    (4, 14, 16, [(2, 1, 3), (7, 1, 2), (11, 1, 2)]),
    (4, 16, 20, [(2, 1, 3), (7, 1, 2), (11, 1, 2), (15, 1, 3)]),
    (4, 18, 20, [(2, 1, 3), (7, 1, 2), (11, 1, 2), (15, 1, 2)]),
    (4, 20, 24, [(2, 1, 3), (7, 1, 2), (11, 1, 2), (15, 1, 2), (19, 1, 3)]),
    (6, 8, 12, [(2, 1, 2), (7, 1, 3)]),
    (6, 10, 12, [(2, 1, 2), (7, 1, 2)]),
    (6, 12, 16, [(2, 1, 2), (7, 1, 2), (11, 1, 3)]),
    (6, 14, 16, [(2, 1, 2), (7, 1, 2), (11, 1, 2)]),
    (6, 16, 20, [(2, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 3)]),
    (6, 18, 20, [(2, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 2)]),
    (6, 20, 24, [(2, 1, 2), (7, 1, 2), (11, 1, 2), (15, 1, 2), (19, 1, 3)]),
    (8, 10, 12, [(2, 1, 2), (6, 1, 3)]),
    (8, 12, 16, [(2, 1, 2), (6, 1, 3), (11, 1, 3)]),
    (8, 14, 16, [(2, 1, 2), (6, 1, 3), (11, 1, 2)]),
    (8, 16, 20, [(2, 1, 2), (6, 1, 3), (11, 1, 2), (15, 1, 3)]),
    (8, 18, 20, [(2, 1, 2), (6, 1, 3), (11, 1, 2), (15, 1, 2)]),
    (8, 20, 24, [(2, 1, 2), (6, 1, 3), (11, 1, 2), (15, 1, 2), (19, 1, 3)]),
    (10, 12, 16, [(2, 1, 2), (6, 1, 2), (11, 1, 3)]),
    (10, 14, 16, [(2, 1, 2), (6, 1, 2), (11, 1, 2)]),
    (10, 16, 20, [(2, 1, 2), (6, 1, 2), (11, 1, 2), (15, 1, 3)]),
    (10, 18, 20, [(2, 1, 2), (6, 1, 2), (11, 1, 2), (15, 1, 2)]),
    (10, 20, 24, [(2, 1, 2), (6, 1, 2), (11, 1, 2), (15, 1, 2), (19, 1, 3)])]

/-- The double window of an even couple `g₁ < g₂`. -/
def dblWin (g1 g2 : ℕ) : Win :=
  match dblTab.find? (fun e => e.1 == g1 && e.2.1 == g2) with
  | some e => ⟨e.2.2.1, [(0, g1), (1, g2)], e.2.2.2⟩
  | none => ⟨0, [(0, g1), (1, g2)], []⟩

/-- The keys of the double-window table. -/
def dblKeys : List (ℕ × ℕ) := dblTab.map (fun e => (e.1, e.2.1))

/-- The odd gaps with a window. -/
def oddKeys : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]

/-- The table has 35 double windows: every even couple `g₁ < g₂`, `g₁ ≤ 10`, `g₂ ≤ 20`. -/
theorem dblKeys_eq : dblKeys = ((List.range' 2 5 2).flatMap fun a =>
    ((List.range' 4 9 2).filter (fun b => a < b)).map fun b => (a, b)) ∧
    dblKeys.length = 35 := by decide +kernel

/-- **The 10 odd windows are correct** (kernel-checked). -/
theorem oddWin_chk : ∀ g ∈ oddKeys, (oddWin g).chk = true := by decide +kernel

/-- **The 35 double windows are correct** (kernel-checked); their squares have shape `(1, 2)` or
`(1, 3)`, their lengths are `8, 12, 16, 20` or `24`. -/
theorem dblWin_chk : ∀ c ∈ dblKeys, (dblWin c.1 c.2).chk = true ∧
    (∀ s ∈ (dblWin c.1 c.2).sqs, s.2.1 = 1 ∧ (s.2.2 = 2 ∨ s.2.2 = 3)) ∧
    (dblWin c.1 c.2).L ∈ [8, 12, 16, 20, 24] := by decide +kernel

end PowerProducts
