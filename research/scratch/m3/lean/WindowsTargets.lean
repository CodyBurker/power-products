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
def oddWinKeys : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]

/-- The table has 35 double windows: every even couple `g₁ < g₂`, `g₁ ≤ 10`, `g₂ ≤ 20`. -/
theorem dblKeys_eq : dblKeys = ((List.range' 2 5 2).flatMap fun a =>
    ((List.range' 4 9 2).filter (fun b => a < b)).map fun b => (a, b)) ∧
    dblKeys.length = 35 := by decide +kernel

/-- **The 10 odd windows are correct** (kernel-checked). -/
theorem oddWin_chk : ∀ g ∈ oddWinKeys, (oddWin g).chk = true := by decide +kernel

/-- **The 35 double windows are correct** (kernel-checked); their squares have shape `(1, 2)` or
`(1, 3)`, their lengths are `8, 12, 16, 20` or `24`. -/
theorem dblWin_chk : ∀ c ∈ dblKeys, (dblWin c.1 c.2).chk = true ∧
    (∀ s ∈ (dblWin c.1 c.2).sqs, s.2.1 = 1 ∧ (s.2.2 = 2 ∨ s.2.2 = 3)) ∧
    (dblWin c.1 c.2).L ∈ [8, 12, 16, 20, 24] := by decide +kernel

/-! ## W: placing windows side by side -/

/-- Place the windows `Ws` from `w` upward: absolute partner pairs and squares. -/
def winPlace : ℕ → List Win → List (ℕ × ℕ) × List Quad
  | _, [] => ([], [])
  | w, W :: Ws => (W.parts.map (prAt w) ++ (winPlace (w + W.L) Ws).1,
      W.sqs.map (rsqAt w) ++ (winPlace (w + W.L) Ws).2)

/-- Total length of a list of windows. -/
def winsLen (Ws : List Win) : ℕ := (Ws.map Win.L).sum

/-- Translation: a window checked at offset 0 is correct at every offset `w`. -/
theorem win_at_perm (W : Win) (w : ℕ) (h : W.cells.Perm (List.range W.L)) :
    ((W.sqs.map (rsqAt w)).flatMap sqList ++ (W.parts.map (prAt w)).flatMap pcells).Perm
      (List.range' w W.L) := by
  have e1 : (W.sqs.map (rsqAt w)).flatMap sqList = (W.sqs.flatMap rsqCells).map (w + ·) := by
    simp only [List.flatMap_map, List.map_flatMap, sqList_rsqAt]
  have e2 : (W.parts.map (prAt w)).flatMap pcells = (W.parts.flatMap pcells).map (w + ·) := by
    simp only [List.flatMap_map, List.map_flatMap, pcells_prAt]
  rw [e1, e2, ← List.map_append, List.range'_eq_map_range]
  exact h.map _

theorem perm_swap_mid {α : Type*} (A1 A2 B1 B2 : List α) :
    ((A1 ++ A2) ++ (B1 ++ B2)).Perm ((A1 ++ B1) ++ (A2 ++ B2)) := by
  rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add]; abel

theorem winPlace_perm : ∀ (Ws : List Win) (w : ℕ), (∀ W ∈ Ws, W.cells.Perm (List.range W.L)) →
    ((winPlace w Ws).2.flatMap sqList ++ (winPlace w Ws).1.flatMap pcells).Perm
      (List.range' w (winsLen Ws))
  | [], w, _ => by simp [winPlace, winsLen]
  | W :: Ws, w, h => by
    have h1 := win_at_perm W w (h W (by simp))
    have h2 := winPlace_perm Ws (w + W.L) (fun V hV => h V (by simp [hV]))
    have e : List.range' w (winsLen (W :: Ws)) =
        List.range' w W.L ++ List.range' (w + W.L) (winsLen Ws) := by
      have := (List.range'_append (s := w) (m := W.L) (n := winsLen Ws) (step := 1))
      simp only [one_mul] at this
      rw [this]; simp [winsLen]
    rw [e]
    simp only [winPlace, List.flatMap_append]
    exact (perm_swap_mid _ _ _ _).trans (h1.append h2)

theorem mem_winPlace_sq : ∀ (Ws : List Win) (w : ℕ) (q : Quad), q ∈ (winPlace w Ws).2 →
    ∃ W ∈ Ws, ∃ s ∈ W.sqs, ∃ w', q = rsqAt w' s
  | [], w, q, hq => by simp [winPlace] at hq
  | W :: Ws, w, q, hq => by
    simp only [winPlace, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨s, hs, rfl⟩ | hq
    · exact ⟨W, by simp, s, hs, w, rfl⟩
    · obtain ⟨V, hV, s, hs, w', rfl⟩ := mem_winPlace_sq Ws (w + W.L) q hq
      exact ⟨V, by simp [hV], s, hs, w', rfl⟩

theorem winPlace_parts_snd : ∀ (Ws : List Win) (w : ℕ),
    (winPlace w Ws).1.map Prod.snd = Ws.flatMap (fun W => W.parts.map Prod.snd)
  | [], w => by simp [winPlace]
  | W :: Ws, w => by
    simp only [winPlace, List.map_append, List.map_map, List.flatMap_cons, winPlace_parts_snd Ws]
    rfl

theorem mem_blocks : ∀ (s m : ℕ) (q : Quad), q ∈ blocks s m → ∃ y, q = (y, y + 1, y + 2, y + 3)
  | _, 0, q, hq => by simp [blocks] at hq
  | s, m + 1, q, hq => by
    simp only [blocks, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨s, rfl⟩
    · exact mem_blocks (s + 4) m q hq

/-! ## W: the patch for a set of leftover gaps -/

/-- Neighbour evCouples `(l₀, l₁), (l₂, l₃), …`. -/
def evCouples : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: evCouples l
  | _ => []

theorem evCouples_flat : ∀ l : List ℕ, l.length % 2 = 0 →
    (evCouples l).flatMap (fun c => [c.1, c.2]) = l
  | [], _ => rfl
  | [a], h => by simp at h
  | a :: b :: l, h => by
    simp only [evCouples, List.flatMap_cons, evCouples_flat l (by simp at h; omega)]; rfl

/-- The odd gaps. -/
def oddsOf (gs : List ℕ) : List ℕ := gs.filter (fun g => g % 2 == 1)

/-- The even gaps. -/
def evensOf (gs : List ℕ) : List ℕ := gs.filter (fun g => !(g % 2 == 1))

/-- The windows of a gap list: an odd window for each odd gap, a double window for each couple
of consecutive even gaps (in the given order; for sorted gaps this is the coupling of Lemma 7). -/
def patchWins (gs : List ℕ) : List Win :=
  (oddsOf gs).map oddWin ++ (evCouples (evensOf gs)).map (fun c => dblWin c.1 c.2)

/-- The length used by the windows of a gap list. -/
def patchLen (gs : List ℕ) : ℕ := winsLen (patchWins gs)

/-- The size of the patch region. -/
def PATCH : ℕ := 108

/-- The finite check for one gap list: if both parities are even, the windows exist in the table
and fit into `PATCH` integers with a rest `≡ 0 (mod 4)`. -/
def cfgOk (gs : List ℕ) : Bool :=
  !((oddsOf gs).length % 2 == 0 && (evensOf gs).length % 2 == 0) ||
    (decide (patchLen gs ≤ PATCH) && patchLen gs % 4 == 0 &&
      (oddsOf gs).all (fun g => decide (g ∈ oddWinKeys)) &&
      (evCouples (evensOf gs)).all (fun c => decide (c ∈ dblKeys)))

/-- The possible gaps above 10: none, or one value in `11..20`. -/
def hiOpts : List (List ℕ) := [] :: (List.range' 11 10).map (fun b => [b])

/-- **Worst case, kernel-checked:** every sorted leftover gap list `lo ++ hi` (`lo ⊆ 1..10`, at most
one gap in `11..20`) with even numbers of odd and even gaps fits into 108 integers. -/
theorem cfg_all : ((List.range' 1 10).sublists.all fun lo => hiOpts.all fun hi => cfgOk (lo ++ hi))
    = true := by decide +kernel

/-- The worst case 108 is attained: odd gaps `1, 3, 5, 7, 9, 19`, even gaps `2, 4, 6, 8`. -/
theorem patchLen_worst : patchLen [1, 2, 3, 4, 5, 6, 7, 8, 9, 19] = 108 := by decide +kernel

theorem dblWin_parts (a b : ℕ) : (dblWin a b).parts = [(0, a), (1, b)] := by
  unfold dblWin; split <;> rfl

theorem perm_swap_end {α : Type*} (A B C : List α) : ((A ++ B) ++ C).Perm ((A ++ C) ++ B) := by
  rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add]; abel

/-- **The patch for one gap list**, at any offset `w`: windows from `w` upward, then blocks, filling
exactly `[w, w + 108)`; the partner pairs carry exactly the gaps `gs`; every square is
`(x, x+1, x+d, x+d+1)` with `d ∈ {2, 3}` or `d` an odd gap of `gs`. -/
theorem patch_core (gs : List ℕ) (hcfg : cfgOk gs = true)
    (ho : (oddsOf gs).length % 2 = 0) (he : (evensOf gs).length % 2 = 0) (w : ℕ) :
    ∃ (PP : List (ℕ × ℕ)) (SQW : List Quad),
      (SQW.flatMap sqList ++ PP.flatMap pcells).Perm (List.range' w PATCH) ∧
      (PP.map Prod.snd).Perm gs ∧
      (∀ q ∈ SQW, ∃ x d, q = (x, x + 1, x + d, x + d + 1) ∧ 2 ≤ d ∧
        (d = 2 ∨ d = 3 ∨ (d % 2 = 1 ∧ d ∈ gs))) := by
  have hc : patchLen gs ≤ PATCH ∧ patchLen gs % 4 = 0 ∧ (∀ g ∈ oddsOf gs, g ∈ oddWinKeys) ∧
      ∀ c ∈ evCouples (evensOf gs), c ∈ dblKeys := by
    simpa [cfgOk, ho, he, and_assoc] using hcfg
  obtain ⟨hL, h4, hok, hdk⟩ := hc
  have hP : PATCH = 108 := rfl
  have hW : ∀ W ∈ patchWins gs, W.cells.Perm (List.range W.L) := by
    intro W hW
    simp only [patchWins, List.mem_append, List.mem_map] at hW
    rcases hW with ⟨g, hg, rfl⟩ | ⟨c, hc, rfl⟩
    · exact Win.perm_of_chk (oddWin_chk g (hok g hg))
    · exact Win.perm_of_chk (dblWin_chk c (hdk c hc)).1
  refine ⟨(winPlace w (patchWins gs)).1,
    (winPlace w (patchWins gs)).2 ++ blocks (w + patchLen gs) ((PATCH - patchLen gs) / 4), ?_, ?_, ?_⟩
  · have hp := winPlace_perm (patchWins gs) w hW
    have hb := blocks_flat (w + patchLen gs) ((PATCH - patchLen gs) / 4)
    have e4 : 4 * ((PATCH - patchLen gs) / 4) = PATCH - patchLen gs := by
      omega
    rw [e4] at hb
    have e : List.range' w PATCH = List.range' w (patchLen gs) ++
        List.range' (w + patchLen gs) (PATCH - patchLen gs) := by
      have := List.range'_append (s := w) (m := patchLen gs) (n := PATCH - patchLen gs) (step := 1)
      simp only [one_mul] at this
      rw [this]; congr 1; omega
    rw [e, List.flatMap_append, hb]
    exact (perm_swap_end _ _ _).trans (hp.append_right _)
  · rw [winPlace_parts_snd]
    have e1 : (patchWins gs).flatMap (fun W => W.parts.map Prod.snd) =
        (oddsOf gs).flatMap (fun g => [g]) ++ (evCouples (evensOf gs)).flatMap (fun c => [c.1, c.2]) := by
      simp [patchWins, List.flatMap_map, oddWin, dblWin_parts]
    rw [e1, evCouples_flat _ he, List.flatMap_singleton']
    exact List.filter_append_perm _ _
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨W, hW, s, hs, w', rfl⟩ := mem_winPlace_sq _ _ q hq
      simp only [patchWins, List.mem_append, List.mem_map] at hW
      rcases hW with ⟨g, hg, rfl⟩ | ⟨c, hc, rfl⟩
      · simp only [oddWin, List.mem_map, List.mem_range] at hs
        obtain ⟨i, hi, rfl⟩ := hs
        have hg' := List.mem_filter.1 hg
        refine ⟨w' + (2 * i + 1), g, ?_, by omega, Or.inr (Or.inr ⟨?_, hg'.1⟩)⟩
        · simp only [rsqAt, Prod.mk.injEq, true_and]; omega
        · simpa using hg'.2
      · obtain ⟨h1, h2⟩ := (dblWin_chk c (hdk c hc)).2.1 s hs
        refine ⟨w' + s.1, s.2.2, ?_, by omega, by omega⟩
        simp only [rsqAt, Prod.mk.injEq, h1, true_and]; omega
    · obtain ⟨y, rfl⟩ := mem_blocks _ _ q hq
      exact ⟨y, 2, by simp, le_rfl, Or.inl rfl⟩

/-! ## W: the patch lemma for leftover pairs (Lemma 7) -/

/-- The position of the partner pair of gap `g` in a list of absolute partner pairs. -/
def lkPos (PP : List (ℕ × ℕ)) (g : ℕ) : ℕ := ((PP.find? (fun p => p.2 == g)).map Prod.fst).getD 0

theorem lkPos_of_mem : ∀ (PP : List (ℕ × ℕ)), (PP.map Prod.snd).Nodup →
    ∀ p ∈ PP, lkPos PP p.2 = p.1
  | [], _, p, hp => by simp at hp
  | q :: PP, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [lkPos]
    · have hne : q.2 ≠ p.2 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hp)
      have ih := lkPos_of_mem PP hnd.2 p hp
      unfold lkPos at ih ⊢
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih

theorem match_perm (K : List ℕ) (PP : List (ℕ × ℕ)) (hnd : (PP.map Prod.snd).Nodup)
    (hK : (PP.map Prod.snd).Perm K) : (K.map (fun g => (lkPos PP g, g))).Perm PP := by
  have e : (PP.map Prod.snd).map (fun g => (lkPos PP g, g)) = PP := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id PP]
    exact List.map_congr_left (fun p hp => by simp [lkPos_of_mem PP hnd p hp])
  have h := hK.symm.map (fun g => (lkPos PP g, g))
  rwa [e] at h

theorem countP_odd_bool (l : List ℕ) :
    l.countP (fun g => g % 2 == 1) = l.countP (fun g => decide (g % 2 = 1)) :=
  List.countP_congr (fun g _ => by simp)

theorem countP_even_bool (l : List ℕ) :
    l.countP (fun g => !(g % 2 == 1)) = l.countP (fun g => decide (g % 2 = 0)) :=
  List.countP_congr (fun g _ => by simp)

/-- **Lemma 7 (patch), node W.** Leftover pairs `(a, g)` (cells `a, a + g`) with pairwise distinct
gaps `g ∈ 1..20`, at most one gap `> 10`, an even number of odd gaps and an even number of even
gaps, and any offset `w`: there are partner positions `pos g ∈ [w, w + 108)` and squares `SQW`
such that the patch squares `(a, a+g, pos g, pos g + g)` (one per leftover) and `SQW` cover exactly
the leftover cells and `[w, w + 108)`. Every `SQW` square is `(x, x+1, x+d, x+d+1)` inside
`[w, w + 108)` with `d ∈ {2, 3}` or `d ≥ 3` an odd leftover gap. -/
theorem patch_lemma (LP : List (ℕ × ℕ)) (w : ℕ)
    (hnd : (LP.map Prod.snd).Nodup)
    (hg : ∀ p ∈ LP, 0 < p.2 ∧ p.2 ≤ 20)
    (hbig : LP.countP (fun p => 10 < p.2) ≤ 1)
    (hodd : LP.countP (fun p => p.2 % 2 = 1) % 2 = 0)
    (hev : LP.countP (fun p => p.2 % 2 = 0) % 2 = 0) :
    ∃ (pos : ℕ → ℕ) (SQW : List Quad),
      ((LP.map (fun p => ((p.1, p.1 + p.2, pos p.2, pos p.2 + p.2) : Quad))).flatMap sqList ++
          SQW.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' w PATCH) ∧
      (∀ p ∈ LP, w ≤ pos p.2 ∧ pos p.2 + p.2 < w + PATCH) ∧
      (∀ q ∈ SQW, ∃ x d, q = (x, x + 1, x + d, x + d + 1) ∧ w ≤ x ∧ x + d + 1 < w + PATCH ∧
        2 ≤ d ∧ (d = 2 ∨ d = 3 ∨ (d % 2 = 1 ∧ d ∈ LP.map Prod.snd))) := by
  set gs := LP.map Prod.snd with hgs
  have hgs1 : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ 20 := by
    intro g hg'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg'
    exact ⟨(hg p hp).1, (hg p hp).2⟩
  -- the canonical (sorted) gap list
  set P : ℕ → Bool := fun g => decide (g ∈ gs) with hP
  set lo := (List.range' 1 10).filter P
  set hi := (List.range' 11 10).filter P
  have hcan : lo ++ hi = (List.range' 1 20).filter P := by
    rw [← List.filter_append]
    congr 1
  have hperm : (lo ++ hi).Perm gs := by
    rw [hcan]
    refine (List.perm_ext_iff_of_nodup ((List.nodup_range' ..).filter _) hnd).2 fun a => ?_
    simp only [List.mem_filter, List.mem_range'_1, hP, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h; have := hgs1 a h; exact ⟨⟨by omega, by omega⟩, h⟩
  have hlo : lo ∈ (List.range' 1 10).sublists := List.mem_sublists.2 List.filter_sublist
  have hhi : hi ∈ hiOpts := by
    have hlen : hi.length ≤ 1 := by
      have hsub : hi.Subperm (gs.filter (fun g => 10 < g)) := by
        refine ((List.nodup_range' ..).filter _).subperm fun a ha => ?_
        simp only [List.mem_filter, List.mem_range'_1, hP, decide_eq_true_eq] at ha
        exact List.mem_filter.2 ⟨ha.2, by simp; omega⟩
      have hb : (gs.filter (fun g => 10 < g)).length ≤ 1 := by
        rw [← List.countP_eq_length_filter, hgs, List.countP_map]; exact hbig
      exact hsub.length_le.trans hb
    have hsl : hi.Sublist (List.range' 11 10) := List.filter_sublist
    match hi, hlen, hsl with
    | [], _, _ => simp [hiOpts]
    | [b], _, h =>
      have hb := h.subset (List.mem_singleton_self b)
      simp only [List.mem_range'_1] at hb
      simp [hiOpts]; omega
  have hcfg : cfgOk (lo ++ hi) = true := by
    have := cfg_all
    simp only [List.all_eq_true] at this
    exact this lo hlo hi hhi
  have ho : (oddsOf (lo ++ hi)).length % 2 = 0 := by
    rw [oddsOf, ← List.countP_eq_length_filter, countP_odd_bool, hperm.countP_eq, hgs,
      List.countP_map]
    exact hodd
  have he : (evensOf (lo ++ hi)).length % 2 = 0 := by
    rw [evensOf, ← List.countP_eq_length_filter, countP_even_bool, hperm.countP_eq, hgs,
      List.countP_map]
    exact hev
  obtain ⟨PP, SQW, hcov, hgap, hshape⟩ := patch_core (lo ++ hi) hcfg ho he w
  have hgap' : (PP.map Prod.snd).Perm gs := hgap.trans hperm
  have hm := match_perm gs PP (hgap'.nodup_iff.2 hnd) hgap'
  have hcells : (LP.map (fun p => ((p.1, p.1 + p.2, lkPos PP p.2, lkPos PP p.2 + p.2) : Quad))).flatMap
      sqList = LP.flatMap (fun p => pcells p ++ pcells (lkPos PP p.2, p.2)) := by
    simp only [List.flatMap_map]; rfl
  have hPP : (LP.flatMap fun p => pcells (lkPos PP p.2, p.2)).Perm (PP.flatMap pcells) := by
    have : (LP.flatMap fun p => pcells (lkPos PP p.2, p.2)) =
        (gs.map (fun g => (lkPos PP g, g))).flatMap pcells := by
      simp only [hgs, List.map_map, List.flatMap_map]; rfl
    rw [this]
    exact hm.flatMap_right _
  have hin : ∀ x ∈ PP.flatMap pcells ++ SQW.flatMap sqList, x ∈ List.range' w PATCH := fun x hx =>
    (List.perm_append_comm.trans hcov).subset hx
  refine ⟨lkPos PP, SQW, ?_, ?_, ?_⟩
  · rw [hcells]
    refine ((flatMap_append_perm _ _ _).symm.append_right _).trans ?_
    rw [List.append_assoc]
    exact ((hPP.append_right _).trans List.perm_append_comm).trans hcov |>.append_left _
  · intro p hp
    have hmem : (lkPos PP p.2, p.2) ∈ PP :=
      hm.subset (List.mem_map.2 ⟨p.2, List.mem_map_of_mem hp, rfl⟩)
    have h1 := hin (lkPos PP p.2) (List.mem_append_left _
      (List.mem_flatMap.2 ⟨_, hmem, by simp [pcells]⟩))
    have h2 := hin (lkPos PP p.2 + p.2) (List.mem_append_left _
      (List.mem_flatMap.2 ⟨_, hmem, by simp [pcells]⟩))
    simp only [List.mem_range'_1] at h1 h2
    omega
  · intro q hq
    obtain ⟨x, d, rfl, hd2, hd⟩ := hshape q hq
    have h1 := hin x (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hq, by simp [sqList]⟩))
    have h2 := hin (x + d + 1) (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, hq, by simp [sqList]⟩))
    simp only [List.mem_range'_1] at h1 h2
    refine ⟨x, d, rfl, by omega, by omega, hd2, ?_⟩
    rcases hd with hd | hd | ⟨hd1, hd2⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr ⟨hd1, hperm.subset hd2⟩)

/-! ## T: the target table (Lemma 12) -/

/-- A gadget type is AB (absorber type) if it is `typAB1`, `typAB2` or `typAB3`. -/
def isAB (ty : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : Bool :=
  decide (ty = typAB1) || decide (ty = typAB2) || decide (ty = typAB3)

/-- The non-AB types of the fixed tiles, without repetition. -/
def nonABTypes : List ((Fin 4 → ℤ) × (Fin 4 → ℤ)) :=
  ((fixedTiles.map Tile.typ).filter (fun ty => !isAB ty)).dedup

/-- The defect of a single of type `ty` with a block in orientation `sw` (`dX` with `ish = (1, 2)`). -/
def sDef (ty : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) : Fin 4 → ℤ :=
  (if sw then (1 : ℤ) else 2) • ty.1 + (if sw then (2 : ℤ) else 1) • ty.2

/-- The largest `|coordinate b|` of the defect of a single of type `ty`, over both orientations. -/
def mB (ty : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (b : Fin 4) : ℤ :=
  max |basisCoord (sDef ty false) b| |basisCoord (sDef ty true) b|

/-- The target table `T = (e1, e2, d5, d7) = (310, 221, 105, 93)`. -/
def tgtT : Fin 4 → ℤ := ![310, 221, 105, 93]

/-- **Facts on the fixed tiles** (kernel-checked): 49 tiles, exactly 3 of AB type (one of each
AB type), 45 non-AB types, the star type among them; every T0 tile has type AB1. -/
theorem tile_type_facts : fixedTiles.length = 49 ∧
    (fixedTiles.filter (fun τ => isAB τ.typ)).length = 3 ∧
    (fixedTiles.filter (fun τ => decide (τ.typ = typAB1))).length = 1 ∧
    (fixedTiles.filter (fun τ => decide (τ.typ = typAB2))).length = 1 ∧
    (fixedTiles.filter (fun τ => decide (τ.typ = typAB3))).length = 1 ∧
    nonABTypes.length = 45 ∧ typStar ∈ nonABTypes := by decide +kernel

/-- **The target table** (kernel-checked): for each direction `b`, the sum over the 45 non-AB types
of the largest `|coord_b|` of a single's defect, plus twice the star's, is `T_b`. -/
theorem tgt_table : ∀ b : Fin 4,
    (nonABTypes.map (fun ty => mB ty b)).sum + 2 * mB typStar b = tgtT b := by decide +kernel

theorem basisCoord_add (v w : Fin 4 → ℤ) (b : Fin 4) :
    basisCoord (v + w) b = basisCoord v b + basisCoord w b := by
  fin_cases b <;> simp [basisCoord] <;> ring

theorem basisCoord_neg (v : Fin 4 → ℤ) (b : Fin 4) : basisCoord (-v) b = -basisCoord v b := by
  fin_cases b <;> simp [basisCoord] <;> ring

theorem basisCoord_sum (l : List (Fin 4 → ℤ)) (b : Fin 4) :
    basisCoord l.sum b = (l.map (fun v => basisCoord v b)).sum := by
  induction l with
  | nil => fin_cases b <;> simp [basisCoord]
  | cons v l ih => simp [basisCoord_add, ih]

theorem abs_list_sum_le (l : List ℤ) : |l.sum| ≤ (l.map (fun x => |x|)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.sum_cons, List.map_cons]; exact (abs_add_le _ _).trans (by linarith)

theorem dX_blk (p : GS) (sw : Bool) (h : IsBlk p.2) : dX p sw = sDef p.1.1.typ sw := by
  simp only [dX, sDef, blk_ish h]

theorem abs_sDef_le (ty : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) (b : Fin 4) :
    |basisCoord (sDef ty sw) b| ≤ mB ty b := by
  cases sw
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem mB_nonneg (ty : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (b : Fin 4) : 0 ≤ mB ty b :=
  (abs_nonneg _).trans (abs_sDef_le ty false b)

/-- A tile of the layout (fixed or T0) whose type is not AB has a type in `nonABTypes`. -/
theorem mem_nonABTypes {τ : Tile} (h : τ ∈ fixedTiles ∨ ∃ b, τ = t0Tile b) (hAB : isAB τ.typ = false) :
    τ.typ ∈ nonABTypes := by
  rcases h with h | ⟨b, rfl⟩
  · exact List.mem_dedup.2 (List.mem_filter.2 ⟨List.mem_map_of_mem h, by simp [hAB]⟩)
  · rw [t0Tile_typ] at hAB; simp [isAB] at hAB

/-- **Lemma 12 (targets), type level.** Singles of pairwise distinct non-AB types (`Y`, any
orientations) plus two star singles: `|basisCoord (−R) b| ≤ T_b`, `T = (310, 221, 105, 93)`. -/
theorem target_bound_ty (Y : List (((Fin 4 → ℤ) × (Fin 4 → ℤ)) × Bool)) (s1 s2 : Bool)
    (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes) (hnd : (Y.map Prod.fst).Nodup) (b : Fin 4) :
    |basisCoord (-((Y.map (fun y => sDef y.1 y.2)).sum + sDef typStar s1 + sDef typStar s2)) b|
      ≤ tgtT b := by
  rw [basisCoord_neg, abs_neg, basisCoord_add, basisCoord_add, basisCoord_sum]
  have h1 := abs_list_sum_le ((Y.map (fun y => sDef y.1 y.2)).map (fun v => basisCoord v b))
  have h2 : (((Y.map (fun y => sDef y.1 y.2)).map (fun v => basisCoord v b)).map
      (fun x => |x|)).sum ≤ ((Y.map Prod.fst).map (fun ty => mB ty b)).sum := by
    simp only [List.map_map]
    exact List.sum_le_sum (fun y _ => abs_sDef_le y.1 y.2 b)
  have h3 : ((Y.map Prod.fst).map (fun ty => mB ty b)).sum ≤
      (nonABTypes.map (fun ty => mB ty b)).sum := by
    obtain ⟨l, hl1, hl2⟩ := (hnd.subperm (fun ty hty => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hty; exact hl y hy) :
      (Y.map Prod.fst).Subperm nonABTypes)
    rw [← (hl1.map (fun ty => mB ty b)).sum_eq]
    exact (hl2.map _).sum_le_sum (fun x hx => by
      obtain ⟨ty, -, rfl⟩ := List.mem_map.1 hx; exact mB_nonneg ty b)
  have h4 := abs_sDef_le typStar s1 b
  have h5 := abs_sDef_le typStar s2 b
  have h6 := abs_add_le (((Y.map (fun y => sDef y.1 y.2)).map (fun v => basisCoord v b)).sum +
    basisCoord (sDef typStar s1) b) (basisCoord (sDef typStar s2) b)
  have h7 := abs_add_le (((Y.map (fun y => sDef y.1 y.2)).map (fun v => basisCoord v b)).sum)
    (basisCoord (sDef typStar s1) b)
  have ht := tgt_table b
  linarith

/-- **Lemma 12 (targets), node T, gadget level.** Singles `s₁, s₂` of the star type and `Yl` with
pairwise distinct non-AB types, each with a block (`IsBlk`) in an arbitrary orientation: the defect
`R = Σ dX` (as in `plus_gadgets` / `absorb_all`) has targets `|basisCoord (−R) b| ≤ T_b`. -/
theorem target_bound (s1 s2 : GS × Bool) (Yl : List (GS × Bool))
    (hblk : ∀ y ∈ s1 :: s2 :: Yl, IsBlk y.1.2)
    (hs1 : s1.1.1.1.typ = typStar) (hs2 : s2.1.1.1.typ = typStar)
    (hl : ∀ y ∈ Yl, y.1.1.1.typ ∈ nonABTypes)
    (hnd : (Yl.map (fun y => y.1.1.1.typ)).Nodup) (b : Fin 4) :
    |basisCoord (-((s1 :: s2 :: Yl).map (fun y => dX y.1 y.2)).sum) b| ≤ tgtT b := by
  have h := target_bound_ty (Yl.map (fun y => (y.1.1.1.typ, y.2))) s1.2 s2.2
    (fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact hl z hz)
    (by simpa [List.map_map, Function.comp_def] using hnd) b
  have e : ((s1 :: s2 :: Yl).map (fun y => dX y.1 y.2)).sum =
      ((Yl.map (fun y => (y.1.1.1.typ, y.2))).map (fun y => sDef y.1 y.2)).sum +
        sDef typStar s1.2 + sDef typStar s2.2 := by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      dX_blk _ _ (hblk s1 (by simp)), dX_blk _ _ (hblk s2 (by simp)), hs1, hs2, List.map_map]
    have : (Yl.map (fun y => dX y.1 y.2)) =
        Yl.map ((fun y => sDef y.1 y.2) ∘ fun y => (y.1.1.1.typ, y.2)) :=
      List.map_congr_left (fun y hy => dX_blk _ _ (hblk y (by simp [hy])))
    rw [this]; abel
  rw [e]; exact h

/-! ## The interface statements of `Interfaces.lean` (verbatim copies, namespace `WTI`)

`research/scratch/m3/lean/Interfaces.lean` is a scratch file and cannot be imported; its
definitions used by `WindowSpec` and `TargetSpec` are copied here verbatim (namespace `M3I`
replaced by `WTI`), and both specs are proved: `windowSpec`, `targetSpec`. -/

namespace WTI

def sqP (q : Quad) : ℕ := q.2.1 - q.1

def SqN (q : Quad) : Prop := IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1

def nonBlk (q : Quad) : Bool := !decide (IsBlk q)

def WindowSpec : Prop :=
  ∀ (LP : List (ℕ × ℕ)) (P0 : ℕ),
    (LP.map Prod.snd).Nodup → (∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20 ∧ p.1 + p.2 < P0) →
    (LP.filter (fun p => 10 < p.2)).length ≤ 1 →
    (LP.filter (fun p => p.2 % 2 = 1)).length % 2 = 0 →
    (LP.filter (fun p => p.2 % 2 = 0)).length % 2 = 0 →
    ∃ SQ : List Quad, (SQ.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' P0 108) ∧
      (∀ q ∈ SQ, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20) ∧
      (SQ.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      ((SQ.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5

def defX (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) : Fin 4 → ℤ :=
  if sw then T.1 + (2 : ℤ) • T.2 else (2 : ℤ) • T.1 + T.2

def TargetSpec : Prop :=
  (tyAll.filter (fun T => T ≠ typAB1 ∧ T ≠ typAB2 ∧ T ≠ typAB3)).card ≤ 45 ∧
  ∀ (Y : List (((Fin 4 → ℤ) × (Fin 4 → ℤ)) × Bool)) (s1 s2 : Bool),
    (Y.map Prod.fst).Nodup →
    (∀ y ∈ Y, y.1 ∈ tyAll ∧ y.1 ≠ typAB1 ∧ y.1 ≠ typAB2 ∧ y.1 ≠ typAB3) →
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 0|
        ≤ 310 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 1|
        ≤ 221 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 2|
        ≤ 105 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 3|
        ≤ 93

end WTI

/-- **`WindowSpec` of `Interfaces.lean` holds** (from `patch_lemma`). -/
theorem windowSpec : WTI.WindowSpec := by
  intro LP P0 hnd hg hbig hodd hev
  have hg' : ∀ p ∈ LP, 0 < p.2 ∧ p.2 ≤ 20 := fun p hp => ⟨(hg p hp).1, (hg p hp).2.1⟩
  rw [← List.countP_eq_length_filter] at hbig hodd hev
  obtain ⟨pos, SQW, hcov, hpos, hsh⟩ := patch_lemma LP P0 hnd hg' hbig hodd hev
  set SQP := LP.map (fun p => ((p.1, p.1 + p.2, pos p.2, pos p.2 + p.2) : Quad)) with hSQP
  have hP : PATCH = 108 := rfl
  refine ⟨SQP ++ SQW, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append]; exact hcov
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      have := hg p hp; have := hpos p hp
      simp only [WTI.SqN, WTI.sqP, IsSq]; omega
    · obtain ⟨x, d, rfl, -, -, hd2, -⟩ := hsh q hq
      simp only [WTI.SqN, WTI.sqP, IsSq]; omega
  · rw [← List.countP_eq_length_filter, List.countP_append]
    have h0 : SQW.countP (fun q => 10 < WTI.sqP q) = 0 := List.countP_eq_zero.2 (fun q hq => by
      obtain ⟨x, d, rfl, -⟩ := hsh q hq; simp [WTI.sqP])
    have h1 : SQP.countP (fun q => 10 < WTI.sqP q) = LP.countP (fun p => 10 < p.2) := by
      rw [hSQP, List.countP_map]
      exact List.countP_congr (fun p _ => by simp [WTI.sqP])
    omega
  · set S : Finset (ℤ × ℤ) := (({3, 5, 7, 9} : Finset ℕ) ∪
      ((LP.map Prod.snd).filter (fun g => 10 < g)).toFinset).image (fun d : ℕ => ((1 : ℤ), (d : ℤ)))
    have hsub : ((SQP ++ SQW).filter WTI.nonBlk |>.map ish).toFinset ⊆ (SQP.map ish).toFinset ∪ S := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_append] at hz
      obtain ⟨q, ⟨hq | hq, hnb⟩, rfl⟩ := hz
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hq))
      · refine Finset.mem_union_right _ ?_
        obtain ⟨x, d, rfl, -, -, hd2, hd⟩ := hsh q hq
        have hd3 : d ≠ 2 := by
          rintro rfl
          simp [WTI.nonBlk, IsBlk, IsSq] at hnb; omega
        have hish : ish (x, x + 1, x + d, x + d + 1) = ((1 : ℤ), (d : ℤ)) := by
          simp only [ish, Prod.mk.injEq]; push_cast; constructor <;> ring
        rw [hish]
        refine Finset.mem_image.2 ⟨d, ?_, rfl⟩
        rcases hd with hd | hd | ⟨hd1, hd2'⟩
        · exact absurd hd hd3
        · simp [hd]
        · rcases Nat.lt_or_ge 10 d with h10 | h10
          · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_filter.2 ⟨hd2', by simpa using h10⟩))
          · refine Finset.mem_union_left _ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hS : S.card ≤ 5 := by
      refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
      have h4 : ({3, 5, 7, 9} : Finset ℕ).card = 4 := rfl
      have hf := List.toFinset_card_le ((LP.map Prod.snd).filter (fun g => 10 < g))
      rw [← List.countP_eq_length_filter, List.countP_map] at hf
      have : (LP.countP ((fun g => decide (10 < g)) ∘ Prod.snd)) = LP.countP (fun p => 10 < p.2) := rfl
      omega
    have hP' : (SQP.map ish).toFinset.card ≤ LP.length := by
      have := List.toFinset_card_le (SQP.map ish); simpa [hSQP] using this
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem defX_eq_sDef (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) : WTI.defX T sw = sDef T sw := by
  cases sw <;> simp [WTI.defX, sDef]

/-- **`TargetSpec` of `Interfaces.lean` holds** (from `target_bound_ty`, `tile_type_facts`). -/
theorem targetSpec : WTI.TargetSpec := by
  have hmem : ∀ T ∈ tyAll, T ≠ typAB1 → T ≠ typAB2 → T ≠ typAB3 → T ∈ nonABTypes := by
    intro T hT h1 h2 h3
    rcases Finset.mem_insert.1 hT with rfl | hT
    · exact absurd rfl h1
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hT)
      exact mem_nonABTypes (Or.inl hτ) (by simp [isAB, h1, h2, h3])
  refine ⟨?_, ?_⟩
  · calc (tyAll.filter (fun T => T ≠ typAB1 ∧ T ≠ typAB2 ∧ T ≠ typAB3)).card
        ≤ nonABTypes.toFinset.card := Finset.card_le_card (fun T hT => by
          obtain ⟨hT, h1, h2, h3⟩ := Finset.mem_filter.1 hT
          exact List.mem_toFinset.2 (hmem T hT h1 h2 h3))
      _ ≤ nonABTypes.length := List.toFinset_card_le _
      _ = 45 := tile_type_facts.2.2.2.2.2.1
  · intro Y s1 s2 hnd hY
    have e : (Y.map (fun y => WTI.defX y.1 y.2)).sum + WTI.defX typStar s1 + WTI.defX typStar s2 =
        (Y.map (fun y => sDef y.1 y.2)).sum + sDef typStar s1 + sDef typStar s2 := by
      simp only [defX_eq_sDef]
    have key := fun b => target_bound_ty Y s1 s2
      (fun y hy => hmem y.1 (hY y hy).1 (hY y hy).2.1 (hY y hy).2.2.1 (hY y hy).2.2.2) hnd b
    rw [e]
    exact ⟨key 0, key 1, key 2, key 3⟩

#print axioms patch_lemma
#print axioms target_bound
#print axioms cfg_all
#print axioms tgt_table
#print axioms windowSpec
#print axioms targetSpec
#print axioms target_bound_ty

end PowerProducts
