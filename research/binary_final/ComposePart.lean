
/-! # Part 7: proof of `Composition` (layout ⇒ column groups ⇒ `BinaryFinal.binary_solution`) -/

namespace PowerProducts.BinaryObligations

open PowerProducts PowerProducts.Absorber1D

/-! ## The two copies of the base predicate agree -/

theorem oddPart_eq : ∀ x, BinaryFinal.oddPart x = oddPart x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [BinaryFinal.oddPart, oddPart]
    split_ifs with h
    · exact ih _ (by omega)
    · rfl

theorem isBase_eq (n j : ℕ) : BinaryFinal.isBase n j = isBase n j := by
  funext x; simp [BinaryFinal.isBase, isBase, oddPart_eq]

/-! ## Placing groups on consecutive positions -/

def placeAt : ℕ → SignedGroup → List (ℕ × ℕ × Bool)
  | _, [] => []
  | s, (e, b) :: g => (s, e, b) :: placeAt (s + 1) g

def placeCol (k : ℕ) : ℕ → List SignedGroup → List Col
  | _, [] => []
  | s, g :: gs => (k, placeAt s g) :: placeCol k (s + g.length) gs

def junkCols : ℕ → List ℕ → List Col
  | _, [] => []
  | s, e :: l => (1, [(s, e, true)]) :: junkCols (s + 1) l

theorem eSum_true_placeAt : ∀ (s : ℕ) (g : SignedGroup), eSum true (placeAt s g) = lhsSum g
  | _, [] => by simp [placeAt, eSum, lhsSum]
  | s, (e, b) :: g => by
      have ih := eSum_true_placeAt (s + 1) g
      cases b <;> simp_all [placeAt, eSum, lhsSum]

theorem eSum_false_placeAt : ∀ (s : ℕ) (g : SignedGroup), eSum false (placeAt s g) = rhsSum g
  | _, [] => by simp [placeAt, eSum, rhsSum]
  | s, (e, b) :: g => by
      have ih := eSum_false_placeAt (s + 1) g
      cases b <;> simp_all [placeAt, eSum, rhsSum]

theorem defect_placeAt : ∀ (s : ℕ) (g : SignedGroup),
    (iSumCol false (placeAt s g) : ℤ) - iSumCol true (placeAt s g) = defectAt s g
  | _, [] => by simp [placeAt, iSumCol, defectAt]
  | s, (e, b) :: g => by
      have ih := defect_placeAt (s + 1) g
      cases b <;> simp_all [placeAt, iSumCol, defectAt] <;> push_cast <;> linarith

theorem lhsSum_cons (e : ℕ) (b : Bool) (g : SignedGroup) :
    lhsSum ((e, b) :: g) = (if b then e else 0) + lhsSum g := by
  cases b <;> simp [lhsSum]

theorem rhsSum_cons (e : ℕ) (b : Bool) (g : SignedGroup) :
    rhsSum ((e, b) :: g) = (if b then 0 else e) + rhsSum g := by
  cases b <;> simp [rhsSum]

theorem defectAt_shift : ∀ (g : SignedGroup) (s : ℕ),
    defectAt s g = defectAt 0 g + s * ((rhsSum g : ℤ) - lhsSum g)
  | [], s => by simp [defectAt, lhsSum, rhsSum]
  | (e, b) :: g, s => by
      have h1 := defectAt_shift g (s + 1)
      have h2 := defectAt_shift g 1
      simp only [defectAt, lhsSum_cons, rhsSum_cons]
      rw [h1, h2]
      cases b <;> simp <;> push_cast <;> ring

theorem defectAt_zeroSum (g : SignedGroup) (hg : ZeroSum g) (s : ℕ) :
    defectAt s g = gDefect g := by
  rw [defectAt_shift, gDefect, hg]; simp

theorem cells_placeAt (k : ℕ) : ∀ (s : ℕ) (g : SignedGroup),
    BinaryFinal.cells (k, placeAt s g) = (List.range' s g.length).map (fun i => k * 2 ^ i)
  | _, [] => by simp [placeAt, BinaryFinal.cells]
  | s, (e, b) :: g => by
      have ih := cells_placeAt k (s + 1) g
      simp only [BinaryFinal.cells, placeAt, List.map_cons, List.length_cons,
        List.range'_succ] at ih ⊢
      rw [ih]

theorem exps_placeAt (k : ℕ) : ∀ (s : ℕ) (g : SignedGroup),
    BinaryFinal.exps (k, placeAt s g) = g.map Prod.fst
  | _, [] => by simp [placeAt, BinaryFinal.exps]
  | s, (e, b) :: g => by
      have ih := exps_placeAt k (s + 1) g
      simp only [BinaryFinal.exps, placeAt, List.map_cons] at ih ⊢
      rw [ih]

theorem cells_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup),
    (placeCol k s gs).flatMap BinaryFinal.cells =
      (List.range' s (gs.map List.length).sum).map (fun i => k * 2 ^ i)
  | s, [] => by simp [placeCol]
  | s, g :: gs => by
      simp only [placeCol, List.flatMap_cons, cells_placeAt, cells_placeCol k (s + g.length) gs,
        List.map_cons, List.sum_cons, ← List.map_append, List.range'_append_1]

theorem exps_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup),
    (placeCol k s gs).flatMap BinaryFinal.exps = (gs.flatMap id).map Prod.fst
  | s, [] => by simp [placeCol]
  | s, g :: gs => by
      simp [placeCol, exps_placeAt, exps_placeCol k (s + g.length) gs]

theorem ok_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup), (∀ g ∈ gs, ZeroSum g) →
    ∀ c ∈ placeCol k s gs, colOK c
  | s, [], _ => by simp [placeCol]
  | s, g :: gs, h => by
      intro c hc
      simp only [placeCol, List.mem_cons] at hc
      rcases hc with rfl | hc
      · right
        simp only
        rw [eSum_true_placeAt, eSum_false_placeAt]
        exact h g (by simp)
      · exact ok_placeCol k _ gs (fun g' hg' => h g' (by simp [hg'])) c hc

theorem sizes_placeCol (k : ℕ) : ∀ (s : ℕ) (gs : List SignedGroup), (∀ g ∈ gs, ZeroSum g) →
    (placeCol k s gs).map (fun c => (colItem c).size) = gs.map (fun g => (gDefect g).natAbs)
  | s, [], _ => by simp [placeCol]
  | s, g :: gs, h => by
      simp only [placeCol, List.map_cons]
      rw [sizes_placeCol k _ gs (fun g' hg' => h g' (by simp [hg']))]
      congr 1
      simp only [colItem, Item2.size]
      rw [defect_placeAt, defectAt_zeroSum g (h g (by simp))]

theorem cells_junkCols : ∀ (s : ℕ) (l : List ℕ),
    (junkCols s l).flatMap BinaryFinal.cells = (List.range' s l.length).map (fun i => 2 ^ i)
  | _, [] => by simp [junkCols]
  | s, e :: l => by
      simp [junkCols, BinaryFinal.cells, cells_junkCols (s + 1) l, List.range'_succ]

theorem exps_junkCols : ∀ (s : ℕ) (l : List ℕ),
    (junkCols s l).flatMap BinaryFinal.exps = l
  | _, [] => by simp [junkCols]
  | s, e :: l => by simp [junkCols, BinaryFinal.exps, exps_junkCols (s + 1) l]

theorem ok_junkCols : ∀ (s : ℕ) (l : List ℕ), ∀ c ∈ junkCols s l, colOK c
  | _, [] => by simp [junkCols]
  | s, e :: l => by
      intro c hc
      simp only [junkCols, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact ok_junkCols (s + 1) l c hc

theorem sizes_junkCols : ∀ (s : ℕ) (l : List ℕ),
    (junkCols s l).map (fun c => (colItem c).size) = junkSizes s l
  | _, [] => by simp [junkCols, junkSizes]
  | s, e :: l => by
      simp only [junkCols, junkSizes, List.map_cons, sizes_junkCols (s + 1) l]
      congr 1
      simp [colItem, Item2.size, iSumCol, Int.natAbs_mul]

/-! ## The column groups of a layout -/

def layoutCols (n : ℕ) (L : Layout) : List Col :=
  (colKeys n).flatMap (fun k => placeCol k (colStart n L k) (L.groups k)) ++
    junkCols (start1 n) L.junk

def ghostItem (L : Layout) : Item2 :=
  BinaryFinal.ghost L.j L.e (L.j, placeAt 0 L.gj) (3, placeAt 0 L.g3)

def layoutXs (n : ℕ) (L : Layout) : List Item2 := if n % 4 = 1 then [ghostItem L] else []

theorem ghostItem_size (L : Layout) :
    (ghostItem L).size = (gDefect L.gj + gDefect L.g3).natAbs := by
  simp only [ghostItem, BinaryFinal.ghost, Item2.size, gDefect]
  rw [← defect_placeAt 0 L.gj, ← defect_placeAt 0 L.g3]
  push_cast; ring_nf

theorem colKeys_nodup (n : ℕ) : (colKeys n).Nodup :=
  List.nodup_range.filter _

theorem flatMap_two (K : List ℕ) (hK : K.Nodup) (a b : ℕ) (ha : a ∈ K) (hb : b ∈ K)
    (hab : a ≠ b) (f : ℕ → List ℕ) (hf : ∀ k ∈ K, k ≠ a → k ≠ b → f k = []) :
    (K.flatMap f).Perm (f a ++ f b) := by
  have h1 : K.Perm (a :: K.erase a) := List.perm_cons_erase ha
  have hb' : b ∈ K.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have h2 : (K.erase a).Perm (b :: (K.erase a).erase b) := List.perm_cons_erase hb'
  have h3 : ((K.erase a).erase b).flatMap f = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hx1 : x ∈ K.erase a := List.mem_of_mem_erase hx
    have hxK : x ∈ K := List.mem_of_mem_erase hx1
    have hxa : x ≠ a := fun h => by
      subst h; exact (List.Nodup.not_mem_erase hK) hx1
    have hxb : x ≠ b := fun h => by
      subst h; exact (List.Nodup.not_mem_erase (hK.erase a)) hx
    exact hf x hxK hxa hxb
  refine (h1.flatMap_right f).trans ?_
  simp only [List.flatMap_cons]
  refine List.Perm.append_left _ ((h2.flatMap_right f).trans ?_)
  simp [h3]

theorem flatMap_append_perm {α β : Type*} (K : List α) (f g : α → List β) :
    (K.flatMap (fun k => f k ++ g k)).Perm (K.flatMap f ++ K.flatMap g) := by
  induction K with
  | nil => simp
  | cons k K ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      refine List.Perm.append_left _ ?_
      refine (List.Perm.append_left _ ih).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

/-- the ghost cells that a column `k` gives up -/
def ghostCells (n : ℕ) (L : Layout) (k : ℕ) : List ℕ :=
  if n % 4 = 1 then
    (if k = L.j then (List.range' 0 L.gj.length).map (fun i => k * 2 ^ i)
     else if k = 3 then (List.range' 0 L.g3.length).map (fun i => k * 2 ^ i) else [])
  else []

theorem ghostCells_colPart (n : ℕ) (L : Layout) (k : ℕ)
    (hlen : colStart n L k + ((L.groups k).map List.length).sum = colLen n k) :
    ghostCells n L k ++ (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells =
      (List.range (colLen n k)).map (fun i => k * 2 ^ i) := by
  rw [cells_placeCol, ← hlen, List.range_eq_range']
  unfold ghostCells colStart
  split_ifs <;> simp only [← List.map_append, List.nil_append] <;>
    first | rfl | (congr 1; rw [← List.range'_append_1]; simp)

theorem bases_ghost (L : Layout) :
    (BinaryFinal.itemBases (ghostItem L)).Perm
      ((List.range' 0 L.gj.length).map (fun i => L.j * 2 ^ i) ++
        (List.range' 0 L.g3.length).map (fun i => 3 * 2 ^ i) ++ [3 * L.j]) := by
  have hj := BinaryFinal.colItem_bases (L.j, placeAt 0 L.gj)
  have h3 := BinaryFinal.colItem_bases (3, placeAt 0 L.g3)
  rw [cells_placeAt] at hj h3
  simp only [BinaryFinal.itemBases, colItem] at hj h3
  simp only [BinaryFinal.itemBases, ghostItem, BinaryFinal.ghost, List.map_append]
  rw [List.perm_iff_count] at hj h3 ⊢
  intro x
  have := hj x; have := h3 x
  simp only [List.count_append, List.map_append, List.map_cons, List.map_nil] at *
  omega

theorem exps_ghost (L : Layout) :
    (BinaryFinal.itemExps (ghostItem L)).Perm (L.e :: (L.gj.map Prod.fst ++ L.g3.map Prod.fst)) := by
  have hj := BinaryFinal.colItem_exps (L.j, placeAt 0 L.gj)
  have h3 := BinaryFinal.colItem_exps (3, placeAt 0 L.g3)
  rw [exps_placeAt] at hj h3
  simp only [BinaryFinal.itemExps, colItem] at hj h3
  simp only [BinaryFinal.itemExps, ghostItem, BinaryFinal.ghost, List.map_append]
  rw [List.perm_iff_count] at hj h3 ⊢
  intro x
  have := hj x; have := h3 x
  simp only [List.count_append, List.map_append, List.count_cons, List.map_cons, List.map_nil,
    List.count_nil] at *
  omega

theorem flatMap_congr_mem {α β : Type*} : ∀ (K : List α) (f g : α → List β),
    (∀ k ∈ K, f k = g k) → K.flatMap f = K.flatMap g
  | [], _, _, _ => rfl
  | k :: K, f, g, h => by
      simp only [List.flatMap_cons]
      rw [h k (by simp), flatMap_congr_mem K f g (fun x hx => h x (by simp [hx]))]

theorem oddPart_one : oddPart 1 = 1 := by
  rw [oddPart]; simp

theorem range'_nodup' (s m : ℕ) : (List.range' s m).Nodup := List.nodup_range'

/-- n ≢ 1, 2 (mod 4): the base list is the plain filter -/
theorem baseList_plain (n j : ℕ) (h1 : n % 4 ≠ 1) (h2 : n % 4 ≠ 2) :
    BinaryFinal.baseList n j =
      (List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)) := by
  unfold BinaryFinal.baseList
  rw [isBase_eq]
  apply List.filter_congr
  intro x _
  have a : (n % 4 == 2) = false := by simpa using h2
  have b : (n % 4 == 1) = false := by simpa using h1
  simp [isBase, a, b]

theorem baseList_one (n j : ℕ) (h1 : n % 4 = 1) (hj1 : 1 ≤ 3 * j) (hj2 : 3 * j ≤ 2 * n)
    (hp : 2 * n < 4 * oddPart (3 * j)) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)) ++ [3 * j]).Perm
      (BinaryFinal.baseList n j) := by
  unfold BinaryFinal.baseList
  rw [isBase_eq]
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_append, List.mem_filter, List.mem_range'_1, List.mem_singleton, isBase]
    have a : (n % 4 == 2) = false := by simp; omega
    have b : (n % 4 == 1) = true := by simp; omega
    simp only [a, b, Bool.false_and, Bool.not_false, Bool.and_true, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (⟨h, h'⟩ | rfl)
      · exact ⟨h, Or.inl h'⟩
      · exact ⟨by omega, Or.inr rfl⟩
    · rintro ⟨h, h' | rfl⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr rfl
  · rw [List.nodup_append]
    refine ⟨range'_nodup' _ _ |>.filter _, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    omega
  · exact (range'_nodup' _ _).filter _

theorem baseList_two (n j : ℕ) (h2 : n % 4 = 2) (hn : 2 ≤ n) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n))).Perm
      (1 :: BinaryFinal.baseList n j) := by
  unfold BinaryFinal.baseList
  rw [isBase_eq]
  have a : (n % 4 == 2) = true := by simp; omega
  have b : (n % 4 == 1) = false := by simp; omega
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_cons, List.mem_filter, List.mem_range'_1, isBase, a, b,
      Bool.false_and, Bool.or_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_eq_false_iff_ne]
    constructor
    · rintro ⟨h, h'⟩
      by_cases hx : x = 1
      · exact Or.inl hx
      · exact Or.inr ⟨h, h', hx⟩
    · rintro (rfl | ⟨h, h', -⟩)
      · exact ⟨by omega, by rw [oddPart_one]; omega⟩
      · exact ⟨h, h'⟩
  · exact (range'_nodup' _ _).filter _
  · refine List.nodup_cons.2 ⟨?_, (range'_nodup' _ _).filter _⟩
    simp [isBase, a]
    intros; omega

/-- **The composition theorem.** -/
theorem composition : Composition := by
  intro hO1 n L m t w hn h
  set K := colKeys n with hK
  set gs := layoutCols n L
  set xs := layoutXs n L
  -- sizes
  have hsizes : BinaryFinal.sizes gs xs = layoutSizes n L := by
    simp only [BinaryFinal.sizes, BinaryFinal.items, List.map_append, List.map_map, gs, xs,
      layoutCols, layoutSizes, List.map_flatMap]
    have e1 : K.flatMap (fun k => (placeCol k (colStart n L k) (L.groups k)).map
        (Item2.size ∘ colItem)) = K.flatMap (fun k => (L.groups k).map
          (fun g => (gDefect g).natAbs)) :=
      flatMap_congr_mem K _ _ (fun k hk => sizes_placeCol k _ _ (h.zero k hk))
    have e2 : (junkCols (start1 n) L.junk).map (Item2.size ∘ colItem) =
        junkSizes (start1 n) L.junk := sizes_junkCols _ _
    simp only [List.append_assoc]
    rw [← hK, e1, e2]
    congr 2
    unfold layoutXs
    split_ifs <;> simp [ghostItem_size]
  refine BinaryFinal.binary_solution n ⟨L.j, gs, xs, m, t, w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- zeroSum
    intro c hc
    simp only [gs, layoutCols, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨k, hk, hc⟩ | hc
    · exact ok_placeCol k _ _ (h.zero k hk) c hc
    · exact ok_junkCols _ _ c hc
  · -- extraValid
    intro i hi
    simp only [xs, layoutXs] at hi
    split_ifs at hi with h4
    · simp only [List.mem_singleton] at hi
      subst hi
      obtain ⟨-, -, -, -, -, -, hj, h3⟩ := h.ghost h4
      apply BinaryFinal.ghost_valid
      · rw [eSum_true_placeAt, eSum_false_placeAt]; exact hj
      · rw [eSum_true_placeAt, eSum_false_placeAt]; exact h3
    · simp at hi
  · -- tiling
    have hO := hO1 n hn
    rw [← hK] at hO
    have hfull : K.flatMap (fun k => ghostCells n L k ++
        (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells) =
        K.flatMap (fun k => (List.range (colLen n k)).map (fun i => k * 2 ^ i)) :=
      flatMap_congr_mem K _ _ (fun k hk => ghostCells_colPart n L k (h.len.1 k hk))
    have hsplit := flatMap_append_perm K (ghostCells n L)
      (fun k => (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells)
    rw [hfull] at hsplit
    have hgs : gs.flatMap BinaryFinal.cells =
        K.flatMap (fun k => (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells)
          ++ (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) := by
      simp only [gs, layoutCols, List.flatMap_append, List.flatMap_assoc, cells_junkCols]
      rw [← hK]
    have hlen1 := h.len.2
    rw [hgs]
    by_cases h1 : n % 4 = 1
    · obtain ⟨hjK, hj3, h3K, hj2, hp, -, -, -⟩ := h.ghost h1
      have hgc := flatMap_two K (colKeys_nodup n) L.j 3 hjK h3K hj3 (ghostCells n L)
        (fun k _ ha hb => by simp [ghostCells, h1, ha, hb])
      have hs0 : start1 n = 0 := by simp [start1]; omega
      have hjunk : (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) =
          (List.range (colLen n 1)).map (fun i => 2 ^ i) := by
        rw [List.range_eq_range', hs0]; congr 2; omega
      have hxs : xs.flatMap BinaryFinal.itemBases = BinaryFinal.itemBases (ghostItem L) := by
        simp [xs, layoutXs, h1]
      have hgb := bases_ghost L
      have hjK3 : 3 ≤ L.j := by
        simp only [hK, colKeys, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hjK
        omega
      have hfin := baseList_one n L.j h1 (by omega) hj2 hp
      rw [hxs, hjunk]
      have hgj : ghostCells n L L.j =
          (List.range' 0 L.gj.length).map (fun i => L.j * 2 ^ i) := by
        simp [ghostCells, h1]
      have hg3 : ghostCells n L 3 = (List.range' 0 L.g3.length).map (fun i => 3 * 2 ^ i) := by
        simp [ghostCells, h1, Ne.symm hj3]
      rw [hgj, hg3] at hgc
      refine List.Perm.trans ?_ hfin
      rw [List.perm_iff_count] at hO hsplit hgc hgb ⊢
      intro x
      have := hO x; have := hsplit x; have := hgc x; have := hgb x
      simp only [List.count_append] at *
      omega
    · have hg0 : K.flatMap (ghostCells n L) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; simp [ghostCells, h1]
      have hxs : xs.flatMap BinaryFinal.itemBases = [] := by simp [xs, layoutXs, h1]
      rw [hxs]
      rw [hg0] at hsplit
      by_cases h2 : n % 4 = 2
      · have hs1 : start1 n = 1 := by simp [start1, h2]
        have hjunk : (List.range (colLen n 1)).map (fun i => 2 ^ i) =
            1 :: (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) := by
          rw [List.range_eq_range', hs1]
          have : colLen n 1 = L.junk.length + 1 := by omega
          rw [this, List.range'_succ]; simp
        have hfin := baseList_two n L.j h2 hn
        rw [hjunk] at hO
        have hc : (1 :: (K.flatMap (fun k => (placeCol k (colStart n L k)
            (L.groups k)).flatMap BinaryFinal.cells) ++
            (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) ++
            [])).Perm (1 :: BinaryFinal.baseList n L.j) := by
          refine List.Perm.trans ?_ (hO.trans hfin)
          rw [List.perm_iff_count] at hsplit ⊢
          intro x
          have := hsplit x
          simp only [List.count_append, List.count_cons, List.nil_append, List.count_nil] at *
          omega
        exact hc.cons_inv
      · have hs0 : start1 n = 0 := by simp [start1, h2]
        have hjunk : (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) =
            (List.range (colLen n 1)).map (fun i => 2 ^ i) := by
          rw [List.range_eq_range', hs0]; congr 2; omega
        rw [hjunk, baseList_plain n L.j h1 h2]
        refine List.Perm.trans ?_ hO
        rw [List.perm_iff_count] at hsplit ⊢
        intro x
        have := hsplit x
        simp only [List.count_append, List.nil_append, List.count_nil] at *
        omega
  · -- cover
    have hexp : BinaryFinal.expList n L.j = expList n L.j := by
      unfold BinaryFinal.expList expList; rw [isBase_eq]
    rw [hexp]
    refine List.Perm.trans ?_ h.cover
    have hgs : gs.flatMap BinaryFinal.exps =
        K.flatMap (fun k => ((L.groups k).flatMap id).map Prod.fst) ++ L.junk := by
      simp only [gs, layoutCols, List.flatMap_append, List.flatMap_assoc, exps_junkCols,
        exps_placeCol]
      rw [← hK]
    rw [hgs]
    unfold layoutExps
    by_cases h1 : n % 4 = 1
    · have hxs : xs.flatMap BinaryFinal.itemExps = BinaryFinal.itemExps (ghostItem L) := by
        simp [xs, layoutXs, h1]
      rw [hxs, if_pos h1]
      exact List.Perm.append_left _ (exps_ghost L)
    · have hxs : xs.flatMap BinaryFinal.itemExps = [] := by simp [xs, layoutXs, h1]
      rw [hxs, if_neg h1]
  · rw [hsizes]; exact h.bank1
  · rw [hsizes]; exact h.bank2
  · rw [hsizes]; exact h.bank4
  · rw [hsizes]; exact h.bankW
  · exact h.wRange
  · rw [hsizes]; exact h.maxBound
  · rw [hsizes]; exact h.parity

end PowerProducts.BinaryObligations

#print axioms PowerProducts.BinaryObligations.composition
