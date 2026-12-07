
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

/-- the square gadget `(j·j)^e = j^(2e)` (interface v2): defect 0 -/
def ghostItem (L : Layout) : Item2 := ⟨[(L.j * L.j, L.e)], [(L.j, 2 * L.e)], 0, 0⟩

def layoutXs (n : ℕ) (L : Layout) : List Item2 := if n % 4 = 1 then [ghostItem L] else []

theorem ghostItem_valid (L : Layout) : (ghostItem L).Valid := by
  simp only [ghostItem, Item2.Valid, prodPow_singleton, pow_zero, mul_one]
  rw [pow_mul, sq]

theorem ghostItem_size (L : Layout) : (ghostItem L).size = 0 := rfl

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

/-- the cell that a column `k` gives to the square gadget -/
def ghostCells (n : ℕ) (L : Layout) (k : ℕ) : List ℕ :=
  if n % 4 = 1 ∧ k = L.j then (List.range' 0 1).map (fun i => k * 2 ^ i) else []

theorem ghostCells_colPart (n : ℕ) (L : Layout) (k : ℕ)
    (hlen : colStart n L k + ((L.groups k).map List.length).sum = colLen n k) :
    ghostCells n L k ++ (placeCol k (colStart n L k) (L.groups k)).flatMap BinaryFinal.cells =
      (List.range (colLen n k)).map (fun i => k * 2 ^ i) := by
  rw [cells_placeCol, ← hlen, List.range_eq_range']
  unfold ghostCells colStart
  split_ifs <;> simp only [← List.map_append, List.nil_append] <;>
    first | rfl | (congr 1; rw [← List.range'_append_1]; try simp)

theorem flatMap_one (K : List ℕ) (hK : K.Nodup) (a : ℕ) (ha : a ∈ K) (f : ℕ → List ℕ)
    (hf : ∀ k ∈ K, k ≠ a → f k = []) : (K.flatMap f).Perm (f a) := by
  have h1 : K.Perm (a :: K.erase a) := List.perm_cons_erase ha
  have h3 : (K.erase a).flatMap f = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    have hxK : x ∈ K := List.mem_of_mem_erase hx
    have hxa : x ≠ a := fun h => by
      subst h; exact (List.Nodup.not_mem_erase hK) hx
    exact hf x hxK hxa
  refine (h1.flatMap_right f).trans ?_
  simp [h3]

theorem flatMap_congr_mem {α β : Type*} : ∀ (K : List α) (f g : α → List β),
    (∀ k ∈ K, f k = g k) → K.flatMap f = K.flatMap g
  | [], _, _, _ => rfl
  | k :: K, f, g, h => by
      simp only [List.flatMap_cons]
      rw [h k (by simp), flatMap_congr_mem K f g (fun x hx => h x (by simp [hx]))]

theorem oddPart_one : oddPart 1 = 1 := by
  rw [oddPart]; simp

theorem oddPart_odd (x : ℕ) (hx : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]; simp [hx]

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

theorem baseList_one (n j : ℕ) (h1 : n % 4 = 1) (hj1 : 1 ≤ j * j) (hj2 : j * j ≤ 2 * n)
    (hp : 2 * n < 4 * oddPart (j * j)) :
    ((List.range' 1 (2 * n)).filter (fun x => decide (4 * oddPart x ≤ 2 * n)) ++ [j * j]).Perm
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

/-! ## Coin levels (interface v3) ⇒ completeness condition -/

theorem chain_gt : ∀ (levels : List (ℕ × ℕ)) (S : ℕ), LevelChain S levels → ∀ q ∈ levels, 4 < q.2
  | [], _, _ => by simp
  | (c, w) :: l, S, hc => by
      obtain ⟨hw, -, hl⟩ := hc
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hw
      · exact chain_gt l _ hl q hq

theorem chain_bound : ∀ (levels : List (ℕ × ℕ)) (S d : ℕ), LevelChain S levels →
    d ≤ S + levelTotal levels →
    d ≤ S + ((levels.filter (fun q => decide (q.2 < d))).map (fun q => q.1 * q.2)).sum
  | [], S, d, _, h => by simpa [levelTotal] using h
  | (c, w) :: l, S, d, hc, h => by
      obtain ⟨-, hwS, hl⟩ := hc
      unfold levelTotal at h
      simp only [List.map_cons, List.sum_cons] at h
      by_cases hwd : w < d
      · have := chain_bound l (S + c * w) d hl (by unfold levelTotal; omega)
        simp only [List.filter_cons, hwd, decide_true, ite_true, List.map_cons, List.sum_cons]
        omega
      · omega

/-- the multiset of a list of levels -/
def lvList (L : List (ℕ × ℕ)) : List ℕ := L.flatMap (fun q => List.replicate q.1 q.2)

theorem lvList_sum : ∀ L : List (ℕ × ℕ), (lvList L).sum = (L.map (fun q => q.1 * q.2)).sum
  | [] => rfl
  | q :: L => by
      have := lvList_sum L
      simp only [lvList, List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul,
        List.map_cons, List.sum_cons] at this ⊢
      rw [this]

theorem lvList_count_not : ∀ (L : List (ℕ × ℕ)) (x : ℕ), x ∉ L.map Prod.snd →
    (lvList L).count x = 0
  | [], _, _ => rfl
  | q :: L, x, hx => by
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      have := lvList_count_not L x hx.2
      simp only [lvList, List.flatMap_cons, List.count_append, List.count_replicate] at this ⊢
      rw [this]
      have hne : q.2 ≠ x := fun h => hx.1 h.symm
      simp [hne]

theorem lvList_count_mem : ∀ (L : List (ℕ × ℕ)), (L.map Prod.snd).Nodup →
    ∀ q ∈ L, (lvList L).count q.2 = q.1
  | [], _, q, hq => by simp at hq
  | p :: L, hd, q, hq => by
      simp only [List.map_cons, List.nodup_cons] at hd
      simp only [lvList, List.flatMap_cons, List.count_append, List.count_replicate]
      rcases List.mem_cons.1 hq with rfl | hq
      · have := lvList_count_not L q.2 hd.1
        simp only [lvList] at this
        simp [this]
      · have h1 := lvList_count_mem L hd.2 q hq
        simp only [lvList] at h1
        have hne : (p.2 == q.2) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          exact hd.1 (h ▸ List.mem_map_of_mem hq)
        simp [hne, h1]

/-- **Coin levels ⇒ completeness condition.** -/
theorem smaller_of_levels (l : List ℕ) (m : ℕ) (levels : List (ℕ × ℕ))
    (h1 : 1 ∈ l) (h2 : 2 ∈ l ∨ 3 ≤ l.count 1) (h4 : m ≤ l.count 4)
    (hd : (levels.map Prod.snd).Nodup)
    (hlv : ∀ q ∈ levels, q.1 ≤ l.count q.2) (hch : LevelChain (4 * m + 4) levels)
    (hmax : ∀ d ∈ l, d ≤ 4 * m + 4 + levelTotal levels) :
    ∀ d ∈ l, d ≤ 1 + (l.filter (fun x => decide (x < d))).sum := by
  have c1 : 1 ≤ l.count 1 := List.count_pos_iff.2 h1
  -- the base coins: `1, 2` or `1, 1, 1`
  obtain ⟨base, hbs, hb⟩ : ∃ base : List ℕ, base.sum = 3 ∧
      ∀ x ∈ base, 1 ≤ x ∧ x ≤ 2 ∧ base.count x ≤ l.count x := by
    rcases h2 with h2 | h2
    · have c2 : 1 ≤ l.count 2 := List.count_pos_iff.2 h2
      refine ⟨[1, 2], rfl, ?_⟩
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by omega, by simpa using c1⟩
      · exact ⟨by omega, le_rfl, by simpa using c2⟩
    · refine ⟨[1, 1, 1], rfl, ?_⟩
      intro x hx; simp at hx; subst hx
      exact ⟨le_rfl, by omega, by simpa using h2⟩
  have hbase0 : ∀ x, 2 < x → base.count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem (fun h => by have := (hb x h).2.1; omega)
  have hgt := chain_gt levels _ hch
  intro d hdl
  by_cases hd1 : d ≤ 1
  · omega
  by_cases hd2 : d = 2
  · have := BinaryFinal.sum_le_filter l [1] d (by
      intro x hx; simp at hx; subst hx; refine ⟨by omega, ?_⟩; simpa using c1)
    simp at this; omega
  by_cases hd4 : d ≤ 4
  · have := BinaryFinal.sum_le_filter l base d (by
      intro x hx; have := hb x hx; exact ⟨by omega, this.2.2⟩)
    omega
  set F := levels.filter (fun q => decide (q.2 < d)) with hF
  have hFsub : F.Sublist levels := List.filter_sublist
  have hFd : (F.map Prod.snd).Nodup := hd.sublist (hFsub.map Prod.snd)
  have hFgt : ∀ q ∈ F, 4 < q.2 := fun q hq => hgt q (hFsub.subset hq)
  have hFlt : ∀ q ∈ F, q.2 < d := fun q hq => by
    simp only [hF, List.mem_filter, decide_eq_true_eq] at hq; exact hq.2
  have hlow : ∀ x, x ≤ 4 → (lvList F).count x = 0 := fun x hx =>
    lvList_count_not F x (by
      intro hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      have := hFgt q hq; omega)
  have hsum := BinaryFinal.sum_le_filter l (base ++ List.replicate m 4 ++ lvList F) d (by
    intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | ⟨-, rfl⟩) | hx
    · have hx' := hb x hx
      refine ⟨by omega, ?_⟩
      have a4 : (4 == x) = false := by simp; omega
      simp only [List.count_append, List.count_replicate, a4, hlow x (by omega)]
      simp; exact hx'.2.2
    · refine ⟨by omega, ?_⟩
      simp only [List.count_append, List.count_replicate, hbase0 4 (by omega), hlow 4 le_rfl]
      simp; exact h4
    · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.1 hx
      rw [List.eq_of_mem_replicate hxq]
      have hq4 := hFgt q hq
      refine ⟨hFlt q hq, ?_⟩
      have a4 : (4 == q.2) = false := by simp; omega
      simp only [List.count_append, List.count_replicate, a4, hbase0 q.2 (by omega),
        lvList_count_mem F hFd q hq]
      simp
      exact hlv q (hFsub.subset hq))
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, lvList_sum, hbs] at hsum
  have hb := chain_bound levels (4 * m + 4) d hch (hmax d hdl)
  rw [← hF] at hb
  omega

/-- **The composition theorem.** -/
theorem composition : Composition := by
  intro hO1 n L m levels hn h
  set K := colKeys n with hK
  set gs := layoutCols n L
  set xs := layoutXs n L
  -- sizes
  have hsizes : BinaryFinal.sizes gs xs =
      layoutSizes n L ++ (if n % 4 = 1 then [0] else []) := by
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
  refine BinaryFinal.binary_solution n ⟨L.j, gs, xs, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
      exact ghostItem_valid L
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
    · obtain ⟨hjK, hp, hj2⟩ := h.ghost h1
      have hgc := flatMap_one K (colKeys_nodup n) L.j hjK (ghostCells n L)
        (fun k _ ha => by simp [ghostCells, ha])
      have hs0 : start1 n = 0 := by simp [start1]; omega
      have hjunk : (List.range' (start1 n) L.junk.length).map (fun i => 2 ^ i) =
          (List.range (colLen n 1)).map (fun i => 2 ^ i) := by
        rw [List.range_eq_range', hs0]; congr 2; omega
      have hxs : xs.flatMap BinaryFinal.itemBases = [L.j * L.j, L.j] := by
        simp [xs, layoutXs, h1, ghostItem, BinaryFinal.itemBases]
      have hjodd : L.j % 2 = 1 := by
        simp only [hK, colKeys, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hjK
        exact hjK.2.1.1
      have hjK3 : 1 ≤ L.j := by omega
      have hodd : oddPart (L.j * L.j) = L.j * L.j :=
        oddPart_odd _ (by rw [Nat.mul_mod, hjodd])
      have hfin := baseList_one n L.j h1 (Nat.one_le_iff_ne_zero.2 (by positivity)) hj2
        (by rw [hodd]; exact hp)
      rw [hxs, hjunk]
      have hgj : ghostCells n L L.j = [L.j] := by simp [ghostCells, h1]
      rw [hgj] at hgc
      refine List.Perm.trans ?_ hfin
      rw [List.perm_iff_count] at hO hsplit hgc ⊢
      intro x
      have := hO x; have := hsplit x; have := hgc x
      simp only [List.count_append, List.count_cons, List.count_nil] at *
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
      simp [ghostItem, BinaryFinal.itemExps, hK]
    · have hxs : xs.flatMap BinaryFinal.itemExps = [] := by simp [xs, layoutXs, h1]
      rw [hxs, if_neg h1]
  · -- completeness, from the chain of coin levels
    rw [hsizes]
    apply smaller_of_levels _ m levels (List.mem_append_left _ h.bank1)
      (h.bank2.imp (List.mem_append_left _) (fun h' => by rw [List.count_append]; omega))
      (by rw [List.count_append]; exact le_add_right h.bank4) h.lvDistinct
      (fun q hq => by rw [List.count_append]; exact le_add_right (h.bankLv q hq)) h.chain
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact h.maxBound d hd
    · split_ifs at hd <;> simp_all
  · rw [hsizes, List.sum_append]
    have : (if n % 4 = 1 then [0] else []).sum = 0 := by split_ifs <;> rfl
    rw [this, Nat.add_zero]; exact h.parity

end PowerProducts.BinaryObligations

#print axioms PowerProducts.BinaryObligations.composition
