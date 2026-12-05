import PowerProducts.Pairing

/-!
# Rows of the rough class (construction M1, `research/asymptotic_proof.md` §3.3)

A *row* is the arithmetic progression `c, c + 210, …, c + 210 (len − 1)` with the cells of a
finite set `O` removed (`rowCells`). Consecutive remaining cells are paired (`pairUp`).

* `row_pairs`: every pair is `(y, y + 210 m)` with `1 ≤ m ≤ 1 + #(O ∩ (y, y + 210 m))`, and the
  number of pairs with `m ≥ 2` is at most the number of removed row cells.
* `rows_squares`: the pairs of all rows grouped by difference into squares, with at most one
  leftover pair per difference and at most one leftover cell per row, and a lower bound on the
  number of `210`-squares `(y, y + 210, z, z + 210)`.
* `rowHoles_le_card`, `rows_squares_disjoint`: for rows in distinct residue classes mod 210, the
  removed row cells number at most `O.card`.
-/

namespace PowerProducts

open scoped List

/-- The remaining cells of a row: `c + 210 j` for `j < len`, minus the removed set `O`. -/
def rowCells (c len : ℕ) (O : Finset ℕ) : List ℕ :=
  ((List.range len).map (fun j => c + 210 * j)).filter (fun x => x ∉ O)

/-- The number of removed cells of a row. -/
def rowHoleCount (c len : ℕ) (O : Finset ℕ) : ℕ :=
  (O.filter (fun x => ∃ j < len, x = c + 210 * j)).card

/-- Total number of removed row cells, summed over the rows. -/
def rowHoles (rows : List (ℕ × ℕ)) (O : Finset ℕ) : ℕ :=
  (rows.map (fun r => rowHoleCount r.1 r.2 O)).sum

theorem rowAP_pairwise (c len : ℕ) :
    ((List.range len).map (fun j => c + 210 * j)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => by omega)

theorem rowCells_pairwise (c len : ℕ) (O : Finset ℕ) :
    (rowCells c len O).Pairwise (· < ·) :=
  (rowAP_pairwise c len).filter _

theorem mem_rowCells {c len : ℕ} {O : Finset ℕ} {x : ℕ} :
    x ∈ rowCells c len O ↔ (∃ j < len, x = c + 210 * j) ∧ x ∉ O := by
  simp only [rowCells, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    exact ⟨⟨j, hj, rfl⟩, h⟩
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    exact ⟨⟨j, hj, rfl⟩, h⟩

/-- The pairs of `pairUp` are adjacent in the list. -/
theorem pairUp_adj {α : Type*} :
    ∀ (l : List α), ∀ p ∈ (pairUp l).1, ∃ s t, l = s ++ p.1 :: p.2 :: t
  | [], p, hp => by simp at hp
  | [a], p, hp => by simp at hp
  | a :: b :: l, p, hp => by
    simp only [pairUp_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, h⟩ := pairUp_adj l p hp
      exact ⟨a :: b :: s, t, by simp [h]⟩

/-- The first components of the pairs form a sublist. -/
theorem pairUp_fst_sublist {α : Type*} : ∀ l : List α, (pairUp l).1.map Prod.fst <+ l
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    simp only [pairUp_cons_cons, List.map_cons]
    exact ((pairUp_fst_sublist l).cons b).cons_cons a

theorem pairUp_length {α : Type*} (l : List α) :
    l.length = 2 * (pairUp l).1.length + (pairUp l).2.length := by
  conv_lhs => rw [← pairUp_flat l]
  rw [List.length_append, List.length_flatMap]
  simp [Nat.mul_comm]

/-- In an increasing list, no element lies strictly between two adjacent elements. -/
theorem no_between {l s t : List ℕ} {y y' x : ℕ} (hl : l.Pairwise (· < ·))
    (h : l = s ++ y :: y' :: t) (hx : x ∈ l) : x ≤ y ∨ y' ≤ x := by
  subst h
  rw [List.pairwise_append] at hl
  obtain ⟨-, hyt, hcross⟩ := hl
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · left; exact le_of_lt (hcross x hx y (by simp))
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · left; rfl
    · right; rfl
    · right
      rw [List.pairwise_cons, List.pairwise_cons] at hyt
      exact le_of_lt (hyt.2.1 x hx)

/-- Structure of a row pair: `(c + 210 j, c + 210 j')` with all cells strictly between removed. -/
theorem row_pair_struct (c len : ℕ) (O : Finset ℕ) (p : ℕ × ℕ)
    (hp : p ∈ (pairUp (rowCells c len O)).1) :
    ∃ j j', j < j' ∧ j' < len ∧ p.1 = c + 210 * j ∧ p.2 = c + 210 * j' ∧
      ∀ i, j < i → i < j' → c + 210 * i ∈ O := by
  obtain ⟨s, t, h⟩ := pairUp_adj _ p hp
  have hm1 : p.1 ∈ rowCells c len O := by rw [h]; simp
  have hm2 : p.2 ∈ rowCells c len O := by rw [h]; simp
  have hlt := pairUp_lt (rowCells_pairwise c len O) p hp
  obtain ⟨⟨j, hj, hj1⟩, -⟩ := mem_rowCells.1 hm1
  obtain ⟨⟨j', hj', hj2⟩, -⟩ := mem_rowCells.1 hm2
  refine ⟨j, j', by omega, hj', hj1, hj2, ?_⟩
  intro i hi1 hi2
  by_contra hO
  have hx : c + 210 * i ∈ rowCells c len O := mem_rowCells.2 ⟨⟨i, by omega, rfl⟩, hO⟩
  rcases no_between (rowCells_pairwise c len O) h hx with h' | h' <;> omega

/-- **One row.** Every pair is `(y, y + 210 m)` with `m − 1` at most the number of removed cells
strictly between; the pairs with `m ≥ 2` are at most as many as the removed row cells. -/
theorem row_pairs (c len : ℕ) (O : Finset ℕ) :
    let P := (pairUp (rowCells c len O)).1
    (∀ p ∈ P, p.1 < p.2 ∧ ∃ m, 1 ≤ m ∧ p.2 = p.1 + 210 * m ∧
        m ≤ 1 + ((O.filter (fun x => p.1 < x ∧ x < p.2)).card)) ∧
    (P.filter (fun p => p.2 - p.1 ≠ 210)).length ≤
        (O.filter (fun x => ∃ j < len, x = c + 210 * j)).card := by
  intro P
  constructor
  · intro p hp
    obtain ⟨j, j', hjj, hj', h1, h2, hin⟩ := row_pair_struct c len O p hp
    refine ⟨by omega, j' - j, by omega, by rw [h1, h2]; omega, ?_⟩
    have hsub : (Finset.Ioo j j').image (fun i => c + 210 * i) ⊆
        O.filter (fun x => p.1 < x ∧ x < p.2) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_Ioo] at hx
      obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
      simp only [Finset.mem_filter]
      exact ⟨hin i hi1 hi2, by omega, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by omega),
      Nat.card_Ioo] at hcard
    omega
  · have hnd : ((P.filter (fun p => p.2 - p.1 ≠ 210)).map (fun p => p.1 + 210)).Nodup := by
      have h1 : ((P.filter (fun p => p.2 - p.1 ≠ 210)).map Prod.fst).Nodup :=
        ((rowCells_pairwise c len O).nodup).sublist
          (((List.filter_sublist (l := P)).map Prod.fst).trans (pairUp_fst_sublist _))
      have h2 := h1.map (f := fun x => x + 210) (fun a b h => by simp only at h; omega)
      rwa [List.map_map] at h2
    have hsub : ((P.filter (fun p => p.2 - p.1 ≠ 210)).map (fun p => p.1 + 210)).toFinset ⊆
        O.filter (fun x => ∃ j < len, x = c + 210 * j) := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
      obtain ⟨p, ⟨hp, hne⟩, rfl⟩ := hx
      obtain ⟨j, j', hjj, hj', h1, h2, hin⟩ := row_pair_struct c len O p hp
      simp only [decide_eq_true_eq] at hne
      simp only [Finset.mem_filter]
      refine ⟨?_, j + 1, by omega, by omega⟩
      have := hin (j + 1) (by omega) (by omega)
      rwa [show c + 210 * (j + 1) = p.1 + 210 by omega] at this
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, List.length_map] at this

/-! ### Counting in one row -/

theorem row_count (c len : ℕ) (O : Finset ℕ) :
    len ≤ 2 * ((pairUp (rowCells c len O)).1.countP (fun p => p.2 - p.1 = 210)) +
      3 * rowHoleCount c len O + 1 := by
  have hA : len ≤ (rowCells c len O).length + rowHoleCount c len O := by
    have h := List.length_eq_length_filter_add
      (l := (List.range len).map (fun j => c + 210 * j)) (fun x => decide (x ∉ O))
    rw [List.length_map, List.length_range] at h
    have hnd : (((List.range len).map (fun j => c + 210 * j)).filter
        (fun x => !decide (x ∉ O))).Nodup :=
      ((rowAP_pairwise c len).nodup).filter _
    have hsub : (((List.range len).map (fun j => c + 210 * j)).filter
        (fun x => !decide (x ∉ O))).toFinset ⊆
          O.filter (fun x => ∃ j < len, x = c + 210 * j) := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range] at hx
      obtain ⟨⟨j, hj, rfl⟩, hO⟩ := hx
      simp only [Finset.mem_filter]
      exact ⟨by simpa using hO, j, hj, rfl⟩
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at this
    unfold rowCells rowHoleCount
    omega
  have hB := pairUp_length (rowCells c len O)
  have hC := pairUp_left_length (rowCells c len O)
  have hD := List.length_eq_countP_add_countP (fun p : ℕ × ℕ => decide (p.2 - p.1 = 210))
    (l := (pairUp (rowCells c len O)).1)
  have hE := (row_pairs c len O).2
  rw [← List.countP_eq_length_filter] at hE
  have hF : (pairUp (rowCells c len O)).1.countP
      (fun a => decide ¬(decide (a.2 - a.1 = 210)) = true) =
      (pairUp (rowCells c len O)).1.countP (fun p => decide (p.2 - p.1 ≠ 210)) :=
    List.countP_congr (fun x _ => by simp)
  simp only [rowHoleCount] at *
  omega

theorem rows_count (rows : List (ℕ × ℕ)) (O : Finset ℕ) :
    (rows.map (fun r => r.2)).sum ≤
      2 * ((rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1)).countP
        (fun p => p.2 - p.1 = 210)) + 3 * rowHoles rows O + rows.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have := row_count r.1 r.2 O
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.countP_append, rowHoles,
      List.length_cons] at ih ⊢
    omega

theorem rows_perm (rows : List (ℕ × ℕ)) (O : Finset ℕ) :
    (rows.flatMap (fun r => rowCells r.1 r.2 O)).Perm
      ((rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1)).flatMap pairList ++
        rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).2)) := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.flatMap_append]
    have h := pairUp_flat (rowCells r.1 r.2 O)
    refine (List.Perm.append (List.Perm.of_eq h.symm) ih).trans ?_
    have hp : (fun p : ℕ × ℕ => [p.1, p.2]) = pairList := rfl
    rw [hp, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel

theorem rows_T_length (rows : List (ℕ × ℕ)) (O : Finset ℕ) :
    (rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).2)).length ≤ rows.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have := pairUp_left_length (rowCells r.1 r.2 O)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-! ### Squares from pairs of equal difference -/

/-- The square made of two pairs, the pair with the smaller first entry first. -/
def sqOf (pp : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ × ℕ × ℕ :=
  if pp.1.1 ≤ pp.2.1 then (pp.1.1, pp.1.2, pp.2.1, pp.2.2) else (pp.2.1, pp.2.2, pp.1.1, pp.1.2)

theorem sqOf_perm (P : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    ((P.flatMap (fun pp => [pp.1, pp.2])).flatMap pairList).Perm
      ((P.map sqOf).flatMap sqList) := by
  induction P with
  | nil => simp
  | cons pp P ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatMap_append]
    refine List.Perm.append ?_ ih
    unfold sqOf
    split_ifs
    · simp [pairList, sqList]
    · simp only [pairList, sqList, List.flatMap_nil, List.append_nil]
      exact List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])

theorem countP_flat_pairs (P : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hk : ∀ pp ∈ P, pp.1.2 - pp.1.1 = pp.2.2 - pp.2.1) :
    (P.flatMap (fun pp => [pp.1, pp.2])).countP (fun p => p.2 - p.1 = 210) =
      2 * P.countP (fun pp => pp.1.2 - pp.1.1 = 210) := by
  induction P with
  | nil => simp
  | cons pp P ih =>
    have h1 := hk pp (by simp)
    have h2 := ih (fun q hq => hk q (by simp [hq]))
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, h2]
    by_cases h : pp.1.2 - pp.1.1 = 210
    · have h' : pp.2.2 - pp.2.1 = 210 := by omega
      simp [h, h']; omega
    · have h' : ¬ pp.2.2 - pp.2.1 = 210 := by omega
      simp [h, h']

/-- The leftover cell of a row is its largest remaining cell, so the cells above it are removed. -/
theorem row_T_top (c len : ℕ) (O : Finset ℕ) (t : ℕ) (ht : t ∈ (pairUp (rowCells c len O)).2) :
    t ∈ rowCells c len O ∧ c + 210 * (len - 1) ≤ t + 210 * (O.filter (fun x => t < x)).card := by
  have hL := pairUp_left_length (rowCells c len O)
  have hflat := pairUp_flat (rowCells c len O)
  have htmem : t ∈ rowCells c len O := hflat ▸ List.mem_append_right _ ht
  have key : ∀ x ∈ rowCells c len O, x ≤ t := by
    intro x hx
    have hsort := rowCells_pairwise c len O
    rw [← hflat] at hsort hx
    generalize (pairUp (rowCells c len O)).1.flatMap (fun p => [p.1, p.2]) = F at hsort hx
    generalize (pairUp (rowCells c len O)).2 = L at hsort hx hL ht
    rcases L with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at ht
    · simp only [List.mem_singleton] at ht
      subst ht
      rw [List.pairwise_append] at hsort
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact le_of_lt (hsort.2.2 x hx t (by simp))
      · simp only [List.mem_singleton] at hx
        omega
    · simp at hL
  refine ⟨htmem, ?_⟩
  obtain ⟨⟨j, hj, rfl⟩, -⟩ := mem_rowCells.1 htmem
  have hsub : (Finset.Ioo j len).image (fun i => c + 210 * i) ⊆
      O.filter (fun x => c + 210 * j < x) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_Ioo] at hx
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
    simp only [Finset.mem_filter]
    refine ⟨?_, by omega⟩
    by_contra hO
    have := key _ (mem_rowCells.2 ⟨⟨i, hi2, rfl⟩, hO⟩)
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Ioo] at hcard
  have := Nat.mul_le_mul_left 210 hcard
  omega

/-- **All rows.** The cells of all rows split into squares `Q`, leftover pairs `LP` (at most one
per difference, so at most `|O| + 1`) and at most one leftover cell per row (`T`). The number
of squares `(y, y + 210, z, z + 210)` is at least `(Σ len − #rows − 3·(removed row cells) − 2)/4`.
-/
theorem rows_squares (rows : List (ℕ × ℕ)) (O : Finset ℕ) :
    ∃ (Q : List (ℕ × ℕ × ℕ × ℕ)) (LP : List (ℕ × ℕ)) (T : List ℕ),
      (rows.flatMap (fun r => rowCells r.1 r.2 O)).Perm
        (Q.flatMap sqList ++ LP.flatMap pairList ++ T) ∧
      (∀ q ∈ Q, IsSq q ∧ q.1 < q.2.1 ∧ q.1 ≤ q.2.2.1) ∧
      T.length ≤ rows.length ∧
      (∀ p ∈ LP, p.1 < p.2 ∧ p.2 - p.1 ≤ 210 * (O.card + 1)) ∧
      LP.length ≤ O.card + 1 ∧
      (rows.map (fun r => r.2)).sum ≤
        4 * (Q.filter (fun q => q.2.1 - q.1 = 210)).length + rows.length +
          3 * rowHoles rows O + 2 ∧
      -- extras: the common difference of a square is `210 m`, `1 ≤ m ≤ |O| + 1`
      (∀ q ∈ Q, ∃ m, 1 ≤ m ∧ m ≤ O.card + 1 ∧ q.2.1 = q.1 + 210 * m) ∧
      -- a leftover cell is the top remaining cell of its row
      (∀ t ∈ T, ∃ r ∈ rows, t ∈ rowCells r.1 r.2 O ∧
        r.1 + 210 * (r.2 - 1) ≤ t + 210 * (O.filter (fun x => t < x)).card) := by
  have hPall : ∀ p ∈ rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1),
      p.1 < p.2 ∧ ∃ m, 1 ≤ m ∧ p.2 = p.1 + 210 * m ∧ m ≤ 1 + O.card := by
    intro p hp
    obtain ⟨r, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨h1, m, hm1, hm2, hm3⟩ := (row_pairs r.1 r.2 O).1 p hp
    have := Finset.card_filter_le O (fun x => p.1 < x ∧ x < p.2)
    exact ⟨h1, m, hm1, hm2, by omega⟩
  obtain ⟨P, L, hperm, hkey, hnd⟩ := exists_key_pairs (fun p : ℕ × ℕ => p.2 - p.1)
    (rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1))
  have hmemP : ∀ pp ∈ P, pp.1 ∈ rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1) ∧
      pp.2 ∈ rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1) := by
    intro pp hpp
    constructor <;>
    · refine hperm.symm.subset (List.mem_append_left _ (List.mem_flatMap.2 ⟨pp, hpp, ?_⟩))
      simp
  have hmemL : ∀ p ∈ L, p ∈ rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1) :=
    fun p hp => hperm.symm.subset (List.mem_append_right _ hp)
  have hk : ∀ pp ∈ P, pp.1.2 - pp.1.1 = pp.2.2 - pp.2.1 := fun pp hpp => hkey pp hpp
  refine ⟨P.map sqOf, L, rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).2),
    ?_, ?_, rows_T_length rows O, ?_, ?_, ?_, ?_, ?_⟩
  · refine (rows_perm rows O).trans ?_
    refine List.Perm.append_right _ ?_
    refine (hperm.flatMap_right pairList).trans ?_
    rw [List.flatMap_append]
    exact (sqOf_perm P).append_right _
  · intro q hq
    obtain ⟨pp, hpp, rfl⟩ := List.mem_map.1 hq
    have ha := (hPall _ (hmemP pp hpp).1).1
    have hb := (hPall _ (hmemP pp hpp).2).1
    have h := hk pp hpp
    unfold sqOf
    split_ifs <;> simp only [IsSq] <;> omega
  · intro p hp
    obtain ⟨h1, m, -, hm2, hm3⟩ := hPall p (hmemL p hp)
    refine ⟨h1, ?_⟩
    rw [hm2]
    have : 210 * m ≤ 210 * (O.card + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have hsub : (L.map (fun p : ℕ × ℕ => p.2 - p.1)).toFinset ⊆
        (Finset.Icc 1 (O.card + 1)).image (fun m => 210 * m) := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨-, m, hm1, hm2, hm3⟩ := hPall p (hmemL p hp)
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨m, ⟨hm1, by omega⟩, by omega⟩
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
    have h2 := Finset.card_image_le (s := Finset.Icc 1 (O.card + 1)) (f := fun m => 210 * m)
    rw [Nat.card_Icc] at h2
    omega
  · have h1 := rows_count rows O
    have h2 : (rows.flatMap (fun r => (pairUp (rowCells r.1 r.2 O)).1)).countP
        (fun p => p.2 - p.1 = 210) ≤ 2 * P.countP (fun pp => pp.1.2 - pp.1.1 = 210) + 1 := by
      rw [hperm.countP_eq, List.countP_append, countP_flat_pairs P hk]
      have hB : L.countP (fun p => p.2 - p.1 = 210) ≤ 1 := by
        have := List.nodup_iff_count_le_one.1 hnd 210
        rw [List.count, List.countP_map] at this
        rwa [List.countP_congr (q := (fun x => x == 210) ∘ (fun p : ℕ × ℕ => p.2 - p.1))
          (fun x _ => by simp)]
      omega
    have h3 : ((P.map sqOf).filter (fun q => q.2.1 - q.1 = 210)).length =
        P.countP (fun pp => pp.1.2 - pp.1.1 = 210) := by
      rw [← List.countP_eq_length_filter, List.countP_map]
      apply List.countP_congr
      intro pp hpp
      have h := hk pp hpp
      by_cases h' : pp.1.1 ≤ pp.2.1
      · simp [sqOf, h']
      · simp [sqOf, h']
        omega
    rw [h3]
    omega
  · intro q hq
    obtain ⟨pp, hpp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, m, hm1, hm2, hm3⟩ := hPall _ (hmemP pp hpp).1
    obtain ⟨-, m', hm1', hm2', hm3'⟩ := hPall _ (hmemP pp hpp).2
    have h := hk pp hpp
    by_cases h' : pp.1.1 ≤ pp.2.1
    · exact ⟨m, hm1, by omega, by simp [sqOf, h', hm2]⟩
    · exact ⟨m', hm1', by omega, by simp [sqOf, h', hm2']⟩
  · intro t ht
    obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
    exact ⟨r, hr, row_T_top r.1 r.2 O t ht⟩

/-! ### Rows in distinct residue classes -/

theorem rowHoles_le_card (rows : List (ℕ × ℕ)) (O : Finset ℕ)
    (h : (rows.map (fun r => r.1 % 210)).Nodup) : rowHoles rows O ≤ O.card := by
  suffices H : rowHoles rows O ≤ (O.filter (fun x => ∃ r ∈ rows, x % 210 = r.1 % 210)).card from
    H.trans (Finset.card_filter_le _ _)
  induction rows with
  | nil => simp [rowHoles]
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have ih' := ih h.2
    simp only [rowHoles, List.map_cons, List.sum_cons] at ih' ⊢
    have hsub : O.filter (fun x => ∃ j < r.2, x = r.1 + 210 * j) ∪
        O.filter (fun x => ∃ r' ∈ rs, x % 210 = r'.1 % 210) ⊆
          O.filter (fun x => ∃ r' ∈ r :: rs, x % 210 = r'.1 % 210) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons] at hx ⊢
      rcases hx with ⟨hO, j, hj, rfl⟩ | ⟨hO, r', hr', hx⟩
      · exact ⟨hO, r, Or.inl rfl, by omega⟩
      · exact ⟨hO, r', Or.inr hr', hx⟩
    have hdisj : Disjoint (O.filter (fun x => ∃ j < r.2, x = r.1 + 210 * j))
        (O.filter (fun x => ∃ r' ∈ rs, x % 210 = r'.1 % 210)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      obtain ⟨-, j, hj, rfl⟩ := hx1
      obtain ⟨-, r', hr', hx⟩ := hx2
      apply h.1
      rw [List.mem_map]
      exact ⟨r', hr', by omega⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at this
    simp only [rowHoleCount] at *
    omega

/-- `rows_squares` for rows in distinct residue classes mod 210 (as the 48 rows of §3.3). -/
theorem rows_squares_disjoint (rows : List (ℕ × ℕ)) (O : Finset ℕ)
    (hrows : (rows.map (fun r => r.1 % 210)).Nodup) :
    ∃ (Q : List (ℕ × ℕ × ℕ × ℕ)) (LP : List (ℕ × ℕ)) (T : List ℕ),
      (rows.flatMap (fun r => rowCells r.1 r.2 O)).Perm
        (Q.flatMap sqList ++ LP.flatMap pairList ++ T) ∧
      (∀ q ∈ Q, IsSq q ∧ q.1 < q.2.1 ∧ q.1 ≤ q.2.2.1) ∧
      T.length ≤ rows.length ∧
      (∀ p ∈ LP, p.1 < p.2 ∧ p.2 - p.1 ≤ 210 * (O.card + 1)) ∧
      LP.length ≤ O.card + 1 ∧
      (rows.map (fun r => r.2)).sum ≤
        4 * (Q.filter (fun q => q.2.1 - q.1 = 210)).length + rows.length + 3 * O.card + 2 ∧
      (∀ q ∈ Q, ∃ m, 1 ≤ m ∧ m ≤ O.card + 1 ∧ q.2.1 = q.1 + 210 * m) ∧
      (∀ t ∈ T, ∃ r ∈ rows, t ∈ rowCells r.1 r.2 O ∧
        r.1 + 210 * (r.2 - 1) ≤ t + 210 * (O.filter (fun x => t < x)).card) := by
  obtain ⟨Q, LP, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := rows_squares rows O
  have := rowHoles_le_card rows O hrows
  exact ⟨Q, LP, T, h1, h2, h3, h4, h5, by omega, h7, h8⟩

end PowerProducts
