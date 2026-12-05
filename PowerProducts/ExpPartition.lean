import PowerProducts.RunChunks
import PowerProducts.NearRough
import PowerProducts.RoughRows
import PowerProducts.TopInterval
import PowerProducts.AbsorbAll

/-!
# The exponent-side partition (Lemma E, construction M1; `research/asymptotic_proof.md` §3)

The exponent list `expList A N j Del Add` (the non-base class numbers below `A` minus `Del`,
plus `Add`, plus the interval `(A, N − j]` minus `Del`) is partitioned into *regular* squares
`Qreg` (chunk squares of the classes `s > 1` and blocks of the top interval) and *irregular*
squares `Qirr` (row squares of the rough class and the non-block squares of the top interval).
Main result: `exp_partition`.
-/

namespace PowerProducts

open scoped List

/-! ### Rows: `rows_squares` with the leftover-pair differences -/

/-- `rows_squares` plus: every leftover pair has difference `210 m`, `m ≥ 1`. -/
theorem rows_squares' (rows : List (ℕ × ℕ)) (O : Finset ℕ) :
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
      (∀ q ∈ Q, ∃ m, 1 ≤ m ∧ m ≤ O.card + 1 ∧ q.2.1 = q.1 + 210 * m) ∧
      (∀ t ∈ T, ∃ r ∈ rows, t ∈ rowCells r.1 r.2 O ∧
        r.1 + 210 * (r.2 - 1) ≤ t + 210 * (O.filter (fun x => t < x)).card) ∧
      (∀ p ∈ LP, ∃ m, 1 ≤ m ∧ p.2 = p.1 + 210 * m) := by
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
    ?_, ?_, rows_T_length rows O, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro p hp
    obtain ⟨-, m, hm1, hm2, -⟩ := hPall p (hmemL p hp)
    exact ⟨m, hm1, hm2⟩

/-- For rows in distinct residue classes mod 210. -/
theorem rows_squares_disjoint' (rows : List (ℕ × ℕ)) (O : Finset ℕ)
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
      (∀ t ∈ T, ∃ r ∈ rows, t ∈ rowCells r.1 r.2 O ∧
        r.1 + 210 * (r.2 - 1) ≤ t + 210 * (O.filter (fun x => t < x)).card) ∧
      (∀ p ∈ LP, ∃ m, 1 ≤ m ∧ p.2 = p.1 + 210 * m) := by
  obtain ⟨Q, LP, T, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := rows_squares' rows O
  have := rowHoles_le_card rows O hrows
  exact ⟨Q, LP, T, h1, h2, h3, h4, h5, by omega, h8, h9⟩

/-! ### Definitions -/

/-- The exponent list: class numbers minus `Del`, plus `Add`, plus `(A, N − j]` minus `Del`. -/
noncomputable def expList (A N j : ℕ) (Del Add : List ℕ) : List ℕ :=
  ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
    ((List.range' (A + 1) (N - j - A)).filter (fun x => x ∉ Del))

/-- The regular shapes: blocks `(1, 2)` and chunk shapes `(s·g, 210 s)`. -/
noncomputable def shapeSet (A : ℕ) : Finset (ℤ × ℤ) :=
  insert (1, 2) (((smoothList A).toFinset ×ˢ ({2, 4, 6, 8, 10} : Finset ℕ)).image
    (fun p => ((p.1 : ℤ) * p.2, 210 * (p.1 : ℤ))))

theorem shapeSet_card (A : ℕ) : (shapeSet A).card ≤ 5 * (Nat.log 2 A + 1) ^ 4 + 1 := by
  unfold shapeSet
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_image_le
    (s := (smoothList A).toFinset ×ˢ ({2, 4, 6, 8, 10} : Finset ℕ))
    (f := fun p : ℕ × ℕ => ((p.1 : ℤ) * p.2, 210 * (p.1 : ℤ)))
  rw [Finset.card_product] at h1
  have h2 := List.toFinset_card_le (smoothList A)
  have h3 := smoothList_length A
  have h4 : ({2, 4, 6, 8, 10} : Finset ℕ).card = 5 := by decide
  rw [h4] at h1
  omega

/-- Normal form of a square: the least element first. -/
def normQ (q : Quad) : Quad :=
  if q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2.1 then q
  else if q.2.2.2 ≤ q.2.1 ∧ q.2.2.2 ≤ q.2.2.1 then (q.2.2.2, q.2.1, q.2.2.1, q.1)
  else if q.2.1 ≤ q.2.2.1 then (q.2.1, q.1, q.2.2.2, q.2.2.1)
  else (q.2.2.1, q.1, q.2.2.2, q.2.1)

theorem normQ_perm (q : Quad) : (sqList (normQ q)).Perm (sqList q) := by
  obtain ⟨a, b, c, d⟩ := q
  unfold normQ
  simp only [sqList]
  split_ifs
  · exact List.Perm.refl _
  · rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.cons_coe, Multiset.coe_nil]
    rw [Multiset.cons_swap c a, Multiset.cons_swap b a, Multiset.cons_swap d a,
      Multiset.cons_swap d b, Multiset.cons_swap d c]
  · exact (List.Perm.swap a b [d, c]).trans ((List.Perm.swap c d []).cons b |>.cons a)
  · rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.cons_coe, Multiset.coe_nil]
    rw [Multiset.cons_swap c a, Multiset.cons_swap d b, Multiset.cons_swap c b]

theorem normQ_normSq {q : Quad} (hq : IsSq q) : NormSq (normQ q) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [IsSq] at hq
  unfold normQ
  split_ifs <;> simp only [NormSq, IsSq] at * <;> omega

theorem map_normQ_perm (L : List Quad) : ((L.map normQ).flatMap sqList).Perm (L.flatMap sqList) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact (normQ_perm q).append ih

theorem length_flat_sq (L : List Quad) : (L.flatMap sqList).length = 4 * L.length := by
  induction L with
  | nil => simp
  | cons q L ih => simp [List.flatMap_cons, ih, sqList]; ring

theorem length_flat_pair (L : List (ℕ × ℕ)) : (L.flatMap pairList).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons q L ih => simp [List.flatMap_cons, ih, pairList]; ring

theorem pairList_eq : (fun p : ℕ × ℕ => [p.1, p.2]) = pairList := rfl

/-! ### The rough class -/

theorem rough_one : rough 1 = 1 :=
  (sv_rough_of_eq (Nat.coprime_one_left 210) (by decide : 1 = V4.val (0, 0, 0, 0) * 1)).2

theorem tile_one_t4 : V4.val (tileOf (sv 1)).t4 = 6 := by
  rw [(sv_rough_of_eq (Nat.coprime_one_left 210) (by decide : 1 = V4.val (0, 0, 0, 0) * 1)).1]
  decide

theorem classLo_one (A : ℕ) : classLo A 1 = roughCount (A / 6) := by
  rw [classLo, tile_one_t4]

theorem classHi_one (A : ℕ) : classHi A 1 = roughCount A := by
  rw [classHi, Nat.div_one]

theorem roughCount_of_coprime {o : ℕ} (ho : Nat.Coprime o 210) (h0 : 0 < o) :
    roughCount o = roughCount (o - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, o = k + 1 := ⟨o - 1, by omega⟩
  rw [roughCount_succ]
  simp [ho]

theorem mem_classRun_one {A o : ℕ} (hc : Nat.Coprime o 210) (h1 : A / 6 < o) (h2 : o ≤ A) :
    o ∈ classRun A 1 := by
  rw [mem_classRun]
  have e := roughCount_of_coprime hc (by omega)
  have m1 := roughCount_mono (show A / 6 ≤ o - 1 by omega)
  have m2 := roughCount_mono h2
  refine ⟨roughCount o - 1, ?_, ?_, ?_⟩
  · rw [classLo_one]; omega
  · rw [classHi_one]; omega
  · rw [one_mul, rho_of_coprime hc]

theorem class_bound {A x : ℕ} (hx : x ∈ (smoothList A).flatMap (classRun A)) :
    A / 6 < x ∧ x ≤ A := by
  obtain ⟨h1, h2, h3⟩ := mem_flatMap_classRun.1 hx
  have := cellMax_le_six (show 0 < x by omega)
  omega

theorem classRun_one_le {A x : ℕ} (hA : 1 ≤ A) (hx : x ∈ classRun A 1) : x ≤ A :=
  (class_bound (List.mem_flatMap.2 ⟨1, mem_smoothList.2 ⟨by norm_num, hA, rough_one⟩, hx⟩)).2

theorem le_rho_top {A : ℕ} (hA : 1 ≤ A) : A ≤ rho (roughCount A - 1) + 10 := by
  have h1 : 1 ≤ roughCount A := by
    have := roughCount_mono hA
    have e : roughCount 1 = 1 := by decide
    omega
  have h2 : A < rho (roughCount A) := by
    by_contra h
    push Not at h
    have := roughCount_mono h
    rw [roughCount_rho] at this
    omega
  have h3 := rho_gap (roughCount A - 1)
  rw [Nat.sub_add_cancel h1] at h3
  omega

/-! ### Step 2: chunk squares of the classes `s ≠ 1` -/

theorem chunks_all (A : ℕ) (D : Finset ℕ) : ∀ Ls : List ℕ, (∀ s ∈ Ls, s ∈ smoothList A) →
    ∃ (Q : List Quad) (L : List ℕ),
      ((Ls.flatMap (classRun A)).filter (fun x => x ∉ D)).Perm (Q.flatMap sqList ++ L) ∧
      (∀ q ∈ Q, IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ ish q ∈ shapeSet A) ∧
      L.length ≤ 95 * (D.card + 1) * Ls.length := by
  intro Ls
  induction Ls with
  | nil => intro _; exact ⟨[], [], by simp, by simp, by simp⟩
  | cons s Ls ih =>
    intro h
    obtain ⟨Q1, L1, h1, hq1, hl1⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hs := h s List.mem_cons_self
    obtain ⟨hs0, -, -⟩ := mem_smoothList.1 hs
    obtain ⟨Q0, L0, h0, hq0, hl0⟩ := run_chunks s (classLo A s) (classHi A s) hs0 D
    refine ⟨Q0 ++ Q1, L0 ++ L1, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.filter_append]
      refine (List.Perm.append h0 h1).trans ?_
      rw [← Multiset.coe_eq_coe]
      simp only [List.flatMap_append, ← Multiset.coe_add]
      abel
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨hsq, ha, hb, hc, g, hg, hd⟩ := hq0 q hq
        refine ⟨hsq, ha, hb, ?_⟩
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        refine ⟨(s, g), Finset.mem_product.2 ⟨List.mem_toFinset.2 hs, hg⟩, ?_⟩
        simp only [ish, hd, hc, Prod.mk.injEq]
        push_cast
        constructor <;> ring
      · exact hq1 q hq
    · simp only [List.length_append, List.length_cons]
      generalize 95 * (D.card + 1) = k at *
      rw [Nat.mul_succ]
      omega

/-! ### Step 4: near rough cells (`e ≤ A + 100`) -/

theorem near_rough_one' (A D e : ℕ) (forb : List ℕ)
    (hD : 6 * D ≤ 5 * A / 2) (he : A / 6 ≤ e ∧ e ≤ A + 100)
    (hcount : 35 * forb.length + 106 + 8 * 99 < 8 * D) :
    ∃ o, o ∉ forb ∧ Nat.Coprime o 210 ∧ A / 6 < o ∧ o ≤ A ∧ nearOK A D e o := by
  unfold nearOK
  by_cases hc : e + D ≤ A
  · obtain ⟨o, h1, h2, h3, h4⟩ := exists_rough_in (e + 6) (e + D) forb (by omega)
    exact ⟨o, h4, h3, by omega, by omega, by simp only [hc, ↓reduceIte]; omega⟩
  · obtain ⟨o, h1, h2, h3, h4⟩ :=
      exists_rough_in (e - D - 1) (min (e - 7) A) forb (by omega)
    exact ⟨o, h4, h3, by omega, by omega, by simp only [hc, ↓reduceIte]; omega⟩

theorem near_rough' (A D : ℕ) (forb : List ℕ) (S : List ℕ)
    (hD : 6 * D ≤ 5 * A / 2)
    (hS : ∀ e ∈ S, A / 6 ≤ e ∧ e ≤ A + 100)
    (hcount : 35 * (S.length + forb.length) + 1000 < 8 * D) :
    ∃ O : List ℕ, O.length = S.length ∧ O.Nodup ∧ (∀ o ∈ O, o ∉ forb) ∧
      (∀ o ∈ O, Nat.Coprime o 210 ∧ A / 6 < o ∧ o ≤ A) ∧
      ∀ p ∈ S.zip O, Nat.Coprime p.2 210 ∧ A / 6 < p.2 ∧ p.2 ≤ A ∧ nearOK A D p.1 p.2 := by
  induction S generalizing forb with
  | nil => exact ⟨[], rfl, List.nodup_nil, by simp, by simp, by simp⟩
  | cons e S ih =>
    simp only [List.length_cons] at hcount
    obtain ⟨o, ho, hco, hlo, hhi, hnear⟩ :=
      near_rough_one' A D e forb hD (hS e List.mem_cons_self) (by omega)
    obtain ⟨O, hlen, hnd, hforb, hall, hzip⟩ :=
      ih (o :: forb) (fun x hx => hS x (List.mem_cons_of_mem _ hx))
        (by simp only [List.length_cons]; omega)
    refine ⟨o :: O, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨fun h => hforb o h List.mem_cons_self, hnd⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ho
      · exact fun h => hforb x hx (List.mem_cons_of_mem _ h)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hco, hlo, hhi⟩
      · exact hall x hx
    · intro p hp
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hco, hlo, hhi, hnear⟩
      · exact hzip p hp

theorem zip_minmax_perm : ∀ (S O : List ℕ), S.length = O.length →
    (((S.zip O).map (fun p => (min p.1 p.2, max p.1 p.2))).flatMap pairList).Perm (S ++ O)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | e :: S, o :: O, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons]
    have ih := zip_minmax_perm S O (by simpa using h)
    have h2 : (pairList (min e o, max e o)).Perm [e, o] := by
      unfold pairList
      rcases le_total e o with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp only [min_eq_right h, max_eq_left h]
        exact List.Perm.swap _ _ _
    refine (h2.append ih).trans ?_
    simp only [List.cons_append, List.nil_append]
    exact List.Perm.cons e List.perm_middle.symm

/-! ### Step 5: rows of the rough class -/

theorem filter_split (R Del Ol : List ℕ) (hR : R.Nodup) (hOnd : Ol.Nodup)
    (hOR : ∀ o ∈ Ol, o ∈ R) (hOD : ∀ o ∈ Ol, o ∉ Del) :
    (R.filter (fun x => x ∉ Del)).Perm (R.filter (fun x => x ∉ (Ol ++ Del).toFinset) ++ Ol) := by
  have hdisj : (R.filter (fun x => x ∉ (Ol ++ Del).toFinset)).Disjoint Ol := by
    intro x hx1 hx2
    simp only [List.mem_filter, List.mem_toFinset, List.mem_append, decide_eq_true_eq] at hx1
    exact hx1.2 (Or.inl hx2)
  rw [List.perm_ext_iff_of_nodup (hR.filter _) ((hR.filter _).append hOnd hdisj)]
  intro x
  simp only [List.mem_append, List.mem_filter, List.mem_toFinset, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : x ∈ Ol
    · exact Or.inr h
    · exact Or.inl ⟨h1, by tauto⟩
  · rintro (⟨h1, h2⟩ | h)
    · exact ⟨h1, by tauto⟩
    · exact ⟨hOR x h, hOD x h⟩

theorem rows_filter (rows : List (ℕ × ℕ)) (O : Finset ℕ) :
    rows.flatMap (fun r => rowCells r.1 r.2 O) =
      (rows.flatMap (fun r => rowCells r.1 r.2 ∅)).filter (fun x => x ∉ O) := by
  rw [List.filter_flatMap]
  refine List.flatMap_congr (fun r _ => ?_)
  simp only [rowCells, List.filter_filter]
  congr 1
  funext x
  simp

theorem rows_length (rows : List (ℕ × ℕ)) :
    (rows.flatMap (fun r => rowCells r.1 r.2 ∅)).length = (rows.map (fun r => r.2)).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    simp [rowCells]

theorem rough_part (A : ℕ) (hA : 1 ≤ A) (Del Ol : List ℕ) (hOnd : Ol.Nodup)
    (hOR : ∀ o ∈ Ol, o ∈ classRun A 1) (hOD : ∀ o ∈ Ol, o ∉ Del) :
    ∃ (Q : List Quad) (LP : List (ℕ × ℕ)) (T : List ℕ),
      ((classRun A 1).filter (fun x => x ∉ Del)).Perm
        (Q.flatMap sqList ++ LP.flatMap pairList ++ T ++ Ol) ∧
      (∀ q ∈ Q, IsSq q ∧ q.1 < q.2.1 ∧ q.1 ≤ q.2.2.1) ∧
      T.length ≤ 48 ∧
      (∀ p ∈ LP, 7 ≤ p.2 - p.1 ∧ p.1 ≤ p.2 ∧
        p.2 - p.1 ≤ 210 * ((Ol ++ Del).toFinset.card + 1) ∧ p.2 ≤ A) ∧
      LP.length ≤ (Ol ++ Del).toFinset.card + 1 ∧
      classHi A 1 - classLo A 1 ≤
        4 * Q.countP (fun q => q.2.1 = q.1 + 210) + 50 + 3 * (Ol ++ Del).toFinset.card ∧
      4 * Q.length ≤ classHi A 1 - classLo A 1 ∧
      (∀ t ∈ T, t ≤ A ∧ A ≤ t + 210 * (Ol ++ Del).toFinset.card + 220) := by
  set O := (Ol ++ Del).toFinset with hOdef
  obtain ⟨rows, hrl, hmod, -, htop, hrperm⟩ := rough_run_rows (classLo A 1) (classHi A 1)
  have hR : (classRun A 1).Perm (rows.flatMap (fun r => rowCells r.1 r.2 ∅)) :=
    (classRun_one_perm A).trans hrperm
  obtain ⟨Q, LP, T, h1, h2, h3, h4, h5, h6, h8, h9⟩ := rows_squares_disjoint' rows O hmod
  have hRO : ((classRun A 1).filter (fun x => x ∉ O)).Perm
      (rows.flatMap (fun r => rowCells r.1 r.2 O)) := by
    rw [rows_filter]
    exact hR.filter _
  have hsplit := filter_split (classRun A 1) Del Ol (classRun_nodup (by norm_num)) hOnd hOR hOD
  have hmain : ((classRun A 1).filter (fun x => x ∉ Del)).Perm
      (Q.flatMap sqList ++ LP.flatMap pairList ++ T ++ Ol) :=
    hsplit.trans ((hRO.trans h1).append_right Ol)
  -- elements of the row cells are in the rough class, hence `≤ A`
  have hmemR : ∀ x ∈ Q.flatMap sqList ++ LP.flatMap pairList ++ T, x ≤ A := by
    intro x hx
    have := (hRO.trans h1).symm.subset hx
    exact classRun_one_le hA (List.mem_filter.1 this).1
  have hlenR : (classRun A 1).length = classHi A 1 - classLo A 1 := by
    simp [classRun]
  have hsum : (rows.map (fun r => r.2)).sum = classHi A 1 - classLo A 1 := by
    rw [← rows_length, ← hR.length_eq, hlenR]
  have hLQ : 4 * Q.length ≤ classHi A 1 - classLo A 1 := by
    have e1 := (hRO.trans h1).length_eq
    have e2 := List.length_filter_le (fun x => decide (x ∉ O)) (classRun A 1)
    simp only [List.length_append, length_flat_sq] at e1
    omega
  refine ⟨Q, LP, T, hmain, h2, by omega, ?_, h5, ?_, hLQ, ?_⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := h4 p hp
    obtain ⟨m, hm1, hm2⟩ := h9 p hp
    have hx : p.2 ≤ A := hmemR p.2 (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨p, hp, by simp [pairList]⟩)))
    refine ⟨?_, by omega, hp2, hx⟩
    rw [hm2]
    omega
  · have h6' := h6
    rw [← List.countP_eq_length_filter,
      List.countP_congr (q := fun q : Quad => decide (q.2.1 = q.1 + 210)) ?_] at h6'
    · omega
    · intro q hq
      have := (h2 q hq).2.1
      simp only [decide_eq_true_eq]
      omega
  · intro t ht
    have htA : t ≤ A := hmemR t (List.mem_append_right _ ht)
    refine ⟨htA, ?_⟩
    obtain ⟨r, hr, htr, hle⟩ := h8 t ht
    have hc := Finset.card_filter_le O (fun x => t < x)
    have hr2 : 0 < r.2 := by
      rcases Nat.eq_zero_or_pos r.2 with h | h
      · obtain ⟨⟨j, hj, -⟩, -⟩ := mem_rowCells.1 htr
        omega
      · exact h
    have htop' := htop r hr
    rcases htop' with ⟨-, hlt⟩ | h
    · have := le_rho_top hA
      rw [classHi_one] at hlt
      have : 210 * (r.2 - 1) + 210 = 210 * r.2 := by
        rw [← Nat.mul_succ]; congr 1; omega
      have : 210 * (O.filter (fun x => t < x)).card ≤ 210 * O.card := Nat.mul_le_mul_left _ hc
      omega
    · omega

/-! ### Lemma E -/


/-- **Lemma E (exponent partition).** -/
theorem exp_partition (A N j : ℕ) (Del Add : List ℕ)
    (hA : 100 ≤ A)
    (hI : 10 ^ 7 * (Nat.log 2 A + 1) ^ 4 ≤ N - j - A)
    (hNA : N - j ≤ 2 * A + 26)
    (hDel : Del.length ≤ 4) (hAdd : Add.length ≤ 4)
    (hAddm : ∀ x ∈ Add, A ≤ 6 * x ∧ x ≤ A ∧ cellMax x = A)
    (hDelm : ∀ x ∈ Del, x ≤ A + 100)
    (hlen : (expList A N j Del Add).length % 4 = 0)
    (hodd : (expList A N j Del Add).countP (fun x => x % 2 = 1) % 2 = 0) :
    ∃ Qreg Qirr : List Quad,
      ((Qreg ++ Qirr).flatMap sqList).Perm (expList A N j Del Add) ∧
      (∀ q ∈ Qreg ++ Qirr, NormSq q) ∧
      (∀ q ∈ Qreg, ish q ∈ shapeSet A) ∧
      (shapeSet A).card ≤ 5 * (Nat.log 2 A + 1) ^ 4 + 1 ∧
      (N - j - A) / 8 - 200 ≤ Qreg.countP (fun q => decide (IsBlk q)) ∧
      Qirr.length * 4 ≤ (classHi A 1 - classLo A 1) + 20000 * (Nat.log 2 A + 1) ^ 4 ∧
      (classHi A 1 - classLo A 1) ≤
        4 * Qirr.countP (fun q => q.2.1 = q.1 + 210) + 2000 * (Nat.log 2 A + 1) ^ 4 := by
  have hshape := shapeSet_card A
  have hsl := smoothList_length A
  obtain ⟨P, hP⟩ : ∃ P, P = (Nat.log 2 A + 1) ^ 4 := ⟨_, rfl⟩
  rw [← hP] at hI hshape hsl ⊢
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  obtain ⟨I, hIdef⟩ : ∃ I, I = N - j - A := ⟨_, rfl⟩
  rw [← hIdef] at hI ⊢
  -- Step 1: the rough class and the classes `s ≠ 1`
  have h1mem : 1 ∈ smoothList A := mem_smoothList.2 ⟨by norm_num, by omega, rough_one⟩
  obtain ⟨Ls, hLs⟩ : ∃ Ls, Ls = (smoothList A).filter (fun x => x != 1) := ⟨_, rfl⟩
  have hLslen : Ls.length ≤ P := hLs ▸ (List.length_filter_le _ _).trans hsl
  have hFperm : ((smoothList A).flatMap (classRun A)).Perm
      (classRun A 1 ++ Ls.flatMap (classRun A)) := by
    have h := List.perm_cons_erase h1mem
    rw [(smoothList_spec A).1.erase_eq_filter, ← hLs] at h
    have := h.flatMap_right (classRun A)
    rwa [List.flatMap_cons] at this
  -- Step 2: chunk squares
  obtain ⟨Qc, L, hcperm, hcq, hcl⟩ := chunks_all A Del.toFinset Ls
    (fun s hs => by rw [hLs] at hs; exact (List.mem_filter.1 hs).1)
  have hDc : Del.toFinset.card ≤ 4 := (List.toFinset_card_le Del).trans hDel
  have hLlen : L.length ≤ 475 * P := by
    calc L.length ≤ 95 * (Del.toFinset.card + 1) * Ls.length := hcl
      _ ≤ 95 * 5 * P := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hLslen
      _ = 475 * P := by ring
  have hLmem : ∀ x ∈ L, A / 6 < x ∧ x ≤ A := by
    intro x hx
    have := hcperm.symm.subset (List.mem_append_right _ hx)
    obtain ⟨hx1, -⟩ := List.mem_filter.1 this
    obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.1 hx1
    rw [hLs] at hs
    exact class_bound (List.mem_flatMap.2 ⟨s, (List.mem_filter.1 hs).1, hxs⟩)
  -- Step 3: the singles
  obtain ⟨Top, hTop⟩ : ∃ l, l = (List.range' (A + 1) 100).filter (fun x => x ∉ Del) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ l, l = L ++ Add ++ Top := ⟨_, rfl⟩
  have hTopl : Top.length ≤ 100 := hTop ▸ (List.length_filter_le _ _).trans (by simp)
  have hSlen : S.length ≤ 475 * P + 104 := by
    rw [hS]; simp only [List.length_append]; omega
  have hSmem : ∀ e ∈ S, A / 6 ≤ e ∧ e ≤ A + 100 := by
    intro e he
    rw [hS] at he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · have := hLmem e he; omega
    · have := hAddm e he; omega
    · rw [hTop] at he
      simp only [List.mem_filter, List.mem_range'_1] at he
      omega
  -- Step 4: near rough cells
  obtain ⟨Ol, hOlen, hOnd, hOforb, hOall, hOzip⟩ :=
    near_rough' A (I / 8) Del S (by omega) hSmem (by omega)
  have hOR : ∀ o ∈ Ol, o ∈ classRun A 1 := fun o ho =>
    mem_classRun_one (hOall o ho).1 (hOall o ho).2.1 (hOall o ho).2.2
  -- Step 5: rows of the rough class
  obtain ⟨Qr, LP, T, hrperm, hrq, hTlen, hLP, hLPlen, hcnt, hQrlen, hT⟩ :=
    rough_part A (by omega) Del Ol hOnd hOR hOforb
  obtain ⟨c, hc⟩ : ∃ c, c = (Ol ++ Del).toFinset.card := ⟨_, rfl⟩
  rw [← hc] at hLP hLPlen hcnt hT
  have hcle : c ≤ S.length + 4 := by
    have := List.toFinset_card_le (Ol ++ Del)
    simp only [List.length_append] at this
    omega
  -- Step 6: the top interval
  obtain ⟨pZ, hpZ⟩ : ∃ l, l = (S.zip Ol).map (fun p => (min p.1 p.2, max p.1 p.2)) := ⟨_, rfl⟩
  obtain ⟨pairs, hpairs⟩ : ∃ l, l = pZ ++ LP := ⟨_, rfl⟩
  have hpZperm : (pZ.flatMap pairList).Perm (S ++ Ol) := hpZ ▸ zip_minmax_perm S Ol hOlen.symm
  have hpZlen : pZ.length = S.length := by simp [hpZ, List.length_zip, hOlen]
  have hpairslen : pairs.length ≤ 2 * S.length + 5 := by
    rw [hpairs, List.length_append]; omega
  obtain ⟨Rest, hRest⟩ : ∃ l, l = List.range' (A + 101) (N - j + 1 - (A + 101)) := ⟨_, rfl⟩
  have hrange : (List.range' (A + 1) I).filter (fun x => x ∉ Del) = Top ++ Rest := by
    rw [show I = 100 + (N - j + 1 - (A + 101)) by omega, range'_split, List.filter_append,
      hTop, hRest]
    congr 1
    rw [List.filter_eq_self]
    intro x hx
    simp only [List.mem_range'_1] at hx
    simp only [decide_eq_true_eq]
    intro hxD
    have := hDelm x hxD
    omega
  have hexp : (expList A N j Del Add : Multiset ℕ) =
      ((Qc.flatMap sqList : List ℕ) : Multiset ℕ) + (Qr.flatMap sqList : List ℕ) +
        ((Rest ++ pairs.flatMap pairList ++ T : List ℕ) : Multiset ℕ) := by
    have e1 := Multiset.coe_eq_coe.2 (hFperm.filter (fun x => decide (x ∉ Del)))
    have e2 := Multiset.coe_eq_coe.2 hcperm
    have e3 := Multiset.coe_eq_coe.2 hrperm
    have e4 := Multiset.coe_eq_coe.2 hpZperm
    have hfc : (Ls.flatMap (classRun A)).filter (fun x => x ∉ Del) =
        (Ls.flatMap (classRun A)).filter (fun x => x ∉ Del.toFinset) :=
      List.filter_congr (fun x _ => by simp)
    rw [List.filter_append, hfc] at e1
    rw [hS] at e4
    rw [expList, ← hIdef, hrange, hpairs, List.flatMap_append]
    simp only [← Multiset.coe_add] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    abel
  have hcardE := congrArg Multiset.card hexp
  simp only [Multiset.coe_card, Multiset.card_add, List.length_append, length_flat_sq,
    length_flat_pair, hRest, List.length_range'] at hcardE
  have hoddE : oddc (expList A N j Del Add) = oddc (Qc.flatMap sqList) +
      oddc (Qr.flatMap sqList) + (oddc Rest + oddc (pairs.flatMap pairList) + oddc T) := by
    have : (expList A N j Del Add : Multiset ℕ) =
        ((Qc.flatMap sqList ++ Qr.flatMap sqList ++ (Rest ++ pairs.flatMap pairList ++ T) :
          List ℕ) : Multiset ℕ) := by
      rw [hexp]; simp only [← Multiset.coe_add]
    rw [oddc_coe this]
    simp only [oddc_append]
  have ho1 := oddc_flat_even Qc (fun q hq => (hcq q hq).1)
  have ho2 := oddc_flat_even Qr (fun q hq => (hrq q hq).1)
  have hoddc : oddc (expList A N j Del Add) =
      (expList A N j Del Add).countP (fun x => x % 2 = 1) :=
    List.countP_congr (fun x _ => by simp)
  obtain ⟨Qt, hQt, hQtperm, hblk, hnb⟩ := top_interval (A + 101) (N - j)
    (I / 8 + 210 * (c + 1)) (210 * c + 400) pairs T
    (by
      intro p hp
      rw [hpairs] at hp
      rcases List.mem_append.1 hp with hp | hp
      · rw [hpZ] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨-, -, hq2, hnear⟩ := hOzip q hq
        have hq1 := hSmem q.1 (List.of_mem_zip hq).1
        unfold nearOK at hnear
        split_ifs at hnear <;> simp only <;> omega
      · obtain ⟨h1, h2, h3, h4⟩ := hLP p hp
        omega)
    (fun z hz => by have := hT z hz; omega)
    (by omega)
    (by omega)
    (by
      show (oddc (List.range' (A + 101) (N - j + 1 - (A + 101))) + oddc (pairs.flatMap pairList) +
        oddc T) % 2 = 0
      rw [← hRest]
      omega)
  have hQtperm' : (Qt.flatMap sqList).Perm (Rest ++ pairs.flatMap pairList ++ T) := by
    rw [hRest]; exact hQtperm
  refine ⟨Qc ++ Qt.filter (fun q => decide (IsBlock q)),
    Qr ++ (Qt.filter (fun q => !decide (IsBlock q))).map normQ, ?_, ?_, ?_, hshape, ?_, ?_, ?_⟩
  · rw [← Multiset.coe_eq_coe, hexp]
    have e5 := Multiset.coe_eq_coe.2 hQtperm'
    have e6 := Multiset.coe_eq_coe.2 (map_normQ_perm (Qt.filter (fun q => !decide (IsBlock q))))
    have e7 := Multiset.coe_eq_coe.2
      ((List.filter_append_perm (fun q => decide (IsBlock q)) Qt).flatMap_right sqList)
    simp only [List.flatMap_append, ← Multiset.coe_add] at e5 e6 e7 ⊢
    rw [e6, ← e5, ← e7]
    abel
  · intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_filter] at hq
    rcases hq with (hq | ⟨hq, hb⟩) | (hq | ⟨q', ⟨hq', -⟩, rfl⟩)
    · obtain ⟨h1, h2, h3, -⟩ := hcq q hq
      exact ⟨h1, by omega, by omega⟩
    · have := hQt q hq
      obtain ⟨hb1, hb2, -⟩ : IsBlock q := of_decide_eq_true hb
      exact ⟨this, by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hrq q hq
      exact ⟨h1, by omega, h3⟩
    · exact normQ_normSq (hQt q' hq')
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (hcq q hq).2.2.2
    · obtain ⟨-, hb⟩ := List.mem_filter.1 hq
      obtain ⟨hb1, hb2, -⟩ : IsBlock q := of_decide_eq_true hb
      have : ish q = (1, 2) := by
        simp only [ish, hb1, hb2, Prod.mk.injEq]
        push_cast
        constructor <;> ring
      rw [this]
      exact Finset.mem_insert_self _ _
  · rw [List.countP_append]
    have : (Qt.filter (fun q => decide (IsBlock q))).countP (fun q => decide (IsBlk q)) =
        (Qt.filter (fun q => decide (IsBlock q))).length := by
      rw [List.countP_eq_length]
      intro q hq
      obtain ⟨hq, hb⟩ := List.mem_filter.1 hq
      obtain ⟨hb1, hb2, -⟩ : IsBlock q := of_decide_eq_true hb
      exact decide_eq_true ⟨hQt q hq, hb1, hb2⟩
    omega
  · simp only [List.length_append, List.length_map]
    omega
  · rw [List.countP_append]
    omega

end PowerProducts
