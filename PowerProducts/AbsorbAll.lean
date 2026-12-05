import PowerProducts.AbsorbRich

/-!
# The absorber with singles and parity (M1, `research/asymptotic_proof.md` §4 steps 1, 3–5)

`absorb_all`: the singles X (each with a block, signs +), one odd-weight single `xs` of type
`typStar`, and three absorber families of types `(e1,e2)`, `(d5,e1)`, `(d7,e1)` that contain
enough blocks and squares with a coefficient 210, give gadgets with total defect 0.
-/

namespace PowerProducts

abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- A gadget with its square. -/
abbrev GS := (Tile × ℕ) × Quad

/-- The numbers of a gadget with its square. -/
def pnums (p : GS) : List ℕ := gadNums p.1.1 p.1.2 ++ sqList p.2

/-- A normalized square: `a` is the least entry next to `b, c`. -/
def NormSq (q : Quad) : Prop := IsSq q ∧ q.1 ≤ q.2.1 ∧ q.1 ≤ q.2.2.1

/-- A block-shaped square `(x, x+1, x+2, x+3)`. -/
def IsBlk (q : Quad) : Prop := IsSq q ∧ q.2.1 = q.1 + 1 ∧ q.2.2.1 = q.1 + 2

instance decIsBlk : DecidablePred IsBlk := fun q => by unfold IsBlk IsSq; infer_instance

def typAB1 : (Fin 4 → ℤ) × (Fin 4 → ℤ) := (basisVec 0, basisVec 1)
def typAB2 : (Fin 4 → ℤ) × (Fin 4 → ℤ) := (basisVec 2, basisVec 0)
def typAB3 : (Fin 4 → ℤ) × (Fin 4 → ℤ) := (basisVec 3, basisVec 0)
/-- The type of the tile `{21, 24, 28, 32}`; `u + v` has odd weight mod 2. -/
def typStar : (Fin 4 → ℤ) × (Fin 4 → ℤ) := (![3, 0, 0, -1], ![2, -1, 0, 0])

/-- Absorber entries from gadgets with squares and a fixed swap. -/
def mkW (ps : List GS) (sw : Bool) : List WE := ps.map (fun p => ⟨p.1.1, p.1.2, p.2, sw⟩)

theorem mkW_cu (ps : List GS) (sw : Bool) :
    (mkW ps sw).map WE.cu = ps.map (fun p => if sw then p.2.2.1 - p.2.1 else p.2.2.2.1 - p.2.1) := by
  simp [mkW, WE.cu, Function.comp_def]

theorem mkW_cv (ps : List GS) (sw : Bool) :
    (mkW ps sw).map WE.cv = ps.map (fun p => if sw then p.2.2.2.1 - p.2.1 else p.2.2.1 - p.2.1) := by
  simp [mkW, WE.cv, Function.comp_def]

theorem mkW_flat (ps : List GS) (sw : Bool) :
    (mkW ps sw).flatMap (fun e => gadNums e.τ e.k ++ sqList e.q) = ps.flatMap pnums := by
  simp [mkW, List.flatMap_map]; rfl

theorem mkW_ok {ps : List GS} {U V : Fin 4 → ℤ}
    (h : ∀ p ∈ ps, GOk p.1 ∧ p.1.1.typ = (U, V) ∧ NormSq p.2) (sw : Bool) :
    ∀ e ∈ mkW ps sw, e.Ok ∧ e.HasType U V := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  obtain ⟨⟨hτ, hk⟩, ht, hq, h1, h2⟩ := h p hp
  simp only [Tile.typ, Prod.mk.injEq] at ht
  exact ⟨⟨hτ, hk, hq, h1, h2⟩, ht.1, ht.2⟩

/-- Coordinate bound for a sum of vectors. -/
theorem abs_sum_apply_le (l : List (Fin 4 → ℤ)) (c : ℤ) (h : ∀ v ∈ l, ∀ i, |v i| ≤ c) (i : Fin 4) :
    |l.sum i| ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.sum_cons, Pi.add_apply, List.length_cons, Nat.cast_succ]
    have h1 := h v (by simp) i
    have h2 := ih (fun w hw => h w (by simp [hw]))
    calc |v i + l.sum i| ≤ |v i| + |l.sum i| := abs_add_le _ _
      _ ≤ c + c * l.length := add_le_add h1 h2
      _ = c * (l.length + 1) := by ring

theorem abs_basisCoord_le (w : Fin 4 → ℤ) (c : ℤ) (h : ∀ i, |w i| ≤ c) (b : Fin 4) :
    |basisCoord (-w) b| ≤ 3 * c := by
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2)
  have h3 := abs_le.1 (h 3)
  rw [abs_le]
  fin_cases b <;> simp [basisCoord] <;> constructor <;> linarith

end PowerProducts

namespace PowerProducts

theorem blk_ish {q : Quad} (h : IsBlk q) : ish q = (1, 2) := by
  obtain ⟨-, h1, h2⟩ := h
  simp only [ish, h1, h2, Prod.mk.injEq]; push_cast; constructor <;> ring

/-- The defect of a single with a block. -/
theorem single_bound (M : ℕ) (u v : Fin 4 → ℤ) (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M)
    (a b : ℤ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) (i : Fin 4) : |(a • u + b • v) i| ≤ 4 * M := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * u i + b * v i| ≤ |a * u i| + |b * v i| := abs_add_le _ _
    _ = |a| * |u i| + |b| * |v i| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * M + 2 * M := by
        have := hu i; have := hv i
        have := abs_nonneg (u i); have := abs_nonneg (v i)
        nlinarith [abs_nonneg a, abs_nonneg b]
    _ = 4 * M := by ring

end PowerProducts

namespace PowerProducts

/-- Defect of a single gadget with square `p.2`, signs `+,+`, swap `sw`. -/
def dX (p : GS) (sw : Bool) : Fin 4 → ℤ :=
  (if sw then (ish p.2).1 else (ish p.2).2) • p.1.1.typ.1 +
    (if sw then (ish p.2).2 else (ish p.2).1) • p.1.1.typ.2

theorem subperm_of_eq {l x y : List ℕ} (rest : Multiset ℕ)
    (h : (l : Multiset ℕ) = (x : Multiset ℕ) + y + rest) : (x ++ y).Subperm l := by
  rw [← Multiset.coe_le, ← Multiset.coe_add, h]
  exact le_add_right le_rfl

theorem cu_le {e : WE} : e.cu ≤ max e.q.2.1 e.q.2.2.1 := by
  unfold WE.cu; split_ifs <;> omega
theorem cv_le {e : WE} : e.cv ≤ max e.q.2.1 e.q.2.2.1 := by
  unfold WE.cv; split_ifs <;> omega

theorem mkW_cu_blk {ps : List GS} (h : ∀ p ∈ ps, IsBlk p.2) :
    ∀ x ∈ (mkW ps true).map WE.cu, x = 1 := by
  intro x hx
  simp only [mkW, List.map_map, List.mem_map, Function.comp_apply, WE.cu, ite_true] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨-, h1, -⟩ := h p hp; omega

theorem mkW_cv_blk {ps : List GS} (h : ∀ p ∈ ps, IsBlk p.2) :
    ∀ x ∈ (mkW ps false).map WE.cv, x = 1 := by
  intro x hx
  simp only [mkW, List.map_map, List.mem_map, Function.comp_apply, WE.cv, Bool.false_eq_true,
    ite_false] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨-, h1, -⟩ := h p hp; omega

theorem mkW_cu_210 {ps : List GS} (h : ∀ p ∈ ps, p.2.2.1 = p.2.1 + 210) :
    ∀ x ∈ (mkW ps true).map WE.cu, x = 210 := by
  intro x hx
  simp only [mkW, List.map_map, List.mem_map, Function.comp_apply, WE.cu, ite_true] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have := h p hp; omega

theorem mkW_cv_210 {ps : List GS} (h : ∀ p ∈ ps, p.2.2.1 = p.2.1 + 210) :
    ∀ x ∈ (mkW ps false).map WE.cv, x = 210 := by
  intro x hx
  simp only [mkW, List.map_map, List.mem_map, Function.comp_apply, WE.cv, Bool.false_eq_true,
    ite_false] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have := h p hp; omega

theorem mem_mkW {ps : List GS} {sw : Bool} {e : WE} (h : e ∈ mkW ps sw) :
    ∃ p ∈ ps, e.q = p.2 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact ⟨p, hp, rfl⟩

theorem blk_cu (p : GS) (h : IsBlk p.2) (f : Bool) :
    ((mkW [p] f).map WE.cu).sum = if f then 1 else 2 := by
  obtain ⟨-, h1, h2⟩ := h
  cases f <;> simp [mkW, WE.cu, h1, h2]

theorem blk_cv (p : GS) (h : IsBlk p.2) (f : Bool) :
    ((mkW [p] f).map WE.cv).sum = if f then 2 else 1 := by
  obtain ⟨-, h1, h2⟩ := h
  cases f <;> simp [mkW, WE.cv, h1, h2]

end PowerProducts

namespace PowerProducts

theorem plus_sum_bound (M : ℕ) (Y : List ((Tile × ℕ) × Quad × Bool))
    (h : ∀ y ∈ Y, IsBlk y.2.1 ∧ ∀ i, |y.1.1.typ.1 i| ≤ M ∧ |y.1.1.typ.2 i| ≤ M) (i : Fin 4) :
    |(Y.map (fun x => (if x.2.2 then (ish x.2.1).1 else (ish x.2.1).2) • x.1.1.typ.1 +
        (if x.2.2 then (ish x.2.1).2 else (ish x.2.1).1) • x.1.1.typ.2)).sum i| ≤
      (4 * M : ℤ) * Y.length := by
  have := abs_sum_apply_le (Y.map (fun x => (if x.2.2 then (ish x.2.1).1 else (ish x.2.1).2) •
      x.1.1.typ.1 + (if x.2.2 then (ish x.2.1).2 else (ish x.2.1).1) • x.1.1.typ.2)) (4 * M) ?_ i
  · simpa using this
  intro v hv j
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  obtain ⟨hb, hM⟩ := h y hy
  rw [blk_ish hb]
  exact single_bound M _ _ (fun i => (hM i).1) (fun i => (hM i).2) _ _
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) j

/-- **Absorber with singles.** -/
theorem absorb_all (N K M : ℕ) (X : List GS) (xs b1 b2 b3 : GS)
    (A1 B1 H1 H1' O1 A2 H2 O2 A3 H3 O3 : List GS)
    (hX : ∀ p ∈ xs :: X, GOk p.1 ∧ IsBlk p.2 ∧ ∀ i, |p.1.1.typ.1 i| ≤ M ∧ |p.1.1.typ.2 i| ≤ M)
    (hxs : xs.1.1.typ = typStar)
    (hW1 : ∀ p ∈ b1 :: (A1 ++ B1 ++ H1 ++ H1' ++ O1),
      GOk p.1 ∧ p.1.1.typ = typAB1 ∧ NormSq p.2 ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N)
    (hW2 : ∀ p ∈ b2 :: (A2 ++ H2 ++ O2),
      GOk p.1 ∧ p.1.1.typ = typAB2 ∧ NormSq p.2 ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N)
    (hW3 : ∀ p ∈ b3 :: (A3 ++ H3 ++ O3),
      GOk p.1 ∧ p.1.1.typ = typAB3 ∧ NormSq p.2 ∧ p.2.2.1 ≤ N ∧ p.2.2.2.1 ≤ N)
    (hb1 : IsBlk b1.2) (hb2 : IsBlk b2.2) (hb3 : IsBlk b3.2)
    (hA : ∀ p ∈ A1 ++ B1 ++ A2 ++ A3, IsBlk p.2)
    (hH : ∀ p ∈ H1 ++ H1' ++ H2 ++ H3, p.2.2.1 = p.2.1 + 210)
    (hlA1 : 210 ≤ A1.length) (hlB1 : 210 ≤ B1.length) (hlA2 : 210 ≤ A2.length)
    (hlA3 : 210 ≤ A3.length)
    (hlH1 : K ≤ H1.length) (hlH1' : K ≤ H1'.length) (hlH2 : K ≤ H2.length) (hlH3 : K ≤ H3.length)
    (hN : N ≤ 210 * K) (hM : 12 * M * (X.length + 1) ≤ 210 * K) :
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      (gs.flatMap QG.nums).Perm ((xs :: X).flatMap pnums ++
        (b1 :: (A1 ++ B1 ++ H1 ++ H1' ++ O1)).flatMap pnums ++
        (b2 :: (A2 ++ H2 ++ O2)).flatMap pnums ++ (b3 :: (A3 ++ H3 ++ O3)).flatMap pnums) := by
  -- the rest lists (independent of the flips)
  set R1 := mkW A1 true ++ mkW B1 false ++ mkW H1 true ++ mkW H1' false ++ mkW O1 false with hR1
  set R2 := mkW A2 true ++ mkW H2 true ++ mkW O2 false with hR2
  set R3 := mkW A3 true ++ mkW H3 true ++ mkW O3 false with hR3
  set R0 : Fin 4 → ℤ := (X.map (fun p => dX p false)).sum with hR0
  obtain ⟨f1, f2, f3, f4, p0, p1, p2, p3⟩ := parity_fix (basisCoord (-R0) 0) (basisCoord (-R0) 1)
    (basisCoord (-R0) 2) (basisCoord (-R0) 3)
    ((R1.map WE.cu).sum + (R2.map WE.cv).sum + (R3.map WE.cv).sum) (R1.map WE.cv).sum
    (R2.map WE.cu).sum (R3.map WE.cu).sum
  -- the singles
  set Y : List ((Tile × ℕ) × Quad × Bool) :=
    X.map (fun p => (p.1, p.2, false)) ++ [(xs.1, xs.2, f4)] with hY
  obtain ⟨gsX, okX, sumX, permX⟩ := plus_gadgets Y (by
    intro y hy
    simp only [hY, List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨p, hp, rfl⟩ | rfl
    · exact ⟨(hX p (by simp [hp])).1, (hX p (by simp [hp])).2.1.1⟩
    · exact ⟨(hX xs (by simp)).1, (hX xs (by simp)).2.1.1⟩)
  set R : Fin 4 → ℤ := R0 + dX xs f4 with hRdef
  have hsumY : (Y.map (fun x => (if x.2.2 then (ish x.2.1).1 else (ish x.2.1).2) • x.1.1.typ.1 +
      (if x.2.2 then (ish x.2.1).2 else (ish x.2.1).1) • x.1.1.typ.2)).sum = R := by
    simp only [hY, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hRdef, hR0]
    rfl
  have hRb : ∀ i, |R i| ≤ (4 * M : ℤ) * (X.length + 1) := by
    intro i
    have := plus_sum_bound M Y (by
      intro y hy
      simp only [hY, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨p, hp, rfl⟩ | rfl
      · exact (hX p (by simp [hp])).2
      · exact (hX xs (by simp)).2) i
    rw [hsumY] at this
    simpa [hY] using this
  have ht : ∀ b, |basisCoord (-R) b| ≤ 210 * K := by
    intro b
    have := abs_basisCoord_le R _ hRb b
    have hM' : ((12 * M * (X.length + 1) : ℕ) : ℤ) ≤ ((210 * K : ℕ) : ℤ) := by exact_mod_cast hM
    push_cast at hM'
    linarith
  have hd : ∀ b, basisCoord (-R) b = basisCoord (-R0) b -
      (if f4 then (![7, -4, 0, 1] : Fin 4 → ℤ) else ![8, -5, 0, 2]) b := by
    have hx := (hX xs (by simp)).2.1
    intro b
    simp only [hRdef, dX, blk_ish hx, hxs, typStar]
    cases f4 <;> fin_cases b <;> simp [basisCoord, Matrix.vecHead, Matrix.vecTail] <;> ring
  -- the absorber
  set W1 := mkW [b1] f1 ++ R1 with hW1d
  set W2 := mkW [b2] f2 ++ R2 with hW2d
  set W3 := mkW [b3] f3 ++ R3 with hW3d
  have hent1 : ∀ e ∈ W1, e.q.2.1 ≤ N ∧ e.q.2.2.1 ≤ N := by
    intro e he
    obtain ⟨p, hp, hq⟩ : ∃ p ∈ b1 :: (A1 ++ B1 ++ H1 ++ H1' ++ O1), e.q = p.2 := by
      simp only [hW1d, hR1, List.mem_append] at he
      rcases he with h | ((((h | h) | h) | h) | h) <;> obtain ⟨p, hp, hq⟩ := mem_mkW h <;>
        exact ⟨p, by first | (simp only [List.mem_singleton] at hp; simp [hp]) | simp [hp], hq⟩
    rw [hq]; exact ⟨(hW1 p hp).2.2.2.1, (hW1 p hp).2.2.2.2⟩
  have hent2 : ∀ e ∈ W2, e.q.2.1 ≤ N ∧ e.q.2.2.1 ≤ N := by
    intro e he
    obtain ⟨p, hp, hq⟩ : ∃ p ∈ b2 :: (A2 ++ H2 ++ O2), e.q = p.2 := by
      simp only [hW2d, hR2, List.mem_append] at he
      rcases he with h | ((h | h) | h) <;> obtain ⟨p, hp, hq⟩ := mem_mkW h <;>
        exact ⟨p, by first | (simp only [List.mem_singleton] at hp; simp [hp]) | simp [hp], hq⟩
    rw [hq]; exact ⟨(hW2 p hp).2.2.2.1, (hW2 p hp).2.2.2.2⟩
  have hent3 : ∀ e ∈ W3, e.q.2.1 ≤ N ∧ e.q.2.2.1 ≤ N := by
    intro e he
    obtain ⟨p, hp, hq⟩ : ∃ p ∈ b3 :: (A3 ++ H3 ++ O3), e.q = p.2 := by
      simp only [hW3d, hR3, List.mem_append] at he
      rcases he with h | ((h | h) | h) <;> obtain ⟨p, hp, hq⟩ := mem_mkW h <;>
        exact ⟨p, by first | (simp only [List.mem_singleton] at hp; simp [hp]) | simp [hp], hq⟩
    rw [hq]; exact ⟨(hW3 p hp).2.2.2.1, (hW3 p hp).2.2.2.2⟩
  have hcuN : ∀ W : List WE, (∀ e ∈ W, e.q.2.1 ≤ N ∧ e.q.2.2.1 ≤ N) → ∀ x ∈ W.map WE.cu, x ≤ N := by
    intro W hW x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have := hW e he; have := @cu_le e; omega
  have hcvN : ∀ W : List WE, (∀ e ∈ W, e.q.2.1 ≤ N ∧ e.q.2.2.1 ≤ N) → ∀ x ∈ W.map WE.cv, x ≤ N := by
    intro W hW x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have := hW e he; have := @cv_le e; omega
  have hAblk : ∀ p ∈ A1, IsBlk p.2 := fun p hp => hA p (by simp [hp])
  have hBblk : ∀ p ∈ B1, IsBlk p.2 := fun p hp => hA p (by simp [hp])
  have hA2blk : ∀ p ∈ A2, IsBlk p.2 := fun p hp => hA p (by simp [hp])
  have hA3blk : ∀ p ∈ A3, IsBlk p.2 := fun p hp => hA p (by simp [hp])
  have hH1 : ∀ p ∈ H1, p.2.2.1 = p.2.1 + 210 := fun p hp => hH p (by simp [hp])
  have hH1' : ∀ p ∈ H1', p.2.2.1 = p.2.1 + 210 := fun p hp => hH p (by simp [hp])
  have hH2 : ∀ p ∈ H2, p.2.2.1 = p.2.1 + 210 := fun p hp => hH p (by simp [hp])
  have hH3 : ∀ p ∈ H3, p.2.2.1 = p.2.1 + 210 := fun p hp => hH p (by simp [hp])
  have one_mem : ∀ (l : List ℕ), (∀ x ∈ l, x = 1) → 210 ≤ l.length → 1 ∈ l := by
    intro l hl hlen
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
    rwa [← hl x hx]
  -- direction 0 (e1)
  have sg0 : ∃ s : List Bool, s.length = (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv).length ∧
      sgnSum s (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv) = basisCoord (-R) 0 := by
    apply signs_of_rich _ ((mkW A1 true).map WE.cu) ((mkW H1 true).map WE.cu) N
      (subperm_of_eq (((mkW [b1] f1).map WE.cu : Multiset ℕ) + ((mkW B1 false).map WE.cu : Multiset ℕ) +
        ((mkW H1' false).map WE.cu : Multiset ℕ) + ((mkW O1 false).map WE.cu : Multiset ℕ) +
        (W2.map WE.cv : Multiset ℕ) + (W3.map WE.cv : Multiset ℕ)) (by
          simp only [hW1d, hR1, List.map_append, ← Multiset.coe_add]; abel))
      (one_mem _ (mkW_cu_blk hAblk) (by simp [mkW]; omega))
      (fun x hx => Or.inl (mkW_cu_blk hAblk x hx)) (by simp [mkW]; omega) (mkW_cu_210 hH1)
      (by
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        exacts [hcuN W1 hent1 x hx, hcvN W2 hent2 x hx, hcvN W3 hent3 x hx])
      (by simp [mkW]; omega) _
      ((ht 0).trans (by simp only [mkW, List.length_map]; push_cast; omega))
    unfold Int.ModEq
    rw [hd 0]
    simp only [hW1d, hW2d, hW3d, List.map_append, List.sum_append, blk_cu b1 hb1, blk_cv b2 hb2,
      blk_cv b3 hb3]
    push_cast
    cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> simp at p0 ⊢ <;> omega
  have sg1 : ∃ s : List Bool, s.length = (W1.map WE.cv).length ∧
      sgnSum s (W1.map WE.cv) = basisCoord (-R) 1 := by
    apply signs_of_rich _ ((mkW B1 false).map WE.cv) ((mkW H1' false).map WE.cv) N
      (subperm_of_eq (((mkW [b1] f1).map WE.cv : Multiset ℕ) + ((mkW A1 true).map WE.cv : Multiset ℕ) +
        ((mkW H1 true).map WE.cv : Multiset ℕ) + ((mkW O1 false).map WE.cv : Multiset ℕ)) (by
          simp only [hW1d, hR1, List.map_append, ← Multiset.coe_add]; abel))
      (one_mem _ (mkW_cv_blk hBblk) (by simp [mkW]; omega))
      (fun x hx => Or.inl (mkW_cv_blk hBblk x hx)) (by simp [mkW]; omega) (mkW_cv_210 hH1')
      (hcvN W1 hent1) (by simp [mkW]; omega) _
      ((ht 1).trans (by simp only [mkW, List.length_map]; push_cast; omega))
    unfold Int.ModEq
    rw [hd 1]
    simp only [hW1d, List.map_append, List.sum_append, blk_cv b1 hb1]
    push_cast
    cases f1 <;> cases f4 <;> simp at p1 ⊢ <;> omega
  have sg2 : ∃ s : List Bool, s.length = (W2.map WE.cu).length ∧
      sgnSum s (W2.map WE.cu) = basisCoord (-R) 2 := by
    apply signs_of_rich _ ((mkW A2 true).map WE.cu) ((mkW H2 true).map WE.cu) N
      (subperm_of_eq (((mkW [b2] f2).map WE.cu : Multiset ℕ) +
        ((mkW O2 false).map WE.cu : Multiset ℕ)) (by
          simp only [hW2d, hR2, List.map_append, ← Multiset.coe_add]; abel))
      (one_mem _ (mkW_cu_blk hA2blk) (by simp [mkW]; omega))
      (fun x hx => Or.inl (mkW_cu_blk hA2blk x hx)) (by simp [mkW]; omega) (mkW_cu_210 hH2)
      (hcuN W2 hent2) (by simp [mkW]; omega) _
      ((ht 2).trans (by simp only [mkW, List.length_map]; push_cast; omega))
    unfold Int.ModEq
    rw [hd 2]
    simp only [hW2d, List.map_append, List.sum_append, blk_cu b2 hb2]
    push_cast
    cases f2 <;> cases f4 <;> simp at p2 ⊢ <;> omega
  have sg3 : ∃ s : List Bool, s.length = (W3.map WE.cu).length ∧
      sgnSum s (W3.map WE.cu) = basisCoord (-R) 3 := by
    apply signs_of_rich _ ((mkW A3 true).map WE.cu) ((mkW H3 true).map WE.cu) N
      (subperm_of_eq (((mkW [b3] f3).map WE.cu : Multiset ℕ) +
        ((mkW O3 false).map WE.cu : Multiset ℕ)) (by
          simp only [hW3d, hR3, List.map_append, ← Multiset.coe_add]; abel))
      (one_mem _ (mkW_cu_blk hA3blk) (by simp [mkW]; omega))
      (fun x hx => Or.inl (mkW_cu_blk hA3blk x hx)) (by simp [mkW]; omega) (mkW_cu_210 hH3)
      (hcuN W3 hent3) (by simp [mkW]; omega) _
      ((ht 3).trans (by simp only [mkW, List.length_map]; push_cast; omega))
    unfold Int.ModEq
    rw [hd 3]
    simp only [hW3d, List.map_append, List.sum_append, blk_cu b3 hb3]
    push_cast
    cases f3 <;> cases f4 <;> simp at p3 ⊢ <;> omega
  -- types
  have ty1 : ∀ e ∈ W1, e.Ok ∧ e.HasType (basisVec 0) (basisVec 1) := by
    intro e he
    simp only [hW1d, hR1, List.mem_append] at he
    have hh : ∀ p ∈ b1 :: (A1 ++ B1 ++ H1 ++ H1' ++ O1),
        GOk p.1 ∧ p.1.1.typ = (basisVec 0, basisVec 1) ∧ NormSq p.2 :=
      fun p hp => ⟨(hW1 p hp).1, (hW1 p hp).2.1, (hW1 p hp).2.2.1⟩
    rcases he with h | ((((h | h) | h) | h) | h) <;>
      exact mkW_ok (fun p hp => hh p (by
        first | (simp only [List.mem_singleton] at hp; simp [hp]) | simp [hp])) _ e h
  have ty2 : ∀ e ∈ W2, e.Ok ∧ e.HasType (basisVec 2) (basisVec 0) := by
    intro e he
    simp only [hW2d, hR2, List.mem_append] at he
    have hh : ∀ p ∈ b2 :: (A2 ++ H2 ++ O2),
        GOk p.1 ∧ p.1.1.typ = (basisVec 2, basisVec 0) ∧ NormSq p.2 :=
      fun p hp => ⟨(hW2 p hp).1, (hW2 p hp).2.1, (hW2 p hp).2.2.1⟩
    rcases he with h | ((h | h) | h) <;>
      exact mkW_ok (fun p hp => hh p (by
        first | (simp only [List.mem_singleton] at hp; simp [hp]) | simp [hp])) _ e h
  have ty3 : ∀ e ∈ W3, e.Ok ∧ e.HasType (basisVec 3) (basisVec 0) := by
    intro e he
    simp only [hW3d, hR3, List.mem_append] at he
    have hh : ∀ p ∈ b3 :: (A3 ++ H3 ++ O3),
        GOk p.1 ∧ p.1.1.typ = (basisVec 3, basisVec 0) ∧ NormSq p.2 :=
      fun p hp => ⟨(hW3 p hp).1, (hW3 p hp).2.1, (hW3 p hp).2.2.1⟩
    rcases he with h | ((h | h) | h) <;>
      exact mkW_ok (fun p hp => hh p (by
        first | (simp only [List.mem_singleton] at hp; simp [hp]) | simp [hp])) _ e h
  obtain ⟨gsW, okW, sumW, permW⟩ := absorb W1 W2 W3 ty1 ty2 ty3 R sg0 sg1 sg2 sg3
  refine ⟨gsX ++ gsW, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with hg | hg
    exacts [okX g hg, okW g hg]
  · rw [List.map_append, List.sum_append, sumX, hsumY, add_comm]; exact sumW
  · rw [List.flatMap_append]
    refine (permX.append permW).trans ?_
    simp only [hY, hW1d, hW2d, hW3d, hR1, hR2, hR3, List.flatMap_append, mkW_flat,
      List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    have hp : pnums = fun a => gadNums a.1.1 a.1.2 ++ sqList a.2 := rfl
    simp only [hp, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← Multiset.coe_add]
    abel

end PowerProducts
