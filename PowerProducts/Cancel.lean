import PowerProducts.Absorb

/-!
# Exact cancellation of gadget pairs (M1, `research/asymptotic_proof.md` §4 step 2)

Two gadgets of the same type `(u, v)` carrying two squares of the same integer shape
`(b − a, c − a)` get opposite orientations; their defects cancel exactly (`cancel_pairs`).
Also: a gadget with an arbitrary square and signs `+,+` (`plus_gadgets`, used for the singles X).
-/

namespace PowerProducts

/-- Integer shape of a quadruple. -/
def ish (q : ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ := ((q.2.1 : ℤ) - q.1, (q.2.2.1 : ℤ) - q.1)

/-- The type of a tile: its two directions `u = t2 − t1`, `v = t3 − t1`. -/
def Tile.typ (τ : Tile) : (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  (V4.toZ τ.t2 - V4.toZ τ.t1, V4.toZ τ.t3 - V4.toZ τ.t1)

/-- The tile relation. -/
def Tile.Rel (τ : Tile) : Prop := V4.add τ.t1 τ.t4 = V4.add τ.t2 τ.t3

/-- A gadget `(τ, k)` with its tile relation and `0 < k`. -/
def GOk (g : Tile × ℕ) : Prop := g.1.Rel ∧ 0 < g.2

theorem mkQG_defZ' {τ : Tile} (hτ : τ.Rel) {k : ℕ} (hk : 0 < k) {q : ℕ × ℕ × ℕ × ℕ}
    (hq : IsSq q) (su sv : Bool) :
    (mkQG τ k q false su sv).defZ = (sgnZ su * (ish q).2) • τ.typ.1 + (sgnZ sv * (ish q).1) • τ.typ.2 := by
  rw [mkQG_defZ hτ hk hq]; rfl

/-- **Pair cancellation.** -/
theorem cancel_pairs :
    ∀ (GP : List ((Tile × ℕ) × (Tile × ℕ))) (QP : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))),
      GP.length = QP.length →
      (∀ p ∈ GP, GOk p.1 ∧ GOk p.2 ∧ p.1.1.typ = p.2.1.typ) →
      (∀ p ∈ QP, IsSq p.1 ∧ IsSq p.2 ∧ ish p.1 = ish p.2) →
      ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
        (gs.flatMap QG.nums).Perm
          (GP.flatMap (fun p => gadNums p.1.1 p.1.2 ++ gadNums p.2.1 p.2.2) ++
            QP.flatMap (fun p => sqList p.1 ++ sqList p.2))
  | [], [], _, _, _ => ⟨[], by simp, by simp, by simp⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | g :: GP, q :: QP, hl, hG, hQ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨gs, hok, hsum, hperm⟩ := cancel_pairs GP QP hl (fun p hp => hG p (by simp [hp]))
      (fun p hp => hQ p (by simp [hp]))
    obtain ⟨⟨h1τ, h1k⟩, ⟨h2τ, h2k⟩, ht⟩ := hG g (by simp)
    obtain ⟨hq1, hq2, hs⟩ := hQ q (by simp)
    refine ⟨mkQG g.1.1 g.1.2 q.1 false true true :: mkQG g.2.1 g.2.2 q.2 false false false :: gs,
      ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact mkQG_ok h1τ h1k hq1 _ _ _
      · exact mkQG_ok h2τ h2k hq2 _ _ _
      · exact hok x hx
    · simp only [List.map_cons, List.sum_cons, hsum, add_zero]
      rw [mkQG_defZ' h1τ h1k hq1, mkQG_defZ' h2τ h2k hq2, ht, hs]
      simp only [sgnZ, ite_true, ite_false, Bool.false_eq_true]
      module
    · simp only [List.flatMap_cons]
      have e1 := mkQG_nums g.1.1 g.1.2 q.1 hq1 false true true
      have e2 := mkQG_nums g.2.1 g.2.2 q.2 hq2 false false false
      refine ((e1.append (e2.append hperm))).trans ?_
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add]
      abel

/-- Gadgets with a square each and signs `+, +` (orientation `sw` chosen per gadget). -/
theorem plus_gadgets :
    ∀ (X : List ((Tile × ℕ) × (ℕ × ℕ × ℕ × ℕ) × Bool)),
      (∀ x ∈ X, GOk x.1 ∧ IsSq x.2.1) →
      ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧
        (gs.map QG.defZ).sum = (X.map (fun x =>
          (if x.2.2 then (ish x.2.1).1 else (ish x.2.1).2) • x.1.1.typ.1 +
          (if x.2.2 then (ish x.2.1).2 else (ish x.2.1).1) • x.1.1.typ.2)).sum ∧
        (gs.flatMap QG.nums).Perm (X.flatMap (fun x => gadNums x.1.1 x.1.2 ++ sqList x.2.1))
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | x :: X, hX => by
    obtain ⟨gs, hok, hsum, hperm⟩ := plus_gadgets X (fun y hy => hX y (by simp [hy]))
    obtain ⟨⟨hτ, hk⟩, hq⟩ := hX x (by simp)
    refine ⟨mkQG x.1.1 x.1.2 x.2.1 x.2.2 true true :: gs, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact mkQG_ok hτ hk hq _ _ _
      · exact hok g hg
    · simp only [List.map_cons, List.sum_cons, hsum]
      rw [mkQG_defZ hτ hk hq]
      simp only [sgnZ, ite_true, one_mul, ish, Tile.typ]
    · simp only [List.flatMap_cons]
      exact (mkQG_nums _ _ _ hq _ _ _).append hperm

end PowerProducts
