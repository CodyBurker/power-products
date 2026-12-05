import PowerProducts.Orient
import PowerProducts.Signs
import PowerProducts.Complete

/-!
# The absorber (M1, `research/asymptotic_proof.md` §4, steps 3–4)

The absorber consists of gadgets of the three all-basis types `(e1, e2)`, `(d5, e1)`, `(d7, e1)`,
each with one square and a choice `sw` of which square difference goes to which direction. Given
signs for the four coefficient lists (one per basis direction) that hit the targets
`basisCoord (−R)`, the absorber gadgets have total defect `−R` (`absorb`).
-/

namespace PowerProducts

/-- An absorber entry: tile, multiplier, square, and the swap choice. -/
structure WE where
  τ : Tile
  k : ℕ
  q : ℕ × ℕ × ℕ × ℕ
  sw : Bool

/-- Coefficient on the `u` direction, and on the `v` direction. -/
def WE.cu (e : WE) : ℕ := if e.sw then e.q.2.1 - e.q.1 else e.q.2.2.1 - e.q.1
def WE.cv (e : WE) : ℕ := if e.sw then e.q.2.2.1 - e.q.1 else e.q.2.1 - e.q.1

/-- Side conditions of an entry. -/
def WE.Ok (e : WE) : Prop :=
  V4.add e.τ.t1 e.τ.t4 = V4.add e.τ.t2 e.τ.t3 ∧ 0 < e.k ∧ IsSq e.q ∧ e.q.1 ≤ e.q.2.1 ∧
    e.q.1 ≤ e.q.2.2.1

/-- Type check: the two directions of the entry's tile. -/
def WE.HasType (e : WE) (U V : Fin 4 → ℤ) : Prop :=
  V4.toZ e.τ.t2 - V4.toZ e.τ.t1 = U ∧ V4.toZ e.τ.t3 - V4.toZ e.τ.t1 = V

/-- The gadgets of a list of entries with sign lists for `u` and `v`. -/
def buildW : List WE → List Bool → List Bool → List QG
  | e :: es, a :: as, b :: bs => mkQG e.τ e.k e.q e.sw a b :: buildW es as bs
  | _, _, _ => []

theorem buildW_spec (U V : Fin 4 → ℤ) :
    ∀ (es : List WE) (su sv : List Bool), su.length = es.length → sv.length = es.length →
      (∀ e ∈ es, e.Ok ∧ e.HasType U V) →
      (∀ g ∈ buildW es su sv, g.Ok) ∧
      ((buildW es su sv).map QG.defZ).sum =
        sgnSum su (es.map WE.cu) • U + sgnSum sv (es.map WE.cv) • V ∧
      ((buildW es su sv).flatMap QG.nums).Perm (es.flatMap (fun e => gadNums e.τ e.k ++ sqList e.q))
  | [], su, sv, _, _, _ => by simp [buildW]
  | e :: es, [], _, h, _, _ => by simp at h
  | e :: es, _ :: _, [], _, h, _ => by simp at h
  | e :: es, a :: as, b :: bs, hu, hv, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
    obtain ⟨h1, h2, h3⟩ := buildW_spec U V es as bs hu hv (fun e' h' => he e' (List.mem_cons_of_mem _ h'))
    obtain ⟨⟨hτ, hk, hq, hq1, hq2⟩, hU, hV⟩ := he e (List.mem_cons_self ..)
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact mkQG_ok hτ hk hq _ _ _
      · exact h1 g hg
    · simp only [buildW, List.map_cons, List.sum_cons, h2, sgnSum_cons_cons]
      rw [mkQG_defZ hτ hk hq, hU, hV]
      simp only [WE.cu, WE.cv, sgnZ]
      cases e.sw <;> cases a <;> cases b <;>
        simp only [ite_true, ite_false, Bool.false_eq_true] <;>
        push_cast [Nat.cast_sub hq1, Nat.cast_sub hq2] <;> module
    · simp only [buildW, List.flatMap_cons]
      exact List.Perm.append (mkQG_nums _ _ _ hq _ _ _) h3

/-- **Absorber.** Entries of the three all-basis types, signs for the four basis coefficient lists
hitting `basisCoord (−R)`: the gadgets have total defect `−R`. -/
theorem absorb (W1 W2 W3 : List WE)
    (h1 : ∀ e ∈ W1, e.Ok ∧ e.HasType (basisVec 0) (basisVec 1))
    (h2 : ∀ e ∈ W2, e.Ok ∧ e.HasType (basisVec 2) (basisVec 0))
    (h3 : ∀ e ∈ W3, e.Ok ∧ e.HasType (basisVec 3) (basisVec 0)) (R : Fin 4 → ℤ)
    (s0 : ∃ s : List Bool, s.length = (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv).length ∧
      sgnSum s (W1.map WE.cu ++ W2.map WE.cv ++ W3.map WE.cv) = basisCoord (-R) 0)
    (s1 : ∃ s : List Bool, s.length = (W1.map WE.cv).length ∧
      sgnSum s (W1.map WE.cv) = basisCoord (-R) 1)
    (s2 : ∃ s : List Bool, s.length = (W2.map WE.cu).length ∧
      sgnSum s (W2.map WE.cu) = basisCoord (-R) 2)
    (s3 : ∃ s : List Bool, s.length = (W3.map WE.cu).length ∧
      sgnSum s (W3.map WE.cu) = basisCoord (-R) 3) :
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum + R = 0 ∧
      (gs.flatMap QG.nums).Perm ((W1 ++ W2 ++ W3).flatMap
        (fun e => gadNums e.τ e.k ++ sqList e.q)) := by
  obtain ⟨t0, ht0, e0⟩ := s0
  obtain ⟨t1, ht1, e1⟩ := s1
  obtain ⟨t2, ht2, e2⟩ := s2
  obtain ⟨t3, ht3, e3⟩ := s3
  simp only [List.length_append, List.length_map] at ht0 ht1 ht2 ht3
  -- split the `e1` signs into the three parts
  set a1 := t0.take W1.length
  set a2 := (t0.drop W1.length).take W2.length
  set a3 := (t0.drop W1.length).drop W2.length
  have la1 : a1.length = W1.length := by simp [a1]; omega
  have la2 : a2.length = W2.length := by simp [a2]; omega
  have la3 : a3.length = W3.length := by simp [a3]; omega
  have hsplit : t0 = a1 ++ a2 ++ a3 := by simp [a1, a2, a3]
  rw [hsplit] at e0
  simp only [List.append_assoc] at e0
  rw [sgnSum_append _ _ _ _ (by simp [la1]), sgnSum_append _ _ _ _ (by simp [la2])] at e0
  obtain ⟨g1, d1, p1⟩ := buildW_spec _ _ W1 a1 t1 la1 (by simpa using ht1) h1
  obtain ⟨g2, d2, p2⟩ := buildW_spec _ _ W2 t2 a2 (by simpa using ht2) la2 h2
  obtain ⟨g3, d3, p3⟩ := buildW_spec _ _ W3 t3 a3 (by simpa using ht3) la3 h3
  refine ⟨buildW W1 a1 t1 ++ buildW W2 t2 a2 ++ buildW W3 t3 a3, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    exacts [g1 g hg, g2 g hg, g3 g hg]
  · simp only [List.map_append, List.sum_append, d1, d2, d3]
    have hd := basis_decomp (-R)
    rw [Fin.sum_univ_four] at hd
    rw [← e1, ← e2, ← e3] at hd
    have : basisCoord (-R) 0 = sgnSum a1 (W1.map WE.cu) + sgnSum a2 (W2.map WE.cv) +
        sgnSum a3 (W3.map WE.cv) := by rw [← e0]; ring
    rw [this] at hd
    rw [← sub_eq_zero, sub_zero, ← neg_neg R, ← hd]
    module
  · simp only [List.flatMap_append]
    exact (p1.append p2).append p3

end PowerProducts
