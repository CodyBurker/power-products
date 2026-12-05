import PowerProducts.Design
import Mathlib

/-!
# Quadruple gadgets and the final assembly (M1, `research/asymptotic_proof.md` §0)

A *quadruple gadget* puts the exponents `a, b, c, d` (with `a + d = b + c`) on the cells
`val tᵢ · k` of a tile `t1 + t4 = t2 + t3`: cells 1 and 4 on one side, 2 and 3 on the other.
Every orientation of an exponent square is such a quadruple, so this covers all choices of §4.

* `QG.valid`: the item is valid (the `k`-parts cancel).
* `QG.defZ_eq`: its defect in `ℤ⁴` is `±((b − d)·u + (c − d)·v)`, `u = t2 − t1`, `v = t3 − t1`.
* `solution_of_QGs`: a balanced core plus valid quadruple gadgets with total defect `0`, whose
  numbers are a permutation of `1..2n`, give a `Solution n`.
-/

namespace PowerProducts

/-- Exponent vectors as integer vectors. -/
def V4.toZ (v : V4) : Fin 4 → ℤ := ![(v.1 : ℤ), v.2.1, v.2.2.1, v.2.2.2]

theorem V4.toZ_add (v w : V4) : V4.toZ (V4.add v w) = V4.toZ v + V4.toZ w := by
  funext i; fin_cases i <;> simp [V4.toZ, V4.add]

theorem V4.toZ_smul (m : ℕ) (v : V4) : V4.toZ (V4.smul m v) = (m : ℤ) • V4.toZ v := by
  funext i; fin_cases i <;> simp [V4.toZ, V4.smul]

theorem V4.toZ_zero : V4.toZ V4.zero = 0 := by
  funext i; fin_cases i <;> simp [V4.toZ, V4.zero]

theorem V4.toZ_inj {v w : V4} (h : V4.toZ v = V4.toZ w) : v = w := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [V4.toZ] at h0 h1 h2 h3
  obtain ⟨a, b, c, d⟩ := v; obtain ⟨a', b', c', d'⟩ := w
  simp_all

theorem V4.toZ_sum (l : List V4) : V4.toZ (V4.sum l) = (l.map V4.toZ).sum := by
  induction l with
  | nil => simp [V4.sum, V4.toZ_zero]
  | cons v l ih => simp [V4.sum, V4.toZ_add, ih]

/-- A quadruple gadget. -/
structure QG where
  t1 : V4
  t2 : V4
  t3 : V4
  t4 : V4
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  flip : Bool

namespace QG

def lhs0 (g : QG) : List (ℕ × ℕ) := [(V4.val g.t1 * g.k, g.a), (V4.val g.t4 * g.k, g.d)]
def rhs0 (g : QG) : List (ℕ × ℕ) := [(V4.val g.t2 * g.k, g.b), (V4.val g.t3 * g.k, g.c)]
/-- `lhs0` is multiplied by `dl0`, `rhs0` by `dr0`. -/
def dl0 (g : QG) : V4 := V4.add (V4.smul g.b g.t2) (V4.smul g.c g.t3)
def dr0 (g : QG) : V4 := V4.add (V4.smul g.a g.t1) (V4.smul g.d g.t4)

def toItem (g : QG) : Item :=
  if g.flip then ⟨g.rhs0, g.lhs0, g.dr0, g.dl0⟩ else ⟨g.lhs0, g.rhs0, g.dl0, g.dr0⟩

/-- The side conditions: tile relation, square relation, positive multiplier. -/
def Ok (g : QG) : Prop :=
  V4.add g.t1 g.t4 = V4.add g.t2 g.t3 ∧ g.a + g.d = g.b + g.c ∧ 0 < g.k

/-- The numbers used: four cells and four exponents. -/
def nums (g : QG) : List ℕ :=
  [V4.val g.t1 * g.k, g.a, V4.val g.t4 * g.k, g.d, V4.val g.t2 * g.k, g.b, V4.val g.t3 * g.k, g.c]

/-- The defect `dl − dr` of the item, in `ℤ⁴`. -/
def defZ (g : QG) : Fin 4 → ℤ := V4.toZ g.toItem.dl - V4.toZ g.toItem.dr

theorem valid0 (g : QG) (h : g.Ok) :
    prodPow g.lhs0 * V4.val g.dl0 = prodPow g.rhs0 * V4.val g.dr0 := by
  obtain ⟨ht, hs, -⟩ := h
  have hv := congrArg V4.val ht
  rw [V4.val_add, V4.val_add] at hv
  simp only [lhs0, rhs0, dl0, dr0, prodPow, List.foldl, V4.val_add, V4.val_smul, one_mul]
  have hk : g.k ^ g.a * g.k ^ g.d = g.k ^ g.b * g.k ^ g.c := by
    rw [← pow_add, ← pow_add, hs]
  calc (V4.val g.t1 * g.k) ^ g.a * (V4.val g.t4 * g.k) ^ g.d *
        (V4.val g.t2 ^ g.b * V4.val g.t3 ^ g.c)
      = V4.val g.t1 ^ g.a * V4.val g.t4 ^ g.d * V4.val g.t2 ^ g.b * V4.val g.t3 ^ g.c *
        (g.k ^ g.a * g.k ^ g.d) := by ring
    _ = V4.val g.t1 ^ g.a * V4.val g.t4 ^ g.d * V4.val g.t2 ^ g.b * V4.val g.t3 ^ g.c *
        (g.k ^ g.b * g.k ^ g.c) := by rw [hk]
    _ = _ := by ring

theorem valid (g : QG) (h : g.Ok) : g.toItem.Valid := by
  have h0 := g.valid0 h
  unfold toItem Item.Valid
  split_ifs
  · exact h0.symm
  · exact h0

/-- The defect formula: `(b − d)·(t2 − t1) + (c − d)·(t3 − t1)`, negated when flipped. -/
theorem defZ_eq (g : QG) (h : g.Ok) :
    g.defZ = (if g.flip then -1 else 1) •
      (((g.b : ℤ) - g.d) • (V4.toZ g.t2 - V4.toZ g.t1) +
        ((g.c : ℤ) - g.d) • (V4.toZ g.t3 - V4.toZ g.t1)) := by
  obtain ⟨ht, hs, -⟩ := h
  have ht' := congrArg V4.toZ ht
  rw [V4.toZ_add, V4.toZ_add] at ht'
  have hs' : (g.a : ℤ) = g.b + g.c - g.d := by omega
  have h4 : V4.toZ g.t4 = V4.toZ g.t2 + V4.toZ g.t3 - V4.toZ g.t1 := by
    rw [← ht']; abel
  unfold defZ toItem
  split_ifs <;>
  · simp only [dl0, dr0, V4.toZ_add, V4.toZ_smul, h4, hs']
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end QG

/-- `isPermOfRange` from a permutation of `[1, …, m]`. -/
theorem isPermOfRange_of_perm {xs : List ℕ} {m : ℕ} (h : xs.Perm (List.range' 1 m)) :
    isPermOfRange xs m = true := by
  simp only [isPermOfRange, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨by rw [h.length_eq, List.length_range'], fun k hk => ?_⟩
  simpa using h.symm.subset hk

theorem list_sum_sub {α : Type*} (l : List α) (f g : α → Fin 4 → ℤ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun x => f x - g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

theorem flatMap_append_perm {α β : Type*} (gs : List α) (f g : α → List β) :
    (gs.flatMap f ++ gs.flatMap g).Perm (gs.flatMap (fun x => f x ++ g x)) := by
  induction gs with
  | nil => simp
  | cons a gs ih =>
    rw [← Multiset.coe_eq_coe] at ih ⊢
    simp only [List.flatMap_cons, ← Multiset.coe_add] at ih ⊢
    rw [← ih]
    abel

theorem QG.toItem_nums (g : QG) :
    (flattenPairs (g.toItem.lhs ++ g.toItem.rhs)).Perm g.nums := by
  unfold QG.toItem
  split_ifs
  · simp only [QG.lhs0, QG.rhs0, QG.nums, flattenPairs, List.cons_append, List.nil_append]
    -- [t2k, b, t3k, c, t1k, a, t4k, d] ~ [t1k, a, t4k, d, t2k, b, t3k, c]
    exact List.perm_append_comm (l₁ := [_, _, _, _]) (l₂ := [_, _, _, _])
  · simp [QG.lhs0, QG.rhs0, QG.nums, flattenPairs]

/-- **Assembly.** A balanced core and valid quadruple gadgets with total defect `0` whose numbers
form a permutation of `1..2n` give a solution. -/
theorem solution_of_QGs (n : ℕ) (cl cr : List (ℕ × ℕ)) (hcore : prodPow cl = prodPow cr)
    (gs : List QG) (hg : ∀ g ∈ gs, g.Ok) (hbal : (gs.map QG.defZ).sum = 0)
    (hperm : (flattenPairs (cl ++ cr) ++ gs.flatMap QG.nums).Perm (List.range' 1 (2 * n))) :
    Nonempty (Solution n) := by
  let items := balancedItem cl cr :: gs.map QG.toItem
  have hv : ∀ i ∈ items, i.Valid := by
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact balancedItem_valid hcore
    · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hi
      exact g.valid (hg g hg')
  apply solution_of_items n items hv
  · apply V4.toZ_inj
    rw [V4.toZ_sum, V4.toZ_sum]
    have : ((items.map Item.dl).map V4.toZ).sum - ((items.map Item.dr).map V4.toZ).sum =
        (gs.map QG.defZ).sum := by
      simp only [items, List.map_cons, List.map_map, List.sum_cons, balancedItem, V4.toZ_zero,
        zero_add]
      rw [list_sum_sub]
      rfl
    rw [hbal] at this
    exact sub_eq_zero.1 this
  · apply isPermOfRange_of_perm
    refine List.Perm.trans ?_ hperm
    simp only [items, List.flatMap_cons, balancedItem, flattenPairs_append, List.append_assoc]
    have h1 := flatMap_append_perm gs (fun g => flattenPairs g.toItem.lhs)
      (fun g => flattenPairs g.toItem.rhs)
    have h2 : (gs.flatMap (fun g => flattenPairs g.toItem.lhs ++ flattenPairs g.toItem.rhs)).Perm
        (gs.flatMap QG.nums) := by
      apply List.Perm.flatMap_left
      intro g _
      rw [← flattenPairs_append]
      exact g.toItem_nums
    have e1 : flattenPairs ((gs.map QG.toItem).flatMap Item.lhs) =
        gs.flatMap (fun g => flattenPairs g.toItem.lhs) := by
      simp [flattenPairs_eq_flatMap, List.flatMap_map, List.flatMap_assoc]
    have e2 : flattenPairs ((gs.map QG.toItem).flatMap Item.rhs) =
        gs.flatMap (fun g => flattenPairs g.toItem.rhs) := by
      simp [flattenPairs_eq_flatMap, List.flatMap_map, List.flatMap_assoc]
    rw [e1, e2]
    rw [← Multiset.coe_eq_coe] at h1 h2 ⊢
    simp only [← Multiset.coe_add] at h1 h2 ⊢
    rw [← h2, ← h1]
    abel

end PowerProducts
