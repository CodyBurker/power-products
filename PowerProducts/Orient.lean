import PowerProducts.QGadget
import PowerProducts.Tiling
import PowerProducts.Holes

/-!
# Orientations of an exponent square on a gadget (M1, `research/asymptotic_proof.md` §0, §4)

A square `q = (a, b, c, d)` (`a + d = b + c`) can be put on the cells `t1, t2, t3, t4` of a tile in
8 ways. With `p = b − a` and `p' = c − a`, the defect of the gadget is `Du·u + Dv·v`
(`u = t2 − t1`, `v = t3 − t1`) where `(Du, Dv)` ranges over all of `(±p', ±p)` and `(±p, ±p')`.
`orientQ q sw su sv` is the reordered quadruple: `sw` swaps the roles of `p, p'`, and `su`, `sv`
are the signs (`true` = `+`).
-/

namespace PowerProducts

/-- Reorder a square: the 8 symmetries of the 2×2 grid. -/
def orientQ (q : ℕ × ℕ × ℕ × ℕ) (sw su sv : Bool) : ℕ × ℕ × ℕ × ℕ :=
  match q, sw, su, sv with
  | (a, b, c, d), false, false, false => (a, b, c, d)
  | (a, b, c, d), false, false, true => (b, a, d, c)
  | (a, b, c, d), false, true, false => (c, d, a, b)
  | (a, b, c, d), false, true, true => (d, c, b, a)
  | (a, b, c, d), true, false, false => (a, c, b, d)
  | (a, b, c, d), true, true, false => (b, d, a, c)
  | (a, b, c, d), true, false, true => (c, a, d, b)
  | (a, b, c, d), true, true, true => (d, b, c, a)

def sgnZ (s : Bool) : ℤ := if s then 1 else -1

theorem orientQ_spec (q : ℕ × ℕ × ℕ × ℕ) (h : IsSq q) (sw su sv : Bool) :
    IsSq (orientQ q sw su sv) ∧ (sqList (orientQ q sw su sv)).Perm (sqList q) ∧
    ((orientQ q sw su sv).2.1 : ℤ) - (orientQ q sw su sv).2.2.2 =
      sgnZ su * (if sw then (q.2.1 : ℤ) - q.1 else (q.2.2.1 : ℤ) - q.1) ∧
    ((orientQ q sw su sv).2.2.1 : ℤ) - (orientQ q sw su sv).2.2.2 =
      sgnZ sv * (if sw then (q.2.2.1 : ℤ) - q.1 else (q.2.1 : ℤ) - q.1) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [IsSq] at h
  cases sw <;> cases su <;> cases sv <;>
    simp only [orientQ, IsSq, sqList, sgnZ, ite_true, ite_false, Bool.false_eq_true] <;>
    refine ⟨by omega, ?_, by omega, by omega⟩
  · exact List.Perm.refl _
  · exact (List.Perm.swap a b [d, c]).trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))
  · exact List.perm_append_comm (l₁ := [c, d]) (l₂ := [a, b])
  · rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]; split_ifs <;> omega
  · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]; split_ifs <;> omega
  · rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]; split_ifs <;> omega
  · rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]; split_ifs <;> omega

/-- The quadruple gadget of tile `τ`, multiplier `k`, square `q`, orientation `(sw, su, sv)`. -/
def mkQG (τ : Tile) (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (sw su sv : Bool) : QG :=
  let o := orientQ q sw su sv
  ⟨τ.t1, τ.t2, τ.t3, τ.t4, k, o.1, o.2.1, o.2.2.1, o.2.2.2, false⟩

/-- The cells of a gadget `(τ, k)`. -/
def gadNums (τ : Tile) (k : ℕ) : List ℕ := τ.cells.map (fun v => V4.val v * k)

theorem mkQG_ok {τ : Tile} (hτ : V4.add τ.t1 τ.t4 = V4.add τ.t2 τ.t3) {k : ℕ} (hk : 0 < k)
    {q : ℕ × ℕ × ℕ × ℕ} (hq : IsSq q) (sw su sv : Bool) : (mkQG τ k q sw su sv).Ok := by
  have h := (orientQ_spec q hq sw su sv).1
  simp only [IsSq] at h
  exact ⟨hτ, by simp only [mkQG]; omega, hk⟩

theorem mkQG_nums (τ : Tile) (k : ℕ) (q : ℕ × ℕ × ℕ × ℕ) (hq : IsSq q) (sw su sv : Bool) :
    (mkQG τ k q sw su sv).nums.Perm (gadNums τ k ++ sqList q) := by
  have hp := (orientQ_spec q hq sw su sv).2.1
  set o := orientQ q sw su sv
  simp only [mkQG, QG.nums, gadNums, Tile.cells, List.map_cons, List.map_nil]
  refine List.Perm.trans ?_ (List.Perm.append_left _ hp)
  simp only [sqList, List.cons_append, List.nil_append]
  rw [List.perm_iff_count]; intro x; simp only [List.count_cons, List.count_nil]
  split_ifs <;> omega

/-- The defect of an oriented gadget. -/
theorem mkQG_defZ {τ : Tile} (hτ : V4.add τ.t1 τ.t4 = V4.add τ.t2 τ.t3) {k : ℕ} (hk : 0 < k)
    {q : ℕ × ℕ × ℕ × ℕ} (hq : IsSq q) (sw su sv : Bool) :
    (mkQG τ k q sw su sv).defZ =
      (sgnZ su * (if sw then (q.2.1 : ℤ) - q.1 else (q.2.2.1 : ℤ) - q.1)) •
        (V4.toZ τ.t2 - V4.toZ τ.t1) +
      (sgnZ sv * (if sw then (q.2.2.1 : ℤ) - q.1 else (q.2.1 : ℤ) - q.1)) •
        (V4.toZ τ.t3 - V4.toZ τ.t1) := by
  obtain ⟨-, -, h1, h2⟩ := orientQ_spec q hq sw su sv
  rw [QG.defZ_eq _ (mkQG_ok hτ hk hq sw su sv)]
  simp only [mkQG, ite_false, Bool.false_eq_true, one_smul]
  rw [h1, h2]

end PowerProducts
