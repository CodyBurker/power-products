import PowerProducts.Square
import PowerProducts.Basic
import PowerProducts.CubeCert

/-!
# Designs: from gadgets with defects to a `Solution n` (WP1 of `research/plan_full_lean.md`)

A *design item* is a pair of lists of pairs `(lhs, rhs)` with a 7-smooth *defect*, recorded as
two exponent vectors `dl dr ∈ ℕ⁴` over the primes 2, 3, 5, 7:

  `prodPow lhs * smooth dl = prodPow rhs * smooth dr`.

A list of valid items whose pairs use every number of `1..2n` exactly once, and whose defects
add up to the same vector on both sides, is a solution (`solution_of_items`). Square gadgets
(`SqGadget`: a tile of 7-smooth numbers times a multiplier `k`, an additive exponent square,
a side flip) are valid items (`SqGadget.valid`), and so is any balanced block such as a core
(defect `0`). This is the reduction (§1) of `research/proof_draft.md` in checkable form: it is
used both by the general theorem and by per-`n` certificates.
-/

namespace PowerProducts

/-- Exponent vectors over the primes 2, 3, 5, 7. -/
abbrev V4 := ℕ × ℕ × ℕ × ℕ

namespace V4

def add (v w : V4) : V4 := (v.1 + w.1, v.2.1 + w.2.1, v.2.2.1 + w.2.2.1, v.2.2.2 + w.2.2.2)

def smul (m : ℕ) (v : V4) : V4 := (m * v.1, m * v.2.1, m * v.2.2.1, m * v.2.2.2)

def zero : V4 := (0, 0, 0, 0)

/-- The 7-smooth number with exponent vector `v`. -/
def val (v : V4) : ℕ := 2 ^ v.1 * 3 ^ v.2.1 * 5 ^ v.2.2.1 * 7 ^ v.2.2.2

theorem val_add (v w : V4) : val (add v w) = val v * val w := by
  simp only [val, add, pow_add]; ring

theorem val_smul (m : ℕ) (v : V4) : val (smul m v) = val v ^ m := by
  simp only [val, smul, pow_mul, mul_pow]
  ring

theorem val_zero : val zero = 1 := rfl

theorem val_pos (v : V4) : 0 < val v := by
  simp only [val]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

/-- Sum of a list of vectors. -/
def sum : List V4 → V4
  | [] => zero
  | v :: l => add v (sum l)

theorem val_sum (l : List V4) : val (sum l) = (l.map val).prod := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sum, val_add, ih]

end V4

/-- A design item: two lists of pairs and a smooth defect on each side. -/
structure Item where
  lhs : List (ℕ × ℕ)
  rhs : List (ℕ × ℕ)
  dl : V4
  dr : V4

/-- Validity: `prodPow lhs · 2^…(dl) = prodPow rhs · 2^…(dr)`. -/
def Item.Valid (i : Item) : Prop := prodPow i.lhs * V4.val i.dl = prodPow i.rhs * V4.val i.dr

/-- The defects of a list of valid items multiply. -/
theorem items_defect (items : List Item) (hv : ∀ i ∈ items, i.Valid) :
    prodPow (items.flatMap Item.lhs) * V4.val (V4.sum (items.map Item.dl)) =
      prodPow (items.flatMap Item.rhs) * V4.val (V4.sum (items.map Item.dr)) := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    simp only [List.flatMap_cons, List.map_cons, V4.sum, V4.val_add]
    have h1 := hv i List.mem_cons_self
    have h2 := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
    rw [prodPow_append, prodPow_append]
    unfold Item.Valid at h1
    calc prodPow i.lhs * prodPow (items.flatMap Item.lhs) *
          (V4.val i.dl * V4.val (V4.sum (items.map Item.dl)))
        = (prodPow i.lhs * V4.val i.dl) *
          (prodPow (items.flatMap Item.lhs) * V4.val (V4.sum (items.map Item.dl))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = (prodPow i.rhs * V4.val i.dr) *
          (prodPow (items.flatMap Item.rhs) * V4.val (V4.sum (items.map Item.dr))) := by
        rw [h1, h2]
      _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- A list of valid items with equal total defects is balanced. -/
theorem balanced_of_items (items : List Item) (hv : ∀ i ∈ items, i.Valid)
    (hbal : V4.sum (items.map Item.dl) = V4.sum (items.map Item.dr)) :
    prodPow (items.flatMap Item.lhs) = prodPow (items.flatMap Item.rhs) := by
  have key := items_defect items hv
  rw [hbal] at key
  exact balanced_of_defect (V4.val_pos _) key

/-- **Design ⇒ solution.** -/
theorem solution_of_items (n : ℕ) (items : List Item) (hv : ∀ i ∈ items, i.Valid)
    (hbal : V4.sum (items.map Item.dl) = V4.sum (items.map Item.dr))
    (hperm : isPermOfRange (flattenPairs (items.flatMap Item.lhs ++ items.flatMap Item.rhs))
      (2 * n) = true) : Nonempty (Solution n) :=
  ⟨{ lhs := items.flatMap Item.lhs, rhs := items.flatMap Item.rhs, valid := hperm,
     eqProd := balanced_of_items items hv hbal }⟩

/-! ## Square gadgets -/

/-- A square gadget: tile exponent vectors `t1 + t4 = t2 + t3` (cells `val tᵢ · k`), exponent
square `e, e + p, e + q, e + p + q`, and a side flip. Unflipped: cells 1, 4 left, 2, 3 right. -/
structure SqGadget where
  t1 : V4
  t2 : V4
  t3 : V4
  t4 : V4
  k : ℕ
  e : ℕ
  p : ℕ
  q : ℕ
  flip : Bool

namespace SqGadget

def cellsA (g : SqGadget) : List (ℕ × ℕ) :=
  [(V4.val g.t1 * g.k, g.e), (V4.val g.t4 * g.k, g.e + g.p + g.q)]

def cellsB (g : SqGadget) : List (ℕ × ℕ) :=
  [(V4.val g.t2 * g.k, g.e + g.p), (V4.val g.t3 * g.k, g.e + g.q)]

/-- Defect on the side of cells 1, 4: `p·t2 + q·t3`; on the side of cells 2, 3: `(p+q)·t4`. -/
def defA (g : SqGadget) : V4 := V4.add (V4.smul g.p g.t2) (V4.smul g.q g.t3)

def defB (g : SqGadget) : V4 := V4.smul (g.p + g.q) g.t4

def toItem (g : SqGadget) : Item :=
  if g.flip then ⟨g.cellsB, g.cellsA, defB g, defA g⟩ else ⟨g.cellsA, g.cellsB, defA g, defB g⟩

/-- The tile relation as a decidable condition. -/
def TileOK (g : SqGadget) : Prop := V4.add g.t1 g.t4 = V4.add g.t2 g.t3

theorem validA (g : SqGadget) (ht : g.TileOK) (hk : 0 < g.k) :
    prodPow g.cellsA * V4.val (defA g) = prodPow g.cellsB * V4.val (defB g) := by
  have hrel : V4.val g.t1 * g.k * (V4.val g.t4 * g.k) =
      V4.val g.t2 * g.k * (V4.val g.t3 * g.k) := by
    have := congrArg V4.val ht
    rw [V4.val_add, V4.val_add] at this
    calc V4.val g.t1 * g.k * (V4.val g.t4 * g.k) = (V4.val g.t1 * V4.val g.t4) * (g.k * g.k) := by
          ring
      _ = (V4.val g.t2 * V4.val g.t3) * (g.k * g.k) := by rw [this]
      _ = _ := by ring
  have hsq := square_defect _ _ _ _ g.e g.p g.q hrel
  have hkpos : 0 < g.k ^ (g.p + g.q) := Nat.pow_pos hk
  apply Nat.eq_of_mul_eq_mul_right hkpos
  simp only [cellsA, cellsB, defA, defB, V4.val_add, V4.val_smul] at hsq ⊢
  calc prodPow [(V4.val g.t1 * g.k, g.e), (V4.val g.t4 * g.k, g.e + g.p + g.q)] *
        (V4.val g.t2 ^ g.p * V4.val g.t3 ^ g.q) * g.k ^ (g.p + g.q)
      = prodPow [(V4.val g.t1 * g.k, g.e), (V4.val g.t4 * g.k, g.e + g.p + g.q)] *
        ((V4.val g.t2 * g.k) ^ g.p * (V4.val g.t3 * g.k) ^ g.q) := by
          rw [mul_pow, mul_pow, pow_add]; ring
    _ = prodPow [(V4.val g.t2 * g.k, g.e + g.p), (V4.val g.t3 * g.k, g.e + g.q)] *
        (V4.val g.t4 * g.k) ^ (g.p + g.q) := hsq
    _ = _ := by rw [mul_pow]; ring

theorem valid (g : SqGadget) (ht : g.TileOK) (hk : 0 < g.k) : g.toItem.Valid := by
  unfold toItem Item.Valid
  have h := validA g ht hk
  split_ifs
  · exact h.symm
  · exact h

end SqGadget

/-- A balanced block (e.g. a core): an item with zero defect. -/
def balancedItem (lhs rhs : List (ℕ × ℕ)) : Item := ⟨lhs, rhs, V4.zero, V4.zero⟩

theorem balancedItem_valid {lhs rhs : List (ℕ × ℕ)} (h : prodPow lhs = prodPow rhs) :
    (balancedItem lhs rhs).Valid := by
  simp [balancedItem, Item.Valid, V4.val_zero, h]

/-! ## Certificates -/

/-- Decidable gadget check: the tile relation and a positive multiplier. -/
def SqGadget.check (g : SqGadget) : Bool :=
  decide (V4.add g.t1 g.t4 = V4.add g.t2 g.t3) && decide (0 < g.k)

theorem SqGadget.valid_of_check {g : SqGadget} (h : g.check = true) : g.toItem.Valid := by
  simp only [SqGadget.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact g.valid h.1 h.2

/-- A square-design certificate: a balanced block (the core) and a list of square gadgets.
The hypotheses are all decidable, so a certificate is checked by `decide +kernel`. -/
theorem solution_of_sqCert (n : ℕ) (cl cr : List (ℕ × ℕ)) (gs : List SqGadget)
    (hcore : prodPow cl = prodPow cr) (hg : gs.all SqGadget.check = true)
    (hbal : V4.sum ((gs.map SqGadget.toItem).map Item.dl) =
      V4.sum ((gs.map SqGadget.toItem).map Item.dr))
    (hperm : fastPermCheck (flattenPairs ((balancedItem cl cr :: gs.map SqGadget.toItem).flatMap
      Item.lhs ++ (balancedItem cl cr :: gs.map SqGadget.toItem).flatMap Item.rhs)) (2 * n) = true) :
    Nonempty (Solution n) := by
  refine solution_of_items n (balancedItem cl cr :: gs.map SqGadget.toItem) ?_ ?_
    (isPermOfRange_of_fastPermCheck hperm)
  · intro i hi
    simp only [List.mem_cons, List.mem_map] at hi
    rcases hi with rfl | ⟨g, hgm, rfl⟩
    · exact balancedItem_valid hcore
    · exact SqGadget.valid_of_check (List.all_eq_true.1 hg g hgm)
  · simp only [List.map_cons, V4.sum, balancedItem]
    rw [hbal]

end PowerProducts
