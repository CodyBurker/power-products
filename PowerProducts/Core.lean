import PowerProducts.Design

/-!
# The cores (Lemma 0 of `research/scratch/AUDIT_proof.md`, GAP 3)

For each `n mod 4` the construction uses a fixed balanced block, the *core*
(`data/tilings/cores.json`). Its bases are the cells of the first `t` tiles (all ≤ 20), and its
exponents are either small constants or the top numbers `N − d`, `d < j`, with `N = 2n`.
`core_balanced`: each core is balanced for every `N ≥ 20` (identically in `N`).
-/

namespace PowerProducts

/-- One core pair: the base `val v` and the exponent `N − d` (if `top`) or `d`. -/
structure CoreEntry where
  v : V4
  top : Bool
  d : ℕ

def CoreEntry.exp (N : ℕ) (c : CoreEntry) : ℕ := if c.top then N - c.d else c.d

def CoreEntry.pair (N : ℕ) (c : CoreEntry) : ℕ × ℕ := (V4.val c.v, c.exp N)

/-- Left side of the core for `n ≡ r (mod 4)`. -/
def coreL : ℕ → List CoreEntry
  | 0 => [⟨(3, 0, 0, 0), false, 5⟩]
  | 1 => [⟨(0, 0, 1, 0), false, 14⟩, ⟨(1, 1, 0, 0), false, 3⟩, ⟨(3, 0, 0, 0), true, 2⟩,
          ⟨(0, 2, 0, 0), true, 9⟩, ⟨(0, 1, 1, 0), true, 7⟩, ⟨(4, 0, 0, 0), true, 3⟩]
  | 2 => [⟨(2, 0, 0, 0), false, 9⟩, ⟨(1, 2, 0, 0), false, 7⟩]
  | _ => [⟨(0, 1, 0, 0), true, 2⟩, ⟨(0, 0, 1, 0), true, 5⟩, ⟨(1, 1, 0, 0), false, 7⟩,
          ⟨(3, 0, 0, 0), true, 4⟩, ⟨(0, 1, 1, 0), false, 4⟩, ⟨(1, 2, 0, 0), false, 14⟩]

/-- Right side of the core for `n ≡ r (mod 4)`. -/
def coreR : ℕ → List CoreEntry
  | 0 => [⟨(0, 0, 0, 0), false, 10⟩, ⟨(1, 0, 0, 0), false, 3⟩, ⟨(2, 0, 0, 0), false, 6⟩]
  | 1 => [⟨(0, 0, 0, 0), true, 5⟩, ⟨(1, 0, 0, 0), true, 1⟩, ⟨(2, 0, 0, 0), true, 4⟩,
          ⟨(1, 0, 1, 0), true, 0⟩, ⟨(2, 1, 0, 0), true, 6⟩, ⟨(1, 2, 0, 0), true, 8⟩,
          ⟨(2, 0, 1, 0), false, 7⟩]
  | 2 => [⟨(0, 0, 0, 0), false, 6⟩, ⟨(1, 0, 0, 0), false, 10⟩, ⟨(0, 1, 0, 0), false, 14⟩,
          ⟨(3, 0, 0, 0), false, 5⟩]
  | _ => [⟨(0, 0, 0, 0), true, 0⟩, ⟨(1, 0, 0, 0), false, 16⟩, ⟨(0, 2, 0, 0), false, 20⟩,
          ⟨(1, 0, 1, 0), true, 1⟩, ⟨(2, 1, 0, 0), true, 3⟩]

/-- Number of fixed tiles used by the core, and number of top exponents. -/
def coreT : ℕ → ℕ
  | 0 => 2 | 1 => 4 | 2 => 3 | _ => 4

def coreJ : ℕ → ℕ
  | 0 => 0 | 1 => 10 | 2 => 0 | _ => 6

theorem prodPow_core (N : ℕ) (l : List CoreEntry) :
    prodPow (l.map (CoreEntry.pair N)) =
      V4.val (V4.sum (l.map (fun c => V4.smul (c.exp N) c.v))) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, V4.sum, V4.val_add, V4.val_smul]
    rw [← ih, show CoreEntry.pair N c :: l.map (CoreEntry.pair N) =
      [CoreEntry.pair N c] ++ l.map (CoreEntry.pair N) from rfl, prodPow_append, prodPow_singleton]
    rfl

/-- **Lemma 0.** Every core is balanced, for every `N ≥ 20`. -/
theorem core_balanced (r N : ℕ) (hN : 20 ≤ N) :
    prodPow ((coreL r).map (CoreEntry.pair N)) = prodPow ((coreR r).map (CoreEntry.pair N)) := by
  rw [prodPow_core, prodPow_core]
  congr 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 20 := ⟨N - 20, by omega⟩
  match r with
  | 0 => simp [coreL, coreR, CoreEntry.exp, V4.sum, V4.add, V4.smul, V4.zero]
  | 1 => simp [coreL, coreR, CoreEntry.exp, V4.sum, V4.add, V4.smul, V4.zero]; omega
  | 2 => simp [coreL, coreR, CoreEntry.exp, V4.sum, V4.add, V4.smul, V4.zero]
  | r + 3 =>
    simp [coreL, coreR, CoreEntry.exp, V4.sum, V4.add, V4.smul, V4.zero]; omega

end PowerProducts
