import BinaryDesign.Final

/-!
# Design L: the remaining obligations, as named statements (interface, owner: main session)

`DesignL.binary_of_designLOpen` (Final.lean) needs, for every `n ≥ 4096`:
`quadSupply`, `slack` and `cover`. `cover` goes through `Cover.cover_of_surj_partition`, which
needs `len` (so column 1's length must be counted directly, NOT derived from `cover`),
`sizesMatch`, `ghost` and surjectivity.

This file fixes the statements each work package proves. Do not edit it; if a statement is wrong
or awkward, tell the main session.

* `CountSpec n`      (BinaryDesign/Count.lean)     : the exact cell count
* `IntervalsSpec n`  (BinaryDesign/Intervals.lean) : every exponent is in an atom, a coin, a run, …
* `RunCutSpec n`     (BinaryDesign/RunCut.lean)    : every element of a run is in a quad or the junk
* `designL_open_of_specs` (BinaryDesign/Glue.lean) : the three specs give `DesignLOpen n`
-/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- the exponents of a list of groups -/
def gExps (gs : List SignedGroup) : List ℕ := gs.flatMap (·.map Prod.fst)

/-- `x` lies in the run `r = (lo, hi, d)` -/
def InRun (r : ℕ × ℕ × ℕ) (x : ℕ) : Prop := r.1 ≤ x ∧ x ≤ r.2.1 ∧ (x - r.1) % r.2.2 = 0

/-- the exponent set of the binary design (as in `Cover.cover_of_surj_partition`), without the
square `p²` when the gadget is used -/
def IsExp (n x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ 2 * n ∧
    ((x % 2 = 1 ∧ n < 2 * x) ∨ (x % 4 = 2 ∧ n < x) ∨ (n % 4 = 2 ∧ x = 1)) ∧
    ¬ (n % 4 = 1 ∧ x = pD n * pD n)

/-- **Count** (PROOF.md Lemma 3): the 4-groups not needed by the columns `k ≥ 3`, together with
the raw junk, fill column 1 exactly. Gives `quadSupply`, `slack` and `len` for column 1. -/
def CountSpec (n : ℕ) : Prop :=
  qNeed n ≤ (allq n).length ∧
    start1 n + (junkRaw n).length + 4 * ((allq n).length - qNeed n) = colLen n 1

/-- **Intervals** (PROOF.md Lemma 2): every exponent lies in an atom, a coin, a free run, or is
the hole, the junk `1` (`n ≡ 2 mod 4`) or a gadget exponent (`n ≡ 1 mod 4`). -/
def IntervalsSpec (n : ℕ) : Prop :=
  ∀ x, IsExp n x →
    x ∈ gExps (atoms n false) ∨ x ∈ gExps (coins n) ∨ (∃ r ∈ runs n, InRun r x) ∨
      x = hole n ∨ (n % 4 = 2 ∧ x = 1) ∨ (n % 4 = 1 ∧ (x = eD n ∨ x = 2 * eD n))

/-- **RunCut**: every element of a free run lies in a block quad, a loose quad or the raw junk. -/
def RunCutSpec (n : ℕ) : Prop :=
  ∀ r ∈ runs n, ∀ x, InRun r x →
    x ∈ gExps (quads n) ∨ x ∈ gExps (looses n) ∨ x ∈ junkRaw n

end PowerProducts.DesignL
