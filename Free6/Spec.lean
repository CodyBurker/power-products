import Free6.Balance
import Slide.Spec

/-!
# The proof obligations of the free-sixes variant (agent LF)

**A spec is a statement, not a result.** The specs about the board are those of the slide design,
reused verbatim (`Slide/Spec.lean`): `CountSpec n` (Lemma C3), `PackSpec n` (`huse`),
`BoardSpec n` (`hcount`) — they do not mention the sixes. The four specs below replace
`PositionSpec`, `ParitySpec`, `CoverSpec`, `BankSpec`. `Free6/Main.lean` proves

    solution_of_specs6 : PackSpec n → BoardSpec n → PositionSpec6 n → ParitySpec6 n →
      CoverSpec6 n → BankSpec6 n → Nonempty (Solution n)

and the obligations are `∀ n, n₀ ≤ n → …` with the same dependencies as in the slide design:

    CountSpec ─→ PositionSpec6 ─→ ParitySpec6 ─→ CoverSpec6
    PackSpec ───────────────────↗        (Count, Position6, Parity6) ─→ BankSpec6

Every spec is decidable (`Free6/Test.lean` evaluates all of them), except that `CoverSpec6` is
tested by sorting both sides. `n₀ = 4096` is `Slide.n₀`.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

/-! ## PositionSpec6 — the blocks are in the listed order -/

/-- **Position6** (FREE6.md §3): the inequalities that make every truncated subtraction of
`Free6/Layout.lean` honest and put the blocks of both chains in the order of the layout table.
Compared with `Slide.Position`: `r2` (`|R2| ≥ 0`) becomes `r23` (room below the window),
`r3` (`|R3| ≥ 4`) becomes `room` (room for the window in R23), `pairs` counts `F + H` pairs, and
`blocks` asks for `H` AP blocks for the sixes besides the re-cut ones. -/
structure Position6 (P : Params) : Prop where
  /-- the C-run is non-empty (so `c = |S| − m − ε − h − ι` is honest) -/
  c_pos : 1 ≤ P.c
  /-- the A-run has a triple (`i = F`, the parity switch) besides the `F` fives
  (so `a = m − ι − c` is honest) -/
  F_lt_a : P.F + 1 ≤ P.a
  /-- R23 starts below `x0`: the offset `q` of `x0 − 1` in R23 is honest -/
  r23 : r23Start P + 1 ≤ P.x0
  /-- the O-partners of the window quad (`≤ x0 + 5`) lie in R23, which ends at `bLow − 2` -/
  room : P.x0 + 7 ≤ P.bLow
  /-- R4 has non-negative length: the fives' `b + 4` block ends at `N − 1 − 2θ` at the latest -/
  r4 : P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ
  /-- `|W| − zv ≥ 2H + 2` (the same inequality as in the slide design): W holds a V-domino for the
  window quad, and `P.z`, written with the slide design's `wStart`, `wLen`, is the top of W -/
  w : 2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι
  /-- the square lies in R1 (the upper end `p² ≤ τ + 2h` follows from `p² ≤ n`) -/
  sq : P.ε = 1 → P.r1Start ≤ P.sq
  /-- there are enough pairs of difference 4 for the fives and the sixes: V-dominoes, the hole
  pair, and two per AP block (after the window quad has been cut out) -/
  pairs : P.F + P.H ≤ (pairs4 P).length + 2 * (apA P).length
  /-- there are `H` AP blocks for the sixes besides the re-cut ones -/
  blocks : recuts P + P.H ≤ (apA P).length

instance (P : Params) : Decidable (Position6 P) :=
  decidable_of_iff (1 ≤ P.c ∧ P.F + 1 ≤ P.a ∧ r23Start P + 1 ≤ P.x0 ∧ P.x0 + 7 ≤ P.bLow ∧
      P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ ∧ 2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι ∧
      (P.ε = 1 → P.r1Start ≤ P.sq) ∧ P.F + P.H ≤ (pairs4 P).length + 2 * (apA P).length ∧
      recuts P + P.H ≤ (apA P).length)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- **PositionSpec6** -/
def PositionSpec6 (n : ℕ) : Prop := Position6 (params n)

instance (n : ℕ) : Decidable (PositionSpec6 n) := by unfold PositionSpec6; infer_instance

/-! ## ParitySpec6 — every free run is even -/

/-- **Parity6** (FREE6.md Theorems F, F′): after the two slides (h), (top) every free run has an
even number of elements (R1 is odd exactly when it holds the hole), and the number of pairs —
O-dominoes, V-dominoes, the hole pair — has the parity of `F + H`, i.e. the free set has
`≡ 2(F + H) (mod 4)` elements. -/
structure Parity6 (P : Params) : Prop where
  /-- slide (h): `|R1| ≡ ε` -/
  r1 : P.r1Len % 2 = P.ε
  /-- `|R23|` even (slide (h): `|R23| = σ − 1 − 3c − ε − 2h − 2ι`) -/
  r23 : r23Len P % 2 = 0
  /-- slide (top): `|R4|` even -/
  r4 : P.r4Len % 2 = 0
  /-- `|W| − zv` even (the parity of `m` is forced by the cell count) -/
  w : wLen P % 2 = 0
  /-- `#O-dominoes + #V-dominoes + #hole pairs ≡ F + H (mod 2)`, before the window quad -/
  quads : (oDom0 P + wLen P / 2 + P.holePairs.length + P.F + P.H) % 2 = 0

instance (P : Params) : Decidable (Parity6 P) :=
  decidable_of_iff (P.r1Len % 2 = P.ε ∧ r23Len P % 2 = 0 ∧ P.r4Len % 2 = 0 ∧ wLen P % 2 = 0 ∧
      (oDom0 P + wLen P / 2 + P.holePairs.length + P.F + P.H) % 2 = 0)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- **ParitySpec6** -/
def ParitySpec6 (n : ℕ) : Prop := Parity6 (params n)

instance (n : ℕ) : Decidable (ParitySpec6 n) := by unfold ParitySpec6; infer_instance

/-! ## CoverSpec6 — `hnum` -/

/-- **CoverSpec6**: the exponents of the inventory and the cells and exponents of the pieces are
exactly the uncovered cells and the exponents of the board, each once. -/
def CoverSpec6 (n : ℕ) : Prop :=
  ((params n).pieces.flatMap Piece.cells ++
      (T3 (params n) ++ T5 (params n) ++ T6 (params n) ++ Q (params n)).flatMap
        (List.map Prod.fst) ++
      (params n).pieces.flatMap Piece.exps).Perm
    (uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n))

/-! ## BankSpec6 — the numeric inputs of the balance layer -/

/-- **BankSpec6**: the numeric hypotheses of `solution_of_free6` (`Free6/Balance.lean`): the bank
has `K ≥ 2` AP quads; the common size `κ = cB0 − cS0` of the C-triples is at most `10K`; and the
`c` C-triples add up to at least `M − 10K` (`M = 3N = 6n`). -/
def BankSpec6 (n : ℕ) : Prop :=
  2 ≤ (bank (params n)).length ∧
  |(params n).κ| ≤ 10 * ((bank (params n)).length : ℤ) ∧
  (params n).M ≤ 10 * ((bank (params n)).length : ℤ) + (params n).c * |(params n).κ|

instance (n : ℕ) : Decidable (BankSpec6 n) := by unfold BankSpec6; infer_instance

/-! ## The obligations (the theorems to prove, one per spec) -/

/-- obligation of `PositionSpec6`: from the counts -/
def PositionObl6 : Prop := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec6 n

/-- obligation of `ParitySpec6`: from the positions (honest subtractions) and the packing count -/
def ParityObl6 : Prop := ∀ n, n₀ ≤ n → PackSpec n → PositionSpec6 n → ParitySpec6 n

/-- obligation of `CoverSpec6`: from the positions and the parities -/
def CoverObl6 : Prop := ∀ n, n₀ ≤ n → PositionSpec6 n → ParitySpec6 n → CoverSpec6 n

/-- obligation of `BankSpec6`: from the counts and the positions -/
def BankObl6 : Prop :=
  ∀ n, n₀ ≤ n → CountSpec n → PositionSpec6 n → ParitySpec6 n → BankSpec6 n

end PowerProducts.Free6
