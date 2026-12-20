import Slide.Balance

/-!
# The proof obligations of the slide design (agent LA)

**A spec is a statement, not a result.** Each `XSpec n` below is a `Prop` about the executable
construction of `Slide/Layout.lean` (`params n`, `start n`, `use n`). `Slide/Main.lean` proves

    solution_of_specs : PackSpec n → BoardSpec n → PositionSpec n → ParitySpec n → CoverSpec n →
      BankSpec n → Nonempty (Solution n)

and the obligations are the theorems `∀ n, n₀ ≤ n → XSpec n`, to be proved in separate files
(owners and status: `Slide/README.md`). A proof of one spec may assume the specs listed in its
obligation (`PositionObl`, `ParityObl`, … at the end of this file); there is no cycle:

    CountSpec ─→ PositionSpec ─→ ParitySpec ─→ CoverSpec
    PackSpec ──────────────────↗        (Count, Position, Parity) ─→ BankSpec
    BoardSpec (independent)

The balance layer proper (block sizes, zero sums, `hsplit`, `hQ`, `hpar`, `hM`, `hsmall`) is LN's
`Slide/Balance.lean` (LEAN, for arbitrary `Params`); only its numeric inputs remain (`BankSpec`).

Every spec is decidable (`Slide/Test.lean` evaluates all of them as `Bool`s), except that
`CoverSpec` is tested by sorting both sides.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-- the threshold of the general construction: certificates cover `3 ≤ n < n₀` -/
def n₀ : ℕ := 4096

/-! ## CountSpec — Lemma C3 for the usable heights -/

/-- **CountSpec** (Lemma C3): the class counts `F` (`≡ 1`), `H` (`≡ 2`) and `m − F` (`≡ 3 mod 4`)
of the usable heights are `N/60`, `N/120`, `N/15` up to `O(log N)`; this is the conclusion of LC's
`count_adjusted (2n) 2 (use n)` for the classes 1, 2, 3 (`use n` differs from the height on at
most the two columns `1` and `p`). `L = ⌊log₂ 2n⌋`. -/
def CountSpec (n : ℕ) : Prop :=
  (60 * (params n).F ≤ 2 * n + 60 * (Nat.log 2 (2 * n) / 4) + 120 ∧
    2 * n ≤ 60 * (params n).F + 60 * (Nat.log 2 (2 * n) / 4) + 183) ∧
  (120 * (params n).H ≤ 2 * n + 120 * ((Nat.log 2 (2 * n) + 5 - 6) / 4) + 240 ∧
    2 * n ≤ 120 * (params n).H + 120 * ((Nat.log 2 (2 * n) + 5 - 6) / 4) + 367) ∧
  (15 * (params n).m ≤ 15 * (params n).F + 2 * n + 15 * ((Nat.log 2 (2 * n) + 2) / 4) + 30 ∧
    2 * n + 15 * (params n).F ≤ 15 * (params n).m + 15 * ((Nat.log 2 (2 * n) + 2) / 4) + 45)

instance (n : ℕ) : Decidable (CountSpec n) := by unfold CountSpec; infer_instance

/-! ## PackSpec — `huse` -/

/-- **PackSpec**: every column has usable height `≥ 3`, inside the column. -/
def PackSpec (n : ℕ) : Prop :=
  ∀ k ∈ oddCols (2 * n), 3 ≤ use n k ∧ start n k + use n k ≤ height (2 * n) k

instance (n : ℕ) : Decidable (PackSpec n) := by unfold PackSpec; infer_instance

/-! ## BoardSpec — `hcount` -/

/-- **BoardSpec**: the board count of `solution_of_inventory` (bases, pieces, uncovered cells,
exponents; independent of the tiles). -/
def BoardSpec (n : ℕ) : Prop :=
  (frameBases (2 * n)).length + ((params n).pieces.flatMap Piece.cells).length +
      ((params n).pieces.flatMap Piece.exps).length =
    2 * (uncoveredU (2 * n) (start n) (use n)).length + (frameExps (2 * n)).length

instance (n : ℕ) : Decidable (BoardSpec n) := by unfold BoardSpec; infer_instance

/-! ## PositionSpec — the blocks are in the listed order -/

/-- **Position** (CLOSURE.md §4.4): the inequalities that make every truncated subtraction of
`Slide/Layout.lean` honest and put the blocks of both chains in the order of the layout table.
(With `σ`, `τ` odd and `σ ≤ τ` they imply all the "ends" of the table by linear arithmetic.) -/
structure Position (P : Params) : Prop where
  /-- the C-run is non-empty (so `c = |S| − m − ε − h − ι` is honest) -/
  c_pos : 1 ≤ P.c
  /-- the A-run has a triple (`i = F`, the parity switch) besides the `F` fives
  (so `a = m − ι − c` is honest) -/
  F_lt_a : P.F + 1 ≤ P.a
  /-- R2 has non-negative length: the C-run's `b′` block ends below the sixes -/
  r2 : P.r2Start ≤ P.y0
  /-- `|R3| ≥ 4`: the sixes end at least four O-elements below the A-run's `b` block -/
  r3 : P.r3Start + 8 ≤ P.bLow
  /-- R4 has non-negative length: the fives' `b + 4` block ends at `N − 1 − 2θ` at the latest -/
  r4 : P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ
  /-- `|W| − zv ≥ 2`: the shortened W holds a V-domino (for the window quad) -/
  w : 2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι
  /-- the square lies in R1 (the upper end `p² ≤ τ + 2h` follows from `p² ≤ n`) -/
  sq : P.ε = 1 → P.r1Start ≤ P.sq
  /-- there are enough pairs of difference 4 for the fives: V-dominoes, the hole pair, and two per
  AP quad (after the window quad has been cut out) -/
  pairs : P.F ≤ P.pairs4.length + 2 * P.apA.length

instance (P : Params) : Decidable (Position P) :=
  decidable_of_iff (1 ≤ P.c ∧ P.F + 1 ≤ P.a ∧ P.r2Start ≤ P.y0 ∧ P.r3Start + 8 ≤ P.bLow ∧
      P.r4Start ≤ 2 * P.n + 1 - 2 * P.θ ∧ 2 * P.H + P.zv + 2 ≤ P.c + P.h + P.ι ∧
      (P.ε = 1 → P.r1Start ≤ P.sq) ∧ P.F ≤ P.pairs4.length + 2 * P.apA.length)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- **PositionSpec** -/
def PositionSpec (n : ℕ) : Prop := Position (params n)

instance (n : ℕ) : Decidable (PositionSpec n) := by unfold PositionSpec; infer_instance

/-! ## ParitySpec — every free run is even -/

/-- **Parity** (CLOSURE.md Theorem 4 and the count mod 4): after the three slides every free run
has an even number of elements (R1 is odd exactly when it holds the hole), and the number of
pairs — O-dominoes, V-dominoes, the hole pair — has the parity of `F`, i.e. the free set has
`≡ 2F (mod 4)` elements. -/
structure Parity (P : Params) : Prop where
  /-- slide (h): `|R1| ≡ ε` -/
  r1 : P.r1Len % 2 = P.ε
  /-- `|R2|` even (slides (h), (t)) -/
  r2 : P.r2Len % 2 = 0
  /-- slide (t): `|R3|` even -/
  r3 : P.r3Len % 2 = 0
  /-- slide (top): `|R4|` even -/
  r4 : P.r4Len % 2 = 0
  /-- `|W| − zv` even (the parity of `m` is forced by the cell count) -/
  w : P.wLen % 2 = 0
  /-- `#O-dominoes + #V-dominoes + #hole pairs ≡ F (mod 2)`, before the window quad -/
  quads : (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 = 0

instance (P : Params) : Decidable (Parity P) :=
  decidable_of_iff (P.r1Len % 2 = P.ε ∧ P.r2Len % 2 = 0 ∧ P.r3Len % 2 = 0 ∧ P.r4Len % 2 = 0 ∧
      P.wLen % 2 = 0 ∧ (P.oDom0 + P.wLen / 2 + P.holePairs.length + P.F) % 2 = 0)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
     fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- **ParitySpec** -/
def ParitySpec (n : ℕ) : Prop := Parity (params n)

instance (n : ℕ) : Decidable (ParitySpec n) := by unfold ParitySpec; infer_instance

/-! ## CoverSpec — `hnum` -/

/-- **CoverSpec**: the exponents of the inventory and the cells and exponents of the pieces are
exactly the uncovered cells and the exponents of the board, each once. -/
def CoverSpec (n : ℕ) : Prop :=
  ((params n).pieces.flatMap Piece.cells ++
      ((params n).T3 ++ (params n).T5 ++ (params n).T6 ++ (params n).Q).flatMap (List.map Prod.fst) ++
      (params n).pieces.flatMap Piece.exps).Perm
    (uncoveredU (2 * n) (start n) (use n) ++ frameExps (2 * n))

/-! ## BankSpec — the numeric inputs of the balance layer -/

/-- **BankSpec**: the numeric hypotheses of LN's `Params.balance_slide` / `Params.solution_of_slide`
(`Slide/Balance.lean`, LEAN), which turn into `hK`, `hM`, `hsmall` of the frame theorem: the bank
has `K ≥ 2` AP quads; the common size `κ = cB0 − cS0` of the C-triples is at most `10K`; and the
`c` C-triples add up to at least `M − 10K` (`M = 3N = 6n`). -/
def BankSpec (n : ℕ) : Prop :=
  2 ≤ (params n).bank.length ∧
  |(params n).κ| ≤ 10 * ((params n).bank.length : ℤ) ∧
  (params n).M ≤ 10 * ((params n).bank.length : ℤ) + (params n).c * |(params n).κ|

instance (n : ℕ) : Decidable (BankSpec n) := by unfold BankSpec; infer_instance

/-! ## The obligations (the theorems to prove, one per spec) -/

/-- obligation of `CountSpec` (unconditional) -/
def CountObl : Prop := ∀ n, CountSpec n

/-- obligation of `PackSpec` -/
def PackObl : Prop := ∀ n, n₀ ≤ n → PackSpec n

/-- obligation of `BoardSpec` -/
def BoardObl : Prop := ∀ n, n₀ ≤ n → BoardSpec n

/-- obligation of `PositionSpec`: from the counts -/
def PositionObl : Prop := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec n

/-- obligation of `ParitySpec`: from the positions (honest subtractions) and the packing count -/
def ParityObl : Prop := ∀ n, n₀ ≤ n → PackSpec n → PositionSpec n → ParitySpec n

/-- obligation of `CoverSpec`: from the positions and the parities -/
def CoverObl : Prop := ∀ n, n₀ ≤ n → PositionSpec n → ParitySpec n → CoverSpec n

/-- obligation of `BankSpec`: from the counts and the positions -/
def BankObl : Prop := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec n → ParitySpec n → BankSpec n

end PowerProducts.Slide
