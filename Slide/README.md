# Slide/ — end-to-end Lean formalization of the slide design (handoff document, agent LA)

**Status words.** LEAN = kernel-checked, sorry-free, axioms ⊆ {propext, Classical.choice,
Quot.sound}. A *spec* is a statement, not a result. TESTED = evaluated by the `#eval` harness
(a discovery tool, not a proof).

## Layout changes (newest first) — read this if you prove things about `Slide/Layout.lean`

* (3) `windowBlock := if t6 = 0 then winLA0 r3Start else winLA1 r3Start` (LN's blocks, same
  entries and order as before); `M := 30·n` (= 15N; was 6·n). Imports `LN.LayoutBlocks`, `LN.Board`.
* (2) after 9915880: the families are LN's constructors — `fives xs := aFives σ (2σ + 4(a − F)) xs`,
  `aRest := aTriples (σ + 2F + 2) (2σ) (a − F − 1)`, `cRun := cTriples cS0 cB0 c`,
  `sixes := if t6 = 0 then sixes1 y0 H else sixes3 y0 H`, `oneTriple := tripleBlock 1 (2n − 2)`,
  `switch := tripleBlock sF vF` or `tripleBlock' sF vF`. So the block ORDERS are LN's
  (`fiveBlock`: D = v − s − x + 8; `six1`/`six3`: D = y), not those of 9915880. `sA/vA/bA/sC/bC`,
  `aTriple`, `five`, `six` no longer exist. `pieces` lists the loose piece first, then the square.
* (1) 9915880: first version.

## The specs (`Slide/Spec.lean`; exact statements there)

| spec | one line | obligation (`Slide/Spec.lean`) | owner / file | status |
|---|---|---|---|---|
| `CountSpec n` | Lemma C3 for `(params n).F, H, m` (LC's `count_adjusted (2n) 2 (use n)`, classes 1, 2, 3) | `CountObl` | LA, `Slide/Main.lean` | see below |
| `PackSpec n` | `∀ k ∈ oddCols (2n), 3 ≤ use n k ∧ start n k + use n k ≤ height (2n) k` | `PackObl` | LA | open |
| `BoardSpec n` | `hcount` for `(params n).pieces`, `start n`, `use n` | `BoardObl` | LA (LN's `hcount_of_class`) | open |
| `PositionSpec n` = `Position (params n)` | 8 fields: `c_pos`, `F_lt_a`, `r2`, `r3`, `r4`, `w`, `sq`, `pairs` | `PositionObl` | LC, `Slide/Position.lean` | open |
| `ParitySpec n` = `Parity (params n)` | `r1Len % 2 = ε`, `r2Len, r3Len, r4Len, wLen` even, `quads` (pairs ≡ F mod 2) | `ParityObl` | CL, `Slide/Parity.lean` | open |
| `CoverSpec n` | `hnum` | `CoverObl` | LA, `Slide/Cover.lean` | open |
| `BalanceSpec n` | `hK`, `hM` (M = 15N), `hsmall`, `hpar` for `Fl`, `bank` | `BalanceObl` | LN, `Slide/Balance.lean` | open |

All seven are TESTED true (as `Bool`s) for every n in the sweeps listed under "Tests".
