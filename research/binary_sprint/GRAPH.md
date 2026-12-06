# Binary-proof sprint: critical-path dependency graph

Goal: `∀ n ≥ n₀, Nonempty (Solution n)` by the binary design in Lean (n₀ ≤ 5398; current target
n₀ = 4096), then an alternative final theorem `PowerProductConjecture` using the existing
certificates below n₀. Standard axioms only. Master's certified proof stays untouched.
Hard stop 9:40 pm ET (02:40 UTC). Status labels: LEAN / PAPER / TESTED / CONJ / OPEN.
Interface: `exp/binary-final`, `research/binary_final/Obligations.lean` (frozen at c5e6c24).

Updated: 2026-12-06 20:45 UTC (rev. 2)

| ID | Obligation | Depends on | Agent / branch | Status |
|----|-----------|------------|----------------|--------|
| S0 | `binary_solution` (conditional theorem at column-group level), `complete_of_smaller`, `smaller_of_bank`, atom identities + defects (T1, T2, F, quad, six, junk, ghost) | Binary.lean, Absorber1D.lean | A / exp/binary-final | LEAN |
| C  | `Composition`: O1 → LayoutOK → Solution n | S0, O2 | A / exp/binary-final | in progress |
| O1 | `O1_baseEnum`: column cells = {x ≤ 2n : 4·oddPart x ≤ 2n} | — | X / exp/binary-cover | in progress |
| O2 | `O2_exactCover`: generic nodup+membership ⟹ permutation; pieces toolkit (`Cover.Piece`, `perm_of_pieces`, `perm_of_cover`) | — | X / exp/binary-cover 02d8011 | LEAN |
| O3 | `mem_expList` in omega-friendly form; generic AP pieces | — | X / exp/binary-cover | in progress (after O1) |
| R1 | Residue classes: base count n + δ(n mod 4); `expList n j` = complement; ghost arithmetic; or a uniform alternative | — | L2 / exp/binary-residues | in progress |
| A1 | Absorber fields (bank1/2/4/W, wRange, maxBound, parity) reduced to counting conditions on a layout | S0 | L1 / exp/binary-atoms | in progress |
| D  | Design decision: E1 as is, B's refinement, or B2's structural route | — | B / exp/binary-design, B2 / exp/binary-design2 | due ≈ 22:00 UTC |
| P0 | Piece table of the construction in closed form (PIECES.md), validated against uniform.py | D (soft) | E1L / exp/binary-e1layout | in progress |
| M1 | Novel mathematics on paper: demand/supply counts, leftover (junk ≤ L1) bound, parity, bank sizes, max defect, with explicit floor inequalities for N ≥ 8192 | P0 (soft) | M1 / exp/binary-math | in progress |
| L0 | `e1Layout n` definition in Lean | P0, interface | E1L | OPEN |
| Lz | LayoutOK.zero, LayoutOK.len | L0, S0 | E1L | OPEN |
| Lc1 | Family pieces in Lean (T1, T2, F, dominoes as `Cover.Piece`, parametrised ranges; in-expList and disjointness lemmas) | O2, O3 (soft), P0 (soft) | P / exp/binary-pieces | in progress |
| Lc | LayoutOK.cover for e1Layout: assemble the pieces, global coverage, junk | L0, Lc1, M1 | unassigned | OPEN |
| Lb | LayoutOK.bank*, wRange, maxBound, parity for e1Layout | L0, A1, M1 | unassigned | OPEN |
| Lg | LayoutOK.ghost (n ≡ 1 mod 4) | L0, R1 | unassigned | OPEN |
| F1 | Unconditional `binary_ge : ∀ n ≥ 4096, Nonempty (Solution n)` | C, O1, Lz, Lc, Lb, Lg | A | OPEN |
| F2 | Alternative final theorem (certificates ≤ 5397 + F1), separate Lake library, check script, clean build | F1 | integration | OPEN |
| V  | Referee: try to falsify interface satisfiability, floors/ceilings, boundaries, disjointness, parity, hidden assumptions | interface, P0, M1 | R / exp/binary-referee | in progress |
| W  | Manuscript from the Lean proof (statement → Lean theorem map) | F1 (Section 2), S0 | parked: exp/paper b971e5d (6-page draft, Section 2 placeholder, LEAN_MAP.md; base count `card_B0_mod4` LEAN in BaseCount.lean) | resumes after F1 |

Paused, preserved: E3 `exp/elegant-identities`, E4 `exp/elegant-induction`. Finished: E2
`exp/elegant-odd`, E5 `exp/elegant-absorber`.

## Decisions

- 2026-12-06 20:50 UTC. **Interface v2: square gadget for n ≡ 1 (mod 4)** (found by L2, PAPER; Lean
  in progress on exp/binary-residues). The extra base is j² with j = 3b, b odd, 3N/4 < 9b² ≤ N
  (N = 2n); one exact pair (9b², 3b²) | (3b, 6b²), since (j²)^e = j^(2e). Defect 0, no flipping,
  one column touched. The design for n ≡ 1 is the pure design minus the single T1 triple
  {9b² | 3b², 6b²}; column 3b starts at position 1. This replaces the 3j ghost (two special
  columns, seven special exponents, two ghost sums, a defect to absorb). `Layout` loses gj and g3;
  `ghost` becomes `L.j ∈ colKeys n ∧ 2n < 4j² ∧ j² ≤ 2n`. A updates Obligations.lean; all agents
  notified. Row Lg reduces to: existence of b for n ≥ 4096 (L2) and `bOf n`.
