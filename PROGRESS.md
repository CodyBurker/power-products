# PROGRESS — current snapshot

**Read this first.** Then `research/plan_review.md` (the plan in force) and the tail of
`RESEARCH_LOG.md`. Keep this file short and current; history belongs in the log.

_Last updated: 2026-12-05 (research run 1 in progress)._

## Status of the main conjecture

`PowerProductConjecture` (∀ n ≥ 3, `Nonempty (Solution n)`): **UNRESOLVED**.

## Established

| Result | Status | Where |
|---|---|---|
| Specification compiles on Lean 4.36.0; checksum recorded | verified | `PowerProducts.lean`, `SHA256SUMS` |
| `Nonempty (Solution n)` for n = 3, 4, 5, 6 | PROVEN (kernel `decide`, no axioms) | `PowerProducts.lean` |
| `Nonempty (Solution n)` for n = 7..40 | PROVEN (kernel `decide`, no axioms; < 1 s each) | `PowerProducts/Certificates/` |
| Basic library: `prodPow` algebra (append, perm, `= List.prod`), `isPermOfRange_iff` (↔ `List.Perm` of `range' 1 m`), `Solution.ofPerm`, `Solution.swap`, `Solution.length` | PROVEN (standard axioms only) | `PowerProducts/Basic.lean` |
| Cube gadget: multiplicative 3-cube of bases + additive 3-cube of exponents, sides by parity, is balanced (`cube_balanced`); balanced gadgets combine (`prodPow_flatMap_balanced`) | PROVEN (propext only) | `PowerProducts/Cube.lean`, `research/cube_gadgets.md` |
| H1-shaped (class zero-sum) solutions exist for n = 3..40 | COMPUTATIONALLY VERIFIED | `data/solutions_h1.json` |
| Supplied Python certifier finds solutions for n = 3..10 | COMPUTATIONALLY VERIFIED | `certify_power_products.py` |

## Plan in force

The owner adopted `research/plan_review.md` on 2026-12-05. It replaces the phase order in
CHARTER.md §6–§9; the charter's integrity, git and documentation rules still apply.

| # | Step | Status | Owner / branch |
|---|---|---|---|
| 0a | Faithfulness note: does `Solution n` match Friedman's statement? | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 0b | Literature check beyond the original page (OEIS, later citations) | DONE: nothing found | `research/literature.md` |
| 0c | Recount solutions for n = 3..9 against Hoffman's published counts | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 1 | Constraint solver on the class zero-sum design formulation; sweep n = 3..~150 | PARTIAL: n ≤ 40 (CP-SAT stalls beyond); superseded by cube covers | `ccr-3f092685-h6ymcu` |
| 2 | Lean `by decide` certificates for the sweep (core-only) | DONE for n ≤ 40 | `PowerProducts/Certificates/` |
| 3 | **Main gate:** structured solutions, look for a pattern uniform in n or n mod M | IN PROGRESS: cube covers | `ccr-3f092685-h6ymcu` |
| 4 | Lean reduction theorem: a design gives a `Solution n` | blocked on 3 | — |
| 5 | Formalise the pattern: one infinite family, then all n | blocked on 3, 4 | — |

When you take a step, write your branch name in the last column, commit and push **before**
doing the work, so a concurrent agent does not duplicate it.

## Next action

**Main line: the covering conjecture** (OPEN_QUESTIONS #0, `research/cube_gadgets.md`). Each
multiplicative 3-cube of bases paired with an additive 3-cube of exponents is balanced (PROVEN,
`PowerProducts/Cube.lean`), so a cover of 1..2n by such cubes plus a bounded exceptional part
proves `Nonempty (Solution n)` via `prodPow_flatMap_balanced` and `Solution.ofPerm`.

What is known about covers (RESEARCH_LOG, "how far do column-pure cube covers reach"):
- rows = 3-smooth numbers: parallelogram packing covers only ≈ 0.38 N bases — insufficient;
- rows = 7-smooth numbers, columns = 7-rough parts: upper bound 0.500 N (N = 3000),
  0.537 N (N = 12000) — enough room for large N.

Recommended next steps, in order:
1. Constructive cover generator with 7-smooth rows: pair columns of equal type, pack
   parallelograms (twin-column cubes), greedily split the complement into additive cubes,
   repair the leftover with CP-SAT. Measure leftover size vs N. If bounded or tiny, look for a
   uniform rule (step 3 gate).
2. Use the generator to extend Lean certificates (currently n ≤ 40).
3. Formalise: a `Solution` from a list of cube gadgets + exceptional gadgets (generic lemma).
## Blockers

None.

## Latest relevant commit

See `git log -1 master`. This file is updated in the same commit as the work it describes.
