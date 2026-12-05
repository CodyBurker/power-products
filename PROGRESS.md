# PROGRESS — current snapshot

**Read this first.** Then `research/plan_review.md` (the plan in force) and the tail of
`RESEARCH_LOG.md`. Keep this file short and current; history belongs in the log.

_Last updated: 2026-12-05 (before the first research run)._

## Status of the main conjecture

`PowerProductConjecture` (∀ n ≥ 3, `Nonempty (Solution n)`): **UNRESOLVED**.

## Established

| Result | Status | Where |
|---|---|---|
| Specification compiles on Lean 4.36.0; checksum recorded | verified | `PowerProducts.lean`, `SHA256SUMS` |
| `Nonempty (Solution n)` for n = 3, 4, 5, 6 | PROVEN (kernel `decide`, no axioms) | `PowerProducts.lean` |
| Solutions exist for n = 7..22 | published by Friedman, **not yet checked here** | original page |
| Supplied Python certifier finds solutions for n = 3..10 | COMPUTATIONALLY VERIFIED | `certify_power_products.py` |

## Plan in force

The owner adopted `research/plan_review.md` on 2026-12-05. It replaces the phase order in
CHARTER.md §6–§9; the charter's integrity, git and documentation rules still apply.

| # | Step | Status | Owner / branch |
|---|---|---|---|
| 0a | Faithfulness note: does `Solution n` match Friedman's statement? | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 0b | Literature check beyond the original page (OEIS, later citations) | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 0c | Recount solutions for n = 3..9 against Hoffman's published counts | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 1 | Constraint solver on the class zero-sum design formulation; sweep n = 3..~150 | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 2 | Lean `by decide` certificates for the sweep (core-only) | IN PROGRESS | `ccr-3f092685-h6ymcu` |
| 3 | **Main gate:** structured solutions, look for a pattern uniform in n or n mod M | TODO | — |
| 4 | Lean reduction theorem: a design gives a `Solution n` | blocked on 3 | — |
| 5 | Formalise the pattern: one infinite family, then all n | blocked on 3, 4 | — |

When you take a step, write your branch name in the last column, commit and push **before**
doing the work, so a concurrent agent does not duplicate it.

## Next action

Steps 0a–0c and 1 are independent and can run in parallel. Step 1 is the critical path.

## Blockers

None.

## Latest relevant commit

See `git log -1 master`. This file is updated in the same commit as the work it describes.
