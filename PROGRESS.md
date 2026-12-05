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
| **`solution_of_le_85`: ∀ n, 3 ≤ n ≤ 85 → `Nonempty (Solution n)`**; plus certificates for most n ≤ 261 (missing: 86, 212, 213, 217, 218, 243, 244, 249, 251, 253, 255, 257, 258) | PROVEN (standard axioms; kernel `decide` on stored solutions) | `PowerProducts/Certificates/Range.lean`, `Stored/`, `scripts/stored_lean.py` |
| Basic library: `prodPow` algebra (append, perm, `= List.prod`), `isPermOfRange_iff` (↔ `List.Perm` of `range' 1 m`), `Solution.ofPerm`, `Solution.swap`, `Solution.length` | PROVEN (standard axioms only) | `PowerProducts/Basic.lean` |
| Cube gadget: multiplicative 3-cube of bases + additive 3-cube of exponents, sides by parity, is balanced (`cube_balanced`); balanced gadgets combine (`prodPow_flatMap_balanced`) | PROVEN (propext only) | `PowerProducts/Cube.lean`, `research/cube_gadgets.md` |
| Cube-gadget construction (≈ 99% cubes + 32-number CP-SAT repair) solves n = 2000, 2200, …, 3400 | COMPUTATIONALLY VERIFIED | `scripts/cube_construct.py` |
| Lean certificates from cube constructions: `scripts/cube_lean.py N` emits `certified_n_N`; gadgets proved symbolically (`prodPow_cubesLhs_eq`), permutation by linear bitmask check (`isPermOfRange_of_fastPermCheck`); n = 200 in the library, n = 600..10000 in `research/scratch/big/` (2–8 s each) | PROVEN (standard axioms) for n = 200; scratch files kernel-checked | `PowerProducts/CubeCert.lean`, `research/lean_big_certificates.md` |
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

Recommended next steps, in order (details: "Proof blueprint" in `research/cube_gadgets.md`):
1. Make the cube construction uniform: fixed packing table for small column types + block rule
   for large ones; check whether the exponent-side leftover stays bounded as n grows.
2. Close the gap n = 41..1999 computationally (better column pairing, or P = 5/7 mix, or a
   larger repair), so the computational range is contiguous.
3. End-to-end Lean certificate for one large n via cube gadgets (tests the proof pipeline:
   `Solution.ofPerm` + `prodPow_flatMap_balanced` + `cube_balanced`).

### Claimed: n = 86 diagnosis — branch `exp/n86-diagnosis`

Claimed by an independent agent (not the sweep runner). `n = 86` is the only value in 41..225
with no stored solution, and unlike the other failures in `data/cube_sweep.csv` (176, 206, 207,
212, 213, 217, 218 — all ≥ 60 s, i.e. the repair timeout) it fails in **0.0 s**, so it is a
structural rejection rather than a search budget issue.

Work in progress on `exp/n86-diagnosis`:
- reproduce the instant failure and identify the exact rejection point in `cube_construct.py`;
- test the parity hypothesis (total v₂ / v₃ of the reserve must be even) against n = 86;
- search for a verified solution for n = 86 by other means (direct CP-SAT model, H1 model, or a
  cube construction with a different reserve / repair), and store it as
  `data/cube_solutions/n00086.json.gz` only after exact verification.

Findings will be appended to `RESEARCH_LOG.md` in the commit that lands them. Do not restart a
sweep over 86 in the meantime.

## Blockers

None.

## Latest relevant commit

See `git log -1 master`. This file is updated in the same commit as the work it describes.
