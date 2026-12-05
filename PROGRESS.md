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
| **`solution_of_le_1000`: ∀ n, 3 ≤ n ≤ 1000 → `Nonempty (Solution n)`** (n = 86 from the H1 model, found on `exp/n86-diagnosis`; the rest cube construction) | PROVEN (standard axioms; kernel `decide` on stored solutions) | `PowerProducts/Certificates/Range.lean`, `Stored/`, `scripts/stored_lean.py` |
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

Status (2026-12-05, night): **PROVEN for 3 ≤ n ≤ 1000** (`solution_of_le_1000`; full `lake build` 6 min on 4 cores). Large-n
certificates are cheap (structured: `scripts/cube_lean.py`, 2–8 s kernel time up to n = 10000;
direct: `scripts/stored_lean.py`, ~0.1 s per n up to 400). The contiguous sweep 401..1000 is
complete (`data/cube_solutions/`); the sampled sweep covers n = 450..3400
(step 50), all solved since `--col1` (3-cubes inside column 1) was added.

Recommended next steps, in order:
1. **Extend the proven range.** Run `scripts/sweep_and_push.sh "$(seq 1001 2000)"` (it skips
   saved n; ~15-25 s per n), `scripts/retry_failed.sh` on any gaps, then
   `scripts/stored_lean.py --max M` + `scripts/check.sh`. Watch build time: if it grows past
   a few minutes, put n > 400 in a separate non-default `lean_lib`.
2. **Uniform proof (the real goal).** See `research/cube_gadgets.md`, sections "Uniform proof
   architecture" and "Two observations". Known pieces: asymptotic base capacity ≈ 0.57 > 0.5
   (if loss(X) stays bounded); translation-invariant exceptional gadgets for r = 1, 4..12
   (RESEARCH_LOG "Translation-invariant exceptional gadgets"); congruence invariants of
   additive cubes (|S| ≡ 0 mod 8, #odd ≡ 0 mod 4, ΣS ≡ 0 mod 4). The open core is an
   explicit, provable rule for the exponent side; a first attempt at exact covers failed
   (`research/failed_approaches.md`).
   **Update (night):** the exponent side now has a simple rule that works in practice:
   equal-difference 4-APs (two same-difference 4-APs form a cube), hard elements paired first
   (`research/cube_gadgets.md`, last section). With a 3-smooth reserve (`KEEP3`) the tiling
   construction in `research/scratch/tiling_construct.py` solves n = 12500..30000 (step 2500;
   n = 25000 and n ≥ 40000 not finished for lack of CPU time). Remaining non-uniform parts: the
   greedy tiling, the greedy 4-AP cut, and a 2-prime repair on ~25 numbers. Next: run n = 25000,
   40000, 50000 alone; then try to replace the repair by a translation-invariant gadget on an
   exponent interval; then look for provable versions of the two greedy steps.
3. Prove a bounded-loss packing lemma for 7-smooth sets R_X (makes the capacity limit rigorous).

### n = 86 — RESOLVED on `exp/n86-diagnosis` (H1 model solution; certified in `solution_of_le_400`)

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
