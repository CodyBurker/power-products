# RESEARCH LOG

Append-only, chronological. One entry per meaningful iteration. Newest at the bottom.

## 2026-12-05 — Environment and validation of the supplied materials

- **Objective.** Reproducible Lean environment; confirm the supplied files are sound.
- **Approach.** Lean 4.36.0 via elan, Lake project rooted at the unmodified `PowerProducts.lean`,
  Mathlib pinned at `v4.36.0` (prebuilt cache). `scripts/check.sh` added.
- **Results.** Spec compiles with no errors or warnings. `#print axioms` on `certified_n_3..6`:
  "does not depend on any axioms". The Python certifier runs and its output verifies for
  n = 3..6 (n = 3..10 on the other agent's run, 124 s for n = 10: plain backtracking does not scale).
- **Lean status.** n = 3..6 PROVEN. Nothing else.
- **Commits.** `af50221`, `800b6ef`.

## 2026-12-05 — Plan review and prime-free reformulation

- **Objective.** Decide where effort should go before spending any.
- **Findings.** Friedman's page: solutions for n = 3..22, counts for n = 3..9, no proof (2000).
  Several published solutions use only 5-smooth bases.
- **Hypothesis H1 (CONJECTURED useful; sufficiency is elementary algebra, not yet in Lean).**
  Group bases by their part m coprime to 6. If signed exponents sum to zero within every class
  m > 1, and the 2-adic and 3-adic weighted sums vanish globally, the two products are equal.
  This turns the conjecture into a Skolem/Langford-type design problem with no primes in it.
- **Decision.** Owner adopted the revised step order in `research/plan_review.md`.
- **Lessons.** Counterexample search and the prime-factorization equivalence are poor value;
  local extension n → n+k cannot work without global re-pairing.
- **Commits.** `4e70b7e`.
- **Next.** Steps 0a–0c and 1 in `PROGRESS.md`.

## 2026-12-05 — Step 1: CP-SAT sweeps (direct model and H1 model)

- **Objective.** Existence of solutions for a long range of n; test hypothesis H1 (class zero-sum).
- **Approach.** `scripts/search.py` (direct model: pairing booleans, one balance constraint per
  prime) and `scripts/search_h1.py` (bases restricted to class 1 or classes m with 3m <= N;
  per-class signed exponent sum 0; global 2-adic and 3-adic balance).
  Pruning used in the direct model (elementary, not yet in Lean): a prime p > N/2 cannot be a
  base; for a prime N/3 < p <= N/2 neither p nor 2p can be a base (c_p + c_2p = 0 would force
  equal exponents).
- **Results.** Direct model: solutions for n = 3..32 (`data/solutions.json`), but time grows fast
  (n = 31: 36 s, n = 32: 58 s); sweep stopped. Its solutions do not respect H1 (classes 5, 7, 35
  interact). H1 model: **an H1 solution exists for every n = 3..40** (`data/solutions_h1.json`),
  0–32 s each. All solutions pass `scripts/verify.py` (stdlib only, exact arithmetic).
- **Status.** n = 3..40 COMPUTATIONALLY VERIFIED. H1-solvability for all n: CONJECTURED, now with
  evidence for n <= 40.
- **Lesson.** Both CP-SAT models use n^2 pairing booleans and will not reach n ~ 150. Large n
  needs a constructive heuristic; that heuristic is also the candidate construction for step 3.

## 2026-12-05 — Lean basic library (Phase 1 essentials)

- **Objective.** The lemmas any symbolic-n proof needs, independent of the construction chosen.
- **Results (PROVEN, `PowerProducts/Basic.lean`, axioms: propext/Classical.choice/Quot.sound).**
  `prodPow_eq_prod`, `prodPow_append`, `prodPow_perm`, `flattenPairs_append`,
  `length_flattenPairs`, `mem_flattenPairs`, `flattenPairs_perm`,
  `isPermOfRange_iff : isPermOfRange xs m = true ↔ xs.Perm (List.range' 1 m)`,
  `Solution.perm/nodup/mem_iff/length`, constructors `Solution.ofPerm`, `Solution.swap`.
- **Notes.** Done by a sub-agent on branch `lean/basic-lemmas` (merged). Name theorems inside
  `namespace PowerProducts` without `_root_`: `check.sh` derives audit names from the namespace.
- **Commits.** `9296aaa` (branch), merged into master.
