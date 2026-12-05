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
