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

## 2026-12-05 — Step 3 groundwork: counting for structured constructions

All statements here are elementary arguments written down by hand: CONJECTURED until checked.

- **T3 base scheme (counting works).** For m coprime to 6, m >= 5, take base triples
  {m,2m,3m} if 3m <= N, {4m,6m,9m} if 9m <= N, {8m,12m,18m} if 18m <= N. Asymptotically
  N/3 + N/9 + N/18 = N/2 bases. Exact check for n <= 1000: n - |T3 bases| is always in [3, 13],
  which the 3-smooth numbers (class 1, no zero-sum needed) can always top up
  (`research/scratch/t3_schur_greedy.py`). Whether the exponents can then be assigned (Schur
  triple a + b = c per base triple, plus global 2/3 balance) is being tested with CP-SAT
  (`research/scratch/t3_cpsat.py`). A naive greedy Schur partition fails for most n — that only
  says the greedy is weak.
- **AP gadget (algebraic identity, valid for every s, a, d):**
  s^a · (8s)^(a−d) = (2s)^(a+d) · (4s)^(a−2d). Four bases in a doubling chain, four exponents
  in arithmetic progression {a−2d, a−d, a, a+d}; balanced by itself. Same for chains with ratio 3
  or 6. Equal-difference pairs (x, x+d), (y, y+d) also give per-class zero sums.
- **Negative (counting): fully self-balanced gadgets cannot cover [1, N].** If every class must
  balance its own 2- and 3-exponents, classes m in (N/8, N/3] cannot host a base (their 3-smooth
  multiples {1,2,3,4,6} admit no relation with distinct exponent magnitudes), so about
  19N/72 + 5N/18 ≈ 0.542 N numbers are forced to be exponents, more than N/2. Hence the 2-adic and
  3-adic balance must be global (across classes), as in H1. Recorded in failed approaches.

## 2026-12-05 — T3 with Schur triples: works for small n, DISPROVEN for large n (counting)

- **Experiments.** `research/scratch/t3_cpsat.py triple 3 40`: a T3 solution with a Schur triple
  per base triple and global 2/3 balance exists for every n = 3..40 except n = 37 (timeout, not
  infeasible). `research/scratch/t3_schur_cpsat.py` (exact cover of the exponent set by Schur
  triples, class-1 bases free): feasible n = 37, 60; **INFEASIBLE n = 100, 150, 200, 300**
  (CP-SAT proves it in < 1 s).
- **Reason (paper argument).** A Schur triple a + b = c ≤ N has at most two elements above N/2.
  T3 has about n/3 triples but leaves ≈ 0.75 n exponents above N/2 (n = 300: 225 > 2·97 + 2d).
  So the per-triple version fails for all large n. **Lesson: the shape must let large exponents
  cancel among themselves** — groups of 4+ elements such as {x, x+d, y, y+d}, which can all be
  large. Per-class zero sums in T3 (classes m ≤ N/9 have 6 or 9 bases) have capacity ≈ 23N/54 ≈
  0.43 N for large exponents against ≈ 0.375 N needed, so per-class T3 is not ruled out.
- **Candidate next shape (T5, counting only).** m ≤ N/6: {m,2m,3m,4m,6m}; N/6 < m ≤ N/4:
  {m,2m,3m,4m}; N/4 < m ≤ N/3: {m,2m,3m}; plus {8m,9m,12m} for m ≤ N/36. Asymptotically
  5N/18 + N/9 + N/12 + N/36 = N/2 bases; groups of 4 and 5 can be all large.

## 2026-12-05 — Cube gadgets (key structural finding)

- **Result.** A multiplicative 3-cube of bases paired corner-by-corner with an additive 3-cube of
  exponents, sides by corner parity, is always balanced (`research/cube_gadgets.md`: two-line
  proof via alternating sums killing degree ≤ 2 polynomials; 2000/2000 random numeric checks).
- **Consequence.** The conjecture reduces (up to bounded exceptions) to a *covering problem*:
  split 1..2n into multiplicative 3-cubes (bases) and additive 3-cubes (exponents). No prime
  factorisation and no global balance condition remain. Additive cubes are easy (any 8
  consecutive AP terms). The open part is covering the base side with multiplicative cubes with
  exact counts.
- **Lean status.** PROVEN: `cube_balanced`, `prodPow_flatMap_balanced` in `PowerProducts/Cube.lean` (sub-agent, branch `lean/cube-gadget`, merged).
- **Next.** (1) Lean proof of `cube_balanced`. (2) Computational search for cube coverings of
  1..2n (exact cover), to test the covering conjecture and look for a uniform pattern.

## 2026-12-05 — Covering conjecture: how far do column-pure cube covers reach?

- **Question.** Twin-column cubes need each base column's cells to be packed by parallelograms
  {s1,s2,s3,s4} (s1·s4 = s2·s3). Upper bound on the base cells this can cover, vs N/2 needed.
- **Rows = 3-smooth (columns coprime to 6).** Exact packing: 0.347 N (N = 600), 0.380 N
  (N = 2000), 0.384 N (N = 3000). **Far short of 0.5 N** — so cube covers built from 2,3-rows alone
  cannot work. Prime columns in (N/6, N/3] can never hold cube bases (their multiples
  {p,2p,3p,4p} contain no parallelogram), and the columns m ≤ N/6 waste too many cells.
- **Rows = P-smooth (columns P-rough), N = 3000** (`research/scratch/parallelogram_cover_p.py`,
  CP-SAT packing per column type): P = 5: 0.473 N; **P = 7: 0.500 N**; P = 11: 0.489 N;
  P = 13: 0.484 N. P = 7 is borderline. Still only an upper bound: it ignores the twin-column
  pairing, exact counts and the exponent side.
- **Status.** Column-pure covers with 3-smooth rows: DISPROVEN (computational bound, n ≤ 1500;
  asymptotics not proven). With 7-smooth rows: open, borderline. Mixed shapes (cubes + H1-style
  gadgets, or cross-column cubes) likely needed.
- **Follow-up, N = 12000.** P = 7: **0.537 N** (bound grows with N: 0.500 → 0.537); P = 5: 0.495 N.
  So column-pure cube covers with 7-smooth rows have slack for large N. Next: build an actual
  cover (pair columns, pack parallelograms, partition the complement into additive cubes,
  repair a small exceptional set with CP-SAT) and measure the exceptional set's size.

## 2026-12-05 — n = 86: an insufficient-reserve guard, not a mathematical obstruction

- **Claim.** `n = 86` is the only value in 41..225 with no stored solution, and the only failure in
  `data/cube_sweep.csv` that rejects in 0.0 s (176, 206, 207, 212, 213, 217, 218 all run ≥ 60 s,
  i.e. they hit the repair timeout). Branch `exp/n86-diagnosis`.
- **Diagnosis (exact, reproduced).** `scripts/cube_construct.py` at n = 86, N = 172:
  - `base_cubes(172, ·)` returns only **3** cubes for every reserve setting tested
    (reserve = 0, 8, 16, 24, 32, 40 → K_target 10..5, cubes_available 3 in every case);
  - therefore the repair must absorb `r = n − 8·3 = 62` numbers as bases;
  - but only **61** numbers ≤ 172 are 7-smooth (and only 24 are 3-smooth), so `r = 62 > 61`;
  - the guard `if r > len(smooth3): return None, len(bc), 2 * r` fires, and the construction is
    abandoned **before any repair is attempted**. Hence 0.0 s and `leftover = 2r = 124`.
- **Why only n = 86.** n = 85 gives r = 61, exactly the count, and passes; n = 87 yields a fourth
  base cube, so r = 55 and it passes. n = 86 is the unique n in range that lands one above the
  cliff of available smooth numbers.
- **Consequence.** The failure says nothing about whether a solution for n = 86 exists, nor about
  the difficulty of the covering problem there. The general `repair()` model needs no reserve, so
  the abort is unnecessary: the 3-/7-smooth reserve is only needed by the *specialised*
  `repair_smooth()` path.
- **Fix under test.** Replace the bail-out with a fall-through to an empty reserve, letting
  `repair()` (general CP-SAT, primes as balance equations) handle the entire 124-number leftover;
  budget 900 s, versus the 60 s that produced the recorded "failure".
- **Result of the fix: still fails, but for a different and now honest reason.**
  `n=86: repair FAILED (cubes=3, leftover=124) 900.3s`. Removing the guard is necessary but not
  sufficient: the general repair model on 124 numbers does not return an assignment within 900 s.
  That is UNKNOWN, not INFEASIBLE — CP-SAT timed out, it did not prove infeasibility.
- **Status.** No verified solution for n = 86 is stored, from this construction or any other. The
  claim that n = 86 is *hard* remains unsupported: what is established is that (a) the recorded
  0.0 s failure was a guard, and (b) this construction with an empty reserve does not close the
  leftover within 15 minutes. An independent attempt to decide solvability at n = 86 by another
  route is in progress; results will be appended here.
- **The base-cube supply at N = 172 cannot be improved by changing the smoothness bound.**
  `research/scratch/n86_schemes.py` runs the same parallelogram packing with rows/columns at prime
  bound P = 3, 5, 7 and gets **3, 2, 2** base cubes respectively (greedy packing; the stock CP-SAT
  packing also returns 3). The reason is size, not smoothness: every column k with N//k >= 4 has
  N//k <= 43, and a 7-rough column's row set at that scale holds only 1–2 tetrads, e.g.
  cols(11,13) rows<=13 → 1, cols(17,19) rows<=9 → 1, cols(23,29) rows<=5 → 0. So ~124 of the 172
  numbers are necessarily left to the repair at n = 86, and the repair is then solving close to the
  entire instance rather than a small exceptional part. That, not the guard, is the real reason
  n = 86 is the outlier in the sweep.
- **A solution for n = 86 exists — COMPUTATIONALLY VERIFIED.** The H1 model
  (`scripts/search_h1.py 86 86 --timeout 900`) returns a solution in ~9 minutes: 39 + 47 = 86 pairs,
  every number 1..172 exactly once, both sides equal by exact prime-exponent comparison. Re-verified
  here with an independent implementation (not `scripts/verify.py`). Stored at
  `research/n86/n00086.json.gz` (method `cpsat-h1`) together with the raw model output in
  `research/n86/h1_model_output.json`. It is deliberately **not** written into `data/cube_solutions/`,
  since it is not a cube-construction solution; whoever owns the data layout can relocate it.
- **Conclusion for n = 86.** The value is not a counterexample, not hard for the problem, and not a
  gap in the mathematics: it is the one n in 41..291 where this cube construction has too few base
  cubes to leave a small leftover. The `ok=0` row at 86 in `cube_sweep.csv` should be read as "this
  construction did not apply", not as "no solution".

## 2026-12-05 — Cube construction works for large n (n = 2000..3400 sampled)

- **Tool.** `scripts/cube_construct.py`: 7-rough columns paired in order of size; each
  parallelogram of the smaller column's 7-smooth row set (max packing, CP-SAT) times the column
  pair is a base cube; the rest (minus a reserve of small 3-smooth numbers) is split greedily
  into additive cubes; base and exponent cubes are paired one-to-one; the leftover (reserve as
  bases + equally many leftover exponents) is solved by a 2-equation CP-SAT model (primes 2, 3).
- **Results.** n = 2000, 2200, …, 3400: full solutions, verified by `scripts/verify.py`
  (exact prime-exponent comparison). ≈ 99% of all numbers lie in cube gadgets
  (n = 3400: 423 cube pairs = 6768 numbers, leftover 32). n = 1600, 1800 fail: the base side
  yields too few cubes there (leftover 64–96 needs more bases than the reserve holds).
- **Parity lesson.** Leftover exponents are nearly equal (the top of 1..2n), so the reserve's
  total 2-adic and 3-adic valuations must be even, or balance is impossible (first attempt failed
  for exactly this reason: total v2 = 29).
- **Meaning for the proof.** Strong evidence for the covering conjecture with a *bounded*
  exceptional part (32 numbers) for large n. A proof would need (a) a uniform description of the
  base cubes and exponent cubes and (b) a uniform solution of the exceptional part.

## 2026-12-05 — Asymptotic base capacity of column-pure cube covers (partial)

- **Exact form.** x = (7-smooth row) · (7-rough column k) uniquely, so the base capacity of
  column-pure covers is N − Σ_k loss(N // k), with loss(X) = cells of the 7-smooth set R_X left
  uncovered by the best parallelogram packing. As N → ∞ the fraction tends to
  1 − (48/210)·c, c = Σ_X loss(X)/(X(X+1)); cube covers reach N/2 asymptotically iff c < 2.1875.
  (Adjacent-column mismatch and odd column counts cost O(√N · polylog N), negligible.)
- **Numbers** (`research/scratch/capacity_limit.py`, exact CP-SAT packings): partial sums
  c(≤10) = 1.6805, c(≤30) = 1.8131, c(≤100) = 1.8708, c(≤300) = 1.8859 → capacity
  0.616, 0.586, 0.572, **0.569** (tail X > 300 not included). loss(X) = 2 for every checked
  X from 10 to 300 (|R_300| = 82).
- **Tail.** The crude bound loss ≤ |R_X| is too weak (gives 0.4445). If loss(X) ≤ L for all
  X > X₀ (as the data suggest, L = 2), the tail is ≤ L/X₀ = 0.007 and the limit is ≈ 0.568 —
  comfortably above 0.5. A bounded-loss packing lemma would make this rigorous (CONJECTURED).

## 2026-12-05 — Lean certificates for large n are cheap (merged `lean/cube-certificates`)

- `scripts/cube_lean.py N` turns one cube construction into `certified_n_N : Nonempty (Solution N)`.
  Gadget products are never evaluated: `prodPow_cubesLhs_eq` proves any gadget list balanced from
  `cube_balanced`; only the small repaired part is checked by `decide`. The permutation check uses
  a bitmask (`fastPermCheck`, soundness lemma `isPermOfRange_of_fastPermCheck`), linear in n.
- Kernel time ≈ 1.6 s + 0.6 s per 1000 n (n = 10000: 7.8 s). The bottleneck is now the Python
  construction (n = 10000 needs `--reserve 24`; n = 20000 ran out of memory).
- Consequence: every n for which the construction succeeds can be PROVEN at ~seconds per n.
  Generated files must use `noncomputable def` and chunked list literals (recursion depth).
