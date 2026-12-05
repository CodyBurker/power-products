# OPEN QUESTIONS

Prioritised. Fields: usefulness / difficulty / depends on / evidence / status.

00. **Square architecture (`research/square_architecture.md`) — current main line.**
   Single-column square gadgets need only ONE global ℤ⁴ balance instead of pairing into cubes;
   the gadget identity is PROVEN (`PowerProducts/Square.lean`); the prototype solves every n
   tried (100..5000) in seconds. Open sub-questions, in order:
   (a) **Balance lemma**: given the gadget vectors (16 orientations each) and a 7-smooth reserve,
   is a zero total always reachable? Find a provable rule (bounded greedy + finite correction).
   (b) **Explicit tiling** of the 7-smooth numbers into multiplicative parallelograms with
   provable capacity > 1/2 (the greedy tiling gives 0.532 but is not provable as is).
   (c) Exponent side: sorted pairing of E, differences ≤ 10 (Jacobsthal j(210) = 10) — write the
   proof. Status: open, top priority.

0. **Covering conjecture (CC, `research/cube_gadgets.md`).** Can 1..2n always be split into
   multiplicative 3-cubes (bases) and additive 3-cubes (exponents), up to bounded exceptions?
   Usefulness: decisive — a uniform cover gives a Lean-friendly proof (each cube is balanced by a
   single identity). Difficulty: medium–high. Evidence: counting heuristic only. Status: open,
   top priority.

1. **Does a class zero-sum design (H1 in the log) exist for every n ≥ 3?**
   Usefulness: decisive — it is the proof route. Difficulty: low to test, high to prove.
   Depends on: solver (step 1). Evidence: density count only (≈13n/9 eligible bases vs n needed).
   Status: untested. Small n may need classes by more primes than 2 and 3; record which.
2. **Is there a design pattern uniform in n, or in n mod M for a fixed M?**
   Usefulness: decisive. Difficulty: high. Depends on: Q1 and structured solver output.
   Evidence: none yet. Status: open (the main gate, step 3).
3. **Which restricted shape is enough?** E.g. exactly three bases {m, 2m, 3m} or {m, 2m, 4m} per
   class with a sum-triple a + b = c, everything else an exponent, and all balancing done in the
   class m = 1. Usefulness: high — the simpler the shape, the cheaper the Lean proof.
   Difficulty: medium. Depends on: step 1. Status: open.
4. **Do the published solutions for n = 7..22 verify?** n = 6 on the page is wrong.
   Usefulness: low (the sweep supersedes it). Difficulty: trivial. Status: open.
5. **Do recounts for n = 3..9 match Hoffman's published counts?** The page's digits run together
   ("24415442811938173476"), so the intended split is itself unclear.
   Usefulness: low, but a cheap check that the formal statement matches the intended problem.
   Status: open.
6. **How far does kernel `decide` scale for certificates?** Usefulness: medium (sets the size of
   the PROVEN range). Difficulty: low. Status: open; expect n in the low hundreds.
