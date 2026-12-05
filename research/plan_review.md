# Plan review (2026-12-05)

Evaluation of the CHARTER.md research plan before starting Phase 0/1, requested by the project
owner with two goals: maximise the chance of a proof or counterexample, and stay cost-conscious.
Nothing in this file is PROVEN; statements are labelled.

## What is known (from the original page, fetched 2026-12-05)

- Friedman's page lists one solution each for n = 3..22 and solution *counts* for n = 3..9 only
  (John Hoffman). Last updated 2000-12-14. No proof, no general construction, no claimed
  counterexample. A wider literature check (OEIS, later citations) is still TODO and is cheap.
- The published n = 6 line is not a valid solution (see README).
- Observation: the Sundquist solutions (e.g. n = 21) use exactly the 5-smooth numbers <= 2n as
  bases. That works only while the count of smooth numbers happens to equal n, so it cannot be
  the general mechanism, but it shows solvers gravitate to "few primes in the bases".

## Assessment of the charter plan

Sound: the integrity rules, evidence vocabulary, immutable spec, commit/push discipline.

Weak for this particular problem:

1. **Undirected.** Five parallel approaches (A–E) and a generic lemma library first. That spends
   effort before knowing which lemmas the eventual proof needs.
2. **Counterexample search (Approach E) has a near-zero prior.** The number of solutions explodes
   with n and necessary conditions leave huge slack (see below). A counterexample could only be
   a small n, and those are settled by search. Budget: one cheap sweep, then stop.
3. **Approach A as stated (extend an arbitrary solution n -> n+k) is very unlikely.** New numbers
   2n+1..2n+2k are multiplicatively unrelated to each other (no multiplicative relations in an
   interval that short), so an extension must re-pair globally, not locally.
4. **Phase 1's factorization lemmas are a cost trap.** Proving "products equal <=> prime exponent
   vectors equal" in Lean is real work and is only needed for *impossibility* results. A
   *construction* needs only the easy direction, which is plain algebra (below).

## Key reframing — make the problem prime-free (CONJECTURED useful; sufficiency is elementary)

Write each base x = m·t with t 3-smooth (t = 2^i 3^j) and m coprime to 6. Call m the class of x.
Give each base a signed exponent c_x (sign = which side). Then the two sides are equal if

- (class zero-sum) for every class m > 1: the sum of c_x over bases in that class is 0, and
- (two global balances) the sums of c_x·v_2(x) and c_x·v_3(x) over all bases are 0.

Reason: within a class, prod (m·t)^c = m^(sum c) · prod t^c, so m cancels. This uses no
primality and no unique factorization — only `mul_pow`/`pow_add`. For prime m > sqrt(2n) the
class condition is also necessary, so little generality is lost.

Consequences:

- A class needs 0 or >= 3 bases (a + b = c with distinct exponents). Classes with m <= 2n/3 can
  supply 3. Density count: about 13n/9 numbers are eligible as bases versus n needed — ample
  slack. (With classes by odd part only, eligibility is about n: borderline, fails e.g. n = 5, 9.)
- The conjecture becomes a **Skolem/Langford-type design problem**: choose n bases, split the
  other n numbers into zero-sum groups (mostly sum-triples a + b = c) per class, and fix two
  global linear balances with the free class m = 1 (bases 1, 2, 3, 4, 6, 8, 9, ...; base 1 is a
  free sink). Such problems classically have explicit constructions by residue class of n.
- Lean cost collapses: one reduction theorem ("a design gives a `Solution n`"), after which a
  universal proof is combinatorics over intervals, with no number theory.

## Revised plan, in order, with gates

| # | Step | Cost | Gate |
|---|------|------|------|
| 0 | Finish Phase 0: faithfulness note, literature check, recount n = 3..9 against Hoffman | low | — |
| 1 | ILP/CP-SAT solver over the **design** formulation (not raw backtracking). Sweep n = 3..~150 for existence | low (CPU, not model time) | any n with no design: check unrestricted problem exhaustively; that n is the only realistic counterexample candidate |
| 2 | Lean-certify the sweep with core-only `by decide` certificates (extends PROVEN range from n <= 6) | low | cheap, banked partial result |
| 3 | Ask the solver for *structured* solutions (fixed base rule, sum-triples only, lexicographically canonical) and look for a pattern uniform in n or in n mod M | medium | **main gate**: if no uniform pattern after a bounded number of iterations, stop and report |
| 4 | Prove the reduction theorem in Lean (design => `Solution n`), including the one inventory lemma needed for symbolic n (`length = 2n`, nodup, range => `isPermOfRange`) | medium | only start once step 3 shows a pattern |
| 5 | Formalise the pattern: first one infinite family (partial result), then all residue classes plus finitely many `decide` base cases | high | — |

Dropped or deferred: Approach E beyond step 1; the prime-factorization equivalence; the
large-prime-must-be-exponent lemma (true, but only useful for impossibility arguments).

## Cost controls

- Search runs on CPU with explicit timeouts; model effort goes into reading solver output, not
  into brute force.
- No Mathlib rebuilds; certificates stay core-only so they check in milliseconds.
- No blind tactic iteration: a Lean proof attempt starts only from a written paper argument.
- Each step ends with a commit and push, so a session can stop at any gate without loss.

## Honest odds (judgement, not measurement)

- Verified certificates well beyond n = 22: near certain.
- Reduction theorem plus one verified infinite family: plausible.
- Full `PowerProductConjecture` in Lean: a long shot (roughly one in ten), entirely dependent on
  step 3 producing a uniform pattern.
- Counterexample: effectively zero for n beyond the range the sweep covers.
