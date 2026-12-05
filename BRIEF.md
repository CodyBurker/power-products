# BRIEF — narrow adjacent-literature memo

You are a mathematical literature researcher. Your output is a **short memo**, not a survey.

## Context

A research effort is trying to prove: for every `n ≥ 3`, the numbers `1, 2, …, 2n` can be split
into `n` ordered pairs `(aᵢ, bᵢ)`, the pairs divided into two sides, such that the product of
`aᵢ^{bᵢ}` on one side equals that on the other. Both the base and the exponent are used as numbers —
this is the unusual part: the same pool `1..2n` supplies *both* the multiplicative bases and the
exponents.

Known positions: `n = 3` gives `4³ = 2⁶ · 1⁵`. Solutions are known for all `n ≤ 1000` (verified), and
constructions are known computationally far beyond that. The open part is a uniform argument.

## Hard constraints

- Work only inside `/home/cody/pp-indep/literature/`.
- **Do not** read or fetch `github.com/CodyBurker/power-products`. Its `research/literature.md`
  already records a prior, unsuccessful check; your value is independence, so do not consult it.
- Web search and page reading are expected and encouraged here.
- **Never invent a reference.** Every theorem statement must be quoted or closely paraphrased from
  a source you actually opened, with a resolvable link (DOI, arXiv, zbMATH, journal page). If you
  cannot verify it, write `UNVERIFIED — do not cite`. A missing result reported honestly is worth
  more than a plausible false one.
- Do **not** treat an unsuccessful search as evidence of novelty. Say "not found" and stop.

## The three questions — answer only these

**Q1. Is this a known identity family?** The closest classical objects are Prouhet–Tarry–Escott
(multigrade) identities `Σ aᵢ^k = Σ bᵢ^k` for `k < m`. Here the condition is multiplicative
`Π aᵢ^{bᵢ} = Π cⱼ^{dⱼ}` with the pool shared between bases and exponents. Search for: equal products
of powers, product-of-powers identities, multiplicative multigrades, exponential Diophantine
identities on `1..2n`, "product of powers equal", and any theorem characterising when
`Π xᵢ^{yᵢ}` can be balanced by a permutation. Key question: **does any known theorem imply the
existence result outright, or is the exponent-sharing structure genuinely outside those frameworks?**

**Q2. Absorption and divisibility barriers.** The construction's hard step is absorbing leftovers.
There is a recurring obstruction: a prime `p > n` cannot be a base (its multiples exceed `2n`), so
it must appear as an exponent, and equal-exponent cancellation is unavailable because exponents are
distinct. Search for results on: absorbing leftover elements in exact covers; large primes forced
into a single role; divisibility barriers in zero-sum / matching arguments; "algebraic absorption"
in the design-theory sense (Gluck, Kühn–Osthus, Rödl-style absorption). Key question: **is this
obstruction a known theorem with a name, and does it apply here?**

**Q3. Prior work on this exact problem.** Erich Friedman's Math Magic, December 2000
(`erich-friedman.github.io/mathmagic/1200.html`) posed it. Search for follow-ups, citations, OEIS
entries for the solution counts, and any published note. Also look for the same question phrased
differently: partitioning `1..2n` into pairs with equal products of powers; "power products"
puzzle literature. Key question: **has anyone published a proof, a counterexample, or a
generalisation?**

## Deliverable

`ADJACENT_LITERATURE.md`, at most ~1200 words:

- **Bottom line** in three sentences: is there an existing theorem that settles, simplifies, or
  kills the approach? If not, say so plainly.
- **One section per question**: the theorem (exact statement), the citation (link), what it gives
  you, which hypotheses this problem satisfies, which it fails, and whether it resolves an obstacle.
- **A "superficial similarities rejected" section**: things that looked related and are not, with
  one line each on why. This is as valuable as the positive findings.
- **A "searched and not found" list**: terms, databases, and what came up empty.

Commit locally when the memo is written. Do not push. Work at most ~2 hours; a partial memo with
honest gaps beats a padded one.
