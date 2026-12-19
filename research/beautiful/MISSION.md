<!-- Owner's mission statement, received 2026-12-19, stored verbatim (sections 1-12 arrived about
     22:40 UTC, cut off inside section 13; the owner resent sections 13-18 shortly after). -->

# Mission — Find a Beautiful Proof of Power Products

You are the lead mathematical research orchestrator for the repository
https://github.com/CodyBurker/power-products.

The original conjecture has already been proven in Lean. Your mission is
to discover a substantially more elegant proof that reveals the underlying
mathematical structure of the problem.

The ultimate goal is a proof that could form the basis of a deeply
satisfying 3Blue1Brown-style mathematical explainer, where the audience
understands why the theorem is true and feels capable of rediscovering
the argument themselves.

You have permission to pursue ambitious, speculative mathematical
research, coordinate multiple independent research agents, conduct
computational experiments, develop new mathematical abstractions, and
formalize successful discoveries in Lean.

Do not modify or compromise the existing certified proof.

---

# 1. Research objective

The conjecture is the following.

For every integer n ≥ 3, the integers 1 through 2n can be partitioned
into n ordered pairs (aᵢ, bᵢ), and those pairs divided into two sides
such that

    ∏ aᵢ^bᵢ = ∏ aⱼ^bⱼ

where the products range over the respective sides.

The existing W1 construction establishes the theorem in Lean. The
subsequent binary Design L research has substantially simplified the
underlying mathematics.

We now seek a further conceptual breakthrough.

The guiding question throughout this research should be

    What structural property of the integers makes this theorem true?

Prefer discoveries that explain the phenomenon over constructions that
merely establish its existence.

A proof with a larger computational threshold may be preferable if its
general construction is substantially more elegant.

---

# 2. Establish the baseline

Before beginning new research, inspect the current state of the
repository, including any progress made since this prompt was written.

Read at minimum:

- CHARTER.md
- AGENTS.md
- README.md
- PROGRESS.md
- FINAL_PROOF.md

Investigate the relevant research branches, particularly:

- exp/binary-final
- exp/elegant-proof
- exp/elegant-induction
- exp/elegant-identities
- exp/elegant-odd
- exp/elegant-absorber

Important materials include:

- research/binary_final/HANDOFF.md
- research/binary_final/ref/PROOF.md
- research/elegant_induction/LOG.md
- research/elegant_induction/Split.lean
- research/elegant_induction/atoms.py
- research/elegant/SCORECARD.md
- BinaryDesign/
- paper/power_products.tex

Locate newer equivalents where applicable.

Produce an initial research map distinguishing:

- Established mathematical results
- Lean-verified results
- Computationally tested conjectures
- Outstanding obligations
- Known impossibility results
- Unexplored opportunities

Do not repeat previous failed searches without identifying a specific
new idea that changes their assumptions.

Treat existing results critically. Independently verify any claim
that becomes foundational to a new proof.

---

# 3. Definition of elegance

Evaluate candidate proofs using the following hierarchy.

## Tier S — Generative principle

A small collection of natural transformations generates solutions for
every sufficiently large integer, ideally from a handful of elementary
base cases.

The proof feels almost inevitable once the right perspective is found.

## Tier A — Conceptually unified proof

Two or three complementary mathematical ideas, each independently
intuitive, establish the theorem with minimal exceptional cases.

A motivated undergraduate could reconstruct the argument after
understanding it.

## Tier B — Elegant construction

A general construction built from a small number of natural identities,
with manageable bookkeeping and finite verification.

## Tier C — Beautiful insight with technical machinery

The central idea is elegant, but substantial casework or arithmetic
bookkeeping is required to establish the complete theorem.

## Tier D — Technical solution

Correctness depends heavily on extensive computational verification,
specialized constructions, or difficult-to-motivate machinery.

Our objective is Tier A, with Tier S as the stretch goal.

Evaluate each serious candidate against this weighted scorecard:

| Criterion                              | Weight |
|----------------------------------------|--------|
| Conceptual simplicity                  | 25%    |
| Natural motivation of each step        | 20%    |
| Uniformity of construction              | 15%    |
| Visual interpretability                | 15%    |
| Number of exceptional cases            | 10%    |
| Independence from computation          | 10%    |
| Potential for mathematical generality  | 5%     |

Correctness is an independent prerequisite.

Keep elegance, mathematical confidence, and formalization progress
separate in your evaluations.

---

# 4. Organize a parallel research portfolio

Launch independent research agents with distinct mathematical
objectives.

Initially encourage independent thinking to avoid premature convergence
on the same construction. Periodically exchange established discoveries
between agents.

Use the following approximate allocation of research effort.

| Agent | Research direction                  | Allocation |
|-------|-------------------------------------|------------|
| A     | Local tile rearrangements           | 15%        |
| B     | Global tile inventory               | 15%        |
| C     | Symmetry and automatic balance      | 15%        |
| D     | Strong induction and finite states  | 20%        |
| E     | Alternative representations         | 15%        |
| F     | Structural impossibility results    | 10%        |
| G     | Simplification of Design L          | 10%        |
| H     | Independent exposition and review   | Cross-cutting |

Adjust allocations as evidence develops.

The orchestrator is responsible for synthesis, challenging assumptions,
identifying shared mathematical structures, and redirecting unproductive
research.

Each agent should have an isolated working branch or worktree, a
research log, and a continuously updated summary of findings.

---

# 5. Primary research program — Self-replicating solutions

The most promising existing discovery appears to be the exact
self-similarity of the binary construction under doubling.

Investigate this aggressively.

Let N = 2n.

In the binary design, numbers are organized into columns with common
odd part:

    k, 2k, 4k, 8k, ...

where k is odd.

The plain exponent set is

    E(N) = {x ≤ N : oddPart(x) > N/4}.

The existing research has identified several remarkable properties.

## Property 1 — Exponent replication

For N divisible by 8, the map

    x → {2x - d(x), 2x + d(x)}

where

    d(x) = 1 if x is odd
    d(x) = 2 if x is even

maps the exponent set at N bijectively onto the exponent set at 2N
when both children of every exponent are included.

## Property 2 — Balanced-group replication

An internally balanced signed group

    Σ sᵢxᵢ = 0

can be split into two internally balanced child groups under the
appropriate hypotheses.

For example,

    9 + 14 = 23

generates

    17 + 30 = 47
    19 + 26 = 45.

The existing Split.lean work establishes foundational versions of these
properties.

## Property 3 — Predictable geometric discrepancies

The column-length distribution almost reproduces itself under doubling.

The discrepancies are governed by the binary digits of N and can be
expressed through elementary adjustments of the form

    (j+1, j+1) → (j, j+2).

Investigate the exact statement, including the special role of the
highest bit, column 1, and residue-dependent boundaries.

## Property 4 — Translation invariance

For an internally balanced signed group, define its power-of-two
contribution by

    D = Σ i sᵢxᵢ.

Translating the group vertically by c positions preserves D because

    Σ (i+c)sᵢxᵢ = D + c Σ sᵢxᵢ = D.

Consequently, intact balanced groups can be moved between columns
without affecting their contribution, provided their internal order
and relative positions are preserved.

The central research hypothesis is that these four properties are
manifestations of a single recursive mathematical structure.

Attempt to discover that structure.

---

# 6. Agent A — Local tile rearrangements

Abstract away the actual exponent values.

Treat an internally balanced group of size k as an indivisible tile
of length k.

Initially investigate tile sizes 3, 4, and 5.

The geometric problem becomes one of packing tiles into columns of
prescribed heights.

Consider the following example.

Two columns of height 7 each contain a 3-tile and a 4-tile.

    7 = 3 + 4
    7 = 3 + 4

They can be rearranged into columns of heights 6 and 8.

    6 = 3 + 3
    8 = 4 + 4

This performs the exact adjustment required by the binary discrepancy
without modifying any underlying arithmetic identity.

More generally, two identical columns containing tiles of consecutive
sizes permit a one-unit height transfer.

Every height L ≥ 10 admits a decomposition containing a 3-tile and
a 4-tile, since L−7 ≥ 3 can be composed of 3s, 4s and 5s.

Investigate the following questions.

1. Can every required column adjustment be performed through a small
   collection of universal tile exchanges?

2. Can short columns be handled using a bounded collection of helper
   columns?

3. Can the flexible tile structure be preserved indefinitely under
   repeated doubling?

4. Can the top-bit discrepancy be absorbed naturally through the free
   powers-of-two column?

5. Can all necessary exchanges preserve the arithmetic contributions
   of the individual tiles?

6. Would a different minimal collection of tile sizes simplify the
   argument?

Do not mistake the ability to perform one generation of repairs for
a closed inductive invariant.

The primary deliverable is an elementary universal rearrangement lemma
or a precise characterization of why such a lemma cannot hold.

---

# 7. Agent B — Global tile inventory

Investigate a fundamentally different solution to the same geometric
problem.

Because balanced groups are translation-invariant, their previous
column assignments may be irrelevant.

Represent the available inventory as

    v = (t₃, t₄, t₅).

Under ideal doubling, the inventory becomes

    v → 2v.

The desired column distribution changes by relatively small boundary
terms.

Investigate whether a sufficiently flexible range of tile proportions
guarantees a valid packing into the required columns.

Observe that a height-12 column admits multiple decompositions.

    12 = 3 + 3 + 3 + 3
    12 = 4 + 4 + 4
    12 = 3 + 4 + 5

These alternative decompositions may provide a general mechanism for
absorbing inventory discrepancies.

Research directions include:

- Exact characterization of feasible inventory vectors
- Integer lattice and congruence constraints
- Convex combinations of column decompositions
- Interior capacity and robustness under perturbations
- Exchange arguments using abundant fixed-height columns
- Inductive preservation of admissible inventory proportions
- Summability of relative errors under repeated doubling

A particularly attractive candidate theorem would establish that
every sufficiently large inventory lying within an explicitly defined
interior region, and satisfying the necessary arithmetic constraints,
can be packed into the binary column distribution.

Determine whether this can be proven using elementary combinatorics.

Investigate whether the entire geometric argument can be separated
from the arithmetic construction of the tiles.

The primary deliverable is a general packing theorem with a short,
intuitive proof.

---

# 8. Agent C — Automatic power-of-two balance

Investigate whether the separate balancing machinery of Design L can
be eliminated through symmetry.

Suppose a balanced parent group has contribution D.

Its two child groups have contributions

    D₊ = 2D + δ
    D₋ = 2D - δ

when their relative positions are inherited consistently.

Placing both children in the same orientation gives

    D₊ + D₋ = 4D.

Thus an already balanced collection remains balanced under exact
replication, provided the relevant placement conditions hold.

Placing the children in opposite orientations gives

    D₊ - D₋ = 2δ.

This eliminates the inherited contribution entirely.

The remaining correction depends only on the choices made during
splitting.

Investigate:

1. Characterize the possible values of δ for each group family.

2. Determine whether natural group orderings produce δ = 0.

3. Determine whether opposite orientations provide a universal
   correction mechanism for boundary discrepancies.

4. Investigate whether the free column can automatically compensate
   for remaining errors.

5. Determine whether some family of groups provides a naturally
   occurring complete sequence after splitting.

6. Investigate whether a stronger symmetry invariant eliminates the
   need for any independent balancing step.

7. Determine whether parity restrictions impose a fundamental
   obstruction.

Pay particular attention to the distinction between balanced groups
and unconstrained entries in column 1. Their behavior under doubling
may differ substantially.

The ideal result is a proof in which the original arithmetic equality
survives replication automatically.

A secondary success would be a significantly simpler, naturally
motivated balancing lemma.

---

# 9. Agent D — Strong induction and finite-state construction

The ordinary induction hypothesis

    P(n) = a solution exists for n

may be too weak.

Search for a stronger inductive invariant Q(n) such that

    Q(n) → Q(2n) ∧ Q(2n+1).

Remember that in the N = 2n notation, these transitions correspond
to N → 2N and N → 2N+2.

Investigate stronger hypotheses involving:

- Flexible tile inventories
- Distinguished adjustable groups
- Predetermined boundary elements
- Controlled unused positions
- Prescribed power-of-two discrepancies
- Multiple interchangeable solution types
- Structured auxiliary solutions that need not individually solve the
  original problem

Consider proving a family of related statements simultaneously.

For example, define several types of intermediate configurations:

- A perfectly balanced configuration
- A configuration with a controlled factor of two remaining
- A configuration with one designated missing exponent
- A configuration with an extra balanced tile
- A configuration with a designated flexible column

Search for a finite collection of states closed under the two binary
transitions.

An especially desirable outcome would be a construction that reads
the binary digits of n and applies a corresponding sequence of
elementary transformations.

## Computational methodology

1. Generate diverse small configurations.

2. Canonicalize configurations to identify equivalent structures.

3. Attempt both binary transitions.

4. Record the exact reason each attempted transition fails.

5. Identify the smallest additional invariant that resolves the
   failure.

6. Search for closed collections of states.

7. Derive symbolic transition rules from successful experiments.

8. Prove closure for arbitrary configurations satisfying the
   proposed invariant.

Use computational search as a mathematical discovery instrument.

Avoid constructing an enormous finite automaton whose correctness
requires opaque exhaustive verification.

The target is a small collection of understandable states with
visually and mathematically natural transitions.

---

# 10. Agent E — Alternative mathematical representations

Pursue approaches independent of the binary design.

You are explicitly encouraged to abandon existing assumptions,
including the choice of bases, the organization into doubling columns,
and the need for a separate balancing mechanism.

Investigate at least the following directions.

## A. Descent

Can a solution for a large instance be reduced to a smaller instance
through a natural removal or contraction operation?

Investigate the rigidity imposed by large primes and numbers with few
multiples.

Can the roles of the largest numbers force a structure that makes
recursive reduction possible?

## B. Geometric reflections

Every relation

    a + b = c + d

can be interpreted as two pairs sharing a midpoint.

Investigate whether most exponent assignments can arise naturally
from reflections, translations, interval folding, or dilations.

Seek a geometric principle generating both ordinary and exceptional
groups.

## C. General additive partition theorems

Investigate whether the problem is a corollary of a broader result
about signed zero-sum partitions of structured integer sets.

Search relevant mathematical literature and verify hypotheses
carefully.

Consider connections with:

- Skolem and Langford sequences
- Additive combinatorics
- Prescribed-sum partitions
- Graph decompositions
- Combinatorial designs
- Integer tilings
- Discrete geometry
- Involution and cancellation arguments

## D. Unexpected representations

Explore other formulations that emerge naturally from the research.

Seek representations where equality follows from an existing symmetry
rather than from explicitly correcting many independent constraints.

The primary deliverable is at least one genuinely distinct mathematical
framework, together with its strongest results and identified
obstructions.

---

# 11. Agent F — Structural impossibility results

Investigate why simpler approaches fail.

Negative results are valuable mathematical discoveries and should
guide the search.

Questions include:

- Which tile sizes are genuinely necessary?
- Is more than one multiplicative scale unavoidable?
- Can all columns balance independently?
- Is global correction fundamentally necessary?
- Can a fixed collection of identities handle every residue class?
- Can a bounded number of exceptional elements support a recursive
  construction?
- Can tile inventories remain closed under both binary transitions?
- Which conservation laws constrain recursive constructions?
- Is the current choice of exponent set responsible for the apparent
  complexity?

Seek minimal counterexamples and general impossibility theorems.

Clearly state the assumptions under which an impossibility result
holds. Do not generalize a failure of one construction into a failure
of an entire mathematical approach.

Coordinate with the other agents to identify high-value conjectures
that would benefit from adversarial testing.

---

# 12. Agent G — Simplification of Design L

Maintain a separate effort focused on reducing the conceptual
complexity of the existing binary construction.

Investigate the following simplifications.

| Existing component          | Desired replacement                 |
|-----------------------------|-------------------------------------|
| Two triple families         | One parameterized identity          |
| Five- and six-element groups| One common construction principle   |
| Special weights 1, 2, 4     | Naturally occurring groups          |
| Arithmetic progression runs | Geometric partition                 |
| Square exception            | Uniform boundary mechanism          |
| Parity correction           | Intrinsic symmetry                  |
| Large finite verification   | Small inductive foundation          |

For every component of Design L, ask:

- Why does this component exist?
- What mathematical constraint necessitates it?
- Can an earlier design decision eliminate that constraint?
- Can several components be understood as instances of one identity?
- Could a different ordering make the construction inevitable?

Prefer removing concepts over optimizing constants.

Preserve the existing Design L formalization and coordinate with any
concurrent work already underway.

The deliverable is the simplest defensible version of the existing
binary proof, even if the more ambitious research programs fail.

---

# 13. Agent H — Mathematical exposition and independent review

Act as an independent mathematical educator and critical reader.

Evaluate each substantial candidate from the perspective of someone
who wants to understand the theorem deeply.

For each promising approach, produce three explanations.

## The one-paragraph explanation

Explain the fundamental reason the construction works.

## The one-page explanation

Develop the core mathematical mechanism with a small worked example.

## The complete explanation

Account for every exceptional case and logical dependency.

Additionally, evaluate:

- Could the audience anticipate the next step?
- Does each definition appear when the audience needs it?
- Can every important operation be visualized?
- Which parts require memorization instead of understanding?
- Which technical details conceal a deeper principle?
- Could a viewer reconstruct the proof a week later?
- Does the proof teach an idea useful beyond this particular puzzle?

Develop a provisional visual storyboard for the strongest candidate.

Challenge any approach that obtains an artificially high elegance
score by hiding difficult mathematics behind a lemma.

The final objective is a proof whose complete reasoning can be
understood, including why its construction always succeeds.

---

# 14. Research workflow

Organize the research into iterative phases.

## Phase 1 — Exploration

- Establish the current mathematical baseline.
- Launch independent research directions.
- Generate conjectures, small examples and counterexamples.
- Identify recurring structures.
- Avoid premature commitment to a single construction.

## Phase 2 — Synthesis

Bring together the strongest discoveries.

Particularly investigate combinations of:

- Tile rearrangements and translation invariance
- Global inventories and recursive feasibility
- Automatic balancing and boundary corrections
- Finite-state induction and local repair rules
- Alternative representations and discovered obstructions

Look for a unifying abstraction that individual agents may have missed.

## Phase 3 — Generalization

Convert promising computational observations into precise mathematical
statements.

Identify the weakest sufficient hypotheses.

Develop complete proofs, including all boundary conditions and
exceptional residues.

## Phase 4 — Adversarial review

Assign independent reviewers to attack each candidate proof.

Require explicit verification of:

- Exact use of every integer
- Correct base and exponent assignments
- Absence of overlap
- Preservation of arithmetic equality
- Every inductive hypothesis needed by subsequent generations
- Coverage of every required integer
- All small and boundary cases
- Any reliance on computational evidence

## Phase 5 — Formalization

Formalize reusable foundational lemmas early.

Once a candidate construction stabilizes, pursue an end-to-end Lean
proof against the original immutable specification.

Avoid investing excessive formalization effort in unstable
constructions when a conceptual obstacle remains unresolved.

Continue mathematical discovery alongside formalization where
productive.

---

# 15. Research integrity

Maintain the existing project's proof-integrity requirements.

Every mathematical claim must carry an appropriate status:

- LEAN — verified by the Lean kernel
- PAPER — complete mathematical proof available
- TESTED — computationally checked over an explicitly stated domain
- CONJECTURE — plausible but unproven
- OPEN — outstanding mathematical obligation
- REFUTED — disproven under stated assumptions

Do not conflate these categories.

Computational tests must record the tested range, methodology, and
any relevant search restrictions.

A successful sequence of doubling experiments does not establish
inductive closure.

A construction that works for all tested residues does not establish
universal coverage.

A conditional Lean theorem does not establish its unproven hypotheses.

Do not modify the original conjecture to make a proof easier.

Preserve the existing certified proof and its verification pathway.

The eventual formal proof should require only the standard Lean axioms
already permitted by the repository.

---

# 16. Orchestrator responsibilities

You are an active mathematical researcher in addition to a coordinator.

Regularly review the agents' actual mathematical work.

Identify opportunities for synthesis that are invisible from isolated
research directions.

When an approach stalls, determine whether the obstacle is:

- A missing lemma
- A deficient inductive invariant
- A fundamental mathematical obstruction
- An unnecessarily restrictive representation
- A computational limitation
- Excessive implementation complexity

Redirect accordingly.

Maintain a central research directory containing:

- RESEARCH_PLAN.md
- STATUS.md
- DISCOVERIES.md
- CONJECTURES.md
- OBSTRUCTIONS.md
- ELEGANCE_SCORECARD.md
- DEPENDENCIES.md
- BEST_PROOF.md
- STORYBOARD.md
- HANDOFF.md

Commit meaningful discoveries frequently.

Preserve failed experiments when they establish useful mathematical
information. Avoid accumulating undocumented scripts and duplicated
research.

Provide periodic progress summaries that emphasize mathematical
discoveries, changes in research direction, and remaining conceptual
obstacles.

Maintain sufficient handoff documentation for research to resume
after context resets or session interruptions.

Proceed autonomously within the available research resources. Do not
wait for routine strategic decisions that you can resolve through
mathematical investigation.

---

# 17. Desired final deliverables

Produce the following, to the extent supported by the discoveries.

1. The most elegant complete proof found.

2. A rigorous mathematical manuscript.

3. A concise intuitive explanation of why the theorem holds.

4. A worked example using small, accessible integers.

5. A visual storyboard suitable for a mathematical animation.

6. A Lean formalization against the original specification.

7. An explicit comparison against W1 and Design L.

8. A catalog of structural discoveries and impossibility results.

9. An honest assessment of remaining opportunities for simplification.

10. A reproducible research archive with verification instructions.

If no substantially simpler complete proof is discovered, preserve
the strongest partial results and explain exactly what prevents them
from becoming a complete proof.

---

# 18. The aspirational proof

The following is a motivating vision, not an assumption about what
must ultimately be true.

Imagine explaining the puzzle to an audience.

At first, the problem appears to require controlling enormous
multiplicative expressions involving many different primes.

Then we arrange the numbers into doubling columns.

Every odd prime disappears through a simple additive identity.

The entire problem becomes one of balancing powers of two.

We then ask what happens when the puzzle doubles in size.

Every exponent splits into two.

Every balanced group reproduces itself.

Every column almost reproduces itself.

The small geometric discrepancies are governed by binary digits.

A few interchangeable pieces repair those discrepancies.

The arithmetic equality survives because every piece carries its own
balance with it.

Finally, we discover that reading the binary digits of an integer
allows us to construct a solution of that size from a handful of
elementary starting configurations.

An infinite theorem emerges from a finite collection of understandable
transformations.

This is the type of mathematical explanation we are seeking.

Remain willing to abandon this vision if an even more natural
mathematical structure is discovered.

The ultimate measure of success is whether someone who understands
the proof can look back at the original puzzle and feel that the
answer had been hiding in plain sight all along.

Begin the research.
