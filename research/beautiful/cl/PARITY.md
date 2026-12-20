# PARITY — the closure as linear algebra over F₂, as a graph, and as a general theorem (Agent CL, 2026-12-20)

Answers the owner's adjustment 3, §2 (F₂), §3 (graph), §4 (general closure theorem). Notation,
layout and rules are those of `CLOSURE.md` §4.1 (unchanged). Labels: PAPER / TESTED / REFUTED.

## 0. The answer in one paragraph

Yes: the parity part of the closure is exactly a linear system over F₂ on a graph with five
vertices and four edges, and it replaces the residue table. The free runs R1, R2, R3 form a
path R1 —(h)— R3 —(t)— R2; R4 and W hang on a *sink* (the cell 1) by one edge each. The
system has exactly three conservation laws, one per component of the graph without the sink,
and each is a one-line count that holds for every n:

    (L1)  |R1| + |R2| + |R3| ≡ ε            (the square is the only defect of the path)
    (L2)  |R4| ≡ |O|                         (R4 is odd iff the O chain has odd length)
    (L3)  |W| + ι ≡ |V| + m′ + ε             (the cell count, read on the V chain)

and the frame (cells vs exponents) says the sink accepts exactly the pair
(|R4| mod 2, free V mod 2): nothing, z odd, z even, or the triple 1 + V-top = O-top. The
canonical solution is "clear the leaves of the path, then take the odd tops". What the F₂ model
does **not** see is one further bit (the number of O-dominoes mod 2, i.e. the class of the free
set in the tiling group Z/4 ⊕ Z/2), which decides whether the window quad is used, and the
geometry (positions), which is a separate, easy question with slack ≤ 3 places per run.

## 1. State and slides (PAPER)

**Vertices.** The free runs of the layout of CLOSURE §4.1 with all slides off (h = t = 0, no
element given to the cell 1, the hole p² *filled in*): R1, R2, R3, R4 in the O chain, W in the
V chain. (The fives' domino D is a sixth run; it always has two elements and no slide touches
its length, so it is omitted.) The state is the parity vector

    r = (|R1|, |R2|, |R3|, |R4|, |W|) mod 2 ∈ F₂⁵.

**Slides and their exact effect on the lengths** (from the table of CLOSURE §4.1; each line is
verified by substituting the formulas, and `parity.py` evaluates the same formulas):

| slide | what moves | Δ|R1| | Δ|R2| | Δ|R3| | Δ|R4| | Δ|W| | effect mod 2 |
|---|---|---|---|---|---|---|---|
| (h): 0 → 1 | the lowest C-triple is given up, the A-run gets one more triple (c − 1, a + 1) | +1 | +2 | −1 | −2 | 0 (W moves up one place) | (1, 0, 1, 0, 0) |
| (t): 0 → 1 | the O-part of the six block moves down one place | 0 | −1 | +1 | 0 | 0 | (0, 1, 1, 0, 0) |
| (θ): N − 1 leaves | the top of R4 goes to the cell 1 (z), or into {1, N−2 ‖ N−1} | 0 | 0 | 0 | −1 | 0 | (0, 0, 0, 1, 0) |
| (ζ): top of W leaves | the top of W goes to the cell 1 (z) | 0 | 0 | 0 | 0 | −1 | (0, 0, 0, 0, 1) |

**Lemma P1 (each slide is a legal transformation of the families).**

* (t): both forms of the window identity are zero-sum on the six exponents of [y, y + 7]:
  y ≡ 1 (mod 4): (y+1) + (y+2) + (y+6) = y + (y+4) + (y+5); y ≡ 3 (mod 4):
  y + (y+4) + (y+7) = (y+2) + (y+3) + (y+6). With y₀ = x₀ − 1 (≡ 1) the V-elements of the k-th
  window are x₀ + 8k, x₀ + 8k + 4; with y₀ = x₀ − 3 (≡ 3) they are the same two numbers. The
  O-elements are y₀ + 8k + {0, 2, 4, 6}: the same block, one place lower. Nothing else moves.
* (h): the families of CLOSURE §4.1 are defined for both values of h, with c = c₀ − h,
  a = a₀ + h (c₀, a₀ the values at h = 0); S is still used exactly (a + ε + 2c + h + 2ι = |S|).
  Going from h = 0 to h = 1 removes the C-triple (s′₀, b′₀, v′₀): s′₀ becomes the next element
  of the A-run's s-block (or the new e), b′₀ = τ + 2 becomes the top of R1, v′₀ becomes the top
  of W; the A-run's new triple pushes x₀ up by 4, so the six block and the bottoms of W and R3
  move up by 4, the A-run's b-block, the domino, the fives and the bottom of R4 by 4 as well,
  and b_low by 2. Substituting in the length column of §4.1 gives the row above.
* (θ), (ζ): the cell 1 has level 0 and 1^z = 1, so z may be any exponent; taking the *top*
  element of a run keeps it a run. For n ≡ 2 (mod 8), {1, N − 2 ‖ N − 1} is a zero-sum triple
  (1 + (N−2) = N−1), N − 2 = 2τ is the top of V, and the C-run's v′ block is placed one place
  lower (the term −4ι in v′_j; c₀ contains −2ι): in the table this is already built in, R4
  ends at N − 3 and W at 2τ − 4 − 4c. ∎

**Lemma P2 (affine, independent of the size of n).** With c₀ = |S| − m′ − ε − 2ι:

    |R1| ≡ c₀ + h,   |R2| ≡ 1 + (τ+3)/2 + c₀ + t,   |R3| ≡ (σ−1)/2 + m′ + c₀ + h + t,
    |R4| ≡ (N − 3σ − 1)/2 + θ,   |W| ≡ c₀ + ι + ζ      (mod 2).

So r(h, t, θ, ζ) = r⁰ + h·(1,0,1,0,0) + t·(0,1,1,0,0) + θ·e₄ + ζ·e₅: the effect vectors are
constants (they do not depend on n at all), the slides commute and do not interact mod 2, and
r⁰ depends on n only through σ, τ, |S| mod small powers of 2 and the parity of m — hence only
on n mod 8 (the parity of m is forced by the cell count, CLOSURE §4.2 step 5). *Proof:*
substitute c = c₀ − h, a = m′ − c₀ + h in the lengths of §4.1. ∎

One interaction exists at the level of *rules*, not of effects: (h) changes a, hence x₀ and
b_low, so the rule "(t): y₀ ≡ b_low (mod 4)" must be read after h is fixed. And one does not:
the bottom of R1 is τ − 4ι − 2c₀ + 2 for both values of h (slide (h) only adds τ + 2 at the
top), so whether the square p² ≤ N/2 lies in R1 does not depend on h.

## 2. The graph and its conservation laws (PAPER)

                 (h)        (t)
           R1 ———————— R3 ———————— R2            R4 ——(θ)—— [cell 1] ——(ζ)—— W

An edge toggles the parities of its two ends; an edge into the sink toggles one run and hands
one exponent to the cell 1 (or to the 1-triple). Without the sink the components are
{R1, R2, R3}, {R4}, {W}; the sum of the parities over a component is unchanged by every slide.
The three sums are computed once and for all:

**(L1) |R1| + |R2| + |R3| ≡ ε.** The runs R1, R2, R3 and the blocks b′ (c elements) and sixes
(4H elements) fill the O-interval strictly between the top of the s′ block and the lowest b of
the A-run. S is used from the bottom without a gap, so the top of the s′ block is
σ + 2(a + ε + c) − 2, and the lowest b is s_{a−1} + v_{a−1} = (σ + 2a − 2) + 2σ, because the
A-run's v-block starts at the bottom 2σ of V. Their difference is 2σ − 2ε − 2c, so the interval
holds σ − ε − c − 1 odd numbers and the three runs hold σ − ε − 2c − 1 − 4H ≡ ε of them
(σ is odd). *No count of columns enters.* ∎

**(L2) |R4| ≡ |O| (mod 2)** (before θ). Every family uses an even number of O-elements (A- and
C-triples two each, sixes four, the gadget e and p²), the domino has two, and by (L1) the path
holds an even number once the hole p² is removed; R4 is what is left of O. ∎
(|O| = (N − 1 − σ)/2 + 1 is odd exactly for n mod 8 ∈ {1, 2, 4, 7}: CLOSURE §4.2 step 4 is the
same statement computed directly.)

**(L3) (free V) = |W| + ι ≡ |V| + m′ + ε (mod 2)** (before ζ; for n ≡ 2 the freed top N − 2
counts as free). The V chain is used once per triple and five of the two runs (m′ of them),
twice per six, once by the gadget (2e). ∎ The right-hand side involves the parity of m, which
is forced by the cell count (m ≡ number of tiled cells); evaluated, free V is odd exactly for
n mod 8 ∈ {0, 2, 3, 5} (CLOSURE §4.2 step 5).

**The sink.** What the cell 1 can absorb is fixed by the frame, not by us (G §1, F's T5/A2):
nothing for n ≡ 6 (the cell 1 carries 2^t), one exponent z for n ≡ 0, 1, 3, 4, 5, 7, and for
n ≡ 2 the two exponents that form a zero-sum triple with the number 1, necessarily one of each
chain (1 + x = x + 1). Comparing with (L2), (L3):

| (\|R4\|, free V) mod 2 | classes n mod 8 | the cell 1 | sink edges used |
|---|---|---|---|
| (0, 0) | 6 | 1^(2^t), nothing loose | none |
| (1, 0) | 1, 4, 7 | z odd | θ: z = N − 1 |
| (0, 1) | 0, 3, 5 | z even | ζ: z = top of W |
| (1, 1) | 2 | the triple 1 + (N − 2) = N − 1 | θ and the V-top: both tops |

So **the sink takes exactly the odd tops**, in every class, and the four kinds of behaviour of
the cell 1 are the four values of a pair of parities. This is forced: the loose exponents must
contain an odd number of odd elements iff |O| is odd (all tiles have an even number of odd
elements) and their total number is fixed by the cell count; (L2), (L3) are these two global
laws read on the layout. The agreement of the table is therefore a theorem, not a coincidence
(and it is verified line by line in CLOSURE §4.2).

## 3. Solvability and the canonical solution (PAPER)

**Theorem P (parity feasibility).** Let d ∈ F₂⁵ be the target: d = e_j if the square lies in
the run R_j (j ∈ {1, 2, 3}; ε = 1), d = 0 if ε = 0. The system

    r⁰ + h·(1,0,1,0,0) + t·(0,1,1,0,0) + θ·e₄ + ζ·e₅ = d

has a solution (h, t, θ, ζ) ∈ F₂⁴ for every n, it is unique, and it is given without search by

    h = r⁰₁ + d₁,     t = r⁰₂ + d₂,     θ = r⁰₄,     ζ = r⁰₅

(clear the two leaves R1, R2 of the path; R3 is then right by (L1); the sink takes the odd
tops). In the words of CLOSURE §4.1: (h) "c ≡ [square in R1]", (t) "R3 ≡ [square in R3]"
(equivalent to clearing R2, by (L1)), (top). ∎

*Proof.* The image of the slide vectors is {r : r₁ + r₂ + r₃ = 0}, so the system is solvable
iff r⁰₁ + r⁰₂ + r⁰₃ = d₁ + d₂ + d₃, which is (L1) when the square lies on the path. Uniqueness:
the four vectors are independent. That θ and ζ are *allowed* to take the values r⁰₄, r⁰₅ is
the sink table of §2. ∎

Consequences, each answering a point of adjustment 3 §2–§3:

* *Effects independent of the magnitude of n*: PROVED (Lemma P2).
* *The eight classes come from few binary decisions*: PROVED. The data are the four bits
  (r⁰₁ + d₁, r⁰₂ + d₂, r⁰₄, r⁰₅) = (h, t, θ, ζ) and ε. As functions of n mod 8 (square in R1):

  | n mod 8 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
  |---|---|---|---|---|---|---|---|---|
  | h | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 |
  | t | 1 | 1 | 0 | 1 | 0 | 0 | 1 | 0 |
  | θ | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 1 |
  | free V odd | 1 | 0 | 1 | 1 | 0 | 1 | 0 | 0 |

  (TESTED: the columns are the cases printed by `closure.py`, §6 of CLOSURE; classes 0 and 3,
  and 4 and 7, behave identically.) But the table is **not needed**: the rule reads the four
  bits off the layout ("is c even? is y₀ ≡ b_low mod 4? is the top run odd? is W odd?").
* *Necessary conditions = conservation laws*: PROVED: exactly (L1), (L2), (L3), one per
  component; (L1) is local geometry, (L2) is the odd-element count, (L3) is the cell count.
* *Every admissible initial vector is in the span*: PROVED in the form "every r⁰ satisfying
  (L1) is reachable", and (L1) always holds.
* *Canonical solution without search*: the unique solution above; the path is its own
  spanning tree.
* *Square and exponent 1 by the same argument*: PROVED. The square is a defect on the path
  (it is why the path's law reads ε instead of 0) and may be **moved along the path**: it can
  sit in R1, R2 or R3, and only d changes (TESTED: `sqscan.py`; `closure.py --prule=g` puts it
  in R2). The exponent 1 is the sink opening both of its edges at once.

Limits (what the model forbids — REFUTED variants):

* The square cannot sit in R4 with these slides when z is even (n ≡ 5 mod 8): d = e₄ would
  need r⁰₄ + θ = 1 while the path would have defect ε = 1 with no hole (law (L1) violated).
  (For z odd one could re-attach the sink edge to the odd run of the path; not used.)
* The graph is **not connected and cannot be made connected**: a slide never changes the
  number of O-elements used by the families, so no slide joins an O-run to W; only the
  exponent 1 (one element of each chain) links the two chains, and it is available only for
  n ≡ 2 (mod 8). Connectivity is not needed: each component's law holds identically.
* (h) is an edge only mod 2: it is not "one element moving from R3 to R1" (R2 gains two and
  R4 loses two as well, W shifts). (t) is literally one element moving from R2 to R3.

## 4. Where the model stops being linear (PAPER)

1. **The second level: one more bit.** After the slides every run is even, and the free set X
   is a union of dominoes. Whether the dominoes pair up is decided by o = number of O-dominoes
   mod 2 (equivalently |X ∩ O| mod 4, equivalently o₁(X) mod 2 in the type law, CLOSURE §2.2).
   No slide changes it: the slides conserve |X ∩ O|, and the sink removes a fixed number of
   elements. It is not a function of n mod 8 but of n mod 16 (|X ∩ O| = |O| − 2m′ − 4H − 2ε − θ,
   and |O| mod 4 needs n mod 16; TESTED: the window quad is used iff
   n mod 16 ∈ {0, 2, 3, 5, 6, 9, 12, 15}, n ∈ [440, 2200)), and it is an invariant with values
   in Z/4, not in F₂: the class of X in the tiling group Z/4 ⊕ Z/2. The repair is not a slide but a tile: the window quad, forced by the type law.
   **So the complete state is (r ∈ F₂⁵, o mod 2): five parities killed by four slides thanks
   to three laws, plus one bit answered by one window quad.**
2. **A slide that changes the number of runs.** None of (h), (t), (θ), (ζ) does (they move
   ends). The hole does: it cuts its run in two. The model stays linear if the vertex is the
   run *with the hole filled in* and its target parity is 1; then the two sides have equal
   parity, and the hole pair {p² − 2, p² + 2} (or nothing) makes both even. This is the only
   place where a non-slide local tile is needed at the first level.
3. **Geometry needed by later steps.** The window quad needs the bottom of W inside R3: R3
   starts at W₀ − 1 − 2t, so slide (t) changes *which* of the two window forms is used, never
   its availability; and (h) moves W and R3 together. The fives need F pairs of difference 4
   (V-dominoes, the hole pair, re-cut O-blocks): unaffected.
4. **Slack.** Each slide moves any block end by at most 2 places, all slides together by at
   most 3. So if at h = t = θ = ζ = 0 every run has at least 3 more elements than it must keep
   (R3: 4; W: 2; R1: the square and its neighbours; R2, R4: 0), all slides are simultaneously
   feasible. In the design the runs have ≥ N/40 − O(log N) elements (CLOSURE §4.4).

## 5. The general closure theorem (PAPER) — three independent questions

The mechanism does not use Power Products. Formulated so that each part can be stated and
proved (and formalised) separately:

**Setting.** O = odd integers, V = integers ≡ 2 (mod 4) (any affine image x ↦ λx + μ works: the
notion of quad is affine-invariant). A *layout with slides* is a family of finite sets
X(x) ⊂ O ∪ V, x ∈ F₂^E, together with a finite graph Γ = (R ⊔ {sink}, E) such that
(i) X(x) is the disjoint union of runs R_v(x), v ∈ R, of lengths
ℓ_v(x) = ℓ_v(0) + Σ_e a_{v,e} x_e with integers a_{v,e}, a_{v,e} odd iff v is an end of e;
(ii) an edge into the sink removes one end element of its run.

**A. Parity feasibility (graph theory).** For a target d ∈ F₂^R there is x with
ℓ(x) ≡ d (mod 2) iff for every component K of Γ not containing the sink
Σ_{v∈K} ℓ_v(0) ≡ Σ_{v∈K} d_v. If Γ is a forest, x is unique up to the sink's choices and is
found by clearing leaves. *(Standard: the image of the incidence map is the set of vectors
with even sum on every sink-free component.)*

**B. Geometric feasibility (slack).** If ℓ_v(0) ≥ λ_v + Σ_e |a_{v,e}| for all v, then
ℓ_v(x) ≥ λ_v for all x: every combination of slides keeps every run at least λ_v long.
*(Trivial; the content in an application is (i): that each slide is a legal move, Lemma P1,
and the lower bounds on ℓ_v(0), CLOSURE §4.4.)*

**C. Arithmetic closure (CLOSURE Theorem 3, restated without runs).** Let X ⊂ O ∪ V be finite
and suppose X is the disjoint union of o pairs {x, x + 2} ("O-dominoes"), v pairs {y, y + 4}
with y even ("V-dominoes") and p pairs {x, x + 4} with x odd ("hole pairs"). Let f ≥ 0 with
|X| ≡ 2f (mod 4), and suppose
 (W) if o is odd, there is a V-domino {w, w + 4} in the list such that {w + 1, w + 3} is an
     O-domino of the list, or {w − 1, w + 1} and {w + 3, w + 5} both are;
 (R) apart from the O-dominoes named in (W), the list contains at least
     max(0, (f − v − p + [o odd])/2) disjoint pairs of O-dominoes of the form {x, x + 2},
     {x + 4, x + 6}. *(Corrected after RV's E1: the window quad consumes one V-domino, so one
     more pair of difference 4 may have to come from a re-cut; the earlier text had
     (f − v − p)/2.)*
Then X is the disjoint union of f pairs of difference 4 and of quads {a, b ‖ c, d},
a + b = c + d. Moreover a quad of type o + o′ = v + v′ is unavoidable when o is odd.

**General closure theorem.** If a layout with slides satisfies A (the component sums match a
target d supported on runs with one hole each), B (slack) and, for the x given by A, the two
local hypotheses (W) and (R) of C, then X(x) minus the sink's elements and the holes is a
disjoint union of quads and f pairs of difference 4.

*Proof.* A gives x with all runs even except the holed ones, whose two sides have equal
parity; hole pairs make them even; cut into dominoes; apply C. ∎

For Power Products: Γ is the graph of §2, A is Theorem P (laws (L1)–(L3)), B is CLOSURE §4.4,
C's (W) holds at the bottom of W and (R) with a margin ≈ N/25 blocks against N/120 needed.

**Is this the weakest natural hypothesis?** C is sharp in its parity part (the type law makes
(W)'s mixed quad necessary) but (W) asks for a *nested* window, the simplest mixed quad; any
o + o′ = v + v′ with the right offsets would do (CLOSURE §3.3). Without evenness there is no
congruence criterion at all (CLOSURE N1): odd runs need partners within reach. So "make every
run even first" is not a convenience; it is what turns a geometric matching problem into the
two-line statement C.

**For Lean.** C is a statement about a `Finset ℤ` and three lists of pairs; its proof is the
case split of CLOSURE §3.2 (re-cut, window). A is `∃ x, incidence x = r + d` on a path with
two edges and two pendant edges: for this graph it is four `decide`-able parities. The
application needs Lemma P2 as `ZMod 2` identities in (σ, τ, |S|, m′, c₀, H) and the three
laws; (L1) and (L2) are ring identities after writing σ = 2σ′ + 1, and (L3) uses
m ≡ Σ heights (mod 2).

## 6. Negative findings about the proposed representations (kept on purpose)

| proposal (adjustment 3) | verdict |
|---|---|
| every slide transfers one element between two runs | REFUTED for (h) (lengths change by +1, +2, −1, −2); true mod 2, which is all the argument uses |
| the graph can be made connected by design | REFUTED: O-parity and V-parity are separately conserved by all slides; only the 1-triple joins the chains |
| odd vertices are paired along paths | not what happens: the path never has two odd vertices to pair; it has the *one* defect ε, which is moved to where the square is. The pairing picture applies to the sink: the odd tops are "paired with the cell 1" |
| a residue table can be replaced by one structural theorem | CONFIRMED: Theorem P + the sink table (which is itself the two global counts) |
| the same argument handles the square and the exponent 1 | CONFIRMED (defect on the path; double sink edge) |
| closure is *fundamentally* F₂ linear algebra | PARTLY: the first level is; the second level is the Z/4 ⊕ Z/2 tiling group and needs one tile (window quad), not a slide; positions are inequalities |
| a three-line table would be simpler | for *using* the rule, yes: "c even; y₀ ≡ b_low (mod 4); take the odd tops" is three lines and needs no graph. The graph earns its place by explaining why three lines suffice and why they always succeed |

## 7. Verdict after the formalisation: does the F₂ / graph language remove more than it adds?

**For the proof of the fixed design: no. For designing and explaining: yes.** Evidence:

* *What a formal proof of Theorem 4 actually needs.* The kernel-checked proof is LN's
  `Slide/Parity.lean` on `exp/slide-lean` (commit 4a379d5, `parity_obl : ParityObl`, 148 lines;
  LEAN by LN's report, not re-checked by CL): a structure of closed forms and residue flags, the
  cell count, and then six parity lemmas, each closed by linear arithmetic (`omega`). No graph,
  no vector space, no state "with all slides off" appears; the slides h and t are just two
  defined numbers. My own draft `cl/lean/Slide/Parity.lean` has the same shape (26 layout
  equations in additive form, six short parity lemmas) plus the abstract slide-graph lemma
  (connected + even total defect ⟺ reachable, `mem_reach_iff`, about 45 lines, used by no other
  declaration); **that draft is NOT kernel-checked** (the Lean process was killed, exit 137,
  before finishing) and is superseded by LN's file. Formalising the graph instance (state at
  h = t = 0, Lemma P1's legality, Lemma P2's effect vectors) would be strictly more work than
  the direct proof, for the same statement. So in Lean the graph language adds complexity.
* *What the F₂ model does not give at all*: the second-level bit. The closure needs
  |X| ≡ 2F (mod 4), i.e. the count **3m + 2F + 2H + 1 + 2ε ≡ n + ι (mod 4)**, and the window
  quad when the number of O-dominoes is odd. Both live in the tiling group Z/4 ⊕ Z/2, not in
  F₂^runs. A proof organised around the graph still needs this separate count.
* *What it does give*: (i) the three laws (L1)–(L3) replace the two eight-row residue tables in
  the **explanation** (each law is one count valid for all n; the tables reappear only if one
  wants the values of h, t, θ); (ii) it predicts the effect of a design change without
  recomputation — the free-sixes variant (FREE6.md) is "contract the edge (t)", and the law
  |R1| + |R23| ≡ ε is read off; the negative result N2 (the flush layout's run P is an isolated
  odd vertex, so no slide can fix it) was found the same way; (iii) it says why two binary
  choices suffice and always succeed (a path with one defect), which a table cannot say.
* *The general closure theorem (§5)* is honest packaging: A (graph parity) is a standard fact
  and trivial on a forest; B (slack) is a list of inequalities; the only part with content is C
  (even runs + enough blocks outside the window ⟹ f pairs and quads), which is CLOSURE
  Theorem 3 — and that is the part that was wrong in its first version (RV's E1) and is now
  LEAN in its part (a) (`closure_runs`). The separation A / B / C is the useful thing: it is
  exactly LA's split into `ParitySpec` / `PositionSpec` / the closure lemma.

Recommendation: one picture (the path with the sink) and the three laws in the manuscript and
the explainer; plain arithmetic in Lean.
