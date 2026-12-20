# NARRATIVE.md — could a viewer have invented this proof? (Agent N)

**PRELIMINARY — a discovery aid, to be re-derived from the verified Lean proof.**

Sources: my own cold start (`COLD.md`, written before reading any construction), then
`cl/CLOSURE.md` (primary layout §4.1), `g/TILING3.md` §1–3, 6, 7, `u/UNIFY.md`, `f/ROUND2.md`,
`sq/SQUARE.md`, `ln/SUMMARY.md`, `LEAN_MAP.md`, `COMPARISON.md`. I re-implemented the selected
construction from the text (`scripts/build.py`, no search) and checked it against the original
statement for every n in [438, 8000] (0 failures) and at its smallest working n = 39.

Status tags per stage: **LEAN** (kernel-checked, name from `LEAN_MAP.md`), **CAND** (candidate
paper argument, not in Lean), **TESTED** (my scripts). "Invented?" grades how a viewer gets there:
**forced** (no alternative), **natural** (the obvious next move), **nudge** (natural after one
hint), **shown** (must be presented; cannot be found in the time of a video).

Contents: I. the discovery path, stage by stage (five questions each) · II. the minimalist's
interrogation of every definition, constant, identity, exception · III. the arbitrary-feeling
steps, with proposals ranked by what they would save in the formal proof · IV. the owner's
hypothesised beats against what I found; where a viewer could not have invented it.

---

## I. The discovery path

### Stage 1 — From products to scales
1. *Problem.* Decide whether two products of powers with thousands of digits are equal.
2. *First attempt.* Compute; search small n (n = 3: one solution, `2^6 = 4^3·1^5`; n = 4, 5: two
   each; n = 6: 77; n = 7: 214).
3. *Why it fails.* No pattern in the lists, and search stops near n = 10.
4. *Observation.* In n = 3 only powers of 2 are bases and the whole puzzle is 6 = 2·3. In
   general: for each prime p, the exponents on bases divisible by p (counted with multiplicity)
   must add up to the same total on both sides.
5. *Next object.* One additive scale per prime.
*Status* definitional. *Invented?* natural.

### Stage 2 — Lonely numbers
1. *Problem.* Who may be a base?
2. *First attempt.* Anybody.
3. *Why it fails.* 5 in n = 3 is alone on its scale; 3 and 6 would need equal exponents.
4. *Observation.* A scale needs at least **three** weights (one or two distinct numbers never
   cancel). Primes above 2n/3, and their doubles, are forced exponents.
5. *Next object.* "A signed set of ≥ 3 exponents with sum zero" — the future tile.
*Status* elementary. *Invented?* forced.

### Stage 3 — Columns  *(the one real choice of the proof)*
1. *Problem.* Hundreds of primes, each with its own scale, and a base like 45 stands on two.
2. *First attempt.* Balance prime by prime: `p^a·(2p)^b = (3p)^(a+b)` for n/2 < p ≤ 2n/3.
3. *Why it fails.* 3p now owes something on the scale of 3; every scale has other members.
4. *Observation.* The numbers m, 2m, 4m, … (m odd) contain *the same* odd primes. One zero-sum
   condition per such **column** kills all odd primes at once.
5. *Next object.* The staircase of columns; what remains is a single scale, the prime 2.
*Status* LEAN (`solution_of_columns`). *Invented?* **nudge** ("which bases have literally the
same odd primes?"). It is sufficient, not necessary: of the 77 solutions for n = 6 only 6 obey it,
for n = 5 and 7 none (TESTED, `cold3_enumerate_small.py`). Everything after this is forced or
natural *given* this choice; the video should say so.

### Stage 4 — Half and half
1. *Problem.* Which columns hold bases?
2. *First attempt.* Choose.
3. *Why it fails.* There is nothing to choose: columns of height 1 or 2 cannot be zero-sum, so
   every number with odd part > n/2 is an exponent — the odd numbers above n/2 (3n/4 of them) and
   the doubles of the odd numbers in (n/2, n] (n/4 of them).
4. *Observation.* **3/4 + 1/4 = 1.** The forced exponents are already all n exponents. Exactly:
   #bases − n = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4).
5. *Next object.* The board: tall columns = bases; exponents = two **tracks**, O (odd, step 2,
   from n/2 to 2n) and V (≡ 2 mod 4, step 4, from n to 2n), with V = 2·(lower third of O).
   And a debt of ±1 in two classes out of four (paid in Stage 11).
*Status* LEAN (`card_bases_mod4`, `columns_perm`, `mem_frameExps`). *Invented?* forced — and
the best "predict it" moment of the film (the viewer counts and gets exactly n).

### Stage 5 — The prime 2 is a torque
1. *Problem.* A zero-sum column still leaves a power of 2: 18 = 2·9, 36 = 4·9.
2. *First attempt.* Make each column cancel its own powers of 2.
3. *Why it fails.* A column of height 3 carries a + b = c, and its power of 2 is 2^(±D) with
   D ∈ {v − s, 2s + v, s + 2v} — never 0.
4. *Observation.* The power of 2 is Σ level × signed exponent: a **torque** about the bottom of
   the column. A zero-sum set is a *couple*: its torque is the same wherever it sits, and turning
   it over changes the sign.
5. *Next object.* The **tile** (zero-sum set on consecutive cells, with its torque D), and the
   split of the puzzle into three that do not interact: **cut** the exponents into tiles,
   **stack** the tiles on the columns, **balance** Σ D = 0.
*Status* LEAN (`solution_of_tiling`, `wsum_shift`). *Invented?* natural (I found it cold; H's
storyboard has it too).

### Stage 6 — Which shapes?
1. *Problem.* Columns have heights 3, 4, 5, 6, …
2. *First attempt.* Triples only (the smallest zero-sum set).
3. *Why it fails.* 4 and 5 are not multiples of 3; and every triple contains exactly one even
   exponent (odd + odd = even or odd + even = odd; three evens above n cannot satisfy a + b = c),
   and there are only n/4 even exponents.
4. *Observation.* a + b = c + d fits four cells. So: fill each column with quads from the top,
   and let the remainder mod 4 be one *head tile* of size 3, 5 or 6.
5. *Next object.* Demand: one triple per column of height ≡ 3, one five per ≡ 1, one six per
   ≡ 2 (mod 4); numbers ≈ N/15, N/60, N/120 of N = 2n.
*Status* LEAN (`packing`, `solution_of_inventory`); the densities CAND (Lemma C3).
*Invented?* natural. (5 is forced; 6 = 3 + 3 would also work but costs triples — Stage 9.)

### Stage 7 — The quad is free, and it is money
1. *Problem.* A third of all exponents (about N/24 quads) must go into quads; where do quads come
   from, and what do they do to the torque?
2. *First attempt.* Search for solutions of a + b = c + d.
3. *Why it is unnecessary.* a + b = c + d says: two pairs with the same gap (two **dominoes** of
   equal length), equivalently a centrally symmetric 4-set. Any four consecutive terms of an
   arithmetic progression qualify, and the property survives translation.
4. *Observation.* Put x, x+2, x+4, x+6 on m, 2m, 4m, 8m with the inner two on the outside:
   `m^(x+2)·(8m)^(x+4) = (2m)^x·(4m)^(x+6)` exactly — torque 0. The other symmetric orders give
   ±6, ±8, ±10, *independent of x*.
5. *Next object.* The **coin**: a quad of four consecutive odd numbers, neutral by default,
   worth 0, ±6, ±8, ±10 when needed. Quads are the free tile; they will also pay the debt.
*Status* LEAN (`pairUp_spec`, `apOrders_D`; U's `parallelogram_defect`, agent's report).
*Invented?* natural — and the second "predict it" moment (which order gives torque 0?).

### Stage 8 — Triples are rigid and scarce: a slide, then a fold
1. *Problem.* About N/12 rigid tiles (triples, and the triples inside the fives) must be cut
   from the tracks.
2. *First attempt (mine, cold).* One family: take a run A of small odd numbers, the next run B,
   and their sums C; (a, b, c) → (a+2, b+2, c+4) keeps a + b = c. In centre form: **a slide**
   (r − δ) + (r + δ) = 2r with constant δ.
3. *Why it fails.* By a rounding error. The single slide uses the small odd numbers S exactly
   when 3m ≤ 2|S|, and m is (2/3)|S| up to a term that follows the binary digits of n and takes
   both signs (U §1.5: range [−14, 13] for N < 20000; in my cold start, with two triples for a
   column of height 6, the same layout needed 1667 triples at n = 10000 and had room for 1666).
   The most natural layout is *exactly critical*.
4. *Observation.* A triple is an even exponent 2r with two odd ones, and r is either their
   **midpoint** (slide) or half their **distance** (fold: (c − r) + 2r = c + r, constant centre c).
   A fold can only use r < 3N/8, a slide (with its upper end above N/2) only r > 3N/8: each has
   access to half of the even exponents, N/16 < N/12. So both are forced, and using both gives
   room: the small odd numbers S fall into thirds — first third: fold (each element s is used,
   and so is its double, as the label of the mirror element); second third: left ends of the
   slide; last third: centres of the slide (their doubles are used, they themselves stay free).
5. *Next object.* The picture of the two tracks with two coloured families and white gaps.
*Status* **CAND** (the layout `Slide/Layout.lean` is in progress; coverage, counts, positions
open in Lean); TESTED. *Invented?* the slide: natural; the fold: **nudge** ("centre or radius");
the exact positions: **shown** — a member of a family (U §1.5), chosen for room, not forced.

### Stage 9 — Fives and sixes: stretch with dominoes
1. *Problem.* Heights ≡ 1 and 2 (mod 4).
2. *First attempt.* 5 = 3 + 2, 6 = 3 + 3.
3. *Why it fails.* A pair is never zero-sum; and 3 + 3 spends two scarce triples.
4. *Observation.* A domino has a *length*. A triple one of whose ends is pushed up by 4 absorbs
   a domino of length 4: {s, v, x+4 ‖ b+4, x} — a **five**. A domino of length 4 against two of
   length 2 is a **six**: {w+4, x, y ‖ w, x+2, y+2}. The track V has step 4 and O has step 2,
   so both lengths are lying around.
5. *Next object.* One sentence replaces the list of identities: *a tile is a set of dominoes
   whose signed lengths add up to zero, plus at most one triple.*
*Status* identities trivial (CAND as Lean blocks: `fiveBlock_ssum`, `sixBlock_ssum` planned).
*Invented?* five: natural (I glued a triple to a quad along a phantom number, cold); six as
4 = 2 + 2: natural **once dominoes exist** — but the selected design introduces the six earlier,
as a block of 8-windows with its own position and its own slide. See III, A1.

### Stage 10 — The gaps must be even: prevent, do not repair
1. *Problem.* After the families are cut out, a handful of runs remain. They must become quads
   (and pairs of difference 4 for the fives).
2. *First attempt.* Cut each run into dominoes; pair dominoes of equal length.
3. *Why it fails.* A run of odd length leaves a single. Singles in far-apart runs can only be
   joined by long quads whose existence depends on residues of run ends: G's v3.0 needed a
   search (21 failures), v3.1 an 8-row table with three repair gadgets.
4. *Observation (CL).* The parities are not accidents: the total on each track is fixed by
   counting, and block boundaries can be moved by one step. Moving one triple from the slide to
   the fold shifts the boundary between two neighbouring gaps (h); the six block can start in
   either of two places (t); and the gap at the top of a track has exactly the parity of the
   number of exponents that cannot be tiled at all — so the leftover is its top element (top).
   After that every gap is even. One further count (mod 4) can ask for a single "window" quad
   {w, w+4 ‖ w+1, w+3}: a long domino and the short pair with the same midpoint.
5. *Next object.* The design rule "every gap is even" — three sliders in the picture.
*Status* generic closure LEAN (`closure_runs`, `pairUp_spec`, `windowQuad_ssum`, `typeLaw`);
the parities of *this* layout **CAND** (CL Theorem 4). *Invented?* "cut into dominoes": natural;
"slide a boundary": **nudge**; which boundary: shown. This is my cold stuck point S2, and the
place where the program itself needed three rounds.

### Stage 11 — Paying the ±1
1. *Problem.* Stage 4's count is off by one in two classes, and the number of odd exponents may
   be odd while every tile contains an even number of them.
2. *First attempt.* Ignore it. 3. *Why it fails.* n = 5 has no column solution at all (TESTED).
4. *Observation.* The first four cases already show the four behaviours: n = 3, 4 put a leftover
   on the base 1 (`1^5`, `1^7`); n = 5 uses **9 as a base** (`9^5` against `6^10`); n = 6 lets a
   member of the column of 1 serve as an exponent. In general: the leftover z sits on the cell
   1 (level 0: no torque); for n ≡ 1 (mod 4) a square lends itself, (p²)^e = p^(2e), and leaves
   a **missing tooth** in a gap, whose two neighbours are 4 apart — a ready-made long domino;
   for n ≡ 2 (mod 8) the number 1 enters the triple 1 + (N−2) = (N−1), for n ≡ 6 (mod 8) the
   top power of two becomes the exponent of 1.
5. *Next object.* Three small gadgets, each forced by a count.
*Status* gadgets LEAN (`Piece.loose_valid`, `Piece.square_valid`); "the square lies in the right
gap", the hole pair and the class split CAND (SQ, CL, F). *Invented?* forced, and taught by the
small cases; the split 2 vs 6 (mod 8) is the least pleasant sentence of the film.

### Stage 12 — The scale and the purse
1. *Problem.* Σ D = 0 exactly.
2. *First attempt.* Turn the tiles over one at a time, always against the running sum.
3. *Why it is not enough.* It ends within one tile's torque of zero, not at zero; and turning
   over never changes parity.
4. *Observation.* The coins of Stage 7 pay any even amount up to 10 per coin; all slide triples
   have the same torque (same radius) and cancel in pairs; one fold triple placed in another
   order changes the parity.
5. *Next object.* None — the proof closes.
*Status* LEAN (`greedy`, `bank`, `balance_blocks`); the bounds for this layout (|D| per tile,
number of coins) CAND. *Invented?* natural. This was my cold stuck point S3; it is now the most
solid part.

### Stage 13 — Room
The blocks of Stage 8 must lie in the stated order and the gaps must be non-empty: a dozen
linear inequalities, true with margins ≈ N/40 against count fluctuations ≈ log N (and N/12
against 2.9√N for the square). *Status* CAND (CL: N ≥ 2000; Lean target n ≥ 4096), with small n
by the existing certificates (LEAN, `power_products_proven`). *Invented?* the viewer must
**trust an estimate** here. TESTED: the rules work without search for every n in [438, 8000] and
first at n = 39 (`EXAMPLE.md`).

### What became of my cold stuck points
S1 (the ±1): forced gadgets, Stage 11. S2 (uniform layout with even leftovers): two motions
(Stage 8) and "prevent, do not repair" (Stage 10) — the two ideas I did not have. S3 (constants
in the balance): the greedy + bank lemmas, LEAN. S4 (fives need small elements): automatic, the
fives are fold triples, whose small ends are the smallest exponents.

---

## II. The minimalist's interrogation

Columns: **N** necessary? · **C** artifact of coordinates? · **D** derivable from an earlier
principle? · **E** eliminable by a stronger invariant imposed earlier? · **S** special case of a
symmetry? · **V** can its necessity be shown visually? · verdict: FORCED / NATURAL / CHOICE (one
of several, with a reason) / **ARBITRARY** (feels unmotivated — see Part III).

### Definitions

| item | N | C | D | E | S | V | verdict |
|---|---|---|---|---|---|---|---|
| column (odd part), level | no (most solutions ignore it) | no | from "same odd primes" | — | the map x ↦ 2x | staircase | CHOICE, the founding one |
| base / exponent split at odd part n/2 | yes, given columns | no | zero-sum needs ≥ 3 members | — | — | columns of height 1, 2 greyed out | FORCED |
| tracks O, V; S = lower third of O; V = 2S | yes | U's "towers" are the same thing | from the split | — | doubling | two rulers, ticks 2 and 4 | FORCED |
| tile, torque D | yes | U's parallelogram is the same in other words | zero-sum + "prime 2" | — | couple; mirror ↦ −D | lever | NATURAL |
| domino, quad, coin | yes (some steerable tile is needed; the quad is the smallest: F B2) | no | a + b = c + d | — | central symmetry / translation | fold the strip; bars of equal length | FORCED as the smallest; NATURAL |
| fold, slide | both needed (labels: N/16 each < N/12) | names only | "centre or radius" | — | reflection, translation of the chord | arcs over the track | shapes FORCED (U Prop. R), positions CHOICE |
| five = triple + long domino | a 5-tile is forced (heights ≡ 1 mod 4) | no | domino calculus | — | — | push one end, pay a domino | NATURAL |
| six as an 8-window block | a 6-tile is not forced (3 + 3 works) | **partly** | 4 = 2 + 2 | **yes: make it from free dominoes** | — | long bar = two short bars | the tile NATURAL, **the block ARBITRARY** (A1) |
| free runs R1–R4, W | consequence | their number depends on the layout | — | R2, R3 merge under A1 | — | white gaps | consequence |
| leftover z on the cell 1 | yes when counts demand | no | 1^z = 1, level 0 | — | — | the pivot of the lever | FORCED |
| "loose exponent is N − 1 for n ≡ 1, 2, 4, 7; top of W for 0, 3, 5" | the element is a choice, the track is forced | **yes: a table for one principle** | conservation | restate (A2) | — | the odd gap is at the top | **ARBITRARY as stated** (A2) |

### Constants

| item | N | D | V | verdict |
|---|---|---|---|---|
| threshold n/2 on odd parts (N/4) | yes | height ≥ 3 | staircase | FORCED |
| 4 (heights mod 4; quads as filler) | yes | the smallest translation-invariant tile has 4 elements (U §1.6, F B2) | — | FORCED |
| head sizes 0, 5, 6, 3 | 3, 5 forced; 6 chosen over 3 + 3 for room | — | — | NATURAL |
| densities 1/12, 1/60, 1/120 (m, F, H) | consequence | geometric series in base 16 (U §1.4) | ruler | consequence |
| thirds of S (a ≈ c ≈ N/24) | consequence of m = (2/3)\|S\| and "use S without gaps" | 2/3 of the tall columns have odd height | three coloured thirds | NATURAL |
| step 2 vs step 4 | yes | V = 2S | two rulers | FORCED |
| coin values 0, 6, 8, 10 | yes | 0, 3d, 4d, 5d with d = 2 | lever | derived |
| 10 per coin, "at least 2 coins" | yes | 2 = 8 − 6, 4 = 10 − 6 | — | derived |
| n mod 4 (the count) | yes | last two binary digits of n (U §1.4) | — | FORCED |
| n mod 8 | yes: parity of the number of odd exponents | \|O\| mod 2 | — | FORCED, but should appear as a parity, not as a table (A2) |
| paper threshold (N ≥ 2000; Lean 4096) | some threshold is necessary (the rules fail for many n < 438) | margins N/40 vs log N | — | an estimate; honest |
| the square: largest odd p with p² ≤ n | a square is forced; "largest ≤ n" is a choice that lands in the controlled gap | gap width N/12 ≫ 2.9√N | missing tooth | CHOICE, well motivated (SQ) |
| e = σ + 2a | any free small odd number whose double is free | next free element of S | — | NATURAL |

### Identities

| item | N | D | S | verdict |
|---|---|---|---|---|
| a + b = c (I1: runs of triples) | yes | AP + AP = AP = "the identity is linear" | — | FORCED |
| a + b = c + d (I2) | yes | — | central symmetry | FORCED |
| five | yes | I1 glued to I2 along a phantom | — | derived |
| six, two window forms (I3) | no | 4 = 2 + 2 (U §1.2) | — | **not a separate identity** (A1) |
| (p²)^e = p^(2e) | yes for n ≡ 1 (mod 4) | "9 counts twice in the column of 3" (n = 5) | — | FORCED (F T2) |
| 1 + (N − 2) = N − 1 | a triple containing 1 is forced for n ≡ 2 (mod 8); this one is the neatest | — | — | NATURAL |
| window quad w + (w+4) = (w+1) + (w+3) | forced when the number of short dominoes is odd (`typeLaw`) | fold about a multiple of 4 | reflection | FORCED |

### Exceptions and rules

| item | N | E | V | verdict |
|---|---|---|---|---|
| slide (h): c ≡ ε (mod 2) | one binary choice is needed | — | a boundary moves one tick | NATURAL once seen; the *formula* c := \|S\| − m′ − ε − h − 2ι is opaque (A3) |
| slide (t): six block starts at x₀ − 1 or x₀ − 3 | only because the six block exists | **yes (A1)** | — | **ARBITRARY** |
| slide (top) | yes | restate (A2) | top of the track | NATURAL after A2 |
| hole pair {p² − 2, p² + 2} | forced exactly for n ≡ 1 (mod 8) (SQ) | no | neighbours of the tooth | FORCED, pleasant |
| re-cut of two short dominoes into two pairs of difference 4 | needed when the long dominoes run out (fives ≈ N/60, long dominoes ≈ N/80) | — | re-pair four dots | NATURAL |
| parity switch (one fold triple in the order b, v, s) | forced for about half of all n | — | — | FORCED; one sentence |
| fives' b shifted by +4, at the top of the fold's b-block, leaving a 2-gap | some shift is forced (a domino is not zero-sum) | — | block moves two ticks | NATURAL, but looks odd in a table (A4) |
| n ≡ 2 vs 6 (mod 8): 1 in a triple vs 1^(2^t) | forced by parity (F A2) | I found no uniform fix (A5) | — | FORCED, **unpleasant** |
| small n by certificates | yes | — | — | honest |

Terminology check ("do not introduce terminology that merely hides complexity"): *torque*,
*domino*, *coin*, *fold*, *slide*, *missing tooth* each name a picture and replace a formula;
I do **not** recommend the names A-run/C-run, R1–R4, W, P, Q1, ι, θ, ε, h, t for any audience:
they name positions in a table.

---

## III. Steps that still feel arbitrary — with proposals

Ranked by how much each would shorten the **formal** proof (as far as I can judge from
`LEAN_MAP.md` §4 and `ln/SUMMARY.md`); every proposal that changes the construction is only
TESTED and, by the owner's rule, replaces nothing until it is formalised.

### A1 — The six block, its two window forms and slide (t).  *Proposal P1: free sixes.*
*What feels arbitrary.* The viewer has just learned that a six is "one long domino against two
short ones", yet the design reserves a block of 8-windows at a computed place x₀, with two
arithmetic forms depending on the window's start mod 4, and a slide (t) whose only purpose is to
repair the parity that the block itself disturbs.
*Proposal.* Delete the block. Cut the fold and the slide only; make every gap even; cut the gaps
into dominoes; **then** let each of the H sixes take one long domino and two consecutive short
ones (and each five one long domino, as now).
*Why it works.* The two gaps on either side of the six block have total length ≡ c + ε (mod 2)
whatever the counts are (CL Theorem 4, step 3), so the merged gap is even as soon as (h) is set;
slide (t) has nothing left to do. In CL's graph language (`cl/PARITY.md`): the path
R1 —(h)— R3 —(t)— R2 is contracted to a single edge R1 —(h)— R23, and the conservation law (L1)
reads |R1| + |R23| ≡ ε. (U §7 already remarked, untested, that "the six need not be a window";
what is new here is that slide (t) then disappears, and the exact test.) The sixes consume the same numbers of long and short dominoes
as before, so every later parity is unchanged.
*Evidence.* TESTED: `build.py --free6` passes the exact check for **every n in [438, 8000]** (0
failures; `data/sweep_free6_*.txt`), fails below 438 only where the selected design fails
(106 failures against 109 for 3 ≤ n < 438), and still works at n = 39.
*What it removes.* Identity I3 and its two forms; the positions x₀, y₀ of the block; slide (t);
one free run (five gaps in O become four); one family from the coverage proof.
*Formal saving (estimate).* In `CoverSpec`: 2 of the 15 blocks of the two tracks disappear and
R2, R3 merge (O: 11 blocks → 9, V: 4 → 3); in `ParitySpec`: the lemma "R3 even iff y₀ ≡ b_low
(mod 4)" and the case split on the window form; `sixBlock` becomes one shape. *Cost:* a
statement "the closure delivers at least H long dominoes and 2H consecutive short ones in one
run" and the bound |D| ≤ N for a free six (in my order the torque is ±(w − 2), w the bottom of
its long domino).
*Budgets (leading order, to be re-derived, not assumed).* The free run of V now has ≈ N/24
elements, i.e. ≈ N/48 long dominoes; the sixes take H ≈ N/120 and leave ≈ N/80 for the F ≈ N/60
fives — exactly the budget of the selected design, where the six block removes its 2H elements
of V before the closure; the merged gap of O holds ≈ N/16 short dominoes against 2H ≈ N/60.

### A2 — The table "which exponent is loose, by n mod 8".  *Proposal P2: one principle (= CL's PARITY.md laws L2, L3).*
*What feels arbitrary.* θ = [n mod 8 ∈ {1, 2, 4, 7}], "z = top of W for 0, 3, 5", and two
eight-row residue tables (CL Theorem 4, steps 4–5) to prove them.
*Proposal (no change of the construction; a change of statement and proof).*
**"Every tile holds an even number of odd exponents; so on each track the total length of the
gaps has the parity of the number of exponents of that track that must stay outside the tiles.
After (h) the only gap that can be odd is the top one of that track, and the leftover is its top
element."** For the O-track this is one line: the gap above the fold's b-block (top element N − 1
included) has (N − 1 − 3σ)/2 − 2a elements, and (N − 1 − 3σ)/2 = (N − 1 − σ)/2 − σ ≡
(N − 1 − σ)/2 + 1 = |O| (mod 2) because σ is odd — no case distinction. For the V-track it is the count of cells
(m ≡ number of tiled cells).
*Evidence.* TESTED (`leftover_rule.py`, both variants, every n in [438, 2000]): before the
leftover is removed, the number of odd gaps is 1 in the classes 0, 1, 3, 4, 5, 7, 0 in class 6
and 2 in class 2 (the tops N − 1 and N − 2 of the two tracks, taken by 1 + (N−2) = (N−1)); the
tops of the odd gaps are exactly the elements the mod-8 rule removes; 0 mismatches.
*Credit.* After writing this I found the same statement in CL's newer `cl/PARITY.md` §2
("(L2) |R4| ≡ |O|", "(L3)", "the sink takes exactly the odd tops"); CLOSURE.md §4.2 and §8 still
carry the table by n mod 8. So P2 is not a new result: it is a recommendation to make L2/L3 *the*
statement — in the exposition and in `ParitySpec` — and an independent test of it.
*Formal saving.* Small (a residue table is cheap in Lean), but `ParitySpec` can be *stated*
without n mod 8, and the storyboard loses its only table.

### A3 — The formula for c.  *Proposal: say it as a choice.*
"Of the m rigid tiles, c come from the slide and m − c from the fold; S has room for one more or
one fewer; take the c that makes the gap between the slide's two blocks even (odd if a tooth is
to be pulled from it)." No change in mathematics; no formal saving; removes the least readable
line of the layout.

### A4 — The fives.  *Proposal: present as a block shift; no change.*
"The last F triples of the fold have their big end pushed up two ticks; the gap that opens is a
domino." I looked for a way to make fives from *unshifted* triples and free dominoes (as for the
sixes): impossible, since a single domino is not zero-sum — one corner of the triple has to
move by the domino's length.

### A5 — n ≡ 2 against n ≡ 6 (mod 8).  *No proposal found.*
Both are "one base too many". A uniform fix would need the number 1 in a tile in both classes
(impossible for n ≡ 6: the odd exponents would be odd in number, F A2) or the top power of two
as exponent of 1 in both (impossible for n ≡ 2 for the same reason, unless 2^t enters a tile,
which needs an irregular triple x + y = 2^t that breaks two runs). I recommend showing the two
fixes side by side as "the same debt paid in the only currency parity allows".

### A6 — The parity switch.  *Small proposal: fix which triple.*
The switched triple has the large torque 2s + v ≈ N. Any fold triple works; choosing the *first*
fold triple by rule (not "the first that fits" in a loop) makes it a definition. No saving
beyond that.

### A7 — The position of every block.  *No change; a remark for the manuscript.*
The layout is one point of a family (U §1.5). What a viewer can reconstruct is: "fold on the
first third of S, slide on the other two thirds, fives at the end of the fold". What they
cannot: that the dozen resulting inequalities hold. This is intrinsic (U Theorem N: at least
N/48 triples must join exponents more than N/12 apart, so a macroscopic interval structure is
unavoidable), not a defect of this design.

### Summary of proposals (ranked for the Lean effort)

| rank | proposal | changes construction? | evidence | removes |
|---|---|---|---|---|
| 1 | **P1 free sixes** | yes | TESTED [438, 8000], exact | I3, six block, slide (t), one gap, one family |
| 2 | **P2 leftover = top of the odd gap** (CL's L2/L3 as *the* statement) | no (statement/proof) | TESTED [438, 2000] | two residue tables, the list θ |
| 3 | A6 fixed switch triple | trivially | — | a loop in the definition |
| 4 | A3, A4, A7 wording | no | — | opaque formulas in the exposition only |

---

## IV. The owner's hypothesised beats, and where a viewer could not have invented it

| owner's beat | verdict |
|---|---|
| large primes force many numbers into exponent roles | yes (Stage 2); but the *count* "exactly half" (Stage 4) is the stronger beat and should be its own scene |
| doubling columns eliminate the odd factors | yes (Stage 3); say plainly that it is a choice |
| equal-sum identities produce movable tiles | yes, but **only the quad is movable** — the triple is not, and that contrast (free quad / rigid triple) is the spine of the whole proof |
| column heights determine the required tile shapes | yes (Stage 6) — after the torque (Stage 5), because the notion of a tile comes from it |
| pairing arithmetic progressions produces the available tiles | true for quads (dominoes). **Missing beat:** where the triples come from (Stage 8: the critical single slide, then fold + slide). This is the hardest scene and the owner's list skips it |
| parity determines how interval boundaries must move | yes (Stage 10), with A1 and A2 it becomes one slider and one principle |
| adjustable quadruples balance the remaining powers of two | yes (Stages 7, 12) |

**Better hypothesis for the spine:** *free against rigid.* Odd primes are killed by a rule that
forces the board; the prime 2 turns groups into tiles with a torque; the quad is free (cut
anywhere, torque adjustable), the triple is rigid (scarce, never balanced); column heights say
how many rigid tiles are needed; two motions supply them; everything else is dominoes; the
free tiles pay the debt of the rigid ones.

**Where a viewer could not have invented it** (honest list):
1. the column rule — one nudge;
2. the second motion (fold) — one nudge;
3. the exact layout — must be shown, and its inequalities trusted (Stage 13);
4. "prevent, do not repair" — one nudge; the program itself found it only in round 4;
5. the split n ≡ 2 / 6 (mod 8) — forced, but nobody would guess it;
6. (in the selected form only) the six block and slide (t) — removable, A1.
Everything else — scales, lonely numbers, half-and-half, torque, shapes, dominoes, coins, the
five, the square (taught by n = 5), the greedy scale — I either found cold or would expect a
viewer to find.
