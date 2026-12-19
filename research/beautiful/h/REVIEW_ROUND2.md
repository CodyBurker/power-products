# Review, round 2 (Agent H, 2026-12-20)

Statuses: LEAN, PAPER, TESTED, CONJECTURE, OPEN, REFUTED. Scripts are in `checks/r2/` and their
outputs in `*.out`. Snapshots reviewed: `origin/exp/beauty-b` PROOF.md, `origin/exp/beauty-a`
PROOF.md, `origin/master` SYNTHESIS_1.md (§1, §2, §4), with C's BALANCE.md, G's SUMMARY and D's
SUMMARY read for context only (not reviewed in depth).

---

## 1. Agent B's packing theorem (Theorem 2, "with discard")

**Verdict: correct.** The staircase proof is complete and self-contained: it does not use the
cited lattice-polygon theorem, which only the exact (no-discard) version relies on. **But the
frame cannot use the "discard" as stated.** Discarded odd tiles are not automatically re-cuttable
into 4-tiles; see 1.3.

### 1.1 Re-derivation (Phase-4 checklist: statement, every case, hypotheses)
- Lemma 1 (one column: 3a + 5c ≤ L, c − a ≡ L mod 4) holds, since −3 ≡ 1 and −5 ≡ −1 (mod 4).
- Necessity of (1)–(5): re-derived column by column, including the per-residue minima
  (0, 1, 2, 1), (r), and (−r mod 4) and the short-column refinements (L = 6 forces 3+3; L = 3, 7,
  11 force a 3; L = 5 forces a 5). Correct.
- Sufficiency: I checked that the start point lies on line (4) and that the two corners of the
  path lie on lines (3) and (5). The bookkeeping is f₃ = #{3, 7, 11} + 2n₆, n₁ = f₅ + x₁,
  n₂ = n₆ + x₂, n₃ = #{3, 7, 11} + x₃. Each piece keeps its linear form constant, and the
  three-case analysis at the crossing step is right. In the (+2, −2) case the congruence
  excludes q ∈ {Q_t − 1, Q_t}. Every point of the path satisfies Q_t − P_t ≡ ΣL, because each
  column's choice satisfies c − a ≡ L. The minimal-option table is Pareto-complete: every other
  (a, c) with c − a ≡ r dominates one of the listed options.
- **Hypotheses actually used:** every height is ≥ 3 (the option table and the forced counts
  f₃, f₅, n₆), plus the congruence q − p ≡ ΣL (mod 4). **Nothing about the binary design is
  used:** the theorem holds for any multiset of heights ≥ 3.

### 1.2 Independent re-test on non-binary height families (TESTED)
`checks/r2/packing_review.py` uses an exact DP (Pareto set of (threes, fives) used by some
packing, upward closure versus the five inequalities and the congruence). It covered 725
multisets: 400 random multisets of heights in [3, 40] (1–9 columns), 300 multisets of short
heights {3, 4, 5, 6, 7, 9, 10, 11} only, which stress the forced corner, and base-3 columns
k·3^i for N ∈ [27, 400] with ≤ 14 columns. **0 mismatches.** The asymptotic right-hand sides
for the frame's heights (column 1 counted as height t) are confirmed for N = 2^10..2^20
(`demand.out`): p ≥ 0.0823N, q ≥ 0.0156N, p + q ≥ 0.1000N, 3p + q ≥ 0.2646N,
p + 3q ≥ 0.1333N. These are the numbers in SYNTHESIS_1 §1.

### 1.3 The dissolution step is not legitimate arithmetic as stated (GAP)
Theorem 2 packs *at most* p threes and q fives. Exponents equal cells, so the unused odd tiles
(total size ≡ 0 mod 4) must become exactly the missing 4-tiles. PROOF.md §5 item 3 ("4-tiles are
free, any number needed") is false as arithmetic: the numbers of tiles of each size are fixed by
the exponents. Two legitimate mechanisms exist, and neither is in the theorem:
- **(a) H2 dissolution, for complete sibling families only.** If U is a union of whole *parent*
  tiles at N of total size ≡ 0 (mod 4), all 2|U| children at 2N pair into quads
  (2x+d) + (2y−d) = (2x−d) + (2y+d). Each tile has an even number of odd entries, so the types
  pair up. This uses **both** children of every parent in U. A stray child tile cannot be
  dissolved this way.
- **(b) Generic re-cutting fails.** At N = 32, **666 of the 1398** disjoint (3-tile, 5-tile)
  pairs of exponents cannot be re-cut into two zero-sum quads. Minimal example: {9, 13 | 22} and
  {11, 15, 17, 18, 25} (`checks/r2/dissolve.py`). The 16 children of exactly this pair *are*
  four quads via (a): {19, 25 | 17, 27}, {23, 29 | 21, 31}, {35, 49 | 33, 51}, {46, 34 | 42, 38}.
- **(c) Neutral re-placement.** Put the unused tiles back into columns as neutral packs:
  {3, 5} in place of 4+4, {3, 3, 3, 3} in place of 4+4+4, {5, 5, 5, 5} in place of five 4s.
  This is an *exact* packing statement. It needs columns with enough spare fours, and that is
  not in Theorem 2.

**Proposed fix (PAPER-easy, worth writing):** *Exact packing with surplus.* Suppose (p, q)
satisfies (1)–(5) and the congruence, and let (P, Q) be the staircase point of the proof, with
u₃ = p − P and u₅ = q − Q. Group the surplus into min(u₃, u₅) packs {3, 5} and |u₅ − u₃|/4 packs of four
equal odd tiles (u₅ − u₃ ≡ 0 mod 4). Suppose the packing at (P, Q) contains, disjointly, two
fours in a common column for each {3, 5} pack, and three fours (for {3,3,3,3}) or five fours (for
{5,5,5,5}) in a common column for each 4-pack. Then (p, q) packs exactly: replace those fours by
the packs. The total size is right, because the replaced fours are exactly the 4-tiles the
surplus has to provide. In the binary heights the tall columns carry ~N/256 columns
of mostly fours, so any surplus of size o(N) fits. With this lemma the frame needs neither the
cited theorem nor any dissolution arithmetic.
Impact by route:
- O1 (explicit tiling): if the inventory is generated exactly, as G's Theorem G states, the
  issue does not arise.
- O2 (recursion): the recursion must either keep the surplus in sibling families or use (c).

## 2. Agent A's Theorem A, and which packing result to show an audience

- **Is Theorem A implied by B's Theorems 2 and 3?** No, and conversely neither implies the
  other:
  - **A** is *exact* (no discard) and *constructive*. A doubled packing is rearranged by copy
    swaps, one feed move and ≤ 5 switch flips per generation. It maintains an explicit
    invariant: a bank of 3, 2, 3, 1 switch columns, two good columns per middle height, and
    robust top columns.
  - **B** characterizes the feasible inventories (with discard). Theorem 3 says the region with
    reserve ≥ 4ℓ + 4K + 7 is preserved.
  - B ⇒ A would need the exact version (1.3c, or the cited theorem) *and* a way to realize it by
    local moves. A ⇒ B gives existence only along A's own trajectories. The two theorems are
    complementary: B says *why* packing never fails (a convex region preserved under doubling,
    errors summable), and A shows *how*, with moves the viewer can watch.
- A's interface (F) ("column 1 delivers a rainbow fresh column") and N-A2 disappear in the frame
  (column 1 is an ordinary column above its cell 1), as SYNTHESIS_1 says. I agree.
- **For the audience:** show **B's clock** (charge −1, 0, +1; a column of height L needs net
  charge ≡ L mod 4) and **B's staircase** ("buy fives with threes, cheapest exchange first").
  Animate a doubling tear with **A's copy swap** (Lemma 1: two copies of a column with tiles of
  consecutive sizes trade one tile, so one copy grows by a cell and the other shrinks). Do not
  show Theorem A's invariant (bank counts, robustness): it is memorization, not understanding.

## 3. SYNTHESIS_1 §1, §2, §4 (treated as a stranger's statements)

### 3.1 Frame lemma: correct (PAPER, re-derived)
The tile placed at offset o contributes Σ(o + i)s_i x_i = D(T), because the tile is zero-sum.
Cell 1 has level 0, and 1^z = 1. The column-k sums vanish for k ≥ 3, and column 1 needs no
zero-sum condition. Small conditions to state explicitly:
- t ≥ 3, so that column 1 above its cell 1 can hold a tile (N ≥ 8);
- the count |E| − 1 = (number of base cells) − 1 holds exactly in classes n ≡ 0, 3 (R1).
No gap.

### 3.2 Ladder and balance (§2)
- **Adjustable quad: verified by derivation.** With outer elements on positions {0, 3} and pattern
  + − − +, D = ±4d or ±5d. With outer elements on {1, 2} and pattern − + + −, D ∈ {0, ±3d}.
  Hence D ∈ {0, ±3d, ±4d, ±5d}, independent of x (±6d is *not* reachable).
- **Two quads of step d** reach every multiple of d in [−10d, 10d] (1 = 4 − 3, 2 = 5 − 3).
- **Ladder lemma:** correct, by induction on the top step. Choose the nearest multiple of 2^J
  within ±10·2^J; the remainder has |r| ≤ 2^{J−1} and is even, so the lower rungs cover it.
- **Mirror negates D:** correct (Σ(ℓ−1−i)s_i x_i = −D for a zero-sum tile).
- **Precision needed (O, minor).** The phrase "10·2^J ≥ M + (parity move)" understates the
  parity move. For a triple s + v = b the parity-changing order is the *large* one,
  |D| = 2s + v > N. Its small orders v − s and s + 2v have the other parity. C's BALANCE.md
  handles this correctly: two quads per scale and |S| ≤ 3N/2 after the switch, or one quad per
  scale with Greedy (b) and enough total weight. Cite C's version, not §2 as written.
- **Ladder replication:** correct. With a uniform ε the S2 split gives children of an odd AP quad
  of step d that are two AP quads of step 2d with the same side pattern. The eight children of a
  step-2 quad are eight consecutive odd numbers, re-cut into two step-2 quads.
- **New data point.** At N = 64 the triples s + v = b (s ∈ S, v ∈ V, b ∈ B) admit at most 4
  disjoint triples, while the frame needs 6 (column 1 contributes 3 + 3). Other orientations
  (s + s′ = v, s + b = v) are necessary. This is consistent with G's NEG ("one orientation ≤ N/16").

### 3.3 Classes (§4)
- The counts |E⁺| − |B⁻| = 2, 4, 0, 2 follow from R1 (re-derived).
- n ≡ 2: the tile {1, v | v + 1} with v ∈ V and v + 1 ∈ B exists. Fine.
- **n ≡ 1: the "tile a + 2e = b + c on three cells" of column p is not a tile in the frame's
  sense (GAP in the statement).** Its real cells carry signed sum ∓2e ≠ 0: the ghost 2e stands
  for the odd prime p contributed by p² holding e. So it is **not translation-invariant**. Its
  2-adic contribution depends on its offset o (D_o = D_0 ± 2e·o), and column p is not "a stack of
  whole tiles". Layer (C) and layer (L) must treat column p specially: fix the ghost tile at the
  bottom cells p, 2p, 4p (offset 0, as Design L does with its gadget at position 0), and require
  L_p − 3 ∈ {0} ∪ [3, ∞). State this explicitly. It is harmless but it is a fourth kind of
  object.

### 3.4 The worked example in the frame (mission deliverable §17.4)
Both examples were checked exactly against the original statement: every number 1..N used once,
and both products evaluated as big integers.
- **Smallest found, N = 32 (n = 16)** (`checks/r2/frame_example32.out`). z = 30 sits on cell 1.
  - column 1 (cells 2, 4, 8, 16, 32): five (−27, 22, 9, 25, −29), D = −1
  - column 3: AP quad (−21, 23, 17, −19), D = 0
  - column 5: triple (−18, 31, −13), D = 5 (13 + 18 = 31)
  - column 7: triple (−11, 26, −15), D = −4 (11 + 15 = 26)
  - Σ D = 0. The greedy already balances here, so the ladder contributes 0.
  - Searches at N = 16 and N = 24 (classes n ≡ 0) with an AP quad as the 4-tile and the
    greedy/ladder procedure found nothing. This is a bounded random search, so it shows no
    impossibility.
- **The explainer figure, N = 64 (n = 32)** (`checks/r2/frame_example64.py`, `.out`). z = 50
  sits on cell 1, and the ladder does real work:
  - triples 17 + 38 = 55, 19 + 35 = 54, 21 + 42 = 63, 23 + 39 = 62, 25 + 34 = 59,
    27 + 31 = 58 (three orientations occur);
  - five 57 + 61 = 29 + 43 + 46 (signed: −43 + 57 − 29 + 61 − 46 = 0);
  - ladder quads {33, 45 | 37, 41} (step 4) and {47, 53 | 49, 51} (step 2).
  - Greedy mirroring in decreasing |D| gives the running sums 72, 51, 35, 19, 10, 6, 4. The
    first triple is placed in its large order D = 2s + v = 72, which serves as the parity
    choice.
  - Ladder: step-4 quad set to −12 (= −3d), step-2 quad set to +8 (= +4d), total 4 − 12 + 8 = 0.
  - Placement:

    | column | cells | content | D |
    |---|---|---|---|
    | 1 | 2, 4, 8, 16, 32, 64 | (−55, 38, 17) and (42, −63, 21) | 72, −21 |
    | 3 | 3, 6, 12, 24, 48 | (−43, 57, −29, 61, −46) | −2 |
    | 5 | 5, 10, 20, 40 | (−37, 45, 33, −41) | −12 |
    | 7 | 7, 14, 28, 56 | (−53, 51, 49, −47) | 8 |
    | 9 | 9, 18, 36 | (35, −54, 19) | −16 |
    | 11 | 11, 22, 44 | (39, −62, 23) | −16 |
    | 13 | 13, 26, 52 | (34, −59, 25) | −9 |
    | 15 | 15, 30, 60 | (31, −58, 27) | −4 |

  - Final equation (exact check passed):
    1^50·4^38·6^57·8^17·9^35·10^45·11^39·13^34·14^51·15^31·16^42·20^33·24^61·28^49·36^19·44^23·52^25·60^27·64^21
    = 2^55·3^43·5^37·7^53·12^29·18^54·22^62·26^59·30^58·32^63·40^41·48^46·56^47.

## 4. Scores (elegance, confidence and formalization kept separate)

Weights: simplicity 25, motivation 20, uniformity 15, visual 15, exceptions 10,
computation-independence 10, generality 5. Each criterion is scored 0–10.

| | Design L | Explicit tiling (O1, G's Theorem G in the frame) | Recursive tiling (O2, D's rules) |
|---|---|---|---|
| simplicity | 5 | 7 (frame + 3 identities + one counting lemma) | 7 (split, re-cut, glue end gadgets) |
| motivation | 4 | 6 (runs AP+AP=AP are natural; the 8-window and the hole are not) | 8 (doubling is the natural question) |
| uniformity | 5 | 6 | 7 (one table), but that table is the weak point |
| visual | 5 | 7 (clock, ladder, runs on a number line) | 8 (cell division, twin columns) |
| exceptions | 4 | 5 (square, exponent 1, parity triple, hole) | 4 (n ≡ 1 terminal square; table rows) |
| no computation | 3 (4093 certificates) | 4 (corner check to N = 2·10⁵, certificates below 3176) | 3 (a 16-row machine-checked table indexed by N′ mod 256; base window n₀ ≥ 172) |
| generality | 5 | 6 | 7 |
| **weighted** | **45 (Tier C)** | **≈ 61 (Tier B)** | **≈ 66 as a target (Tier B), not a proof yet** |
| confidence | LEAN (n ≥ 4096) + certificates | PAPER + TESTED by G (n ∈ [830, 24000+]); **not yet independently reviewed by me** | TESTED (256/256 class cases); PAPER write-up of the class-affinity argument OPEN; base window and n ≡ 1 terminal lemma OPEN |
| formalization | complete | `Bank.lean` (ladder coins) only | none |

**Elegance-by-relocation check (MISSION §13).**
- O2's visible storyboard (double, re-cut, glue) would score ~80. Its critical path, however,
  runs through a 16-row table indexed by N′ mod 256 and r′. That is failure mode 2 (hidden case
  split) and failure mode 3 (computation as proof) unless every row is shown to be one instance
  of a single identity, e.g. "two dominoes of equal difference form a quad". So I score it on
  the table: 66.
- O1 hides its finite corner check, which sits behind a margin argument. This is acceptable
  only if the margin argument is written for all N (it is: N/40 margins plus ½log₂N error
  terms). Then the corner check is a threshold optimization, not a logical dependency.

**What would have to be true for Tier A (≥ 75, every critical step explainable):**
1. The arithmetic interface of the recursion (chain ends, the +2 step) is **one identity
   applied uniformly**, provably, rather than a table. The tools are all there: children of one
   exponent form a domino of difference 2d, chain neighbours are dominoes, and two equal-difference
   dominoes form a quad. What is missing is a proof that the ≤ 7 end elements per chain are
   always so tiled.
2. **Classes n ≡ 1, 2 become one visible move each.** n ≡ 2: the number 1 joins a tile
   {1, v | v + 1}. n ≡ 1: the square p² with its fixed ghost tile, explicitly *forced* (T2/R3),
   so the audience sees it as inevitable rather than as a patch.
3. **The packing layer is shown as the clock plus staircase**, with the exact-with-surplus lemma
   (1.3c) instead of dissolution or the cited theorem.
4. **A small foundation:** a base window of a few explicit designs (n₀ in the tens, not 172+),
   or O1's explicit tiling from a small threshold with few certificates.
5. **The ladder emerges from the quad identity** (C's Prouhet–Thue–Morse remark: the + − − +
   pattern that makes the AP quad zero-sum also makes its D independent of x), not as a
   separate gadget.

With 1–5 the hybrid proof could be: frame + clock + ladder (shared lemmas), doubling for the
bulk, one domino identity for the ends, and two forced moves for the classes. That would score
about 75–80 (Tier A).
