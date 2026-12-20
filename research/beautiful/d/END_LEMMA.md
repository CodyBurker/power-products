# END LEMMA — the chain ends, as mathematics (Agent D2, round 2, 2026-12-20)

Labels as in RULES.md. Scripts in this directory: `runlemma.py`, `endmap.py` (`endmap_j*.txt`),
`rows.py` (`rows_out.txt`). This file answers task 1 of D2's brief and the orchestrator's two
inputs (interval designs; exact counts for B).

## 0. Results in one paragraph

(1) **Run Lemma** (PAPER, one line): Φ maps a run of m tiles with a linear identity onto a run of 2m
tiles with the *same* identity; the condition "the identity holds for every i" is literally the
condition "the children form a run". So an interval design is carried by Φ with exact interior
boundaries; only the four chain ends move. (2) But the *lengths* do not commute with Φ: G's run
lengths at 2N differ from twice those at N by an unbounded amount (TESTED up to 23 at N ≈ 2^37), so
"recursion = G's design" is true for the shape, not for the parameters (§1.3). (3) **End Lemma**
(§2–§3): in each class N mod 8 the extreme elements of the four chains are affine in N; the extremes
minus the free elements can be tiled **iff two parity conditions hold** (PAPER necessity; sufficiency
TESTED for every residue vector of end lengths in all four classes, and PAPER per class via the
affine lemma). (4) The 16 rows used by the recursion are re-derived with the fewest odd tiles and
checked on whole classes N' mod 8 (mod 16 for the rows with an eighth site) at 33 sizes from 2^10 to
2^40: every row is a handful of linear identities in N'. Dependence on N' mod 256 was an artifact.
(5) Every tile of every row is **one α-relation among the points N/4, N/2, 5N/8, N (and the number
1), with its small defect paid by a domino** (§4). (6) **Counts for B** (§5): the gadget inventory
depends only on the last transition; the bulk inventory doubles exactly.

## 1. Runs and interval designs (orchestrator's input 1)

Φ: an odd x has children 2x ± 1, an x ≡ 2 (mod 4) has children 2x ± 2; write d(x) = 1 resp. 2,
i.e. d = (chain step)/2.

**Run.** A run of length m is a family T_i = {σ_j (x_j + i·δ_j) : j}, i = 0..m−1, where each
coordinate j moves along its chain (δ_j = ±2 on odd numbers, ±4 on numbers ≡ 2 mod 4), with
Σ σ_j x_j = 0 and Σ σ_j δ_j = 0 (the identity holds for every i).

**Run Lemma (PAPER).** The children of the elements of a run of length m are exactly the elements of
the run of length 2m with the same signs and steps and starts x'_j = 2x_j − δ_j/2.
*Proof.* Coordinate j covers the chain interval from x_j to x_j + (m−1)δ_j; its children are the
chain interval from 2x_j − δ_j/2 to 2(x_j + (m−1)δ_j) + δ_j/2 (children of consecutive chain
elements are consecutive, d = |δ|/2), which has 2m elements and step δ_j. The new run is a run iff
Σ σ_j (2x_j − δ_j/2) = 0, i.e. iff Σ σ_j δ_j = 0 — the hypothesis. ∎
Window families (AP quads {x, x+6 | x+2, x+4} in steps of 8, G's sixes in windows [y, y+7]) are runs
after re-cutting: the children of a block of m windows are a block of 2m windows starting at 2w − 1
(the start residue mod 4 is kept). TESTED `runlemma.py` (1200 random runs of A-triples s+v=b,
C-triples s+b=v, chords, AP quads, sixes, fives with a free domino run, domino quads: all exact).

**Interval design.** If the chains are cut into intervals and each interval is a coordinate of a run
(or a block of windows), Φ maps the design to an interval design at N' whose interior cut points are
exact images (the cut between …, y | y+δ, … goes to …, 2y + d | 2y + 3d, …, adjacent again). Only
the four chain ends change, by the end table (≤ 1 element each, RULES_T §0). So the orchestrator's
observation is correct as stated: **G's design and D's recursion have the same shape**, and the End
Lemma below is the whole inductive step *for the tiling layer*.

**1.3 Caveat: the lengths do not commute (TESTED, PAPER reason).** G's run lengths are counts of
columns by height class (m = #odd heights, F, H). Doubling sends the columns of height L to columns
of height L with a ±1 rounding per height class, and there are log₂N height classes: m(2N) − 2m(N)
is unbounded (random N: max |m(2N) − 2m(N)| = 9, 12, 15, 17, 21, 23 for N ≈ 2^10, 2^13, 2^19, 2^25,
2^28, 2^37; also F, H up to 14). So Φ(G's design at N) ≠ G's design at 2N up to O(1); the recursion
must let the inventory drift and rely on B's exact packing with clock settings and spare 3+5 pairs
(B's EXACT.md, Theorem E/R) — exactly what §5 supplies. G's formulas, conversely, give a base case
for every large n at once (see SUMMARY: this makes the recursion an *explanation*, not a necessity).

## 2. The four ends in a class (PAPER)

Write N = 8u + 2j (j = n mod 4). E(N) = O ∪ C, O = odd numbers in (N/4, N], C = numbers ≡ 2 (mod 4)
in (N/2, N]. The extreme elements, k = 0, 1, 2, …:

| end | element | α | start |
|---|---|---|---|
| Olo | s_k = A + 2k | 1/4 | A = smallest odd > N/4 = N/4 + (1, ½, 2, 3/2) for j = 0, 1, 2, 3 |
| Clo | v_k = 2A + 4k = **2 s_k** | 1/2 | (C = 2·(odd numbers in (N/4, N/2]) — "V = 2S") |
| Ohi | h_k = N − 1 − 2k | 1 | |
| Chi | w_k = D − 4k | 1 | D = N − 2 (j even), N (j odd) |

**Affine lemma.** Within a class j every gadget element is α·N + (constant), so the signed sum of a
fixed rank tile ("k-th element of end e") is an affine function of N; it vanishes on the whole class
iff it vanishes at two values. Elements of an eighth site (the block of chain elements next to 5N/8
or 7N/8) are affine in N within classes N mod 16. (Ranks stay distinct and inside their chains once
the windows do not overlap, N ≥ a few hundred; see §6.)

**Parity lemma (PAPER).** A zero-sum tile (i) has an even number of odd elements; (ii) has an even
number of elements at Olo, provided its other elements have α ∈ ½ℤ (signed α-sum 0 and α(Olo) = ¼);
with an eighth site, the number of elements at 5N/8-type points is even and (#Olo + #eighth/2) is
even. (iii) An odd tile contains an odd number of C elements (E's K2); a triple at the ends is
always a chord s_{c−i} + s_{c+i} = v_c (v + v' > N and s + v ≈ 3N/4 is not at an end), and a tile
with an odd number of Chi elements has size 5 (no triple contains Chi; a 4-tile with one Chi has an
odd number of odd elements).

## 3. The End Lemma

Let G(g) be the g_e extreme elements of the four ends (g = (g_Olo, g_Ohi, g_Clo, g_Chi)), f the
number of free elements of the class (f = 1 for n ≡ 0, 3; f = 2 for the pre-gadget object n ≡ 1;
f = 0 for n ≡ 2, where the number 1 may be added to G or left as a loose exponent).

**End Lemma.** For every class j, every residue vector r ∈ (ℤ/4)⁴, some lift g ≡ r (mod 4) with
g ≤ r + (4,4,4,4) has G(g) minus f elements tileable by zero-sum tiles of sizes 3, 4, 5 **iff**
- j ∈ {0, 3} (f = 1): r_Olo and r_Ohi are not both odd;
- j = 1 (f = 2): always;
- j = 2 (f = 0, 1 optional): r_Olo is even — **necessary, and sufficient except for 26 vectors**
  (all with r_Chi odd and r_Ohi even, or r_Ohi odd and r_Chi ≡ 0), which have no tiling with lifts
  ≤ r + 4 (see below).
In every tileable case the free elements sit where the parity lemma puts them: at Olo iff g_Olo
is odd, an odd free element iff g_Olo + g_Ohi (+1 if the number 1 is tiled) is odd, else at a C end.

*Necessity* (PAPER): parity lemma (i), (ii) count the tiled odd elements and the tiled Olo elements.
*Sufficiency*: TESTED exhaustively, `endmap.py` (CP-SAT, every tiling verified exactly): class 0:
192/256 residue vectors tileable, the 64 others are exactly the (odd, odd) ones (`endmap_j0.txt`);
class 1: 256/256 (`endmap_j1.txt`); class 3: 192/256, the complement is exactly (odd, odd)
(`endmap_j3.txt`); class 2: 102 tileable, 128 excluded by parity, **26 more without a tiling at
lifts ≤ r + 4** (`endmap_j2.txt`). Reason (PAPER): in class 2 a tiled 1 needs an odd number of
Chi elements in its tile (its tile has an odd number of Ohi elements and an even number of high
elements), and every five with an odd number of Chi elements has a long span here because the
low ends start late (A = N/4 + 2): v_a + v_b + w_k = h_i + h_l forces k ≥ a + b + 3, and
s_a + v_b + v_c = s_{a'} + w_k forces a' ≥ a + 7. Whether larger lifts close the 26 cases is OPEN
(not needed: the recursion's end-only class-2 rows (0,2,0,3), (2,2,2,3) are tileable).

**The parity lemma is D's NEG obstruction.** The rows out of n ≡ 1 have residues (1,2,1,1),
(3,2,3,1) (class 2: r_Olo odd) and (1,3,1,2), (3,3,3,2) (class 3: r_Olo, r_Ohi odd): exactly the
vectors the end-only parity lemma excludes. An eighth site changes condition (ii) to
#Olo + #(5/8-site)/2 even, and twins supply the site elements in pairs — that is why those four rows
carry a 4-block at 5N/8 or 7N/8 (and only they do).
Each found tiling is checked at two values of u, hence (affine lemma) is an identity on the whole
class: **PAPER per class, as a finite list of linear identities** — 742 explicit cases, each
checkable by hand in a line; not yet a one-page proof (see §4 for what makes it short).

Meaning: the recursion's gadget is never stuck. Every residue vector the end table can produce is
tileable as soon as its parities are right, and the parities are right by construction (the free
exponents are put where the parity lemma says). **No case analysis on N' mod 256 is needed: N' mod 8
for the ends, N' mod 16 for the eighth site.**

## 4. Why it is short: dominoes pay defects (PAPER for each tile; the pattern is an observation)

Every tile in the 16 recursion rows (`rows_out.txt`) is one of:
1. **Domino quad** {x, y + d | x + d, y}: two dominoes of equal difference (run quads, Olo/Ohi pairs
   {s_k, h_i | s_{k+1}, h_{i+1}}, Clo/Chi pairs, an Olo gap-pair against a C pair, two high pairs
   (N−1)+(N−3) = N + (N−4)).
2. **Chord** s_{c−i} + s_{c+i} = v_c (exact: v_c = 2s_c). The only triple at the ends.
3. **Defect tile** = an α-relation among the points N/4, N/2, 5N/8, N with a small defect δ, plus a
   domino of difference δ that pays it:
   - off-by-δ chord + high domino: s + s' + h = v + h' (e.g. N/4+2, N/4+6, N−1 | N/2+11, N−5);
   - C pair against Chi + high domino: v + v' + h = h' + w (N/2+1, N/2+5, N−9 | N−3, N);
   - the eighth five N/4 + 5N/8 + 5N/8 = N/2 + N (N/4+2, 5N/8−3, 5N/8+3 | N/2+4, N−3);
   - the unit: 1 + x + h = (x + 2) + w with h − w = 1 (1, 5N/8−1, N−1 | 5N/8+1, N−2).
So the whole end region is "dominoes, plus at most two defects paid by dominoes". The defects are
forced: an odd number of tiled C elements forces an odd tile (parity lemma iii), and an odd number of
tiled Chi elements forces a five (no triple reaches Chi).

## 5. Counts for the packing layer (Agent B's request)

Table (`rows_out.txt`, fewest odd tiles; the two rows of a transition always have the same counts):

| transition | n3 | n4 | n5 | odd tiles used |
|---|---|---|---|---|
| 0 → 0 | 1 | 1 or 3 | 0 | one chord |
| 0 → 1 | 0 | 0 or 2 | 0 | none (the two new numbers N'−1, N' are the free pair) |
| 1 → 2 | 0 | 0 or 1 | 2 | unit five + eighth five |
| 1 → 3 | 0 | 1 or 2 | 2 | two eighth/defect fives |
| 2 → 0 | 1 | 2 | 0 | one chord |
| 2 → 1 | 1 | 1 or 2 | 1 | chord + C-pair five |
| 3 → 2 | 0 | 3 | 1 | one high five (1 loose, n' ≡ 6 mod 8) |
| 3 → 3 | 0 | 0 or 1 | 2 | two defect fives |

Write γ(T) = (n3, n5) of the last transition T. The step splits every bulk tile (two children of the
same size), re-cuts reserves and site blocks into quads, and dissolves the old gadget. Hence

  **(p, q)(N') = 2·[(p, q)(N) − γ(T_old)] + γ(T_new)**, i.e. the bulk inventory doubles exactly and
  (p, q)(N) = 2^k (p, q)_bulk(base) + γ(last transition).

So δ = (p, q)(N') − 2(p, q)(N) = γ(T_new) − 2γ(T_old) ∈ [−2, 1] × [−4, 2]; K_p = 2, K_q = 4 (not 12).
The number of quads follows from the sizes. γ depends only on the transition, which is determined by
two consecutive residues of n mod 4, i.e. by the binary digits of n.

## 6. Range

`rows.py` checks each row's rank tiling at 33 values of N' from 2^10 to 2^40 in its class.
`rows_small.py` (`rows_small_out.txt`) checks every N' of each row's class in [40, 8192] exactly,
including room for one reserve run quad per end and two per side of each site: **every row is valid
for every N' > 148** (the last failures are window overlaps at N' ≤ 148). With the affine lemma the
16 rows are therefore valid for all N' > 148 (TESTED up to 8192 directly, PAPER beyond by
affinity, since 8192 > 2·(largest offset)). D's earlier bound 344 came from larger gadget sizes.
