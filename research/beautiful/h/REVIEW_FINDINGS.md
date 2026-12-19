# Review findings on the baseline (Agent H, round 1, 2026-12-19)

Scope read: `exp/elegant-induction:research/elegant_induction/LOG.md` (S1–S3, doubling
experiment), `exp/elegant-proof:research/elegant/results.md` (R1–R8, N1–N3),
`exp/binary-final:research/binary_final/ref/PROOF.md` (v4), `exp/binary-final:paper/power_products.tex`
@ fe75fcb, `research/beautiful/STATE.md` (hints H1–H6), MISSION §5–§8 numerical claims.
Severity: **E** = error, **G** = gap, **O** = overstatement, **N** = note/improvement.

**No mathematical error found.** Every numerical claim I re-derived or re-computed holds (list
at the end). Findings:

## F1 (O): the doubling LOG's "Consequence" overstates what was tested
`elegant_induction/LOG.md`: "an induction N → 2N needs only (i) one rebalancing per set bit of N,
(ii) boundary patterns for N ≢ 0 (mod 8) and for 2N + 2, (iii) the 2-adic balance."
* All five tested chains (64, 72, 88, 120, 104 → ×16) start at N ≡ 0 (mod 8) and only double,
  so every N reached is ≡ 0 (mod 8): the +2 transition and the boundary patterns (ii) were
  never exercised. The chains cover the zero-density set {N₀·2^k}.
* (i) was done by CP-SAT with up to 3 helper groups, (iii) by local search; neither is a rule.
  "Only" hides that (i)–(iii) are the whole open problem (MISSION §15: "a successful sequence
  of doubling experiments does not establish inductive closure").
* The +2 step from N ≡ 0 (mod 8) always lands at n′ = 2n + 1 ≡ 1 (mod 4), the residue that is
  one base short in the binary scheme (R3) and needs the square gadget in Design L. So (ii) is
  not a boundary formality.
Reproduction: `checks/plus_two.py` (E(2N+2) vs split(E(N)) per residue; N ≡ 0: two new
exponents 2N+1, 2N+2; N ≡ 4: four missing; TESTED N ≤ 6000).

## F2 (G, new obstruction for every doubling invariant): residue type is inherited
Children inherit the type: x odd ↦ 2x ± 1 odd; x ≡ 2 (mod 4) ↦ 2x ± 2 ≡ 2 (mod 4). A zero-sum
signed group of odd length contains an element ≡ 2 (mod 4) (a signed sum of an odd number of
odd numbers is odd). Hence a column 1 whose exponents are all odd cannot feed an odd-height
column 3 at the next doubling. Minimal reproduction (`checks/running_example.py`, first design
printed, N = 32):
column 1 = 1^+19 2^+21 4^−27 8^+23 16^−31 32^+25 (all odd); at N = 64 the new column 3 has
height 5 and must be filled from the 12 (odd) children: impossible. Any invariant for the top
bit (WISH 3) must control the residues in column 1. More generally, the number of elements
≡ 2 (mod 4) in each tile is conserved by splitting: a conservation law for Agent F.

## F3 (N): S3's per-bit corrections are an artefact of the column pairing
S3 is correct (TESTED N ≤ 8000) but compares *multisets* of heights. With the natural pairing
of columns k ↦ 2k ± 1 (the same rule as the exponent split, U1), a child column is one cell
taller/shorter only twice per **run of consecutive 1s** of N, not per set bit: the
(j+1, j+1) → (j, j+2) corrections telescope along a run. N = 1022 = 1111111110₂ has 9 set
bits but needs only 2 events. Reproduction: `checks/column_split.py` (all even N < 2^15),
proof in `U1_GRID_DOUBLING.md`. MISSION §5 Property 3 ("discrepancies governed by the binary
digits") stays true; the more precise statement is "by the runs of 1s".

## F4 (N): S1's three boundary patterns are the same phenomenon as S3
The patterns (N ≡ 2: extra {N/2, N, 2N+2}; N ≡ 4: missing {N/2+1, N+2}; N ≡ 6: extra {2N+2};
TESTED N ≤ 4000) are U1's run-of-ones events at heights 0–2, where a column crosses the line
between height 2 (exponents) and 3 (bases). Worked out by hand for N ≡ 2 (mod 8) in
`U1_GRID_DOUBLING.md`. Exposition should present one phenomenon, not three lists.

## F5 (O, minor): STATE.md states S2 without its hypothesis
STATE §1: "S2 `group_split`: every zero-sum signed group splits into two zero-sum children".
The Lean theorem requires the entries to be odd or ≡ 2 (mod 4) (true for exponents). For
entries ≡ 0 (mod 4), d is undefined.

## F6 (N): the "two halves of column 1" (S3, top bit) are columns 1 and 3
Concretely, for N = 2^t, Φ maps column 1 (height t+1) to column 1 (height t+2, its top cell 2N
has no parent) and column 3 (height t: the would-be cell 3N falls off). Since column 1 is exempt
from (Z) and column 3 is not, the top bit is *qualitatively* different from the other runs
(it is the only place where a free column feeds a constrained one). Exposition and invariants
(WISH 2/3) should treat it explicitly.

## F7 (N): pure re-packing fails at small N
For N = 32 with every column (column 1 included) tiled by zero-sum tiles, the doubled tile
inventory cannot be re-packed into the heights at 64 (PAPER, two cases, see
EXPLAINABILITY_AUDIT WISH 2). A doubling induction via rigid tiles needs a base with flexible
columns (height ≥ 8, N ≥ 2^8 or so).

## Re-verified claims (all hold)
Exact checks in `checks/foundations.py` (`foundations.out`): paper solutions n = 3, 4, 5, 6 and
the n = 12 example (both sides 2¹⁷⁴3³⁶5²³); R1 for n ≤ 4000; "height ≤ 2 ⇔ k > N/4"; S1 for
N ≡ 0 (mod 8) ≤ 4000 and the boundary patterns; S2 on 19062 groups; S3/H1 for N ≤ 8000;
translation invariance; D₊ + D₋ = 4D on 9 + 14 = 23 (13 + 7 = 20).
By hand: paper Table `tab:shapes` (all six sums and defects), Lemma `lem:odd`, eq. (Kj),
Lemma `lem:counts`, I1–I6 derivations, Lemma `lem:root`, Lemma `lem:K` (constants 17N/128 − 31.5
and −91), Lemma `lem:max`, Lemma `lem:parity`, the coins' defects −1, −2, 4 and their ten odd
numbers, the A-run hole h = b_{F−1}, the n = 12 sign choice. STATE hints H1 (TESTED, and a
two-line proof via ⌊y + ½⌋ − 2⌊(y+1)/2⌋), H2 (correct as stated: it needs d(x) = d(y);
children of an odd and an even single never form a zero-sum quad), H3, H4 (algebra correct).
Not re-checked: the n = 4096 running-example table of the paper, `construct.py`'s range claims,
the certificate count 4091/4093.
