# Explainability audit (Agent H, round 1, 2026-12-19)

Subjects: (a) **Design L** (`exp/binary-final`: `research/binary_final/ref/PROOF.md` v4, paper
draft `paper/power_products.tex` @ fe75fcb), (b) **the doubling program** as it stands (S1–S3 of
`exp/elegant-induction`, the doubling experiments, MISSION §5, plus my U1). Statuses: LEAN,
PAPER, TESTED, CONJECTURE, OPEN, REFUTED. Elegance, confidence, and formalization are kept
separate. Supporting files: `EXPLAINER_BASELINE.md` (storyboard), `U1_GRID_DOUBLING.md`,
`checks/`.

---

## 0. Verdicts at a glance

| | Design L | Doubling program (today) |
|---|---|---|
| What it proves | all n ≥ 4096 (+ certificates 3..4095) | nothing yet for an infinite set of n |
| Correctness confidence | very high: LEAN (`binaryTheorem`), PAPER, my spot checks agree | ingredients LEAN/PAPER (S1, S2, U1); closure OPEN |
| Formalization | complete for n ≥ 4096; all-n compile pending | `Split.lean` (S1, S2) only |
| Tier (MISSION §3) | **C** (beautiful reduction + heavy bookkeeping) | **not a proof**; *potential* A, if WISH 2–4 below hold |
| Weighted score (0–100) | **45** | as a proof: n/a; the explained part scores ≈ 75 |
| Screen time to full understanding | ≈ 8 min of ideas + ≈ 30 min of bookkeeping nobody watches | ≈ 8 min (ideas), then an honest "open" card |

Scorecard for Design L (each 0–10, weights of MISSION §3):

| criterion (weight) | score | reason |
|---|---|---|
| conceptual simplicity (25) | 5 | reduction (Z)+(D) and the absorber are simple; the families are a catalogue |
| natural motivation (20) | 4 | why c = ⌊N/32⌋, why the hole, why coins at x₁ cannot be anticipated |
| uniformity (15) | 5 | one identity s+v=b in two runs, but six piece shapes and three chains |
| visual interpretability (15) | 5 | columns, levers, coins: visual; the chain table: not |
| exceptional cases (10) | 4 | n ≡ 1 (square gadget), n ≡ 2 (exponent 1), parity switch, hole, junk ≤ 12 |
| independence from computation (10) | 3 | 4093 certificates for n < 4096 |
| generality (5) | 5 | the column reduction is general; the families are specific |
| **weighted** | **4.5 / 10** | Tier C |

---

## 1. Design L: step-by-step grading

Columns: *Mot* = can the viewer anticipate the step (0–3); *Vis* = can it be drawn (0–3);
*Inev* = does it feel forced (0–3); *Sec* = screen seconds needed for a real explanation;
*Rediscover* = could a viewer re-invent it a week later.

| step | content | status | Mot | Vis | Inev | Sec | Rediscover |
|---|---|---|---|---|---|---|---|
| L1 | bases = odd part ≤ N/4, columns k·2^i | PAPER/LEAN | 3 | 3 | 3 | 90 | yes (after "big primes are exponents") |
| L2 | (Z) per column kills all odd primes | LEAN | 3 | 3 | 3 | 60 | yes |
| L3 | prime 2 = torque Σ i·(±x) | LEAN | 3 | 3 | 3 | 60 | yes |
| L4 | zero-sum tiles are translation-invariant | PAPER/LEAN | 3 | 3 | 3 | 30 | yes (couples) |
| L5 | complete sequences / absorber | LEAN | 2 | 3 | 2 | 90 | yes (binary change-making) |
| L6 | count: bases = exponents ± 1 (R1) | PAPER | 2 | 3 | 2 | 45 | partly |
| L7 | residue patches: n ≡ 2 (exponent 1), n ≡ 1 (square gadget p², p ≈ √(87N/128)) | PAPER/LEAN | 1 | 2 | 1 | 60 | n ≡ 2 yes; the gadget's existence yes, the constant 87/128 no |
| L8 | piece per column by L mod 4 (3,5,6,0) + quads | PAPER | 2 | 2 | 1 | 45 | partly: why sixes rather than 3+3? |
| L9 | A-run s_i ↑2, v_i ↓4, b_i consecutive | PAPER | 1 | 3 | 1 | 60 | the trick is pretty, not forced |
| L10 | C-run, all triples of torque 4c, c = ⌊N/32⌋ | PAPER | 1 | 2 | 0 | 45 | no (why N/32?) |
| L11 | fives (triple off by 2 + domino ξ, ξ+2), hole h | PAPER | 0 | 1 | 0 | 60 | no |
| L12 | sixes X(y) on a window of 7 | PAPER | 0 | 1 | 0 | 30 | no |
| L13 | coins 1, 2, 4 as three loose quads at x₁ | PAPER | 1 | 2 | 0 | 30 | no |
| L14 | three chains S, V, B; 21 blocks; I1–I6 | PAPER/LEAN | 0 | 1 | 0 | 300+ | no |
| L15 | cutting runs into quads, spare dominoes, junk ≤ 12 into column 1 | PAPER/LEAN | 1 | 2 | 1 | 60 | yes in spirit |
| L16 | exact count 4(Q_s − Q_d) = C₁ − |J| | PAPER/LEAN | 1 | 1 | 1 | 60 | no |
| L17 | (K) enough eights, (T) sizes ≤ 4c(c−1), parity switch | PAPER/LEAN | 1 | 1 | 1 | 90 | no |
| L18 | n < 4096 by 4093 certificates | LEAN (computation) | 0 | 0 | 0 | 15 | no |

**Ugly steps a viewer could not rediscover** (research targets, mostly Agent G): L10–L14
(a catalogue of five piece shapes with hand-tuned parameters c, a, x₀, x₁, ξ, h and six
inequalities), L16–L17 (counting slack), L7's constant, L18 (the huge finite base). L1–L5 are
already explainer-grade; L6, L8, L15 are acceptable.

### Design L: the three explanations

**One paragraph.** Write every number as an odd number times a power of two and stack the
numbers with the same odd part into a column. Use the tall columns (odd part ≤ N/4, exactly
half the numbers) as bases and the rest as exponents. If the exponents in every column cancel
in sign, every odd prime is balanced at once; only the power of 2 remains, and it is a torque:
the sum of height × signed exponent. A cancelling group of exponents has the same torque
wherever it sits, so the remaining problem is to give ± signs to a list of integers summing to
zero; that is easy when the list contains coins 1, 2, 4, 8, 8, … (complete sequence). Design L
is an explicit recipe that, for n ≥ 4096, cuts the exponents into cancelling groups of the
right lengths and builds the coins.

**One page (mechanism + example).** The mechanism is Scenes 3–8 of `EXPLAINER_BASELINE.md`; the
worked example is n = 12 (paper §2.3, re-checked: both sides 2¹⁷⁴3³⁶5²³) or n = 8 (236 designs,
one shown). For the construction itself: the single identity s + v = b (s odd in (N/4, N/2],
v ≡ 2 mod 4 in (N/2, N], b odd in (N/2, N]) gives triples; sliding s up by 2 while v slides
down by 4 makes b run through consecutive odd numbers (A-run); sliding all three up (C-run)
makes every triple have the same torque 4c, the large coins; everything left on the number line
comes in arithmetic progressions, cut into 4-tiles of torque 8 or 16; three special 4-tiles
have torques 1, 2, 4. Columns of height L take a 3-, 5-, 6-piece or nothing (L mod 4) plus
4-tiles; ≤ 12 leftovers go to column 1.

**Complete explanation: dependencies and exceptional cases.** (1) Reduction (Z)+(D) ⇒
products equal [LEAN]. (2) Count R1 and the residue patches: n ≡ 2 (1 becomes an exponent),
n ≡ 1 (square gadget with p odd, p² ∈ [81N/128 + 16, 87N/128], Lemma 5) [PAPER+LEAN].
(3) Column census C1–C5 (floors, ±1) [PAPER, LEAN]. (4) Parameters c, a, x₀, x₁, ξ, h and
inequalities I1–I6 (from N ≈ 1000) [LEAN]. (5) Chains: 21 blocks covering S, V, B exactly,
well-formedness from I1–I6 [LEAN]. (6) Run cutting, spare dominoes paired into loose quads, junk
J ≤ 12 ≤ C₁ − 1 [LEAN]. (7) Exact count 4(Q_s − Q_d) = C₁ − |J| [LEAN]. (8) Filling [LEAN].
(9) Coins: 1, 2, 4 (coin quads), 8^K (K > 17N/512 − 13), w = 4c (c−1 C-triples), (K) and (T),
parity switch via T* [LEAN]. (10) Absorber [LEAN]. (11) n < 4096: certificates [LEAN by
computation]. Exceptional cases: n mod 4 (three distinct treatments), the hole, the parity
switch, column 1 junk, the threshold. Critical path length ≈ 11 lemmas, of which 5 are pure
bookkeeping.

### Design L: the seven questions

1. *Anticipate the next step?* Yes for the reduction, the torque, and the coins. No from the
   A-run on: the viewer cannot predict c = ⌊N/32⌋, the fives, the hole, the sixes.
2. *Definitions when needed?* The paper does well (each family is defined just before use), but
   the reader must hold ≈ 15 parameters at once in the chains table.
3. *Every operation visualizable?* Columns, levers, tiles, flips, coins: yes. Chains: only as the
   bar figure of the paper (Figure `fig:chains`), which shows *that* things fit, not *why*.
4. *Memorization instead of understanding:* the five piece shapes, the coin quads at x₁, the
   choice of p, the inequalities.
5. *Details that conceal a deeper principle:* (i) the pieces by L mod 4 hide that the real
   need is "some 3-tiles, 4-tiles, 5-tiles, freely concatenated" (any L ≥ 3 is a sum of 3s, 4s
   and 5s); (ii) the C-run's constant torque 4c hides the general fact that a run of triples has
   torque linear in the index; (iii) the parity switch hides a parity invariant (the total
   torque mod 2 is determined by the multiset of exponents at odd heights); (iv) the junk
   bookkeeping hides that column 1 is the only "free" column and works as a buffer; (v) the
   threshold 4096 hides that nothing in the method is asymptotic except the counting slack.
6. *Reconstruct a week later?* The first half (reduction, torque, coins) yes; Design L itself
   no; at best "triples from s + v = b, chop the rest into quads, coins".
7. *Reusable idea?* Yes: complete sequences as absorbers; "make every prime but one balance
   locally, then solve a 1-D signed-sum problem" is a general technique for multiplicative
   equations.

---

## 2. The doubling program: step-by-step grading

| step | content | status | Mot | Vis | Inev | Sec | Rediscover |
|---|---|---|---|---|---|---|---|
| D1 | exponents split x ↦ 2x ± d(x) (S1) | LEAN for N ≡ 0 (8) | 2 | 3 | 2 | 60 | yes once U1 is shown |
| D1′ | **U1**: whole grid splits, Φ(2^i m) = 2^i(2m ± 1); one gained and one lost cell per run of 1s | PAPER + TESTED | 3 | 3 | 3 | 90 | yes ("cell division") |
| D2 | zero-sum tiles split into two zero-sum tiles (S2) | LEAN | 3 | 3 | 3 | 45 | yes (parity pairing) |
| D3 | column heights reproduce except per binary digit (S3) | PAPER | 2 | 3 | 2 | 60 | yes, *better via U1* (runs, not bits) |
| D4 | torque doubles exactly (cell-wise: 4D; tile-wise: D₊ + D₋ = 4D) | PAPER | 3 | 3 | 3 | 30 | yes |
| D5 | repair the run-of-ones defects | **OPEN** (TESTED by search) | 2 | 2 | ? | ? | — |
| D6 | column 1 → column 3 (free column feeds a zero-sum column) | **OPEN** (TESTED by search) | 2 | 2 | ? | ? | — |
| D7 | N → 2N + 2 (new exponents 2N+1, 2N+2; residue changes) | **OPEN** (untested) | 2 | 2 | ? | ? | — |
| D8 | invariant closed under both transitions | **OPEN** | — | — | — | — | — |
| D9 | finite base | OPEN (depends on D8) | — | — | — | — | — |

### Doubling program: the three explanations

**One paragraph.** Split every number 2^i·m (m odd) into 2^i(2m − 1) and 2^i(2m + 1): the board
1…N becomes the board 1…2N, each column becomes a pair of twin columns, each exponent two
neighbouring exponents. A cancelling group splits into two cancelling groups, and if children
inherit the height and pan of their parent, the torque is multiplied by 4, so a balanced
solution stays balanced. The doubling is perfect except for one cell gained and one lost at
each block of 1s in N's binary expansion, and except that column 1 (free) has column 3 (not
free) as a child. *If* those few defects can always be repaired by moving a few rigid tiles,
reading the binary digits of n builds a solution from a small one. The last sentence is OPEN.

**One page.** Mechanism: U1 (`U1_GRID_DOUBLING.md`), S2, D4. Worked example: Scene 9 of the
storyboard: N = 32 → 64 (9 + 13 = 22 ↦ 17 + 25 = 42, 19 + 27 = 46; quad 17 + 25 = 19 + 23 ↦
35 + 51 = 39 + 47, 33 + 49 = 37 + 45; new column 3: 34 + 41 + 43 = 55 + 63), continued to 256,
all verified exactly (`checks/running_example.out`). The defect structure for N = 2^t is
minimal: the cell 2N is new, 3N falls off; i.e. only column 1 → columns 1 and 3.

**Complete explanation (what exists, and the gaps).** U1 [PAPER, TESTED]; S1 = U1 on exponents
for N ≡ 0 (mod 8) [LEAN]; S1 boundary for other residues [TESTED N ≤ 4000]; for N ≡ 0 (mod 8),
E(2N + 2) = split(E(N)) ⊔ {2N + 1, 2N + 2} [TESTED N ≤ 6000, `checks/plus_two.py`; other
residues: N ≡ 2: split has extra {N/2, N} and misses 2N+1; N ≡ 4: misses N/2+1, N+2, 2N+1,
2N+2; N ≡ 6: misses 2N+1]; S2 [LEAN]; D4 [PAPER]. Gaps: D5, D6, D7, D8, D9, and the residue
bookkeeping of R1/R3 (n ≡ 1 mod 4 is one base short and N → 2N + 2 from N ≡ 0 (mod 8) lands
exactly there). The tested chains (64→1024, 72→1152, 88→1408, 120→1920, 104→1664; 32→256 here)
all stay in N ≡ 0 (mod 8) and never take the +2 step.

### Doubling program: the seven questions

1. *Anticipate?* Yes, strikingly: "what if we double?" is the natural question, and each
   answer (exponents split, tiles split, torque ×4) is predictable after the first.
2. *Definitions on time?* Yes: only d(x), split, defect, runs of 1s.
3. *Visual?* Fully: cell division of the grid, twin columns, tiles as rigid bricks.
4. *Memorization?* Today: the repair rules do not exist, so there is nothing to memorize; that
   is exactly the gap.
5. *Hidden principle?* The per-bit corrections of S3 are artefacts of an arbitrary pairing of
   columns; with the natural pairing k ↦ 2k ± 1 they telescope to *two events per run of 1s*
   (U1). S1's residue patterns are the same events at the lowest levels.
6. *Reconstruct a week later?* The positive part yes ("everything splits; only the binary
   boundaries break"); the repairs, unknown.
7. *Reusable?* Yes: self-similarity of {1..N} under m ↦ 2m ± 1 on odd parts applies to any
   problem organized by odd part.

**Elegance-by-relocation warning (MISSION §13).** A doubling proof that writes "repair each
discrepancy (Lemma R)" and proves Lemma R by CP-SAT, by a case table, or by a reserve argument
with unexplained constants would score high on the visible storyboard and low on the real
one. I will score such a candidate on the critical path *including* Lemma R.

---

## 3. What the ideal (Tier A/S) explainer would look like

### The single picture

**The board 1…N as a staircase of columns (odd part across, power of two up), and its cell
division**: at 2N every column has become a pair of twin columns, every cell two cells at the
same height, every exponent two neighbouring exponents, every cancelling tile two cancelling
tiles, every torque ×4. "The solution at 2N is the solution at N drawn twice, interleaved."
The only places where the picture tears are at the binary digits of N, one tear per block of
1s, plus the free column 1, whose twin (column 3) is not free. Tiles are rigid bricks that can be
slid to any column without changing anything (translation invariance), so tears are mended by
moving bricks. The theorem becomes "a staircase that doubles, plus a few brick moves per binary
digit". That is the "hiding in plain sight" moment: the board 1…2n really is two interleaved
copies of the board 1…n.

### Ideal storyboard (scenes 1–9 as in EXPLAINER_BASELINE.md; then:)

10. **Bricks.** Every column is a stack of rigid zero-sum bricks of heights 3, 4, 5 (every
    height ≥ 3 is a sum of such). Doubling turns each brick into two bricks of the same height.
11. **Tears.** For each block of 1s in N: one column is one cell too tall, another one cell too
    short. Mend by a brick cycle (e.g. a column holding 3 + 5 gives them away and takes 4 + 4):
    no arithmetic, no torque change.
12. **The free column.** Column 1 is stacked with bricks too, so the top bit is just another
    tear (WISH 2), or a dedicated "seed" mechanism (WISH 3).
13. **The odd step.** n → 2n + 1 is the doubling of the board 1…N+1: the old picture plus one
    number. The two new exponents 2N+1, 2N+2 join one fixed brick (WISH 4).
14. **Binary digits.** Start from a few seeds; read n's digits; each digit is one doubling and
    a few brick moves. Final shot: n = 1011₂ built live.

### WISHES (the statements whose proof would make this storyboard a proof)

**WISH 1 (exact doubling): done.** U1, PAPER (`U1_GRID_DOUBLING.md`). Formalizing it (and the
cell-wise torque identity D4) in Lean would be cheap and reusable.

**WISH 2 (fully tiled doubling; packing lemma).** *Call a design at N **tiled** if every column,
including column 1, is a concatenation of zero-sum tiles of sizes in {3, 4, 5} with total torque
0. Find an explicit reserve condition R(N) (e.g. "at least ρ(N) columns contain a 3-tile and a
5-tile") such that: a tiled design with R(N) at N ≡ 0 (mod 8) gives, by splitting every tile
and re-packing the *unchanged* multiset of tiles into the columns of 2N, a tiled design with
R(2N).* No arithmetic is involved: exponents are exactly split(E(N)) = E(2N) (S1), torque is
4·0 + 0 (tiles are moved intact), so only a **packing statement about integer heights** remains:
the doubled tile inventory must pack into the column heights of 2N, which differ from the
doubled heights by one ± pair per run of 1s (U1). This is the cleanest target for Agents A, B, D.
Known: (NEG, PAPER, small case) at N = 32 pure re-packing is impossible: the tilings of
column 1 (height 6: 3+3 or 6), column 3 (4), columns 5, 7 (3) double to {3⁸, 4²} or
{6², 4², 3⁴}, which cannot fill heights {7, 5, 4, 4, 3, 3, 3, 3} (7 and 5 need a 4-, 5- or
mixed tile that is not available). So the base N₀ must be large enough to own flexible columns
(height ≥ 8). Also known: with two equal short columns [4], [4] → [3], [5] no single swap
exists (earlier finding "needs a triple"); a third, flexible column must take part.

**WISH 3 (seed mechanism for column 1 → column 3), if WISH 2's "column 1 is tiled" is too
strong.** *A condition C on column 1's content such that the children of column 1 can always
be rearranged into a zero-sum column 3 (height t) and a column 1 satisfying C, with a torque
change absorbable by flips.* Known constraint (PAPER): children inherit residue type, and an
odd-length zero-sum group contains an even element, so C must guarantee elements ≡ 2 (mod 4)
in column 1 whenever the next column 3 has odd height (REVIEW_FINDINGS F2).

**WISH 4 (the +2 step as one brick).** *For N ≡ 0 (mod 8), E(2N + 2) = split(E(N)) ⊔
{2N + 1, 2N + 2}* (TESTED N ≤ 6000; PAPER-easy). Wish: a uniform way to absorb the two new
exponents and the residue change (n′ = N + 1 ≡ 1 mod 4 is one base short, R3) by one fixed
gadget, and the corresponding statements for the other residues (patterns above), so that the
invariant of WISH 2 is closed under both transitions. This is the place where the current
mathematics is weakest; no experiment has yet taken a +2 step.

**WISH 5 (torque for free).** With intact bricks and inherited orientations the torque is 0
automatically (D4). If a repair must break a brick or use column-1 singles, wish for an
orientation rule (children oppositely oriented: D₊ − D₋ = 2δ, MISSION §8) that makes the
correction a sum of small even numbers with free signs, absorbable by a self-reproducing coin
set (children of coins 1, 2, 4 are again coins).

**WISH 6 (small foundation).** A seed set of designs for a finite range of N (ideally all
N ≤ 2·N₀ + 2 for a small N₀) from which WISH 2/4 reach every N, verified by exact certificates
of size comparable to a few pages.
