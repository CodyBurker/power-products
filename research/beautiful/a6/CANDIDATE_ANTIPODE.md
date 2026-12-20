# CANDIDATE_ANTIPODE — antipodes and doubles (Agent A, adjustment 6)

Status: **CAND** (paper rules) + **TESTED** (exact sweep, no search; §7) + **LEAN** for the local
identities only (`lean/Antipode.lean`; §8). Not a proof of the conjecture. A variant with sevens as
single tiles (one move, "flip and pay twice") is §10; obligations with status: `PROOF_SKETCH.md`.
It *reuses* the verified frame (columns, tiles, torque, stack, greedy + bank; `LN/`), and
*replaces* the whole middle of Free Sixes: the two triple families, the interval layout, the gap
parities, the five-pairs, the re-cut, the window quad, the hole pair.

Notation: N = 2n; O = odd exponents (odd numbers in (N/4, N]); S = the small ones (≤ N/2);
V = 2·S = even exponents. For x ∈ S the number 2x is *the double of x*.

## 0. Answer to the owner's question, property by property

"Begin with a complete, easily understood partition of the exponent inventory and transform it by
local exchanges that automatically preserve …":

| property | how it is kept | status |
|---|---|---|
| starting partition | the odd exponents in antipodal pairs (Gauss's pairing): all sums equal, so any two pairs are a quad; the even exponents are still in stock | LEAN (`antipodePairs_perm`, `_sum`) |
| complete coverage, distinctness | a move never takes an exponent out: a flip adds stock (a double, or two neighbours of a double) to an existing tile; the diagonal attaches one even exponent to one pair | by construction; global list statement PAPER |
| arithmetic cancellation | a flip conserves the signed sum (`flip_pay`); pair + its difference is zero-sum (`diagonal_tile`) | LEAN |
| valid sizes | quad flipped 0, 1, 2 times = 4, 5, 6 (and 7 in the variant §10); triple = diagonal | LEAN (forms) |
| leftovers | unused pairs: any two are a quad. Unused doubles: one run, length ≡ 0 mod 4 by a cell count | PAPER (`PROOF_SKETCH.md` §3) |
| weighted balance ΣD = 0 | **not automatic**: unchanged from the baseline (one triple in its even order, greedy, bank of coins) | LEAN frame, hypotheses PAPER |
| what does not follow from the moves | the count gadgets by n mod 4 (unchanged); the minimal triples with their echo quads (a third device: ≈ N/240 + (0..2) of them in the main candidate, only 0–2 by n mod 8 in the variant; at least one sum-type triple is forced in the classes 2, 3, 6, 7); room (two inequalities); small n | PAPER / TESTED |

So: interval layout, gap parities, the two triple families and their sizing, five-pairs, re-cut,
window quad and hole pair are replaced by two generating moves (attach the difference; flip and
pay twice) and one small device (minimal triple with echo). Leftover management disappears as an independent problem on the odd track and
shrinks to one count on the even track. Balancing and the base-count gadgets are untouched.

## 1. The construction on one page

**A. Antipodes (the complete partition we start from).** Let O′ be the odd exponents that go
into tiles: an even number 2P of consecutive odd numbers o_0 < … < o_{2P−1} (if |O| is odd, its
top element leaves first, §1.F). Pair them from the outside in: {o_i, o_{2P−1−i}}. Write
x̄ = C − x for the partner of x, C = o_0 + o_{2P−1}.

* All pairs have the same sum C. So **any two pairs form a quad** x + x̄ = y + ȳ.
  The odd track is completely tiled before anything is designed, and no property of the
  tiling depends on which pairs are neighbours: there are no runs, no gaps, no gap parities.
* The differences x̄ − x are 4P−2, 4P−6, …, 10, 6, 2: **every number ≡ 2 (mod 4) up to
  D0 = o_{2P−1} − o_0, each exactly once.** [LEAN `antipode_diff`, `antipode_sum`]

**B. The diagonal (triples).** The even exponents are numbers ≡ 2 (mod 4). So every even
exponent v ≤ D0 is the difference of exactly one pair, and x + v = x̄ is a triple.
These are the a ≈ N/16 outermost pairs (x ≤ 3N/8) with the lower half of V.
[LEAN `diag_ssum`, `diag_D`]. (This is the fold with the largest possible number of triples; no
orientation holds more than N/16.)

**C. Doubles (fives and sixes).** A pair {x, x̄} is a *piece* of signed sum C. If x is small and
its double is unused, {2x, x̄ ‖ x} is a piece of the same sum C: 2x + x̄ − x = C (a *loaded
pair*). **Two pieces of the same sum on opposite sides are a tile** [LEAN `tile_of_pieces`,
`pair_piece`, `loaded_piece`]:

    pair − pair = quad,   loaded − pair = five,   loaded − loaded = six.

Equivalently, *flip-and-double*: in any tile a small element y may change sides if 2y is added
on its old side, (+y) → (−y, +2y); the sum is conserved and the size grows by one
[LEAN `flip_double`]. The loaded pairs are the top F + 2H elements of S that still have their
double (F fives, H sixes); each five takes one plain pair from above S.

**D. How many diagonal triples (a parity law, not a table).** Every tile except a diagonal
triple uses an even number of pairs. So the number of diagonal triples must have the parity of the
number of pairs: use them all, or all but the outermost one (its even exponent D0 then stays in
stock, next to the other unused doubles). The rule does not look at the columns. [By n mod 8 the
outermost pair stays open in the classes 2, 3, 4, 5; PAPER, `PROOF_SKETCH.md` §2.]

**E. Missing triples.** If the columns need k more triples than the diagonal gives
(k = #columns of height ≡ 3 mod 4, ≥ 7, plus 0, 0, 2, 2, 1, 0, 1, 1 for n ≡ 0, …, 7 mod 8), make k
*minimal triples* (r − 2) + (r + 2) = 2r right below the loaded pairs, r stepping by 6. Each
breaks two pairs; its two widows (r − 2)‾ and (r + 2)‾ are 4 apart and are paid by the V-domino
{2(r + 2), 2(r + 4)}: an *echo quad*. One minimal triple with its echo uses three consecutive
doubles and is exactly what a column of height 7 needs (3 + 4).
[LEAN `minimal_ssum`, `echo_ssum`, `widows_apart`]

**F. The count gadgets (as in the baseline, with one loose rule).** The odd track must be even
(every tile has an even number of odd exponents). If |O| is odd its top N − 1 leaves: onto the
cell 1 (1^(N−1)), or — when there is one base too many (n ≡ 2 mod 8) — into the triple
1 + (N − 2) = (N − 1) with the base 1 as an exponent. If |O| is even the cell 1 takes the top
even exponent, or — one base too many (n ≡ 6 mod 8) — the top power of two. One base short
(n ≡ 1 mod 4): (p²)^e = p^(2e) with p the largest odd number with p² ≤ n and **e = p² − 4**;
the antipodes of p² and of e are two widows 4 apart, and the doubles 2p² − 4, 2p² are a
V-domino: one more echo quad, in one form (no case distinction).

**G. Leftovers.** The unused even exponents are one run (released D0, then the doubles between
the diagonal and the minimal triples); its length is ≡ 0 (mod 4) *automatically* (cells =
exponents, and the number of free pairs is even): V-dominoes, V-quads. The unused pairs form
quads in any way; four neighbouring unused pairs are cut as two coins (4 consecutive odd
numbers each) to stock the bank.

**H. Stack and balance**: unchanged (any tile of the right size on any column; parity switch on
one diagonal triple, greedy, bank). [LEAN frame: `solution_of_inventory`]

## 2. Discovery story (how a curious viewer finds it)

1. After "one prime at a time" the puzzle is: cut the exponents into zero-sum groups of the sizes
   the columns need. The viewer has a row of odd numbers (σ, σ+2, …, N−1) and a shorter row of
   even numbers.
2. *Gauss's trick.* How do you make equal sums out of a row of consecutive numbers? Pair the
   first with the last, the second with the second last. Every pair has the same sum, so any two
   pairs balance: quads for free. (Everybody knows this picture from 1 + 2 + … + 100.)
3. *Look at the differences instead of the sums.* The pairs have differences 2, 6, 10, 14, … —
   and the even exponents are exactly numbers of this kind (2 mod 4). A pair and "its" even
   number balance: x + v = x̄. The triples are not designed, they are read off.
4. *Why are the even exponents 2 mod 4?* Because they are the doubles of the small odd
   exponents. So each small x owns a double 2x. What can a double do? 2x − x = x: a pair may
   swallow the double of its own small element and keep its sum. Loaded and plain pairs, all of
   sum C: 2 + 2 = 4, 3 + 2 = 5, 3 + 3 = 6 — exactly the sizes the columns ask for.
5. Count: the diagonal gives N/16 triples, the columns of height 3 are N/16. The few triples
   that are missing are the simplest triples there are: (r − 2) + (r + 2) = 2r.

Steps 2–4 use nothing but the two facts a viewer sees on the board: the odd exponents are
consecutive, and the even exponents are their doubles.

## 3. Comparison with Free Sixes (adjustment 6 §3)

**Concepts eliminated.** Fold family and slide family, their placement, the split a + c = m,
a + 2c + h = |S| and the bit h (Moves 9, 10, 14); the interval layout of track O (14 blocks) and
"every gap is even" (Moves 13, 14); stretched triples as fives and the supply of pairs of
difference 4 (Moves 11, 17); the re-cut; the window quad and its two forms; the hole pair and
its two cases (Move 16); the table of the loose exponent by n mod 8 (Move 15; replaced by the
parity law of the odd track); the 16-class count behind "the pairs come out even"
(`quads_final`, `qa_k6`; replaced by one cell count).

**Concepts introduced.** Antipodal pair and its sum C; the diagonal (differences = even
exponents); piece of sum C, loaded pair (flip-and-double); minimal triple with echo quad;
the open outermost pair (parity law).

**Exceptional cases.** Baseline 9: square pair, 1 + (N−2) = N−1, 1^(2^t), loose table,
hole pair, window quad, its two forms, re-cut, parity switch. Here 5: square pair (with its
echo, one form), 1 + (N−2) = N−1, 1^(2^t), open outermost pair, parity switch. Eliminated: loose
table, hole pair, window quad, two forms, re-cut. Introduced: the parity law of the diagonal (one bit).

**Independent choices.** Baseline 16. Here (the frame's choices are unchanged): columns
separately; all-or-nothing bases; cell 1 kept out; five and six as single tiles; *pair from the
outside in* (vs dominoes); *which small elements are loaded* (the top F + 2H) and which plain
pairs join the fives; *where the minimal triples sit* (below the loaded zone, step 6);
*e = p² − 4*; *four neighbouring free pairs are cut as two coins*; which triple switches;
the orders of the tiles on the columns. About 12; the choices of the baseline about families,
counts and service order (7 of them) are gone, 5 new ones appear, none of them a numerical
parameter.

**Hidden bookkeeping and obligations.** Unchanged: the base count (Move 4), the board count
with gadgets, the column counts F, H, m with O(log N) errors, usable heights ≥ 3, the purse
conditions and |D| bounds for the tile forms (7 forms: diagonal triple, minimal triple, quad of
pairs, echo quad, V-quad, five, six), certificates for small n. Changed: coverage is "V is five
blocks in a row (diagonal | free run | minimal triples | loaded | loose) and every pair of O′
is in exactly one of seven lists" — no parity lemma per block; the parity work is one identity
(free doubles ≡ 0 mod 4 from cells = exponents). New: the count a − (number of columns of
height 3) by n mod 8 (closed forms of two progressions, like Move 4).

**Capacity inequalities.** Baseline 9. Here 4: (i) F + 2H + 3k + 1 small elements with a free
double exist above the diagonal (≈ 11N/240 against N/16); (ii) F plain pairs exist above S;
(iii) at least 2 coins and the greedy condition (the diagonal triples have torques
v − x ∈ (N/8, N/2) and are the small change); (iv) for n ≡ 1 mod 4 the square lies among the
loaded elements (p² ≥ n − 4√n against a zone of length ≈ 2n/15) and 8p ≤ N.

**Finite certificates.** TESTED threshold of the rules: every n ≥ 622 (to 20000, and a sample to 10⁶).
Below: 187 failures (baseline: 104, last 437). Not better; the rules were not tuned for small n
(flips and minimal triples compete for the upper half of S). Certificates stay.

**Smallest faithful worked example.** n = 128 (N = 256; `scripts/antipode.py 128 --full`,
big-integer check OK). Loose: 1^254. Odd track 65, …, 255: 48 pairs of sum C = 320.

* diagonal (16 triples): 65 + 190 = 255, 67 + 186 = 253, …, 95 + 130 = 225;
* loaded pairs (the top 8 small numbers that still own their double): 125, 123, 121, 119 make two
  sixes, e.g. 246 + 197 + 125 = 123 + 195 + 250; 117, 115, 113, 111 make four fives with the plain
  pairs of 129, 131, 133, 135, e.g. 203 + 234 = 191 + 129 + 117;
* one minimal triple right below: 103 + 107 = 210, echo 217 + 214 = 213 + 218;
* leftovers: doubles 194, 198, 202, 206 (one V-quad); 14 free pairs: quads {97, 99}, {101, 105},
  {109, 127} with their antipodes, and 137…143 | 177…183, 145…151 | 169…175, 153…159 | 161…167
  as six coins.

17 triples, 4 fives, 2 sixes, 11 quads for 32 columns (heights 8, 7, 6 ×2, 5 ×4, 4 ×8, 3 ×16
after the cell 1 is taken out). All mechanisms are active except the open outermost pair and
the base-count gadgets. (Baseline: n = 39. Below 128 the rules have no room: the minimal triples
cost three doubles each and the logarithmic terms dominate.)

**Visual and pedagogical advantages.** One picture carries the construction: the odd track
folded in the middle (antipodes on top of each other), the even track laid along the fold at
the place of its value = difference. Triples are vertical coincidences; fives and sixes are
pairs that pick up their own double. Nothing is "placed": every tile is read off the folded
picture. Gauss's pairing is known to every viewer.

**Lean status.** Local identities LEAN (`lean/Antipode.lean`, 19 statements, axioms ⊆ {propext,
Quot.sound}); global inventory, counts and room: TESTED / CAND. The candidate produces exactly
the input of `solution_of_inventory` (T3, T5, T6, Q, pieces, bank), so the end-to-end proof
would have the shape of `Free6/` with a shorter Cover/Parity part; not started.

## 4. Tally against N's discovery path (preliminary, by the same tags)

| | Free Sixes | Antipode (draft path, 20 moves) |
|---|---|---|
| moves | 23 | 20 (1 puzzle, 2 primes, 3 bases, 4 count, 5 gadgets + loose law, 6 torque, 7 shapes, 8 antipodes, 9 diagonal, 10 doubles, 11 how many / release, 12 minimal triples, 13 the square's echo, 14 leftovers, 15 exactly once, 16 room, 17 stack, 18 balance, 19 small n, 20 theorem) |
| choices | 16 | ≈ 12 |
| constants | 5 | 3 (threshold, coin values, torque bounds) |
| exceptions | 9 | 5 |
| hidden work | 12 | ≈ 11 (one fewer class count, one new count a − c3; cover without parities) |

The numbers are a draft by the author of the candidate, not a cold review.

## 5. Where the complexity moved (explicit)

1. **From gap parities to one parity law.** The four parities of the gaps and their repairs
   (h, window quad, hole pair, re-cut) are gone because pairs need no neighbours. What remains
   is one global parity (number of pairs outside triples), settled at the end of the diagonal.
   It is one law (the diagonal has the parity of the pairs); it still costs one bit (the open
   outermost pair) and is counted as an exception below.
2. **From "two families sized to the demand" to "diagonal + minimal triples".** The diagonal is
   canonical (no parameter) but its size is what it is: a = c3 + (0, 0, −1, −1, 0, 1, −1, −1).
   The difference to the demand, and the columns of height 7, are served by a second device.
   This is the part that is *not* a consequence of the two principles; it costs three doubles
   per triple, and it is why small n fail.
3. **From the odd track to the even track.** All remaining "interval" reasoning is on V: five
   blocks in a row and one free run. Its evenness is a count, not a design.
4. **Unchanged:** count gadgets by n mod 4/8, the column counts with logarithmic errors, the
   balance step, certificates.

## 6. Precise open points

* O1 (smallest blocking statement for a proof): for every n ≥ n₀ the room inequalities R1, R3,
  R4 of `PROOF_SKETCH.md` §5 (linear counts with O(log N) errors, of the same kind as the
  baseline's `count_obl`). The class table itself (a, c3, the parity law, the number of minimal
  triples) is now PAPER: `PROOF_SKETCH.md` §2, closed forms TESTED for 16 ≤ n ≤ 2·10⁶.
* O2 (settled, see §10): with pieces of sizes 2 and 3 only, sizes 4, 5, 6 are all one gets (three
  pieces never cancel). But the double of a loaded pair can itself be flipped (paid by its two
  neighbours), which gives a piece of size 5 and a **seven as a single tile**. A column of height
  7 then needs no triple. What cannot be avoided: the diagonal holds at most a triples and the
  columns of height exactly 3 are c3 = a + (0, 0, 1, 1, 0, −1, 1, 1) (after the 1-triple), so in
  the classes 2, 3, 6, 7 mod 8 at least one sum-type triple is forced (PAPER: the largest
  difference of two odd exponents is D0).
* O3 (settled, PAPER): the release bit is the parity law of §1.D.

## 7. Evidence (records in `data/EVIDENCE.md`)

Implementation: `scripts/antipode.py` (rules of §1; no search, no fallback; `Fail` on any violated
obligation), verifier `build_n.verify` (Agent N's: permutation of 1..2n and prime-by-prime
equality of the two products). Parameters: none.

* every n in 3..20000: 19811 ok, 187 failures, last failure 621 (E1; identical in an earlier run
  with the old release rule, E2);
* 328 sparse values up to n = 1000007: 0 failures (E3);
* variant with sevens (`scripts/antipode7.py`): 3..20000: 19821 ok, 177 failures, last failure
  621 (E8); the same 328 sparse values: 0 failures (E9);
* big-integer products compared for n = 128, 191, 200 and (variant) 128, 200, 700..707 (E4);
* counts by n mod 8 against closed forms, 16 ≤ n ≤ 2·10⁶: 0 failures (E5);
* room inequalities R1, R4 as arithmetic statements, 64 ≤ n ≤ 2·10⁶: last failures 190 and 621 (E6).

## 8. Lean

`lean/Antipode.lean`, checked with
`cd …/worktrees/audit-slide && lake env lean …/a6/lean/Antipode.lean`: no error, no sorry, axioms
⊆ {propext, Quot.sound}.

* The pairing of a whole run (global statements): `antipodePairs_perm` (every element of the run
  exactly once), `antipodePairs_sum` (all sums equal), `antipodePairs_diff` (the differences are
  4P−2, …, 6, 2, each once), `diagonal_tile` (every pair with its difference is a zero-sum
  triple), `tiles_of_two_pairs` (any two pairs give a quad, a five and a six).
* Pieces and flips: `tile_of_pieces`, `pair_piece`, `loaded_piece`, `fat_piece`, `flip_double`,
  `flip_pay`, `pay_double`, `pay_neighbours`.
* Tile forms and torques: `diag_ssum`, `diag_D`, `diag_D'`, `quad_ssum`, `quad_D`, `five_ssum`,
  `six_ssum`, `seven_ssum`, `minimal_ssum`, `minimal_D`, `echo_ssum`, `widows_apart`;
  `antipode_diff`, `antipode_sum`, `ssum_append`, `ssum_neg`.

Not in Lean: the inventory as a whole (which pairs and doubles go where), the counts, room and
balance (`PROOF_SKETCH.md`).

## 9. What it could be combined with

* **Symmetry-first balancing (Agent B).** Written as "piece block above piece block", the tiles
  have torques that depend only on the type: diagonal triple in the order (x̄, v, x): exactly C;
  six: −3C (or −C, −5C); quad of neighbouring pairs: −2C ± 2; five: −2C + y. So the large
  torques are multiples of C and cancel by turning half of each type over; only a bounded
  number of singles and small change remain. With these orders the *greedy* hypothesis fails
  (no small change; TESTED), so this needs a pairing lemma instead of the greedy — exactly
  B's question.
* **Uniform exceptions (Agent C).** The loose rule is already a law here. The square needs only
  the atom {e, 2e} and one echo quad; any cheaper base-count repair plugs in unchanged.
* **Single-slide (Agent DS).** The missing triples are a tiny slide (k ≈ N/256); if DS has a
  cleaner slide block, it can replace the chain of minimal triples; conversely the diagonal can
  replace DS's fold if it has one.
* **Structural bounds (Agent D).** Four inequalities with margins ≈ N/60; the threshold is set
  by the competition for the upper half of S.

## 10. Variant ANTIPODE-7: one move, "flip and pay twice" (TESTED; local identities LEAN)

**The move.** In a tile, an element y may change sides if something worth 2y takes its old side
[LEAN `flip_pay`]. Two ways to pay:

* a small odd exponent y is paid by its double 2y [LEAN `pay_double`];
* a double v is paid by its two neighbours (v − 4) + (v + 4) [LEAN `pay_neighbours`].

Start from a quad of two pairs {x, x̄ ‖ y, ȳ} (size 4):

    flip x                      → five    {2x, x̄ ‖ x, y, ȳ}
    flip x and y                → six     {2x, x̄, y ‖ x, ȳ, 2y}
    flip x, then its double 2x  → seven   {2x−4, 2x+4, x̄ ‖ 2x, x, y, ȳ}     [LEAN `seven_ssum`]

So the head of a column of height ≡ 1, 2, 3 (mod 4), height ≥ 5, is a quad flipped once or twice;
only the columns of height exactly 3 need triples, and they get the diagonal. In the builder
`scripts/antipode7.py` the seven of x uses the neighbour pair y = x + 2 and the three consecutive
doubles 2(x − 2), 2x, 2(x + 2): no broken pair, no widow.

**What remains of the minimal triples.** Their number is now T − a₁ with T = c3 − [1-triple]:
0, 0, 2, 2, 1, 0, 1, 1 for n ≡ 0, …, 7 (mod 8) (PAPER, `PROOF_SKETCH.md` §2). For n ≡ 0, 1, 5
(mod 8) the construction is: antipodes, diagonal, flips, leftover quads — nothing else.
In the other classes one or two minimal triples with their echo quads repair the class count;
at least one sum-type triple is forced in the classes 2, 3, 6, 7 (O2).

**Evidence.** `antipode7.py`, exact, no search: every n with 622 ≤ n ≤ 20000 passes and 328 sparse
values up to 1000007 (`data/EVIDENCE.md` E7–E9). Same threshold as the main candidate: the room
inequality is the same (3 doubles per seven).

**Comparison with the main candidate (minimal-triple chain).**

| | ANTIPODE (chain of minimal triples) | ANTIPODE-7 (sevens) |
|---|---|---|
| tile sizes | 3, 4, 5, 6 (as in the verified frame) | 3, 4, 5, 6, 7 |
| missing triples | k ≈ N/240 + (0..2), chain with period 3, 2k broken pairs, k echo quads | 0, 1 or 2 by n mod 8 |
| one rule for all classes | yes ("columns need T, diagonal gives a₁, the rest are minimal triples") | sevens for heights 7, 11, …; minimal triples only as class repair |
| Lean frame | plugs into `solution_of_inventory` unchanged | needs the inventory theorem with a list of sevens (head rule 3 / 5 / 6 / 7); `ssum`, `wsum` and the greedy are size-agnostic |
| story | "a double can also be split into the neighbours of its half" | "a quad flipped once or twice" |
| tally (draft) | 20 moves, 5 exceptions | 20 moves (sevens replace the chain), 6 exceptions (class repair by minimal triples) |

Recommendation of the author: ANTIPODE-7 for the explainer (the main flow has one move and no
broken pairs; three of eight classes need nothing else), ANTIPODE for the shortest route to a
Lean check (unchanged frame). They share everything except who serves the columns of height
7, 11, ….

## 11. A lead outside the candidate: column 1 carries no odd prime

The cells of column 1 are powers of 2. The only condition on the exponents placed there is the
total 2-adic balance, not zero-sum. The frame uses this for the cell 1 only (loose exponent).
In principle column 1 could hold O(log N) arbitrary leftovers (e.g. the widows of the one or two
forced minimal triples, or one whole pair to fix the pair parity) at the price of a torque that
depends on the position and a special case in the frame theorem. Not pursued (it moves the
exception into the frame); recorded for the synthesis with Agent C.
