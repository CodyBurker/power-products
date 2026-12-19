# STORYBOARD v1: "Tiles, a clock, a ladder, and why a tiling exists" (Agent H, 2026-12-20)

Principle (MISSION_ADJUSTMENT_1 §5): the audience discovers the construction alongside the
presenter, and every scene ends on an obstacle that the next scene's invention removes.
- Statuses: LEAN, PAPER, TESTED, CONJECTURE, OPEN.
- Every number on screen was checked exactly. Scripts: `checks/foundations.py`,
  `checks/r2/frame_example32.py` / `frame_example64.py`, `checks/running_example.py`,
  `checks/grid_split.py`.
- Running figure: the N = 64 (n = 32) solution of REVIEW_ROUND2 §3.4.
- Small figure: n = 3.

---

### Scene 1: The puzzle (60 s)
- **Visual.** Tiles 1–6 snap into pairs and drop onto a balance: 4³ = 2⁶ · 1⁵ = 64. Then n = 4:
  8⁵ · 1⁷ = 2³ · 4⁶.
- **Question.** For every n ≥ 3? (Friedman 2000; true: LEAN.)
- **Obstacle.** For n = 32 the products have hundreds of digits and a dozen different primes.
  How could anything ever balance?

### Scene 2: Primes are the enemy, and lonely numbers must be exponents (60 s)
- **Visual.** 1…64; the primes 37, 41, 43, … 61 glow; 37's only multiple on the board is itself.
- **Aha.** A prime p > n cannot be a base: nothing else on the board contains p (PAPER, one
  line). Lonely numbers have to be exponents.
- **Obstacle.** Which numbers are "lonely enough"? We need a way to see families of numbers.

### Scene 3: The staircase (90 s)
- **Visual.** Every number is odd × power of two. Columns k, 2k, 4k, … for odd k: a staircase
  (N = 64 drawn). Column 1 (powers of two) is the tallest.
- **Aha.** A column with only one or two cells can never cancel against itself, and those are
  exactly the columns with k > N/4. Counting shows they hold **exactly half the board**
  (± 1; PAPER R1). So the choice is forced: tall columns (height ≥ 3) are bases, short columns
  are exponents (T1: forced in this scheme). No slack at all.
- **Obstacle.** Each tall column must somehow balance.

### Scene 4: Odd primes vanish column by column (75 s)
- **Visual.** Column 9 = (9, 18, 36) receives the exponents (35, −54, 19): 35 + 19 = 54, so
  9³⁵·36¹⁹ against 18⁵⁴ has the same number of 3's on both pans (whatever primes 9 contains).
- **Aha.** If every column k ≥ 3 carries a **zero-sum** group of signed exponents, every odd
  prime balances at once (LEAN). Call such a group a **tile**.
- **Obstacle.** The prime 2 is still unbalanced: 18 = 2·9 and 36 = 4·9 carry powers of 2.

### Scene 5: The prime 2 is a seesaw; tiles are couples (90 s)
- **Visual.** Turn each column on its side as a lever: cell k·2^i sits at distance i. The power
  of 2 on a pan is Σ height × exponent, so balance means **total torque 0**. n = 3: 2·3 = 1·6;
  the number 1 sits on the pivot (1⁵ = 1).
- **Aha (PAPER).** A tile has zero net force, so its torque D is the same wherever it is placed:
  like a couple in physics. Mirroring a tile (reversing it) flips D.
- **The big simplification (frame lemma, PAPER).** A solution is just:
  - **(T) cut** the exponents (all but one, z, which sits on the pivot cell 1) into tiles of
    3, 4, 5;
  - **(C) fit** the tiles into the columns, any tile anywhere;
  - **(L) balance** Σ D = 0.

  These are three independent puzzles.
- **Obstacle.** Each of the three puzzles must be solved for every n.

### Scene 6: (C) Fitting: the 4-hour clock (120 s)
- **Visual.** A 4-hour clock on each column. A 4-tile doesn't move the hand. A 3-tile turns it
  back one hour, a 5-tile forward one. A column of height L needs (fives − threes) ≡ L (mod 4).
  Heights 3, 4, 5, 6, 7 are rigid ({3}, {4}, {5}, {3,3}, {3,4}); taller columns have choices:
  5 ↔ 333, 55 ↔ 33, 555 ↔ 3.
- **Aha (PAPER, Agent B; TESTED on every binary N ≤ 8000 and 725 other height families).** The
  (threes, fives) plane: the feasible inventories are everything above a convex **staircase**
  with slopes −3, −1, −1/3 ("buy fives with threes, cheapest exchange first").
- **For the frame.** About 8.2 % of N triples and 1.8 % of N fives suffice
  (p ≥ 0.0823N, q ≥ N/64, p + q ≥ N/10, …).
- **Obstacle.** Fitting is easy *if* we have the tiles. But do the tiles balance?

### Scene 7: (L) Balancing: why triples can't, and the adjustable quad (150 s)
- **Visual.** A triple s + v = b can be ordered three ways (and mirrored). Its D is v − s,
  2s + v or s + 2v, never 0 (|D| ≥ 4: Agent F, T4). Hopeless to balance tile by tile (C4: not
  every tile can cancel itself).
- **Discovery.** Take four numbers in arithmetic progression, x, x+d, x+2d, x+3d: outer against
  inner (x + (x+3d) = (x+d) + (x+2d)). Reorder them on the lever: D ∈ {0, ±3d, ±4d, ±5d} *for
  every x*. The same + − − + pattern that makes the quad zero-sum kills the dependence on x.
- **Aha (PAPER, Agents G, C; LEAN `Bank.lean` for d = 2).** Two quads of step d reach every
  multiple of d up to 10d. Steps 2, 4, 8, … form a **binary ruler** (the classical weights
  1, 2, 4, …).
- **Balance scale (PAPER).** Sort the other tiles by weight and put each on the lighter pan; the
  scale ends within one weight (< 3N/4, C). The ruler finishes exactly. Mirroring never changes
  the parity of Σ D, but a triple has orders of both parities, so one triple fixes the parity.
- **Running figure N = 64.** The greedy running sums are 72, 51, 35, 19, 10, 6, 4. The ruler
  sets the step-4 quad to −12 and the step-2 quad to +8, for a total of 0. Show the final
  equation; both sides are equal (exact).
- **Obstacle.** All of this assumed we can **cut** the exponents into tiles: enough triples and
  fives, a ruler, for every n. Why should such a cutting exist?

### Scene 8: (T) Why a tiling exists, part 1: the board doubles (150 s)
- **Visual.** Cell division. Every number 2^i·m splits into 2^i(2m−1) and 2^i(2m+1): the
  height stays, the odd part doubles ±1. Column 5 becomes the twin columns 9 and 11; exponent 9
  becomes 17, 19; exponent 14 becomes 26, 30.
- **Aha 1 (U1, PAPER).** The board 1…2N *is* the board 1…N drawn twice, interleaved, except for
  one cell gained and one lost per block of 1s in N's binary expansion. For N = 64 = 1000000₂ the
  only defects are that 128 is new and 192 falls off.
- **Aha 2 (S2, LEAN).** Every tile splits into two tiles: 9 + 14 = 23 gives 17 + 30 = 47 and
  19 + 26 = 45.
- **Aha 3 (PAPER).** Every ruler quad splits into two quads of twice the step, so the ruler
  climbs by itself.
- **Aha 4 (PAPER).** Torques multiply by 4, so a balanced picture stays balanced.
- **Aha 5 (Agent B, PAPER).** The clock is happy too. The inventory doubles exactly; the demand
  doubles up to small corrections at the binary digits, and these cancel over 4 generations. A
  small reserve of flexible columns lasts forever (the errors are summable). Agent A's copy swap
  shows one tear mended: two copies of a column trade a 4 for a 3.
- **Obstacle.** Near the *ends* of the number ranges a few exponents (≤ 1 per chain end per
  step) have no parent or lose their partner, and n → 2n + 1 adds two new numbers, 2N+1 and
  2N+2.

### Scene 9: (T) Why a tiling exists, part 2: mending the ends (90 s) **[OPEN]**
- **Visual.** The few loose numbers at the ends of the chains. Children of one exponent form a
  "domino" (x, x + 2d); neighbours on a chain form dominoes; two dominoes of equal difference
  always form a quad.
- **Status.** Agent D has a fixed table of end patterns (TESTED on all 256 class cases). It is
  not yet one identity applied uniformly, and not yet PAPER.
- **Obstacle shown honestly.** n ≡ 1 (mod 4) is one base short (forced, R3/T2). Solution: a
  square p² becomes a base holding e, and column p carries a fixed "ghost" tile a + 2e = b + c
  at its bottom.

### Scene 10: Reading the binary digits (60 s) **[partly OPEN]**
- **Visual.** n = 1011₂: 1 → 10 → 101 → 1011. Each digit doubles the board; a digit 1 first adds
  one number (2N+2 = the doubling of 1…N+1).
- **Claim, if O2 closes.** A handful of starting boards plus one doubling per digit build every
  solution.
- **Final shot.** Back to the staircase at N = 64: "the answer was hiding in plain sight: the
  board 1…2n is two copies of 1…n".

---

## Where a viewer is lost, or the argument is still open (honest list)

| place | kind | status |
|---|---|---|
| Scene 3: "exactly half" | proof by counting odd numbers in (N/4, N] and doubles; fine | PAPER |
| Scene 6: the staircase *sufficiency* | needs a minute of the (threes, fives) plane; viewers will accept it, then forget it | PAPER |
| Scene 6 → 8: discarded tiles | in a recursion the unused odd tiles must become 4-tiles; generic re-cutting fails (666/1398 at N = 32); needs exact-packing-with-surplus or sibling families | **GAP** (REVIEW_ROUND2 1.3) |
| Scene 7: the parity triple | the even order of a triple is the large one (> N); the ruler must reach ~3N/2, or the parity tile goes first | PAPER (C's version) |
| Scene 7: ladder fits inside E disjoint from the tiling | needs a power of 2 in [3N/40, N/4] and ≈ 4 log N odd exponents reserved | PAPER (C) |
| Scene 8: "one tear per block of 1s" | exact (U1), visual | PAPER |
| Scene 8: reserve theorem | constants 4ℓ + 4K + 7; fine for the narrator, not for the screen | PAPER |
| Scene 9: chain ends | a 16-row table indexed by N′ mod 256 is *memorization*; the explainer needs one domino identity | **OPEN** |
| Scene 9: the +2 step | two new numbers and a class change; tested inside D's table only | **OPEN** |
| Scene 9: classes n ≡ 1, 2 | n ≡ 2 is one tile {1, v \| v+1}; n ≡ 1 is a non-translation-invariant ghost tile at a fixed place | PAPER-ish / statement to be fixed (REVIEW_ROUND2 3.3) |
| Scene 10: base window | n₀ ≥ 172 needs certificates; Tier A wants a few explicit small boards | **OPEN** |
| Alternative to 8–10 | explicit tiling (O1, G): runs AP + AP = AP, dominoes, 8-window, one counting lemma; threshold 2n ≥ 6352 + certificates | PAPER + TESTED (not yet reviewed by H) |

## Production notes
- **Recurring visual grammar:** staircase (board), coloured bricks (tiles: 3 green, 4 grey,
  5 orange), lever (torque), clock dial on each column, ruler of AP quads, cell division.
- **The two recurring identities**, to stress as "the same trick again":
  - the domino identity A + (B+d) = (A+d) + B: quads, ruler, mending ends;
  - AP + AP = AP: triple runs, ruler replication.
- **Timing.** About 16 minutes with scenes 9–10 as they are now.
