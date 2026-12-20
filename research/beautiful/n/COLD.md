# COLD.md — cold start from the bare puzzle (Agent N, 2026-12-20)

Written **before** reading any construction file of the program (CLOSURE.md, TILING3.md, UNIFY.md,
ROUND2.md, STORYBOARD.md were not opened). What I knew beforehand: the statement, and the
vocabulary leaked by my own task brief ("doubling columns", "equal-sum identities", "slides",
"dominoes", "the square", "adjustable quadruples"). Wherever one of those words steered me I say so.
Everything below is my own work; labels: TESTED = my script in `n/scripts/`, HAND = pencil argument
written here.

The puzzle: split 1..2n into n pairs (a, b), read each as a^b, put each power on the left or the
right, and make the two products equal.

---

## Q1. What does a solution even look like? (n = 3, 4, 5)

Exhaustive search (TESTED, `scripts/cold3_enumerate_small.py`): 

* n = 3: exactly one solution, `2^6 = 4^3 · 1^5`.
* n = 4: two, e.g. `2^3 · 4^6 = 8^5 · 1^7`.
* n = 5: two, e.g. `2^7 · 4^3 · 9^5 = 6^10 · 8^1`.
* n = 6: 77 solutions; n = 7: 214.

First observations, all visible in n = 3:

1. **1 is a wastebasket.** `1^b = 1`, so the base 1 swallows one awkward number for free.
2. **5 has to be an exponent.** If 5 were a base, the left side would be divisible by 5 and nothing
   on the right could match it.
3. **3 and 6 both have to be exponents.** If both were bases, `3^a` against `6^b` needs a = b; if one
   is a base, nothing cancels its 3.
4. What is left to be a base is 1, 2, 4 — **only powers of 2** — and the whole puzzle is the single
   equation 6 = 2·3 between exponents of 2.

So: *the puzzle is not about multiplication at all. Take logarithms prime by prime: for every prime
p, the exponents sitting on bases divisible by p must add up to the same total on both sides
(each exponent b on a base a counted v_p(a) times).* It is an **additive** balancing puzzle with one
scale per prime.

## Q2. First attempt: "use only powers of 2 as bases". Why it fails.

n = 3 and n = 4 do exactly that. It dies immediately: there are only log₂(2n)+1 powers of 2 and we
need n bases. For n ≥ 5 most bases must have odd prime factors, and every odd prime that appears in
a base needs its own balanced scale.

## Q3. Who is forced to be an exponent?

A prime p > n has no other multiple ≤ 2n: forced exponent. A prime 2n/3 < p ≤ n has exactly the two
multiples p, 2p; as bases they would need *equal* exponents on opposite sides: both are forced
exponents. (n = 7: forced are 5, 7, 10, 11, 13, 14 — six of the seven exponents. TESTED.)

A prime n/2 < p ≤ 2n/3 has three multiples p, 2p, 3p and is the first that *can* be a base:
`p^a · (2p)^b = (3p)^c` works for the prime p as soon as **a + b = c**.

That equation is the first real idea: **a prime p is balanced as soon as the exponents on its
multiples form a signed zero-sum set** (if each multiple contains p once).

## Q4. There are far too many primes to balance one at a time. What is the cheapest way to balance all odd primes at once?

Attempt: balance p = 3, then p = 5, … separately. Fails as bookkeeping: a base like 15 sits on two
scales at once, and every scale has different members.

Observation that resolves it: group the bases by their **odd part**. The numbers m, 2m, 4m, 8m, …
(m odd) — the *column* of m — all contain exactly the same odd primes with the same multiplicities.
If the signed exponents on the bases of one column add up to zero, the column contributes
`m^0 = 1` times a power of 2. **One zero-sum condition per column kills every odd prime
simultaneously.** What survives is a single scale: the prime 2.

(Steered by the brief's phrase "doubling columns"; but it is also exactly what the forced triples
p, 2p vs. 3p do *not* suggest — 3p lies in another column — so the audience needs a nudge here:
"which bases have literally the same odd primes?")

Is the column rule necessary? No (TESTED): of the 77 solutions for n = 6 only 6 obey it, and for
n = 5 and n = 7 none does. It is a *choice* that buys uniformity. This is the first place where the
proof stops being forced.

## Q5. Then who is a base and who is an exponent? — a counting surprise

A column of height 1 cannot hold a base (one signed number is not zero). A column of height 2
cannot either (two distinct numbers do not cancel). So under the column rule every number whose
odd part exceeds n/2 is an exponent. Count them: the odd numbers in (n/2, 2n] (about 3n/4) and the
doubles 2m of the odd m in (n/2, n] (about n/4).

**3n/4 + n/4 = n.** The forced exponents are already *all* the exponents. There is no choice
left: bases = numbers with odd part ≤ n/2, exponents = numbers with odd part > n/2.

Exact count (TESTED n ≤ 40 by `cold1_forced_count.py`, and easy by hand): forced − n =
0, 0, +1, −1 for n ≡ 3, 0, 1, 2 (mod 4).

* n ≡ 1 (mod 4): one forced exponent too many. Pure columns are impossible (CP-SAT says
  INFEASIBLE for n = 5; the two real solutions for n = 5 both use **9 as a base**, cancelling
  `9^5` against `6^10` — a square m² with exponent b behaves like m with exponent 2b). So the
  square is the only cross-column trick the count *forces* on us.
* n ≡ 2 (mod 4): one base too many; some member of a tall column (e.g. a power of 2) must serve
  as an exponent. (n = 6: `1^11 · 4^10 · 3^7 · 12^2 = 8^5 · 6^9`, the exponent 2 comes from the
  column of 1.)

**Stuck point 1.** The count is exact up to ±1 and the ±1 depends on n mod 4. I could see no way to
make that disappear; a video has to either show the four cases or find one uniform patch.

## Q6. The column of 1 is special

Its bases are pure powers of 2 and the base 1. It needs no zero-sum at all (there is no odd prime
to kill). So the column of 1 is a **free reservoir**: about log₂ n exponents that can be anything.
That is where rounding errors of every later step can be dumped.

## Q7. What shapes of zero-sum sets do we need? ("tiles")

Column of height 3 (m, 2m, 4m): three exponents with a + b = c. Height 4: a + b = c + d (or
a + b + c = d). Taller columns can be cut into pieces, each zero-sum on its own rows. Since every
h ≥ 6 is 3x + 4y, triples and quads suffice — except **height 5**, which needs a genuinely
5-element set a + b + c = d + e (using fewer than 5 bases would break the count of Q5).

Natural way to see the 5-tile: glue a triple a + b = (c') to a quad (c') + c = d + e along a
*phantom* number c' that is never used.

So: heights ≡ 0, 3, 2, 1 (mod 4) take (quads), (1 triple + quads), (2 triples + quads),
(one 5-tile + quads). Census for large n (TESTED, `cold6_tile_census.py`): triples ≈ n/6,
5-tiles ≈ n/30, quads ≈ n/12 (3/6 + 5/30 + 4/12 = 1).

## Q8. Where do the tiles come from? The supply problem

The exponents are a very explicit set: **all odd numbers in (n/2, 2n]**, plus **the numbers ≡ 2
(mod 4) in (n, 2n]**. We must cut it into the tiles of Q7.

* **Quads are easy and movable.** a + b = c + d survives adding a constant to all four; four
  consecutive terms of any arithmetic progression x, x+d, x+2d, x+3d form one (outer = inner). More
  generally two "dominoes" {x, x+d}, {y, y+d} with the same step form one. So any stretch of
  consecutive odd numbers of length divisible by 4 is tiled by quads with no thought.
* **Triples are rigid.** a + b = c does not survive translation. Parity: a triple contains exactly
  one even number (odd + odd = even, or odd + even = odd; three evens > n cannot satisfy a + b = c).
  So triples are what eats the even exponents.
* **Triples come in runs.** If (a, b, c) is a triple then so is (a+2, b+2, c+4): two runs of
  consecutive odd numbers and one run of consecutive numbers ≡ 2 (mod 4), slid along together.

First layout attempt: A = the lowest T odd numbers, B = the next T, C = their sums. For n = 32 this
works out of the box (see Q10). For general n it is **exactly critical**: C must stay ≤ 2n, which
gives T ≤ n/6, and the demand is T ≈ n/6 (n = 10000: need 1667, have 1666). So the simplest layout
fails by a rounding error, and a second family (odd + even = odd, with A ⊂ (n/2, n), C ⊂ (n, 3n/2),
B ⊂ (3n/2, 2n)) or some other rearrangement is needed.

Also a parity condition appears at once: with B directly after A the sums are 2a₀ + 2T + 4i, and
these are ≡ 2 (mod 4) only if T is even. If T is odd, B has to start one step later, leaving a
one-element gap. That is a "slide" and I can see how the leftover stretches then have lengths whose
parity depends on n and on T.

**Stuck point 2 (the main one).** I can see that there is plenty of room (the even numbers allow up
to n/4 triples, we need n/6), and that after the triples and 5-tiles are cut out the remainder
consists of a few stretches of consecutive odd / consecutive 2-mod-4 numbers which want to be
chopped into quads. I could not, cold, produce a layout that works for every n: every boundary
between stretches has a parity, leftover stretches of odd length cannot be tiled by dominoes, and
the 5-tiles need *small* elements on their three-element side (a + b + c > 3n/2 must equal d + e
< 4n — fine — but three leftovers from the top of the range sum to more than any two). This is a
jigsaw puzzle with slack, not a forced structure. The video needs one idea here that makes
"every leftover stretch has even length" *obviously* arrangeable, rather than a table.

## Q9. The last scale: the prime 2

Write each base as 2^j·m: j is its row in its column. The power of 2 on a side is Σ j·b. So with
signs s = ±1 for the two sides we need

    Σ_columns Σ_cells s · j · b = 0        while each column already has    Σ_cells s · b = 0.

This is **torque balance**: each column is a lever, row j is the distance from the pivot, the
signed exponent is the force. A zero-sum tile is a *couple* (zero net force), so its torque does
not depend on where the pivot is — a tile contributes the same amount at whatever height it sits
in its column. (HAND; this is my own picture, I do not know yet whether the program uses it.)

Menus (HAND, tile on consecutive rows):

* triple a + b = c with c in the **middle** row: `(2m)^c = m^a (4m)^b · 2^{a−b}`, torque ±(b − a).
  For a run-family of triples b − a is the **same** for every member, so they cancel in pairs by
  choosing opposite orientations. (Other placements give ±(a + 2b) etc. — large.)
* AP quad x, x+d, x+2d, x+3d: the placement "inner terms on rows 0 and 3, outer terms on rows 1
  and 2" has torque exactly **0**: `m^{x+d} (8m)^{x+2d} = (2m)^{x} (4m)^{x+3d}`. Other placements
  with the x-terms cancelling give ±3d, ±4d, ±5d. So an AP quad is neutral by default and is a
  **coin** of denominations 3d, 4d, 5d when needed.
* column of 1: completely free, Σ ± j·b with any exponents.

Plan: place everything neutrally where possible; pair up the triples; choose signs greedily for the
few big leftovers so that the running total stays bounded by one big term; pay off the remainder
with coins (quads of steps d = 2, and wider ones for big denominations) and the free column.

**Stuck point 3.** I believe this works (a change-making argument with coins 6, 8, 10 covers every
even amount ≥ 6, the column of 1 fixes parity), but making "the debt is at most … and the bank
holds at least …" rigorous needs explicit constants, and I did not do it. It is routine but it is
the one place where the proof is an *estimate*, not an identity.

## Q10. Does it actually work? n = 32 by hand (TESTED exactly, `scripts/cold5_n32_by_hand.py`)

Bases = odd part ≤ 16: columns 9, 11, 13, 15 (height 3), 5, 7 (height 4), 3 (height 5), 1 (height 7).
Exponents = odd 17..63 and 34, 38, …, 62. Demand: 4 triples, 2 quads, one 5-tile, 7 free.

* Triples: A = 17, 19, 21, 23; B = 25, 27, 29, 31; C = 42, 46, 50, 54 (b − a = 8 for all):
  `18^42 = 9^25·36^17`, `22^46 = 11^27·44^19` (+8 each), `26^50 = 13^21·52^29`,
  `30^54 = 15^23·60^31` (−8 each). Net torque 0.
* Quads: 37, 39, 41, 43 and 55, 57, 59, 61, neutral: `5^39·40^41 = 10^37·20^43`,
  `7^57·56^59 = 14^55·28^61`.
* 5-tile: 33 + 34 + 35 = 49 + 53 on the column of 3; free: 38, 45, 47, 51, 58, 62, 63 on the
  column of 1. A 2-minute search over their placements closes the torque:

      1^38 · 3^33 · 4^45 · 5^39 · 6^34 · 7^57 · 12^35 · 18^42 · 22^46 · 26^50 · 30^54 · 32^47 · 40^41 · 56^59 · 64^63
    = 2^58 · 8^62 · 9^25 · 10^37 · 11^27 · 13^21 · 14^55 · 15^23 · 16^51 · 20^43 · 24^49 · 28^61 · 36^17 · 44^19 · 48^53 · 52^29 · 60^31

  (all of 1..64 used once; equality checked with exact integers.)

So the frame is good enough to solve n = 32 with pencil and one tiny search, on the first try.

---

## What I had after the cold start, and where I was stuck

Got on my own (each a natural question → answer):
1. logarithms: one additive scale per prime;
2. big primes and their doubles are forced exponents;
3. columns of odd parts: one zero-sum per column kills all odd primes;
4. the count 3n/4 + n/4 = n: the roles are forced, up to ±1 by n mod 4;
5. the column of 1 is free;
6. tile shapes 3 / 4 / 5 from heights mod 4, 5 = 3 glued to 4;
7. quads are translation-invariant, live in arithmetic progressions; triples come in triple-runs;
8. the prime 2 is a torque; AP quads are neutral and adjustable; greedy + coins.

Stuck:
* **S1** the ±1 in the count (square for n ≡ 1 mod 4, a spare for n ≡ 2);
* **S2** a uniform layout of the triple-runs such that every leftover stretch can be dominoed —
  the simplest layout is exactly critical (n/6 vs n/6), and parities of stretch lengths depend on n;
* **S3** the constants in the torque/change-making estimate;
* (minor) **S4** 5-tiles need their small side reserved near the bottom of the range.

Prediction for the video: S2 is where an idea is needed; S1 and S4 are where exceptions will live;
S3 is where the viewer must be asked to trust an inequality.
