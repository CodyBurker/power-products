# EXAMPLE.md — worked examples (Agent N)

> **SUPERSEDED (2026-12-20) for n = 39 by the kernel-checked examples** of agent EX
> (`exp/example-lean` @ 8814d8d, `Example/Slide39.lean`, `Example/Free6_39.lean`, trace in
> `research/beautiful/example/TRACE.md`), which the two path files `PATH_THREE_SLIDE.md` and
> `PATH_FREE_SIXES.md` use. This file follows CL's text, not the Lean definitions, and differs
> from them: in the Lean three-slide version the change of order of a triple **is** active at
> n = 39; tiles land on other columns (Lean's `assign`); the first n per class mod 8 at which the
> Lean pipeline works are 56, 81, 130, 83, 68, 93, 70, 39 (not the list given below). Kept as the
> round-1 record.

**PRELIMINARY — a discovery aid, to be re-derived from the verified Lean proof.**
Everything here is TESTED: produced by `scripts/build.py` (my own re-implementation of the
selected construction from the text of `cl/CLOSURE.md` §4.1 and `g/TILING3.md` §6–7; it never
searches) and checked by its `verify` against the **original statement**: the numbers 1..2n are
each used exactly once, and the two products are equal as exact big integers.
Regenerate: `python scripts/example.py 39` (also 83, 89; outputs in `data/example_n*.txt`).

Which example is which:

| example | what it is | status |
|---|---|---|
| **A. n = 39** | **the actual general mechanism, verbatim**, at the smallest n at which its rules happen to fit (all 39 powers shown) | TESTED; n = 39 is *below* the range where the general proof applies |
| **B. n = 83** | the actual general mechanism with every generic ingredient switched on (all three slides in their non-default positions, window quad, re-cut, parity switch) | TESTED |
| **C. n = 89** | the same, in the class n ≡ 1 (mod 4): square, missing tooth, hole pair | TESTED |
| D. n = 32 | a *reduced hand example*: same frame (columns, tiles, torque) but the tiles were chosen by hand, **not** by the general layout | TESTED; see `COLD.md` Q10 |

How the examples relate to the theorem. The rules are the same for every n; what the general
proof must add is that the blocks of the layout never collide, which needs room (margins ≈ N/40
against fluctuations ≈ log N; paper threshold N ≥ 2000 in CL, n₀ = 4096 planned in Lean). My sweep:
**every n in [438, 8000] passes** (`build.py 438 4000` and `build.py 4001 8000`: 7563 ok, 0
failures; `data/sweep_4001_8000.txt`); below 438 the rules
fail for 92 values of n ≥ 20 (and for every n < 39), e.g. because the square falls into a used
block. So A–C are honest instances of the general mechanism, not of the general proof.

Notation: N = 2n. A base 2^j·m (m odd) is the cell at *level* j of *column* m.
O = odd numbers in (N/4, N], V = numbers ≡ 2 (mod 4) in (N/2, N]: the exponents.
Sign + = left side of the equation, − = right side. D = Σ level·(signed exponent) of a tile
(its *torque*; levels counted from the tile's lowest cell).

---

## A. n = 39: the whole construction on one page

**Board.** Bases: odd part ≤ 19. Columns: 1 (cells 2, 4, …, 64: height 6; the cell 1 is kept
aside), 3 (3, 6, 12, 24, 48: height 5), 5, 7, 9 (height 4), 11, 13, 15, 17, 19 (height 3).
Exponents: O = 21, 23, …, 77 (29 numbers), V = 42, 46, …, 78 (10 numbers). 38 cells + the cell 1,
39 exponents: one exponent will be left over and sit on the cell 1.

**Demand** (head tile by height mod 4): five columns of height 3 → 5 triples; height 5 → one
five; height 6 → one six; heights 4 → quads. Odd heights: m = 6, so 6 "rigid" tiles
(5 triples + the five), each needing one element of V.

**The two tracks after cutting** (T triple, 5 five, 6 six, c coin = quad of four consecutive odd
numbers, q other quad, z the leftover):

    O: 21 23 25 27 29 31 33 35 37 39 41 43 45 47 49 51 53 55 57 59 61 63 65 67 69 71 73 75 77
        5  T  T  T  T  T  c  c  c  c  T  T  T  T  6  6  6  6  c  c  c  c  T  q  q  5  q  q  z
    V: 42 46 50 54 58 62 66 70 74 78
        T  5  6  6  5  5  T  T  T  T

**Supply.**

* *Fold* (a = 2): s = 21, 23; v = 2·23, 2·21 = 46, 42 (each s with the double of its mirror
  image); b = s + v = 67, 65. So 23 + 42 = 65 is a triple; 21 + 46 = 67 is turned into a five.
* *Slide* (c = 4): centres r = 33, 35, 37, 39, radius 8: (r − 8) + (r + 8) = 2r, i.e.
  25 + 41 = 66, 27 + 43 = 70, 29 + 45 = 74, 31 + 47 = 78. The centres themselves stay free.
* *Six*: the window 49..56 minus the multiples of 4: 50 + 51 + 55 = 49 + 53 + 54
  (one long domino {50, 54} against two short ones {49, 51}, {53, 55}: 4 = 2 + 2).
* *Leftover*: z = 77, the top of the track O (n ≡ 7 mod 8: the number of odd exponents is odd).
* *Free runs*: 33–39, 57–63, 67–69, 73–75 in O and 58–62 in V. **All of even length**, so they
  are cut into dominoes: {33,35}, {37,39}, {57,59}, {61,63}, {67,69}, {73,75} and {58,62}.
* *Five*: the triple 21 + 46 = 67 has its end 67 pushed up by 4 and pays with the long domino
  {58, 62}: 21 + 46 + 62 = 71 + 58.
* *Quads*: two dominoes of equal length: {33,35 ‖ 37,39}, {57,59 ‖ 61,63}, {67,69 ‖ 73,75}.

**Stack and balance** (every tile on its column; D as placed):

| column | height | tile | cells^exponents (sign) | D |
|---|---|---|---|---|
| 1 | 6 | six | −2^51 +4^49 +8^53 −16^55 −32^50 +64^54 | +60 |
| 3 | 5 | five | +3^62 −6^58 +12^21 −24^71 +48^46 | −45 |
| 5 | 4 | coin | +5^33 −10^37 −20^35 +40^39 | +10 |
| 7 | 4 | coin | −7^57 +14^59 +28^61 −56^63 | −8 |
| 9 | 4 | quad | +9^69 −18^67 −36^75 +72^73 | +2 |
| 11 | 3 | slide triple | +11^31 −22^78 +44^47 | +16 |
| 13 | 3 | slide triple | −13^29 +26^74 −52^45 | −16 |
| 15 | 3 | slide triple | +15^27 −30^70 +60^43 | +16 |
| 17 | 3 | slide triple | −17^25 +34^66 −68^41 | −16 |
| 19 | 3 | fold triple | −19^23 +38^65 −76^42 | −19 |
| — | — | leftover | +1^77 | 0 |

Check a row by hand: column 15 carries 27 + 43 = 70, so 15^27·60^43 against 30^70 has the same
power of 15 (27 + 43 = 70) and leaves 2^(2·43 − 70) = 2^16. The four slide triples all leave
2^(±16) — the same torque, because the radius is the same — and cancel in pairs. The greedy
order (largest first, always against the running sum) gives 60, 15, −4, 12, −4, 12, −4, −2; the
two coins pay the remaining +2 as 10 − 8. Total torque 0.

**The solution** (1..78 each used once; both sides are the same 1274-digit number):

    1^77 · 3^62 · 4^49 · 5^33 · 8^53 · 9^69 · 11^31 · 12^21 · 14^59 · 15^27 · 26^74 · 28^61 · 34^66
         · 38^65 · 40^39 · 44^47 · 48^46 · 60^43 · 64^54 · 72^73
    = 2^51 · 6^58 · 7^57 · 10^37 · 13^29 · 16^55 · 17^25 · 18^67 · 19^23 · 20^35 · 22^78 · 24^71
         · 30^70 · 32^50 · 36^75 · 52^45 · 56^63 · 68^41 · 76^42

What n = 39 does **not** show (they do not occur here): a slide in its non-default position, the
window quad, a re-cut, the parity switch, and the classes with a square or with 1 as an exponent.

---

## B. n = 83: every generic ingredient

N = 166, n ≡ 3 (mod 8). |S| = 21, odd heights m = 14, F = 2 fives, H = 2 sixes; fold a = 8
(2 of them fives), slide c = 6.

    O (43 … 165):  55TTTTTTTTTTTTccccccccTTTTTTcccc555566666666qqqqqqTTTTTTqq55qq
    V (86 … 166):  TTTTTT556666qqzTTTTTT

* **Slide (h) is on**: |S| − m = 7 is odd, so one triple is moved from the slide to the fold
  (c = 6 instead of 7); the slide's upper block starts one step later (85 is free, the block is
  87 … 97) and the free run 71 … 85 between the slide's two blocks has even length 8.
* **Slide (t) is on**: the six block starts at x₀ − 3 = 115 instead of x₀ − 1 (so that the run
  131 … 141 below the fold's b-block is even); its windows use the other form of the identity,
  y + (y+4) + (y+7) = (y+2) + (y+3) + (y+6).
* **Leftover**: n ≡ 3 (mod 8), the leftover is even: z = 142, the top of the free V-run
  134, 138, 142; the cell 1 carries 1^142.
* **Window quad**: the number of O-dominoes is odd (13), so the bottom V-domino {134, 138} and
  the O-pair around its midpoint, {135, 137}, form the quad 134 + 138 = 135 + 137 (column 19,
  D = −1). Then {131, 133} and {139, 141} are dominoes.
* **Re-cut**: the two fives need two pairs of difference 4; no V-domino is left, so the top
  O-block 107, 109, 111, 113 is re-cut into {107, 111}, {109, 113}:
  45 + 110 + 113 = 159 + 109 and 43 + 114 + 111 = 161 + 107.
* **Parity switch**: the sum of the torques is odd, so one fold triple (column 31: 57 + 86 = 143)
  is put in the other order, −31^143 +62^86 +124^57 with D = 2·57 + 86 = 200 instead of 86 − 57.
* **Balance**: the six slide triples all have torque ±28 (radius 14) and cancel in pairs
  (−28 on column 1, then +28, −28, +28, −28, +28); residual after the greedy 6; coins 10, −10, −6.

Complete listing with all 83 powers: `data/example_n83.txt` (each side has 7181 digits).

## C. n = 89: the square class

N = 178, n ≡ 1 (mod 8): one base is missing. p = 9 is the largest odd number with p² ≤ n;
81 becomes a base with exponent e = 59 (the first small odd number after the fold's seven s),
and the cell 9 carries 2e = 118 on the other side: **81^59 = 9^118**. Column 9 keeps the cells
18, 36, 72, 144 (height 4).

    O (45 … 177):  55TTTTTSTTTTTTTqq5B5qqqqTTTTTTTqqcccc66666666qqqqqqTTTTTqq55qqccccz
    V (90 … 178):  TTTTT55S6666qq55TTTTTTT          (S = e and 2e, B = the base 81)

* (h) makes the free run 75 … 91 **odd** (9 elements) because it has to lose the tooth 81.
* The tooth 81 is at an odd place, so both sides (75–79 and 83–91) are odd; its two neighbours
  **{79, 83} are 4 apart** — a ready-made long domino, which goes to a five
  (45 + 114 + 83 = 163 + 79). What remains, 75–77 and 85–91, is even.
* Leftover z = 177 = N − 1 (n ≡ 1 mod 8), window quad {138, 142 ‖ 139, 141}, parity switch on.

Complete listing: `data/example_n89.txt`.

---

## D. n = 32 by hand (reduced example — NOT the general layout)

`COLD.md` Q10 / `scripts/cold5_n32_by_hand.py`: the same frame, tiles picked by hand (four triples
17+25=42, …, 23+31=54 with constant gap 8; quads 37–43, 55–61; a five 33+34+35 = 49+53; column 1
left free and closed by a small search). It demonstrates columns, tiles, torque and the neutral
quad, but **not** fold/slide, runs, slides or the bank. (The Lean instance `solution_32` of
exp/beauty-ln is another design for the same n.)

---

## Proposal P1 on the same n (see NARRATIVE.md Part III)

`python scripts/example.py 83 --free6` builds n = 83 **without the six block and without slide
(t)**: the sixes are made after the closure, each from one V-domino and two consecutive
O-dominoes. The tracks become

    O (43 … 165):  55TTTTTTTTTTTTccccccccTTTTTTccccqq5555qqqq66666666TTTTTTqq55qq
    V (86 … 166):  TTTTTT55qq6666zTTTTTT

with one free O-run 99 … 141 (22 elements) where the selected design has two (99–113, 131–141)
around the six block. TESTED: this variant passes every n in [438, 3000] with the same exact
check (`build.py 438 3000 --free6`), and fails below 438 only where the selected design fails.
