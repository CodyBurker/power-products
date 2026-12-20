# STORYBOARD.md — "Free tiles and rigid tiles" (Agent N, v1)

**PRELIMINARY — a discovery aid, to be re-derived from the verified Lean proof.** The final
storyboard comes after the end-to-end Lean verification (owner's rule). Each scene says what it
rests on: **LEAN** (kernel-checked today, name from `LEAN_MAP.md`) or **CANDIDATE**.

Design decisions (differences from Agent H's v1 storyboard):
* The running figure is **n = 39** (the numbers 1..78): it is produced by the *actual general
  rules* with no search (`EXAMPLE.md` A) and is small enough to show every number. H's N = 64
  figure was hand-made and its tiling was not the general one.
* The recursion scenes (doubling the board) are gone: the selected proof is the explicit design.
* The clock/staircase of packing is replaced by "head tile by height mod 4" (one sentence).
* The spine is the contrast **free quad / rigid triple**.
* Written for the simplified form (proposals P1, P2 of `NARRATIVE.md` III); scenes 7 and 9 say
  what changes if the selected form (six block, three slides) is kept. The n = 39 figures are
  those of the selected form as generated; in the simplified form the only difference is that
  49–63 is one white gap of length 8 from which the six is cut (54 + 57 + 61 = 50 + 59 + 63).

Every number on screen below was checked exactly (`scripts/example.py 39`,
`scripts/cold3_enumerate_small.py`).

Visual grammar: the **staircase** (columns of bases), the **two rulers** (tracks of exponents:
ticks every 2 and every 4), **bars** (dominoes; short = 2, long = 4), **arcs** (triples: an arc
over the ruler from x to y with its even number 2r written on it), the **lever** (torque), the
**purse** (coins).

---

### Scene 1 — The puzzle (60 s)
* **On screen.** The tiles 1…6. They snap into `2^6 = 4^3 · 1^5`. Then 1…8: `2^3·4^6 = 8^5·1^7`.
  Then 78 tiles fly into the n = 39 solution; both sides are the same 1274-digit number.
* **Predict.** Pause at n = 3: "find it yourself — and notice which numbers refuse to be bases."
* **Aha.** In the small solutions the bases are 1, 2, 4, 8 only.
* **Rests on.** The statement; small cases by exhaustive search (TESTED: n = 3 has one solution).

### Scene 2 — One scale per prime; lonely numbers (60 s)
* **On screen.** A row of balances, one per prime. Each power a^b drops b weights on the balance
  of every prime in a.
* **Moves.** Try 5 as a base at n = 3: the 5-balance tips and nothing can answer. Try 3 and 6 as
  bases: they would need the same exponent.
* **Predict.** "Can a balance be level with one weight on it? With two different weights?"
* **Aha.** A balance needs **three** weights: a + b = c. Lonely numbers must be exponents.
* **Rests on.** Elementary.

### Scene 3 — Columns (75 s)
* **On screen.** The 78 numbers; the viewer is asked which numbers contain exactly the odd
  primes of 9. The answers 18, 36, 72 slide under each other: a column. All numbers fall into
  the staircase of columns m, 2m, 4m, ….
* **Moves.** On the column 15, 30, 60 the exponents 27, 70, 43 appear with 27 + 43 = 70: the
  balances of 3 and of 5 level *together*.
* **Predict.** "What single condition on a column levels all its odd primes at once?"
* **Aha.** Signed exponents of a column add up to zero ⇒ every odd prime is gone. (Narrator:
  this is a choice — most small solutions do not look like this — but watch what it forces.)
* **Rests on.** LEAN `solution_of_columns`.

### Scene 4 — Half and half (75 s)
* **On screen.** Columns of height 1 and 2 turn grey: they can never sum to zero.
* **Predict.** "How many of the 78 numbers just turned grey?" Count: the odd numbers 21…77
  (29 of them) and their doubles up to 78 (10 of them): **39**.
* **Aha.** Exactly half. Nobody chose anything: the tall columns are the bases, the grey numbers
  are the exponents. The grey numbers detach and line up as **two rulers**: odd numbers (ticks
  every 2) and numbers ≡ 2 mod 4 (ticks every 4), the second being the doubles of the first
  third of the first. A footnote flashes: "exactly half, give or take one — remember this."
* **Rests on.** LEAN `card_bases_mod4`, `columns_perm`, `mem_frameExps`.

### Scene 5 — The prime 2 is a torque (90 s)
* **On screen.** Column 15 again: `15^27 · 60^43` against `30^70`. The 15s cancel; a lonely
  `2^16` remains.
* **Moves.** The column tips over and becomes a lever: the cell 2^j·m sits at distance j, the
  exponent is the weight, the side is the direction. The leftover exponent of 2 is the torque.
* **Predict.** "Slide the three weights one cell up the lever. Does the torque change?"
* **Aha.** No: weights that sum to zero are a *couple*. A zero-sum group is a **tile** with a
  torque of its own, the same wherever it sits; turning it over flips the sign. So there are
  three separate jobs: **cut** the rulers into tiles, **stack** them on the staircase,
  **balance** the torques.
* **Rests on.** LEAN `solution_of_tiling`, `wsum_shift`.

### Scene 6 — The free tile (100 s)
* **On screen.** Heights of the staircase: 3, 4, 5, 6. A triple fits 3. What fits 4?
* **Moves.** Four consecutive ticks 33, 35, 37, 39: two bars of the same length, 33 + 39 =
  35 + 37. Drag the four ticks anywhere along the ruler: still a tile.
* **Predict.** "Put 33, 35, 37, 39 on 5, 10, 20, 40 so that not a single 2 is left."
  Answer: `5^35 · 40^37 = 10^33 · 20^39` — inner numbers on the outer cells. Other orders
  leave 2^6, 2^8, 2^10 — the same for every such quad.
* **Aha.** The quad is **free**: cut it anywhere, and it is a **coin** worth 0, ±6, ±8, ±10.
  Fill every column with quads from the top; only the remainder of the height mod 4 needs
  something else: a head tile of size 3, 5 or 6.
* **Rests on.** LEAN `apOrders_D`, `pairUp_spec`, `packing`.

### Scene 7 — Dominoes (60 s)
* **On screen.** A bar has a length: 2 on the odd ruler, 4 on the even ruler.
* **Moves.** Two bars of equal length: a quad. A long bar against two short bars, 4 = 2 + 2:
  a **six** (50, 54 against 49, 51 and 53, 55). A triple with one end pushed up by 4, paid by a
  long bar: a **five** (21 + 46 = 67 becomes 21 + 46 + 62 = 71 + 58).
* **Predict.** "A column of height 5 needs five numbers. Why can it not be a triple plus a bar?"
  (A bar alone has length ≠ 0; so one end of the triple must move by that length.)
* **Aha.** Everything except the triple is made of bars whose signed lengths cancel.
* **Rests on.** Identities (trivial); as Lean blocks CANDIDATE (`fiveBlock_ssum`, `sixBlock_ssum`
  planned). *Selected form:* the six is introduced as a window of 8 consecutive numbers and
  gets its own block in scene 8.

### Scene 8 — The rigid tile: a slide, then a fold (150 s) — *the hard scene*
* **On screen.** The two rulers. Demand counter: one rigid tile per column of odd height
  (6 for n = 39; about N/12 in general). Each triple needs one even number: write it as 2r.
* **Moves (first attempt).** An arc from r − δ to r + δ labelled 2r; push it along: the whole
  family (r − δ) + (r + δ) = 2r *slides*. For n = 39: 25 + 41 = 66, 27 + 43 = 70, 29 + 45 = 74,
  31 + 47 = 78.
* **Predict.** "Can one sliding family make all the triples?" A counter runs over n: the supply
  minus the demand jitters around zero and takes both signs. **Exactly critical.**
* **Moves (second idea).** The other way to read 2r: not the midpoint of the two odd numbers but
  half their distance: (c − r) + 2r = (c + r). Arcs with a common centre: a **fold**
  (23 + 42 = 65, 21 + 46 = 67). Colour the even ruler: the fold can only use its lower half,
  the slide its upper half — each half is too small alone, together there is room.
* **Aha.** The small odd numbers fall into thirds: fold (used, and their doubles too) / left
  ends of the slide / centres of the slide (their doubles are used; they stay white).
* **Rests on.** **CANDIDATE** (layout, counts, positions; `Slide/Layout.lean` in progress).
  TESTED: every n in [438, 8000].

### Scene 9 — White gaps must be even (120 s)
* **On screen.** The rulers of n = 39 with the coloured families; the white gaps 33–39, 57–63,
  67–69, 73–75 and 58–62, each with its length written in it: 4, 4, 2, 2, 2.
* **Moves.** Each even gap is chopped into bars; bars pair into quads; a long bar goes to the
  five (and to the six). Then a gap is made odd on purpose: one tick is left alone, far from
  any other single.
* **Predict.** "How would you get rid of the lonely tick — without touching anything else?"
* **Aha.** Do not repair: prevent. Move one triple from the slide to the fold — the boundary
  between two neighbouring gaps moves by one tick and both change parity. And the gap at the
  very top of a ruler is odd exactly when one exponent cannot be tiled at all (every tile holds
  an even number of odd numbers): that exponent is its top tick — it goes onto the base 1,
  which sits on the pivot of the lever (77 for n = 39).
* **Side remark (15 s).** When the short bars are odd in number, one long bar and the short pair
  with the same midpoint make a quad: 134 + 138 = 135 + 137.
* **Rests on.** Generic closure LEAN (`closure_runs`, `windowQuad_ssum`, `typeLaw`); the parities
  of this layout **CANDIDATE** (CL Theorem 4). *Selected form:* a second slider (the six block
  starts at one of two places) and a table by n mod 8 for the leftover.

### Scene 10 — Give or take one (90 s)
* **On screen.** The footnote of scene 4 returns. n = 5: the solution `2^7·4^3·9^5 = 6^10·8^1` —
  **9 is a base**.
* **Moves.** 9 = 3·3 counts twice in the column of 3: `81^59 = 9^118` (n = 89). On the odd ruler
  the square is a **missing tooth**; its two neighbours 79, 83 are 4 apart — a long bar.
* **Predict.** "One base short: which exponent could possibly act as a base?"
* **Aha.** A square. And when there is one base too many, the number 1 itself becomes an
  exponent: 1 + (N − 2) = N − 1, the smallest number with the two largest exponents (or, when
  parity forbids that, the top power of two becomes the exponent of 1).
* **Rests on.** LEAN `Piece.square_valid`, `Piece.loose_valid`; where the square lies and the
  class split **CANDIDATE** (SQ, F).

### Scene 11 — The scale and the purse (100 s)
* **On screen.** All tiles of n = 39 with their torques: 60, 45, 19, 16, 16, 16, 16, 2 and two
  coins.
* **Moves.** Tiles go onto a scale one by one, largest first, always on the lighter side:
  60, 15, −4, 12, −4, 12, −4, −2. The four slide triples (same radius, same torque 16) visibly
  cancel in pairs. The purse opens: 10 − 8 = 2.
* **Predict.** "The scale shows −2. Which two coins?"
* **Aha.** The free tiles pay the debt of the rigid ones. (If the debt were odd: turn one fold
  triple sideways; its torque changes parity.)
* **Rests on.** LEAN `greedy`, `bank`, `balance_blocks`; the bounds for this layout CANDIDATE.

### Scene 12 — Room, and honesty (60 s)
* **On screen.** The rulers for growing n: the coloured blocks settle at fixed fractions of N,
  the white gaps grow like N/40, the jitter of the counts like log N.
* **Aha.** For large n nothing collides; for small n a computer checked every case — and the
  rules already work, unchanged, at n = 39.
* **Final shot.** The staircase of n = 39 filling with tiles, the lever level.
* **Rests on.** **CANDIDATE** (positions); small n LEAN (`power_products_proven`).

---

## Where a viewer is lost or must trust (honest list)

| scene | what | kind |
|---|---|---|
| 3 | the column rule is a choice | say it; one sentence |
| 8 | the exact position of the fold and the slide | shown, not derived; a member of a family |
| 8 | "together there is room" | an inequality (N/16 + N/16 > N/12) the viewer can check; the precise margins are not |
| 9 | that after the slider every other gap is even | a count; one line with proposal P2, a table otherwise |
| 10 | the split n ≡ 2 / 6 (mod 8) | forced by parity; unpleasant; 10 seconds |
| 12 | the dozen inequalities; the threshold | trusted; machine-checked |

Timing ≈ 17 minutes.
