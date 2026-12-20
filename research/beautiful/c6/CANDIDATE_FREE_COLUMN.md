# CANDIDATE — FREE COLUMN ("pair up; the odd one out goes to column 1")

Agent C, adjustment 6. Status: principle and rules **CAND**; foundational identities and the
necessity theorems **LEAN** (`lean/C6Gadgets.lean`, `lean/C6Rigid.lean`), the frame theorem
for it **LEAN** (`lean/C6Frame.lean`), three worked examples **LEAN** (`lean/C6Examples.lean`);
end to end **TESTED** (no search, exact check; evidence E4 below). Not yet a Lean proof of the
conjecture: the Lean development of Free Sixes would have to be forked (cost estimate in §9).

(Name: N's path already calls the bank of coins "the purse", so the leftovers here are *crumbs*
and column 1 is the *free column*.)

## 1. The principle

Cancellation is needed for every odd prime, that is, in every column **except the column of 1**:
a power of two has no odd prime. Free Sixes nevertheless tiles column 1 with zero-sum tiles like
every other column, and keeps only the cell 1 out. So every parity that does not come out even
has to be repaired *inside* the zero-sum world: by the table of the loose exponent, the bit h,
the window quad in its two forms, the hole pair, 1 + (N−2) = N−1, 1^(2^t).

**Use the freedom instead: tile the columns m ≥ 3 with zero-sum tiles; whatever is left over goes
to column 1, one exponent per cell, and the rest of column 1 is filled with quads.** A leftover e
on the cell 2^j contributes nothing to any odd prime and j·e to the exponent of 2, which the
scale has to balance anyway.

One rule produces the leftovers, at two levels:

> **Pair up; the odd one out goes to column 1.**
> Level 1: the members of a free run pair into dominoes from the bottom; an odd run sheds its top.
> Level 2: dominoes of one length pair into quads; an odd number sheds the top domino.

Does column 1 have the right number of cells for the crumbs? **Yes, by the count alone**: the
number of exponents equals the number of cells (d = 0), every tile uses as many exponents as
cells, so what is left over is exactly what column 1 can hold, and it is ≡ |column 1| (mod 4)
because the columns m ≥ 3 are full. No parity has to be computed by residue class.

The count is off by d = b₁ − b₀ ∈ {−1, 0, +1} (the two lowest binary digits of n):

* d = +1: one cell too many. The top cell 2^t of column 1 is itself a crumb (an exponent).
* d = −1: one cell too few. Necessarily (LEAN, §7) a number outside the frame becomes a base
  through an identity across columns. Here n is odd, so n and 2n are both exponents (the tops
  of S and of V), and the identity is the plainest one there is:
  **(p²)^n = p^(2n)** for an odd square p² among the free exponents. It is the baseline's square
  with the exponent fixed to e = n; the hole it leaves at p² is harmless here (the run it splits
  just pairs up again), and it has no torque. (An alternative without a hole, the *coin square*
  (p²)^(p²+4) · 2^(p²+6) = p^(p²+2) · (2p)^(p²+6), is kept as an option, `--coin`; it is the
  gadget of `CANDIDATE_UNIFORM_GADGETS.md`.)

## 2. The construction (complete rules; everything else as in Free Sixes)

N = 2n; σ, τ = least, greatest odd number in (N/4, N/2]; S = {σ, …, τ}; tracks O, V as before.

1. **Board.** Columns m ≥ 3 with m ≤ N/4, used in full. d = −1: p = the largest odd number with
   p² ≤ 3n/2; column p starts at 2p (the cell p belongs to the square). d = +1: column 1 is 1, 2, …, 2^(t−1), and 2^t is a crumb.
2. **Demand.** m, F, H = numbers of columns m ≥ 3 with usable height odd, ≡ 1, ≡ 2 (mod 4).
3. **Triples** (no h, no ε, no ι): c = |S| − m, a = m − c.
   Fold (i < a): s_i = σ + 2i, v_i = 2σ + 4(a−1−i), b_i = s_i + v_i (+4 for the first F: fives).
   Slide (j < c): b′_j = τ + 2 + 2j, v′_j = 2τ − 4(c−1−j), s′_j = v′_j − b′_j.
   S is used exactly: fold s (a), slide s′ (c), and the top c numbers, free, whose doubles are the v′.
   (d = −1: the square has taken τ = n and 2n, so c = |S| − m − 2 and every v′ is 4 lower; c + 1
   members of S are free.)
4. **Square** (d = −1): remove p² from track O, n from S, 2n from V; pairs (p², n), (p, 2n).
5. **Closure.** Free runs of O and of V; pair up (level 1); sixes = V-dominoes from the bottom of W
   with coins from the top of the run under the fold's b; fives = pairs of difference 4
   (V-dominoes, then re-cuts from the top); pair up (level 2) the O-dominoes and the pairs of
   difference 4.
6. **Stack.** Columns m ≥ 3: head by height mod 4, then quads. Column 1: the crumbs on
   1, 2, 4, … (largest on the cell 1), then quads.
7. **Balance.** Scale (greedy), bank of coins, change of order of one triple if the total is odd —
   as before; the crumbs and the square are on the scale too (or: they are a fixed offset E from
   which the scale starts, `balance_blocks_offset`, LEAN).

`scripts/build_fc.py` is exactly this (its `build` function uses neither n mod 8 nor a bit h).

## 3. Smallest faithful worked example: n = 39 (the baseline's own example)

σ = 21, τ = 39, |S| = 10, m = 6, F = 1, H = 0, c = 4, a = 2. Free runs: 33..39 (4), 49..63 (8),
67, 69 (2), 73..77 (**3**: sheds 77); W = 50..62 (4): two V-dominoes, one goes to the five,
**one is the odd one out: 58, 62**. Crumbs: 77, 62, 58 on the cells 1, 2, 4; the quad
{67, 69, 73, 75} on 8, 16, 32, 64.

    LHS: 1^77 3^54 4^58 5^33 8^69 11^31 12^21 14^53 15^27 18^57 26^74 28^51 34^66 36^63 38^65 40^39 44^47 48^46 60^43 64^73
    RHS: 2^62 6^50 7^49 9^59 10^37 13^29 16^67 17^25 19^23 20^35 22^78 24^71 30^70 32^75 52^45 56^55 68^41 72^61 76^42

(LEAN: `fc39`; so are `fc38`, `fc53`.) Other classes: n = 38 (d = +1): column 1 is all crumbs,
1^73 · 2^71 · 4^65 · 16^62 against 8^64 · 32^37 (64 = 2^t is an exponent). n = 53 (d = −1, the
smallest n of this class for which the rules work): **49^53 against 7^106**; crumbs 86, 51, 47
on 1, 2, 4 and the quad {99, 101, 103, 105} on 8, 16, 32, 64. (n = 93: 121^93 against 11^186.)

## 4. Comparison with Free Sixes (adjustment 6 §3)

**Concepts eliminated.** The loose exponent and its rule; the bit h ("one-step shifts make the gaps
even", Move 14); the window quad and its two forms; the hole and the hole pair; the group
1 + (N−2) = N−1; 1^(2^t) as a separate gadget; the classes n mod 8 (all of them: only d remains);
the ε- and ι-shifts in the fold, the slide and W; the parity lemmas (`Free6/Parity.lean`:
`r4_par`, `w_par`, `Params.Facts`); the lemma "O-dominoes even ⇒ pairs of difference 4 even".

**Concepts introduced.** (1) Column 1 is free (crumbs: one exponent on one cell, torque j·e).
(2) Pair up; the odd one out. Nothing else: the square is the baseline's, with e = n.

**Exceptional cases** (N's tags). Baseline 9: square pair; 1-triple; 1^(2^t); which z; hole pair;
window quad; its two forms; re-cut; change of order. Here **5**: the square (p²)^n = p^(2n) (d = −1); 2^t is a
crumb (d = +1); the odd one out (one rule, replaces five of the old ones); re-cut; change of
order. Strict count of *conditionals in the layout* (the orchestrator's rule): the odd-one-out
rule is one function applied at ≤ 5 runs and 2 domino lists; if each application site is counted,
the number is 7 + 2 + … and does not drop — but they are instances of one definition
(`pairUp : List α → List (α × α) × Option α`), with one lemma. I count it once and say so.

**Independent choices.** Removed: h; e (it is n). Kept: p (now "p² ≤ 3n/2"; any free odd square
would do). Added: the order of the crumbs on column 1. 16 → 15.

**Constants.** Removed: the split of n ≡ 2 (mod 4) by n mod 8; the residue sets of the loose
exponent. 5 → 3. (The bound |D| ≤ 3N becomes ≤ 8N for a crumb: same constant, new value.)

**Hidden bookkeeping.** Removed: the parity of W through the count of all cells (it becomes the
statement that column 1 comes out, which is the same count used once, without classes); "dominoes
even ⇒ pairs even". Added: the crumbs fit in column 1 (at most 10 by the number of pair-up sites — at most five
runs of O, one of V, two domino lists that shed two each, 2^t; 9 is the largest number observed —
and t + 1 ≥ 10 for n ≥ 256), and
they come out ≡ |column 1| (mod 4) (arithmetic from the board count). The cover proof has no hole
cases and no window forms; it gains the generic "run = dominoes + optional top". 12 → about 11.5.

**Capacity inequalities.** Baseline nine. Here: the square needs "p² lies in the run
between the slide's b′ and the fold's b, below the coins of the sixes" (replaces "p² ∈ R1";
the choice of e and its two conditions are gone: e = n);
the scale needs "each crumb's j·e ≤ 10K + Σ of the smaller |D|" (true with factor ≥ 4.9 on the
sample 246 ≤ n < 1200, coin version and every 37th n up to 8000; crumbs ≤ 8N against Σ|D| ≈ 0.035 N²); "4(c + h + ι) ≤ 10K" loses h and ι. Number
unchanged (nine), three of them simpler.

**Finite certificates.** Unchanged in Lean (the threshold 4096 comes from the room inequalities).
The rules themselves: **every n ≥ 150** up to 8000 and 280 of 280 sampled n in [8001, 65540]
(baseline: every n ≥ 438); 4038 of the 4093 values n ≤ 4095 (baseline 3989); classes
n ≢ 1 (mod 4): every n ≥ 107. (With the coin square instead: every n ≥ 246.)

**Visual and pedagogical.** One picture: the board with column 1 drawn apart as a tray; tiles
fall into the columns, crumbs into the tray. The viewer never sees a table by n mod 8. The
exceptional classes become two sentences about a count ("one cell too many: it becomes a crumb";
"one cell too few: a square steps in — and it must, here is why").

**Lean status.** LEAN: `coinSquare_valid`, `coinSquare'_valid`, `crumbPiece_valid`,
`crumbPiece'_valid` (pieces of the verified frame `Tiling`); `balance_blocks_offset`,
`solution_of_columns_balanced_offset`, **`solution_of_inventory_offset`** (the frame theorem of
Free Sixes with the pieces' total excess E as a fixed offset: |E| ≤ 10K + Σ|D|, Σ D + E even —
so an inventory of the candidate gives a `Solution n` exactly as before); `fc39`, `fc38`, `fc53`
(the three examples of §3 are `Solution n` of the specification, by `decide`; no axioms);
the square itself is the verified `Piece.square_valid` of the frame;
`even_odd_count_of_ssum_zero`; the necessity theorems of §7.
Not in Lean: the layout, cover and room of the candidate.

**Tally — corrected (recount by N's written rules, `SECOND_BRIEF.md` §5):** moves 23 → 21;
choices 16 → 16; constants 5 → 3; exceptions 9 → 6; hidden 12 → 11. **Total 42 → 36** (35 with
the fine weight of `SECOND_BRIEF.md` §1; 39 if every run's parity is counted as an exception).
The first estimate below counted the odd-one-out rule once at both levels and dropped the choice
of e; N's rules 2 and 3 do not allow that.
*First estimate (superseded):* moves 23 → 21 (Moves 14 and 15 disappear into 17); choices 16 → 15;
constants 5 → 3; exceptions 9 → 5; hidden 12 → 11.5. Total 42 → 34.5. By group: "count gadgets
and loose exponent" 12.5 → about 4.5 (square 2.75: identity, choice of p, one position
inequality; 2^t 1.25; column-1 order 0.5);
"leftover management" 6.33 → about 4.5.

## 5. Where the complexity moved (honestly)

1. **Into the scale.** Up to 9 crumbs with torque j·e ≤ 8N are new items for the greedy (or one
   fixed offset |E| ≤ 36N). One more inequality; huge room for large n (Σ|D| ≈ 0.035 N²), but
   with the fixed-offset form the rules start later (coin version: 491 against 246).
2. **Into the frame theorem.** `solution_of_inventory` asks that the pieces have total excess 0;
   the candidate needs the variant with an offset: done, `solution_of_inventory_offset` (LEAN).
3. **The number of crumbs is not a formula.** r ∈ {0, …, 9} depends on parities of run lengths;
   nothing needs its value, only r ≤ |column 1| and the count. In Lean every run gets an
   `Option` top: more uniform, not shorter per run.
4. **The square keeps one position inequality** (§7: unavoidable for a square): p² must be a free
   exponent. It has no torque and takes one cell of column p, as in the baseline.
5. Not touched: fold/slide, fives, sixes, re-cut, bank, change of order, room.

## 6. Discovery story (from the puzzle)

Prime by prime: an odd prime only sees the odd part of a base, so collect the bases by odd part
(columns) and ask each column to cancel. Then you notice the column of 1 is asked nothing. Every
time something refuses to pair up — a run of odd length, an odd number of dominoes — you would
like a place where anything is allowed: there it is. The only question is whether the tray has
the right size, and a count answers it: the board has n + d cells, d = b₁ − b₀. For d = 0 it fits
exactly. For d = +1 the tray has a cell too many; a cell of the tray can itself be an exponent.
For d = −1 an exponent must become a base; a prime cannot (it would need a partner in its
column), a square can: (p²)^e = p^(2e). Which e? Both e and 2e must be exponents, and in this
class n is odd: e = n, 2e = N, the two largest of their kinds. (First attempt, kept as an
option: 2e = (e − 2) + (e + 2) with e = p² ± 4, which avoids the hole. The hole turned out not
to matter once odd runs are allowed to shed.)

## 7. What is necessary (LEAN / CAND)

* The count: d = #{odd numbers ≤ n/2} − #{odd numbers in (n/2, n]} = b₁ − b₀. (The even numbers
  are exactly half; the frame gives up the doubles of S and gains the odd numbers ≤ N/4.)
* `bases_in_frame_of_columnBalanced` (LEAN): if every odd column cancels on its own, every base is
  a frame base. So column boundaries cannot be adjusted, and
* `bases_eq_frame_of_columnBalanced` (LEAN): for n ≡ 0, 3 (mod 4) the bases are forced;
* `not_columnBalanced_of_mod4_eq_one`, `exists_base_off_frame` (LEAN): for n ≡ 1 (mod 4) every
  solution breaks column balance and has a base outside the frame: an identity across columns is
  unavoidable; no single (additive) device handles both signs of d.
* A deficit gadget with a steerable position does not exist among squares (they are ≈ 4√N apart):
  some inequality "a free run contains an odd square with room" is unavoidable for any
  square-type repair (CAND).
* Under "all cells except column 1 are in zero-sum tiles", leftovers are unavoidable in classes
  where |O| is odd (LEAN parity principle); the baseline's rule that there is exactly one, on the
  cell 1, is what forces the n mod 8 casework (CAND).

## 8. Evidence

**E4.** `scripts/build_fc.py` (commit cd87d8f), command `build_fc.py 3 8000`; rules of §2 (square
(p²)^n = p^(2n), p² ≤ 3n/2, crumbs turned individually); no search, no fallback; `verify` =
permutation of 1..2n and equality prime by prime. Result: `range 3..8000: 7943 ok, 55 failures;
last failure 149` (`data/sweep_fc_3_8000.txt`, with the full list of failures and reasons).
Failures above 106: 109, 113, 145, 149, all n ≡ 1 (mod 4) (three "p² not free", one "O-block").
Histogram of the number of crumbs: 0..9.
**E4′.** `scripts/sample_fc.py`: 280 values of n in [8001, 65540] (seeded): `280 ok, 0 failures; max crumbs 8`
(`data/sample_fc_large.txt`).
**E5.** Coin-square version (`--coin`): 7929 ok, 69 failures, last 245
(`data/sweep_fc_coin_3_8000.txt`); sample 280 of 280 (`data/sample_fc_coin_large.txt`).
With `--coin --S`: 84 failures, last 445. **E6.** With `--coin --offset` (crumbs and square as
one fixed offset): 121 failures, last 490 (the offset inequality); with the plain square and
`--offset`, range 3..2000: 111 failures, last 490 (`data/sweep_fc_offset_3_2000.txt`).
**E7.** `scripts/square_room.py` (parameters m, F, H, c, a from closed counts, cross-checked
against `build_fc.build` for n ≡ 1 (mod 4) in [150, 3000]: 0 mismatches): the inequality
n + 2c < p² < 3σ + 2a − 8H − 8 for n ≡ 1 (mod 4): in [150, 2 000 000] it fails exactly for 153,
157, 193, 197, 241, 245 (where the rules still work: p² sits among the coins without hitting
one); in [4096, 2 000 000]: 0 failures, least room 0.259 n below (n = 4373), 0.027 n above
(n = 4377) (`data/square_room.txt`).
A finite sweep is not a proof: the general statement is the blocking statement of §9.

## 9. What a Lean proof would take

Fork `Free6/`: Layout (delete h, ε, ι, θ, z, window, hole; add `pairUp` with optional top and the
crumbs), Cover (generic run lemma; no hole/window cases), delete Parity, Position (one changed
inequality for the square, one new for the crumbs), Spec/Board (count for d = −1, 0, +1; column 1
with start r). The frame (`LN/`) is reused through `solution_of_inventory_offset` (LEAN).
Blocking statement, smallest precise form:

> For n ≥ 4096 the crumbs number r ≤ 9 < t (sites: `SECOND_BRIEF.md` §2) and |column 1| − r ≡ 0 (mod 4); for n ≡ 1 (mod 4)
> the largest odd p² ≤ 3n/2 satisfies n + 2c < p² < 3σ + 2a − 8H − 8 (so it is a free exponent
> above the slide's b′ and below the coins of the sixes); and |E| ≤ 10K + Σ|D| for E = Σ_j j·e_j.

The middle clause is TESTED on its own (E7): it holds for every n ≡ 1 (mod 4) with
246 ≤ n ≤ 2 000 000, and from n = 4096 on with room ≥ 0.259 n below and ≥ 0.027 n above
(heuristically n/3 and n/24: c ≈ a ≈ n/12, 8H ≈ n/8).

## 10. Combine with

* **Single-slide / any other generator of triples (DS):** the principle is independent of how
  the rigid tiles are made; a design with fewer blocks has fewer runs, hence fewer crumbs.
* **Conservation-preserving exchanges (A):** "leftover management disappears as an independent
  problem" is what the free column does for the *parity* part of the leftovers; the bulk part
  (fives, sixes, re-cut) remains.
* **Symmetry-first balancing (B):** column-1 cells are also *weights*: a pair of crumbs on the
  cells 2 and 4 with e₁ − 2e₂ = −R cancels a residual R; this might replace the bank's parity
  exception or the bank itself.
* **Structural bounds (D):** the rules now start at 150 (107 outside n ≡ 1 mod 4); the remaining
  small failures are "five: b + 4 not available" and the square.

## 11. Second round (see `SECOND_BRIEF.md`)

* **Fine weight** (LEAN lemmas + TESTED): v − 1, v, v + 1, v + 3 on the cells 1, 2, 4, 8 pay every
  residual up to 11, odd or even — no bank, no change of order; `balance_fine`.
* **The leftovers as a statement**: the count identity and the exact list of sites, r ≤ 9.
* **The hinge**: a device for d = −1 without a square (3r in two columns; identity LEAN, TESTED).
* **Small n**: n = 8, 14, 21 as faithful examples with the scale done by hand (LEAN examples).
* **Steelyard on the free column** (CAND): the odd one out is a free pointer; column 1 alone pays
  amounts of order N — the link to B's paired tiles.
