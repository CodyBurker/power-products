# ANTIPODE — proof sketch and list of obligations (Agent A, adjustment 6)

Status words per item: **LEAN** (kernel-checked), **PAPER** (complete elementary argument written
here; a candidate argument until formalised), **TESTED** (exact computation, record in
`data/EVIDENCE.md`), **OPEN** (statement precise, argument not written).
Nothing here is established beyond the LEAN items. The construction is `CANDIDATE_ANTIPODE.md` §1.

n = 8q + r, N = 2n. σ = smallest odd number > n/2. O = odd numbers in (n/2, 2n], S = odd numbers
in (n/2, n], V = 2S. Columns: odd m ≤ n/2, height h(m) = number of m·2^j ≤ N.

## 0. The track after the count gadgets

| r | removed from the tracks | δ (top odd leaves) | whole pairs W |
|---|---|---|---|
| 0 | top even exponent (onto cell 1) | 0 | 3q |
| 1 | p², p²−4, 2p², 2p²−4, 2p²−8; top odd (onto cell 1) | 1 | 3q − 2 |
| 2 | N−1, N−2 (triple with exponent 1) | 1 | 3q |
| 3 | top even exponent | 0 | 3q + 1 |
| 4 | top odd | 1 | 3q + 1 |
| 5 | p², p²−4, 2p², 2p²−4, 2p²−8; top even exponent | 0 | 3q |
| 6 | nothing (1^(2^t), base side) | 0 | 3q + 2 |
| 7 | top odd | 1 | 3q + 2 |

Rule behind the column "top odd / top even": the odd track must have an even number of elements
(every tile contains an even number of odd exponents, because its signed sum is 0); the loose
exponent is the top odd one exactly if the odd track is odd. **PAPER** (|O| = 6q + (0,1,1,2,3,4,4,5)[r]).
O′ = σ, σ+2, …, N − 1 − 2δ (minus p², p²−4 for r = 1, 5), C = σ + N − 1 − 2δ, D0 = N − 1 − 2δ − σ.

## 1. Local identities — LEAN (`lean/Antipode.lean`)

Antipodal sums and differences; pieces of sum C (pair, loaded pair); two pieces on opposite sides
are a tile; the forms diagonal triple, quad, five, six, minimal triple, echo quad are zero-sum;
torque of the diagonal triple in its two orders (v − x, odd; v + 2x, even).

## 2. Counts — PAPER (and TESTED 16 ≤ n ≤ 2·10⁶, `scripts/counts_check.py`)

* a := number of even exponents ≤ D0 = number of odd s with σ ≤ s ≤ D0/2
  = q + (0, 0, −1, 0, 0, 1, 0, 0)[r].
  (σ = 4q + (1,1,3,3,3,3,5,5)[r]; ⌊D0/2⌋ odd-rounded = 6q + (−1,−1,−1,1,1,3,3,3)[r].)
  Each such v is the difference of exactly one pair (differences of the pairs = all numbers
  ≡ 2 mod 4 from 2 to D0, each once: LEAN `antipode_diff`), and that pair is whole (for r = 1, 5
  the four elements p², p²−4 and their antipodes belong to pairs of difference < 2σ as soon as
  p² − 4 > 3n/4).
* c3 := number of columns of height exactly 3 = number of odd m in (n/4, n/2]
  = q + (0, 0, 1, 1, 0, 0, 1, 1)[r].
* W as in the table.
* **Parity law.** Every tile other than a diagonal triple uses an even number of whole pairs
  (quad of pairs 2; five 2; six 2; minimal triple + echo quad 2; V-quad 0). So the number a₁ of
  diagonal triples has the parity of W: a₁ := a − ((W − a) mod 2) = a − (0,0,1,1,1,1,0,0)[r].
  The rule does not look at the demand.
* Demand: T := number of columns of usable height ≡ 3 (mod 4), minus 1 for r = 2
  = c3 − [r = 2] + T7, where T7 counts the usable heights 7, 11, …. So the number of minimal
  triples is k := T − a₁ = T7 + (0, 0, 2, 2, 1, 0, 1, 1)[r] ≥ 0.

## 3. The free doubles are one run of length ≡ 0 (mod 4) — PAPER

Used even exponents, from the bottom: the diagonal tokens 2σ, …, D0 (all, or all but D0);
from the top: the loaded doubles and, right below them, 3 per minimal triple, consecutive
(for r = 1, 5 the three doubles 2p²−8, 2p²−4, 2p² lie inside the loaded zone, obligation R4).
So the unused ones are consecutive. Their number R: by the base count (cells of the columns =
exponents on the two tracks; verified frame, Move 4) and with X tiles of size 4 demanded,

    |O′| + |V′| = 3T + 5F + 6H + 4X     (O′, V′ = the two tracks after the count gadgets),

and the construction uses 3a₁ + 7k + 5F + 6H (+ 4 for the square's echo) exponents outside the
free pairs and the free doubles. Hence (free odd exponents) + R = 4(X − k − [square]). The free
odd exponents are 2·(free pairs) with (free pairs) even by the parity law. So R ≡ 0 (mod 4):
the free doubles are V-dominoes paired into V-quads, and the number of quads comes out as
demanded. No gap, no parity case.

## 4. Coverage — PAPER (by lists)

Odd track: every whole pair is in exactly one of: diagonal triple, loaded (five / six), plain
partner of a five, broken by a minimal triple (its two halves in the triple and in the echo quad),
coin, plain quad. Even track: five consecutive blocks
diagonal | free run | minimal triples (3 each) | loaded | (loose), each consumed whole.
A Lean proof is a `List.Perm` between the two tracks and the flattening of seven lists — the same
kind of statement as `Free6/Cover*.lean`, with 5 blocks on V and no parities on O.

## 5. Room — PAPER for large n, exact arithmetic check below (TESTED), not in Lean

F, H, T7 := numbers of columns of usable height ≡ 1, 2, 3 (mod 4) (the last: ≥ 7). Column counts:
the number of columns of height exactly h is the number of odd m in (N/2^h, N/2^(h−1)], i.e.
N/2^(h+1) up to ±1 (as in `Slide/Count.lean`). Main terms F ≈ N/60, H ≈ N/120, T7 ≈ N/240.

* **R1 (the doubles suffice).** The small exponents above the diagonal that still own their double
  number ⌊n/8⌋ + (−1, −2, 0, 0, 1, −3, 1, 2)[r] (§2). They must hold F + 2H loaded pairs, 3 per
  minimal triple (resp. per seven) and one more. As one arithmetic statement:

      F + 2H + 3·T7 ≤ ⌊n/8⌋ − (2, 3, 7, 7, 3, 4, 3, 2)[r].

  PAPER: left side ≤ 11N/240 + (3/2)·log₂N + 11, right side ≥ 15N/240 − 8; true for N ≥ 2400.
  TESTED (`scripts/room_check.py 64 2000000`, the two sides computed from interval counts): false
  for 88 values of n, the last one n = 190; margin ≥ 2 on 191..382 and ≈ N/60 beyond. The
  formula agrees with the builder's failure "not enough small elements" for every n in
  166..20000.
* **R4 (n ≡ 1 mod 4: the square sits among the loaded pairs).** With p the largest odd number,
  p² ≤ n: (n − p²)/2 − [r = 5] ≤ F + 2H. PAPER: n − p² < 4√n and F + 2H ≥ n/15 − O(log n).
  TESTED (same script): false for 52 values of n ≥ 64, the last one n = 621; slack 0 at n = 725,
  ≥ 25 from 1245, growing like n/15 − 2√n.
* **R2** F ≤ number of pairs with lower element in (n, C/2) (≈ N/16 against N/60).
* **R3** at least 2 coins among the free pairs (≈ 3N/80 coins in fact), and the greedy
  hypothesis. The diagonal triples have torques v − x = C − 3x, all different, between N/8 and
  N/2, and there are ≈ N/16 of them; every tile has |D| ≤ 15N (at most six cells, exponents
  ≤ N; 21N with sevens); 10K ≈ 3N/8 (K coins). The hypothesis `|D_i| ≤ 10K + Σ smaller` then
  holds in three ranges: |D_i| ≤ 3N/8 by the bank alone; 3N/8 < |D_i| ≤ N/2 by the ≈ N/24
  diagonal triples of torque < 3N/8 (sum ≥ N²/192); |D_i| > N/2 by all diagonal triples (sum
  ≈ N²/51 ≥ 21N for N ≥ 1100). Parity: one diagonal triple in its even order.
* **R5** usable heights ≥ 3 (column 1 without its bottom cell, column p without one cell).

TESTED end to end: the builder passes for every n with 622 ≤ n ≤ 20000 and on a sample up to
n = 1000007 (`data/EVIDENCE.md`); below 622 it fails exactly where R1, R4 or R5 fail (and passes
by luck for four n where R4 fails).

## 6. Stack and balance — LEAN frame, hypotheses OPEN

`LN/Inventory.lean` `solution_of_inventory` takes exactly this data: lists of triples, fives,
sixes, quads as `Piece`s, the counts, the coverage permutation, the bank (coins = 4 consecutive
odd numbers, `IsAPQuad`), the greedy hypothesis and the parity. The candidate would be verified
by instantiating it; nothing of `Free6/Layout`, `Free6/Parity`, the window quad or the hole pair
is needed. Estimated size: Cover (lists above) + Count (§2 by `omega`, §5 from `Slide/Count`) +
Balance bound; not started.

## 7. What blocks a proof

No mathematical statement is open on paper: §0–§4 are complete elementary arguments, §5 is two
explicit inequalities (R1, R4) with a paper bound for large n and an exact check below, plus the
routine R2, R3, R5. What is missing is the kernel check of §2–§6: the coverage permutation, the
counts by n mod 8, R1 and R4 with the column-count lemma, and the greedy hypothesis — an
instantiation of `solution_of_inventory`, comparable to `Free6/` without its Layout and Parity
parts. For n < 622 certificates are needed as before (the rules themselves fail there).
