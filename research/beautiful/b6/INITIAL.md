# B6 INITIAL — symmetry-first balancing: independent first report (Agent B, adjustment 6)

2026-12-20, written before reading `research/beautiful/PAIRED_FIVES.md` and without reading any
other adjustment-6 agent. Branch `exp/adj6-b-symmetry`, directory `research/beautiful/b6/`.
Status words: **LEAN** / **CAND** (paper) / **TESTED** (computation; evidence records in §7).
Nothing below is LEAN yet except where an existing lemma is named.

Notation as in `ADJ6_BRIEF.md`: a tile is a list of signed exponents e_0, …, e_{k−1} (bottom to
top) with Σ e_j = 0; its torque is D = Σ j·e_j. Turning the tile over (or reversing it) negates D.

## 0. Summary

* **What cancels structurally (new, CAND + TESTED).** The torque of a triple is *top minus
  bottom*; the middle entry is invisible. With the even exponent in the middle, the torque of a
  triple is exactly the quantity its family conserves: the slide keeps b′ − s′ (known), and
  **the fold keeps s + b: in the order (−b, +v, +s) every fold triple has the same torque
  C = 4σ + 4(a − 1)** (the baseline writes fold triples (s, −b, v), torque v − s, an arithmetic
  progression of step 6, and never uses this). So both triple families cancel identically in
  pairs; this is a one-line identity, not an algorithm. The same test ("Σ step × span = 0", the
  lever principle of §1) decides every family: it has a solution for slide and fold, **none for
  the baseline's fives and none for any six with three exponents on each side** (§3).
* **What cannot cancel structurally (negative, CAND + TESTED).** Parities of the family sizes,
  the unpaired dominoes of the closure and the fives/sixes served from heterogeneous leftovers
  leave a bounded *number* of tiles whose total torque is of order N and depends on n. All 16
  parity patterns of (slide, fold, five, six) occur. No ordering trick removes them (§4); one
  adjustable device with range of order N is needed. The baseline's greedy + bank is such a
  device; §5 gives a second one.
* **Best candidate for the balance layer, STEELYARD (CAND, TESTED n = 733..4200 with exact
  verification, no search, no sorting):** fold triples keep the baseline order, their torques
  are an arithmetic progression, and *a block of plus signs sliding along the fold family* realises
  every multiple of 6 up to 6k² (k = half the family). Every other family simply alternates.
  One coin fixes the residue mod 12. This removes the sorted greedy, the bank of K coins, the
  inequality "bank ≥ slide torque" and the count of coins in the closure; it keeps a parity
  switch and one inequality (quadratic capacity against a residual of order N). My honest
  verdict: **it relocates about as much as it removes** (§5.3); it is a simplification of the
  bookkeeping, not a new principle.
* **Leads for the synthesis round:** (a) column 1 (the powers of two) needs no zero-sum
  condition, so it is a free lever and a place for loose exponents (§6.1) — this bears on
  Agent C's exceptions more than on balance; (b) structural balance wants *homogeneous*
  families: the greedy is the price of "free" fives and sixes (§4.3), which bears on DS and A;
  (c) self-balanced fives exist (§6.2).

## 1. Three elementary principles (CAND; each is a two-line computation)

**P1 (area form; known to Agent E as "closed walk").** D = −(P_1 + … + P_{k−1}), P_j = e_0 + … +
e_{j−1}. For a triple: D = e_2 − e_0 (top minus bottom).

**P2 (lever principle).** Write a tile as dominoes (pairs of entries of opposite sign,
"parallelogram lemma"). Translating one domino {e, f} ↦ {e + t, f + t} inside the tile changes D
by t × (offset of e − offset of f) = t × *span* of the domino. Hence, for a family of tiles
obtained from one tile by moving each domino at its own constant speed t_d per index,

    D(index i + 1) − D(index i) = Σ_d t_d · span_d,

and **the family has constant torque iff Σ_d t_d · span_d = 0**. (A triple is the domino {s, b}
of length v against the domino {0, v}.) Everything in §2–§3 is this one equation.

**P3 (rotation identity).** Moving the bottom entry e of a tile of size k to the top adds k·e to
D. Hence the k cyclic rotations of a tile have torques summing to 0, and D mod k is a rotation
invariant. In a family that is affine in its index, k neighbouring members in the k rotations
have total torque equal to a bounded constant; for triples: fold or slide triples i, j, l in the
three rotations give exactly 6(l − i) (j is free). So **three neighbouring triples in the three
rotations have torque ±6** — an odd family of triples closes up to one coin in its 6-order.
(TESTED numerically, `scripts/orders.py` and a spot check.)

**P4 (parity; known: Agent C).** D ≡ number of odd exponents on odd offsets (mod 2). For a
triple: D is even iff the even exponent is in the middle. Coins are always even, sixes of six
odd exponents always odd, mixed quads {w, w+4 ‖ odd, odd} have their small torques odd
(1, 5, 7 or 3, 7, 9, 11) and their even torques of order N.

## 2. Conserved torque: the even exponent in the middle

| family | motion per index | order (bottom → top) | torque |
|---|---|---|---|
| slide s′ + b′ = v′ | s′ +2, b′ +2, v′ +4 | (s′, −v′, b′) | b′ − s′ = Δ, constant (baseline) |
| fold s + v = b | s +2, v −4, b −2 | (−b, +v, +s) | s + b = v + 2s = C = 4σ + 4(a − 1), **constant** |
| fold, baseline order | | (s, −b, v) | v − s: AP of step −6, odd |
| slide, rotated | | (−v′, b′, s′) | s′ + v′: AP of step +6, odd |

The discovery sentence: *the two odd members of a triple sit at the two ends, so the torque is
their difference (same side: slide) or their sum (opposite sides: fold) — and the slide is the
motion that keeps the difference, the fold the motion that keeps the sum.* The fold is a
reflection: v_i = 2·s_{a−1−i}, the labels are the mirror image of the elements, and
s_i + b_i = 2(s_i + s_{a−1−i}).

Lean: `tripleBlock'_D : wsum 0 (tripleBlock' s v) = v + 2s` exists (`LN/Families.lean`); the
constancy along `aPairs` is one `omega` (to be put in `b6/lean/` in phase 2).

Consequence: with these two orders *all* triples cancel in pairs by alternating sides; no bound
on |D| and no sorting is involved. An odd family closes with P3 (residue 6).

## 3. Which families can be balanced identically? (TESTED: `scripts/orders.py`, `scripts/pairs_search.py`)

All orders of each tile were enumerated, the torque computed as an affine function of the index.

* **Baseline five** {s, v, x+4 ‖ b+4, x} with its pairs the consecutive V-dominoes (x step 8):
  **no order of constant torque** (120 orders; least |slope| 2). The same for pair steps
  ±2, ±12, ±16. Constant orders exist exactly when the pair moves by ±4 per index, e.g.
  (s, −x, x+4, v, −(b+4)), D = −4s − v + x − 8 — but pairs {x, x+4} cannot step by 4 disjointly.
* **Two neighbouring baseline fives sharing one re-cut coin** ({x, x+4} and {x+2, x+6}, either
  assignment): over all 120 × 120 pairs of orders, D₁ + D₂ is never identically 0; the least
  |D₁ + D₂| is **2** (then 4, 6, 8, …). The same for two neighbouring fives on consecutive
  V-dominoes. (Four such fives cancel by the + − − + pattern.)
* **Five with the stretch 2 and an O-domino** {s, v, x+2 ‖ b+2, x}, dominoes consecutive in one
  run (x step 4): 4 constant orders, e.g. (s, −x, x+2, v, −(b+2)), D = −C − 4 + (x₀ − 2σ);
  neighbouring fives are then exact mirror images. Cost: the b-block gets a hole of one element
  (the baseline rejected the stretch 2 for this reason).
* **Free six** {w+4, x, x+4 ‖ w, x+2, x+6}: with pair and coin moving at the same speed
  **no order has constant torque** — and this is forced for *every* six with three exponents on
  each side: translation invariance needs the plus offsets and the minus offsets to have equal
  sums, and 0 + 1 + … + 5 = 15 is odd. (Quads: {0, 3} against {1, 2} works; that is the coin.)
  The slopes are odd multiples of the step. Constant orders appear only if the pair moves twice
  as fast as the coin or half as fast (e.g. D = −w + 2x − 8).
* A six is self-balanced iff it is two consecutive slide triples glued with opposite sides:
  {w+4, x, y ‖ w, x+2, y+2} with w = x + y (e.g. {70, 33, 37 ‖ 66, 35, 39} in the order
  (70, −66, −39, 33, −35, 37)). That costs two elements of V with *both* their halves free —
  the baseline layout has no such region of S (thirds of S: fold uses element and label, slide
  uses the element, R1 keeps the element and gives the label away).

## 4. What does not cancel: precise obstructions

**N-B1 (lone tiles; CAND).** Pairing inside families leaves one tile of each odd family. The
parities of (c, a − F, F, H) are not under control: F and H are counts of columns by height
mod 4, and a ≡ m′ − c. TESTED (`scripts/families.py`, n = 438..3000): all 16 patterns occur,
each ≥ 158 times. The number of odd tiles (triples + fives) has the parity of the number of
cells, so for half of all n an odd tile is unpaired whatever the design; a triple alone has
|D| ≥ 4 (Agent F's T4), and ≥ N/6 for the triples of this layout.

**N-B2 (parity cannot be repaired by a bounded pair; CAND).** If two tiles of the same odd size
have opposite linear parts (so that their sum is bounded), the even exponent has offsets p and
k − 1 − p in them, of the same parity; hence the two torques have the same parity and their sum
is even. An odd residual can only be changed by a tile standing alone with a torque of order N
(the re-ordered triple of the baseline) or by a mixed quad (small odd torque). So "parity
switch" cannot be absorbed into a bounded local identity among triples and fives.

**N-B3 (irregular quads; TESTED).** The closure leaves 1–5 quads per n that are not coins (pairs
of left-over dominoes from different runs, the window quad, pairs of V-dominoes). A run whose
number of dominoes is odd carries an unpaired "charge"; two such runs at distance g give a quad
of torque ≥ g − 4. Their torques are n-dependent and of order N.

**N-B4 (the price of free tiles; CAND).** The fives and sixes of Free Sixes take their pairs
from heterogeneous sources (V-dominoes, the hole pair, re-cut coins), so their torques are not
an affine family, and no identity can balance them; a generic device (sorting + greedy) is what
makes that freedom affordable. A structurally balanced design needs every family homogeneous,
which constrains the closure. This is the trade: **structural cancellation exchanges capacity
inequalities for residue-class cases** (family sizes mod 2 or mod 4), unless one universal
adjustable device absorbs all classes.

**N-B5 (heuristic, not proved).** In any layout of the present type (finitely many blocks whose
ends are affine in the counts) the residual after all pairings is, on each residue class, an
affine function of the counts with no reason to vanish. So "bounded residual independent of n"
is reachable only *after* one device with range of order N. What can be bounded is the residual
after that device (≤ one coin).

## 5. Candidate STEELYARD (balance layer only; CAND + TESTED)

### 5.1 The lemma

**Steelyard lemma (CAND, elementary).** Let 2k tiles have torques A, A − g, …, A − (2k − 1)g.
For every integer M ≡ k (mod 2) with |M| ≤ k² there are sides with total torque g·M; explicitly:
the plus signs are a block of k consecutive tiles with one gap (write
(M + k(2k−1))/2 − k(k−1)/2 = q·k + r; plus on {q, …, q+k−r−1} ∪ {q+k−r+1, …, q+k}).
Proof: k plus signs and k minus signs kill A; Σ ± i = 2·(sum of the plus indices) − k(2k − 1),
and the plus block with one gap has every sum between k(k−1)/2 and k(k−1)/2 + k².

Picture: the fold family is a ruler with marks 6 apart; the block of plus signs is the rider.

### 5.2 The rules (replacing Move 21 of the path; `scripts/steelyard.py`)

1. Coins in their zero order, except one tuning coin.
2. Slide triples (s′, −v′, b′), all of torque Δ: sides alternate.
3. Fives, sixes, the other quads, the 1-triple: baseline orders, sides alternate inside each kind.
4. Fold triples in the baseline order (s, −b, v): torques in AP of step 6, all odd. 2k of them
   are the steelyard. If the parities require, the last one or two leave it (order (s, −b, v),
   odd, or order (−b, v, s), even) — this is the parity switch.
5. R = total of 2–4; the tuning coin (0, ±6, ±8, ±10 cover all even residues mod 12) makes
   R + coin = 6M with M ≡ k (mod 2); the rider is placed at −M.

Needed: one coin; |M| ≤ k², i.e. |R| + 10 ≤ 6k² with k ≈ (a − F)/2 ≈ N/80 and |R| ≲ 1.3 N
(observed). No sorting, no bound on individual torques in the *rules*; the proof needs a bound
on |R| (a bounded number of alternating sums of monotone sequences, each at most the largest
term).

### 5.3 Comparison with Free Sixes (adjustment 6 §3), balance layer only

* Concepts eliminated: sorting by |D|; greedy against the running sum; the bank of K coins and
  its lemma (one coin with a 7-entry table instead); the role of the slide triples as small
  change.
* Concepts introduced: the steelyard lemma (an AP family with a sliding block of plus signs);
  alternation inside each kind.
* Exceptions: the parity switch stays (now "one or two fold triples leave the steelyard"),
  slightly *worse*: two triples when f is even and R is odd.
* Choices: which family is the steelyard (fold, or the rotated slide, or both); which coin tunes.
* Hidden work removed: the lower bound on the number of coins (`bank_numeric`), the conditions
  4(c + h + ι) ≤ 10K and 3N ≤ 10K + 4c(c + h + ι). Hidden work added: |R| ≤ 6k² − 10, which
  needs an upper bound for R: either the 7 forms |D| ≤ 3N again, or the generic |D| ≤ 15N for
  any tile of size ≤ 6 (which costs threshold).
* Capacity inequalities: 3 → 1 (quadratic against linear, as the baseline's third one).
* Finite certificates: unchanged in kind; the rules work with no search for every n in
  [733, 4200] (last failure 732), against 438 for the baseline's balance — *worse* small-n range
  with the fold as the only steelyard.
* Smallest faithful example: not produced (n = 39 fails the capacity; first successes are
  scattered below 733).
* Visual: good (a rider on a ruler, a balance beam); the bank's "coins" picture is also good.
* Lean status: nothing; the lemma is a 30-line induction-free statement about `List.range`.
* **Where complexity moved:** from "enough coins in the closure" (a count that depends on the
  closure) to "the fold family is long enough" (a count already known), and from a sorted
  greedy to alternation + one explicit placement. The n-dependent residual of order N is still
  absorbed by a generic device. Net: about one hidden item and one constant fewer; no concept
  of the baseline becomes a consequence of another.
* Discovery story: a viewer who has noticed that fold torques go down by 6 from one triple to
  the next sees a ruler; flipping two triples k apart moves the total by 12k.

Verdict: **defer** as a replacement; keep the two identities of §2 and the lemma as tools.

## 6. Leads beyond the balance layer

### 6.1 Column 1 needs no zero-sum condition (CAND)

The frame asks zero signed sums for the columns m ≥ 3 only: the bases of column 1 are powers of
two, so only the torque sees their exponents. The baseline uses this for the cell 1 alone
(arm 0) and tiles the cells 2, 4, …, 2^t like any column. But a cell 2^j may hold *any*
exponent with lever arm j, and a set of such cells is a valid extra piece of the Lean frame
(`Piece` with defects dl, dr; excess = Σ arm × signed exponent). Consequences worth testing in
the synthesis round:

* loose exponents (tops of odd runs, an unpaired domino) can go to the cells 2, 4, … instead of
  being arranged away by one-step shifts and a table mod 8 — at the price of a torque
  Σ j·z_j of order N to be absorbed by the balance device;
* a dial: exponents e₁ on the cell 2 and e₃ on the cell 8 on opposite sides contribute e₁ − 3e₃,
  any even number in a range of length N; a free O-domino {x, x+2} on two neighbouring free cells
  contributes −x + const, odd, and a V-domino −w + const, even — the parity of the residual
  chooses the track, so the parity switch becomes "which kind of domino";
* 4^e = 2^{2e} is the square gadget for p = 2.

I did not find a way to make this *simpler* than the bank for the fine tuning; its value is
uniformity of the exceptions (Agent C's question), and it gives leftover management a place to
put things (Agent A's question). Earlier agents noted "column 1 carries the parity" (F, T5) and
"loose junk in column 1" (G); the synthesis then chose "column 1 is an ordinary column".

### 6.2 Self-balanced fives (CAND, one numerical check)

A five with the even exponent in the middle and torque 0: positions −2..2 carry
(p, q, −(2p + 2q − k), −(2k − q), p + k) with p, q odd near N/4, k ≡ 2 (mod 4), N/4 < k < N/2;
e.g. {101, 103, 251 ‖ 258, 197} in the order (101, 103, −258, −197, 251). As a family
(p, q up by 2, k fixed) the even exponent moves by 8, so it uses every other element of a
stretch of V and two elements of S per five. The obstruction C4/T11 ("not every tile can be
self-cancelling") does not forbid fives being so. Not pursued: it changes the layout of S.

### 6.3 Homogeneous fives (CAND)

Fives made from every *second* fold triple, with consecutive V-dominoes going up, have constant
torque in the order (s, −w, w+4, v, −(b+4)) (D = w − 4s − v − 8, and w − 4s − v is constant).
Cost: two single holes in the b-block.

## 7. Evidence records

| claim | implementation (commit of this file) | range | search / fallback | verification | failures | completion |
|---|---|---|---|---|---|---|
| orders of constant torque per family | `scripts/orders.py` | all k! orders, symbolic | exhaustive enumeration | sympy identity | — | printed table, 04:48 UTC |
| complementary pairs of fives / sixes | `scripts/pairs_search.py` | all pairs of orders, constants ≤ 20 | exhaustive enumeration | sympy identity | — | printed table, 04:54 UTC |
| parities of family sizes, irregular quads | `scripts/families.py 438 3000` | n = 438..3000 | none | counts from `build.py` (free6) | — | "parities … number of non-coin quads" |
| STEELYARD balance | `scripts/steelyard.py 39 4200 -q` | n = 39..4200 | none (rules only; no sort) | `build.verify`: permutation of 1..2n and prime-by-prime equality | 241, last n = 732 (70 more n have no baseline inventory) | "range 39..4200: … steelyard failures 241, last 732" |

## 8. Answer to the question, so far

*Can the greedy, the bank, the parity switch or the capacity inequalities be eliminated?*
The greedy and the bank can be replaced by one explicit lemma and one coin (STEELYARD), and two
of three capacity inequalities disappear; the parity switch cannot be absorbed into a bounded
identity (N-B2) except through a mixed quad or column 1; and a device with range of order N
cannot be avoided while the family sizes have uncontrolled parities and the closure leaves
unpaired dominoes (N-B1, N-B3, N-B5). The structural content I would keep whatever the final
construction is: **even exponent in the middle; the torque of a family is its invariant**.
