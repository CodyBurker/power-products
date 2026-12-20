# FREE6 — the free-sixes variant in the closure language (Agent CL, 2026-12-20)

Subject: Agent N's proposal P1 (`origin/exp/beauty-n`, `n/NARRATIVE.md` Part III,
`n/scripts/build.py --free6`): delete the six block, identity I3 and slide (t); a six is made
from the free set after the closure. This note gives the exact layout, the parities, the
closure statement, the position inequalities with their margins, and what gets worse.
Labels: PAPER / TESTED / OPEN as in RULES.md. **Nothing here is LEAN**; by the Lean-first rule
the variant replaces nothing until it is kernel-checked.

## 0. Verdict

* The variant is **the selected design with two blocks and one slide removed, and with exactly
  the same numbers everywhere else**: the same h, c, a, x₀, b_low, θ, z; the same window quad
  (used for the same n, in the same form); the same number of re-cuts; a bank that is never
  smaller; and position inequalities that are *literally the old ones* (§3: the three margins
  that involve the sixes are equal to the old margins of R2, R3 and W, number for number).
* What disappears: I3 and its two forms, the block positions y₀, slide (t) and its proof step,
  one free run, two of the fifteen blocks of the chains. What appears: one identity,
  **(w + 4) + x + y = w + (x + 2) + (y + 2)** — a six is one pair of difference 4 against two
  O-dominoes (they need not even be consecutive) — and "+ H" in two places of the closure.
* Nothing gets worse in size: |D| of a free six is w − 2 < N (old: y < N); no coin is lost.
  What does *not* disappear: the bit t survives as the form of the window quad (§2.3), and the
  sixes now depend on the output of the closure (a proof-structure cost, §5).

## 1. The layout (exact)

Parameters as in CLOSURE.md §4.1 (σ, τ, |S|, ε, ι, θ, zv, m, F, H, p; m′ = m − ι):
(h) h ∈ {0, 1} with c := |S| − m′ − ε − h − 2ι ≡ ε (mod 2); a := m′ − c;
x₀ := 2σ + 4a + 4ε; b_low := 3σ + 2a − 2; β := τ + 2c + 2h + 2. There is no y₀ and no t.

Families: the A-run (fold) with its F fives, the C-run (slide), the square, the 1-triple, z —
unchanged. No six block. The chains, bottom to top (free runs in bold):

| chain | block | ends | length |
|---|---|---|---|
| O | A-run s; e | σ … σ + 2a − 2; σ + 2a | a + ε |
| O | C-run s′ | σ + 2a + 2ε … τ − 4ι − 2c − 2h | c |
| O | **R1** | τ − 4ι − 2c − 2h + 2 … τ + 2h | c + 2h + 2ι |
| O | C-run b′ | τ + 2 + 2h … τ + 2c + 2h | c |
| O | **R23** | β … b_low − 2 | **σ − 1 − 3c − ε − 2h − 2ι** |
| O | A-run b (triples) | b_low … 3σ + 4a − 4 − 2F | a − F |
| O | **domino** | 3σ + 4a − 2F − 2, 3σ + 4a − 2F | 2 |
| O | fives' b + 4 | 3σ + 4a − 2F + 2 … 3σ + 4a | F |
| O | **R4** | 3σ + 4a + 2 … N − 1 − 2θ | (N − 3σ − 1)/2 − 2a − θ |
| V | A-run v; 2e | 2σ … 2σ + 4a − 4; 2σ + 4a | a + ε |
| V | **W** | x₀ … 2τ − 4ι − 4c | c + h + ι |
| V | C-run v′; N − 2 (ι) | 2τ − 4ι − 4c + 4 … 2τ − 4ι; 2τ | c + ι |

(9 blocks in O instead of 11, 3 in V instead of 4.) |R23| = (b_low − β)/2 = σ + a − 1 − |S| −
h − c, and with a = m′ − c, |S| = c + m′ + ε + h + 2ι this is σ − 1 − 3c − ε − 2h − 2ι: **it
contains no count but c**. It equals |R2| + 4H + |R3| of the selected design.

## 2. Parities and closure (PAPER)

### 2.1 Theorem F (parities)

For every n: |R1| ≡ ε, and |R23|, |R4|, |W| − zv are even.

*Proof.* |R1| = c + 2h + 2ι ≡ c ≡ ε by (h). |R23| = σ − 1 − 3c − ε − 2h − 2ι ≡ c + ε ≡ 0 (σ is
odd). |R4| and |W| = c + h + ι are as in CLOSURE Theorem 4, steps 4 and 5 (the old |W| was
c + h + ι − 2H: the same parity). ∎

Which slides remain: **(h) and (top)**. In the graph language (PARITY.md): the path
R1 —(h)— R3 —(t)— R2 is contracted to the single edge R1 —(h)— R23, law (L1) reads
|R1| + |R23| ≡ ε, and (L2), (L3) with the sink are unchanged. Two vertices, one edge, one
defect: (h) puts the defect on R1, where the square is.

### 2.2 Theorem F′ (count and closure, in three lines)

Let X be the free set (after z, hole p² removed), o, v the numbers of O- and V-dominoes of its
bottom-up cut, |P| ∈ {0, 1} the hole pair, v′ = v − [o odd].

1. **|X| ≡ 2(F + H) (mod 4)**; equivalently o + v + |P| ≡ F + H (mod 2).
2. The window quad is used **exactly when o is odd** (it is then forced), and
   **v′ + |P| ≡ F + H (mod 2)** — this replaces "pairs ≡ F".
3. If there are at least H + k′ disjoint blocks (two consecutive O-dominoes) outside the window,
   k′ := max(0, (F + H − v′ − |P|)/2), then X is the disjoint union of F + H pairs of difference
   4, H blocks, and quads; each six is one of the pairs and one of the blocks, each five gets
   one pair.

*Proof.* 1. The tiles carry Σ_k L_k ≡ F + 2H + 3T (mod 4) exponents (T = m − F triples); the
laid-out families use 3T + 3F of them (the sixes use none now), so |X| ≡ 2H − 2F ≡ 2(F + H).
(From the selected design: |X_new| = |X_old| + 6H ≡ 2F + 6H.) Every run is even (Theorem F and
the hole pair), so |X| = 2(o + v + |P|).
2. Type law (CLOSURE §2.2): let o₁ = #{x ∈ X ∩ O : x ≡ 1 mod 4}. Every O-domino contributes 1
to o₁, the hole pair 0 or 2, so o₁ ≡ o. A pair of difference 4 contains 0 or 2 such elements,
the O-part of a six is two O-dominoes (2 such elements), quads within one chain and quads
o − o′ = v′ − v contain 0, 2 or 4, and a quad o + o′ = v + v′ contains exactly 1. So the number
of quads of the last type is ≡ o: one is needed iff o is odd. After the window quad the
O-dominoes are o − 1 or o, even, and by 1. the pairs of difference 4 at hand, v′ + |P|, have
the parity of F + H.
3. CLOSURE Theorem 3 (corrected version) with f = F + H gives F + H pairs of difference 4 and
quads, using k′ re-cut blocks outside the window; the O-dominoes that are not re-cut are paired
into quads block by block within each run first, so H further blocks outside the window can be
set aside before pairing — the number of O-dominoes left stays even. A six is
{w + 4, x, x + 4 ‖ w, x + 2, x + 6} for a pair {w, w + 4} and a block {x, x + 2}, {x + 4, x + 6}:
(w + 4) + x + (x + 4) = w + (x + 2) + (x + 6). ∎

*Remark (a simplification N did not use).* The identity is (w + 4) + x + y = w + (x + 2) +
(y + 2) for **any** two O-dominoes {x, x + 2}, {y, y + 2}: a six is "one long domino against two
short ones", wherever they are. Consecutive dominoes are only convenient (they are the blocks
the bank already counts). So fives and sixes have the same price — one pair of difference 4 —
and the closure's only currency statement is "F + H pairs of difference 4".

### 2.3 What happens to slide (t): it becomes the form of the window quad

The window quad sits at the bottom of W, w = x₀. Its O-partners are x₀ + 1, x₀ + 3 (form 1) or
x₀ − 1, x₀ + 5 (form 2) according to the parity of the offset q := (x₀ − 1 − β)/2 of x₀ − 1 in
R23: form 1 iff q is odd. In the selected design q = |R2| + t with |R2| even, so
**q ≡ t (mod 2)**: form 1 exactly for n mod 8 ∈ {0, 1, 3, 6} (TESTED, §6; PAPER through the
old table of t). So the bit t is not gone from the mathematics; it is no longer a *choice* (no
slide, no parity lemma for R3) but a *case* of Theorem 3(b), which treats both forms anyway.
The window is used for the same n as before (o_new = o_old + 2H): iff n mod 16 ∈
{0, 2, 3, 5, 6, 9, 12, 15} (TESTED for every n ∈ [438, 10⁶]).

## 3. Positions: what changes, with margins at N = 8192

Rule used (N's, and the natural one): the window quad at the bottom of W; the sixes take the
V-dominoes of W bottom-up (after the window) and the H blocks at the **top** of R23, i.e. the
4H elements b_low − 8H … b_low − 2; the fives take the next V-dominoes, the hole pair, then
re-cuts from the top of the O chain.

| obligation (free sixes) | replaces (selected design) | value at n = 4096 | least value, n ∈ [4096, 10⁶] |
|---|---|---|---|
| c ≥ 1 | same | c − 1 = 339 | 337 (n = 4098) |
| F + 1 ≤ a | same | a − F − 1 = 205 | 203 (n = 4100) |
| \|R4\| ≥ 0 | same | 336 | 328 (n = 4106) |
| (window, below) β ≤ x₀ − 1, i.e. q ≥ 0 | R2: \|R2\| ≥ 0; **q = \|R2\| + t** | q = 345 | 338 (n = 4116) |
| (window and six blocks) x₀ + 7 − 2[q odd] + 8H ≤ b_low | R3: \|R3\| ≥ 4; **the slack is \|R3\| − 4 exactly** | 406 | 402 (n = 4105) |
| (W) v ≥ H + 1, i.e. 2H + zv + 2 ≤ c + h + ι | **the same inequality** (it read \|W_old\| − zv ≥ 2) | v − 1 − H = 101 | 101 (n = 4096) |
| square in R1 (ε = 1) | same | — | lower side ≥ 224 steps; upper side 1 (n = p²) |
| (pairs) k′ = (F + H − v′ − \|P\|)/2 re-cuts and H six blocks ≤ blocks outside the window | k′_old = (F − v′_old − \|P\|)/2 — **the same number**, since v′ = v′_old + H | k′ = 18, blocks = 356 | — |
| (bank) K = blocks − H − k′ ≥ 2 | same; K ≥ K_old | K − 2 = 336 | 335 (n = 4101) |

(Source: `free6.py 4096 --show`, `data/free6_4096_1000000.txt`; "blocks" = Σ over the pieces of
the O-part after window and sixes of ⌊dominoes/2⌋, which is how LA's layout counts AP quads.)

So **no inequality changes its numerical content**; two change their reading (R2 → room below
the window; R3 → room between the window and the six blocks), one is weakened by 2t. The paper
bounds of CLOSURE §4.4 (from Lemma C3) therefore carry over verbatim: q ≥ N/24 − 5λ − 12,
slack ≥ N/20 − 6λ − 11, v − 1 − H ≥ (N/40 − 3λ − 5)/2 − 1, with the same thresholds; the
tightest margin for N ≥ 8192 is the W one (101 at n = 4096).

If the sixes may take their blocks anywhere outside the window (the remark of 2.2), the fifth
row weakens to "x₀ + 5 ≤ b_low − 2 when the window is used", and the requirement on blocks is
only the count in the last two rows. I did not use this: the margin is not needed.

Why the bank does not shrink: the old six block removed 4H elements from the O chain before
the closure; now those elements are in R23 and the sixes take 4H elements back. The pieces of
the O-part are the same lists of dominoes, except that when the window is not used R2 and R3
are one run instead of two (⌊(d₁ + d₂)/2⌋ ≥ ⌊d₁/2⌋ + ⌊d₂/2⌋). Hence K_new ≥ K_old ≥ K_new − 1.
"Coin loss H" is zero relative to the selected design.

## 4. Balance: does anything get worse?

* **|D| of a free six.** In N's order (x, x + 2, w + 4, w, x + 6, x + 4) with signs
  (+, −, +, −, −, +): D = −x − 2 + 2(w + 4) − 3w − 4(x + 6) + 5(x + 4) = **2 − w**, independent
  of x. w is the bottom of a V-domino of W, x₀ ≤ w ≤ 2τ, so |D| = w − 2 ∈ [2N/3, N) roughly.
  The old six had D = y ∈ [y₀, y₀ + 8H), also ≈ 2N/3. Same size, same number H. No order of the
  six makes |D| small in general (the coefficient of w in D is a difference of two positions,
  never 0), exactly as for the window six.
* **Parity of Σ D.** D = 2 − w is even (w ≡ 2 mod 4); the old sixes had D = y odd. The parity
  switch handles either; with free sixes the H sixes drop out of the parity bookkeeping.
* **Bank and greedy.** K is unchanged (§3). The items are the same multiset of sizes up to the
  replacement y ↦ w − 2. The greedy hypothesis holds in N's exact sweep (TESTED by N).
* **The fives' D.** Unchanged: the same number of fives get V-dominoes / re-cut pairs, but which
  V-domino goes to which five shifts by H places (w larger by 8H for the fives): |D| of a five
  = |v − s − x + 8| changes by ≤ 8H < N/15. Harmless for |D| ≤ M; to be re-checked in
  `BalanceSpec` (OPEN on paper).

## 5. What gets worse (honest list)

1. **Proof order.** In the selected design the sixes are a laid-out family (their exponents are
   two runs, covered independently of the closure). Free sixes are *outputs of the closure*:
   the cover proof must show that the closure delivers H V-dominoes and H blocks besides the F
   pairs. In LA's vocabulary: `sixes := zipWith freeSix (pairs4.take H) (top H blocks of R23)`,
   `fivePairs` from `pairs4.drop H`, and `Position.pairs` becomes F + H ≤ …. One more consumer
   of the closure; one family fewer in the layout.
2. **The window quad is in the middle of a run.** It used to take the four lowest elements of
   R3; now R23 is cut by it into "below", (one domino in form 2), "above". One more piece in
   the list of O-runs; the two forms remain (§2.3).
3. Nothing else that I can find: no margin shrinks, no new residue table, no new exception.

What gets better beyond N's list: |R23| has the closed form σ − 1 − 3c − ε − 2h − 2ι (no H, no
a); the parity proof of the O chain is two one-line congruences instead of the three-step
argument with (t); the statement "every five and every six costs one pair of difference 4"
unifies the two families for the explainer.

## 6. TESTED

| what | implementation | range | fallback search? | verification | result | file |
|---|---|---|---|---|---|---|
| closed forms of this note against N's builder | `free6.py --cross` (this directory) vs `build(n, free6=True)` of N's `build.py` (origin/exp/beauty-n 018225d) | every n ∈ [438, 1500] (1063 values) | none | equality of m, F, H, h, c, a; the free runs R23, D, R4, W; hole pair; window quad used and its form; number of re-cuts; bank | **all agree**, 0 skipped | `data/free6_cross_438_1500.txt` |
| parities, count mod 4, deficit parity, margins | `free6.py 4096 1000000` (closed formulas only) | every n ∈ [4096, 10⁶] (995905 values) | — | Theorem F, |X| ≡ 2(F + H) mod 4, F + H − v′ − \|P\| even, every row of §3 | **0 violations**; least margins in §3 | `data/free6_4096_1000000.txt` (ends with `COMPLETED`) |
| same, small n | `free6.py 438 4095` | every n ∈ [438, 4095] | — | same | 0 violations (least margins: v − 1 − H = 9, a − F − 1 = 20) | not stored (two seconds to rerun) |
| the construction itself, exact check | N's `build.py --free6` | every n ∈ [438, 8000] (N); extension by the orchestrator | none | 1..2n once; products equal | 0 failures (N's record, not re-run by me) | N's `data/sweep_free6_*.txt` |

`free6.py` builds nothing; the exact check of the construction is N's.

## 7. What a Lean version changes (for LA / LN; nothing done)

* `Layout`: delete `t6`, `y0`, `sixes`, `r2Start/r2Len`, `r3Start/r3Len`; add
  `r23Start := cB0 + 2c`, `r23Len := (bLow − r23Start)/2`; `wStart := x0`,
  `wLen := c + h + ι − zv`; window form by `q % 2`, `q := (x0 − 1 − r23Start)/2`; the pieces of
  R23; `sixes` from `pairs4.take H` and H blocks; `fivePairs` from `pairs4.drop H`.
* `Position`: `r2`, `r3` → `r23Start + 1 ≤ x0` and `x0 + 7 + 8H ≤ bLow`; `w` unchanged;
  `pairs`: F + H ≤ #pairs4 + 2·#(AP blocks not used by sixes).
* `Parity`: `r2`, `r3` → `r23Len % 2 = 0`; `quads`: … + F + H. The count
  3m + 2F + 2H + 1 + 2ε ≡ n + ι (mod 4) is a statement about the board and does not change.
* Deleted with the block: `six1`, `six3`, their zero sums, D formulas and "exponents are runs"
  lemmas (`sixes1_exps`, `sixes3_exps`); new: `freeSix_ssum`, `freeSix_D = 2 − w`, and its
  exponents `[w, w + 4] ++ ap4 x` (a permutation by definition).

## 8. Open

* A paper proof of the balance inequalities for this variant (only TESTED by N's sweep).
* Whether the sixes should take non-consecutive dominoes (e.g. the left-over dominoes of runs
  with an odd number of dominoes) to save coins: not needed, not tried.
