# BALANCE — the 2-adic layer (L) of the three-layer frame (Agent C, task O3, 2026-12-20)

Frame (SYNTHESIS_1 §1): every column is a stack of whole zero-sum tiles (column 1 above its cell
1), so the power of 2 balances iff **Σ_T D(T) = 0**, D(T) = Σ position·sign·value inside T.
D(T) depends on the tile and its internal order only. Labels: PAPER (proof here), TESTED
(`balance.py`, ranges stated), CONJ. Script: `python3 balance.py` (all checks below, ~1 min).

## 0. Answers in one paragraph

All three lemmas hold (PAPER), with two sharpenings: **one AP quad per scale suffices** (the
orchestrator's "two per scale" is twice what is needed), and **every tile of size 3, 4, 5 with
entries in E(N) has an order with |D| < 3N/4** (PAPER), so a ladder with top step
2^J ≥ 3N/40 + 1 always closes (two quads per scale if the parity switch is needed, §2); such a power of two always fits in the odd run (N/4, N) (needs
only 3·2^J ≤ 3N/4 − 4, and the window [3N/40 + 1, N/4 − 4/3] has ratio > 2 for N > 34). Layer (L)
needs **no inductive invariant at all** beyond "there is a ladder": it is re-solved from scratch
in every generation by a greedy balance, so bounded re-tilings cost nothing. The ladder
replicates itself under doubling (rung d → rung 2d; the bottom rung is re-cut from 8
consecutive odd children). The cleanest presentation for an audience is the balance scale
(§4): sort, put each weight on the lighter pan, finish with a binary ruler of AP quads, and
fix the parity with one triple.

## 1. The ladder lemma (PAPER; TESTED balance.py §1, §2)

**Q1 (adjustable quad).** Let G = {x, x+3d | x+d, x+2d} (outer against inner). Placed with side
pattern + − − + or − + + −, D(G) ∈ {0, ±3d, ±4d, ±5d}, independent of x; every other side
pattern gives values depending on x (brute force over all 48 placements, d ≤ 7, four x).
*Proof.* The patterns s = (+,−,−,+) and (−,+,+,−) have Σ s_p = 0 and Σ p·s_p = 0, so adding a
constant to all four values does not change D: put x = 0. Pattern + − − +: outer {0, 3d} at
heights 0, 3, inner {d, 2d} at 1, 2: D = 3·(outer at 3) − (inner at 1) − 2·(inner at 2) ∈
{9d−d−4d, 9d−2d−2d, −d−4d, −2d−2d} = {4d, 5d, −5d, −4d}. Pattern − + + −: inner at 0, 3,
outer at 1, 2: D = (outer at 1) + 2(outer at 2) − 3(inner at 3) ∈ {6d−3d, 6d−6d, 3d−3d, 3d−6d}
= {3d, 0, 0, −3d}. ∎ (The vanishing moments Σ s = Σ p s = 0 are the Prouhet–Thue–Morse
property of + − − +; it is also why the four values sum to zero.)

**Q2.** Two quads of the same step d reach every multiple of d in [−10d, 10d]: {0,3,4,5} + {0,3,4,5}
with signs covers 0..10 (1 = 4 − 3, 2 = 5 − 3, 6 = 3+3, 7, 8, 9, 10). ∎

**Ladder lemma.** Let a tiling contain one AP quad of each step 2, 4, …, 2^J, J ≥ 2. Then the
ladder alone realises **every even value of absolute value ≤ R_J = 10(2^J − 1)**. With one more
quad of step 2 (a "spare"), every even value up to 10·2^J; with two per scale, up to
20(2^J − 1). For J = 1 a single step-2 quad misses ±2, ±4 (all TESTED, J ≤ 8, exact sets).
*Proof.* J = 2: {0,±6,±8,±10} + {0,±12,±16,±20} covers all even values in [−30, 30] (check:
2 = 12 − 10, 4 = 12 − 8, 14 = 20 − 6, 18 = 12 + 6, 22 = 12 + 10, 24 = 16 + 8, 26 = 20 + 6, …).
Step J − 1 → J: the even values reachable by the lower rungs form [−R', R'], R' = R_{J−1}; the
new rung adds {0, ±3d, ±4d, ±5d}, d = 2^J. The translates [c − R', c + R'] cover [−5d − R',
5d + R'] without holes if consecutive centres differ by ≤ 2R' + 2: the largest difference is
3d (between 0 and 3d) and 3·2^J ≤ 2·10(2^{J−1} − 1) + 2 ⟺ 2^J ≥ 18/7: true for J ≥ 2. So
R_J = R_{J−1} + 5·2^J = 10(2^J − 1). ∎

The same holds for AP quads of numbers ≡ 2 (mod 4) (steps 4, 8, …; reach in multiples of 4).

## 2. The balance lemma (PAPER; TESTED balance.py §5, §9)

**Mirror.** Reversing the vertical order of a zero-sum tile of size m gives
Σ (m−1−p) s x = (m−1)·0 − D = −D. (Flipping all signs does the same.) So every tile is a
weight that can go on either pan.

**Greedy lemma.** For weights c₁, …, c_r ≥ 0 put each on the lighter pan (sign against the
running sum S). (a) If all c_i ≤ M then |S| ≤ M at the end. (b) One big weight c₀ placed first
is harmless if c₀ ≤ M + Σ_{i≥1} c_i. (c) If the weights are taken in decreasing order, then
|S| ≤ max(largest gap between consecutive c's, smallest c).
*Proof.* |S_new| = | |S| − c |. If |S| ≥ c it decreases by c, otherwise it becomes ≤ c. (a), (b)
follow at once (once |S| ≤ M it stays ≤ M). (c): by induction |S_i| ≤ max(g, c_i): if
|S_{i−1}| ≥ c_i then |S_i| = |S_{i−1}| − c_i ≤ max(g, c_{i−1}) − c_i ≤ g, else |S_i| ≤ c_i. ∎

**Parity.** D(T) ≡ #(odd entries of T at odd heights) (mod 2), and mirroring keeps it, so the
parity of Σ D is fixed by the orders alone: Σ D ≡ #(odd exponents on odd levels) (mod 2). A
triple {s, v | b} (s, b odd, v ≡ 2 mod 4, s + v = b) has the three orders
(s, b, v): D = v − s (odd); (s, v, b): D = −(2s + v) (even); (v, s, b): D = −(s + 2v) (odd)
(up to mirror). So one triple switches the parity. Connection with C5 (even tiles): a tile is
"even" iff D(T) is even; the triple's even order is exactly odd–even–odd, the self-cancelling
one, but it is also the *large* one (|D| = 2s + v > N); the small order v − s is odd. That is
why a parity choice exists at all and why it cannot be avoided cheaply: with all triples in
their small order the parity is #triples + #(other odd tiles) mod 2, which nothing forces.
Agent F's T5 (an odd number of odd exponents forces one untiled odd exponent) is the
separate, global parity of the *set* E; this one is the parity of the *placement*.

**Bounds (PAPER).** Every zero-sum tile with entries in E(N) ⊂ (N/4, N] has an order with
 * size 3 {a, b | a+b}, a < b: order (a, a+b, b) gives D = b − a, and **b − a < N/2**
   (b = c − a < 3N/4, a > N/4);
 * size 4, two against two {a, b | c, e}: name the sides so that a is the largest entry; then
   a ≥ c ≥ e ≥ b. Order (e, b, a, c) with signs (−,+,+,−) gives D = 2e − b − c = w − u with
   u = c − e ≥ 0, w = e − b ≥ 0, u + w = c − b < 3N/4, so **|D| < 3N/4**;
 * size 4, three against one {x₀, x₁, x₃ | e = x₀+x₁+x₃}, x₀ least, x₃ largest: order
   (x₀, x₁, e, x₃) gives D = −2x₀ − x₁ + x₃ ∈ (−3N/4, 0) (upper: x₃ < N/2 < x₀ + x₁; lower:
   = −(x₀+x₁+x₃) − x₀ + 2x₃ ≥ −N + x₃ > −3N/4);
 * size 5: four against one is impossible (4·N/4 > N); three against two {p₁ ≤ p₂ ≤ p₃ | q_s ≤
   q_b}: order (p_i, q_s, p_k, q_b, p_m) gives D = (q_s − q_b) + 2(p_m − p_i); take (i, m) = the
   closer of the pairs (1, 2), (2, 3): 0 ≤ 2(p_m − p_i) ≤ p₃ − p₁ < 3N/4 and 0 ≤ q_b − q_s < 3N/4,
   so **|D| < 3N/4**.
So M < 3N/4 always (no family-specific bookkeeping). TESTED: exhaustive triples and sampled
quads/fives at N = 64, 128, 256 (max ratios 0.49, 0.54, 0.39); continuous hill-climb over real
entries in [N/4, N]: 1/2 (triples, 2v2 quads, fives), 2/3 (3v1 quads); the explicit five
order: worst 0.66 N (`five_bound_check`).

**Balance lemma (PAPER).** Suppose the tiling contains at least one triple and a ladder with
two AP quads of each step 2, …, 2^J, 2^J ≥ 3N/40 + 1 (reach 20(2^J − 1) ≥ 3N/2). Order every
non-ladder tile by the bounds above; if Σ D is odd, put one triple in its even order: its
|D| = 2s + v = s + b < 3N/2 (s < N/2 because v > N/2). Greedy mirroring of the other non-ladder
tiles gives |S| ≤ 3N/4 (Greedy (a)); adding the switched triple last on the lighter pan gives
an even S with |S| ≤ max(3N/4, 3N/2) = 3N/2. The ladder realises −S. Hence Σ_T D(T) = 0. ∎
*Variant with one quad per scale* (reach 10(2^J − 1) ≥ 3N/4): place the switched triple
first; by Greedy (b) the end result is ≤ 3N/4 provided the other non-ladder |D|'s sum to at
least 3N/4 (always true in practice: hundreds of tiles; not proved without data on the tiling,
since single |D|'s can be tiny). Without a parity switch (Σ D already even) one quad per scale
suffices unconditionally.
TESTED end to end (`pipeline`): random disjoint triples of E(N), N = 256, 1024, 2048, 3 seeds.

**Does the ladder fit?** Rung j is {x_j + k·2^j : k = 0..3}, x_j odd in (N/4, N − 3·2^j); the
top rung needs 3·2^J ≤ 3N/4 − 4. A power of two in [3N/40 + 1, N/4 − 4/3] exists for N > 40.
Choose the rungs one at a time: each of the ≤ 4J earlier elements forbids ≤ 4 starting points,
and there are ≥ N/16 candidates, so the 4J ≈ 4·log₂N elements are disjoint and can avoid any
set of O(log N) reserved elements (e.g. the chain ends, §3). What the ladder costs layer (T):
4J scattered odd exponents removed from the runs (≤ 2 extra run fragments per element). If
layer (T) prefers contiguous material: a block of 4d consecutive odd numbers is exactly d AP
quads of step d (residue classes mod d/2), but blocks for all scales up to ≈ N/10 would use
≈ 0.3N odd numbers — too many; hence the sparse ladder.

## 3. Replication under doubling (PAPER; TESTED balance.py §4)

 * **A rung doubles.** Children of an AP quad of odd numbers with step d (d even) are
   2(x + kd) ± 1: two AP quads of step 2d. The split vector ε ≡ (1,1,1,1) is admissible
   (Σ s ε d(x) = Σ s = 0) and gives δ = Σ p s = 0 for both admissible patterns, so
   D(H±) = 2D(G) exactly: each child has the value set {0, ±3, ±4, ±5}·2d. Same for ≡2 (mod 4)
   quads (children 2x ± 2).
 * **The bottom rung is re-cut.** The 8 children of a step-2 quad are the 8 consecutive odd
   numbers 2x − 1, …, 2x + 13: re-cut into two step-2 quads (first four, last four), placed on
   the same 8 cells (two rigid quads, same heights: layer (C) does not notice).
 * **Invariant.** "One rung per step 2, …, 2^J plus a spare step-2 quad" at N gives at 2N: rung
   2 and the spare (re-cut of the spare's children), rung 2^{j+1} (one child of rung 2^j), and
   ordinary quads (the other children). The window 3N/40 + 1 ≤ 2^J ≤ N/4 − 2 is preserved by
   N → 2N up to the +1 (it is scale invariant). The +2 step (n → 2n+1) changes no column and no
   rung (F1); 2N + 1, 2N + 2 are new exponents for layer (T). Over many +2 steps the ratio
   2^J/N drifts by a factor ∏(1 + 1/N) = 1 + O(1/N₀); if it ever leaves the window, take any
   other AP quad as a new top rung (the window has ratio ≈ 3.3).
 * **Chain ends.** Choose ladder elements in [σ + 2, N − 3] (σ = least odd exponent). By F's S1
   table the only children leaving E(2N) are those of σ = (N+2)/4, of N/2 + 1 and of N
   (N ≡ 2, 6); missing ones are orphans (N ≡ 4). So ladder children are exponents at 2N for
   every residue class.
 * **Why replication is not even needed.** Because layer (L) is re-solved from scratch each
   generation (§2), the recursion only has to deliver *some* ladder; inheritance of D values
   (co-oriented children give 4ΣD, F6/C3) is a bonus, not a requirement.

## 4. Is there a simpler principle? (PAPER statements; recommendation)

1. **Balance scale (greedy) + binary ruler (ladder) + one parity switch** — §2. One picture:
   tiles are weights, mirroring moves a weight to the other pan, the greedy keeps the scale
   within one weight, the ruler of AP quads (steps 2, 4, 8, … like the classical weights
   1, 2, 4, …) finishes exactly. Each step is forced: tiles can only be flipped (mirror), the
   greedy is the obvious move, the residue is O(N) so a ruler up to O(N) is needed, and the
   parity is invariant under flips, so one tile with both parities is needed (triples are the
   only always-present such tile; F's T4 says they never balance alone).
2. **Prouhet–Thue–Morse cancellation.** For a family of tiles whose D is affine in its index
   (D_i = α + βi: e.g. Design L's A-triples, D = v_i − s_i, step −6), the flips + − − + on
   four consecutive members cancel exactly (and + − − + − + + − on eight cancel a quadratic
   trend; TESTED §6). It is the same sign pattern that makes the AP quad zero-sum and its D
   x-independent: *the identity that builds the quad also balances the families*. Leftover:
   ≤ 3 tiles per family, still handled by greedy + ladder. Exact and pretty, but needs the
   families to be affine; the greedy needs nothing.
3. **Spread form (C, greedy (c)).** If the sorted |D| values have no gap larger than g (true
   for affine families: random triple families at N = 1024, 4096 have max gap 31, 49 and the
   greedy residue was −3, 6, TESTED §7), the greedy alone leaves ≤ g, so only the bottom of
   the ladder is used. Under doubling all D's, all gaps and all rungs double: the condition
   "g ≤ ladder reach" is scale invariant.
4. **Twin reservoir (C6).** Free ±2δ moves of mirrored twins; superseded: it needs the twin
   structure that bounded re-tilings destroy, while the greedy does not.

**Recommendation:** principle 1 for the explainer, with principle 2 as the "aha" that the
balancing move is the quad identity again. On the owner's question (adjustment §2): exact
local cancellation is impossible (C4, F's T11), and its global replacement is not merely
sufficient but *simpler*: layer (L) becomes memoryless. The induction does not have to carry
any 2-adic information, only (i) a ladder (self-replicating), (ii) one triple, (iii) the
automatic bound M < 3N/4 from E ⊂ (N/4, N].

## 5. Open / for the other agents

* Layer (T) must accept the 4J + 4 ladder elements as fixed AP quads (G, D, X).
* PAPER bound M_4 < 3N/4 is not sharp (continuous optimum 2/3 for 3-vs-1 quads, 1/2 otherwise);
  sharper bounds would only shrink the ladder by one rung.
* Not formalised. Everything here is `omega`/`decide`-level except the greedy (list induction)
  and the ladder covering (induction on J); estimate 300–500 lines of Lean.
