# Can two fives balance each other?

**M4 research lead · OPEN · awaiting Lean verification.** Let DS finish its
independent pass first. At the next M4 review, compare this move with the
verified Free Sixes layout. Keep it out of the cold reviewers' initial packets.

## Local exchange (PAPER, candidate only)

Start with two A-run triples. Their positive entries are `(s, v)` and
`(s+d, v−2d)`, so their sums are `b = s+v` and `b−d`. Take `d > 0`,
`v > 2d`, positive `s, x`, and four available exponents in arithmetic
progression `x, x+d, x+2d, x+3d`. For an actual placement all ten exponents
must be distinct and available.

Swap the triples' sums. Each triple is now off by exactly one step in
opposite directions. Use the first and last pairs of the progression to
repair those errors. In bottom-to-top order the signed exponents are

```text
A = [s,   −(b−d), v,    x,    −(x+d)]
B = [s+d, −b,     v−2d, x+3d, −(x+2d)]
```

Both signed sums vanish. For the weighted sum D, use levels 0 through 4.

```text
D(A) = −(b−d) + 2v      + 3x      − 4(x+d)  = v−s−x−3d
D(B) = −b     + 2(v−2d) + 3(x+3d) − 4(x+2d) = v−s−x−3d
```

Exchange the two sides of B, keeping its order. This negates its D and
makes the pair balance. Starting either tile higher adds a multiple of its
zero signed sum. The exchange preserves the two original sum exponents
as a set. It uses no separate shifted sum for these two fives.

For example, with `s=45, v=110, d=2, x=73`, the lists are
`[45, −153, 110, 73, −75]` and `[47, −155, 106, 79, −77]`.
Both have D = −14 before flipping B. This illustrates only the local move.

## What would justify changing the proof?

1. **Lean first.** Prove the two `ssum` and `wsum 0` identities, the
   sign flip and the permutation of the ten exponents. Use the conventions
   in `LN/Families.lean` on `exp/free6-lean`. Check the axioms.
2. **Account for every exponent.** In `Slide/Layout.lean` the A-run
   advances by +2 in s and −4 in v. Try d=2 for neighbors and d=4 for
   indices two apart. For d=4, try pairing indices (0,2) and (1,3) in
   each group of four. Compare the odd progressions and the W run as
   sources. Account for the old shifted sums, the domino, the parity
   switch, unused triples, odd F and short runs. Start with n=87 (F=2).
   The n=39 example has F=1 and cannot demonstrate a pair.
3. **Measure the cost.** Compare `Free6/Layout.lean` before and after.
   Track the pairs and blocks still needed for sixes, the window quad,
   bank capacity and the residual imbalance. Does a global rule disappear,
   or have we spent a block needed elsewhere? If promising, test whether
   the exchange extends to other tile sizes or reduces greedy balancing.
4. **Report the decision.** In `ELEGANCE_SCORECARD.md`, record pursue,
   defer or reject with the reason and Lean status. A precise obstruction
   under stated assumptions is useful. Keep the verified proof intact.
   Require full Lean verification against the original statement before
   adopting any replacement.
