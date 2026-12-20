# Cold review of the rule-balanced coins proof (2026-12-20 ≈ 08:11 UTC)

A fresh reviewer (an Opus agent with no knowledge of the project, forbidden to open any file but
the path text) read `n/PATH_COINS_RULE.md` (exp/beauty-n 592be75), graded every move, and wrote a
builder **from the text alone**. Files: `record.md` (per-move record and final answers),
`gaps.md` (every place where the text did not say what to do), `build.py` (the builder, no
search), `sweep.py`, `coins.py`. Limits: one reviewer; the staged protocol of
`n/REVIEW_PACKET.md` (attempt before each move, four hours) was not followed — the reviewer read
move by move but in a few minutes; an agent is not a human viewer.

**Grades (moves 1–22):** D C F D D C C F D C C C D D F D F D D C C D — derivable 10, choice
accepted 8, forced 4, **from nowhere 0**.

**Implementation test:** the reviewer's builder produces exactly verified solutions at n = 11,
14, 37, 39, 181, 200, 500, 1000; over 3…1200 it succeeds for 129 of the 178 values ≤ 180 and for
every n in [181, 1200] — the same success set as the Lean layout (`CoinsN/`, 1149 / 49).
Re-run by the orchestrator: `build.py 11 39 200` verified; `sweep.py` as reported.

**Least motivated:** the sixes (Move 12), the five's shape and the place of the d's (Move 11),
the change table and the parity switch (Move 20). **Where the story becomes a list:** Moves 11–14
(fives, sixes, runs/coins/crumbs bookkeeping) and Move 20; Moves 2–10 are one idea.
**One sentence:** "Odd primes are column sums, the prime 2 is a torque that doesn't care where a
zero-sum tile sits; build all tiles from two arithmetic ladders and pay the leftover torque in
notes (flipped triples, 2Δ each) and change (re-ordered coins)."

**Defects of the text to repair in the manuscript** (from `gaps.md` and answer (g)): a₀, b₀ when
d ≠ −1 not stated (σ, 2σ); the order of a domino quad and of the six on its column not stated
(only torques); coin orders of torque ±6, ±8, ±10 not listed; Move 11 "a distance Δ above the
c's" is Δ + 2; Move 12 uses undefined w, x, y; which of three left-over members is the crumb;
"the side that lowers |R₀|" for odd R₀, and whether the switched triple may be a note; sign
convention of the change pairs; the sixes' place when F = 0; "usable height" and "quads" used
before defined; Move 9's n = 11 torque written with sides swapped; "a zero-sum column needs
three members" marked as missing though it is one line; the estimates T ≈ N/15, F ≈ N/60,
H ≈ N/120, the room inequalities and the remainder bound are asserted with a citation of Lean
only; the story proves n ≥ 4096 and rests on 4093 certificates below, though the rule itself
works from 181.
