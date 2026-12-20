# Gaps found while implementing build.py from PATH.md alone

| Move | Missing | My guess | Mattered? |
|---|---|---|---|
| 6 | "the rest of column 1 takes quads": which quads | any surplus coins/domino quads (Move 18 "any") | no |
| 7 | side of the square pair; whether p² must exceed N/4 / 8p ≤ N | p²^σ left, p^(2σ) right (no prime 2 involved, so irrelevant); asserted 4p²>N, 8p≤N | no |
| 7/10 | a0, b0 when d ≠ −1 | a0 = σ, b0 = 2σ ("from the bottom of O") | yes (wrong guess breaks everything), but inferable |
| 9/14 | the order of a domino quad on its column (only its torque x+2d−y is given) | solved: levels 0..3 = x+d(−), x(+), y+d(+), y(−); unique order with that torque | yes |
| 9/20 | the coin orders of torque ±6, ±8, ±10 | enumerated the 24 orders myself (coins.py) | yes |
| 11 | exact position of the d's ("a distance Δ above the c's" is really Δ+2) | derived d_i = a0+2Δ+2T+6F+2i from the sum | yes; text alone is off by one step |
| 12 | the order of the six; "torque w+x+y−8" with w,x,y undefined | levels 0..5 = v(−), v+4(+), u+2(−), u(+), u'+2(−), u'(+), reverse-engineered to give v+u+u'−8 | yes for constancy of sixes' torque |
| 12 | where the sixes go if F = 0 (de undefined) | used the formula de = a0+2Δ+2T+6F with F=0 | only small n |
| 14 | which of three left-over members is the crumb | the top one (from the n=39 example) | yes |
| 14/19 | order of domino quads for the + − alternation (O first, then V?) | O's then V's, in run order | no (notes/change absorb) |
| 19 | which triple gets + first; first five's side | i=0 is + (matches n=39: +12) | no |
| 20 | "on the side that lowers |R0|" — R0 minus the old triple's contribution, or R0? | removed the last triple's ±Δ, then chose the sign of x+2y minimising |R| | possibly (bounds) |
| 20 | can the switched triple serve as a note? | excluded it | yes (its torque is not Δ) |
| 20 | "first O-coins": first in which order | from the bottom of O | no |
| 20 | sign convention of the change pairs "(8, −6)" | torques −sgn(r)·8 and +sgn(r)·6 | yes |
| 18 | where the head tile sits in a column | at the bottom, quads above | no |
| 21 | the construction is not given for n < 4096 in the proof; certificates are | ran the rule anyway | — |

Result: build.py verifies n = 11, 39, 181, 200, 500, 1000 (and 14, 37). Sweep 3..1200: works for 129 of 178 n ≤ 180 (smallest 11) and for every n in 181..1200 — exactly the text's claim in Move 21, so my guesses coincide with the intended rules. n=39 reproduces R0 = 72 and 3 notes. My n=11 solution differs from the Move 1 example only by the free stacking (Move 18).
