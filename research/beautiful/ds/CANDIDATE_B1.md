# CANDIDATE_B1 — even orders: no parity switch (Agent DS, adjustment 6 §3 comparison)

Status: **TESTED** on free sixes (exact check; every n ∈ [438, 8000]; samples to 300000; 0
failures). The parity lemma and the instances are **LEAN** in a scratch file
(`SSIdentities.lean`: `torque_parity`, `fold_even`, `run_five_even`, `free_six_torque`; standard
axioms). Not integrated in `Free6/`. This is a small change to the verified proof, not a new
construction. It is the one simplification I recommend.

## 1. The change

**Lemma (`torque_parity`).** The torque of a stack, D = Σ position · signed exponent, has the
parity of the sum of the positions of its odd exponents.

**Rule.** Write every tile so that its odd exponents sit on positions with an even sum. Then
every torque is even, the total is even, and no tile ever changes its order.

| tile | order, bottom to top | D |
|---|---|---|
| fold triple | s, v, b (the even exponent in the middle) | −(2s + v), the same for all |
| slide triple (unchanged) | s′, v′, b′ | b′ − s′, the same for all |
| 1-triple | 1, N − 2, N − 1 | −N |
| five | v, x, b + 4, x + 4, s | 2x + 2s − 2v + 4 |
| free six with a V-domino (unchanged) | x, x + 2, w + 4, w, x + 6, x + 4 | 2 − w |
| quad inside one track (unchanged) | — | even |
| window quad; hole pair against a V-domino | the two odd exponents two cells apart | even |

One restriction: a six of six odd exponents has odd torque in every order (0 + 1 + … + 5 = 15).
So the sixes take the V-dominoes and the fives take the re-cut pairs (today the fives are served
first). There are enough V-dominoes: that is the field `w` of `Position6`, which the present
proof carries without using it fully.

## 2. The comparison list

| item | free sixes | with B1 |
|---|---|---|
| concepts eliminated | — | the change of order of one triple; "the total is odd" as a condition; the definition `switch`, the only definition of the layout that reads a sum over the whole inventory |
| concepts introduced | — | none; the lemma replaces a case distinction |
| exceptions | 9 | 8 (N's Move 21: "the change of order of one triple when the total is odd") |
| independent choices | 16 | 15 (Move 21: "which triple changes order"); the remaining choice "the order of the members of each tile" becomes a rule with a reason |
| constants | 5 | 5 |
| hidden bookkeeping | 12 | 12: "D is even" for seven written-out forms replaces the two cases of `hpar6`; the bounds \|D\| ≤ 3N are re-proved for three changed orders |
| capacity inequalities | nine | nine; `w` (H + 1 V-dominoes) is now used |
| finite certificates | 4093 | unchanged |
| smallest faithful example | n = 39 | n = 39 (same tiles; three orders differ). The mechanism it removes was not visible at n = 39 anyway (first active at n = 68) |
| visual | "one triple may be turned over" needs a global sum nobody can see | "odd exponents an even number of cells apart" is visible on each tile; both triple families get one torque each, so they cancel in pairs on the scale |
| where complexity moved | — | into the service order (sixes before fives on the V-dominoes), which is a line, not a concept |
| Lean status | LEAN | lemma LEAN (scratch); integration not done |

Tally in N's units: 23 moves; CHOICE 15, CONSTANT 5, EXCEPTION 8, HIDDEN 12.

**Honest size of the gain.** Small. In Lean the switch costs a few dozen lines (`switch`,
`switch_spec`, `hpar6`, two cases in `Fl_good` and in the exponent lists); B1 replaces them by
about as many lines of evenness facts. Lean line counts do not count as simplification, and I do
not claim them. The gain is in the explanation: Move 21 loses its only exception, and the
question "why is the total even?" gets an answer that can be drawn.

## 3. Lean obligations relative to `Free6/`

`Layout`: three orders (fold triple, five, 1-triple); delete `switch` and `core`;
`sixPairs := d4.take H`, `fivePairs := d4.drop H`. `Balance`: new D formulas; `hpar6` becomes
"every block is even"; `hM6` re-proved for the new orders (|D| ≤ 3N holds: tested); `hsmall6`,
`BankSpec6` unchanged. `Cover`: exponent lists change by a permutation. `Position`, `Parity`,
`Pack`: unchanged.

## 4. Test record

| implementation | range | failures | file |
|---|---|---|---|
| `b1.py --free6` (N's builder, four orders changed, switch deleted; an odd torque raises Fail) | every n ∈ [438, 8000] | 0 | `data/b1_free6_438_8000.txt` (`COMPLETED`) |
| the same | n = 8001, 8038, … ≤ 40000 and n = 40001, 44002, … ≤ 300000 | 0 (865 + 65 values) | `data/b1_free6_samples.txt` (`COMPLETED`) |
| the same | [3, 437] | 106, identical to the unchanged builder | not stored |
| `ss.py --even` (B1 inside candidate SS) | every n ∈ [490, 12000] and samples to 300000 | 0 | `data/ss_sq1516_even_*.txt` |

## 5. What blocks completion; what to combine it with

Nothing is known to block it. The smallest precise statement still to prove in Lean:
**|D| ≤ 3N for the fold triple in the order s, v, b and for the five in the order
v, x, b + 4, x + 4, s** (tested; D = −(2s + v) and 2x + 2s − 2v + 4, both below 3N in absolute
value because s < N/2, v < 3N/4, x < N). Combine with free sixes as it stands, and with any
other layout: the lemma does not depend on the layout.
