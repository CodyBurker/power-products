"""Cross-check for Ladder.lean: the doc's ladder (J = 4, rules of proof/ladder.py, least rung by
binary search) satisfies D = 308 + 4 nsq, D <= Dbar(NEED) (regime-1 closed form of
PowerProducts/LayoutLow.lean), S >= NEED, nsq >= 43 for NEED > 12179, and the invariant of the Lean
proof (c % 4 = 0, 476 <= c, 12179 + 119 (c - 476) <= S) at every state after the first max rung."""
import random

def Dbar(x): return 476 + 4 * ((max(x - 12179, 0) + 475) // 476)

def ladder(NEED):
    c, S, nsq = 364, 419, 14
    states = []
    while S < NEED:
        jmax = (S + 1 - c) // 2
        assert jmax >= 1
        if S + jmax * (c + 2 * jmax) >= NEED:
            lo, hi = 1, jmax
            while lo < hi:
                m = (lo + hi) // 2
                if S + m * (c + 2 * m) >= NEED: hi = m
                else: lo = m + 1
            j = lo
        else:
            j = jmax
        assert c + 2 * j <= S + 1
        S += j * (c + 2 * j); c += 4 * j; nsq += j
        states.append((c, S, j == jmax))
    return c, nsq, S, states

random.seed(1)
bad = 0
needs = list(range(0, 100001)) + [random.randrange(10**k, 10**(k+1)) for k in range(5, 40) for _ in range(300)]
for NEED in needs:
    D, nsq, S, states = ladder(NEED)
    ok = D == 308 + 4 * nsq and D <= Dbar(NEED) and S >= NEED and (NEED <= 12179 or nsq >= 43)
    for (c, s, mx) in states:
        if mx and not (c % 4 == 0 and c >= 476 and 12179 + 119 * (c - 476) <= s): ok = False
    if not ok:
        bad += 1; print('FAIL', NEED, D, nsq, Dbar(NEED))
print('checked', len(needs), 'bad', bad)
