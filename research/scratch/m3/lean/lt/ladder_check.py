"""Cross-check for Ladder.lean: the doc's ladder (proof/ladder.py, J = 4) satisfies
D = 308 + 4 nsq, D <= Dbar(NEED) (regime-1 closed form of PowerProducts/LayoutLow.lean) and
nsq >= 43 for NEED > 12179; also the invariant used in the Lean proof."""
import sys, random
sys.path.insert(0, '../../proof')
from ladder import ladder, core

def Dbar(x): return 476 + 4 * ((max(x - 12179, 0) + 475) // 476)

bad = 0
needs = list(range(0, 200001)) + [random.randrange(10**k, 10**(k+1)) for k in range(6, 30) for _ in range(200)]
for NEED in needs:
    D, nsq, S, rungs = ladder(NEED, 4)
    ok = D == 308 + 4 * nsq and D <= Dbar(NEED) and S >= NEED and (NEED <= 12179 or nsq >= 43)
    if not ok:
        bad += 1; print('FAIL', NEED, D, nsq, Dbar(NEED))
print('checked', len(needs), 'bad', bad, 'core', core(4))
