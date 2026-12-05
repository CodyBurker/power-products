"""R1: end-to-end run of the proof variant with two-stage grouping (class-internal / row-internal
squares first; r1/class_scheme_ni.py with TWOSTAGE, isolated partners as in the proof).
Prints success, stage counts, and the basis-direction statistics of the balance step.
Usage: python e2e_two.py a b step [one]   ('one' = original one-stage grouping, for comparison)"""
import sys
import time
from collections import defaultdict, Counter
sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch/r1')
sys.path.insert(0, 'research/scratch')
import class_scheme_ni as csn     # noqa: E402
sys.modules['class_scheme'] = csn
import explicit_construct as ec   # noqa: E402
import clean_balance as cb        # noqa: E402
from verify import check          # noqa: E402
ec.PAIRING[0] = 'class'
ec.ASSIGN[0] = 'proof'
csn.PROOF[0] = True
csn.NONISO[0] = False
csn.TWOSTAGE[0] = not (len(sys.argv) > 4 and sys.argv[4] == 'one')
CAP = {}
_bal = cb.balance_clean


def bal(gads, swap):
    CAP['gads'], CAP['swap'] = gads, list(swap)
    return _bal(gads, swap)


cb.balance_clean = bal
a, b, step = map(int, sys.argv[1:4])
fails = 0
for n in range(a, b + 1, step):
    t0 = time.time()
    csn.STAGE.clear()
    CAP.clear()
    sol, msg = ec.construct(n)
    ok = check(n, *sol, 0)[0] if sol else False
    fails += not ok
    info = ''
    if 'gads' in CAP:
        D = defaultdict(list)
        for g, (dv, du, p, q) in enumerate(CAP['gads']):
            cv, cu = (q, p) if CAP['swap'][g] else (p, q)
            D[dv].append(cv)
            D[du].append(cu)
        N = 2 * n
        r = []
        for bb in cb.BASIS:
            cs_ = sorted(D[bb])
            r.append(f"{sum(c for c in cs_ if c <= 420) / N:.2f}")
        shapes = Counter((min(p, q), max(p, q)) for _, _, p, q in CAP['gads'])
        odd = sum(c % 2 for c in shapes.values())
        X = N // 50
        nbig = sum(1 for _, _, p, q in CAP['gads'] if max(p, q) > X)
        info = f"s420/N {r} shapes {len(shapes)} odd {odd} nbig {nbig}"
    print(n, 'OK' if ok else 'FAIL', dict(csn.STAGE), info, '' if ok else msg[:150],
          f"{time.time() - t0:.1f}s", flush=True)
print('DONE', a, b, step, 'fails', fails)
