"""Large-n sample of coins_fc.py (pair rule): around powers of two and at seeded random n, all
classes n mod 4.  Exact check by `verify`.  Usage: sample_fc.py"""
import random
from coins import Fail, verify
from coins_fc import build

random.seed(20261220)
ns = set()
for t in range(13, 18):
    for dlt in range(-4, 5):
        ns.add(2 ** t + dlt)
        ns.add(2 ** t // 2 * 3 + dlt)
while len(ns) < 150:
    ns.add(random.randrange(12001, 140000))
ok = 0
mx = dict(crumbs=0, R=0.0, notes=0)
for n in sorted(ns):
    try:
        lhs, rhs, info = build(n)
        if not verify(n, lhs, rhs):
            raise Fail("CHECK FAILED")
        ok += 1
        mx['crumbs'] = max(mx['crumbs'], info['crumbs'])
        mx['R'] = max(mx['R'], abs(info['R0']) / (2 * n))
        mx['notes'] = max(mx['notes'], info['notes'])
    except Fail as ex:
        print(n, "FAIL", ex, flush=True)
print(f"sample of {len(ns)} values of n in [{min(ns)}, {max(ns)}]: {ok} ok, {len(ns) - ok} failures; "
      f"max crumbs {mx['crumbs']}, max |R0|/N {mx['R']:.2f}, max notes {mx['notes']}")
print("completed")
