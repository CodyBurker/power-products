"""C2: sparse sample beyond 12000 for coins_fine.py (seeded, no search, exact check by verify)."""
import random
from coins import Fail, verify
from coins_fine import build
random.seed(6)
ns = sorted(set([m + d for t in range(14, 18) for m in (2 ** t, 3 * 2 ** (t - 1)) for d in (-3, -2, -1, 0, 1, 2)]
                + [random.randrange(12001, 200000) for _ in range(40)]))
bad = []
mx = 0
for n in ns:
    try:
        lhs, rhs, info = build(n)
        ok = verify(n, lhs, rhs)
        if not ok:
            raise Fail("CHECK FAILED")
        lean = info['hg'] and info['hE']
        mx = max(mx, info['crumbs'])
        print(n, "ok", info['crumbs'], info['use1'], info['notes'], info['change'], info['Rfine'], "lean-hyp" if lean else "LEAN-HYP-FAIL", flush=True)
    except Fail as e:
        bad.append(n)
        print(n, "FAIL", e, flush=True)
print(f"{len(ns)} values in [{ns[0]}, {ns[-1]}]: {len(ns) - len(bad)} ok, failures {bad}; max crumbs {mx}")
print("completed")
