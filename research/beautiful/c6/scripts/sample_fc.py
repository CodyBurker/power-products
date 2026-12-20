"""C6: FREE COLUMN on a sample of large n (no search, exact check prime by prime).
Option --fine: with the fine weight (no bank, no parity switch)."""
import sys, random, build_fc as B
random.seed(20261220)
ns = sorted(set([8001 + 97 * i for i in range(125)] + [random.randrange(20000, 60000) for _ in range(120)]
                + [2 ** k + j for k in range(13, 17) for j in range(-4, 5)]))
FINE = '--fine' in sys.argv
fails = 0
res = {}
maxr = 0
for n in ns:
    try:
        l, r, info = B.build(n, fine=FINE)
        res[info['residual']] = res.get(info['residual'], 0) + 1
        if not B.verify(n, l, r):
            raise B.Fail("CHECK FAILED")
        maxr = max(maxr, len(info['left']))
    except B.Fail as ex:
        fails += 1
        print(n, n % 4, "FAIL", ex, flush=True)
print(f"sample of {len(ns)} values of n in [{ns[0]}, {ns[-1]}]: {len(ns) - fails} ok, {fails} failures; max crumbs {maxr}" + (f"; residuals paid by the fine weight: {dict(sorted(res.items()))}" if FINE else ""))
