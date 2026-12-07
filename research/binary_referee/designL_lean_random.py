"""PartitionOK on A's Lean Design L (designL_lean.py) for random n and the first n >= 4096,
with a time budget.  Prints only failures / piece mismatches and a final tally.
usage: designL_lean_random.py seconds
"""
import sys
import time
import random
import designL_lean as X

budget = float(sys.argv[1])
rnd = random.Random(7)
ns = list(range(4096, 4160)) + [rnd.randrange(4096, 60001) for _ in range(100000)]
t0 = time.time()
done = 0
bad = 0
byres = [0, 0, 0, 0]
worst = None
for n in ns:
    if time.time() - t0 > budget:
        break
    o = X.run(n)
    done += 1
    byres[n % 4] += 1
    if worst is None or o['total_over_max'] < worst[0]:
        worst = (o['total_over_max'], n)
    if o['failed'] or o['vs_referee'] != 'same pieces':
        bad += 1
        print("BAD", o, flush=True)
print("tested", done, "by residue", byres, "bad", bad, "worst total/max", worst, "max n", max(ns[:done]))
