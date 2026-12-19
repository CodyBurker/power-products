"""Agent A: sweep of chain.py over many N0 and seeds; reports failures and flips outside
the rigid heights 4, 5, 6, and the max flips used in one generation."""
import sys
import time
from collections import Counter
import chain
lo, hi, G, S = map(int, sys.argv[1:5])
fails = Counter(); other = Counter(); t0 = time.time(); runs = 0
for N0 in range(lo, hi + 1, 8):
    for seed in range(S):
        r = chain.run(N0, G, seed)
        runs += 1
        if r[0] == 'FAIL':
            fails[r[3][:30]] += 1
            if sum(fails.values()) < 5:
                print('FAIL', N0, seed, r)
        else:
            for hh, c in r[4].items():
                if hh not in (4, 5, 6) and c:
                    other[hh] += c
print('runs', runs, 'fails', dict(fails), 'flips at other heights', dict(other),
      '%.0fs' % (time.time() - t0))
