"""R1: duplicate structure of the square multiset in the real construction (for the
'duplicate cancellation' idea): U = #distinct (p, q), #squares left single after coupling equal
squares two by two, and the AB / non-AB capacities.
Usage: python dupcount.py n ..."""
import sys
from collections import Counter, defaultdict
sys.path.insert(0, 'research/scratch/r1')
sys.path.insert(0, 'research/scratch')
import sqdist as sd   # noqa: E402  (installs the class_scheme hook)
import explicit_construct as ec   # noqa: E402
import square_construct as sqc    # noqa: E402

B = ((1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1))
for n in map(int, sys.argv[1:]):
    sd.CAP.clear()
    _ = ec.construct(n)
    sqs = sd.CAP['sq']
    N = 2 * n
    X = N // 50
    M = sd.CAP['st']['M']
    key = Counter((min(p, q), max(p, q)) for x, p, q in sqs)
    U = len(key)
    singles = sum(c % 2 for c in key.values())
    sing_big = sum(c % 2 for k, c in key.items() if k[1] > X)
    src_single = Counter()
    seen = Counter()
    for s in sqs:
        k = (min(s[1], s[2]), max(s[1], s[2]))
        if key[k] % 2 and seen[k] == 0:
            src_single[sd.src(s, M)] += 1
        seen[k] += 1
    # type capacities from the gadget list
    print(n, 'G', len(sqs), 'distinct', U, 'singles', singles, 'singles>X', sing_big,
          'by source', dict(src_single), flush=True)
