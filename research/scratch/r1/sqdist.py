"""R1: distribution of square spans by source in the real construction.
Usage: python research/scratch/r1/sqdist.py n"""
import sys
from collections import Counter
sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
import explicit_construct as ec   # noqa: E402
import class_scheme as cs         # noqa: E402
ec.PAIRING[0] = 'class'
ec.ASSIGN[0] = 'proof'
cs.PROOF[0] = True
CAP = {}
_orig = cs.class_scheme


def hook(E, greedy=None, single=None, A=None):
    sq, st = _orig(E, greedy, single, A)
    CAP['sq'], CAP['st'], CAP['A'] = sq, st, A
    return sq, st


cs.class_scheme = hook


def src(sq, M):
    x, p, q = sq
    els = (x, x + p, x + q, x + p + q)
    r = sum(1 for e in els if e < M and cs.smooth_part(e) == 1)
    i = sum(1 for e in els if e >= M)
    if i == 4:
        return 'I'
    if i and r:
        return 'T'
    if r == 4:
        return 'rough'
    if r == 2:
        return 'partner'
    return 'class'


for n in map(int, sys.argv[1:]):
    sol, msg = ec.construct(n)
    M = CAP['st']['M']
    N = 2 * n
    X = N // 50
    by = Counter()
    hist = Counter()
    for s in CAP['sq']:
        k = src(s, M)
        mx = max(s[1], s[2])
        b = 'le2' if mx <= 2 else 'le30' if mx <= 30 else 'le100' if mx <= 100 else \
            'lt210' if mx < 210 else 'eq210' if mx == 210 else 'leX' if mx <= X else 'gtX'
        by[k, b] += 1
        hist[b] += 1
    print(n, 'G', len(CAP['sq']), 'X', X, dict(hist))
    for k in ('I', 'class', 'rough', 'partner', 'T'):
        print('  ', k, {b: by[k, b] for b in ('le2', 'le30', 'le100', 'lt210', 'eq210', 'leX', 'gtX')
                        if by[k, b]})
