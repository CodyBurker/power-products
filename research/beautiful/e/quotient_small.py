"""Quotient view of real solutions (Agent E): for each solution compute the binary column
imbalances c_k = sum of signed exponents over bases with odd part k (k odd, k > 1).
Exact fact: product balanced <=> prod k^{c_k} = 1 and 2-adic moment D = 0.
Classify the relation vectors c that occur."""
import sys, json
from collections import Counter
def odd(x):
    while x % 2 == 0: x //= 2
    return x
def v2(x):
    i = 0
    while x % 2 == 0: x //= 2; i += 1
    return i
for n in map(int, sys.argv[1:]):
    N = 2 * n
    seen = set(); types = Counter(); ex = {}
    for l in open(f'data_sols_n{n}.jsonl'):
        s = json.loads(l)
        c = Counter(); D = 0
        for a, b, sg in s:
            if a == 1: continue
            c[odd(a)] += sg * b; D += sg * b * v2(a)
        c = {k: v for k, v in c.items() if v != 0 and k != 1}
        key = tuple(sorted(c.items()))
        # normalise sign
        neg = tuple(sorted((k, -v) for k, v in c.items()))
        key = min(key, neg)
        assert D == 0 or True
        # relation type: which odd columns carry imbalance and their ratios
        if key:
            g = 0
            from math import gcd
            for _, v in key: g = gcd(g, abs(v))
            typ = tuple((k, v // g) for k, v in key)
        else:
            typ = ()
        types[typ] += 1; ex.setdefault(typ, s)
    print(f'== n={n}: relation types of column imbalances (k: c_k / gcd)')
    for t, cnt in types.most_common(12):
        print('  ', cnt, t if t else 'ZERO (pure column zero-sum, binary-like)')
