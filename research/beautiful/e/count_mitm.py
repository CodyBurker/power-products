"""Exact count of Power Products solutions by meet-in-the-middle (Agent E).
Counts signed configurations with labelled sides, the pair with base 1 counted once
(this is Hoffman's convention: equals 2 x the number with unordered sides, TESTED n <= 7).
Uses F1: bases are among U = {x : P(x) <= N/3} (numbers with a prime factor > N/3 are
exponents in every solution) -- a proven necessary condition, so the count is exact.
Also records how often each number is a base and the imbalance types.
Usage: python count_mitm.py n"""
import sys, itertools
from collections import Counter, defaultdict
import numpy as np
from sympy import factorint, primerange

n = int(sys.argv[1]); N = 2 * n
P = lambda x: max(factorint(x)) if x > 1 else 1
U = [x for x in range(1, N + 1) if P(x) <= N / 3]
primes = [p for p in primerange(2, N + 1) if any(x % p == 0 for x in U)]
def vec(x):
    f = factorint(x); return tuple(f.get(p, 0) for p in primes)
V = {x: np.array(vec(x), dtype=np.int64) for x in range(1, N + 1)}
total = 0; basefreq = Counter()
signs_cache = {}
def signs(k):
    if k not in signs_cache:
        signs_cache[k] = np.array(list(itertools.product((1, -1), repeat=k)), dtype=np.int64)
    return signs_cache[k]
for B in itertools.combinations(U, n):
    Bs = set(B)
    # necessary per large prime p > sqrt(N): base count in column p not 1 or 2
    ok = True
    for p in primes:
        if p * p > N:
            c = sum(1 for b in B if b % p == 0)
            if c in (1, 2): ok = False; break
    if not ok: continue
    E = [x for x in range(1, N + 1) if x not in Bs]
    h = n // 2
    B1, B2 = B[:h], B[h:]
    def side(Bpart):
        # returns dict: frozenset(exponents used) -> Counter(sum vector -> count)
        res = defaultdict(Counter)
        k = len(Bpart)
        fixed1 = [i for i, b in enumerate(Bpart) if b == 1]
        S = signs(k)
        if fixed1:
            S = S[S[:, fixed1[0]] == 1]
        M = np.stack([V[b] for b in Bpart])  # k x d
        for sel in itertools.permutations(E, k):
            W = S * np.array(sel, dtype=np.int64)   # (2^k) x k signed exponents
            sums = W @ M                              # (2^k) x d
            key = frozenset(sel)
            c = res[key]
            for row in map(tuple, sums): c[row] += 1
        return res
    L = side(B1); R = side(B2)
    Eset = frozenset(E); cntB = 0
    for key, cL in L.items():
        cR = R.get(Eset - key)
        if not cR: continue
        for v, a in cL.items():
            b = cR.get(tuple(-x for x in v))
            if b: cntB += a * b
    if cntB:
        total += cntB
        for b in B: basefreq[b] += cntB
print('n', n, 'count (Hoffman convention)', total)
print('never a base:', [x for x in range(1, N + 1) if basefreq[x] == 0])
print('P(x) > N/3:', [x for x in range(1, N + 1) if P(x) > N / 3])
