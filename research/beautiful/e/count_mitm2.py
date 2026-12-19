"""Vectorised exact count (Agent E). Same convention as count_mitm.py (labelled sides,
base-1 pair counted once). Bases restricted to U = {x : P(x) <= N/3} (proven necessary, F1)
and columns of primes p > sqrt(N) with 1 or 2 bases skipped (proven impossible, F1).
Also prints per-number base frequency and the imbalance-type statistics are not computed.
Usage: python count_mitm2.py n"""
import sys, itertools
import numpy as np
from sympy import factorint, primerange
n = int(sys.argv[1]); N = 2 * n
P = lambda x: max(factorint(x)) if x > 1 else 1
U = [x for x in range(1, N + 1) if P(x) <= N / 3]
primes = [p for p in primerange(2, N + 1) if any(x % p == 0 for x in U)]
d = len(primes); OFF = 1 << 12; BASE = 1 << 13
assert N * N * 5 < OFF and 13 * d + N < 63
def vec(x):
    f = factorint(x); return [f.get(p, 0) for p in primes]
def encode(sums, masks):
    key = masks.astype(np.int64)
    for j in range(d):
        key = key * BASE + (sums[:, j] + OFF)
    return key
def encode_neg(sums, masks):
    return encode(-sums, masks)
perm_cache = {}
def perms(m, k):
    if (m, k) not in perm_cache:
        perm_cache[m, k] = np.array(list(itertools.permutations(range(m), k)), dtype=np.int64)
    return perm_cache[m, k]
def side(Bp, E, neg):
    k = len(Bp)
    S = np.array(list(itertools.product((1, -1), repeat=k)), dtype=np.int64)
    if 1 in Bp: S = S[S[:, Bp.index(1)] == 1]
    M = np.array([vec(b) for b in Bp], dtype=np.int64)        # k x d
    Pm = perms(len(E), k)                                      # q x k (indices into E)
    Ev = np.array(E, dtype=np.int64)[Pm]                       # q x k exponents
    masks = (np.int64(1) << (Ev - 1)).sum(axis=1)              # q
    if neg: masks = ((1 << N) - 1) - masks
    # sums for all (perm, sign): (q, s, d)
    W = Ev[:, None, :] * S[None, :, :]                         # q x s x k
    sums = W @ M                                               # q x s x d
    q, s = sums.shape[0], sums.shape[1]
    sums = sums.reshape(q * s, d)
    if neg: sums = -sums
    msk = np.repeat(masks, s)
    return encode(sums, msk)
total = 0; freq = np.zeros(N + 1, dtype=np.int64); nB = 0
for B in itertools.combinations(U, n):
    bad = False
    for p in primes:
        if p * p > N and sum(1 for b in B if b % p == 0) in (1, 2): bad = True; break
    if bad: continue
    Bs = set(B); E = [x for x in range(1, N + 1) if x not in Bs]
    full = sum(1 << (x - 1) for x in E)
    h = n // 2
    kL = side(list(B[:h]), E, False)
    # right side keys: complement mask, negated sums -> must equal left key
    kR = side(list(B[h:]), E, True)
    # neg=True gives mask = (2^N - 1) - mask_R ; we need mask_L = full - mask_R
    kR = kR - (((1 << N) - 1) - full) * (BASE ** d)
    uL, cL = np.unique(kL, return_counts=True)
    uR, cR = np.unique(kR, return_counts=True)
    common, iL, iR = np.intersect1d(uL, uR, return_indices=True)
    c = int((cL[iL] * cR[iR]).sum())
    nB += 1
    if c:
        total += c
        for b in B: freq[b] += c
print('n', n, 'base sets tried', nB, 'count (labelled sides, base-1 once):', total)
print('never a base:', [x for x in range(1, N + 1) if freq[x] == 0])
print('P(x) > N/3:', [x for x in range(1, N + 1) if P(x) > N / 3])
print('base frequency:', {x: int(freq[x]) for x in range(1, N + 1)})
