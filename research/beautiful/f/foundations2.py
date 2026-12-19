"""Agent F: S1 boundary formulas, S2 split counts, S3/H1 column counts, H4 check."""
from collections import Counter
from math import comb
import random
from foundations import odd, E, d

# S1 boundary formulas, all even N in [8, 20000]
for N in range(8, 20001, 2):
    img = Counter()
    for x in E(N) if N < 3000 else []:
        img[2*x+d(x)] += 1; img[2*x-d(x)] += 1
    if N >= 3000: continue
    tgt = Counter(E(2*N))
    assert max(img.values()) == 1
    extra = sorted((img - tgt).elements()); missing = sorted((tgt - img).elements())
    r = N % 8
    want = {0: ([], []), 2: ([N//2, N, 2*N+2], []), 4: ([], [N//2+1, N+2]), 6: ([2*N+2], [])}[r]
    assert (extra, missing) == want, (N, extra, missing)
print("S1 boundary formulas ok for even N in [8, 2998]")

# S2: number of sign vectors eps with sum s_i eps_i d_i = 0 depends only on (a,b)=(#d=1,#d=2)
def nsplit(a, b):
    tot = 0
    for q in range(b+1):
        p2 = a + 2*b - 4*q   # 2p = a + 2b - 4q  (p = # of +1 among the ones)
        if p2 % 2 == 0 and 0 <= p2//2 <= a:
            tot += comb(b, q) * comb(a, p2//2)
    return tot
# brute-force check of the formula
import itertools
for a in range(0, 7):
    for b in range(0, 7):
        ds = [1]*a + [2]*b
        bf = sum(1 for t in itertools.product((1, -1), repeat=a+b) if sum(x*y for x, y in zip(t, ds)) == 0)
        assert bf == nsplit(a, b)
print("S2 split counts (unordered = eps/2): rows a = #odd (even only), cols b = #(2 mod 4)")
for a in range(0, 9, 2):
    print("  a=%d:" % a, [nsplit(a, b)//2 if nsplit(a,b) else 0 for b in range(0, 7)])
# which (a,b) occur for zero-sum groups of size m: a even, and if a=0 then b even
# S3 / H1
def cge(N, L):  # odd k with k*2^(L-1) <= N  (all columns, any length)
    return (N // 2**(L-1) + 1) // 2
def bit(N, i): return (N >> i) & 1 if i >= 0 else 0
for N in range(2, 1 << 15, 2):
    for L in range(1, N.bit_length() + 3):
        assert cge(2*N, L) - 2*cge(N, L) == bit(N, L-2) - bit(N, L-1), (N, L)
        cL = lambda M, L: cge(M, L) - cge(M, L+1)
        assert cL(2*N, L) - 2*cL(N, L) == bit(N, L-2) - 2*bit(N, L-1) + bit(N, L), (N, L)
        assert cge(2*N, L) == cge(N, L-1) or L == 1
print("S3 and H1 identities ok for even N < 2^15, all L >= 1 (all odd k <= N)")
# H4: random check of D(H+-) = 2D +- delta, delta translation invariant
for _ in range(2000):
    N = 8 * random.randint(4, 200)
    EE = E(N)
    m = random.randint(3, 7)
    xs = random.sample(EE, m - 1); s = [random.choice((1, -1)) for _ in xs]
    last = -sum(a*b for a, b in zip(s, xs))
    if last == 0 or abs(last) not in EE or abs(last) in xs: continue
    xs.append(abs(last)); s.append(1 if last > 0 else -1)
    ds = [d(x) for x in xs]
    for t in itertools.product((1, -1), repeat=m):
        if sum(si*ti*di for si, ti, di in zip(s, t, ds)) == 0: eps = t; break
    pos = random.sample(range(12), m); c = random.randint(-5, 5)
    D = sum(p*si*x for p, si, x in zip(pos, s, xs))
    delta = sum(p*si*e*di for p, si, e, di in zip(pos, s, eps, ds))
    Dp = sum((p+c)*si*(2*x+e*di) for p, si, x, e, di in zip(pos, s, xs, eps, ds))
    Dm = sum((p+c)*si*(2*x-e*di) for p, si, x, e, di in zip(pos, s, xs, eps, ds))
    assert Dp == 2*D + delta and Dm == 2*D - delta
print("H4 ok (random)")
