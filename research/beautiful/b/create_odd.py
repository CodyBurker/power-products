"""Can the arithmetic CREATE odd tiles?  For random zero-sum quads G in E(N) (N = 0 mod 8), take
the 8 children {2x ± d(x)} and test whether they split into a 3-set and a 5-set, each admitting a
zero-sum signing (a 3-tile + 5-tile instead of two 4-tiles).  Also the same for the 16 children
of two quads (→ 3+3+5+5 or 3+5+4+4?).  Reports frequencies by quad type (#odd, #2 mod 4)."""
import random, itertools, sys
from collections import Counter

def oddpart(x):
    while x % 2 == 0: x //= 2
    return x
def E(N): return [x for x in range(1, N + 1) if 4 * oddpart(x) > N]
def d(x): return 1 if x % 2 else 2
def zs(S):  # admits a zero-sum signing (first sign +)
    S = list(S)
    for signs in itertools.product((1, -1), repeat=len(S) - 1):
        if S[0] + sum(s * x for s, x in zip(signs, S[1:])) == 0: return True
    return False
random.seed(1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
Es = E(N); Eset = set(Es)
stats = Counter(); found = Counter()
trials = 0
while trials < 3000:
    x, y, z = random.sample(Es, 3)
    w = x + y - z
    if w not in Eset or len({x, y, z, w}) < 4: continue
    trials += 1
    Q = [x, y, z, w]
    typ = (sum(v % 2 for v in Q), sum(v % 4 == 2 for v in Q))
    ch = [2 * v + e * d(v) for v in Q for e in (1, -1)]
    ok = any(zs(T) and zs([c for c in ch if c not in T]) for T in itertools.combinations(ch, 3))
    stats[typ] += 1; found[typ] += ok
for t in stats: print("N=%d quad type %s: %d/%d have children splitting as 3+5" % (N, t, found[t], stats[t]))
