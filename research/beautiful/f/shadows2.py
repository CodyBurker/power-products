"""Agent F: even-exponent budget for all-self-cancelling designs with tile sizes up to S."""
import itertools, sys
from shadows import selfcanc, realizable
S = int(sys.argv[1]) if len(sys.argv) > 1 else 8
minE = {}
for m in range(3, S + 1):
    vals = [d.count(2) for d in itertools.product((1, 2), repeat=m) if realizable(d) and selfcanc(d)]
    minE[m] = min(vals) if vals else None
print("min #evens of a self-cancelling tile, by size:", minE)
def colmin(L, memo={}):
    if L == 0: return 0
    if L in memo: return memo[L]
    best = None
    for s, e in minE.items():
        if e is not None and s <= L:
            r = colmin(L - s)
            if r is not None and (best is None or e + r < best): best = e + r
    memo[L] = best; return best
print("min evens per column length L=3..20:", [colmin(L) for L in range(3, 21)])
const = sum(colmin(L) / 2 ** (L + 1) for L in range(3, 60))
print(f"asymptotic demand {const:.5f} N vs supply 0.125 N  (ratio {const/0.125:.4f})")
