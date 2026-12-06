"""Does the 1-D absorber apply to E1's binary designs?  (untrusted aid, TESTED only)

For a design from research/elegant/binary_families.py (signed exponent f(x) per base x):
* every column k >= 3 is one flippable group; its 2-defect depends on how its signed values are
  placed on the positions 0..L-1. We compute the smallest achievable |defect| over placements
  (exact for L <= 8, otherwise a local search) -- E1's own placement is ignored;
* column 1 (bases 2^i): every entry (2^i, e) is its own flippable item, size i*e; base 1 is 0.
Then we test the absorber precondition with coins = the L = 3 columns (size |b - a|):
sorted coin list complete?  max other size <= coin sum + 1?  parity?
Usage: .venv/bin/python analyze_e1.py n1 n2 ...
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "elegant"))
from binary_families import construct  # noqa: E402
from binary_residual import odd, v2  # noqa: E402


def min_defect(vals, rng, iters=20000):
    L = len(vals)
    if L <= 8:
        best = None
        for perm in itertools.permutations(vals):
            d = abs(sum(i * v for i, v in enumerate(perm)))
            if best is None or d < best:
                best = d
                if d == 0:
                    break
        return best
    cur = list(vals)
    d = sum(i * v for i, v in enumerate(cur))
    best = abs(d)
    for _ in range(iters):
        i, j = rng.sample(range(L), 2)
        nd = d + (i - j) * (cur[j] - cur[i])
        if abs(nd) <= abs(d) or rng.random() < 0.01:
            cur[i], cur[j] = cur[j], cur[i]
            d = nd
            best = min(best, abs(d))
            if best == 0:
                break
    return best


def is_complete(sorted_sizes):
    s = 0
    for c in sorted_sizes:
        if c > s + 1:
            return False, s, c
        s += c
    return True, s, None


def analyze(n, seed=0):
    rng = random.Random(seed)
    f, extra, w = construct(n, seed=seed)
    N = 2 * n
    cols = {}
    for x in sorted(f):
        if x == extra:
            continue
        cols.setdefault(odd(x), []).append(x)
    coins, others, col1 = [], [], []
    byL = {}
    for k, xs in cols.items():
        xs.sort()
        vals = [f[x] for x in xs]
        if k == 1:
            for x in xs:
                col1.append(v2(x) * abs(f[x]))
            continue
        if k in ({3, extra // 3} if extra else set()):
            continue  # special columns of the n = 1 mod 4 fix: not analysed
        m = min_defect(vals, rng)
        (coins if len(xs) == 3 else others).append(m)
        byL.setdefault(len(xs), []).append(m)
    coins.sort()
    ok, S, first_bad = is_complete([1, 2] + coins)
    return dict(n=n, N=N, K3=len(coins), coin_sum=S, coin_values=sorted(set(coins)),
                max_other=max(others) if others else 0,
                hist_other={v: others.count(v) for v in sorted(set(others))[:8]},
                n_other=len(others),
                byL={L: (len(v), sum(1 for d in v if d == 0), max(v)) for L, v in sorted(byL.items())},
                col1_max=max(col1) if col1 else 0, n_col1=len(col1))


if __name__ == "__main__":
    for a in sys.argv[1:]:
        print(analyze(int(a)), flush=True)
